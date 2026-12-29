import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x31867399cbe7249c566fa53189fc41d8a16451e72e9c8e7149c226f99c8a7139be042a10a51f30da036647c11ee0d911ed9c4909842441fd423c1fc2decb319c166f628e0c569bd4d723140c590d583540d4cc52314435228bca4107c4a3428c4a3007b455d075c32f109031f0b781c2 else (if page < 2 then 0x3651737368cd935cccda25cc8bf23008bf15b858122ff56df2ff18305b5d7299cf670c14ec57015bd7a315b978e5e1968d5be043010bd66a59a042d59983705be56f20ba020d083168e5a256889d0c17d05f1669598a6f43a50e9f4cf8e913a993463a4d49e3a7533a9cea7169c2a6fb else 0x9ce272c9c7a7119c096409dd276f9d3a7419cde72b9c767109c06759615d5b661595c9616591f9dba74d9d1e7409cda72a9c7270f9c027519c854d45391836534d4e360d54e760dd9094d752a94a9d2b55cf91b046f56e99d9274b9d1673e9cd27289c6a70d9bf8eb85e7d7a03654da4)) else (if page < 4 then 0x97e1ce496be5cc71465c559e96795a116835a0a237901623f921a235900557955b146c51d546d8c023027da1f7d8cd5f898ef9d6b8bf9c4e7131ed17c11eb37c99ebd7bd5de3777e1438511d5084f602080520137761cbf7949e4e7755dd77491cc87329c039dda7759dc274f9d26742 else (if page < 5 then 0x60717405bb5650504d3824aed20547150ab3ee8ed5369cc6b301ca5027388f610c83710bac20e060669a9a6e6cb9a726cd9b3e6d39462681948e68292b666b92d64b899b2460918a6c38fc2627989638597da1de87761ec841e10697c26647eb5e475f31df196c65b075c9d7197f25f9 else 0x480591c5a510a55a4990431996fd31a1855293d83127218320440d904a84d87561d29b2fad1a62f554982f8519e273505458249c754dc9c650a09c54135425508d0443f989ba0d6031b07181c4049e7b29ebe5a2595d9d167119a4668598265f996864a1920645590a619185a612d838))) else (if page < 9 then (if page < 7 then 0x9e8279f9e7679a9e667989e5e7949e2a7879e1a7859e127839e067809df677a00c84f298104bd27865e13d526d18c1e6b6854a15499fe5d099965ce998dfec96f65bc96ee6559945b41873a4ef86f63cf83b248083863647f35fea8b524dd91ba46a7f79d2b74a5d26702dbb465e996c else (if page < 8 then 0x3420b2529e4f7b00b19e90661b7a3c355f73f967a330a8f75913a16373fa662004091d007c01826b57dd5f716f05a1d5e3578963c581141a54cd5324fe183a617504161b548c4c6925e44ed92a26e597862dd7fc150d901638d850603d80e5c99919646005a5b4199d67399bf9ea27a1 else 0xe9c9820eb9e059489fc187da3f387ee29380de56e80bdc9a7459e8b774185b84d655a550a03c71cd83c8585e0e7161e32990644a72d9c747199c5775da44d71e5e6a956de0a782da016f2e0055e88d1f0edd2b340b4b8257e502253f9fbe189960e577d53130b51bf7e5637a9e95b49)) else (if page < 11 then (if page < 10 then 0x41a4b652601487401831006e11de289cc4b28949954a8e5b88f8942674f9c6746b144b06b01b16fc5d0a91e1a94993cf0c4fd03af25e55e6292c1668f2c9770d1499872e43b1783552661a560357e85013d497d83d4100940903e50a5c29458b9631125849412804be13e84f90998961 else 0xd2835f7a7d8d25ced5e18bc0d210aee7a6400895a25cc9894281c2147f8be93ef58b55e5d6b2585a7aa8d540750eb147f63457f2818506c9eb58cd5fdc42c843979813757941378c0079c180035652cd5b45727498113d62d9851523931c5ff50d461324fd5ffd5fc274914170de393) else (if page < 12 then 0xa9e65d3ad8b92596c0970fdcf2d6dad48842b562603c98d70e0c49a30b8f122e600744500f0430b023b2f4cd4f30c90130f40d500d2cbc7533d5b37d4948160d263830314c82a6500501a4ba64ae84ac3c2c97b586901b360580c12ccd6b2e144cf0f009940a611a44a80be8692d795 else 0x1e9470127d82003fd3585ff93591345f34951066a2c98e4734244b73f39aa03f3cda936ad9e4557897865d9dd109ad64608e848f2604bc44558f443ad4d962fe55e7122a55807e951f9750a2a418cb5e27fd8f425c01856f4156a9979bcf5cd8f2f548d78a0f3581f63d41e93006040)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x4620c0e07b0fa17fd5eaa4d00d6456724d67818c0469e55638a32448911da0569e005272f1a0a3ea23b660e5bdc6916495690891f67714b90619c83859178b0261803584150f429050336609927d3238f63ed056270587c40ccfa5788182709c8ee752fe44c453d6e43d4d8ce25a84ae else (if page < 15 then 0x12b54193d689993b98b6f668c3840a1c96213dd9eb6855a6812a8bdb2f6838295503d32e30c158a2cbd682a4d7b30189848f39f8f53310274059ae30fe10617a9cbff752d7355e4cea04a9114e85b9ea055d0001367cb6453459997aedb72508490012ec51227743cc41e093873bdc5f else 0x6ae5eb56c4d9869531a846caa6187c05fbd84566b991a5fb48d71b3498ba2f698ed96a98be660894664a9a8cfae9ec155d4051f6d7e4cf1756f81eb6b981066819e1629298260f8daff7a9857f919095c3d19071504026f7be150a67ee7a4620dae2241c05d6d100ee14a00e925f1734)) else (if page < 17 then 0xa8df00364562980a1ac940ae3a9591567293d97ae2e9d46208f182359cd9754070b9f60adcb7557c8d14dc4eca13342ba0988ec163c979952c4c6a8eb647b8bc639439fa7922d8e79112c99fa6f6dfca032dec977dddfd6808a1463b851954354159424094309cf9f59dd48b6b9e54d else (if page < 18 then 0x6ca4bb12fb8d1989145650d241a712d0ebc0d2051527da4899021ec571b15656c79a67020dc3c6da60bb526628275d11e7824dec769d1eff7be9f917079cba3edcfb93ea8fb83ea428c7bf141e2cb14dc060dd2f458010d5569dfc89ed8f824a25eb7e04099022448d62cd5c87b0007c else 0x730803069adf090430e697c3ce617304c647cc9a6d6a00101043c0f66de21f879199ed46854b65c90f343595ebe2409a7c69f5a630401357015ddf47e01ef30378ebf3989b22922d9732d897fa30d4a727561ebf136212b6cac4e13d05f3b7cda47e3c9df227cdcc116ba4eed3bf9af3))) else (if page < 22 then (if page < 20 then 0x90395856ffe1ea6b50f43304cf4b524d0113550b4b93c24f113284cb3b609675878d51363d6a701356af56362063969b97348dac33584d53886952782b03738c5dca857f578913d5a707abcf7a7319a8d043850528d8bb577f92f27aacf778789a838c4405939ec10b6b200ed6cd8f59 else (if page < 21 then 0x139a863b6da8c57c852245324845f224a97181a1b88d1eb6592ce829221f3c51a54c97ed4d78416240a56b223b839835e7dadca9708ddf692355627479a358b9648a3a8cb9551f9c418889d4488e5a0465fe4503698f9d3680b5f8dfc581862a521582a7778b24b36929d5058d59592 else 0x26957139815ef58c162c3d6daa9021c19e90cc18a2f78c650570960521957285b5c7b12c0ba38d49a5f50d9b3a6ce40e44e200f358800f00199a282edc07357ac1092d34f252ea147b52c116301611625329b06142ce9567f17bb27996132da0bc26651bea5851e1e6d28983012cb2d)) else (if page < 24 then (if page < 23 then 0x38ad996328113316d462f18845d218f0660198c602199057d167065d17bc6132b14dd54bf4de54858cbe43bcad14df53803bc137f2cbdf353e48f91454d34e4d4d06d056cf9c3e6ce563c640f8394cf4a7c64f1c01ae24067510ed432df5845452993c40ba24a94f246be9b3f630cf40 else 0x4400cc748a0adb4b28dfa3fa922f4420ae644994404b58e0355254513fe85f26258a763200a973714cd054f12e066bd8a5662989b495923644dd97265b94574c2ce362c74b1c2c60b0a2be96c85aeccb13400cfb33ac956511d2e7385d55651753123901553516930e38e55554c40e3d) else (if page < 25 then 0x88e808112904b13b519bb3abceb066a59ba4694da1138dab46c55ac459384da6ad5add6a41abf3eb0d715268ee952712d76a8c0ec03584a54b88f29881e571199523095a89c4649c66666f98064c60d043914b212c7d31744e58ae66f4ed298ae57395ca5745e1157e55fc94b36ccdf0 else 0x27b367248eb23b4f583cac8ee695de8523bc8ec8274e0479fd9d2666d9a003400e11760b742638b6c26594af56a22441476233)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x9e854d73bf4d214cb8ee29e84b7403acfa49e867a19e867a19e840dd7e211735f99a746768e5d9e85068349a7a12fada78041d1583b98d224ba0f873b94fca4e4c4a835818cc7e660b36678b2b2c9c0fe4b9da2468e5c770439f3c5950e8c4e41a372e8a3077af99dc0385655593cf13 else (if page < 2 then 0x9e867a19e867a19e867a12f3a7a19e867a19e856459e85dff9e867a19e867a103527a19e867a17ce13603becefe71b4b6b25a5c6e4d7c4f69e867a19e867a19e84bae3218b299e867a19e84d897824bad9230b4e2d3e7a19e867a19e867a19e867a19e856472d127a19e867a15910b49 else 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a127927a19e867a19e867a19e867a19e84f309e851919e867a19e867a19e84e6d9e867a19e867a19e867a12f2e7a19e867a112d27a19e867a19e867a19e840d528467a19e867a1)) else (if page < 4 then 0x698a7a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a179f27a104427a19e867a17c4e7a19e867a19e867a19e867a19e84f149e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a12e227a1 else (if page < 5 then 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e854d89e867a19e84b6d9e867a187de7a19e867a19e867a19e867a19e867a19e867a19e867a13cc94d69e867a19e867a19e867a19e867a19e867a1 else 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a13ef67a19e867a19e867a19e867a19e867a1))) else (if page < 9 then (if page < 7 then 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1 else (if page < 8 then 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1 else 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1)) else (if page < 11 then (if page < 10 then 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1 else 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1) else (if page < 12 then 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1 else 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1 else (if page < 15 then 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1 else 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1)) else (if page < 17 then 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1 else (if page < 18 then 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1 else 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1))) else (if page < 22 then (if page < 20 then 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1 else (if page < 21 then 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1 else 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1)) else (if page < 24 then (if page < 23 then 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1 else 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1) else (if page < 25 then 0x9e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1 else 0x27a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a19e867a1)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x3d80fc07601b9b84be6e12d9b84a66e11f9b8467f81dc07e0379b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc064016c405e02d014cbc25b2f094cbc23f2f08ecbc2332d094cb423f2d08ced01880b401bb405a02b006fe03b01780af580bc05600bd602d015802f580ec05a02bd602f01680aef01680ac017d80bc05a02b94847ff01b80bc04f9c06e029013ee029013801f380bc052027bc052027003e1010807c0330807c03a0198f84763e119fc03e01b00bfe02100f806e3a119c205d0108076100f80740376c07601f00ddb00f806c0176c03a01b005f601d00d802ed807c03a01bec03e01d00dfc03a01b005c201f00c805eb80dc03e017ae01f00b801eb80dc032017ae01f00c805f700f806402ff00c805c00f3c05e01f007cf017803c00f3c05e00f005cd016807401b3405a00d005c9014806401348064012007,0xa760a480a320a1c0a0609f009da09ac094808e408800853083d0827081107fb07e507cf07b907a307750747071a06ec06be069006620635060805f205c50597056a053c050f04e104b4049e0488045b042e041803ea03bd038f03610333030602d802ab027f0252022401f601c8019a016d0141011300e500b70089005b002d0000) else (if page < 2 then (0x30817409a01dfa06102e8137e81740b601dba05b0268077e81740b604dc205d02d8077081740b604df20590248067c81840b2019c20590248067c81840b2049f206102c8157c81640ae019f205902b8127081640ae019f206102c815f0814409e049c205102781369e12fa784769c06e02f014009e04a023003b3c0de04f007e7817c09e00fcf037817c09f9e051027803f3c0de051027e7817c0a204fcf028813c08f9e051027812f6813408a00dba04d02280376817409a045da05102681166812c08a00dda04d02581175813c09600bd605b027812ed813c09a04bd204902280273813c08e007ae04f023801f3815c09e047ce04f024811eb813c092047a284c7140aa045002e2813408a005c502a813408b8a05502481167e117fe03f017807ff80fc06e01ffe03f01b80bff01b80bc03ffc07e03b00fff01f80ec05ff80ec05e01ffe03f01d80dff01d80dc03ff80ec06e02f9d84be7611f9d847676119,0xafe0ad00aa20a740a460a1809ea09bc098e09600932090408d608a8087a084c081e07f007c207ac07960732070306d406a506760647061805e905ba058c055e0530050204d404a60478044a041c03ee03c0039203640336030802f202c3029402650236022001f201c401960169013b010d00e000b2008500580042002c00160000) else (0xbf84b6fe129bf847efe11dbf8467f81ec0ee03fbe85e6fa161be84eefa12fbe84b6fa129be847efa11dbe8466f6145fe07b035816fe81ec0b603bfa07b035816ff81f40f603bfe07d03d816ff81f40f606bbc8586f213bbc84def212fbc84b6f2129bc847ef211dbc8466ee13fbb849ff81dc0ae037fe07703380dff81dc0ce057f207702b80dfc81dc0ce037f2077033815ff81e40ee037fe07903b815ff81e40ee067fe06f02780bfe81b409a02dda06b02680b7e81b40d602dfa06d0358137c81a4092029f206903380a7c81a40ce049b0853ec213bb084dec212fb084b6c2129b0847ec211db08466f816c09e01ffe05f02d813ff81840be04ffa05d0268077e81840ba01d,0x8380822080c07f607e007ca079c07860770075a0744072e0718070206ec06d606c0069206640636060805da05ac05960580056a0554053e0528051204fc04e604d004ba048c045e0430040203d403a60378034a031c02ee02c0029202640236020801da01ac01960180016a0154013e0128011200fc00e600b8008a005c002e0000))) else (if page < 4 then (0x1b60cf066832fa41920c5044f483641920c5e706b833c18f9e0c9063821f5c19e0c9063ea831410a045cd062821408baa0cd0628117541920c5022e6832418a045ff05f82dc13ffe0bf05b82bffc17e0bb04fff82fc1760b7bf05d82dc13f7e0bb05b82bfe817c0bc05d82c815403afa05f02f01760b204d00eaf81700b7059029812c036f605f02e016e0b204b00dbd81700b7059029812c036bf05b82cc14f7e0b905b829fc41620a9048f882c415a091f105882b4153e20b10578247c41620af056f582ec15608bbf05b82bc14fce0b7053821edc15e0a7043f08284132091e105082741234209d04c82478414209f048d0827c132091a104f82741237a09d04d823674136095046df82ec13e09bdb05d827c1377609d04d822f6c13e09d04deb82dc13e097d704f826412f6e09f04c825ec4142091046d8824411a089cf057824411f9e09f048823e8413a091046e6827412208dad048823411742099048822724132091044cc8244112087bf85f6fe179bf8586fe13bbf84defe12f,0xbed0bbe0b8f0b600b310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce0878082207cc0776072006f106c2069306640635060605d705a80579054a051b04ec04bd048e045f0430040103d203a303740345031602e702b80289025a022b01fc01cd019e016f0140011100e200b30084006e00580042002c00160000) else (if page < 5 then (0x6a81573409b92049bf01fd880c6bc05f5a02dab015d480a69c04f420219f00fce80766c037320199700bca8056440231a00d8b005c480261c00f0a0058083e41e20e18083f41e20e18083f41f20f18083fc1e20e18083fc1f20f18083fc1fa0f18083fc1f60f7ff07d836c177fe0fb075836ff41f60eb05dff83f41f60dbff07b835c16ffe0f7073835fe41ee0e705bff83e41ee0b7ff07c83dc1af0107883a41630107883b41630107e83c41dbfa0f107682b7f41e20ed066f883b41d60cdf907883a4153f20f10748327f41ba0cd04ef0837419a09dfd06e836c13bf20d90648267841b20c904cfc83841b20c9f907083641afe20d10678247b81bc0d0067832818c08ecf065831c09fda0cd0628237b419a0cb062ee83341960c5eb067832c117b60cf065822fac1b60cf065f5833c19a0cb,0x99b09860971095c09470932091d090808f308de08c908b4089f088a08750860084b08360821080c07f707e207cd07b807880758072806f806c8069806680639060a05db05ac057d054e051f04f004c1049104610431040203d303a403750346031702e802b9028a025b022c01fd01ce01780149011a00eb00bc008d005e002f0000) else (0x6d03580afd81b40d7dc0ce047d2067013e9033811fb81a40cf6c09601bf605b025df02d806fd817c0b7dc0ae017ee05902bd50228056d815e8806402a01300900450027d01e8077e80f405be80b403bf407a03bf407602df203900cf901c80a790148067c80e406fc80dc033c80dc053d402bd404bd407be8057a80e7900af5019e6015cc04be80cfb01b80ced01480973011f4032015ac03600bd80340171c0120079c0120078a009002f6a3abf40396f14189c50227f81fff40fbf607bf903cfb81dfd40ebe2071ed036f581afa40d3ce067dd02eed816f640b3ae057,0x6eb06ca06a90688066706460625060405e305c205a10580055f053e052a04d304b20491047104500430040f03ee03ce03ad038d036d035903450331031e030a02f702e302d002bd02aa028a026a02570238021801f901d801b80197017f01670151013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 9 then (if page < 7 then (0x1ab8d0fa20cbfa18cbb8d8bf78d0bf37e8ba77e0ba3698aff0c07ebf90f2ff01e4f903a1e786efce0dd7761a7ee834dd3064b920bf6aa02181080060024b80dc03e017808c01d0007e03841bc0da06c03501a00cc8003081780b005001f008003e01a00747809e03e010007c034016e283341936004001840bc05c0280083f41f20f5e9073829fac1cfb60cb04def836c137f60df06dfb835c18fee0d906bec835c18fbe0d906bea831412bea0d5062ee835418bb20d5062ed83575c1abc80d4066032018a084fd05e8277f417a0bbbd05d8276f41760adf905c8267e41720b7b905b8266e416e0a9f405e02e01640a404a5e8256f414b7a0b9bd059dd82dc1673a09904ae582341175608d045cd82341178e089043e2829410bf40f2075ee073,0x90108e908d108b908a108890871085908410829081207fb07e407cd07b6079f07880771075a071b06d1066005e3058c0569051204f004ce04b90497047504530431040f03ed03cb03a9038703650343032e031902d002ae028c026a02480226020401e201c001770162014d01380123010100df00bd009b00790057003500140000) else (if page < 8 then (0x169813801cb4c09800c5a804e0260038018e006f030017c09f04e02681300960105540050018009a00cc050027012208e045022010955010a00a0036803141600a00488216000f207603a01840bc05c02c00e00417c04001f40e806c02e00f25c06e01f00c005e023dd86af8003f81e80ec06e01f00f007602a00d7003401800b004f027012208e0460083e41e20ee0760340161f80e006e83681a809cda05d027813608afe07c03dc1cc0d6e405a02b015004401200500180097703901680ac0540095ec04401200500180092101100480140060025f40e803c01c00c80480148603f30680142170fc41a00508603f3065012bf41e5831808de50e7c17c0bc01f00f3c81ce82f817803e01e7943a105f00fbc81cf82f0079d00dd41700b201c00cba01bb82e0071cf0dd4170038dd869a0b001845a21783701b005c02c45a21883700b9a70c9414802493045b06f017b1b17e416c036c6c5f905700bafd174415802cbf45d105400a26112641dc06ebf05a609400a4c307a01d3811bb41c0060db46af06b03500ac054b4811c00ee58717073019b961c0c1c8064e046d906d016b6d1ac41a8054db06af06a0153581a1c19804ceac72d07501aba01c5c1d406aaa808a0420028009a20cba0c802476b07c01e3b583f80fddac1f807ce046dbd60689,0xf110eec0ec70e880e0b0dd90d690d370cee0c710c1a0bd00bb80b3b0abe0a750a2c09f009b4094508fb08b10867081007de07ac077a074906fe06b306820651060605d505a40573052704f504c404920460042e03fc03ca039803670342031002c402a0026e023c020a01d801a601740142011000d1009f007a0055003000180000) else (0x23803c01000740340140064700b803c01000740340148e017007802000e8050019da0cd06282c01400910474001fa0f407883ac177b80bc0500274134094c005f82e816c0ae04f7f030017e0ba05b02bbf81800bf05d02d813d0007083781b80d00507c03001720b60540262020fe07e03e01c00c0e0060028413c09c04c7402e01600a905202232815409a0470230117800b105702b0150090ec06e034019a0ca0465f010007d03d01b00b9f40de06e036c19409aff07d03d81dc0de05f5e80fc07b0350168075c00d906b0350190098b8050026412c0940445e010007903b01a00b1f80e006e835019809cde05f027c1340960476802c012208e0460223b81600af055029811d0007883b81d80e80687883b81d80e806802c3a01b00d00648318111b00b804c8258128088d0058028012208e04468028012208e0460223401600a004882381190007883b81d00d00586c02e014009904a02230014209e04e02601210007f83d81dc0de05f5f028013e09a04b023b7814009f04d025811d980ac04e0234114084e2832410bc507f839c17c0b805b82c812dac41aa06102f813e000fa07a02a80ec04001f00ec7007601f00e8064019d58e0607d036819805b0007d03a01ac0760300168093f81e40c205001b807c0337c04001f40e605c01e4b009a03c01800b4054024e282dc06fae0c705c0280132094b604800d80210007f03e81b80d805e02d813407dc505d80eef008003e81e40ec06801c4e817407a01f00ec05401aeac70307201e40d4069014c001e20ee074038415e0918003c41dc0ec06802a7811ac7c41c80d4068833c18a084,0x1296123f11e81191113b10f110a8105f10160fcd0f830f3a0ef00ea70e5e0e150dcc0d830d390cf00ca70c5d0c140bcb0b810b380aef0aa60a5d0a1309ca0981093808ef08a6085d081307ca0781073706ee06a5065c063905d50596053304e9049d043a03e5039b0344032102d802a90239021601bf0168010f00b8006e00560000))) else (if page < 11 then (if page < 10 then (0x25c04f01f00c005e02a0137d03c818409204500e80663804d01e008003a01a00a7b039c17c0b705902a406d2802480e006002901300925a04a015006801c00c005ca408c02600b00380100079681e80dc06c03581280557903b01780b0057023005ac207a02f01700b604a00d5840ec05e02c015c08c0168e01f40b603b01000740297c04001f40e806102680b7fc1e20e106a833c18b0007883b81d00d0056df010007d03d0170067760a004e825012208bf106682b412208e0445e00fa07903081240537603f01dc0cc05601b4580ac03600f005c00d2603300d80500270037302d81500a70435d02b81580ab0457c03dc1cc0d605b6a02701300950427e03e01ea0e406a4001e40ec07403081780b005001c0082000f107703a01a00c005702a01200308003e81840bc050010007402800c8c01a409204501c0080032014be02000fa07a02a81140797804001e40e805701c005e3807d030811404001d002ff83f41e20ee06802c015b18030815c06e02000c80523805c01e008003a014005c700f605b01e008003a014f907383601a00cf06482223807d030808003a0140067f833c17c09f04d025811d7804001e40ec07402c00e2fc08003f81e80ec06e02f5f010007d03d01d00d803cbe02000fa07a03a01700792e03700f806002f013003ac008003081780b005001058010006102f01700b0050b002000c205c02c01400412803400e006002901300925806c01e00c005a02a0124b007803001680a804800c9401a007003001480900112801c00c00520260120022fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c01f00d005801d1e02f008003e01a00b003a3c05e01f008003e0160074780bc03e010007c03400e9701b807c02f015009801d2e03700c005e02a013003a3005801c00800320140044600b0038010006402c014,0x152e14d71482142b13d5137e132712d01279122211cb1174111d10c6107d10330fe90fa00f570f0d0ec30e790e2f0df30db70d7b0d3f0d030c860c080b980b340add0a860a2f09d90982092b08d4087e082707d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x47007602d010007403200b9600ec06002d0120074017b80bc04e8268128091d6206a03301935881f40da066026c001fc0fa07303701b007c03cc705702a014f1f04001f40d805c01d808003e01daa802900c8028013d5cd63ac4047ac40270006102f015c0a003701000640290007d03d01d00b803b010007c03a014c6c5d105702a006e027d805b8280132091043e3405702b007602bbc01fc0fa07903080dc033c80e006d03501980c804c016008b5883800c1abc1c007f02f815009fac0cba1c50260122fc08003f81f40dc05b02780fb9f1bb7e41e20e106782bc153d58e0655409701b80c803e01800bc05200e0024700c204d01e008003a0140067b02ec1700b7053027c06dda8d5e06a03301935783800c005a02b01536c19a0bb05002741332e02780f807603001780b404dda8e07da8d5e07203501980c9ac40b405602a5f010007d03a013408a03c006c001f20e106f03701a0099e046af03f817c0a804f8f016c09e03e01d808003e00ee046af030817c0a804f8f01840b603e01d808003e00ee046af03c81680b20198003841bc0d8068030013c0980486b106b81680a9ac42c00d404001840a804f026808003b8d816c0ae01b00bb2f8320091a2419804cbf00ac0165f805400a36d83800c1b6c1b405ac680b601b63405700bb5883581a805602a5fa05602a0058028db20e006d01800b5fa0fa07c03d01e20e006e0300177c08d5e0d702d0152f808003e81e80f205c01e4600b0037010007403201696013407802f01680a8053dc0de068033c194097043e582b81580ab,0x11f711a01149110010ce108f102c0ffd0f8c0f4d0f350f1d0f050e950e180dcc0d830d440ced0c7e0c590c0d0bce0b6a0b520b090a6f0a0b09b50976092a08e1087d0865081907e70783072c06e0067c063005cc0580050f04dd045d041e03f903d403af038a03650340031b02f602b70278023901c9018a013300dc0085002f0000)) else (if page < 12 then (0x3381600a004f02480c005e0290046b032e87141abac40be054027807f401600a004902300c005202000ce5f0628130090045aa804f017803c0092c03600f006002d0148032c008003081780aa0450106803141600910470217e41ce0be05b82c8152036c680b605702a004fd00d5e17e04001fc0fa06e03201780a803eaa812e03700f805e02d014807c009d58e060e607201980c9780b803e01e008003e01d00d0038019b80bc03e01800bc04c02000f805801de80dc06c03581780b805b02500a80350007d03a01840bc05b02800ec0410007903081780a0049014808003355025c06e01f00bc05a0290070013701b007c03c01b80bc05a02a014c001e40e806102f01700ae0370104001f40f407403600f807602a00d5e02c00f804001f00c805801c0088003c819c0ae04f01780a40337c08e02000fa05b01d808003b3a03f81ac07c03b016806a5006801b80c005e0290124700b803b010007c03a00c8f82000fa05b01d808003b1c02680ec04001d00c802e5006702480c005202400cde010007d03c81600ae037be02000fa074030816c077e20cf05d82bc14c091f906b82ec16e09f01b5e00fe07903401840affe0f107603a01c20cf8e01f40aa02000e806af007f03e81e4092037ba409e04c0078031c0c047ac4aa811e06a01780a803e010007c03a00e0027f03e81e80f206102f017007802000cf5639685f01fe0fb05d82000fa074016db01780b003e01b809804001f00c803a000f207403401840bc05802800e00410007903a014409204501000640297e04001fc0fa06b02f013c07d0007d03c819c06e0300148092000fa07402d80f807602a00eeb106a01fc0f607903b81900a91e02b813c07c02000f806401d6004001f40c205e02c008003b7f04001e40ec06101b807c0331e02f00f807602000f807401d0007d03081780a001d00c8032000fa07402d80ec04001d00a4a00f204901800a4048008bc02000fa07903380dc0537c04001f40f206b01d80b6f008003e81e40ae03700cec03201700a805002641280900426b1030817c0a804f,0x17aa173b170916ca165b161c15dd1586152f14e61490145113c4135113051289120d1191112110b1103e0fcf0f5f0eef0e800e1d0db90d620d0b0cb40c5d0c060baf0b580b010ab80a6f0a2509dc09920948090908f1085707db075b06de066105f1058d052a04c7046103fd0399033502d1026e020b01b4015d010600af003f0000) else (0x1d58e0655409701b80c803e01b80c005e00e0027b02f816e0a604b00db5784781c00d402a013c07c02000f805801d97c38a055eac7032aa04b80c804f01f00bc05a02900276a35781bc0c804f017eb107c01840b405902a75638181bc0c804f017eb108f01580a804f01f008003e01d0077141c20d504f8247fc1f80fa07c03d81c00de067830017d740120010ba009800c5d004f007ae8027003974023c09e02b813c07c022010006401d740b4e022de06782ec14009f04d8264109748b52022ba45a704f008803d74013c02200f5d827c1360860427f03f01b40be05e02ec16409a04580ea000fa07902b80dc04001900a6b1039fe83b01b60d006783341191803c818404001900b00231a02d815c07f01fde01f00e004001f00c805802800e0045e02e00f807602000f807402800e8003081780b805001e008003a01a00a5d204f02700c202100ccb00fa06b01780b40536004001840b80580278083811abc0be054027807ef808003e81d00d804d00ed8010006102f01700a0019be02000fa06502e01140791e01f008003e0130077f83e41e20ee06f035c17d2803c8124060029012001ef008003e81e40d005701c6b032e87141980c8c680b605702a010007f03c817809e016bc04a010007903b019c0600290134001840bc05002680b403a0199b02d80ec03e01b809802dac0cba1c5032c600b00490148080032014d6065d0e280172f871410bf40be05d82a813403acbe1c506aeb032e871410bd58e5a17c07f83ec17608003e817009bac42c008003c81840a804f0248082f008003e81e40d005801c6b032e87140c2051027c700b802000e8068019ac0cba1c502ae5f0e281963005801c0080032014003eb103c81680b2019f80700364190098,0x13f9135f13161289126411d7118b113f10f3107310360fb90f940f6f0f4a0f250ea50e800e1d0df80db90d870d4b0cce0c6b0c530bfd0ba60b670aeb0a7c09ff09b30969091208c6086f081807c10777072106ca0673063405b4054304e004890457040003ce03a90360033b03090289021601bf0173012900f700d2007b003c0000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0xbc04a010007903380dc060029b082000fa07a030808003a01a8c018409202000c805800f74013c0900308087601aa0b7050026412dac0d0058028013c09804b8246fc08003f81e40bc04f01b80bf5885801f008003081780a002000ee5f0e285f810007f02780f8077f20f607a03c41b00b8ee06c035c1a00cf06502e014009904a023b5883f41a80d006782800f205900cf883b81a00be0578280122084eb06d82f817608b01d65f0e283f41e20e106782832f87142000f9078833c16197c38a0fd078838419e0b0e806282dc1600a90488228109dc0d005f02c015e0a00488212e8026006e02200b80280099209104502274019e0b00500244118084ba009c04c0184043dc0cf06282ec16e0b005782b76d83680af5a091046821b3c13e08f0424001fe0e406a033c17c0b7cf048823c1095f8aaa0128a04302135885f810007f03701900bc05401f00df2f871400bb00a004c8258111f80e006f83741a809ccbe1c5030814409fac4ba009e042013c01e004d621c507c81840be054d6217e072035010007f03c81900a804f01f5e0100079032816008a038bc02000f206702c009e5c06e01f00bc05402900758010006102f01600a001d8003081780b605001d808003a014f907883901a80cc06282a4148091fa07703b01d60cf06682ab2f87140d4066bf45d105602a004b74813c09c04c007802babc1c006a03301900c18d8ba212805b02a00d00300178092e9027813809803080877816e0a004f826811d97c38a05a02b4600f204901b808003e0190047d03c81840bc04f02680b40410007f03c81d00dc06802f00f806ffa0f107703a01a00b09401e40ca03701780b4053ac41ac0d403c8164093ac42c00f804001840bc05a02800838181c80d4066032460092037010007c0320148f017806e02f010007c03200e,0x14cc1468140413ad136e132512c2125e11eb1185113c10b2103f0fdc0f930f3a0ee10e880e250dc20d690d3a0ce40ca50c420c1d0bee0bbf0b680b390b140af20a720a4d0a1109c80989093008e40857080007b6075f07080698062805d205a00561051504c90456040a03c1038f032b02c90259021001b9016d00fa00bb00640000) else (if page < 15 then (0x37017806e03001780a404001f00c803af013605b02000fa07903380f806e032e0465d0e2858010007d03081780a0020b082000fa074030813408a02000e80535883500fa079030815009e04d0168082000fe07902780dc05e02000f8067ab1cb417c0bb05782680fe07d03dde02e00f807602000f807401c00c8003c81a00c205e02800800320088003c81d80e8058010006402c014d003e01d80e005e02d014809801da00b704e826412208e04402136c1a00cd04e826412208e0426783341960c50500264122084bc05c01f00ec03e01d00c803be81e40c205e028013405a019fa079030817809e04d0168067e01e008003e01d00980380190007f83e41dc0e406f035017d0006102d814007801f00e8032000f204901800a404802000cc001fc0ec04f017808003e01acbe1c507c83c41c20cf0505e010007d03c8124052019ff07383601ae0c604f82665806c02680c005a02900ede010007903b01d00c20198e01f40c202000e8068029c507f83ac17c0bb05902b7fc1fa0f1067833415e091bc02000fe07902c015406f2c03e81ac06002f01680925007903380c005e0290126f033c1760b7050027c1092c03e813406002d0148032000f207603280c0052026e106782ec13e096048eaf07001e40b405900ced833414009d04c822ef808003e81ac0b604dd5e0fe030817c0a804ffe06002b807e03700fdf00fa079030813405b2802480dc05e02d014ea83141760a004f82777015a0a004e8250123fe0db05d82a813e03aff07e83ec1f20f105be8706601f40ba05600ec700c205b01d80740337803e81e40c205701bf3f07f03e00fc078fd0668274132091b704f82641220859f82c8074036019c041f20f1008c780bc037010007c03400e9701fc09e03e01800bc05400e8003c81d80c205e02800800320168003081780b8050010007403400cb603f81e40dc06102f00ec06e026b602f00f8070037013008003e013ee07502c015e0ac0530238115e20cf0578244118088,0x16b6163a15bc153c14be143e13ce135b12ec127c120c119d113a10d7107410120fb00f4e0eed0e890e260dc30d600d070cb00c5a0c030bac0b550afe0aa80a5109fa09a3094d08f608a00857080b07c20778072c06e30699064f060605bd0574052b04df0495044b040c03d003940357032702d0026c01fc018c011c00ac00490000) else (0x6a033c17c0a004f8264109a80bb05b82741320918003c41dc0d406803141600a904276908003fc1e20cf05682440f8078ff07d03d81c80d406782fbc41c80cf05f02dc15e09104272033c17c0bb05802bc109c20dd06b03375819a0bb0500274123f20da06a02dc14009904a7c83681b2099f907883a81d3740b6059ef83501700a004d82641290007883b81c80d006682c0153c80de068033c1940c60578213841be0d4067f5039016e0a9053f883bc1c80cfeae072ff06f835019ffa0e106e835b7c1a80cf04fed03581a9d40e607270030013c0980480087b41cfef81780bb055028013a08c04580eb5784a01fc0f803f01a80c803001780a40490007c83c41dc0d00548247f41f20f106782bc1230007d03a01b00c205e02e0160078020e0607d03d81980c803baa812808c00dc060029010006402c007ff06a033c16e0a004f821358955025c06e032013c07c03701800bc009bc0cf05f02dc13e09a0450213d81bc0d806a031817c0bb04f825811d74013c09801b805f81197438a05a02b5d005d027013003e01e00ec06402a00f8033901980c806282f01700b205202138419209904b0246e9027013009000a80438a0e706382f81700b70595e02c00f807002000f806803201600a58019e08003781840b004f0104b819e05102780f806002f01371419a09f04880c6e8046013809801c008002c008cd04f8274123dac1fc0fc04001e40ec06e034017807c038c8054029c13008904276a3a09abf2e87141c006a03301835019e0bb05b828013e084bf02000fe07d03701900bc05401b808803e012aa805e02e00f807801f00e806401c00c0027e83e41e20ee07403501a00cf0640314109ac4aa811e042015009e03e01b808003e004c680b605602a009204501f00ec06002f007702357955023c06102a00dc05e02000f8012f011804001e40e80490228080032014eac7030be039010007d03301900b604d,0x15eb1595154c14db1468141213af1359132a12e1128b125c122d120b11b5115110ee10bf10831054103c100d0fde0faf0f8d0f6b0f220f0a0e9a0e0d0db60d6d0cf00ca40c240bce0b410ade0a610a2209e3095608e608aa085e0807078b072706c30686062005f10564051b04f604aa045403bc032f02a50218018b00fe00800000))) else (if page < 17 then (0x2fd17442500ac05400e006002600472035019e0c5058028013a0918003f81d80dc06102f01600a003e00ef3f35785f81fc0fc07c01e00dc064030815007dcc0c8063825f5019e0c704f8274136084d621c5096019809a03b01800b4049e20ee07503a01c80d006602c01598d016c09e03f80ff2e83301900c502a8116000ff07703901bc0d405f02ef5881fc0de064027de023008003c81d80920450100067901a80cf066832c17c0b704200daf01600ae03e010007c03200e0046b032e87140e406a03301680adac40fa06102e815808bd58d5e0739401e40ce03701800a40497e015008003c812406002000cf6a32e87140fe07b03301900ade20e8070835c1920c60445f02f01760b2056827411603acba1c5070014409e011d621c507c81bc0c802fe046af070017c0a801fd5e11e070015009e03e01d808003e01d007554022805c0140098c00dc04001f00c80500116004001840b8058028007f2e87141980c8032eb103f817c0a804fd6217e04001fc0f206e02a013c07c037ba009e04e016c0370007f83f01f00ee07683901bc0db06602b3e01ee0e906c82db1c16c0a8053e582e81580abd6212e032013c07c02f015009803fac4ba0555d6211c030816407601d00cf6a3579740aab0007f03c81d00ae04f01f008003e0190076402a013009704482131413a091046821b7c1b60bc050027412974025c072037019009e03e01b80c005e02d0090013901a80d006783141600a004c8247901a80d006282c0140099048823b901a80d006282c014009d048823b301600ac05002701320910470228109dac1fc0f805b02000dc05e01f00e006e03200b65d0e282140cb6c06e033815c07c03801b80c806002f0076b10bc031410007f03c81a80aa04501c6b109b02d80b405902280f80700370197e83e41e20e4067833417755009e01f00780138a13a01f00f0076032015006ae9027813809003080873c18a0bb05802bc14009f04c821008b0007c83c41d40e405f02dc15e036d406782f81760a004f8213fc1fa0f9072035019e0be,0x176a16f716941617157d154e14f81485141513d6138a132612e7127612061197113110e510c0106910030f9d0f470ee40e980e4c0e000d730d340cdd0c860c470c080b880b490abe0a820a530a2409b1098c093309010877082e07f207a907020692062205b20535049b046903df035f02df0289024a01e6019a011d00ac00560000) else (if page < 18 then (0x1fe0e406782dc1600af04270232e87142c0080030814009e02000cf0235781840b405902280675784781c005402780f807602f010007c03b0007f83901a80cf05d827f2e974038a0e0030013c05e00f8e00f005602000e806401755038a11c030813407802000e805000d974ba01c508f02700bc03e010007c03200ecba1c5070017c09e01fec06002d012008003a019005e5d2aa071425c06e01f00dc06002f016803a6c0b601f00e006e02300b4001fe0e406a033c1760b7ff07c83c41c80d406782dc15fe20cf06282a4140099048e802c015e0a004e8244111c20de06b035017c0bb05b82c415c0ac050027412203a8003fc1e20e406a033c18a0af0568213c419e0af04e8264122084eac7032fd155025c0ac054019009e03e01800bc01c004da06a0324140099043f8833c18a0a0048823810bac0cba1c508003841bc0cf0500266000fe07d03c816009e03e01d80dff41e20e106f03601920a0d0054828012208e0464b40f406e03601ac09e04d0156c035416e0a004f82678a0f106a03401800af0500264123e20e406a033c18a0a90500244109e20d4067831415e0a004e8247c419e0a90500274123e20ec074033c15e091b70500264128091043cc8244114089e282b4122021e283801980c80600270130021ba009e04e018404374013c09c04c0086e80278130061010e3405b02b815006e02780f8070030012007c0119e0c505802b414009d048ce817406d03580f807803b0195540e284782300b602a013c070029010007c03a01b00cdd008c027813809802c00df2e87141980c8002ef02dc14009f04e82381170007d03a01ac07603001680a6aa04e817409f04e826c10803e01e00ec06402f0027c83dc1c80de06d833c17c0bb05b827c10803aff07203781b20d4068033c1980c5050027012208e8003fc1c20d8068031414197438a0cc06401a80cd780b003e01c008003e019009c001f20e706b8326000fd078833c18a0ad048e362aa02b813c04f00780131a155025c0ae05602a00fe04f01f0038009600ae04f01f00e004001f00c805001dabcba05550700183ab1cb42f80f107682b410007d03c80ef0017c0b704f8264123ac4ba012e04f01b80c803701800bc01c004,0x194518ef186f18161789173216cc167515f51568151c14bb142e13d71380131d12c7127111c0114210ec10380fef0f990f260eb60e600e170db30d6a0cf90c890c260bdd0b940b4b0b1c0aec0a880a490a0a09cb093108db087707c3076a072b06d5067205cb05340490043903ed038b034e02f7029e02110195015600d6008d0000) else (0x3fc1c80d4068033c1920c505b027813009104702275797401c006002b015003e01b00300138a0ff07883901b80d606783301900be05d82dc15a09e04e8244109ac0cba1c507c03c41c00d406002f81760b70548274123d58e065fa2aa04b81580a8032013c07c03001780135899742c00cc06402000f206102f015009e02000fff03f41f00f107603801a80cf062830015a09d048f6a3579974ba01c507c038013c098040014009e03e010007ffc1c80d4068033c1920c504b024411c089d6217c07002000fa07902b015007801be284001fe0f8078838419e09f048c001c80e106a033c18a09d0488213fc1e20e1067831415209104274038b955025c04f01f00bc05a02900276a38b9abcc6812e05702b015004f01f0013b51abccba6362e8071423c0fe057027813005402780f8040004e1068033c18a09f0488216000f607703781800bf05b02b813d0007f83b81c80e106a034019e0cc06482f811dfe0f707203841ae0d4068033c1920b605702a011c08804275638184741c808003e81e40c805b02680dc053abc2fc0e004001fc0f2064030017809e03e01beb032e871419e0b0056824411004cd6065d0e28580100079030817809e04c0106b10b003e01c008002f014004001df106782b413e099048eaf32e9740aaa1c50b003801800800100064025e20e405b82b415209104278839018a0bb05682a4122084e283841a00c005b82b815809f04e0264122084aa812e037013c07c02f01680a4009abc1fc06f032013c05f55023c05e02780f806e02000f8028009fe0f1070833c18a09c04c824411dfa0f1070833c18a0ad048f141e20e106782b413e09c048d540e282f81760b7056821003e01d00d80132e87141fc05f027807f2e974038a11e04e021409e03e010007ffc1e20e4070833c18a0b005682138a0ff078838419e0bb05bdd02aa81cf5884701c005602a00ec03a019db46af07f83e81c80d406782f816e05602a4e80d605b01f00f007602f00d5d2070828412201c00c7141f40e006f036c1a80cf06602f81760b204e022f8a0e1066830016c0b1057027c132091e0465d2aa07142c20e006a01b80a805002780f805e02000f803b8a0be05e02ec16e0aa04d7f839019e0bb05802bc109c508f03801aa0b804c822009e03e010007c01d974ba01c50b003e01c009e04c02000c20500278083901a80cf06282bc15a0a0048f2035019e0c505782a4140091e2837c1a80be05e02ec1700b7d6216004001840b00500278114041dc0d4068033c18a0be050027c123c80d406783141600a905002463c05e02780f805e02000f806bfc1a80cf05d828013e084d5e5d008f03801a809e04c015009e03e01b80bc041ac4ba011e08c0278130084027811407c03801b80839019e0b705802bc13e084,0x1f821ede1e5e1d851cd11c2a1b831adf1a1e1994191418a3183217cf174f16c215f4159e152d149513d7133d12a3123011a3113010e7104d0ff70f940efc0e890e3d0dbd0d4d0cf70c930c060bba0b3a0aca0a730a4e09e8095b08f708ab0806078806ba0663060d057504ce046b040803a4033102c1025e01fa01a400fd00560000)))) else (if page < 22 then (if page < 20 then (0x1fe0f1072038419e0c505d82bf579740aaa13a07f03f017403e01e00ef6016e09904a022010ffe0fd07c83841b209dff07883901c20d4067831414009d04265d0e285801c0080030815409e020cba1c508f038009e03e017808003e01ae046b032e87142c008003c818409e020d5e17807f03e010007903a01a80c805801c00df2e871425812807001bc0c003c01c00c005a0290126b10b004041fe0e0040014009e045010007758197438a17c0bc047023008003e81e407802000e8067fc1e20e4070833c18a0be05dff83f41e20e4067831417c0bbe046b032e87141fc0e0040013c07c037010007c03a00eed46b032e87141fc0e0040013c07c037010007c03a00ed6065d0e285e00fa079030817809e02d0148083581974aa81c508e01f407803801b80c005a029012008003a01900a6b132e87142fc0d504001fc0fa06e02780fb58197438a17e0b003f81c80e004001fc0fa04f01f008003bac42f80fc07c02000f405602280f003b97438a0850260122fd1744aa811d05602a0070030010006402800a00265d0e28354098048e8070235785f810007f03701900a804f01f00ef58197438a0f1077033c17c0a004feb132e955038a0e406a821010007f02f015009e03e01b808003fc507c03801700a004c8217811ac0cba1c50b003f81c0080027808003e01d8003fc1fa0f907883901a80c506002d8132084b002000fa06102c014004001dd6216007e0380100050027811404001df1067831416e0af054827fb585e01e20ee067833415a0a904001f40b0038fd078838419e09f04cdd02aa802fe01d60e906402a2020f1076839019a0b805b82c0152088ed617c07e03e010007a02e00f32e8330190061028813f4019c09e03e01c00c005e029012003bfc1e20e406782bc13e0910427141f00f106a030015e09f04c02478a0f106a030015e09e04c824404100078835019e0c806282e815e09804882278a0fd07883b81c20d406782c0122084d626342fd04b815c0ac054019009e03e01800132e955038a12e037013c07c03001780b405200eed46af32e955038a14e070019009e02f00f806c02fc08dda65d0e285801c00800278080033e20cf06482a413a0910476af07f038015c05f02a013c05dc5070835019e0cc064827c138098048f8838019e0cd06002b41380990488238041fa0f9078833413bf20f107703501a00c806282b4122084f807483901900c70546b12fd155025c12805602a013c04f02280f807003001780a4014004ed46af32e871425c04f01f00c005e02d014808803fac4bf412e05602a013c06402780f806002f0027141bc0cf05d82dc15a09f04d0213589974aa80cc064021010007903081780a804f01f00dc04001f0027f03e01e20ee07403801a80d006783141800b00426b10b003e010007d03081780a0020,0x1ff91f961f161ecd1e841e071d941d141c941bfa1b531ac61a1219af194c189817e4174a166f15e2152114a1146213bb137c12e2126f11a1114a10b010180fb40f340ede0e440dfb0dd60d9a0d1c0cb60c6a0bee0b8b0b1a0aa90a1e09a00906086c07c5074506ef0689060b0581054504c8047f03a402fd026301f2011700730000) else (if page < 21 then (0x1974ba01c502d007c0320170050013c41dc0e406f033c17c0af04882135881f40f206102a013c0920290104001e20ee076035018a0b004882135885f00fe07d03d01e40c205601e7140fa06e03580ec06e030017803b58197438a06e01d80dc05e02d014ff83e41e20d406782f81760b78003e41c20cf062827c13204ffd07c83c41dc0e8072034016fac0cba1c506782c012208c0446f02b413e09d04d026411c0848003fc1f20ee072035015e09fd6065d078833c16e09d04c82471b17e41fc0c005d02b813c03f8003f81d809e030017809803ffe0e7072036c1a80cf05d82df901a80cf06282c015a0a0048ff83601ae0be05b8264110036fa07903081780b805702800dffc1f20f1064828013c09904a4001f40f404d01800b404801dfa07903280c005a02a014809bfc1e20e4070835016e0afbe02000fa07903581340770007f83b81c80d405b827ffc1fa0f9078833c16e0999600c005e02d01200740170007e83c419e0c50548247a81d00e405b82c0152088d7064831814c09f048821fc419e0ad050026412208e8003fc1dc0de06a02ec16ff40be05e02ec16408b01d7e83c419e0cd04e8230117dc0bb05b82c015e08e0427141ae0be05c02dc1640a6ff07583901ae0cf05d82defc07f03c81b80c203700fc001e40920300148080033fe0d705f02dc16409901b7c83c419e0c904c821fc419e0b705782b413fe20eb06e033412208bff07e83c419e0b704fec027c1320910450212100fe07d03d81e40effa0f907883b81a00b0be01f40f40790308077001380980480184043abc1c007d02e815803b1c030813405a01d00cc001f20f407883601532001080780380180087c838418009f04efe83e41e20e905dfe030015809c01ef16358197438b8a0ac0540296e809e03b01b807c03a0198003fc1f40ee06a033c16fac438a17c0bc03c41c20d406802800fe07d03c81a00c805401e00e3f41e20e4070834015e0a9ed46af0bf02000fe06402a013c07c03b,0x1699162615b6154314d2145f13ee137b131812b4125111eb1188112410be10580ff50f920f2f0ecc0e6a0e070da40d420cec0c950c3e0be80b910b3a0ae40a8e0a3809e1098b093508df0888083207db0785072f06e6069d0654060b05c20579053004e6049d0451040703bd0373033702fb02bf028d025e020801b100d600800000) else (0x9703c41c80c004801b80c803e01800bc03e0100027e836c17c0bb0590274075ac41fc0fd07c03801aa0c5060027410007f037018409e04501f008003fac42f80fc07c02000fe07d03081700b205401e5f810808003f81f40f206e02f00fb2e87142fc0fc04202000fe07903701900bc03ee046b00e285801f80f806002000c205e02800838a0fd07883901a809f04e8264109d58e065fa2e8955025c0f105881b80c803e017803800955009a02d006801bf81f00f107703a01c00d006002c2aa04600b0037010006401a00a0036af097838010007f03c813c06e02f00cdf010007d03a016c07801b8c016008a038010006400b0007903081780a0038010006402c014d7067831c17c0b805b82c814e036ff06d82f81760b204e80ebfc19e0c505d828013e09df906d035016e09904a02235884780a804f01f00ec04001f00c803bb5197438a0e004001fc0c805402780f807602000cc001f20f1067831415e0a9e284001f80fb07b03c41c80d006783001740b705882b81580900427e83c41c80d406783141760b704f8210074036f907883b81c20d40678314160084fd07883901c20d40678314160084aa812c09404780bc04f02280f807803801800b4052024010007c0098d0afc13609704a016c0ae05402100dc04f02280f8070030aa807f03e81e40e406e03201780a802f01680a403e004cba1c50bf03f01f00d4066032010007f037013c07dabc25c072037019009e03e01780b405202200f8013811abcaa811e02a013c07c02000f806401c004e283fc1c80d4068033c1760b7056827411c084d6265d0b0033019008003f81840a805001000675784b80e406e03200f805e02d014808801c004e0617c07202000fe07d03a01c80cc06402680f3ab1c0caa812e032013c07c03b01800bc0099741980c803e81e40c204f022808003a019cbe16006281fc0fa06102a014009e04501065f0b0031410007f030814009e0450100066000f907b03781b40d405b82b815009901b6b10bf039010007f032015009e03e01bdf025808003e81e409a04501800b4053740aa811804e026006e02901000280097c09602000fa074026811406002d014f0235785e010007903a01840b405401bf141f20e406782f81760b70578298109ac4aa81c509701b807c02f01680a401dac42fc0d404001fc0f206402a00bc03fc80d4067833018a0a004882301140848003901c20d4067831413a099042013ed809e03b01c00dc04c02000f807402dac42fc0d404001fc0fa06402a013c07dac0cba1c503e81e40c205e0280074033abcba057e2aa84601c00790100067b583c41dc0e406f035017c07e03c7141ae0be05b82c815c0a804c821b5885f810007f03e81900a804f01f7141fe0d006783341760b704c823bfc1fa0f907883901b00d40628212000fa06102f014004001d00d0052aa046005202000f806402800a00255408c00fc07002900f8074036019,0x2124207f20291f411ea71e361d9c1d021c911bdd1b9e1b2e1abb1a3b19e4198d191018a0184a17f4179e171e16771620154714b0144013d012f51234118010d910320f980f000e660dcc0d320ca50c180b8b0afe0a7309f3097508f5087707f7077906f9067905fc057e050104810401038e031b02aa023701c6015600e600730000))) else (if page < 24 then (if page < 23 then (0x1c00c004f018003dfc0f806001f80f1800a804e00a0039f00c005401e00518009c0480070021800ba04800e8021800ae04800b80218009e0480078021900c00480120021f00c004801e0021f80c004801f0021800a804800a0021fc0c004801f80218009000980430013009000c004300120073008600240046010c00560240058010c00560260058018c0056027805801ee006002b80c002ec0057027805c01ec005702b005c02cc0057027005c01cc005702a005c028c0057026005c018f1072030010007c03c80bf58974438a0ff07e83c41c80e106002440f202fba00fd07883901c20c004882000f202f0107f03f41e20e4070830012208003c80beaa04b409a03f01e00e005202000f8074033c507e83e01e20e106f027c123ac038a0ff07e83c41c80e006002e815009103c80bc043fc0fd07883901c00c004882000f202f010eb12aa071425c0e406002e810007f03c80f805e02d014eb00e283f81a00c005d02b01500a004881e407c02fe283fc1fa0f1072030007e02feac7032aa071425c0c005d02b015003e01800bc05a026d620e406a031410007f03c816009e04501f00e0040019002dd008003f41a80c905d82781220840308086e802ec16e09e04882100c2021d6265d0e283f81a808504001e40c204f017808003fac4cbe1c5072035010007f03c818409e03e0105d02aa07142380fe07e83e01e20e006a030017c0bb05b82b413c091042018409a0200026b00e283f81c00d406002000fc07901f00bc04001fcba1c50b0035410007f03c818409e020fd07883ac19e0cd04e82471a87141800ba04001fc0f206101f0083ab1c0c25c0f106002c413c06e03200f805e01e0070013fc1fa0f1072033c18a0bb04ff101e20e40600203c416209101700a2fd03c416209101600a3f41e20ee07203841580a9048f56381839010007d03c81a407602f01680a7819ac02f817807f83c41800b004882000fa07902e00f006e02dd6208003e81d00c205602a014009e03b0106b104001f40f2076030814009e0380100066f808003e81e80c204d016e5f0b003e018a08003f81e40c2054028013c08a020e283f41dc0e406a03401760b704f82138a10007e83e41e20e406c035016e084d6265e0e285841c80c005d02d810007f03c8187589974ba01c50b003e01e20e4070027c10007f030814009e020,0x1ab11a751a3919fd19c119851949190d18d118951859181d17e117a51776173a170b16dc16a01664162815ec15b01574153814fc14c0146a13d0134312c6123911d5112110970fe30f3c0ed80e240d630cd60c700bc90b2f0a13096c08ec08960816076206ff06c20686063a05d7054a047c03ef0362030b026401e6016800ce0000) else (0x1800b605400d8051800b604e00d8039800b605600d8059800b604c00d8031800b605700d805d800b604f00d803d800b601b008f001740ac01d00b3001740a801d00a30017409801d0063801800a803000a3001740b601d00db001740ae01d00bb0017409e01d007b801800ba03000eb801800b603000dbe0180078011cc00e003101600a0021c00c003981830013809800e00630013c09c00f00730013c09800f00630015009e014007b0017409c01d0073201800ba02400eb201800ae02400bbf81f80c003f01f3f81c00c003f0183f01f00c003e01e3e01c00c003c0183e01800ac03c00b3201800ac02400b3f81800a803f00a3f818007e039fc03000f0073c005b01cc06d800ae03980bb0013c07300f7f030013007e00c7e030013007c00c7c030013007800c70030013006000c66030013004c00c7c03201800780247003201800600246002b013802c00e7f030013807e00e7c030013807800e70030013806000e7c03000f0013cc06002d8098036cc06002b809802ecc060027809801efe06002e80fc03afe06002d80fc036fe06002b80fc02efe06002780fc01ef806002e80f003af806002d80f0036f806002b80f002ef806002780f001efc06002e80f803afc06002b80f802efc06002780f801e,0xe990e5d0e210de50da90d6d0d310d020cc60c8a0c4e0c120bd60b9a0b5e0b220ae60ab70a6d0a3e0a0209c6098a094e091208d6089a085e082207e607aa076e073206f606c706980669063a060b05cf05930557051b04df04a30467042b03ef03b303770348030c02d002940258021c01e001a40168012c00f000b40078003c0000)) else (if page < 25 then (0x1fe0f107703901c20de06a02dc13fda818008003f81b80c805402780ec06002f00700135798d01fc0b605702a010007903b013c07c03000b003b8a0fc06002000fe07c01f00ec04001f00c803b1a83c41c80e106002dc13208404001f003f97c38a0f107082c00f9fc0c005d02d813c03f00fe5e06002e816c03f00ff141fc0f107703841800b003f01f32f87141e20e105001f2f008003f81e40e806701c00a758997c38a17c07c02000fe07d02b0077819974ba05550e283f01c808404001fc0f206402f00f804001f0077141e20e4070835016e09d04c8213b81c80cf05b82c015e0aa0427141fe0fc07c03c41c80e105b8264109c507f03541800b604f00ff58974013c09804001fc0fa07902f013c08a03e01b808003e00eee07203841a80d0067831417609d04c82138a0ff07e03e01e20e4070830016c0a004f0213f01f00f407203001740b605602a013809804a02138a10007203841bc0d4050026410974838a0ff07883901c209e048021004397c38a0ba04001f40f206101f00ec06e02100eeb10be02e810007d03c81c80cc064030815007c03b01beb10e283001740b605702000fa079030814005c020b082d810007d03c819c07c03b01be002e816c0ae05402000fa07903380f805dc507f83c41c80d405f82a414009f04e8264109ac4aa817808f01f40f206102f015009e03e01b808003e004d6255404001f40e806102a014009e03b010007c0360170026b12e804781800ba05b027813005402780f80400170077142f00c005702a00fa079030813005dac42c00f804001f40c2050027811404197c38a0f107202f814009fed45550605550600240021fc0c005b02b815803f0165550e28354181800ae04e026005c015d600cc06002b00fa06dcbc0c00480042aa83f018007caaa0e006001800a95541800ae017555060027003955418009e00f5550600260031c5060026010a018e283301900c005700bb8a0cc0640300150028e283801980c806001838a0fc066032018007ce006682f81700ae04e018003fc506763706065e31a83032e03038a04ec6a0c005d00eb2f030017403ac005b00d80278009e011807a7c07e01f80e806c01e,0x18d1186117ba1706166e15e11595153f14f31482143613d213521277120611a3112510ce10000f760ede0e3a0dc90d490caf0bfb0b540ae30a5909c10900083f078b070d068d0634060f05dd05870555050c04c0048e045c041d03eb03b903870355031802ce0284023a01f0018d0177015f013a0122010c00da00a80079004a0000) else (0x1dace066b132f197438a10007f83ec1f20f107703901c00d4067830016e09e04802000c2050027808002397438a10007c835416e07ef107203501800980480200023e20e406002d8120080008eb10b003301900c004001f40c205e028008358997c2c00c504001f40c205e0280114041e20e40708300120080008f142000ff07c83c41dc0e106002fc16c0ae04f0264120084e284001fe0fc07c83c41c20c806002a413c090d600f10720300120080008f8839018009f0480200023dac38a10007f83f01f20f1072030016c0af04f82678a10007f83f41f20f107703841800ba057024007c01eeac7030e284001fe0fd07c83c41c80c004f8274121ac41fc0f107203801800900407141fc0fd07c83c41c80e106a0240108078f1072030012008003cdfa2e895502fe0ac05400e006002d01000740320140026b12aa035010007f03e81900a804f01f008003e01d0027141c80de068030016e09d04801fc07e01f00865f2aa071410007f03e81e407c02000f8066000fa07402680b404001d00a65f0e285fc10007f03e81e403a019cbe1c50bf02000fe07d03c80ec04001d00a65f2e903c41dc0e4070835018a0b004e026010007f03e81e40c8054027811407c037c6c0b605701fc07e03bff07883901c20d406782ec13f97c38a0b603e81e407c03b01b80c005e00ee283fc1e20e4070835015e09f,0xfb10e610e080da50d4f0cc20c350bdf0b200a880a2f09d90932088007d9077306e8069f05eb0537049f041203af033c02af01a0015400f100640000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1629 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10163 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x8000000000000000000000000080000000000000000000200000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000018a02401100108001008000004001000100000002000180000000000100020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10164 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10164 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10164 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10164 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10164 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10164 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10164 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10164 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10164 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10164 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10164 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10164 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10164 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10164 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10164 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10164 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10164 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10164 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10164 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10164 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10164 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10164 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10164 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10164 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10164 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 29, refAt (1600+i.val)<10164 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1629) : refAt i<10164 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_19 : i<1216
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
      · by_cases he16_17 : i<1088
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
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10164, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1629) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10164, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1629
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87858d8021e18160087833c8021e0b020087835c8021e1932008785b68021e1826008783ed8021e0c2e008781248021e0fae008783ad8021e04f2008783708021e04ee008781508021e042e0087830d8021e138a008785b58021e08060087829f8021e08020087835f8021e0c0e008785b08021e0fb20087861b8021e053e008786518021e11ee008785b98021e16ea0087855a8021e056e0087816d8021e00ce0087808a8021e00fa0087804380a4e02da029380e380a4e16ee0293808080a4e0d560293814180a4e05920293820280a4e142e0293814780a4e052603ec8164c104c059302b70164c2dcc05930c2d0164c0df4059303810164c19a405930c110164c2da4059304c70164c0b340593028b0164c20440593069b0164c0b240b7901c786098071e0d9601c7813c8071e0fae01c786238071e113a01c785348118200af0c99002bc090400af0b6d002bc2c6c00af0c13002bc1f6c00af054f002bc30b400af0617002bc092400af07d7002bc1d6c00af0279002bc0a8400af0217002bc186c00af09c5002bc2dac00af06e1002bc104c00af0401002bc0df400af0381002bc1afc00af0679002bc30dc00af0c0b002bc1d4c00af0a99002bc14dc00af0a6f002bc09ac00af0b77002bc0a1c00af0b71002bc32ac00af02e1002bc1e2400af09ff002bc071c00af0037002bc021400af0b75002bc2d7400af05c7002bc0adc00af001f002bc15c400af005704054153e042e054f81208153e0826054f86168153e06fa054f81c08153e1636054f835f8153e0cf2054f830d8153e0c0e054f830b8153e186e054f864c8153e16da054f86098153e1816054f81508153e16ce054f864e8153e04a2054f83a98153e1936054f854c8153e14de054f81358153e16d6054f85bb8153e16e2054f804c83252042f0241010bc104c042f0c2d010bc0df4042f0381010bc100c042f0b1b010bc1afc042f0679010bc186c042f0607010bc185c042f0b61010bc1f64042f0c37010bc3264042f0b6d010bc304c042f07db010bc302c042f029f010bc2d8c042f02cf010bc153c042f0249010bc1f5c042f06e1010bc1d6c042f0277010bc09e4042f0217037cc15640df306b9037cc16040df305cd037cc09ac0df307cd037cc28740df30907037cc299c0df30c9f037cc2dd40df30b73037cc2dac0df302b7037cc17d40df3084f037cc2ad40df30a75037cc04540df306a3037cc18dc0df30815042f41736193205cd81208173616da05cd858d81736182605cd83ed81736185a05cd830b81736049205cd83eb817360eb605cd813c817360dc205cd81be81736070205cd8201817360d7e05cd833c817360c3605cd83038173616c205cd83ec81736186e05cd833481736181605cd86088173606f205cd82e681be6021e06f9808a81be60f1206f985b881be614ce06f985b981be60bea06f9842782bba0b9b0b1b02e6c302c0b9b024102e6c30b40b9b037d02e6c0e040b9b067902e6c16040b9b06b902e6c186c0b9b061702e6c32640b9b0b6d02e6c0a840b9b029f02e6c128c0b9b0caf02e6c0a0c0b9b0a8705b54085e1932021781208085e16da0217858d8085e1826021783ed8085e0826021782a78085e185a0217830b8085e0492021783eb8085e0eb60217813c8085e16c6021781508085e0c36021782008085e06fa021781c08085e0d7e0217833c8085e186e021786058085e0ea6021781358085e0b9a021781348085e101a021782fd8085e0022021782958085e086a021781418085e042e06f984fc81be60ba206f985b781be6195206f9800182da20b9b0b1b02e6c304c0b9b024102e6c30b40b9b0c9902e6c2db40b9b075302e6c09ac0b9b07db02e6c104c0b9b054f02e6c185c0b9b024902e6c1f5c0b9b075b02e6c09e40b9b06e102e6c09dc0b9b0b6302e6c0b3c0b9b037d02e6c0e040b9b040302e6c1afc0b9b067902e6c181c0b9b0b6102e6c1f640b9b0c3702e6c19a40b9b0c0b02e6c30440b9b037902e6c2dc40b9b0a1302e6c32040b9b0c8502e6c2ddc0b9b0b7302e6c32840b9b0b7502e6c17d40b9b084f02e6c2bbc0b9b0b6b02e6c0adc0b9b0a7502e6c018c0b9b016d02e6c1a8c0b9b05cd037cc20540a75054f81208153e16c6054f858d8153e185a054f83038153e06fa054f81c08153e0806054f81cd8153e0d7e054f833c8153e0c36054f830b8153e186e054f864c8153e16da054f85b28153e16be054f86098153e0fb6054f86058153e0542054f85b38153e193a054f84348153e1082054f83a98153e159a054f864d8153e04d6054f85b58153e0a9e06f985b881be6101a06f9800881be6013206f983c781be602f6048a82a7c09dc0a9f0c2d02a7c0df40a9f038102a7c21040a9f086902a7c2d8c0a9f02cf02a7c0e5c0a9f0b6102a7c1f640a9f0c3702a7c19a40a9f0c1102a7c0de40a9f037502a7c284c0a9f0b7702a7c1ea40a9f06f902a7c09e40a9f009702a7c02340a9f007302a7c2dcc0a9f0b7502a7c153c0e2301c70388c2d740e230c970388c12ac0e2301570388c1dcc0e2301ab028c41be604ee06f9861681be606fa06f981c081be610d206f9816781be6186e06f9833481be6182206f981bc81be6152a06f980c081be60f7206f985b981be60a9e06f980e381be6192e0b5c8120c326404830b1b0120c303404830ca50120c329c048304030120c14fc048303890120c1c4404830cad0120c156404830c9d0120c0a7404830cb30120c32dc04830cb50120c072c04830c0f0120c2144048303770120c0dcc0df101cb86098072e0fb601cb86068072e053a01cb865b8072e140e01cb83908072e0fae01cb851f8072e11c601cb811a8072e082e01cb81508072e0c3601cb83708072e080201cb85688072e03960241827180906155a0241812081fa210a30b1b0428c302c10a30c0d0428c32b410a30ca50428c329c10a30c990428c100c10a3053f0428c0e2410a30851065cc156419730c9d065cc32cc19730c13065cc1c44197307db065cc0a7419730cb7065cc32e4140d) (ReplayFast.packedGroup 3 0xb5d0043c2da4010f02d3064b4015e1636005781508015e1826005781208015e185a0057830b8015e0c36005782008015e06fa005781c08015e1932005785b68015e0fb6005786088015e06f2005781ba8015e08260057810b8015e0a9e005781248015e0fae005783ad8015e00ae008782ac8021e0b9a008781358021e010e02338404808ce061e0233852b808ce065a023380ff808ce08e6023384ae808ce0a860233811981f4203ff030f00ffc0c8c03ff0c1300ffc1f6c03ff02a100ffc2b4c03ff058300ffc1fac03ff073300ffc07fc052706c30149c1f84052705030149c0c1c08a5008781208021e0826008782a78021e185a008781be8021e07020087802b8021e0ab2008782e68021e04d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21786168085e0c0e021781be8085e0702021786058085e10d2021782018085e0d7e0217833c8085e0c2e021785b08085e0fb20217861b8085e0cd2021786088085e06f20217854a8085e0302021780438085e16e6021782fa82bba010f0c2d0043c1afc010f0c370043c19a4010f0c130043c0a84010f0c110043c0de4010f0a2b0043c26fc010f) (ReplayFast.packedGroup 0 0x85e04ee))))
def a0 : List (Nat × Nat) := [(43,0x1e20e406002d8120080), (67,0x38a17f078830016e0af04f824006002000e8064028010), (227,0x155038a13a07f83c41c80d406002fc1740b1057028013e09d04c824010803c01d80c805e004), (229,0x197c38a10007f83e41e20e406002dc132090), (255,0x7142000f907883901bc0d0066832015e0a004e8264120084), (267,0xe283c41800b7058827c12008003f81f407c02000e8064028010), (288,0x1e20e40600240100011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x373009cc199402730935009cc187402730615009cc304c027307df009cc015c02730213009cc1f6c027302a1009cc0dec0273037f009cc072402730a7d009cc2b2c0273046f009cc16ec0273026d009cc053c0273080d009cc04e4037f048b00dfc2f1c037f0bcb00dfc01dc037f013103114053e0e0a014f84168053e0d8a014f81c48053e070e014f81b88053e0262014f832f8053e0c46014f81598053e00ee014f840c8053e01aa048a809cc0b3c02730c13009cc1854027306c7009cc187402730c0b009cc0a7c0273037b009cc20340273048b009cc169402730035009cc01dc02730167009cc188c02730071009cc0ba4027302b9009cc0af4027302bf009cc211c02730683009cc095c02730555009cc10fc0273027d009cc14e4027301bb009cc198c0273071f03c6401861636006186098018600ae00618109801860fb6006186058018605420061814f801861822006180db801860332006184af80186121a006184d58018611860061813c8018608e20061839b8018604c200618030804e6181e013981be804e60c0e0139833c804e60d7e01398636804e6070201398201804e60ada0139829f804e60712013981c3804e610d201398420804e6152a013980c0804e60306013980c4804e6031601398083804e60762013985fc804e617ee013985ff804e606e601398646804e6106201398331804e60bea013982a6804e604ee081c8083c0df4020f03810083c100c020f053f0083c0e24020f03030083c0e1c020f064f0083c0b44020f01310083c1a3c020f08190083c16c4020f06230083c0ae4020f05f70083c0be4156d0061802b80186163600618609801860542006183ed80186036e0061810980186121a006184d58018608e20061839b8018604c20061813c8018612be00618461801861816006181bb801860a2e006182f58018606e6006183338018600c2010782018041e0a7e010781c48041e070e010783148041e026201078083804e6108201398311804e60c06013980a781d0a00c30b1b0030c015c00c30c130030c1f7c00c30b410030c26ac00c305150030c021c00c303770030c0dcc00c306670030c06dc00c302a10030c084c00c3095f0030c230c00c305eb0030c145c00c307db0030c243400c304710030c1cdc00c302610030c09e400c301990030c302c00c30c0d0030c0dec00c3037f0030c188400c309410030c01840273082d009cc0e2402730387009cc18a402730131009cc034c02730623009cc31ec02730183009cc09dc0273079f009cc2b0c0273081d04cb4021e16960bc68030c2c6c00c30c0b0030c303400c3061d0030c17d400c300570030c06dc00c302a10030c304c00c302130030c257c00c308c30030c147400c302cd0030c0dcc00c307db0030c243400c302790030c066400c3037b0030c0184010f09390043c198c010f051f0043c283c010f02b10043c01ac010f08e90043c0ad4010f006304ee401860f360061840e8018607260061813b80186039a00618252801860a3e006180308021e00ce008780348021e0e76008783de82bb200af0b1b002bc326400af0241002bc2db400af0c2d002bc015c010f0087009cc04e4037f024900e5404e6010e0139864c804e60482013985b6804e600ae01398190804e616360139820b804e6054201398609804e6185a0139830b804e60c3601398200804e606fa013981c0804e60d7e0139833c804e60c0e0139861b804e61816013985b3804e6193a01398128804e60ea6013983ef804e6193601398632804e614de01398135804e616d6013985bb804e616e20139864a804e604f201398049804e60136013985ba804e616e601398188804e6154201398402804e6037e01398361804e6040e01398372804e60fc20139856f81f42010f00570043c0904010f0c2d0043c0df4010f03810043c2c6c010f06bf0043c19e4010f061b0043c181c010f06170043c30dc010f0c990043c2db4010f0c130043c1f6c010f0c0b0043c3044010f03790043c0dd4010f0b630043c021c02730249009cc1f5c027306c9009cc238c02730a3f009cc2934027306e1009cc09e402730b73009cc223402730b75009cc2dc402730277009cc213c02730aff009cc019402730ad7009cc314c0f99008781208021e16c60087802b8021e1636008781508021e1826008786168021e0c2e0087830d8021e0802008781be8021e07020087835f8021e0cf2008783038021e186e0087864c8021e16da008786058021e16ce0087864e8021e04a2008783a98021e0fbe0087864d8021e04d6008785b58021e010e013985b8804e60a560139821a804e6101a0139810a804e6192601398289804e6152a013980bd8165a010f02410043c2c6c010f0c990043c30b4010f06170043c186c010f0b6d0043c0df4010f03810043c3274010f0c9b0043c2dac010f0c130043c1d4c010f026b0043c0a84010f07db0043c2b34010f07df0043c2d9c010f0b630043c015c010f03210043c105c010f0c110043c0de4010f03750043c284c010f0b770043c1ea4010f02170043c09e4010f0087009cc2dcc02730091009cc2dd4027305b9009cc1f440273089b009cc06ac02730549009cc261c027307b7009cc1184027306e503ee4021e1636008781208021e00ae008785b38021e185a0087830b8021e0542008786098021e0c36008783ed8021e1932008785b68021e06fa008781c08021e193a008785668021e0ea6008781358021e1936008785b58021e1426008785bb8021e042e0087813c8021e04ee008781288021e082e008782018021e0c0e008785b08021e0fb20087861b8021e0cd2008786088021e06f2008785158021e137e008784028021e010e013985ae804e616d2013981a4804e605a6013982f2804e60272023385ba808ce0b7202338550808ce0fa2023380df808ce0dca06c2809cc1a8402730c0b009cc0df402730381009cc19e402730841009cc181c02730869009cc1afc02730159009cc23ac027304ab009cc274c027301390119c13a40d29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1398332804e6126a01398310804e60c3a0139830a804e600ae01398609804e60fb601398150804e6053e013981bd804e606fe0139809c806fe0a2a01bf8006806fe128201bf8340806fe006e01bf801a806fe008e01bf8032806fe00ee01bf80a3806fe02ce01bf80bd806fe06b201bf832f806fe06e201bf80df808560cc60215810a8085e1696021780438085e173a021785be8085e1276021783628085e162a088a810ac302c042b0c0d010ac24d4042b0609010ac1884042b02e1010ac27a4042b0b9d010ac1e3c16f901bf8363806fe042601bf80dd806fe117e01bf840e806fe04ee0ac6809cc0e040273037d009cc303c02730517009cc0b3c02730b1b009cc302c02730c0d009cc0ddc0273) (ReplayFast.packedGroup 2 0x2730061009cc2c6c02730c13009cc1f7c02730057009cc1f6c02730c0d009cc0e0402730615009cc0df402730c0f009cc0ddc02730517009cc0dcc02730665009cc199c027307b3009cc04e4037f027900dfc29f40e59013981c0804e606fa01398607804e60a2e01398167804e6163601398605804e6181a013981bb804e606e6))))
def a1 : List (Nat × Nat) := [(43,0xf10720300120080), (48,0x7f03e01e20e407083501800b604f8260100020), (67,0x7e03e01e20e406002000f802f), (131,0xcbe17c0bc04d81fc0f8072031416c08003e81b80c805e02280f806e016), (156,0x35803f81f00f107203841a80c005b0260100020), (167,0x6af2e815541fc0f806782d810005e02780f8070037013008003e016)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85680c1c2c6c03070c0b00c1c30340307037b00c1c0dfc0307060900c1c155c0307062100c1c18740307061500c1c04ac03070c1300c1c015c0307021300c1c1f6c030702a100c1c0fa40307013100c1c2d2c03070ae700c1c1bcc0307030300c1c061c0307018900c1c1a3c0307099d00c1c1d2c0307028b00c1c2f6c03070c2900c1c23d40307098300c1c1f6403070277033f404e6059e0139802b804e6163601398605804e6181a013981bd804e606fe013981f4804e60aa2013981c3804e60e32013985e4804e60a7e013985a5804e601de01398201804e613e201398181804e60c4201398304804e60c1a013980a9804e602e201398397804e61546013984f7804e6152601398398804e60cc6013983cd80e4a00c30b1b0030c304c00c307df0030c01840273026b009cc04e403070183010bc085c048302150120c2fd404830b930120c026c17ed0215839680856042a0b8e810bc2c6c042f0c13010bc1f7c042f0061010bc09ac042f0139010bc060c042f0057010bc22dc042f0c0b010bc3034042f037b010bc0dfc042f0c11010bc085c048303b10120c2fd4048305170120c2ee404830bf30120c2e2c04830b930120c2fdc04830bfb0120c0dcc04830c0f0120c04ac048308b10120c0df4048306070120c19e4048306bf0120c22fc048303810120c2a7404830bff0120c060415810217858d8085e1826021783ef8085e00c2021781358085e0272021780c18085e00ae0217845b8085e1816021781508085e1822021781bc8085e042e02418201809060ada0241829f809060712024181c380906046602418607809060c0e0241830d809060cf2024183718090618da024184348090611860241841f809061082024181818090601a6024180bf809060d1e024183d98090606e6024181d6809060756024181d7809060c7e04088119c015c04670b1b0119c22dc0467026b0119c304c046703770119c1454046703730119c2d14046707b30119c22c4046708bf00694085e1636021786098085e0fbe021780308085e04d60217809c8085e03060217802b8085e116e021781508085e181a021781c08085e0c2a021781be8085e1186021786078085e06ee021781b98085e0f66021784588085e01a602178127825a203070b1b00c1c304c0307005700c1c084c030707db00c1c0a84030701c900c1c066c0307091300c1c0fc40307043f00c1c10ec03070a7d00c1c11bc030705bb00c1c20dc0307079700c1c1f840307030d036b404e600ae0139858d804e600c20139845b804e604d601398609804e60fbe01398109804e60fb601398605804e6054201398608804e612be013985a0804e6121a013984d5804e611860139813c804e608e20139839b804e604c201398069804e607620139828b804e617e601398602804e61716013985c9804e617ee013985fd804e617fe013981b9804e6181e01398095804e60cbe013981be804e60c0e0139833c804e60d7e013981b8804e6070201398359804e60d8a013980c08250a01a70b1b0069c304c01a70c0b0069c0a8401a7029f0069c303401a7037b0069c0dfc01a701390069c100c01a7053f0069c0e2401a703870069c0e1401a700d300c1c303c0307060700c1c19e40307086900c1c2aac0307084100c1c060c042f0189010bc062c020d00d381bb8034e0a2a00d380698085e0a3e021780358147202730b1b009cc304c02730c0b009cc30340273037b009cc0dfc02730381009cc187402730621009cc182402730a0d009cc0df402730c0f009cc0ddc02730515009cc0dcc0273051f009cc147402730087009cc25040273006b009cc0354027300d3009cc2e7402730bbb009cc0e2402730823009cc14fc02730795009cc06040273053502f44034e0c5200d380988034e01a60c7a806ac0ddc01ab051d006ac147c01ab02b5006ac145401ab006b006ac0fa401ab0551006ac0e1c01ab0719006ac258c01ab059d006ac01a401ab063f02a340186163600618609801860fbe0061802b801860fb60061803080356027200d58201803560a7e00d581c38035601aa0217813c8085e10de021786078085e0c360217853e8085e042a021785fa8085e01360bf6810ac0264042b009705aa40356027200d58201803560a7e00d581c380356071200d5803080356163600d586088035601aa0215810a8085e0762021785fa8085e0a2e021785fc8085e17ee021781b98085e181e021785a58085e10620c90810ac100c042b053f010ac0e1c042b0389010ac2c6c042b0c0b010ac3034042b0215010bc2d2c042f0b55010bc1454042f0c27010bc24d4042f0c0f010bc181c042f061b010bc19e4042f06bf010bc21a4042f06c1010bc05ec0f1102158201808560a7e021581c48085605a2021581c3808560ada021586058085605420215814f8085618220215818180856042a021781b98085e06ee021781d78085e181e021780958085e0c0e0217833c8085e10820217854a8085e0306021780c48085e0316021782d88085e020e021782fb8085e097e0217834a8085e02ae021783c08085e01ee0217827081df2042b0c0b010ac1994042b0667010ac20c4042b0775010ac3244042b0c0f028a40356080600d5829f80356070e00d5858d80356182600d5802b80356042600d5815080356182200d580e480356033600d582f780356159600d581c28035601aa021581d88085617ea0215828b8085617f2021581b980856181e021584188324201ab0b1b006ac0a8401ab0c13006ac015c01ab01bf006ac1f6c01ab07df006ac072401ab0213006ac066c01ab05ef006ac29f401ab046f006ac16ec01ab026d006ac100c01ab053f006ac2b2c01ab0385006ac0e1c01ab0c0b006ac0a7c01ab0c11006ac0de401ab0375006ac303401ab00d5010ac0dcc042b0377010ac303c042b0607010ac19e4191101bf80dd8230201ab0403006ac14fc01ab0387006ac04c401ab0c13006ac302c01ab029f006ac199401ab07b3006ac24d401ab0c5d006ac188c01ab00d500dfc060c15ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc310120c1d2c048308670120c03bc048306050120c0b1c048308f102fb404e606ee0139828a804e60c92013981b9804e602720bb280c1c018403070b1b00c1c085c03070c0f00c1c060c0a2d021786058085e06fa021781c08085e0806021782ac8085e0a7e021781c48085e1656038680c1c2c6c0307005700c1c26ac03070c0b00c1c0ddc0307051500c1c0dcc0307066700c1c04e403070183010bc100c042f0559010bc14fc042f0105010bc0e24042f0b4b010bc1bcc042f018902ae4060e1636018386058060e0256018386068060e06f6018381bf8060e07d2018383108060e0c12018382ab8060e0306021781c48085e0a7e021784ce8085e030e021782498085e09220217809d8085e027a) (ReplayFast.packedGroup 2 0x9cc2c6c02730c0b009cc0a840273029f009cc04e404830c0f0120c0df4048306790120c0e04048304030120c15640483053f0120c1ae4048303890120c0e1c04830b090120c0b44048301310120c025c0483010d0120c042c048301530120c2d3404830c270120c2d440483))))
def a2 : List (Nat × Nat) := [(48,0x1fc0f807883901c20d406002d8130080), (105,0x1fc0fc07c03c41c80c005b02b81580a804000f806e016), (106,0x38b9abcc680fe07c02b81580a804001f80fa06402780f806e004), (156,0x3f81f00f107203801800b6057027c13809804000fc06e020), (193,0x7f03e01e20e406a030016c09f04c020007c020), (223,0x7883841a80cf06282bc13a091), (266,0x1fc0c0057027807e037), (267,0xcbe1c507f03e01c80e006a020007c020), (281,0x31a03f81f00f107203841800b6057027813008003c80f806e021)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d81ab801f60506060e803ac000400eb0377003ac0dcc00eb0667003ac0b3c00eb07b3003ac199400eb024b003ac2c6c00eb0c13003ac1f5c00eb0057003ac1f6c00eb0c0b003ac0a8400eb029f003ac259c00eb0969003ac17ac00eb0663003ac2a5c00eb0c07003ac279c00eb095d003ac0a5400eb0623003ac01d400fb00770481400060a2a0001858d800061816000181bb8000606e60001833280006001a0001833380006059e000183d980006049600018609800060fae0001802b800060fb60001815080006181a000181c0800060c2a0001830e800060c12000181be8000612ce000184b4800060bd60001828e800060cc60001854b80006180e000184f38000612ba0001814a800060c460001803a8000600ee0001803e800060f3a00018319800060d02000182cb8000606a6000180008042601a201098084804e6003a01398453804e606b20139849680f6a011b00610046c092c011b0b1b0046c304c011b00570046c084c011b07db0046c0a84011b01c90046c27fc011b019b0046c06fc011b05ef0046c1fec011b04cd0046c236c011b09a50046c132c18ad0061802b801861636006186098018618160061815080186053e006186068018600c2008d80f68023603de008d80f9802360bfa008d830b802360806008d82b580236181e008d829f8023606ee008d828b802360712008d81c38023606e6008d8333802360272008d860c802361362008d807780236083a008d832b802360466008d813580236116e008d845a80236117e008d83938023608d6008d8505802360fce008d8603802360f5a008d804680946119e0251819580e1204670b1b0119c0a7c046702a10119c07bc04670c0d0119c302c046701ed0119c3064046709b10119c210c046705fd0119c21a40467027f0119c2104046706170119c303c046705170119c100c0467053f0119c0e24046701310119c0b44046703370119c0cd404670b250119c2c34046701870119c2c0c046703850119c12ac046702990286404e6163601398605804e6181a01398030804e60bfa0139813f804e608060139829f804e6070e01398420804e60c2e01398607804e606ee013981b9804e607120139828b804e618660139814f804e60542013980f9804e603da01398609804e600ae01398109804e60fb601398336804e618be01398332804e6139601398119804e604d601398458804e603920139846f804e60dce0139845f804e60f2e013982dd811ba00c30061009cc04e404a302510159c0acc05730bf5015cc2f840573003b05fc40ace04a202b3813580ace00ae02b3858d80ace054202b3860980ace00c202b3809c80ace007202b3843e80ace04ee02b3846080ace117e02b3814980ace116e02b3860580ace182202b381bc80ace042a02b3815980ae6181e02b981be80ae60c0e02b9833c80ae60d7e02b981c080ae6155602b982ac80ae6030202b9845780ae6131202b981d780dca056701390159c2c6c056702a10159c09440567026b0159c015c05670c130159c0184056700390159c2304056702150159c22fc056708b70159c0ddc0567013b0159c0dcc0567029b0159c1ecc01a500398608800e606f2003981ba800e60d32003985cf800e6175a0039801c82dfa05270b8f0149c2ecc0527003b05e4409460272025180308094600ae0251858d809461826025186088094604a2029385fa80a4e0a2e029385c980a4e181e0293830d80a4e042e0293813c80a4e01360293863980a4e0a4a029380e481fca04a301390128c018404a30b1b0128c304c04a300570128c084c04a302a10128c06b404a302790128c090404a302150128c072404a3019b0128c17bc0fe5024186398090617ca0241804682e3a035b0c1300d6c302c035b0c0d00d6c085c035b0c0f00d6c0ddc035b037300d6c1994035b066700d6c24d4035b013d00d6c06b4048304030120c15640483053f0120c0e24048301310120c1074048305930120c0334146501ad83d9806b60cce01ad8332806b6181601ad8606806b606f601ad81bf806b6035a024181c480906178a02418306825c2035b0c0d00d6c1824035b062100d6c1874035b0c0b00d6c0dec035b037f00d6c060c035b0c2900d6c2554035b080d00d6c05ec0915018386058060e0c1a041c809ec1994027b0c0b009ec3034027b037b009ec0dfc027b0387009ec2f24027b053f009ec25c4027b04030306404e600c20139802b804e6163601398605804e61822013984d5804e60272013d845b804f6027a018381d88060e0a2e018385f08060e1716018385fc8060e1726018385fb8060e17f6018381b98060e181e0183835c8060e020a018385a58060e0da6018383b08060e0f360b9a809ec04e4027b026b009ec015c027b0b1b009ec304c027b0199009ec1f4c027b09ab009ec0a84027b07db009ec084c027b090d009ec11c4027b01ad009ec10bc027b0261009ec09e4027b08d3009ec230c027b08b7009ec0184027b0c0b009ec3034027b037b009ec0dfc027b00d3009ec0a6c027b013b009ec303c027b037d009ec181c027b0679009ec0e04027b0403009ec1564027b053f009ec1cbc027b0389009ec0e1c027b0b3d009ec0b44027b0131009ec1acc027b0869009ec2d34027b0819009ec0624027b02bf03a5404ee1636013b8605804ee181a013b81bd804ee06fe013b81bb804ee0a2a013b828f804ee0a3a013b85a5804ee0712013b85be804ee178a013b829f804ee0f2a013b861c804ee0256013b8082804ee0806013b830e804ee0c42013b8506804ee12ca013b80c0804ee0926013b8248804ee0276013d809e8215a02730b1b009cc015c027309ab009cc018402730c13009cc084c027307db009cc302c027302a1009cc0a7c02730183009cc09e40273090d009cc06cc027301390120c145c04830be10120c2e2c04830bf90120c2e4c04830bf70120c2ff404830c0f0120c1ae4048300ef0120c041404830b4b0120c0404048302e10120c13f40483058f0120c0c0c048307c10120c03140bed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc13003ac018400eb0057003ac092c00eb096b003ac1f5c00eb0213003ac1f6c00eb0c0b003ac0a8400eb029f003ac303400eb0377003ac145400eb0373003ac199c00eb0665003ac1ecc00eb0001003ac100c00eb0831003ac14fc00eb0389003ac2d2c00eb0b47003ac01f400eb0969003ac01d4021306630084c19e4021306bf0084c0ac4021302e10084c1e24021306510084c00dc021301670084c1a54021304b504eb401f60ada007d8201801f61816007d8332801f6001a007d8167801f60542007d814f801f604a6007d80f8801f60856007d840b801f610da007d8338801f60bf6007d8245801f600ca007d80a3801f61102007d82c2801f604ee007d829d801f60872007d8142801f60516) (ReplayFast.packedGroup 2 0x7d8168801f606fa007d81c0801f60d7e007d833c801f60c36007d8609801f60fae007d8605801f60cce007d8332801f60f66007d8418801f60d6e007d8331801f60bf6007d83c4801f60562007d801a801f60c8e007d8341801f6114a007d812b801f60a46007d8073801f606a2007d8289801f612b6007d84ac8257200eb008d003ac2c6c00eb))))
def a3 : List (Nat × Nat) := [(0,0x35818d01fe0f107203841a80c005b02b813c09804000f806e020), (28,0x1c00c004f0270130021), (48,0x7f03e01e20e406002d8130080), (58,0x63407c03c41c80e106a030016c09804000f806e020), (62,0xcbe5d00e284001fe0ee07203841a80d006002d815c0a804f027013008e03c80f806e020), (70,0x1f00f107203841a80c005b02bc130080), (157,0xc680fe07c03c41c80e006002b81580a804001f007c037), (158,0x2e807141fc0f8070030013c09804001f807c020), (193,0x6b032e87140fe07903080dc03e019), (214,0x1c507f03e01c80e006a030013c09804000f806e020), (288,0x3f81800ba05b027807e037), (329,0x3f81c00c004f02600fc021)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92b0012c0094041f0c090107c2a14041f0b1d01c24045e181e011781be8045e07020117802b8045e1636011786098045e0542011780d98045e0f360117845f8045e15b60117843e8045e0a420117828e8045e18120117813b8045e039a0117837f8045e0a3e0117815a821ca00e306670038c0b3c00e30b1b0038c015c00e309ab0038c01d400e300610038c302c00e305150038c01c4022f0403008bc15b4022f0831008bc1564022f053f008bc0e24022f0b4b008bc03bc022f00c7008bc198c022f02b1008bc0b84022f0101008bc18f4022f010d008bc042c022f04b1008bc12dc022f060505744031e0a2a00c785a58031e06ee00c7802b8031e163600c786098031e054200c780d98031e117e00c7856d8031e10fa00c782f58031e0a3a00c7813b8031e039a00c7828f8031e166a00c7815a8031e00ce00c780348031e0b9200c783a08102200e30b1b0038c015c00e309ab0038c145400e306670038c0b3c00e300750038c018400e30c130038c302c00e302a10038c0a7c00e30c0d0038c0dec00e3037f0038c0fa400e303810038c185400e3061d0038c188400e306090038c0df400e300c70038c2f7c00e303890038c2f1400e3065f0038c14fc00e30c390038c19d400e3060d0038c0dc400e3099d0038c14c400e3010d0038c042c00e301110038c045400e301170038c05c400e3020f0038c198c00e302b10038c12e400e307b10038c1c7400e30c070038c2c7400e300870038c2a1400e302e10038c2b9400e300250038c0afc00e306d90038c0fdc00e300710128c0aa40f39020f80d98083e117e020f843e8083e04ee0ac68063c0e04018f037d0063c3034018f0b1b0063c1824018f06210063c1854018f00570063c26ac018f05150063c0ddc018f06670063c0b3c018f0c130063c0664018f00750063c0184018f07d70063c084c018f07db0063c302c018f02a10063c0a7c018f037b0063c0dfc018f0b4b0063c0a6c018f03030063c132c018f03a50063c0234018f06630063c1334018f02b10063c0b84018f06510063c286c018f02390063c032c018f00c90063c2f6c018f08f50063c1514018f00c70107c1f64041f039f0107c0a14041f058d0107c0c54041f046b0107c19c4041f03a70107c0f84041f0c070107c251c041f03a90107c0d74041f01e50107c147c041f03b30107c0d7c041f0c8f0107c0d84041f05550107c0d94041f027b0107c03c4041f05a10107c0f1c041f06010107c0dac041f03b901e740326181600c9830682a4a018f0c0d0063c0dec018f037f0063c198c018f0a1b0063c0b84018f029b0063c0e04018f037d0063c1824018f06210063c304c018f07d70063c302c018f0bdb0063c23d4018f05450063c1f64018f039f0063c0a14018f058d0063c19c4018f03a70063c0f84018f0c070063c0ea4018f035d0063c0794018f03b30063c0edc018f036f0063c0944018f036d0063c0f44018f00c90063c031c041f03cb0107c083c0799025181af8094606c2025181de80946078a025181e480946077e0251818980946062e025181b18094607820251815d80ed20197037b0065c0dfc01970a1b0065c0ac4019703030065c182401970c130065c302c0197029f0065c032c04a302510159c1cd4056705450159c270c056704fd0159c1de40aa9025181708094605de025181768094608fa025180b28142204730609011cc302c0473037b011cc0dfc047303e9011cc0e8c04730531011cc18341525008d81c08023606fa008d828a8023606ee008d802b802361636008d8609802361816008d815080236181a008d81bd802360366008d83cd80236117e008d856d8023610fa008d81c9802360bd6008d828e80236180e008d813b80236039a008d816d802360abe008d828f8023609fe008d80348141200eb0061003ac2c6c00eb0c13003ac1f5c00eb0057003ac084c00eb07db003ac0a8400eb024b003ac25ac00eb008d003ac01d40473026b011cc22dc04730897011cc11b404730233011cc0cfc04730839011cc1f44047307d5011cc1fc40473083b02da408ce12ba0432803ac023400eb0b1b003ac304c00eb0061003ac015c00eb024b003ac25ac00eb0c0b003ac0a8400eb0c11003ac303400eb00750119c0ec404670bf50119c145c04670bb90119c2fcc04670c050119c2e2c04670bf90119c2fdc046703730119c303c046707d90119c2d2c0467065f0119c0df4046706070119c186c046706790119c1afc046703710119c0e04046709670119c25a4046705fb0119c1b14046704030119c2ffc04670bfd0119c19c4046702e10119c0424046702790119c023c046709e706044042605620109860580426001a0109847780426006e0109801a8042600ca010985418042611e606ac803ac023400eb0b1b003ac304c00eb0061003ac015c00eb024b003ac25ac00eb02a1003ac01d4021302790084c279c0213007d0084c3024021300890084c022c16a9007d81bb801f60a2a007d81b9801f6012a0664803ac023400eb0b1b003ac304c00eb0061003ac015c00eb024b003ac25ac00eb0213003ac1f6c00eb0c0b003ac0a8400eb0c11003ac0de400eb0075003ec303c00fb037d003ec181c00fb061b003ec19e400fb0381003ec1b1c00fb0967003ec25a400fb0403003ec15b400fb053f003ec0e2400fb007d0084c0dcc021303ab0084c158c021303af0084c19c402130b4b0084c2d24021301090119c0034046705fb0119c04e4046705e10119c1dfc046704a50119c006404670bd90119c01940cdd01398609804e605420139813b804e600d60139849880eb2021303030084c2c6c02130c130084c092c021300570084c0a8402130c0f0084c186c021309690084c1b1c0213037d0084c0e04021306790084c1f5c021302130084c1f6c02130c110084c0de4021303750084c2f5402130bd70084c1a7c021306510084c1a54021305130084c0a140213058d0084c3024021309e70084c2574021302390084c0cfc021303410084c1f3c021303570084c08040421) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x718333801c6059e007180388045e181e011781be8045e0c0e0117835f8045e0702011782018045e0ada011784188045e0ab20117829f8045e0d72011781c48045e01de011784878045e022a011780a98045e02e2011780128045e0ce2011785a58045e0f72011785868045e0b0a011783cf8045e026a0117834a8045e0f0205208012c2c6c004b0c0b0012c0a7c004b0c0f0012c0df4004b03810012c1564004b06b90012c199c004b00ef0012c243c004b01530012c044c004b01110012c042c004b010d0012c19e4004b05810012c100c004b053f0012c15ac004b06bf0012c304c004b02a10012c3044004b03af0012c045c004b06630012c30c4004b05070012c12e4004b06d90012c1a54004b) (ReplayFast.packedGroup 2 0x22f037d008bc0e04022f071b008bc217c022f0303008bc0b44022f056d008bc100c022f0b0d008bc0a54022f0135008bc1164022f0781008bc0a64022f05f7008bc1424022f02c503c1401c616360071802b801c613560071803a801c600c200718605801c6053e))))
def a4 : List (Nat × Nat) := [(18,0x31a97401fe0f107203801a80c0057027c13008003c80dc05c020), (56,0x5d007c03c41c80d406002d813e09804000f806e020), (58,0xf807883901c20d406002d8130080), (62,0x634057027807e037), (70,0xd6063407f83c41c80d406002d815c09f04e82000fa03e), (99,0x75638198d0aa80ff07883901a80c005b02b813e09d04001e407c037), (100,0x6b032e87140fa079030817803a019), (101,0x358197438a0e004001f40f205f02b008003a019), (132,0x32e9740aa81c504e01b80bc03e01e00bc05202000f8074032004), (139,0xcbe17c0bc04601fe0ee072037818a0be04001f40f2064030816c0a004f02280dc040019), (156,0x17e8ba21c507f83c41c80e104200c405e029), (281,0x10007f83d81dc0de06002d815c09e), (284,0x702358197438a0e003e81e403a019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1181f48004600e2001181c480046175e001185c480046170e0011829f8004618720011800880316039200c580cd80316080600c584ce803160bde00c5830e803160c1200c580878031614fa00c584068031604f2067a8038c009400e300750038c018400e30b1b0038c304c00e307d70038c1f6c00e30c0b0038c304400e30c0d0038c0b4400e300710062c2d54018b03af0062c1454018b0b4d0062c2d5c018b08ed0062c0dcc018b0c0f0062c0044018b06b90062c0df4018b061b0062c19e4018b06bf0062c1c2c018b0ae10062c245c018b03810062c1adc018b02950062c04dc018b02c50062c043c018b01710062c100c018b048d0062c08cc018b053f0062c25b4018b024701c2401c6004a0071803a801c600c20071858d801c61826007183eb801c600ae00718109801c60fb600718605801c60542007180e4801c60336007182f7801c614fa0071848d801c604f200718065801c612fe00718196801c60e8a007180388031606e600c581bb80316181e00c586048031606fa00c58303803160cf200c5829180316070200c58201803160c9e00c582ac803160a7e00c5830880316070a00c580b88031618960c4e8038c2c6c00e30c130038c015c00e300750038c009400e300cb0038c095c00e307db0038c018400e307d70038c0a8400e3019b0038c084c00e301c90038c17bc00e30a7d0038c09e400e30c0d0038c1ecc00e300710062c03140ab100cb80cd8032e039200cb81098032e0e0200cb821f8032e032e04668062c199c018b00ef0062c302c018b06650062c23b4018b0c130062c192c018b05d10062c042c018b00cf048b401c6163600718605801c6181a00718332801c611da007183d9801c60cce0071802b801c61826007183ed801c60fae00718150801c6033600718109801c60392007182f7801c614fa0071813c801c6123600718168801c606f6007181bf801c607020071830e801c606fa00718603801c6141200718331801c61182007180cb801c60e020071812b801c612fe007181c5801c601e200718349801c60ba200718449801c60216007184a582032004b00750012c0184004b00570012c2c6c004b0c130012c302c004b02a10012c0a7c004b09ab0012c009400e305170038c2f8400e30b8b0038c2fe400e30bf70038c303c00e306b90038c0b5c00e300ef0038c2d2c00e3037d0038c19e400e303030038c0e0400e305810038c168c00e3090f0038c2c3400e301710038c0bd400e306a30038c01c4018b0bfd0062c0b84018b01010062c287c018b02fd01f6401c60366007183cd801c615b6007185cd801c6149e0be88012c2c6c004b00570012c26ac004b00750012c0184004b0c130012c1f5c004b02130012c1f6c004b0c0b0012c0a84004b029f0012c01c4004b02790012c2434004b01b30012c032c004b0c0f0012c0df4004b06070012c19e4004b06bf0012c0e04004b04030012c15b4004b05590012c14fc004b06b90012c1604004b03890012c0094018b0b370062c19c4018b0b4b0062c30f4018b03030062c042c018b011b0062c054c018b01710062c1c6c018b06950062c217c018b01170062c3084018b0bd90062c17d4018b02e10062c275c018b096d0062c0fb4018b02f10062c056c018b07090062c0314041f00d70107c1a8c041f00ab02fb400961822002581d78009606e600248065c015c01970b1b0065c0a8401970c130065c1f6c019702130065c09e40197090d0065c06cc019709ab0065c1f5c01970c0b0065c30340197037b0065c0dfc019703e90065c0ddc019705150065c0dcc01970b370065c0224019706670065c198c019700870065c0b3c019702b10065c0b84019700cb0107c2f7c041f03890107c2f14041f053f0107c30e4041f01010107c100c041f099d0107c1874041f06210107c1824041f060d0107c0434041f010b0107c046c041f05f50107c19d4041f05310107c159c041f06430107c12dc041f07b10107c0bcc041f06d90107c0fdc041f00d70107c0aac0f3900cb80438032e06e600cb83318032e05c200cb83338032e056200cb81678032e163600cb86058032e181a00cb81bd8032e06fe00cb83288032e143600cb80658083e1062020f82ac8083e01de020f831e8083e021a020f80858083e08f6020f825b8083e0c0a0ae88065c021c01970c0d0065c0dec0197037f0065c0dcc019706630065c199c019702b10065c194401970a1b0065c132c019703030065c0e94019702e10065c0b3c019700570065c2c6c01970c130065c0664019702130065c1f6c01970c0b0065c0a840197029f0065c0e04019706150065c1884019706090065c08e4019700cb0107c0df4041f04cd0107c0324041f0c070107c2f6c041f08870107c23d4041f05450107c1f64041f039f0107c0a14041f06710107c0e9c041f03e10107c0ea4041f035d0107c0ecc041f035f0107c083c04a30beb0128c073c04a309470128c147c04a30c8f0128c155404a303930128c09ec04a300f10128c1e7c04a306010128c0eec04a303b90128c0944055305a10154c0f3c06d5025181b38094606d2025181e180946062a03be8107c1884041f061d0107c199c041f037b0107c083c04a305550128c0e4c04a3079f05184083e0606020f83318083e05c2020f83338083e0562020f84ab8083e09f6020f825b8083e15ca020f80b182a9a00e30b1b0038c015c00e309ab0038c01d400e300610038c304c00e307d70038c1f6c00e30c0b0038c0a8400e3029f0038c304400e300710107c0dcc041f03770107c0ebc041f0c0f0107c0df4041f06070107c186c041f06790107c1afc041f03810107c100c041f056d0107c1564041f053f0107c19c4041f06b90107c1604041f03890107c2d2c041f03030107c30f4041f010b0107c0454041f01530107c05c4041f071b0107c1a54041f085f0107c2c3c041f0c090107c0794041f09070107c06cc041f01170107c3084041f0bd90107c1ee4041f02e10107c1e7c041f096d0107c0fb4041f0bab0107c03140e11) (ReplayFast.packedGroup 3 0x2a1003bc0a7c00ef0c0d003bc0dec00ef037f003bc0e0400ef0615003bc182400ef037d003bc1b1c00ef0c0f003bc0ddc00ef007d003bc0dcc00ef0905003bc199c00ef0665003bc1ecc00ef0035003bc011c00ef005d003bc019400ef00770067c051c019f08ed0067c239c019f065f0067c0dc4019f00710067c0314019f02770067c0734019f01cf0067c147c019f051d0067c2b1c019f02df0067c0ad4019f09df04f640316182600c58606803160c2a00c5836380316087e00c5853580316032e04668038c095c00e3097f0038c1a4c0715001180128004600ea0011803080046163600118609800460fae0011802b800460426001183ed8004618160011815080046181a001181bd8004606fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d1008bc0a84022f0b0d008bc04d4022f06a3008bc1e04022f015b008bc17dc022f0509008bc0b140f0500cf82ac8033e181600cf814f8033e0cce00cf83328033e01de00cf84768033e001a00cf83408033e021e00cf80a38033e0c7a00cf82c28217a00ef0b4b003bc0b4400ef0275003bc2c6c00ef0c13003bc015c00ef0213003bc302c00ef) (ReplayFast.packedGroup 1 0x22f029f008bc1c6c022f085f008bc1a54022f0c0b008bc1ae4022f0607008bc15b4022f0403008bc0c0c022f))))
def a5 : List (Nat × Nat) := [(8,0x3e01e20e406a030016c09804000dc05c020), (18,0x1f00f107203501800b604f8260100020), (56,0x34419742300ff07203501a00cf06282d813c098048823811207901b808003e019), (59,0x1ac01fe0f107203801a80c005b027813008003c80dc05e020), (98,0xd601c507003401800b004f0260122088), (101,0xf1070033c1800af04f0260122088), (103,0x6b132e974038a0e004f026010007d03c80dc05e020), (139,0xd6265f0e285f02f011807202000fa07903080dc040019)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc19000ac100c002b0c0f000ac109c002b053f000ac0ddc002b0517000ac0e24002b0373000ac0054004b08af0012c1994004b09850012c09e4004b007d0012c31c4004b01c903f940056181e001581bb8005606e600158333800560a2e00158168800560ada001582018005616360015860c80056181a001584518005600ae001586098005618160015815080056053e001584d680056183a001585a5800560bea0015800a8009604d60025845b80096116a0025828f8009615b60025845f80096180e0025860d800960bd600258044800961626076a800ac0c0c002b02d1000ac303c002b0377000ac0dcc002b0c0d000ac26c4002b0b0d000ac2acc002b0137000ac198c002b0b0f000ac06cc002b0adb06034004600ae0011858d800461826001181508004600ea001180088005604d60015800a800960072002584608009610fa0025813b8009600da00258012800ee175e003b85c3800ee00760bc48036c2fd400db0be10036c00ec17f10025858d800961826002581358009600ae0025801c80096117e0025845b8009605420025814f800961822002581bc80096004a006d82ac801b6115e006d81b9801b6075a006d8350801b60756006d81bb801b6075e006d8607801b61696006d82ce801b60d46006d831f801b600be006d80b5801b60e52006d8395817da004b0b1b0012c304c004b026b0012c015c004b00390012c22fc004b08b70012c302c004b0c0d0012c0dec004b037f0012c0fa4004b03810012c1874004b06210012c0df4004b0c0f0012c0ddc004b05150012c01f4004b03730012c147c004b051d0012c2d2c004b08af0012c0ad4004b0bdb0012c0e8c004b08870012c1674004b07d90012c19dc004b06850012c01a40c7d0015802b8005616360015800880056116e001581358005600c200158609800560426001583ed80056181600158150800561822001580cc800561356001584868005611a60015813c8005603ca0015846180056002a002581d8800960a2e002585dc800961716002585fc8009617f6002585fb8009617d2002585ff8009606e600258607800960fb200258012801b605ae006d815a801b61696006d8035801b61062006d835f801b60806006d8181801b61626006d820f801b60bea006d84d781a8a002b0011000ac09ac002b0b1b000ac0a84002b0057000ac304c002b0199000ac234c002b08c3000ac0184002b07db000ac084c002b090d000ac0794002b09ab000ac22dc002b0c0b000ac3034002b037b000ac0dfc002b00150036c0e2400db0b890036c2f0c00db0b8d0036c2de400db053f0036c100c00db06210036c19d414e5001580088005604d60015858d8005605420015802b800561826001580cc8005611a6001584618005600c2001583ed800560426001584868005603ca0015813c8005613560015845b8005600ea001586088005606f200158012800560ab20015800a801b61696006d8181801b600da007781b9801de075a00778350801de0756007781bb801de00d600778607801de18120077820f801de0b3a06a28036c2c6c00db00570036c304c00db02130036c0a8400db07db0036c09ac00db090d0036c09e400db01e50036c066400db08d30036c230c00db00150036c2d2c00db056d0036c100c00db0c0b0036c20c400db06d30036c031c00db081d0036c303c00db0c090036c09dc00db06bf0036c17d41905001586098005603320015845b8005604d6001586058005605420015814f800561822001585a980056075e0015828a80056169a001585f380056169e0015815a8005605b2001581b980056181e0015815b800560da6001581be800560cf20015835c800560f360015840e800560b02001582908005604ee0015800a801b60c6e006d8088801b60226006d80a9801b60dfe0872800ac0b44002b00f3000ac030c002b00c1000ac14ec002b05f3000ac04dc002b00150036c01ec00d9002580088009604d60025858d8009605420025802b800961826002580cc8009611a6002584618009600c2002583ed800960426002584868009603ca0025813c8009613560025845b8009600ea002581c08009606fa00258607800960a2a002585a580096167e00258046800960996002582668315a002300750008c018400230b1b0008c304c002307d70008c015c002302130008c1f6c00230c0b0008c0a8400230c0d0008c0dec0023037f0008c3044002300250008c004400ef03b1003bc2fd400ef0517003bc2f8400ef0bb9003bc2fcc00ef0b8b003bc2fe400ef0373003bc23b400ef0c0f003bc1f6400ef02d7003bc03bc00ef065f003bc0df400ef0607003bc186c00ef0679003bc1afc00ef06b9003bc128c00ef0371003bc0e0400ef06c7003bc1adc00ef0397003bc042c00ef010f003bc054c00ef0171003bc2a4400ef0403003bc0e6c00ef00770105c2fdc04170b4b0105c0c0c04170b0d0105c183c041702950105c0bd40417028b0105c1794041701170105c09e40417008f0105c116404170c090105c090c041705a70105c1f44041705190105c147c041701f90105c1e04041701cd0105c084404170b9b0105c082c0889011786058045e0d72011782518045e021e0117835f8045e0cf20117833d8045e0b2e011781aa8045e001e0117834a8045e004e03f6803bc015c00ef0b1b003bc304c00ef07db003bc302c00ef01c9003bc032c00ef0a7d003bc246c00ef0257003bc09e400ef0c41032540046004a0011803a8004616360011860580046181a001181bd8004606fe001181f48004600220077803b8045e0712011785d78045e170e0117829f8045e11da011780068045e133a0117808781a0200ef0011003bc009400ef0075003bc018400ef0b1b003bc302c00ef0c11003bc0de400ef0375003bc303400ef0b4b003bc01dc022f0559008bc033c022f0373008bc0ddc022f0c0f008bc19e4022f06bf008bc1ae4022f0581008bc2604022f010b008bc043c022f0153008bc05c4022f01170107c16bc041f0c210107c02541889) (ReplayFast.packedGroup 4 0xc300150030c015c00c30b1b0030c0a8400c300110030c06d400c30c130030c066400c302130030c207c00c302770030c234c00c307ff0030c09e400c308c50030c238400c3094d0030c302c00c30c0d0030c0e0400c3061d0030c188400c306090030c0df400c30c0f0030c0ddc00c305eb0030c145400c303730030c147c00c3051d0030c2d2c00c302b50030c0a6c00c3059d0030c009400c3060d0030c00ec00c309070030c023400c30c070030c198c00c30a730030c150400c301010030c034400c3011501a7400ee00ae003b8008800ee036a003b858d800ee0542003b8609800ee0332003b8469800ee0ffe003b813c800ee0426003b8462800ee0fa6003b8470800ee129a003b8069800ee08e2003b8130800ee0cba042e8012c302c004b0c0d0012c0dec004b037f0012c0fa4004b0c110012c0de4004b0bdb0012c0e8c004b0c290012c23d4004b07930012c1f64004b08d70012c01a40c7d0015802b800560022001580da80056163600158150800561826001580cc8005611a6001583ff8005604f20015810980056118a0015840f800560fa60015847080056129a0015862a80056137600158490800560496001581968005601a60015813081eaa002300570008c2c6c00230c130008c302c002302a10008c0a7c00230c0d0008c018400230011000ac09fc002b01ed000ac07bc002b01f3000ac1394002b05fd000ac185c002b0c33000ac228c002b))
def a6 : List (Nat × Nat) := [(8,0x3e01e20e406002d8130080), (10,0x1f00f107203841a80c005b027c100037), (18,0x5d00e283801800ac05401f40cc064030015007c03001780b4052004), (29,0x3f81f80f807883901a80c005b027c100037), (48,0x35803e01e20e406a030016c09f04001e406e020), (54,0x3801800b604f026006c021), (139,0x1abccbe5540e283801a808003081780b003e010007c03200e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37f0016c2904005b08e10016c207c005b051f0016c17ac005b051d0016c09dc005b02b50016c1674005b00150016c0354005b0c590016c23b4005b00250016c00b400830c070020c00ec008308b30020c0c3c008304df0020c22e40083043d0020c096c008301950020c0e4c0083072b0020c05ac0e75003b8605800ee0d22003b84ef800ee02a609508016c0ddc005b051d0016c147c005b0c0b0016c0a7c005b05410016c1e1c005b00690016c05b4005b0aa902aa4005602620a608005c304c001702130005c23140017026b04d44002600220009802b800261636000986098002618160009815080026053e00098606800260332000980da80026129a000984698002611c2000980048002e03da000b81998002e03de000b82fe8002e0c2e000b86198002e0cda000b860d8002e144a000b84218002e1146000b860c8002e0806000b82b68002e181e000b812c8002e084e000b829f8002e06ee000b828b8002e07ee000b81c48002e0a3e000b80208002e056a000b800580056183a001585a58005600d6001582fa800560ce2001582ce800560af20015831f80056009a001580348121200170c0f0005c145c001704030005c14fc001700570005c06d400170b1b0005c0a8400170c130005c0664001708d30005c302c0017029f0005c0724001709ad0005c201c001703870005c301c001708690383400261636000981508002600220009802b800261826000980da8002611c2000980cc8002611a6000984a68002604260009860580026181a000981bd8002606fe000983ff80026118a0009813c800260012000b81c48002e1716000b85c48002e1786000b85bc8002e0a7e000b800a8002e0806000b81c08002e0c42000b81be8002e0cea000b86078002e14e6000b86038002e03ca000b809d8002e0536003a8004c015c00130b1b0004c0a84001300110004c06d400130c130004c0664001302130004c207c001302770004c234c001307ff0004c09e4001308c50004c23840013094d0004c302c00130c110004c0024001703b10005c145c00170bb90005c2fcc00170c050005c2fec00170bf70005c2ffc001703730005c303c001707d90005c2d2c001702b50005c197c0017037d0005c181c001706bf0005c0dc4001703810005c1b14001704030005c19dc001700670005c01a40017073f0005c18fc0af10009802b80026163600098150800260022000980da800261826000980cc8002604260009840f8002604ee00098469800260ffe0009813c80026118a0009847080026129a000981348002604c60009812e8002618160009800a8002600c200098016800260ad2000982b5800260ab2000980218002616960009814d800260076000984838002600ee0009860480026181e00098628800260d7e0009864180026142a0009800580026001203d48021c00b4008704030021c14fc008700150021c1564008702d10021c015c00870b1b0021c0a84008700110021c06d400870c130021c0664008702130021c207c008702770021c234c008707ff0021c09e4008708c50021c23840087094d0021c302c00870c110021c2d4c008703af0021c145400870b4f0021c0dcc00870c0f0021c0ad4008706070021c19e4008706b90021c1604008700750021c241c00870be70021c0adc0087007b0021c0e1400870af10021c198c0087004f0021c04d4008700430037c216c00df007900374013e05b2004f82b68013e0806004f82bc8013e0bca004f802780306018200c383558030e022600c3808c8030e1152049a8060c0a0c018300e10060c144c018301f903a7401ee17ce007b85a7801ee0606007b8624801ee113e0578803ac2c6c00eb0c0b003ac00b400eb0015003ac156400eb0057003ac004400eb01b5003ac304c00eb0213003ac231400eb0515003ac303c00eb0679003ac160400eb06b9003ac181c00eb0c11003ac0ebc00eb0373003ac100c00eb053f003ac0a8400eb0199003ac234c00eb07ff003ac09e400eb07d3003ac11c400eb003b003ac0e1c00eb065d003ac2bc400eb0869003ac04c400eb042f003ac198c00eb01a3003ac21ec00eb00e10289400b600c2002d800a800b600ae002d858d800b60542002d8008800b6036a002d8609800b60332002d8109800b6103e002d813b800b611a6002d83ff800b604f2002d8462800b611c2002d84a6800b61816002d8606800b60702002d830e800b60c42002d8304800b606fa002d8607800b606ee002d82f5800b60a2a002d81b9800b60a3e002d828e800b61696002d816f800b6056a002d814d800b60606002d82ce800b60076002d8012800b6120e002d8046800b60c1a002d8603800b60cc6002d82af800b614e6002d82a0800b6113e002d8016801d60b3600758068801d602da0075852c801d6083608608030c005400c300570030c2c6c00c302a10030c004400c301b50030c304c00c301990030c084c00c3081f0030c09dc00c308d30030c1ffc00c302790030c231400c308e10030c253400c30c0b0030c018400eb0559003ac01d400f70b4b003dc0a6c00f70303003dc00ec00f70907003dc01dc00f70c0f003dc302400f70679003dc1ae400f70b0f003dc160400f70981003dc054c0e35007782b6801de0806007781bb801de0bd6007781b9801de0a3e0077828e801de10620077859a801de056a00778033801de00d2007782ce801de0d160077831f815e200eb0061003ac100c00eb053f003ac005400eb0559003ac015c00eb0b1b003ac0a8400eb0011003ac06d400eb0c13003ac066400eb0213003ac207c00eb0277003ac234c00eb07ff003ac09e400eb08c5003ac238400eb094d003ac302c00eb029f003ac304400eb0b53003ac0ebc00eb0515003ac309c00eb0b4f003ac0dcc00eb0c0f003ac0ad400eb0679003ac1afc00eb0217003ac1ae400eb0581003ac241c00eb0c09003ac313400eb0385003ac2bc400eb0663003ac1bc400eb0111003ac044c00eb0153003ac1bfc00eb0873003ac15f400eb05f7003ac18bc07ed) (ReplayFast.packedGroup 3 0x1030021c096c008706cd0021c064c008705e30021c09540087001d0021c00840087038d0021c30a40087092d0021c183400870a590021c0f6c008705ad03d8401061816004186068010611da00418006801060702004181be80106181e004181bb8010606e600418310801060c3a0041830a8010613c600418593801060262004183798010618ce004183aa8010602f60041800e824fa005b0b1b0016c015c005b00110016c0024005b000b0016c0e04005b037d0016c303c005b05150016c302c005b03770016c0dcc005b06650016c0034005b0b4b0016c0a6c005b007d0016c304c005b0c0d0016c1854005b06c70016c2834005b06090016c1884005b061d0016c084c005b02a10016c0dec005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f81bb8013e06e6004f83048013e0c42004f830e8013e05a2004f82f58013e0a3a004f83828013e0086004f828f8013e056a004f80358013e0076004f82ce80092008702e10021c302c00870c0d0021c23b4008703810021c0df400870c0f0021c0ddc008703730021c18240087061d0021c185400870c130021c0734008709530021c29ac0087) (ReplayFast.packedGroup 0 0x4f86058013e181a004f84768013e0702004f81be8013e181e004f828a8013e001a))))
def a7 : List (Nat × Nat) := [(4,0x3e01e20e406002d813e080), (5,0xe283c41a80c00578278132091), (10,0x8003f81e409e03701800bc04c01f), (22,0x1ac01f00f107203501800b605002000f2037), (29,0x1ac0cba1c504001f40f206102f00b4052020), (32,0x35807141fc0fc07203801a80c004001e407c037017808003e01d), (33,0x6b00e283c41c00c0056824411007d03c80f806e02000f807402400e), (39,0xd601c507883801800b605702a012208804001f40f203e01b808003e01d), (59,0x35898d038a0c005d02d815c0ac05402000fa07901f00dc06002f), (61,0xd620c005d02d815c0a804001f40f206401f00c005c02d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65002cc043c00b30167002cc12f400b309f5002cc184400b3034f002cc149c00b30635002cc0fb400b3096d002cc0b8c00b300cd002cc01ec00b3060b002cc029c00b307b9002cc09bc00b3005905ee401ee028e007b8032801ee06ee007b8327801ee0ad6007b82f5801ee0a3a007b803a801ee0b12007b8035801ee0ab6007b817f820ca00f30c0b003cc003400f302a1003cc0a7c00f30061003cc02940cdd00758032801d6021e007583d080d3a008b00190022c2d2c008b002d0022c15b4008b056b0022c100c008b0b1b0022c015c008b00110022c0024008b000b0022c304c008b02130022c302c008b02a10022c3044008b03790022c2384008b08210022c09dc008b01cd0022c013c008b007d0022c0254008b0045003ac303c00eb0657003ac308c00eb0b59003ac2f4c00eb0607003ac1afc00eb06a1003ac17d400eb0671003ac167400eb06a3003ac18fc00eb004d003ac01a40909004f858d8013e0542004f80088013e00ae004f86098013e11c2004f85a58013e0ada004f82018013e0012004f86058013e053e004f86088013e06f2004f8027801d60ab20075803a801e6181e00798303801e60cf20079835f801e60d72007984c4801e60b020079808a801e6029a007980b6801e60e360079834a801e610be00798250801e601d6007982fb801e60e56007983c0801e60b120510803ac15b400eb0403003ac0ddc00eb05eb003ac147400eb051f003ac0ad400eb02df003ac167400eb0421003ac014400eb004d003ac15e400eb068b003ac1ce400eb0169003ac04dc00eb085f031a4014605be00518529801460ce205d68023c147c008f051d0023c011c00a300650028c1a2c1311004f858d8013e0542004f80088013e00ae004f86098013e11c2004f85a58013e0536004f82018013e0a7e004f80048013e1816004f86088013e06f2004f802780146181e00518303801460c360051833c801460d7e005184c48014618b2005180c080146155603868027c2c6c009f02a10027c0044009f00570027c304c009f08e10027c2d2c009f029b0027c100c009f053f0027c15b4009f00090027c302c009f029f0027c3044009f03790027c3034009f03770027c17ac009f03730027c1474009f051f0027c1994009f08310027c0ad4009f00150027c1674009f03870027c3164009f02530027c07c4009f042b0027c205c009f09770027c2254009f0069031f40066005a00198201800660a7e0019858d8006600ae0019800880066001200198005800661826001986058006605420019814f800661822001985aa80066075e0019828a80066184e001981b980066181e0019830d800660cf20019835f800660d6e001982fd800660032004f81358013e037a004f80dc8013e0ab2004f83318013e0d72004f84a78013e00de004f80878013e02a6004f813c8013e042a004f80458013e0e1e004f86048013e0042004f84f28013e0a76004f838d80e1200330b1b000cc015c00330011000cc00240033000b000cc145400330c0f000cc1afc00330c11000cc0ebc00330373000cc00b400330c0b000cc186c003306b7000cc304c003306c7000cc181c00330c27000cc2d5400330403000cc14fc0033056d000cc084c003302a1000cc2904003308e1000cc207c00330b53000cc2d3c00330277000cc0ad4003300190027c09e4009f02150027c022c009f0c090027c279c009f09e50027c1564009f03850027c0b7c009f059d0027c010c009f05790027c1084009f08b30027c00c4009f030f0027c137c009f08b90027c0e34009f043d0027c02e4009f00510027c096c009f04f5024d4006600ae0019858d80066054200198609800660022001980048006600160019828a80066181e0019830d800660d8e0019810980066103e0019813b800661482001985a98006611c20019835f800660cf20019860880066075e001981b980066184e001985aa80066005a00198201800660a7e001983ed8006618160019814f800660032004f82ac8013e0d72004f8027801d6070a00758037801d6116600758187801d60e2e00758195801d6065a007580c7801d6087a00758413801d611aa007580fb801d6104a0075810e801d60422007581a3815ea00df05fb0037c1e2400df010f0037c184400df034f0037c1a1c00df00f302fb4013e169e004f815a8013e1826004f828a8013e181e004f830d8013e0d8e004f835f8013e0c0e004f86088013e075e004f81b98013e184e004f82b68013e0806004f816f8013e00f6004f82ce8013e0af2004f82108013e0086004f84598013e061e004f826f8013e1172004f81c68013e087a004f80288013e032a004f824d8013e1732004f80b581caa008706790021c302c008702a10021c0a7c008707770021c29ec0bed0019802b800661636001981508006618260019800880066001200198005800660a2a00198607800660c36001983638006604260019840f8006604ee001985208006616a600198470800660cf200198303800661822001981d78006606e6001985aa80066005a001983ed800661816001983ef8006618aa001983718006618da001981258006600f6001985c88006601a60019862d8006615560019800c8010e0cc6004380c5831a2005b0b1b0016c015c005b00110016c0024005b000b0016c304c005b0c0b0016c3034005b03810016c0df4005b0c0f0016c0ddc005b007d0016c1454005b03730016c2d2c005b06650016c0a6c005b000d0016c00b40087026b0021c0644008701bd0021c06e4008708ed0021c198c008702e10021c01040087004f0021c073c00870a6b0021c096c0087075d0021c010c00df051f0037c01bc00eb060d003ac040400eb0a59003ac0d3c00eb0759003ac1ec400eb0153003ac05c41621006f8170801be181a006f8304801be0c3a006f81bd801be06fe006f81f4801be0746006f8614801be00c2006f80a3801be02ce006f8588801be0206006f850d801be0aaa006f8072816fa00c30c0b0030c23b400c309f30030c0074127d) (ReplayFast.packedGroup 3 0x8b83848022e05e2008b817e8022e0a72008b806b8022e0d46008b8055817da00b30559002cc15b400b30403002cc304c00b30213002cc097400b30c0b002cc0a7c00b30291002cc303400b300590045c303c011706070045c186c011706790045c1afc011706b90045c19c4011706c70045c160401170c3d0045c043c011701150045c054c011701710045c1c6c0117085f0045c01ec011705f50045c1e2401170b1f0045c2f5c0117044b0045c0b840117025b0045c25b40e11007b8611801ee184a007b8006819ba00b30559002cc0c0c00b30c13002cc302c00b3029f002cc0ddc00b30373002cc199400b30831002cc198c00b308ed002cc0b8400b30101002cc175400b30079002cc00dc00b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5980de801660372005982ac8016600b2008b813c8022e042a008b803e8022e012a008b80448022e0fae008b86078022e1846008b85eb8022e1812008b84358022e0c0e008b833c8022e0d7e008b835c8022e0bea008b81708022e0202008b84f58022e0ce2008b82c08022e0baa008b808d8022e02e2008b834a8022e12da008b850f8022e07da) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x19800480066001600198609800660fb6001986058006605420019814f80066005a00198201800660ada0019800c8011616960045818180116008a00598135801660322) (ReplayFast.packedGroup 0 0x6616360019802b800660022))))))
def a8 : List (Nat × Nat) := [(12,0xf807883901a80c005b02000f2037), (33,0xd6265f0e283500fa07903080b4052020), (35,0xd625fa2fc047c1580a804f01e409e03e01b80c005e004), (39,0x1ac41f00f1072030016c0ae056028010007901f00dc06002f), (40,0xeac70303e81e40d804f01f00dc06002f01680a8052026), (48,0x32e955038a11e07000f806e02f010007c03a004), (55,0xd6265f2aa03e018a08404001e40c2054028013c08a03e01b808003e004), (58,0x8f833c10006102f017009e03e01800bc04c020), (60,0x6b132e955038a11e070015807c037017808003e01d), (61,0x358955423c0c004f02700ac05402780f805e020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3770053c1474014f03730053c199c014f02d30053c1454014f00190053c147c014f02b50053c01ac014f06650053c0034014f00c10053c2d2c014f06090053c1884014f061d0053c1d5c014f00a70061c1554018708ed0061c1a44004900c1808f826ba01730c0b005cc00340173006b005cc0dec0173037f005cc250401730935005cc02e4018303eb0060c2ae40183092d02ec402e600d600b9815a802e6030200b98033802e600d200b9857b802e60c7e07c68053c0e04014f037d0053c303c014f05150053c2c6c014f0c0b0053c0ddc014f03730053c1994014f000d0053c0a84014f00570053c304c014f0c0d0053c1854014f08c30053c1474014f00190053c147c014f006b0053c0ad4014f0b4b0053c0c0c014f06670053c1824014f06210053c1874014f029f0053c0dec014f037f0053c3044014f07570053c1554014f01290053c0174014f008b0053c198c014f09f70053c2504014f09350053c122c014f00a7005cc258401730387005cc1044017309b9053f4029e128200a780068029e05be00a7855f8029e0a7e00a781c38029e0aea0ac48045c0ac4191d005d802e8022e02ce0aa88027c3034009f06150027c304c009f07910027c1eec1671001980e682972002303810008c0df400230c0f0008c0ddc002303730008c199c002300570008c2c6c00230c130008c3034002306150008c1b1c002300090008c084c002307db0008c0a840023029f0008c0724002307f50008c26ac00230a390008c318c002308c10008c24540023043f0008c1b54002302790008c199400230c070008c09c40023030b0008c22c4002306630008c147c0023025b0008c0b64002306d70008c0ac4002307af0008c108c0023038b0008c0afc0023002f0008c05140f050009802b800261636000986058002605420009814f80026181a000980088002600120019800c8013e04fe004f80f68013e03de004f80f98013e0bfa004f830b8013e1866004f84518013e0806004f86078013e0a7e004f81bb8013e0a2e004f81c48013e06e6004f83328013e0bf6004f80458013e00fa004f80278029e04d600a780de8029e130a05588027c2c6c009f00190027c185c009f0c0f0027c0024009f05170027c0044009f027f0027c0a7c009f02a10027c07b4009f01ef0027c07cc009f0c0d0027c17f4009f0c330027c100c009f053f0027c0e24009f03770027c0dcc009f06650027c022c009f007d0027c3074009f00570027c304c009f06c70027c2384009f0a410027c1474009f004f0053c01ac0a3d008b858d8022e1816008b82fd8022e181e008b828b8022e181a008b84518022e00ae008b86098022e0542008b80e48022e00b2008b81358022e037a008b82ac8022e130a008b813c8022e0fe60c70802cc236400b301c9002cc1b1c00b30213002cc1f6c00b308e1002cc290400b3043f002cc1b5400b3081b002cc063400b3030b002cc112400b304d3002cc0d2400b3034b043840066001200198008800661636001986098006600ae00198109800660fb60019860580066053e001986088006600160019800c801660762005985fa801660a2e005985dc8016617e600598602801661716005985fb8016606e60059800680166181e005983ec8016616960059832f8016606fa00598303801660c360059833c801660d7e005981818016606e2005981c0801660d8e005982fd801660d8a005982018016607360059802c8022e04d6008b80de8022e0372008b85f08022e17fa008b835c8022e05c2008b80808022e129e008b80878022e030e008b80b88022e0b56008b854e8022e143e008b81f68022e04f2008b85c98022e0532008b817e8022e0fae008b83fb8022e0d46008b81c88022e0512008b82678022e0a52008b81a08022e0eb2008b81088022e0a72008b810082e6a00b30b1b002cc015c00b30011002cc002400b3000b002cc006400b30bf7002cc2ee400b307d9002cc302c00b30517002cc303c00b30607002cc0df400b30381002cc100c00b30671002cc301400b30bf3002cc304400b303b1002cc0dcc00b3065f002cc0dc400b306c5002cc2fd400b30679002cc17ec00b30c13002cc186c00b306c7002cc2e2c00b30b4b002cc0a6c00b306bf002cc003400b30213002cc0a8400b30379002cc238400b30821002cc290400b3051d002cc09dc00b3051f002cc0ad400b30ac5002cc0b7c00b30b93002cc316400b30be1002cc010c00b308b3002cc0c3c00b30045002cc235c00b3008f002cc302400b304df002cc22e400b3038d002cc10f400b3004b002cc096c00b30195002cc126400b30521002cc05ac0e550045815a8011600ce00458034801160e7e0045831f81a8a00330b1b000cc015c00330011000cc00240033000b000cc304c00330c0b000cc0a8400330c0d000cc0dec0033037f000cc0fa400330551000cc1f2c003300190022c0e24008b0b890022c2e1c008b053f0022c30e4008b000d0022c0254008b04030022c0e04008b061d0022c1884008b06090022c2834008b037d0022c19d4008b063b0022c303c008b0045002cc09ac00b301bd002cc06e400b30bc5002cc2e8400b3060d002cc1e1400b309e1002cc247c00b30065002cc2bcc00b3077b002cc091c00b307f9002cc291c12c50045800c8011607120045829f801160806004581c08011606fa004586078011606ee004581b9801161636004586058011600ae0045800880116001200458005801161712004586068011606f6004581bf801160c420045833a8011618260045830a801160d8e00458506801160c120045830e80116170e0045804a801161872004581098011605420045847080116104200458520801160bd6004585bc8011604ee0045828f8011612c6004581668011614e60045815a8011600ca004580338011600d20045860380116115a0045827b8011604ae004582aa8011617520045821e8011604b60045839d80116178e0045801680116178a0045809d801160f0a0045812382cc2005b07df0016c08641199) (ReplayFast.packedGroup 4 0x31e070200c781be8031e180e00c781888031e181e00c781bb8031e06e600c7858d8031e054200c786098031e0fb600c7802b8031e042600c784868031e0cca00c7828a8031e181a00c7830a8031e118600c7828e8031e003200c7828f8031e00d600c7815a8031e169600c781818031e0c1200c783108031e181600c781bd8031e06fe00c781f48031e0eae00c782aa8031e071600c780948031e011600c783318031e018600c784768031e0ebe00c785ed8031e0a3600c781d18031e179200c783ec8031e073600c7856e8031e0ce200c783e88031e050200c7851a8031e125200c781c88031e053200c7831f8031e009a08c88061c0c9c0187087d0061c1b1c018700190061c084c018707db0061c1f7c018709690061c2374018702310061c07d4018702110061c2154018705010061c0674018707c9036b4029e070200a781be8029e181e00a780088029e0a2a00a7858d8029e054200a7802b8029e182600a786068029e0c2a00a784618029e06ee00a7828e8029e003200a7828f8029e00d600a7815a8029e169600a781b98029e0cce00a781698029e0c1200a783108029e0c3a00a780048029e042600a786058029e009e00a783328029e001a00a7805c8029e018200a780538030e115e00c384588030e13ee00248053c2c6c014f0c0b0053c0a84014f00570053c304c014f0c0d0053c1854014f08c30053c0e04014f037d0053c303c014f))
def a9 : List (Nat × Nat) := [(4,0x1f00f1072030016c080), (8,0x1ac01f00f107203501800af0500260100079), (12,0x7883901a80cf06282b4140091), (22,0x7e83c41c20d40678324140099), (34,0x65f0e284bc0fa07901800bc05a029), (39,0xd601c506a03401800b705602a014009f04881e407c02f), (44,0x3c41c80cf066031416c0af0500264122084), (46,0x11f04001f40f204d02280c005a029), (69,0x4001f40e804d016808003a019), (83,0x1ac01f00f107203501800a004c02000f203e), (92,0x32e974038a0fe07c021010007d03c819007c02f01680a403e004), (96,0xf206702780f807003001780a404800e), (97,0x7883901c20d4067832418a0be05d82dc15c0a004e824410803a), (99,0x1ac01e20e406a030017c0b7057028010007e03c80e8040019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd18068803ce075600f381d6803ce00d600d28072c1f7c01cb02130072c1f6c01cb024b0072c225c01cb046d0072c226401cb02090072c1fc401cb033d010840356169600d5858d80356054200d586098035600ae00d5800c80356181600d5814f80356182200d581bc80356181a00d5843e80356117e00d5813b8035601a600d583338035601aa00e581298039603e200e58215803960c3600e5840b80396183600e5860780396134600e585188039600d200e580b680396178200e585548275201ab0b1b006ac0a8401ab0c13006ac015c01ab0019006ac2d2c01ab08bf006ac21f401ab0277006ac034c01ab09f700684034e181600d386088034e06f200d381b98034e075600d381d68034e06ee00d386078034e0c0e00d3835f8034e008a09888068c302c01a304030068c14fc01a303870068c04ac01a30c0d0068c199c01a308310068c199401a30c910068c003401a309350068c303c01a30af70068c0ddc01a301810068c147c01a30a9f028e4018e1636006386098018e0fbe006385a58018e0536006382018018e0a7e006382b68018e05420063802b8018e0032006381098018e0fb6006386058018e1822006381bc8018e03320063834b8018e18fe006384af8018e0e7a006381328018e070e006384618018e019a006385078018e00c600d181b980346075600d181d68034606ee00d1816a80346181e00d18604803460c0e00d1833c803460dde00d1858980346031200d180c58281200c70c0b0031c04ac00c706670031c20c400c706630031c0ac400c700d10031c018c01a70b3b0069c147401a70bef0069c0ddc01a70c0f0069c32341915006380318034e030200d382d98034e10820af68068c0ac401a3051f0068c2fc401a303770068c303c01a30c8d064540336042600cd84af803360fbe00cd80cc803360d2e00cd83cd80336114200cd843e8033612d200cd80d38033610ea00cd8196803360dae00cd81188033610aa07d08063c2c6c018f02a10063c304c018f00570063c0024018f00a70063c0044018f02130063c1f6c018f0c110063c0ebc018f03730063c031c019b02790066c2434019b00d10066c22bc019b08b10066c03340ab100d1858d80346054200d186098034600ae00d1800480346014e00d1828a80346181e00d1833c80346002200d18605803460fb600d1810980346018e00d1813c80346121a00d185aa803460bf600d1830d80346118600d185a7803460c0e00d1860880346075e00d181b980346003200d185a980346184e00d185a680346080600d1829f80346053e00d186068034601a200d382ac8034e0d7200d380218034e122e00d382ed8034e070a00d380868034e0bee00d3850c8034e16a200d3805a8034e172200d3812381b22016b0153005ac042c016b00ef005ac17ec016b0279005ac0e5c016b056d005ac100c016b0093005ac3024016b0311005ac2bf4016b0519005ac03cc016b00b50069c009c01a704ed0069c166401a7015f0069c102408a1002780198009e004e00d382b78192a01a30b1b0068c0a8401a300570068c304c01a305150068c303c01a3061b0068c230c01a30b4f0068c2d3401a302d70068c006401a30b530068c0a7c01a30c6d0068c0c0c01a300cd0068c2d4401a30c310068c022c01a305f70068c03c401a300030068c1d4401a30143024140336163600cd815080336182600cd83ed8033600ae00cd81098033604f200cd84868033616aa00cd828a80336181e00cd830d80336082e00cd84fb80336172200cd80498033601860c088063c2c6c018f02a10063c015c018f0c130063c1454018f0c0f0063c186c018f08c30063c2d3c018f06c70063c19e4018f06070063c3044018f03af0063c0dcc018f00190063c2d4c018f0b4d0063c084c018f0c0b0063c0a7c018f00c70066c033401a308af0068c22c401a305590068c21f401a309f70068c31b401a302770068c2e4401a303030068c1acc01a3017f0068c062401a3018b0068c1d4401a30aa502fb40336163600cd828a80336181e00cd833c80336181600cd86098033600ae00cd810980336054200cd800c8033616a600cd830d803360d8e00cd846180336169e00cd80638033616aa00cd82fd803360d7e00cd860880336075e00cd81b9803360d6e00cd861380336181a00cd81bd8033606fe00cd8066803460ab200d180778045a019b0b1b0066c1454019b0c0f0066c186c019b0c270066c304c019b00570066c084c019b02a10066c1f7c019b0c6d0066c3244019b0b910066c24bc019b09f70066c092c019b0be70066c2d44019b046d0066c0a1c0ec500c7828a8031e181e00c7833c8031e0c3600c783038031e05ae00c782018031e0a7e00c782b68031e182600c786058031e0f2200c783dd8031e0fa600c7834b8031e17ce00c785c88031e04ca00c783778031e10d200c784208031e030a00c780c48031e0b9600c783518031e081200c780968031e08a200c7837481e62014f00190053c084c014f07db0053c0724014f019b0053c244c014f08c10053c0fc4014f043f0053c1b54014f06db0053c318c014f01c30053c0c2c014f06d70053c10b4014f07030053c11e4014f09b7045e400461636001181508004618260011802b8004600320011800480046082e00118109800460fb60011860580046181a001181bd8004606fe001181f48004607020011830a800460c42001183048004606fa0011846180046072a001186078004606ee001181b9800460a3a0011833380046002200a7828a8029e169600a7828f8029e014e00c7813c8031e121a00c783328031e011e00c7804d8031e180e00c781888031e018e00cd845780336116200cd806180336052600cd85ed803360a3600cd81d18033615ba00cd83ec80336073600cd83e8803360a1e00cd833880336050200cd851a80336125200cd81c880336053200cd831f80336024a00cd802680336016e04f08061c21f4018702130061c25a4018700c30066c08bc019b032d0066c087c019b08650066c065408bd) (ReplayFast.packedGroup 3 0xd1814d80346141e00d182b680346080600d18605803460cce00d183318034601a200f3806a803ce0c0e00f3833c803ce191a06b2806ac0c0c01ab0c0f006ac301c01ab055f006ac056401ab03e7006ac174c01ab012d021040346181600d1828f8034617e200d181bb80346181e00d1864681bba00c70b4b0031c2c6c00c702a10031c304c00c700570031c006400c702130031c302c00c70c110031c0de400c70c0d0031c018c01a300d50068c034401e702530079c186c01e708170079c0fc401e70c0f0079c09dc01e701cf0079c034c01e709a30079c199401e70065049940346169600d1858d80346054200d186098034600ae00d1800c80346182200d181bc803460d8e00d184618034601ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29b0024c100c0093053f0024c15b4009302a10024c015c009300190024c084c009307db0024c302c00930c110024c0de4009301990024c1a5c00930c7f0024c257c0093073d0024c0334009302650024c0e1c00930a0f0024c04ac009300d10024c0dcc009303ad0024c0ddc009300d50024c3024009300490079c056401e706ef0079c06140815) (ReplayFast.packedGroup 0 0x930b1b0024c304c009307df0024c2d2c0093))))
def a10 : List (Nat × Nat) := [(8,0xd600f807883901a80c00500260100079), (19,0x1550230079030816c07e029010007c036019), (36,0x1ac41e20e407083501800b7057028013e09804001e407c02f), (49,0x1ac41e20e407083501800b7057028013008003c80f805e020), (83,0x1f00f1072035019e0c505b82bc140091), (90,0x1ac4c6a5540b083f41c80d406002dc13a08003f81e40c806102a013c09a03f014808003e019), (97,0x7883901c20d4067831417c0bb05b82b814009d0488210074036), (99,0x1f00f107203501800a004c02000f202e), (104,0xd625d00e283901a80c005d02b815809c04c02000fe07d03c81b807c01a), (105,0x358974438a0c005602a013c07d03c80f806002f), (106,0x3ab1c0ccbc0c005d02b815808003f81f40f206e01f00f005a01a), (114,0x3fc1e20e4070835019e0c5050027012208e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x331000dc0cbc00370009000dc105c00370213000dc1f6c00370c0b000dc0724003707f5000dc28e400370c63000dc2404003706d5000dc23fc003706f5000dc09e4003701c3000dc301c0037030b000dc1994003706b7000dc096c00370935000dc0f7c0037001b0018c198c006308b10018c23bc0063003702114006e1156001b823a8006e0e06001b81898006e062a001b81a48006e07ba01d48008c0024002300570008c2c6c00230c130008c302c002302a10008c0a7c00230c110008c0de400230c0d0008c006400230011000dc100c0037056b000dc14fc003700a7000dc031c00370b4b000dc0a6c003704cb000dc034c00370063000dc006c006302790018c00c4025301290098c026c026303870098c028c026305590098c00e4026308ed0098c04b4026303730098c0eb4026303ab0098c0ddc026300430607404b60cce012d8331804b605ae012d8077804b60562012d82ca804b6021a012d8085804b60e92012d801981202025303030094c3044025303790094c195c02530bd50094c2d6402530bd70094c2f4c025303730094c1a840253006b0094c0ddc02530c0f0094c03cc025305f70094c04a4025b00070096c1cec025b016b031c403ce000600f383a8803ce0292058a8018c0024006300110018c2c6c006302a10018c304c006300570018c029c006300c70018c2d2c0063029b0018c132c006300630018c006c006302790018c034c006304030018c14fc0063056d0018c15ac006300190018c302c0063029f0018c3044006303790018c0dd40063087d0018c09dc006300d50018c1564006300f30018c0dcc006303ad0018c0eac006306a10018c0ddc00630c0f0018c181c006306790018c1ae4006300430018c0e6c006306710018c0e5c006305810018c047c006305af0018c023c0063009b0018c00c4025b0c090096c2ecc025b03110096c1f5c025b0add0096c1f44025b06cf0096c1464025b023b0096c28d4025b085f0096c19ac025b03910096c0a64025b01250096c0134025b00b702ef4047e0ec2011f82fb8047e0006011f83a88047e0292058a8079c156401e702790079c0c0c01e704030079c14fc01e7056d0079c304c01e70c0b0079c0a7c01e70c0d0079c199c01e706650079c22bc01e700ef0079c023c01e7009b0079c23b401e703870079c03cc023f0119008fc301c023f004305f74046605be011982b6804660806011981888046615ba011983e88046605020119851a8046610be011983e7804660f82011981448108201e70c130079c1f5c01e708af0079c199c01e7029b0079c302c01e702a10079c0a7c01e70c110079c0de401e70c0d0079c147c01e705110079c2fc401e703770079c28c401e703110079c303c01e70add0079c181c01e706b90079c17dc01e707d10079c0e6c01e709170079c03f401e7023b0079c05c401e7061303354035604f200d5858d80356082e00d5802b80356182600d5815080356014600d581c380356012200d5804d803560cae00d585f28035606e600d580618035606ee00d5830d8303a0147024b03644006e1636001b81508006e1826001b802b8006e01a6001b85a58006e0032001b86068006e003600a380688028e0ab200a3805180356116200cc8031c2c6c00c70c130031c015c00c702130031c1f6c00c702a10031c243400c7027900314034e039e090a8068c304401a303790068c0eb401a303ab0068c01ac01a500cd8605803360cce00cd8331803360cca00cd807780336001a00cd8476803360b2a00cd8087823ba014705590051c2d2c014703030051c15b40147056b0051c100c01470b1b0051c0a8401470c130051c015c014700190051c302c0147029f0051c30340147037b0051c0dfc0147087d0051c22fc014702770051c034c014706670051c20c4014706650051c22bc014702d70051c03bc0147000d0051c23b4014701170051c303c014703770051c147c0147051d0051c0b7c014702b50051c0304014704210051c1f040147085f0051c1984014700650051c043c014707a3054f4018e0036006382ac8018e16960063814d8018e08060063829f8018e0ada0063858d8018e0542006386098018e00ae0063800c8018e0426006383ed8018e18160063814f8018e1822006381bc8018e0332006384868018e0fa60063834b8018e11a6006380f48018e03c2006381328018e1186006381c38018e1416006380958018e020a0063857b8018e0312006380c58018e0092006385078018e01a2006381d68018e0756006383958018e01aa0063826d817da009307d30024c0664009306970024c1e6c009308a10024c069c009308750024c0cb4009306c30024c2a6c009307d10024c290c009301af0024c06c4009301d10024c074c0635001b85a58006e1636001b81508006e1826001b802b8006e0032001b86088006e06f2001b80318006e0092001b800d8028e116200a381b98028e075a00a381bb8028e181e00a3830d8028e118600a381d58028e00d600d2800dc2d2c00370303000dc2c6c003702a1000dc304c00370057000dc006400370c0b000dc0a7c00370c11000dc0de400370c0d000dc21f4003708bf000dc09dc003700d3000dc199c00370665000dc006c014700a30066c094c019b01f10066c10ac019b061b0066c205c019b0c1b0066c303c019b09890066c0ddc019b00690066c0534019b016d0066c147c019b07510066c2a9413a900a3858d8028e181600a381508028e182600a3802b8028e003200a385a58028e117e00a3843e8028e04ee00a380698028e0cca00a380068028e05ae00a384188028e060600a382018028e0a7e00a3814f8028e181a00a384fb8028e070e00a3849a8028e025600a3857b8028e02f600a380be8028e030200a380c48028e031600a382478028e0e1a00a381578028e014600cd816f80336009a00cd857280336102600cd8301803360a7600cd8097812b2014702d70051c3044014703790051c147c014705110051c0ddc014707510051c263401470c0f0051c028c0bed) (ReplayFast.packedGroup 3 0x6650063c0e1c018f09350063c026c018f09db0063c05ec018f01810063c031c025308b104774031e0a2a00c782fa8031e117e00c783928222a00c706170031c303c00c703770031c0dcc00c706670031c303400c705fd0031c0a7c00c702a10031c07bc00c703390031c07b400c703350031c304c00c70c0b0031c109c00c700310031c22fc00c707250031c306c00c7051f0031c01ac00c702b50031c1d7c00c700f304e8400c60cce00318605800c6053e00318331800c60da60ab2800dc2c6c00370617000dc303c00370377000dc0dcc00370667000dc015c00370c13000dc0a7c003702a1000dc07cc003706c7000dc3034003701ed000dc07bc003708a3000dc17f400370339000dc0cd40037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb1b0008c304c00230c0b0008c0a840023029f0008c303400230011000dc0cd4003701ed000dc0ce4003701ef000dc17f400370617000dc30cc00370843000dc228c00370403000dc15b400370c0f000dc14fc00370377000dc0dcc00370667000dc006c00c705150031c2d2c00c706710031c17d400c700630063c1564018f066d0063c1394018f) (ReplayFast.packedGroup 0 0x8c015c0023))))
def a11 : List (Nat × Nat) := [(8,0x7c03c41c80c00500260100079), (24,0xcba5d00e2833019009c04c01f40f2061), (36,0xf4072035019e0c505f82dc1480a004f8274122084), (81,0x7f83c41c80e106a033c17c0b7), (102,0xcba5d00e2838013c09c04c02000fa07903080f805e020), (104,0x1ac4ba21c506002b015009e03e81e407c02f), (105,0x7883901a80cf06282a4140091), (106,0x1dac1e20e407083501800b7057028013c09d04000fc05e022), (121,0x4001f40f204901800a4048019), (140,0x1ac41fe0e406a033c17c0bb05b827410007d03a01840bc05802280e805a020), (143,0xcbe0c504001f40f206102f014008a03001680a4048019), (150,0x174013809804001f40f206102f00fc04001f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3818f8030e054200c3814f8030e04fa00c383b28030e0bee00c381088030e01d600c3827b8030e0f4e00c3835781792015300090054c004401530b1b0054c0a84015300570054c304c015308e10054c084c015308210054c231401530b890054c2d3c015300190054c2d4c015302b50054c018c015305150054c303c0153037d0054c0e0401530c110054c0ebc015303730054c013c015300a90061c1564018708b30021402a6163600a98008802a6182600a9802b802a6042600a98462802a6171200a98181802a6053600a98027802a6054200a98470802a6169e00a9800c802a616a600a98004802a6104200a9815a802a600c600a98015802a604f200a985a8802a60a2a00a98607802a60cf200a985aa802a6181600a981be802a6070200a982fd802a6080600a9830d802a60d8e00a98303802a605aa00a985db802a60fb200a9813b802a6063e00a983ed802a60fbe00a98630802a6172200a98049802a617ce00a98188802a6014e00a98635802a60d4600a982f2802a602aa00a983d3802a614aa00a98108802a60eca0b988053c0df4014f03810053c0ad4014f02d50053c105c014f0c0b0053c0a84014f029f0053c0524014f014b0053c05cc014f0aa90053c31a4014f05f70053c0a04014f012f0053c02a4014f06890053c13dc014f04ef0053c09b4014f026100ec400ae16a2002b858d800ae0a2a002b8607800ae0cf2002b85aa800ae1816002b81be800ae0702002b82fd800ae1822002b8613800ae0d7e002b8446800ae0c36002b81d7800ae06e6002b8004800ae005600a7863b8029e0ab200a7835c8029e116600a783788029e021e05aa8015c2d4400570b1b0015c302c00570c110015c309c005705150015c303c005706bf0015c2234005700570015c304c0057061b0015c1b1c0057037d0015c0e04005703af0015c0dcc00570b890015c0b5400570b550015c0a840057002b0053c2e44014f093d0053c1564014f08b30021400ae0606002b833c800ae1816002b81be800ae0702002b82fd800ae0d7e002b8303800ae0d66002b864a800ae02f6002b80c4800ae0316002b80158029e091e00a7825f831a200c705150031c303c00c7037d0031c0e0400c704030031c14fc00c700570031c2c6c00c70c130031c186c00c706c70031c2d3c00c702770031c084c00c702a10031c319400c707690031c156400c702570031c067400c7018f0031c22e400c7032d0031c148c00c70a3b0031c09f400c7058b0031c0e1400c70149061f4013e1636004f81508013e1826004f802b8013e0426004f80088013e1042004f813b8013e0032004f84628013e11c2004f80048013e1816004f86068013e0332004f80d08013e0e2a004f83ff8013e0fa6004f83c88013e0f76004f82178013e04f2004f81328013e00c6004f80278029e071200a7829f8029e080600a7830e8029e0c4200a783048006a009f0b1b0027c0044009f02a10027c015c009f0c130027c2384009f02130027c2314009f00190027c2084009f02770027c0024009f01a10027c1c54009f07910027c1eec009f07ff0027c09e4009f01990027c1f4c009f042f0027c0994009f00630027c282c009f0c0b0027c0a7c009f004f0053c2d2c014f04030053c0a6c014f053f0053c132c014f03870053c0124014f012b0053c2514014f0a0f0053c1564014f01050053c2bdc014f017d0053c0604014f01890053c062c014f00a70061c2e9401870c250061c2cec16f500a7850f8029e020200a785118029e02aa00a780ac8029e0c6a00a782bc8029e17de00a7801f8189a00c70c0b0031c2e2400c70bb70031c145400c70b4f0031c2d4c00c70be70031c2e4400c707d90031c303c00c702d50031c0ad400c706ef0031c0df400c706070031c05f400c701850031c062400c703810031c172c00c704030031c102400c705790031c125c00c7049d0031c095c00c706af0031c0a0c0d79001180048004600ae0011858d80046182600118605800460542001186068004606f6001181bf8004607d2001182a8800460022006381c48018e175e0063829f8018e1872006382018018e0702006382fe8018e0c2a0063830e8018e0c42006383048018e06fa0063800c8018e014e006380698018e181e006385e18018e0a2a006385bc8018e06ee006380358018e0cea006381698018e06e60063800d8018e0cca0063831d8018e00c600c385d08030e116200c381588030e05ba00c380848030e04f200c380478030e013600c385c68030e0e3200c384f28030e014600c385e38030e178a00c384ce8030e0c1a00c385428030e02160a808031c303400c7037b0031c0dfc00c70b1b0031c004400c703890031c14fc00c704030031c182400c70c0b0031c0e0400c7037d0031c303c00c703770031c0dcc00c70c130031c002400c705fd0031c185400c7061d0031c188400c702a10031c015c00c700a70031c145400c700d30031c2de400c700190031c2f0c00c7006b0031c006c00c706650031c18ec00c70a0d0031c1e5400c704170031c0fa400c705510031c018c018702790061c023c0187009b0061c2e34018707190061c0c44018700c30063c2794018f0add0063c2f14018f0bc70063c1f44018f060d0063c22bc018f0a350063c2bcc018f038f0063c044c0c7d006386068018e06f6006381bf8018e1636006380088018e07120063829f8018e0806006383048018e1816006381c08018e06fa006386078018e06ee006381b98018e1826006380048018e0bfa0063830a8018e0c3a006383108018e05420063802b8018e014e0063828a8018e01a6006385bc8018e0032006385e18018e00d60063800d8018e0cca0063831d8018e0cea0063861c8018e0bea006385068018e0f2a006385d78018e12c6006380328018e03020063855f8018e115e006385e28018e13ee006384b48018e16fa006381278018e0bd20bc6800dc30340037037b000dc0dfc00370389000dc19d400370c39000dc17d400370791000dc1eec00370b8d000dc31f416f9) (ReplayFast.packedGroup 3 0x2b8607800ae06e6002b815a800ae06fa002b830d800ae0cf2002b81c0800ae0806002b82fd800ae0a7e002b8031800ae16a2002b8015802a604f200a980548030e18ee00c381c28030e0ab200c3835c8030e116600c383788030e022200c380898030e02a600c380618031e17ce00c780498031e172200c7812381b2201870b510061c0b7401870c130061c145401870c0f0061c186c018706c70061c0ad401870bb70061c1f64018702a10061c2084018702770061c0c7c018703110061c0ca4018709110061c030c018f032d0063c2e64018f018f0063c1064018f043d0063c0fd4018f02710063c0c24123900c381be8030e070200c382018030e182600c3830d8030e0d8e00c383038030e05aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc090031c0e1c00c703110031c2a2400c70a2f0031c148400c705130031c139c00c700fd0031c038400c701710422400ae009e002b858d800ae0542002b8609800ae00ae002b800c800ae0022002b8109800ae118a002b8410800ae11c2002b8004800ae0fb6002b8605800ae1822002b85c4800ae0a2a002b85a7800ae075e002b85a9800ae16aa) (ReplayFast.packedGroup 1 0xc70c0b0031c1ae400c706790031c0df400c702790031c100c00c7053f0031c0c0c00c704170031c304c00c7008f0031c026c00c7))))
def a12 : List (Nat × Nat) := [(8,0x3e01e20e40600280130080), (13,0x7c035019e0c005b828013e08404001e00c805402780c005e004), (21,0x7c03c41c80d4060028010002e), (39,0x7c03c41c80d4060028013e080), (49,0xd6265f31a87141a80d006002dc13208e04001f40f206101f80bc05a01f), (83,0xcbe1c50bc83e01a80be05c02dc16408003f81f40f205e01800b405201d)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0f005cc0ddc01730373005cc002401730b1b005cc304c01730c0d005cc015c01730a65005cc2e840173037b005cc0dfc01730b87005cc302c01730609005cc18ec01730615005cc1b1c01730bc3005cc084c017302a1005cc0fa401730551005cc023c0173009b005cc2e3401730719005cc24f401730b37005cc2a2401730bc5005cc2f1c01730393005cc02a40173060d005cc22cc01730007005cc0b2c09890055801580156009e0055858d801560542005586098015600ae00558109801560022005584108015604ee0055800c80156118a00558470801560012005583ed80156181600558606801561696005581818015600aa00b981c0802e60c2a00b9830e802e60c4200b98304802e614ca00b981be802e60d8e00b98607802e606ee00b981b9802e60a3a00b9828f802e60cca00b98331802e605aa00b9815a802e6001a00b98054802e604fa00b983b2802e60aaa00b98090802e6018e00b984d7802e6017200c3849e8030e11da00c3806180092018f02a10063c0a7c018f01eb0063c0e04018f037d0063c303c018f03770063c0dcc018f06650063c1474018f031f0063c105c018f0c130063c302c018f0c0d0063c09e4018f008f0063c026c018f0c070063c0c44018f0a890063c24d4018f00c30063c2f24018f07df0063c0844018f07a70063c15cc018f087700ec4030e1166003a8054c0e040153037d0054c303c015303770054c147c01530c0d0054c0dec015303930054c30bc0153074d0054c05ac0c71005580158015616960055814d80156009e0055858d801560542005586098015600ae00558109801560022005584108015604ee0055800c8015611c200558004801560fb60055860580156053e005586088015606f200558606801560806005582b6801560a7e0055802a802a601a200a98418802a60cca00a98006802a6015200c380618031e181e00c781bb8031e0a3a00c7828f8031e05aa00c7815a8031e018200c780638035604a600d580f880356085600d5840b803560cee00d5844a8035600d2063e8063c302c018f000d0063c0a6c018f0c610063c0e1c018f09350063c04ac018f0af70063c0604134100c382018030e0a7e00c382b68030e181600c383038030e0c3600c3833c8030e0d7e00c384bb8030e18c200c380c08030e0d6603868054c0a8401530c130054c2084015302770054c0c7c015309c90054c1b1c015300a90061c0c3c018707690061c063c0187032d0061c1d9c018707650061c029c0fa100a98605802a6181a00a98068802a60cca00a98476802a60ab200a98006802a6106200a982b6802a6080600a98181802a6053600a9814f802a6182200a981bc802a6141e00a98331802a6116600a98080802a6015200c386078030e06ee00c3828e8030e0a3e00c3816a8030e056a00c380608030e084200c381f68030e0f8200c380b28030e02ce00c380748030e097a05aa8054c15640153056d0054c100c01530c0b0054c181c015306bf0054c1ae4015309770054c0454129d00558201801560a7e005582b580156005600558027801561636005580088015618260055802b801560426005584628015600120055818f801560fb6005581508015600aa00a98187802a601aa00a984e4802a60d8e00a983b4802a6031e00a98196802a60ece00a983b2802a60fa200a783758029e082a00a7819d8084200ab0279002ac100c00ab053f002ac15b400ab056b002ac00ac00ab0b4b002ac0c0c00ab029b002ac013c00ab0b1b002ac0a8400ab0c13002ac015c00ab0213002ac004400ab0821002ac09dc00ab0019002ac238400ab0009002ac0c7c00ab0c0b002ac283c00ab00550053c028c014f03870053c026c014f00910053c195c014f0b590053c2f4c014f0bd70053c2f94014f03730053c0b54014f03110053c0ddc014f0c0f0053c19e4014f08410053c029c01530c6b0054c1a8c015304210054c18fc015301550054c05ac09510055813c8015608060055829f801560056005580278015600120055800880156063e0055858d80156082e005586098015600ae00558109801560542005584e4801560d8e0055802a802a6181e00a981bb802a606e600a98332802a6011e00a9804d802a6180e00a981c3802a6062200a98544802a60fae00a98517802a6065a00a9844c802a60fa200a980c7802a6086e00a98121802a607ea00a9818c828f200ab0057002ac2c6c00ab0c13002ac002400ab0011002ac0c7c00ab09c9002ac1b1c00ab0559002ac00ac00ab0b4b002ac013c00ab02a1002ac006400ab0213002ac231400ab0821002ac238400ab0c11002ac0de400ab00550054c2f4c0153051d0054c2c5c0153006301bb401561816005582ac801560cf2005582c0801560d720055860980156063e005584e4801560d8e0055814d80156141e00558201801560a7e005581818015605420055814f801561822005581bc8015600aa00a985ac802a60a3e00a981d6802a6174a00a98047802a6013600a981bb802a6116600a984a7802a6181200a981c3802a614f600a98544802a60fae00a985e0802a60bee00a9844c802a6031e00a983bc802a604be0436802ac0b5400ab0c0b002ac156400ab0679002ac160400ab056d002ac100c00ab0607002ac19c400ab06bf002ac0df400ab0c13002ac0c7c00ab09c9002ac1b1c00ab053f002ac0c0c00ab02a1002ac208400ab0277002ac0ad400ab0045002ac010c00ab08b3002ac0dcc00ab0377002ac018c00ab0c23002ac2f5c00ab05f5002ac02a400ab00c3002ac2f9400ab00550063c227c018f04850063c00fc0af100c386098030e0fae00c3814e8030e0d8e00c3818f8030e082e00c381508030e081e00c381888030e151200c386008030e065a00c3844c8030e0a4200c383898030e031e00c3821b8030e09ce00c3812f80f4a015302b50054c0b54015302790054c0c0c015302a10054c0a7c01530c110054c0e1c01530a630054c0c44015300a70054c136c01530c6b0054c17dc015306a30054c055414a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc0b0008c0a840023029f0008c3034002300110015c0c7c005708e10015c00ac009f01ed0027c0ce4009f03330027c07bc009f01f30027c17f4009f06170027c30cc009f06f70027c22ec009f04370027c231c009f08430027c228c009f0c1b0027c1b1c009f04030027c303c009f02610027c1b0c009f035b0027c095c009f0a410027c14fc009f03770027c0e24009f03730027c147c009f02d50027c1adc009f02b50027c013c00ab0c1d002ac00f400ab0b4b002ac01ac00ab0495002ac017c00ab04f3002ac18fc00ab00b102bc4013e0426004f83ed8013e0392004f86318013e061606d48015c2c6c005702a10015c015c00570c130015c0044005708e10015c0024005702130015c302c00570c0d0015c0dec0057037f0015c2084005700190015c09dc0057004f0015c00ac00ab0055005cc2f7c01730389005cc2de401730bc3005cc2e1c0173053f005cc1e5401730403005cc185401730621005cc182401730a65005cc1b1c01730675005cc18ec017300b90063c262c018f00650063c0604018f00db0063c030c018f07df0063c2344018f00e50063c093c018f0b7d0063c17a4178d00c381c48030e0a7e00c382018030e070200c381be8030e181e00c381bb8030e06e600c386068030e06f600c381bf8030e170e00c386058030e0c1200c3831d8030e0c4200c380068030e187200c385e28030e116600c382448030e133e048a805cc0e240173053f005cc100c01730381005cc0df40173) (ReplayFast.packedGroup 0 0x2300090008c015c00230b1b0008c304c0023))))
def a13 : List (Nat × Nat) := [(8,0x1f00f10720300140080), (83,0x1dc0d7068033c1940b8050026412808e), (84,0xd600cc06002b010007d03a00c005201d), (97,0x71429c11e07c038018009e04e01e007c02f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x609005cc2b54179500b580e6802d6042600b58115802d6097609728058c00ac016300110058c09ac016300090058c2c6c01630c130058c015c016302130058c1f6c01630c0b0058c0a840163029f0058c30340163037b0058c0dfc01630c110058c09cc0163004f0058c26ac016301b30058c2d34016305150058c2e24016303af0058c2d5c01630b830058c2d4401630c310058c0b5c01630c0f0058c0dcc01630a270058c0df40163061b0058c19e4016306b90058c2e44016303810058c2c1c016309990058c189401630b010058c2f9c016305f70058c04340163010b0058c054c016304c30058c16dc1255004f80588013e0806004f829f8013e0712004f80588013e0ab2004f82b58013e0022004f81358013e0012004f802b8013e1636004f86098013e0542004f8027802d60cae00b585aa802d606e600b5802f802d606ee00b5813c802d603ce00b580ef802d616420b8e8058c015c016300110058c00ac016304670058c065c0163026b0058c002401630b1b0058c304c016302130058c1f6c01630c0b0058c0a8401630c0d0058c0e04016306150058c1884016306090058c0df4016306c70058c303c016303770058c1454016303730058c0724016300cb0058c017c01630a390058c199c016308ff0058c09e4016301c30058c301c0163013d0058c2bac01630ad50058c07f4016303850058c0cb401630b230058c28ec0e05004f858d8013e1816004f86068013e11da004f802b8013e0022004f80158013e08ce004f80cb8013e04d6004f80048013e1826004f81098013e0fb6004f81508013e0806004f82ac8013e0a7e004f81c28013e009e00b1802a802c6039200b180cd802c6019600b1802f802c60d1a00b182f7802c603be00b180fe802c618c600b184d3802c6065a00b1841a802c6045a00b181108117a00ab0559002ac302c00ab0c0d002ac23b400ab037b002ac0dfc00ab0c11002ac2d3400ab0515002ac0ebc00ab0c27002ac03bc00ab0c0f002ac0dcc00ab0117002ac186c00ab06bf035b4013e0806004f829f8013e00ae004f80088013e032e004f80158013e04d6004f80048013e1636004f86098013e0426004f83ed8013e1816004f81508013e04f2004f802780156070e0055802f80156169a0055828a8015600aa00b18607802c6163200b1830d802c60d7200b18346802c60d8e00b18145802c6089600b1812b81dba00bf0213002fc072400bf019b002fc17bc0fe9005586058015605420055814f80156169a0055828a80156184e00558607801560c0e0055833c801560d7200558584801560bb60055805a817da005700110015c09ac005700090015c2c6c00570c130015c015c005702130015c1f6c00570c0b0015c0a8400570c110015c3034005701b50015c0644005701bd0015c06e4005709a90015c2d5400570b570015c23b400570b510015c145400570b890015c0ebc00570c0f0015c0df40057061b0015c1ae4005703810015c1b1c005704030015c253c0057053f0015c0434005701710015c00ac00ab0385002ac0c0c00ab0101002ac0b8400ab03ed002ac0a3c00ab0055002fc147c00bf01cd002fc265400bf03e5002fc111400bf032d002fc2e6400bf025b002fc1b3400bf01fb002fc152c00bf025f04fd4015600ae005580088015604d60055858d80156036a005584d480156176e005583ec801560a2a00558607801560c0e005581be80156070200558201801560736005580dc8015616a20055829f801560056005581c28015605c2005585c4801560606005580de801561816005586068015616aa005584768015616ae0055835c80156129e005580b8801560202005581f680156143e0055817e80156072200558147801560532005580a98015618260055830d801560d8e00558004801560426005583ed8015604e600558348801560086005585cc80156187e0055858c801560fc6005583528015607ca00558234801560616005585448134200570b1b0015c302c00570c0d0015c015c005700110015c09ac005701b50015c26a400570b550015c06f4005708ed0015c06e400570b510015c309c005705150015c303c005706bf0015c20340057037d0015c0e04005706790015c2d5c005706b90015c253c0057010f0015c16ac005702790015c043400570c130015c186c005706c70015c3044005703af0015c0dcc005700090015c013c00570b910015c024c00570be70015c00ac00ab051f002ac265400ab0b2905cc400ae00ae002b8008800ae04d6002b858d800ae036a002b84d4800ae1826002b8004800ae1816002b8606800ae16aa002b80de800ae11da002b80dc800ae16a2002b8613800ae0a2a002b8607800ae0d7e002b8406800ae06fa002b81c0800ae0cf2002b85ab800ae0d72002b84a7800ae021e002b82d5800ae04f2002b8027800ae1722002b85c4800ae0fb6002b816e800ae00aa002b813b800ae00560b18802ac302c00ab0c0d002ac23b400ab06b9002ac0df400ab0381002ac253c00ab0153002ac304c00ab061b002ac1b1c00ab0213002ac0f9400ab0aeb002ac096c00ab028b002ac1d6400ab05b7034a4013e048e06c88015c0ad40057026f0015c2c6c00570c0b0015c3034005700570015c00440057026b0015c06d4005709a90015c2d54005701bd0015c23b4005701b90015c2d4400570c270015c145400570c0f0015c1afc0057080d0015c0df4005703810015c19e400570b570015c1ae40057094f0015c043c005705ab0015c09e4005701130015c304c0057061b0015c1b1c005700090015c0c7c005704170015c084c005707db0015c0a840057029f0015c2e44005700930015c2f9c005703290015c24440057004f0015c2e64005701eb0015c21940057002b002ac084400ab019f002ac263c15d5004f816e8013e01fe004f80038013e0832004f83848013e04e2004f813282472005703290015c2444005703110015c105c00570c130015c1f6c005708650015c08a40057064d0015c0844005707d10015c15cc146d) (ReplayFast.packedGroup 3 0x4f86098013e00ae004f81098013e0fb6004f86058013e1822004f86068013e0162004f8027802d6135600b580d9802d6169a00b5828a802d6171200b581d7802d616ae00b585c1802d616a600b585a8802d6181e00b581b9802d6144e00b580e6802d606fa00b5830d802d60cf200b5835c802d6172200b58575802d6070200b58583802d6160200b58145802d617ce00b58086802d602a600b582db824aa009f002b0027c0044009f026b0027c0024009f00570027c2c6c009f0c130027c1f6c009f0c0b0027c0a84009f0c0d0027c119c009f004f005ac0734016b00b5005cc2ec401730385005cc2e0c0173053f005cc017c017306d1005cc100c01730279005cc079c01730b85005cc18840173))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef0058c00440163026b0058c013c016303030058c302c016306b90058c1324016305a30058c0bd4016306a30058c0a2c016309810058c05c40163061b0058c002401630c130058c015c016302130058c1f6c016302a10058c0a7c016300430058c161c01630b190058c2f9c0163011904c14013e0056004f80088013e04d6004f80048013e1636) (ReplayFast.packedGroup 1 0x16305150058c303c01630b1b0058c100c0163053f0058c0e240163002b0058c2d34016302d70058c15640163))))
def a14 : List (Nat × Nat) := [(21,0x7c03c41c80d4060026410002e), (39,0xf807883901c00d406002000f802e), (42,0xd621c507003501800ae04f026010007901f00b804001f), (47,0x78839019e0c505f02dc15e091), (88,0xd620f807883901c00d406002f815c09d040017805c02d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb58606802d606f600b581bf802d6163600b58015802d6169600b581c4802d60a7e00b58201802d60c1200b581ca802d6181600b58310802d60cea00b5861c802d60c3a00b582fa802d6010e00b58008802d604d600b58004802d600ae00b58609802d60fb600b580da802d6037a00b580dc802d6170e00b585e2802d6109a00b585d0802d60c1a00b58027802d6166e00b58123802d6140e00b5848f802d6047a00b581a7802d601ea03988027c0e24009f053f0027c100c009f0c0b0027c3034009f0bc50027c1834009f037b0027c0dfc009f06210027c19d4009f0c390027c1874009f05f50027c1824009f0b7d0027c271c009f009b048f400ae0022002b8135800ae0012002b858d800ae1826002b802b800ae0426002b83ed800ae1816002b8150800ae181a002b81bd800ae06fe002b80158013e009e00b580db802d6037600b5805a8035601aa00f980e4803e6033600f9802f803e614a200f982f7803e604f200f980ef803e618c600f98138803e6010600f981c4803e6170e00f985d0803e616fa00f985c6803e60a7e00f9800f803e602b200f98201803e6081600f98212803e60c4200f980c2828020107029b0041c06ec010701b70041c09ac01070c0b0041c30340107037b0041c0dfc010700e90041c303c01070c070041c0ddc010702db0041c0dcc010706670041c1994010706630041c24d4010700f90041c1874010700810041c27f40107080d0041c23bc010700370041c00d4010701470041c059c13d10081804180206010200ff80a8803fe02de09e8807cc0ac401f30303007cc163401f3001f007cc0b5c01f30403007cc180c01f3053f007cc1e9401f30387007cc004c01f30159007cc10940a7500e980dd803a6036e00e98605803a606fa00e98303803a60cf200e981c0803a6080600e9829f803a6070e00e98545803a601d200f985ea803e6191a0bd68074c302c01d306790074c0df401d303810074c181c01d30a8b0074c1afc01d301bb0074c09ac01d300db0074c324401d30c8d06124036e04d600db86088036e06f200db81ba8036e184200db864a8249201ab00b5006ac015c01ab0011006ac013c01ab01bb006ac06dc01ab002b006ac09ac01ab0009006ac2c6c01ab0c13006ac302c01ab02a1006ac0a7c01ab0b4d006ac145401ab0b89006ac309c01ab0b55006ac2d4401ab0c31006ac303c01ab037d006ac186c01ab0679006ac1afc01ab0381006ac203401ab05fb006ac035401b700a3006dc24bc01b70967006dc09e401b70be7006dc2d3c01b70763006dc031c01b7010302fb403560a2a00d586078035606fa00d581c080356080600d5802b80356163600d58609803560c3600d58363803560d7e00d5830380356016a00d5800880356009e00d580dd8035616a200d5817080356171200d5818180356005600d585a68035605ae00d5861880356036e00d585aa80356184e00d585db803560fbe00d5813580356001200d58109803560fb600d585c880356192200d5813c80356012600d585f380356062200d5806a8036e011600db85a98036e129200db849b8036e169e00db827d8036e028a00db80b28036e18d60ab6806ac145401ab0c0f006ac186c01ab0b89006ac105c01ab0c13006ac0a8401ab029f006ac2e6401ab05f7006ac07ac01ab0865006ac084401ab00c7006ac2d3c01ab031d006ac1e9c01ab0877006ac075c01ab034101ee4031e01e200c7830f8031e02860750805cc09dc017301cf042c402d600ae00b58008802d6009e00b580db802d6005600b58135802d6001200b5858d802d6182600b58109802d60fb600b58605802d6054200b58606802d6016a00b980e4802e6033600b9802f802e614a200b982f7802e618ea00b9813c802e603be00b98637802e6159600b98603802e6176200b981c2802e6185600b985c0802e60a7e00b9863c802e6080600b9830e82032016b0057005ac0044016b004f005ac06ec016b01b7005ac00ac016b026b005ac0024016b0b1b005ac304c016b07db005ac302c016b02a1005ac0a7c016b0c11005ac2d34016b0515005ac2e24016b03af005ac309c016b0b83005ac2d54016b0b51005ac303c016b093b005ac1b7c016b024f005ac0df4016b0607005ac19e4016b06bf005ac2d4c016b0b15005ac09dc016b0b19005ac0e04016b0397005ac2034016b02dd005ac2164016b05fb005ac17dc016b0007005ac02d401730b91005cc028c01730a07005cc09e40173023d005cc1e34017300f9028c402d60a2a00b58607802d606fa00b581c0802d6080600b581cd802d60bf600b58613802d6101a00b5816b802d6016200b582d5802d602f606b28058c0ad4016302dd0058c2edc016307d90058c309c016302790058c2d0c016300930058c1d34016304190058c2f9c016301270058c09c4016303110058c0ca4016303910058c08fc03b9004f80158013e0022004f81358013e00ae004f858d8013e1816004f81508013e053e004f8027802c6016200b584d5802d6036600b585a6802d60a2a00b585c4802d616ae00b585a8802d6186200b5827e802d601de00b58607802d6060600b58080802d60bee00b5835c802d60ef2049e8058c013c0163029b0058c00ac016300b50058c1454016300b1005cc303c0173038101be402d6001200b5858d802d6182600b5802b802d6042600b583ed802d6054200b580e4802d6033600b58065802d600be00b582f7802d611fe00b580ef802d615d600b58234802d603fa09a68058c013c016304030058c14fc016303890058c0c0c016305590058c15b40163002b0058c0044016304670058c09ac016300090058c2c6c01630c130058c015c016302130058c1f6c01630c0b0058c0a8401630c0d0058c2d34016305150058c2d54016300550058c0b5c016300ef0058c303c016308ed0058c09e4016306070058c186c016306b90058c26040163039b0058c1b1c016305a30058c05c40163028b0058c02c4016b0b53005ac0734016b0983005ac1114016b0abd005ac221417cd) (ReplayFast.packedGroup 4 0x21e0056008780088021e04d60087802b8021e1636008786098021e0fb6008786058021e0542008786068021e06f6008781bf8021e07d2008782a88021e169600878043802d6071200b5829f802d6187200b58201802d6070200b5830e802d60c4200b58304802d606fa00b5833a802d6181e00b581bb802d606e600b5805a80356175e00d5806a803d6036e00f580dd803d6127600f585c3803d6174200f5828f803d6162a00f5831d803d605ba00f5828e803d6021200f5804d803d6166e0718806ac00ac01ab0b4b006ac02d401ab0baf006ac0e2401ab053f006ac100c01ab0381006ac0df401ab0c0f006ac0ddc01ab0373006ac021c01ab0011006ac09ac01ab0009006ac2c6c01ab0c13006ac302c01ab0c0d006ac0dec01ab037f006ac0fa401ab0bc5006ac267401ab060d006ac035401eb0a27007ac2cdc01eb097105c340356030e00d5808780356016a00d5801580356169600d581c4803560a7e00d5820180356070200d581be80356181e00d581bb8035606e600d5858d80356181600d586068035606f600d581bf803560c4200d5833a803560c1200d5830e803560c2a00d583ca80356010e00d5813a80356002200d5813580356001200d5820b80356182600d5815080356182200d585be8035601aa00f584e7803d612c200f5856782e3201ab0c0d006ac0e2401ab053f006ac100c01ab0615006ac105c01ab0c13006ac0a8401ab009b006ac024401ab0b87006ac2b3c1719))
def a15 : List (Nat × Nat) := [(21,0x3e01e20e406a030010002e), (39,0xe283f81f00e006a0300100078017808003e01d), (64,0x1ac0cba1c509d82000fa07901e008003a019), (65,0x1c507f03841a80c005d028413009104001f40f203e), (67,0x3e01e20e406a030010007c), (88,0x72d07e830016e0ae03f813407e03801800b805a029010007c03a019), (92,0x5f807882c412208003c8124040019), (99,0x4001f40f20490148080032014), (109,0x6b107083501800a104c024410007f03e81900a804f01f007c030004), (116,0x65f0e283f81c20d4060028413009104001f40f203e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c7004fc11fc013f0103004fc0af4013f0953004fc157c1015006381c08018e06fa006386078018e06ee006381b98018e0cc6006381708018e181a006383048018e0c2a006386058018e11da0063818f8018e053e006381bd8018e06fe0063860a8018e0726006380818018e0042006386038018e1096006383b88018e02ce05388010c0a840043032d0010c304c004307d70010c105c004303110010c28bc004307d10010c297c004302430010c248c004307cf0010c1b0c004302030010c07dc0421001d8170800760702001d81be80076181a001d8304800761816001d8476800760606001d86098007606f6001d81bf800760c1a001d808080076069e001d80878007602e2001d84848007611f2001d850f8007607da001d813280076180e001d814c800760622001d80f1800761512001d80ed80076064a0c2e800bc302c002f0c0d000bc23b4002f000d000bc304c002f07d7000bc0c0c002f031f000bc0a6c002f0417000bc0a84002f029f000bc1564002f0017000ec198c003b0c25000ec0dcc003b0377000ec303c003b061b000ec19e4003b06bf000ec1ae4003b0caf000ec1b1c003b010f000ec2424003b048b000ec0994003b0261000ec310c003b0bd1000ec0c44003b01e3000ec2394003b0a89000ec28bc003b0429000ec075c003b044f000ec1f44003b07cf000ec0914003b0203022d4005e0ab2001786058005e181a001784768005e001a001786098005e0fae0017814e8005e082e001781508005e053e001781bd8005e06fe001781708005e02020017800b80076181e001d81bb8007606e6001d841880076003a0021805080086013e0021817380086014a002182f88008613aa0021832280086021a002180b8800860d8e0021860380086096e00218260800860622002180f1800861512002181c68008605320021851780086124607d0800ec303c003b0377000ec0dcc003b0831000ec0074004305950010c0a0c004300e10010c19cc004305130010c19bc00430a5b0010c1714004301e3060340076021a001d808780076097a05aa800bc1564002f0101000bc0b84002f056b000bc15a4002f0c0b000bc0034002f0303000bc0a84002f029f000bc19e4002f06bf000bc1ae4002f0caf000bc043c002f0171000bc2424002f08f9000bc122c002f066f000bc287c002f03ed000bc0074002f0021000bc005c00c702fd0031c0f5c08ad00338181800ce053600338605800ce053e0033813c800ce0066006386018018e0cae006386118018e17ae006385bf8018e06e6006381bb8018e181e006381be8018e0c0e0063833c8018e0d7e0063835c8018e0702006382fa8018e1382006382018018e0b020063805d8018e02e2006382ee8018e161e0063850f8018e0ce60063803f8018e0f7e006385428018e02660063816081322006702790019c304c006707d70019c105c006702a10019c30340067008f0019c00cc00c703810031c185400c7037d0031c1b1c00c70c070031c2a2400c703110031c0cb400c70a2f0031c1f4400c70a5f0031c090c00c709230031c1f3c00c706c30031c080c00c701f70108400ce011e0033813c800ce082e00338609800ce0ab2003380198018e0cc6006385e88018e06e6006381888018e06ee006385178018e181e006383e88018e0c360063852f8018e0d8e006383e78018e00c600ad83a382e92006705590019c023c00670c0b0019c3034006708ed0019c0034006702790019c304c006707d70019c0a6c006704170019c0a840067029f0019c0b84006701010019c02ec00670c0f0019c301c006703770019c0c44006703730019c28bc006708310019c1f4400670a5f0019c090c006707cf0019c19ac006707470019c1b94006702950019c147c006706910019c00cc015b009f0056c0b9c015b00a50056c17c4015b09d50056c0434015b04b701c6400ce0fa200338142800ce020200338170800ce0ada00338201800ce060600338289800ce0ce6003382ca800ce0f82003381f7800ce021a00338210800ce058200338056800ce0e9200338019813aa01770559005dc0404017702e1005dc15b401770403005dc304c017707d7005dc0a7401770303005dc0a6c01770c0b005dc0a840177029f005dc181c01770679005dc1afc017706b9005dc32bc01770671005dc046c01770153005dc05c401770a1f005dc0fb401770299005dc0bf40177066b005dc15e401770295005dc08ec017707d1005dc144c01770285005dc0384017700ad005dc115c01770451005dc035c01770161005dc0474017700bb01714035600ae00d5800880356037200d580de80356036a00d5804380356053600d580158035604d600d5858d80356182600d58109803560fb600d5860580356181a00d581bd8035606fe00d582348035601aa00f58006803d611da00f5805a803d6042e00f58607803d606ee00f581b9803d60cc600f5807a803e60c2a00f9830e803e60c4200f98304803e6164e00f984a0803e615ee00f980bd803e6030e00f98484803e6091600f984e3803e6003a00f98010803e618ce00f981fb803e6002e00f9850d803e60a8a00f9830680d3a01eb02e1007ac302c01eb08ed007ac0a6c01eb0403007ac156401eb0b2d007ac14fc01eb0101007ac0e1c01eb012b007ac2bdc01eb0187007ac062c01eb09f5007ac2be40b2900d5814d8035608d200d5818180356181600d5815080356053e00d58601803560cae00d585eb8035616fe00d585c78035606e600d5817080356020200d581bb80356181e00d581be803560cf200d5835c80356156200d581c08035602a600d580b88035618d200d581f6803560b6e00d581478035605160446805ac0c0c016b0c13005ac084c016b0c0b005ac0a84016b0c0d005ac23b4016b009b005ac0e1c016b0ba3005ac2f24016b053f005ac0b84016b0101005ac100c016b0381005ac1854016b09c7005ac0df4016b0171005ac303c016b03ed005ac0ddc016b028f005ac29e4016b0405005ac0734016b051d005ac00ec0a3d) (ReplayFast.packedGroup 3 0x1d835c800760702001d8363800760bea001d84e0800760806001d82c080076021a001d808a8007602a6001d80b8800760ce2001d858f8007607da001d81f280076051e001d812d80076088a001d8258800760e12001d8145800760582001d8316825b2002f0033000bc0c0c002f0275000bc304c002f0c0b000bc3034002f037b000bc0dfc002f03e9000bc0034002f0017000ec0e04003b0615000ec1874003b0621000ec1824003b037d000ec1b1c003b0c0f000ec0ddc003b0373000ec198c003b02e1000ec007400c703a30031c221c00c70bdb0031c1f6400c70063004fc078c013f0c07004fc212c013f001f004fc00dc013f0065004fc0214013f0ab5004fc09dc013f03e5004fc096c013f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1780438005e0536001780158005e04d6001780048005e1636001786098005e0426001783ed8005e18160017814f8005e06060017806a8005e00660017800b80076176a001d8601800760cae001d86118007617ae001d85bf800760fb2001d81b98007605c2001d80808007606ee001d86078007606fa001d8303800760c36001d833c800760d7e) (ReplayFast.packedGroup 0 0x17802b8005e0022001780dc8005e037a001780c88005e036a))))
def a16 : List (Nat × Nat) := [(11,0x7c03c41c80d40600264100079), (16,0x7141fe0ee07203801a80d006602f81760b704e026411c084), (90,0x1c508003f81e20ee070035018009c04882000fa07901f80bc04001f), (93,0x1ac4cbe1c507f83e01c00d406002f816e08003e81e40bc03a017808003a00e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad8109802b6181600ad8150802b6053e00ad8606802b604d200ad8476802b6011e00ad8233802b6015a00b38333802ce183e00b385f6802ce06e600b38363802ce06ee00b3855e802ce181e00b385ad802ce0d2200b3808c802ce01d605f68056c1564015b001d0056c021c015b00110056c09ac015b00090056c2c6c015b0c0b0056c0a7c015b0c0d0056c03bc015b00ad0059c27d401670c3d0059c18f4016703970059c1ae40167085f0059c301c016706cf0059c0c4415b900ad8077802b605ae00ad8043802b6060600ad8008802b604d600ad8004802b6163600ad8609802b600ae00ad8109802b60fb600ad8150802b6053e00ad8085802b602a600ad80b8802b60e9600ad8307802b6052a00ad8145802b60fee00ad814c802b6014a00ad8607802b6180e00ad81bb802b6023200ad8121802b60a3e00ad83e8802b6039a00ad8140802b6088a00ad842f802b6051e045c8052c0c0c014b074b0052c03bc014b02d70052c183c014b02f50052c0294015b085f0056c03f4015b02eb0056c17dc015b00b3032540296060600a582538029608ba00a58162802960aee00a583c1817da014302790050c156401430c130050c1f5c014303030050c0a6c01430c0b0050c0a7c014300330050c0dcc014303770050c303c014306790050c1afc014306b90050c1604014309c10050c054c014301710050c287c014302990050c19ac014302950050c08ec0143074b0050c144c01430c210050c0384014305f50050c1324014300bb0050c0b040143007f0542400ce020200338170800ce0cce00338418800ce05ae00338077800ce05620033831e800ce021a00338085800ce097a0033825b800ce0c0a03f6800ec021c003b0303000ec005c003b029b000ec00ac003b0011000ec09ac003b0009000ec015c003b0b1b000ec304c003b07db000ec302c003b0c0d000ec0dec003b037f000ec0074006702170019c303c006703770019c0dcc006706670019c00cc014306150050c1874014306210050c1824014309410050c0284014b06630052c06cc014b06650052c04f4014b000d0052c23b4014b082b0052c2bd4014b017b0052c061c014b09090052c122c014b000f0052c25f4014b060d048b40286181600a1817080286047200a1804f802860a7e00a181c38028613b200a180bc8028602ee00a180c480286031609e88019c005c00670b1b0019c00440067026b0019c304c006707db0019c015c006700090019c00ac006700870019c0074006702170019c303c006703770019c0dcc006706670019c0b5c0067029b0019c11a4006703030019c084c00670c0b0019c0a840067029f0019c3034006704030019c15ac006705590019c20c40067053f0019c03bc006703870019c2ccc0067012b0019c00cc014301050050c17d4014306630050c06cc014306570050c2cb40143082b0050c2bdc0143085f0050c061c0c79001d814d8007608d2001d8135800761826001d8109800761816001d815080076181a001d81bd8007606fe001d800e8028600c600a181c0802860c2a00a183048028606fa00a186078028606ee00a181b9802860cca00a18333802860fa600a180d9802860cc600a1811c802860a7e00a181c3802860aae00a1804880286019200a185f180286014200a5808180296072600a582aa802960f3e00a5805c802960ff608588050c303401430c0b0050c0dec0143037f0050c1824014305570050c0324014302b10050c0b84014303810050c0df401430c0f0050c0ddc014306150050c0c0c01430c130050c0a7c014300a10052c0594014b01630052c05cc014b047d0052c1e0c014b02650052c1554014b09870052c022c0a3d00a1818180286181600a186068028606f600a181bf8028607da00a1825380286051e00a180ab8028602aa00a18202802860a8a00a183c9802860b9e0bea804fc0b84013f010d004fc042c013f0153004fc05c413d10063814d8018e08d2006381818018e04d6006386098018e0426006386058018e05420063814f8018e0806006382b58018e0ab20063829f8018e070e006380828018e0066006380318027e0366009f832b8027e17aa009f81b98027e05ae009f80778027e06ee009f86078027e0cf2009f835c8027e1562009f85868027e0b46009f80b88027e02ea009f80978027e0516009f842f8027e088e009f81478117200c70c0b0031c041400c70c110031c0de400c703750031c15ac00c7065b0031c0c0c00c7029b0031c0a8400c7029f0031c0fec00c706630031c0b5c00c700ef0031c0dcc00c703770031c303c00c706790031c1ae400c70ab10031c2c3400c705a30031c05c400c701750031c04bc00c7028b0031c29dc00c704e30507400ce181600338082800ce06060033814f800ce181a00338170800ce0202003380198018e181e006381bb8018e06e6006383338018e05ae006380778018e05620063827e8018e0b52006381f78018e0b2a006383bc8018e13aa0a228019c0404006702e10019c0c0c00670c0b0019c0a840067029f0019c19e4006706b90019c2ac4006701530019c05c400670c690019c0fb4006705b70019c0a3c0067028b02234007604f2001d814d8007608d2001d8181800761826001d8109800761816001d86068007611da001d804d80076016a001d8047800761766001d81c3800761792001d85ca8007605ae001d829f8007601de001d8201800760702001d84bc800760c1a001d81be80076177e001d82d180076181e001d801d800760516001d81bb8007609c6051e800bc021c002f002b000bc0044002f026b000bc0024002f0b1b000bc304c002f0057000bc084c002f07db000bc302c002f0c0d000bc0dec002f037f000bc06d4002f01bd000bc06e4002f0017000ec0e24003b0b87000ec2f14003b0ba1000ec14fc003b0c39000ec0034003b08ed000ec0404003b004f000ec100c003b0615000ec1884003b0609000ec1834003b06c7000ec19d4003b034f000ec247c003b0279000ec023c003b0b8d000ec2a240041) (ReplayFast.packedGroup 4 0x7c1564001f026b0007c304c001f02130007c302c001f029f0007c3044001f03790007c3034001f06670007c00cc001f06630007c02cc001f02d70007c03bc001f01b30007c065c001f000d0007c23b4001f000f0029c27d400a70c3d0029c184400a7063d0029c037400a7085f0029c275400a705970029c218c00a706c70029c019400a701470029c095c00a702a70029c1ac400a7044b0029c09dc00a701cd0029c073c1311000f80068003e01de000f816b8003e1062000f82b68003e0ad6000f82018003e0606000f80858003e021e000f808a8003e02a6000f85718003e0cc2000f82458003e0d62000f83a58003e0c1e000f80078014e0ce20053817a8014e07ee005382bc8014e09b200538029802b6027e00ad8356802b609aa04868050c15640143001d0050c005c014300870050c00ac014300110050c09ac014300090050c015c01430b1b0050c304c01430c0b0050c0a840143029f0050c3044014303790050c0dd4014302790050c0284015b00ad005cc02cc01730373005cc0ddc01730c0f005cc1ae401730c3d005cc042c01730153005cc05c4017300b5005cc16bc017301b305ec402d6060600b583a5802d6014a00b5814a802d6053207f68059c198c016701b30332402b604f200ad82ac802b6003a00ad8043802b6060600ad800b802b6005600ad8008802b604d600ad8004802b6163600ad8609802b600ae))
def a17 : List (Nat × Nat) := [(7,0x6b12e807141f00f1070030014209804882000fc07d03c80f806c02f), (11,0x3e01e20e406a0300132080), (14,0xfe07c03c41c80e006a0300100079), (25,0x1ac4ba009804001f40f2061027811404001d), (49,0x35887141fc0f807883b81c00c0050826012208003e81e407e01e), (79,0xd6065d0e2858410007d03c808003a019), (80,0xd620f807883901c00d406002000f203f), (82,0xd6265f0be05e02300c504001f40f40790308114040019), (89,0x5d0050824403c01c), (90,0xd6265f0be05e02300ff072035019e0c505f02000fa0790308114040019)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37b005bc0dfc016f0381005bc0df4016f0c0f005bc0ddc016f0373005bc221c016f03e9005bc0e8c016f0667005bc0b5c016f0609005bc1884016f061d005bc1854016f0303005bc09ac016f0417005bc1f6c016f0c0b005bc0a7c016f0467005bc198c016f02b1005bc02dc0173058d005cc1cd401730545005cc02e401770145005dc050c0177014d005dc120c01770481005dc2ad401770849005dc1e7c017705c301c9402de03d200b783eb802de17c600b7805b802ee0fa200bb852f802ee0e4600bb80d5802ee0f9e00bb80e281eda016f01e9005bc0694016f023b005bc28d4016f03f9005bc19f4016f07cf005bc07040ca900ad81c0802b606fa00ad8607802b606ee00ad81b9802b60cce00ad816b802b6182600ad8606802b60c2a00ad8363802b60c1200ad814e802b6060600ad8135802b6082e00ad8605802b60c1a00ad8077802b6014200ad8331802b6016600ad80d9802b6001a00ad8476802b606aa00ad848b802b6112600ad8264802b60b4600ad8087802b602e200ad8180802b605ea00ad82cb802b609b200ad81ec802b60a5e00ad8572802b6180e00ad816f802b6157a051e804ec005c013b0053004ec0e04013b037d004ec303c013b0377004ec0dcc013b0667004ec3034013b037b004ec0dfc013b0b1b004ec1824013b0395004ec015c013b0c13004ec1854013b06c7004ec1884013b001d004ec021c013b002b004ec0044013b0009004ec084c013b0c0b004ec0fa4013b0279004ec02b4013b051b004ec0e8c013b0bdb004ec0e6c013b07d9004ec19c4013b009d005bc099c016f00b3005bc023c016f0be3005bc0c44016f0979005bc2af4016f0add005bc2fac016f051f005bc1f44016f050f005bc0ad4016f006b005bc0a04016f0a35005bc03cc016f0929005bc0e44016f0555005bc0a64016f00b7005dc048c0177063f005dc013409e1009d8056802760a36009d813c80276002e009d8029802760702009d81be80276181e009d81bb8027606e6009d83338027600ae009d858d802761826009d8606802760c2a009d8363802760c12009d800e802760fae009d8043802760606009d80088027604d6009d80048027606f6009d81bf8027608ce009d8331802760562009d804e802ee050600bb8078802ee01ce00bb839a802ee174e00bb81d0802ee0b1a00bb80fa802ee034a00bb811d802ee0f6a0be2804ec005c013b0053004ec0e04013b037d004ec303c013b0377004ec0dcc013b0667004ec198c013b02b1004ec0044013b0467004ec3034013b037b004ec0dfc013b00ad004ec221c013b02d7004ec2c6c013b0609004ec0e54013b0057004ec304c013b0615004ec1b1c013b0621004ec0074013b0087004ec0c0c013b026b004ec0024013b0417004ec1f6c013b029f004ec02740177058d005dc1514017700b9005dc051401770143005dc120c01770481005dc095c01770849005dc170c0177057f005dc0e4c017704dd028f402e606f600b981bf802e607d200b981d1802e60a7e00b9816b802e60c4200b98181802e6182600b98307802e6095a00b9825f802e605ea00b98240802e60d3a00b980b1802e6149e00b982c3802e6072600b982aa802e60a3e00b983cf802e6137a0858804ec09a4013b0bdb004ec1f64013b0c0d004ec0dec013b037f004ec0fa4013b03a3004ec09e4013b02d7004ec1f5c013b029d004ec3004013b0be3004ec027401730141005cc02e401770143005dc120401770605005dc0984017704d7005dc0fe4017702e5005dc06ac0a1d00b9814e802e6060600b98307802e6095a00b9817a802e60bca00b9826c802e614be00b9814081f42015b02790056c005c015b00530056c0e04015b037d0056c303c015b03770056c0dcc015b06670056c015c015b0b1b0056c304c015b0c0d0056c1854015b06c70056c0074015b00870056c00ac015b00110056c09ac015b00090056c084c015b0c0b0056c0284015b06630056c02cc015b08ed0056c023c015b0c070056c25e4015b0abd0056c1474015b003b028f4028601de00a18605802860c1a00a1804f8270a00a7001d0029c0a7400a700870029c0c0c00a700170029c00ac00a700110029c09ac00a70b1b0029c002400a704170029c015c00a70c130029c302c00a702a10029c0a7c00a704030029c156400a700a10029c003c00a703730029c0ddc00a70c0f0029c181c00a706790029c1ae400a705810029c30f400a7010b0029c054c00a701710029c014c015b02d70056c03bc015b074b0056c02d4015b00a50056c168c015b01e30056c0bd4015b07bf06044014e00ae005380088014e00a600ad80cb802b6036600ad858d802b6053e00ad8605802b60ab200ad8043802b604d600ad8004802b6082e00ad8015802b6002e00ad800e802b6053a00ad8050802b6001e00ad81b9802b606ee00ad8607802b60d7200ad861e802b6022a00ad8087802b60cf200ad82c0802b6182600ad830d802b60d8e00ad82b6802b6080600ad8303802b60ce200ad835f802b6060600ad8109802b6054200ad8608802b606f200ad81ba802b6181a00ad81bd802b606fe00ad8610802b60b5e00ad82fa802b615de00ad8484802b60cf600ad8225802b604c200ad8621802b612de00ad8604802b60a4600ad80f1802b6157a00ad8075802b602320b5a8029c2c6c00a7029f0029c302c00a705590029c021c00a700110029c09ac00a700570029c002400a704170029c00ac00a700170029c007400a7029d0029c028400a7000f0029c0dcc00a703770029c303c00a706b90029c30f400a701710029c054c00a701150029c042c00a706790029c160400a7056d0029c100c00a706070029c19c400a706bf0029c0c0c00a70c130029c084c00a707db0029c0a8400a70c110029c0de400a704670029c07a400a700b50029c308400a70bd90029c17d400a70aef0029c0b8400a701010029c287c00a700bb0029c0fb400a705dd0029c2c3c00a707bf0029c0a3c00a706730029c04cc00a704450029c0a2c08a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6780298019e0702006781be8019e181e006781bb8019e06e60067805b8019e04ce006780598019e11da006781bd8019e06fe006781f48019e1826006781098019e0012006780158019e010e0067800b8019e003a0067804e8019e015a006781d18019e0c42006785ed8019e0fb2006783388019e110e006783338019e05ae0067830a8019e0d8e0067830e8019e04d60067814f8019e03c6006784bc8019e157a006785f58019e0a3e0067816f8019e0bce0067815a8019e00d6006780328019e00ce00b9803482b22016f0b1b005bc015c016f0c13005bc084c016f0009005bc0044016f002b005bc021c016f0017005bc0074016f0053005bc0274016f00ad005bc2f6c016f07d9005bc3034016f) (ReplayFast.packedGroup 2 0xa605b600298181800a6181600298299800a6005200bb8042802ee028e00bb8493802ee0c1e00bb8256802ee05ea0792805cc0b6c0173029b005cc302c0173037b005cc0dfc017300f1005cc1cd401730555005cc14cc0173015d005cc03dc0173016704d94019e1636006786058019e181a0067802b8019e0022))))
def a18 : List (Nat × Nat) := [(20,0x32e87141c008003e81e40c005b02c00f8076038017808003e00e), (41,0x6b107c03c41c80e006a0300100079), (51,0xf807883901c00d406002ec100079), (78,0xf807883901c00d406002000f203f), (80,0xd6065d0e282000fa079030808003a019), (86,0x1ac038a0ff07c03901c00d4068030016e0a104c024410007d03c818407c02f), (91,0xf807883901c00d40600270100079), (92,0x3b59ac0cba1c507c038010007d03c816407c03b010007c03200e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6150014c0df4005309670014c303c00530c070014c0ddc005303730014c1474005306670014c1994005306630014c0ac4005305650014c031c0053010302aa4003600ae000d858d800361826000d8150800360052000d8006800be06e6002f81bb800be181e002f830d800be12ce002f8068800be039a09308006c302c001b0c0d0006c1994001b06630006c0034005f02e10017c00d4005f0c090017c301c005f03770017400d605620035816b800d6060600358212800d60b1a00358301800d61112053a8017c198c005f08310017c15b4005f04030017c304c005f0c0b0017c0a84005f06070017c186c005f06790017c1afc005f06710017c259c005f05fb0017c04240a390029802b800a6163600298609800a6054200298333800a6183e002984b3800a601a2002980e6824c2002701bb0009c06dc0027026b0009c302c00270c0d0009c00a4002703810009c0df400270c0f0009c0ddc002703730009c199c002706650009c198c0027000d0009c24d4002702e10009c004c005f08ef0017c00dc005f00350017c051c005f016704f44004e0702001381be8004e181e001381bb8004e06e6001383318004e0562001386058004e181a001383328004e126a001380068004e05ae001381bd8004e06fe001383108004e1282001385068004e0c3a0013830a8004e06060013820b8004e04f20013804d8004e011e001381c38004e177a001385ca8004e0a7e001383ca8004e1872001381888004e0546001380178004e0f62001382968004e0026005382408014e0eda0053801a8014e00b60053814a8014e0266005382468014e0a8e005381ce8014e126e0053827c8014e0a3e0053831f82efa005f06630017c0ac4005f02e10017c0b5c005f06210017c0c0c005f0c0b0017c0a7c005f037b0017c0dfc005f00fb0017c20f4005f047d0017c00bc00a700d90029c051400a701650029c1e0c00a705090029c0fb400a705550029c056c00a702f10029c02fc00a7053d0029c035c00a702fb0029c0bdc081900298181800a60376002980db800a604d600298605800a605420029814f800a6181a00298201800a60a7e002981c3800a60256002980148014e01d2005386078014e06ee005381b98014e0cce005383328014e05ae005380068014e126a005384158014e11de005380a38014e02f6005382cf8014e0aa600538409814ea00530c0b0014c100c0053053f0014c0e1c0053012b0014c0c0c005304170014c3044005303790014c0dd4005302790014c026c005300910014c199400530bd50014c1a7c00530bd70014c2f94005303730014c0c44005303770014c303c005306790014c3234005308410014c00a400a702810029c039c00a7012f0029c12ac00a7076d0029c055400a702610029c1a8c00a702890029c173c00a703dd0029c2f4c00a7031d00eb400a60cca002981b9800a606ee00298607800a60d7e0029830d800a605c2002985f2800a6184600298201800a60a7e002981c3800a606060029814d800a605420029814f800a618d20029834a800a602ca002980b1800a602e600298142800a601f6002983c1800a608fa0029825b800a60bee00298132800a6071a00298647800a60ca60029819282d62003b0017000ec021c003b002b000ec0044003b026b000ec0024003b0057000ec2c6c003b0c13000ec302c003b0c0d000ec0dec003b037f000ec0fa4003b001d0014c0e2400530bc50014c2ebc0053053f0014c30e4005303830014c100c0053099d0014c18540053061d0014c1884005306090014c04340053010b0014c043c005301870014c046c005306c70014c17d4005306750014c14c4005300290029c019400a70abf0029c2e1c00a701b30029c07a400a50065858d8019600ae006580048019600220065801580196010e0065800e80196178a0065800b80196175e006586068019606f6006581bf8019607d200658135801961816006581c4801960a7e006584ce80196021a0065808580196030e00658014801960806006581c08019606fa006586078019606ee006581b9801960c1200658298801960c420065833a8019618720065830e801960bea00658609801960c2a006583638019602360065808980196141a006581c1801960f2a006581098019604f2006580298019604ce0065805980196011e006585c6801960622006584bc80196157a0065856e8019616f20065828f801960fa20065831f80196146a038e8029c0e0400a7037d0029c303c00a703770029c0dcc00a70c0b0029c303400a7060d0029c182400a7061d0029c09ac00a70c130029c0a7c00a7037b0029c0dfc00a704670029c198c00a702e10029c040400a702b10029c163c00a70a850029c12dc00a702650029c0fdc00a704af0029c098400a701a50029c1bec00a703a10029c155400a700af0029c02f401ad002981c4800a60a7e00298201800a60702002981be800a6181e002981bb800a606e600298605800a6181a002981bd800a606fe00298304800a60a6200298310800a60cea00298609800a60c2a00298363800a60c1a0029830e800a618720029814d800a604d6002981f4800a60aa2002985be800a610f20029804d800a601220029813c800a6170e00298059800a6171a002983e9800a605c200298080800a6056200298542800a6096e00298132800a607ee00298226800a6130e00298130800a60a3e0029837d800a614320554800ec005c003b0087000ec00ac003b0011000ec09ac003b0009000ec2c6c003b0c13000ec015c003b0213000ec302c003b0c0d000ec0dec003b037f000ec0fa4003b001d0014c014c005303810014c1874005306210014c18240053037d0014c303c005303770014c0dcc005306670014c0b5c0053009d0014c02b4005308f50014c0e8c005308870014c2f6c0053053f0014c1f64005300b70014c099c005301b30014c02cc005308ed0014c019c00530c070014c02e4005300290032c151400cb05970032c218c00cb0065005dc095c01770ab5005dc09dc0189) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6210014c18240053037d0014c19d40053063b0014c303c005303770014c0dcc005300290017c028c005f09670017c09e4005f010905bc400a607120029829f800a60806002981c0800a606fa00298607800a606ee002981b9800a6181a002981bd800a606fe002985c3800a6181600298304800a60c7600298310800a60cea0029830e800a60f2a0029813a800a61822002985be800a60136002982f4800a602f609608006c015c001b00110006c0074001b01bb0006c06dc001b00170006c021c001b002b0006c09ac001b00090006c2c6c001b0c130006c1f6c001b02a10006c3034001b03030006c004c001b00a30006c24bc001b024b0006c09e4001b0a070006c0a64001b000d0014c0e040053) (ReplayFast.packedGroup 2 0x6c0044001b026b0006c0024001b00570006c2c6c001b0c130006c302c001b02a10006c3034001b037b0006c0dfc001b002b0006c021c001b00170006c0074001b01b70006c06ec001b000d0014c0e2400530baf0014c2e1c00530ba10014c14fc00530c390014c0b84005304030014c0e04005306150014c18740053))))
def a19 : List (Nat × Nat) := [(6,0x1f00f10720350180080), (9,0x38a0fe07c03841a80c005b828413009104001f40f202f), (26,0x6b104001f40f407902780f807602000f807403200e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8536800361002000d850880036070e000d80488302200070b1b0001c0a8400070c130001c015c000702790001c017c000700090001c0a5c000702130001c1f6c00070c0d0001c000c001b03810006c17f4001b06150006c0df4001b06c70006c303c001b05150006c0034002f0665000bc220c002f09cd000bc1f4c002f0667000bc09ac002f00b3000bc0ac4002f0011000bc301c002f0091000bc2a3c002f053f000bc005c003b024905264005e181a0017858d8005e0c120017830a8005e0bfa001780048005e18260017802b8005e0426001783ed8005e1816001781bd8005e06fe001785e48005e1796001783068005e0a62001781268005e14da001783548005e160a001781118005e0a1604548008c304c002307d30008c0c84002304170008c103c002303110008c16e4002307d10008c06ac002307b70008c0814002306e50008c0844002307a703e7400361636000d8150800361826000d802b8003604f2000d802f800360702000d81be80036181e000d828a80036181a000d82fe800360012000d8109800360fb6000d804d80036011e000d86038003614e2000d85e58003614220a6c8001c2c6c000702a10001c304c000700570001c09e40007005f0001c0024000702130001c1f6c000704030001c15640007053f0001c0e140007024d0001c288400070a6d0001c291c000702770001c0a2c000702230001c1fa400070a110001c0a340007000d0001c199c000700030008c30740023000f0008c264c0da5000386058000e166e000381c38000e0122000386038000e17de000385e78000e0d72000383518000e01da00038001817fa001f02770007c302c001f05150007c2f34001f0b190007c303c001f00ed0007c037c001f05f90007c02ac0d45000d813c800361106000d8525800360cca000d81c3800360136000d804982f9a001300570004c2c6c00130c130004c302c001302a10004c0a7c00130c0d0004c00440013026b0004c0034001301ed0004c07bc001301f30004c17f4001306170004c210c001308a30004c100c00130c0f0004c14fc001303770004c0e24001303730004c003c0013066d0004c1394001301bd0004c06ec001306650004c1adc001309350004c0e1c001306670004c21a4001300170004c0024003b0af7000ec05ec11dd0009858d80026181a00098006800260bfa00098201800260a7e00098609800260542000980078002609ca000981c3800260c2e000986078002606ee000981b98002600ae00098336800260cca0009814f8002603de000980f6800260012001d813c800760136001d802f83072002f0b1b000bc0034002f0617000bc303c002f0377000bc0dcc002f0057000bc0044002f000f000bc06ec002f0663000bc06f4002f0667000bc3034002f05fd000bc100c002f053f000bc304c002f02a1000bc1394002f0387000bc302c002f066d000bc1994002f0935000bc0a7c002f01f3000bc07b4002f01ef000bc228c002f06b7000bc0e24002f0843000bc0e6c002f056d000bc1b1c002f026b000bc0024002f0213000bc1f6c002f0b4b000bc305c002f0c1d000bc280c002f093b000bc093c002f01c9000bc017c002f0a39000bc147c002f0407000bc09e4002f0c07000bc26dc002f08ef000bc007c002f0391000bc02140b95000f858d8003e001a000f830b8003e181e000f81bb8003e06e6000f86068003e0bfa000f82018003e0a7e000f81c48003e053e000f81508003e03da000f80f78003e1146000f80088003e04d6000f80048003e082e000f802b8003e1826000f86058003e1832000f82138003e1362000f800b8003e1962000f80878003e003a000f814e8003e0052000f80158003e001e002f860e800be03ce005e8015c0a7c005702a10015c07cc0057026b0015c302c0057031f0015c06d4005701910015c1994005706b7048c400a6003a0029858d800a6181a00298006800a60bfa0029814f800a60542002980f7800a603da00298605800a6183200298213800a6136200298008800a604d60029800b800a61962002980b8800a602a600298089800a6021e00298201800a60a7e002981c4800a606060029830b800a6181e002981bb800a606e600298421800a60736002982b6800a6114600298619800a603e600298199800a606720029819a800a6065e00298004800a6082e0029802b800a618260029813c800a600be0029828a800a60bea00298014800ae0062002b8333800ae0066002b80d9800ae05ae002b8077800ae0e96002b8059800ae0b46002b814a800ae011e002b817a800ae180e002b82bc800ae0bca002b8188800ae12f6002b827c800ae0a3e002b831f81472005302790014c0c0c00530c0f0014c0ddc005303730014c09ac0053031f0014c06d4005301910014c06e4005304410014c27ec005306650014c198c005302610014c1b0c0053008f0014c0b84005301010014c287c0053048d0014c301c005303ed0014c0a64005302650014c0bf4005306190014c07140721001d858d80076181a001d8006800760bfa001d814f800760542001d80f78007603da001d8605800761832001d8213800761362001d80088007604d6001d800b800761962001d80c3800760c2e001d86078007606ee001d81b9800760806001d829f800760712001d84218007604fe001d80048007600ae001d8609800760fb6001d81c3800761516001d813c8007600be001d828a800760136001d803180076036a0664800bc0034002f0b1b000bc302c002f0c0d000bc17f4002f029f000bc0a84002f01ed000bc07bc002f0c19000bc109c002f0617000bc303c002f0377000bc0dcc002f0403000bc14fc002f0389000bc015c002f0c13000bc07cc002f06c7000bc228c002f0843000bc09fc002f0011000bc09ac002f0009000bc1f6c002f0b4b000bc305c002f0c1d000bc0724002f005f000bc28e4002f0901000bc23fc002f0279000bc301c002f0665000bc1adc002f0387000bc25d4002f0869000bc043c002f0afb000bc16440cc5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1785fa8005e0c2e0017830d8005e0d72001784018005e101e001780da8005e0166001785cd8005e0c4a0bf88006c2c6c001b02a10006c304c001b00570006c0024001b024d0006c223c001b07c30006c09e4001b0c0b0006c3044001b05250006c1454001b0b530006c303c001b037d0006c185c001b06790006c1ae4001b08010006c1ad4001b02150006c1cb4001b0b910006c30ec001b0c870006c06d4001b00b30006c2f9c001b06670006c203c001b062502904000e04f2000380048000e1636000386098000e00ae000381098000e0fb6000381508000e18220003802f8000e0006000d81b98003606ee000d81d780036181e000d81be800360c2e000d81c0800360806000d829f80036070a) (ReplayFast.packedGroup 2 0x360006000d813c800360012000d802b800361636000d8609800361816000d8150800361822000d8201800360ab2000d829f80036070a000d8126800360f86000d844780036001a0017859b8005e186a001781c38005e0c920017804b8005e190e001780828005e0136001786078005e17d2))))
def a20 : List (Nat × Nat) := [(1,0x7883901c00c005b82000f803f), (4,0xf80788390180080), (6,0x6b12e803c41c80e006002000f803f), (7,0x1c507883201800b105702440d406803080b8040019), (8,0xe283e41dc0e406a034017c0bb05b827c11c084)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5380088014e0cce005381358014e0166005383e88014e03e2005381828014e0856005381588014e050a005384368014e1362005383538014e1576005385428014e098a0053829d8014e0a3a005380858014e055a005380718014e05a60053830280fca006f0403001bc14fc006f0831001bc09e4006f0009001bc0a5c006f0057001bc2c6c006f0c13001bc302c006f02a1001bc0a7c006f0617001bc181c006f061b001bc19e4006f06bf001bc1ae4006f084f001bc1b1c006f06b5001bc17d4006f002b001bc026c006f0665001bc220c006f0c3b001bc1f4c006f0667001bc09ac006f00b3001bc32bc006f02b1001bc0b84006f0101001bc163c006f010d001bc042c006f011b001bc2a14006f04b7001bc0994006f03f7001bc1134006f0261001bc0694006f06fb001bc144c006f05f7001bc02bc006f00bd006b400ae0fb6002b8547800ae0fae03868011c09e400470c130011c1f6c00470a710011c0044004703870011c026c0cc9000782018001e0a7e0007858d8001e0542000786098001e00ae0007813c8001e00be000780048001e052e000783ed8001e0a2a000786078001e0c2e000780038008e1722002383eb82a3a000f0b1b0003c0024000f05590003c0a84000f0c130003c015c000f02790003c017c000f05150003c303c000f06790003c1ad4000f0c0b0003c1ae4000f06bf0003c20c4000f00030003c0a7c000f00070011c199c0047002b0011c3024004702db0011c0564004700930011c2d5400470c3b0011c06cc0047026b0011c02cc00470c310011c32bc004701010011c1bf40047010d0011c042c004701710011c129c00470023001bc20bc006f02c3001bc181407ed002b8333800ae1636002b8004800ae0ab2002b8150800ae1826002b802b800ae04f2002b802f800ae0a2a002b8607800ae0cf2002b835a800ae0c36002b8363800ae1816002b835c800ae0d7e002b830b800ae1822002b81d7800ae1062002b8190800ae0006002b8109800ae0fb6002b814f800ae081e002b8188800ae0022002b8597800ae0cca002b8657800ae0216002b8089800ae02e2002b8015800de08ce003780cb800de064e00378488800de005e0037813d800de1336003782fb800de0a3a0037807e800de000a003781f1800de089600378147800de0dae0037822e800de05320a3c8002c09dc000b01cd0002c147c000b0b0b0002c1cec000b02990002c0014006f0a3d01c6400be1826002f830d800be0d8e002f830b800be0542002f802f800be0642002f820b800be0426002f83ed800be065a002f800f800be039e002f82f6800be07c6002f811381f3a005703110015c2c6c0057040f0015c015c00570c130015c0a84005702790015c017c005705150015c303c0057061b0015c1b1c00570c0b0015c1ae4005706170015c3044005703af0015c0024005703210015c084c005707db0015c0a7c005700190015c034c0057051f0015c1474005702df0015c0ad4005700290015c2d440057087d0015c0c9c005702770015c24440057001f0015c09ec005705f70015c2c2c005704190015c0a640057027100ee400a605a600298158800a615020a848003c2c6c000f00090003c1564000f02a10003c304c000f00570003c09e4000f005f0003c1454000f0c0f0003c19e4000f06b50003c100c000f06070003c0e6c000f0c0b0003c1ae4000f061b0003c185c000f0c110003c0ebc000f056d0003c000c000f029b0003c084c000f029f0003c220c000f06650003c024c000f0be70003c1ff4000f0b2f0003c198c000f0caf0003c0b84000f01130003c001c005301910014c00a40057021b0015c28b4005702230015c110c005704b30015c1b0c005701f50015c1f3c005706e503e8400a600ae002980c8800a6163600298150800a618260029802f800a617ce00298188800a60a2a00298607800a60c2e002983fe800a611060029830d800a60d8e00298608800a6075e00298004800a606420029820b800a60426002983ed800a6065a002984c8800a610ca0029828f800a6003a0029828e800a6003e0029815a800a612220029835d800a606320029856c800a60686002981a2800a60c3200298138800a60052002b81f1800ae041a03e48014c09dc0053019f0014c126c0053028f022f400760642001d80e7800760f8a001d84da80f8a000f02e10003c0c44000f0c130003c186c000f06c70003c185c000f02a10003c017c000f03210003c084c000f07db0003c0a7c000f00190003c034c000f081f0003c147c000f051d0003c09dc000f02b50003c0074000f001f0003c09ec000f05f70003c001c0e75001f820b8007e1826001f81508007e065a001f80068007e10ca0210800ec0c84003b0911000ec0c64003b07ed000ec22ec003b07e5000ec0d0c003b06c3000ec1864003b06e5000ec09c4003b0391000ec04940935000d820b800360f4e000d82b98003610ee01d88001c09e4000700090001c015c00070b1b0001c304c00070c110001c000c001b000d000ec0dcc003b0377000ec0ec4003b0c0f000ec0df4003b0617000ec0e04003b0403000ec14fc003b0385000ec1f0c003b0801000ec0ebc003b009701c3400360006000d813c800360012000d814b800361636000d86098003600ae000d8109800360fb6000d8605800360542000d86068003606f6000d81bf8003607d2000d8006800760702001d82fe800760c2a001d83048007606fa001d8607800760a2e001d800b800760a2a001d83248007600fa001d804a800760112001d84e6800760fa6001d80da800760166001d86038007604d6001d8547800760cce001d8158800760a7e001d81c1800760746001d8306800760a62001d82b3800760742001d8318800761796001d812680076069a001d823b800761422001d83e7800761122078a800bc0e04002f037d000bc303c002f0517000bc2c6c002f0c0d000bc1854002f05fd000bc09e4002f0057000bc304c002f07db000bc0724002f0a7d000bc1fcc002f07d3000bc1f5c0481) (ReplayFast.packedGroup 3 0x63804d8018e0122006383328018e180e006384418018e0cce0063802d8018e04d6006380598018e1382006381588018e05c2006380808018e0b1e006380868018e150a0063812d8018e096e006381328018e071a006380e28018e040e0462802dc199c00b70727002dc198c00b706d3002dc0ac400b7058f002dc2a1400b7025b002dc099400b7043d002dc232c00b7082902184014e006e005386078014e06ee005382018014e0a7e005384188014e16360053820b8014e04f2005380048014e052e005386098014e00ae005381098014e0fb6005386058014e05420053814f8014e181a005380158014e020a0053804d8014e0122005383328014e180e005380cc8014e1106005384868014e0b72))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x780018001e05360007813c8001e1636000786098001e00ae000781098001e1816000781508001e053e000786068001e0806000782ac8001e10620007829f8001e000e0037801b8014e00a60063819b8018e03da006381998018e03de006380f98018e084e006383768018e1146006384d88018e0d8e0063811a8018e046e006381c38018e0f9e) (ReplayFast.packedGroup 0 0x780048001e0642))))
def a21 : List (Nat × Nat) := [(1,0x3c41c80e006002000f803f), (2,0x17e0aa817c09603c417c0bc05d82c816209104202000fa06102680e8052004), (3,0x6b12e803c41c80e006002dc10003f), (6,0x1c5064031c17c0b805b82c815c0a8), (11,0x35803c41c80c005b02bc10003f), (14,0x1f20f107703901a00cd05b82a4122088), (15,0x7141dc0e406f03501a00c805f02e016e0b205702a011c084), (17,0xed65d00e283e41e20e406a03401760b7047021007e02f), (20,0x55408c02000fa06102f014007e029010007c03a019), (21,0x3b583c41c80d406782f80fc078), (23,0x197c38a0f907883901bc0c805f02dc164091), (45,0xba00d5068032018a0be05d828013e098048823810808003e81840bc050)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x7d10011c1214004706e50011c01340721000781888001e0c7e000785248001e0722000781fb8001e071a000783728001e04aa0007854681f42000b0b1b0002c0a84000b0c130002c015c000b02790002c017c000b00030002c0024000b02970002c1f6c000b0c0b0002c0a7c000b0c0d0002c0dec000b037f0002c0fa4000b00070002c0e04000b05fd0002c1874000b06090002c0df4000b0c0f0002c1454000b00050011c301c004700910011c023c004702db0011c00ac004706650011c14fc00470c390011c220c004709cd0011c0e8c004706670011c09ac004700b30011c1834004705310011c23f4004702b10011c04040047010d0011c042c004701710011c2a14004704b70011c1aa40047007f0011c0fdc004708fb0011c129c004702c30302400161636000581508001618260005802b8001604f20005802f80016000e000581c08001606fa00058607800160a2a000581bb80016181a0005830a800160d8e0005830e800160bfa000580048001606420005820b8001600060005814d800160426000583ed800161816000581bd8001606fe000581f480016081e000581888001614e20005800880016004600058332800160a7e000583ca800161872000584768001607460005830680016165e000583bd800160226000580b880016006e000583338001600a60005823380016064e000584888001600c60005828e80016003e0005813d800160aaa0005807e80016000a006581f180196018a00658147801960dae0065822e8019605320a3c8031c0c9c00c703110031c073c00c702250031c17b400c706dd0031c1f3c00c701a90031c1b940ca50053829f8014e181a0053858d8014e1816005383068014e0ef6005380b88014e0226005380888014e0216005381bd8014e06fe005381528014e10ba0053804d8014e1872005382078014e0702005381be8014e181e005381bb8014e0c420053830e8014e0c2a005382fe8014e04f20053802b8014e1826005381508014e0032005380698014e0a3e0053828e8014e056a005380358014e0c7e005380148014e0a7a005385d18014e0b820053843e8014e064e0053800281552006f0311001bc103c006f0a0d001bc1874006f0615001bc17f4006f0c13001bc084c006f0a65001bc198c006f00370029c064400a700530031c086c00c70a2d0031c088c00c704b30031c1b0c00c704430031c1f3c00c701f50031c1b940fa1005386098014e0c2a005383638014e141a0053830e8014e0bfa005381508014e00be005381908014e0536005381098014e0fb6005383158014e13220053800e8014e0a3e0053828e8014e003e0053815a8014e00d60053831f8014e0d76005385248014e071e0053851480e32006f0311001bc103c006f0c13001bc1b1c006f02a1001bc017c006f0213001bc0064006f00d3001bc207c006f051f001bc1474006f0277001bc0ad4006f063f001bc2924006f038f001bc0fdc006f038d001bc1b94006f0255001bc2a340fa1) (ReplayFast.packedGroup 4 0x4b81be8012e0702004b80048012e0cf2004b835a8012e0c0e004b84278012e0c2e004b802b8012e1826004b81508012e053e004b86088012e06f2004b81ba8012e0032004b80698012e007e004b85578012e0c6e004b83208012e10be004b807e8012e0502004b83f782e5a007f03ad001fc0eac007f006b001fc0b4c007f0111001fc044c007f0115001fc18fc007f0579001fc00fc0097087f0025c12140097004b02b74008e1636002386098008e0fb60023802b8008e0426002380048008e06e6002381bb8008e181e0023830b8008e0c36002383638008e1812002380088008e1816002381be8008e0702002382ac8008e0d720023833c8008e0d6a002383038008e0806002381cd8008e1822002381508008e00be002381d78008e109e002382b68008e0d7e002381908008e053e002381bc8008e0ffa002381ff8008e0046004d8135801360322004d8657801360226004d801e80136000e004d80e780136044a004d836e80136148a004d82328013607ca004d80e280136062e004d818482472007b06c7001ec084c007b01cd001ec2644007b03e5001ec28b40d99000781d58001e075a000783508001e00d600068011c302c004705f50011c0c4400470c130011c1b1c004702a10011c017c004702130011c0064004700d30011c207c004703ad0011c1a84004703ab0011c09dc004700070011c044c004700690011c1aac004702830011c1584004706c30011c0d6c00470a8d0011c00f40047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7db0002c302c000b02a10002c0a7c000b0c110002c0de4000b03750002c105c000b03210002c017c000b00050011c0dcc004703770011c0ebc00470c0f0011c0df4004706170011c181c0047061b0011c19e4004706bf0011c0e04004706c70011c100c0047056b0011c15640047084f0011c14fc004706b50011c1ae40047002b0011c0a740047009b0011c024400470c090011c0c44004700110011c196400470c230011c17d400470023001fc0ff4007f004b001fc09ac007f0467001fc32bc007f0197001fc0c9c007f0063001fc2444007f003f0026c00bc009b01cd0026c214c009b06d702254012e1636004b86058012e06e6004b81bb8012e181e004b835f8012e1846004b82fa8012e0d72) (ReplayFast.packedGroup 2 0x4b81358012e1816004b835c8012e020a004b804c8012e00e6004b80598012e0956004b81588012e02ae004b82b381a52007f0c11001fc06d4007f000b001fc08540a490023813c8008e0426002386088008e121a002383738008e042a05248002c000c000b029b0002c09e4000b00090002c0a5c000b0b1b0002c304c000b00570002c084c000b))))
def a22 : List (Nat × Nat) := [(2,0x3c41c80e006002dc10003f), (3,0x75639697e8ba25540e284b01a80be05d82dc15c0ac054026410807d01d00bc03a004), (17,0xfe07883b81a80cf062830016c0a0048821007e02e), (27,0x1d00d6065d2fc1740aa81c509603e41e20e407002f81760b704c82440fa02f), (30,0x3e41e20ee070035019e0c506002b413c09c04c8244108020), (31,0x7141fc0f106a030016c0a104c824407e02e), (37,0xcbe5d00e285f814209104001fc0fa06e03080fc06e019)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1629 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1629 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1629 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1629 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1629 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1629 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1629 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1629 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1629 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1629 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1629 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1629 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1629 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1629 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1629 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1629 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1629 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1629 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1629 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1629 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1629 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1629 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1629 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1629 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1629 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1629 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1629 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1629 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1629 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1629 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1629 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1629 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1629 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1629 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1629 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1629 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1629 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1629 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1629 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1629 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1629 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1629 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1629 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1629 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1629 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1629 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1629 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1629 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1629 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1629 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1629 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1629 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1629 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1629 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1629 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1629 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1629 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1629 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1629 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1629 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1629 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1629 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1629 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1629 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1629 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1629 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1629 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1629 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1629 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1629 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1629 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1629 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1629 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1629 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1629 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1629 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1629 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1629 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1629 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1629 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1629 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1629 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1629 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1629 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1629 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1629 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1629 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1629 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1629 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1629 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1629 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1629 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1629 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1629 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1629 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1629 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1629 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1629 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1629 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1629 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1629 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1629 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1629 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1629 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1629 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1629 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1629 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1629 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1629 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1629 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1629 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1629 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1629 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1629 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1629 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1629 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1629 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1629 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1629 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1629 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1629 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1629 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1629 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1629 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1629 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1629 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1629 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1629 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1629 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1629 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1629 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1629 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1629 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1629 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1629 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1629 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1629 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1629 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1629 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1629 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1629 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1629 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1629 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1629 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1629 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1629 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1629 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1629 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1629 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1629 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1629 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1629 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1629 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1629 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1629 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1629 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1629 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1629 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 33, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1629 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10145) : outRef i%2≠0 → outRef i/2<1629 ∧ newAt (outRef i/2)=i := by
  by_cases he0_79 : i<5056
  · by_cases he0_39 : i<2496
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
      · by_cases he19_29 : i<1856
        · by_cases he19_24 : i<1536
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
              · by_cases he22_23 : i<1472
                · have h := routePg22 ⟨i-1408,by omega⟩
                  rw [show 1408+(i-1408)=i by omega] at h
                  exact h
                · have h := routePg23 ⟨i-1472,by omega⟩
                  rw [show 1472+(i-1472)=i by omega] at h
                  exact h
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
              · by_cases he27_28 : i<1792
                · have h := routePg27 ⟨i-1728,by omega⟩
                  rw [show 1728+(i-1728)=i by omega] at h
                  exact h
                · have h := routePg28 ⟨i-1792,by omega⟩
                  rw [show 1792+(i-1792)=i by omega] at h
                  exact h
        · by_cases he29_34 : i<2176
          · by_cases he29_31 : i<1984
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · by_cases he32_33 : i<2112
                · have h := routePg32 ⟨i-2048,by omega⟩
                  rw [show 2048+(i-2048)=i by omega] at h
                  exact h
                · have h := routePg33 ⟨i-2112,by omega⟩
                  rw [show 2112+(i-2112)=i by omega] at h
                  exact h
          · by_cases he34_36 : i<2304
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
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
    · by_cases he39_59 : i<3776
      · by_cases he39_49 : i<3136
        · by_cases he39_44 : i<2816
          · by_cases he39_41 : i<2624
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
        · by_cases he49_54 : i<3456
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
              · by_cases he57_58 : i<3712
                · have h := routePg57 ⟨i-3648,by omega⟩
                  rw [show 3648+(i-3648)=i by omega] at h
                  exact h
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
      · by_cases he59_69 : i<4416
        · by_cases he59_64 : i<4096
          · by_cases he59_61 : i<3904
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
        · by_cases he69_74 : i<4736
          · by_cases he69_71 : i<4544
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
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
          · by_cases he74_76 : i<4864
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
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
  · by_cases he79_119 : i<7616
    · by_cases he79_99 : i<6336
      · by_cases he79_89 : i<5696
        · by_cases he79_84 : i<5376
          · by_cases he79_81 : i<5184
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
          · by_cases he84_86 : i<5504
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
          · by_cases he94_96 : i<6144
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
      · by_cases he99_109 : i<6976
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
        · by_cases he109_114 : i<7296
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
    · by_cases he119_139 : i<8896
      · by_cases he119_129 : i<8256
        · by_cases he119_124 : i<7936
          · by_cases he119_121 : i<7744
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · by_cases he122_123 : i<7872
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
          · by_cases he124_126 : i<8064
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
          · by_cases he134_136 : i<8704
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · by_cases he137_138 : i<8832
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
      · by_cases he139_149 : i<9536
        · by_cases he139_144 : i<9216
          · by_cases he139_141 : i<9024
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
        · by_cases he149_154 : i<9856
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10145 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10145 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10145 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10145 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10145 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10145 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10145 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10145 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10145 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10145 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10145 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10145 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10145 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10145 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10145 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10145 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10145 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10145 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10145 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10145 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10145 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10145 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10145 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10145 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10145 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 29, newAt (1600+i.val)<10145 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1629) : newAt i<10145 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he13_19 : i<1216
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
      · by_cases he16_17 : i<1088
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
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
