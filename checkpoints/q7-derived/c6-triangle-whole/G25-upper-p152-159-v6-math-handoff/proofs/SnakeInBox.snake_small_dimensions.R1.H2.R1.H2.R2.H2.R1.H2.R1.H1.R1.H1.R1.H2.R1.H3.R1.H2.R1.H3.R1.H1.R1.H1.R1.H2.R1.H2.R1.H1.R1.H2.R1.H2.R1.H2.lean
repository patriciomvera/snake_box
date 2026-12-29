import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x2532864a15680a151053e41e85404781074a0ce809105435a4760357475e808074d079074906d41b053814c052ca072806102cbbe0d243482ee4bb5a0167fa25c01c125b41c00aa02ad0a967ed9f801a30c8451c067819d0c7031b10384030ff43fc0c4030c0c2c2ba0ad4193063818c else (if page < 2 then 0xa23e86ba16e826a045a3068c8e01339d9392d34b5f2d318df6378b591f387bd1ef18d81f007bf64d041c61c186d61b28590b582d561a02d46195864051186f0501869619e883a1f2872a19e858a112837a08e80d39015a65aa8dc1372d33e3749347a1c68662e251bf2e6a870a158934 else 0x78221c5870a1c1781604780cdeb0777e8cda24e879a055adba35e8d5a24a86ea0528d35961665a3528cba2a2891a17684aa04e8d2a14d5555561b69a32a890a1b285ca0ee827a04a8d14df137e4e0137b6d9537d6dfe8c9a3168aea0c281ba00e7f64a692994aa52a6467d8e9639db61)) else (if page < 5 then (if page < 4 then 0x670999166659968151fc59aba6ab7d126f77d066f49bce6a89a9e6a29af9e249afd880621d8868d998366105832611583f612183561018448d2e33c8d0e34658154e6901e1d1851e45f844644c92f1f3d9261e1d78720a682fa20b8cba0cf889e2bf8cb21c880f60427c8e2907c821cf else 0x6e0db786da9b266b89aca6aada98690994963ad73756e14824e252ab47bd1ae422502a3820cf42f3cb6426489071f5055310803660b7014b9a3268e9a4a68f9a4e6979842784986e783987a7c79d167209f1247491ce4728c2271789aa27389a676585766e29c3e7259b7e15e9c1a705) else (if page < 6 then 0x30f8c3d309cc223054bfc2fd8a722990a5d296ca5a2964a532924a482894a1728249e627609ab21e886e21b485d2170858193864a190c63f18ec63a18e463818d863518cc63118bc62c18a4626184060a17e05f517985c71660581158669d616dc127031bfa6fd9be06f71bc86e7db8c else 0x57595d257455cc57294ca53254bf52e14b752d94b552d14b352b94a9529d4a64c012f94bd92f24bb92ec4bad2ea4b9d2e44b8d2474915244490d24248cd232488921747f0fb23ec4fb03e44f893e10f813e00f7a35d0d353450c7a31c8c6e31a0c673194c643184c5f3174c533144c50))) else (if page < 10 then (if page < 8 then 0x40888fe408547e51f547b4054f8d3dd0f663d948ef215481420208070d283230c7c3120c3c30a07141aa06981a0064818b04cc11f04180fb20c43530734195a45daf665a19646589961658195965619576559955649591d63118b562d18b362c98b162c18aa62a18a762998a462855d9 else (if page < 9 then 0x7c01e0d7779d8b75b1d4f7509de7750dd356f61bcf6f311ee47b5b8047b1b7e6df1087421989c6d990856d8102461e8fc03eedb813ee9b643ee4bcd6ae0bcb6ad9ab226449906a4898f6a3d87421ec8736af08726a596b233812904a2d62156b4b42462950c40a48fa5b00900408c8ff else 0x9b761833b610443b513fc86a668163527d9928a6fe92866fd92826fc9f167c3903a40d9eea7b68f666bc9aee6ba9ee67aa8aa22a58a9a780877e1db9b326cb87767669ae26b79ada76774b263b8bee4d097be5da895a468961a1828f721968f6257186623d695be56a8639f3e7c3df0c)) else (if page < 12 then (if page < 11 then 0x49e690763bc00d0044f613d80f5f3d54f53003c8011ffc7f31fbc0240084019005c01600554fe4c5d25e448d61b6c559d33210a7a6cf9b3d6ac1a6764adbc26dedb7a01658cd6fb5bf35d3d9be7045c07a43a905a412903a406900a3fe8fea3f68fca3ee8f900f4370774669e9c7a6ed else 0x705de54995e659996dfef8001e678ebe6d5906e07281c24ac92ae786768c26702007cf4a969113fb15694dc060399f929238cd67756813202e40a3891d59432e31b2da429d343214a7b29d5ea487a19b300ddf7266541630a75f4a3abdbea654937118f99144fa4f4c7d48f8c5bbdf69) else (if page < 13 then 0x646c4d7012004b0010ed53b4cfd10f3c3d8564d59f5b956e7121449e13413fe4ffc4cf13a421307b037308f088708d43920e681fa7601d9505c661d799217486ee3940909f637d7263579d1eed92242f77e862889e3e1ef9b521ee79382816a722b07f9a5520f8e3987a3a54a953a54c else 0x53dcfcd561c3710c20ba7418d274069de1b99e26003dfc127883dd7779ce01b82cc24f97f1ffb0bb8bb352f0173579417a05e41727965ee19231ee27425ed697a1dc1734674e228c7961bd088589d4ed006ac1b90d5670b7f68d6e48f0003054c1514bd194f017429c5bc16a43170c5a)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x1e6829f62b98af21f9d7e10e074d204e90f08d02a10e603be53bdb2b628876e01c00300205a433f1c8806f469121d4c7366921a570dc802f07996e9971ddaa69512c2675192c64b5260675561d5401319633da506ab1a47694e60d0e912fa7b8cfa6769a48d75b8b50389034e8974abc else (if page < 16 then 0x56155471d5529379d4df731d14f237cc1a2751490d04bdc046ee45a087f85ba16249de29a8bea26f53166ed12ef3f2800c4aa8e870a5066a58dc46d0fa48bc056066d09ec334555d61766607304f39f7004edc941ce010c4dd9bbe4f81b2c928e90b3f208814a35dfa6c4c79b1c1da56 else 0x76a171b5c54ddf56523b569f1d2906f137487c98308d9d1f0792d37539784d39d7069011759c57f74fe64f493d53adc26b39ad31f609171c6cc8da33ad63b176404370305b334dbd3616cc44666a6ce6c3f501eb0f3078549dc1e12bd51ba1d2234124dd1691be110165683330794950)) else (if page < 19 then (if page < 18 then 0x700444f2e04cb109921729ecc4400e6ce514318e546edc11726dd7115c38c82349d92219549993638d8029f1a4629e1b07364cc863d8cf6433d9c266cd5e726e60a8a6e6a3338ca646765b133b6f4c3d3973850920fc47811825e987d9e6389da5346fa26d160bdb501e7c14d53ba5fb else 0x2fbc9e029bd30c4c1996d72314b170f1c877235c892019c8f706d52b5f0584f8fb57b05b7968c397d61317f420107bccea675d03b40ac8af670194a8a00e4f67199654921d6613197dc4011e1565ac45b051d3554a7c77c1ded5823e71d8d9a40a809899bc005186c86ca045f8a35d91) else (if page < 20 then 0xdf8e2d1c9c6d00f9832f11a5ca63b442914cd557b994a22446554d5932a64a2a7445071c93781ed537923d183b896e0065fa15da2d7183c6fc66896eba20231edaf86bf67a8018809d1d1c15936e43434701e5279a9ff3884165d792209e9c5a16d0938bf0015c08c39a125c83309be else 0x521472d5a411be06cc197461058c2c387335c34e28712022a664183918012af8edd5b338f994b090492c742036e7649f941d2dbbd864199e39993e1115456886fd9d1052581795926456fbcb5479e824882dd6bea421aeb64712de6d4c7d168e05583b64e2e0deca8239bcb3a1dd61ed))) else (if page < 24 then (if page < 22 then 0x55f9d9a1949ff12e2a38096652811d39b366cdc22996b9c7398b9d17745a6d994b599a65cdc2066b608c6671c24665dc7c7445ae86caa01e8c4803271ee5698b625257ffe17873ae7288ff27346f2a7a79ca635d9cd6760947a25f8d5e7499e98ffaa4557db992cb6519e86f32db8f71 else (if page < 23 then 0x71f571254d9ccc92393cc0ea5e39513d09959e5979764d6167575d338071d076741e6c97f61f969543304989b6da3e1e60a3dd209276c034959c4242df02eb1b34001808d5f075d9c6f4e1dcf673e5c6b671e1ca801e0e04e05d5095b1b544d100796d2d3858986353881948d959a676 else 0x10e9ce5270183801c57b9042533c543d3ac277c9c327085753f1865321fdc0318b5a866c2167892a0e4439804636d3813a95d9d1e912038f1125bb861320d124442e266ed9d65c910474ed43cd0e5996e8dd667598319bf794e5b766e598c99c8e3b114d9a67d902ae66259a238994f6)) else (if page < 26 then (if page < 25 then 0x114595464240ab8351ba464298d00afc7b6066866010f44231bb17bb1b1821c08202e3141c995606d80f8cf94a516a45ef4f7cbe64ec8a5e13604a58a15b9e80156c2737dc0258691f847ccbeb96bd5ee484c9b58ab62f78ae54f542687b8524d4e12bed37a426cbd08f8c2a273b41df else 0x6099c0f727173252e9d546f69e3e769df6179c18775c1e5925c41bff60661e76ff256897cd70027702de1a386c78238b05989d5fe7415a805ee93c06f4865d4a246595c8970371b16f78b186ea5be197d3e0809e1a2c6895c8c9da4ee1b062c283e57585b9766959a445d51544925c8a) else (if page < 27 then 0x66a570a35425f14cdd3465c18e69662d6c73ac1971738d97b55ad84b65ea1da73ea1ad73998217130e3d58e58121815cb6298225e4ddc9b41adc6ca1f0c6c91ae134e657078c2fc54f1180572166b826f0ea8ab902082702e5168265fdfe8608868d72624a971c478411852b111b0d36 else 0xa461cb70eedc9d66ad36066b134d5b34afa1fa4e526f99cfe)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x60147d7088461b0000e783890c8c0945be65c516b61c2445763044346364582100874f116c56f4e6461a6fa91a963098c062fce7d65122461af4e7039887d639bce6e664c130226058c0198e741a413ec2a08250299804b17c4618190481819bd98818084f0666477a399119e652d99a else (if page < 2 then 0xa3ecb9ba3ee8fba3ee8fb2e768fba3ee8fba3ee8fba3ee8fba3ee8fb8a528fb601a8fba3ee8fb017a8fb3e6e8fba3ee8fb1aea8fb582e8fba3ee8fb74568fba3ee8fba3ee8fb1b689aaa3ee8fba3ee8fba3ee8fba3ecceca3ee8fba3ee8fba3ee8fba3ec45e2a50728869c704a3ee8fb else 0xa3ee8fba3ed4c9a3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb654a8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb05de8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb)) else (if page < 5 then (if page < 4 then 0xa3ee8fba3ee8fba3ee8fba3ec895a3ee8fba3ee8fba3ec72e73a28fba3ee8fb659472da3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb068a8fba3ee8fba3ee8fba3ee8fba3ee8fba3ec1d0a3ee8fba3ee8fba3ee8fb228a8fba3ee8fb else 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ec45ca3ee8fba3ee8fba3ee34ba3ec1bfa3ee8fba3ee8fb) else (if page < 6 then 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ed942a3ee8fba3ed4caa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb else 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb71de8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb09e68fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb322a8fb))) else (if page < 10 then (if page < 8 then 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb else (if page < 9 then 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb else 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb)) else (if page < 12 then (if page < 11 then 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb else 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb) else (if page < 13 then 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb else 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb else (if page < 16 then 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb else 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb)) else (if page < 19 then (if page < 18 then 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb else 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb) else (if page < 20 then 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb else 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb))) else (if page < 24 then (if page < 22 then 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb else (if page < 23 then 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb else 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb)) else (if page < 26 then (if page < 25 then 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb else 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb) else (if page < 27 then 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb else 0xa3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fba3ee8fb)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x9b02d80ec03e01c00dc0640169784b65e129978447780fc05e00fde02f013803f780fc05e027de02f015803f780fc05e02bde02f015809e5a11d968447680b405600dec05e02b005eb01780b4057780b405600bec05e02d015ca42239c05e027003e701b80bc04fb80bc04e007ce02f014809f701780a404f7c07e01f007df00f805c01ff00d805c01f1d08cc742237403a01b006db01d807c0376c03e01b005f601f00d802ed80ec03a01bec03e01d00dc6422317087d701b806402fb806402e007ae01f00c805fe01900b801e8804401a009a20110078026200f00680261e10d878426f00f803c00f7807c01e00bbc03e011007de011007801fe011007801ef008803c017f008803c0173405a01d006cd016804401b3403a011006da01d0088036d00e80340176804401a00be804401a00b9202900880264806402200992029004801e48044012007c8044012007,0xa780a1409fe09e809d209a409760948091a08ec08be08a8089208640837080907dc07af0799076b073d071006e206b506870659062d0617060105d305a50577054a051c04ef04d904c304950468043a040e03e003b203860370035a032d030002d302a6027a024d022101f301c50197016a013d011000e400b60088005a002c0000) else (if page < 2 then (0x1610a0d8425b61094d8423361088e102e81640a3840be05d028ff030817c03f840ba04d00ee102e816c09be40b204900cf90308164033840b204900cf90308164093e40b2057024e102c815c033c40c2051008f10288124023840a2049008f10308144093c40a204d008e10288134023c40c2051026ed026811401bb40ba04d022ed028813408b740a204d022d24253a4092045004d90248114013a40b2049022d10248114013a40a2049022d9028812408b8a0550228017140aa04d022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020c102080fc0738204101f80f6080fc05e01f8203f01b807e080fc06e02f8203f01d807e080fc07602f9d84be7612d9d02e807c03c01d80c805401a9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401a9b84be6e1299b02d807c03801b80c804c016,0xacd0ab70aa10a8b0a750a5f0a310a0309d509a70979094b091d08ef08c1089308650837080907db07ad077f0751072306f506c70699066b0655062705f905cb059d056f0541051204e304b4048504560440042a041403fe03e803d203bc03a60390032c02fd02ce02a002720244021601e801d201bc015800f40090007a00640000) else (0x16e09f04b821f5c16e09904beb827c132097b704f826412f3e09904b821f3c15e09f047e7827c12208fc9054826411352099044821efe161bf8506fe12fbf8447f81dc0de05fbe85e6fa171be8506fa12dbe8446f616dfe07b02d80eff81ec0d603bbc85c6f2161bc8526f2141bc84a6f211fbc8446ee16dbb849fc81dc0ce037fe07903b80dff81e40ee067b88586e2141b884b6e2129b88476e2119b88446de16dfe06f03380bff81bc0d602ffe07103780bf881bc0ce02ffe071037819f881bc0d602ffe07103781aeda15fb68576da14bb6846eda117b6843eda10dfa06d02680b7881b409a02dfa07103680b7881b40d602df206902480a7c81c40d2049f20690338127c81c40d2067,0x859082a07fb07cc079d076e073f071006e106b2069c06860670065a062c0616060005ea05d405be05a8057a054c05360520050a04f404de04c804b2049c04860458042a03fc03e603d003ba03a4038e03780362034c031e02f002c2029402660238020a01f401de01c801b2019c018601700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x3b81bc0d0067832818c04ede068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013b3c1960c7047e8833418a08ddd068833418ba20cd06583176c19e0cb045f5836c19e0cbcf066832c117d60cf066832f6c19e0cd065f483441920c5d9068832418bd20c906383174419e0c9063e7832418e087d7067832418fca0c50428117941aa0c5022ea833418a04580030417c0bc05c02c01410106082840830106082c4083820b10508106020c105e81070417a0b1020c041820bf020e082fc142041c105f82c4083820bf05e8107fc1820bf04fe082fc15e09fc105f82dc13f820bf05d827ef81780bb05902a813403af605f02e016e0b204b00dbdc16e0b3053db82cc14e097f106082c4123e20c105882a7041620a9048e082c415e0a9c105882bc15bd60bb055822fac1760af055db82a414e087af054829c10f820a104c82470414209d048e0828413a099e1060828413f820a104f82470414209f04ce0828413e09dc105f828413f7e09f04d825e7c136097047d0827c13608fbb04f826c117b609f04e826e7c13a09b045eb82dc13e097,0xcd60c800c2a0bd40b7e0b4f0b200af10ac20a930a640a350a0609d709a80979094a091b08ec08bd088e085f083007d907a90779074a071a06eb06bb068c065d062e05ff05d005a10572051c04c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7581afa40d3ce067e1030ef817f740bbb2059d702be881473409b92049bf01fdc80e6cc0675e02fad016d580aea40534e027a5012cf807e7403b3601b9900ccb805e5402b220118f007c680362c0171200985002c041e20e1060c041fa0e1060c041fa0f1060c041fe0e1060c041fe0f1060c041fe0fd060ff83ec1b60bbff07d83ac1b7fa0fb07582eff41f60eb06dff83f41f60bbff07e83ec1d70107883a41a3fa0ed0758337f41e20ed075fc83a41920a9f10748324153d20e706482a7f41ba0cd04efe83841ba0cdf906c8324133f20e106c8267841b20c904cfc83841b20d7f10688324123e20e10688327c41c20d1066f883841a20cff1068833c193a20cf0668247c41a20cf066f0834419e0cd,0x8870872085d08480833081e080907f407df07ca07b507a0078b07760761074c07370722070d06f806e306ce06b906a4068f067a06650650063b0626061105fc05e705b705870557052704f704c704980469043a040b03dc03ad037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x33817409c02700e8039980ba04e013007401cf805702700f002e00e6602b813804c01700733815809c02700b0039f009c03c008c0395c09c017008c039fc09803f01cc031e00e004c01c00c0018fe06702600fc04e00c7c03381300780270063c019c0980380138031c00ce04c018009c018f006602600e004c00c67032013004e02400633019009802601200319c0b604c013806c018ce057026009c02e00c6702b013004e0160062b813002e0118063f813c09803f00780319c09c04c0138038018fe07801f80e0013f006701c009c013e0067018009c013f005d01c0074013e005d0180074013ce05b013806c013fe04801f80e6010fe07802400fc0700087f038012007e0300043c01c00900380180021fc0ce04801f809c010fc06702400f804e0087c033812007802700433812007302700438019c0900300138021fc0cc04801f8098010f806602400f004c0087803301200700260043801980900300130021fc0c804801f8090010c804801cc090010ce064024009c0480087f02e812007e01d00433817409002700e80215c09003980b80219c0ae048013805c010ce056024009c02c0087802400e002300867027012004e00e00433813009002700600219c090027004c021c5062714089fe07ffd03efd81efe40f3ee077f503af881c7bc0dfda06d,0xf360eed0ea40e5b0e120dc90d8d0d510d150ccc0c830c3a0bf10ba80b5f0b160acd0a840a3b09f209b6096d092408e808ac0870083407f807bc0780073706ee06a5065c061305ca058e054504fc04b3046a042103d8039c0353030a02c10285023c01f301b7016e012500e900d300bd00a80093007e00690054003f002a00150000) else (0x3c019c0ba0380138075f00cc05d01e009803af006602e80e004c01d78032017407002400eb381900ba0270120075fc0f805b01f80f0036fc07c02d80f807801b7c038016c07803000dbf819c0b603f013806df80ce05b01f009c036f806702d80f004e01b6702d80e604e01b78033816c07002700db8019c0b6030013806df00cc05b01e0098036f006402d80e004801b67032016c04e02400db301900b6026012006dc00ae039818005dfc0ce05701f809c02ef006702b80e004e01770033815c06002700bbf81980ae03f013005df00cc05701e009802ecc05701cc09802ef006602b80e004c0177f032015c07e02400bb2015c07302400bbc01900ae038012005dfc0ce05601f809c02cf806702b00f004e0166702b00e604e01678033815807002700b38019c0ac03001380599c0c8056013809002ccc06402b00980480166702e815804e01d00b33816c0ac02700d80599c0ae056013805c02cfe06701f809c023f006701c009c023e0067018009c023ce05b013806c023f805701e005c023c8057012005c023ba05700e805c023b605700d805c023ce0560138058023fe06702780fc04e00f7f02b813c07e017007bf815009e03f00a003dfc0f004e01f80e001cfe07002700fc06000e7803801380700300073f819c09c03f0138039f80ce04e01f009c01cf006702700e004e00e7003381380600270073e019809c03c0130039e00cc04e01c009801ce006602700c004c00e78032013807002400733819009c0270120039980c804e013009001c,0x118a114110f810af1066101d0fd40f8b0f420ef90eb00e670e2b0de20d990d500d070cbe0c750c390bf00ba70b5e0b150acc0a900a4709fe09c20979093008e708ab0862081907d00787073e06f506ac0670063405f805bc05800544050804cc0490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 10 then (if page < 8 then (0xe404b980573012fa033e4067d80dc067680a404b9808eb011ce02394047d00c80573009ec0277009d40275806c0175803c017b007802eb006802f600d005f80340173805c00f1c01e0079c01e007b803c00f3802400fe009003c501280162805400b1401a0058a009002c60138c0171801ec00fda8eaffc0f007001f80e0060fe07c03380fc0780277f03c019c07e038013bf01e00ce03e01c009df00f006701e00e004ef006701cc0e004efe07003380fc0600277e038019c07c030013be01c00ce03c018009dc00ce039818009de00e006701c00c004efe06601f80e604cf006601cc0e004cfe07803200fc0700247f033819007e0270123f019c0c803e0138091f00ce06401e009c048ce06401cc09c048f006703200e004e0247003381900600270123f81980c803f0130091f80cc06401f0098048f806603200f004c0246603200e604c0247803301900700260123801980c80300130091fc0ce05d01f809c03a,0xb180b050af20adf0acc0ab90a990a790a660a530a400a2d0a0e09fb09e909d709c509a50985096609460927090908e908c808a808890869084b082a080907e807c707b407a1078e077d0765071c06d3068a064105f805bc0573052a04e104a5045c042003e4039b0352030902c00284023b01f201a90160011700db009200490000) else (if page < 9 then (0x6582341178e097043cb822410f8a0a5042e2825410b8a08d042e2822410b160878b042c38217e81e40ebec0e7dc0e7ec0d602bde06b015fb03781af681ac057ec0da06bde06d035f7033809f7819c04fbc0ce047ee06f033e9033809f781a40cf9408a025da065022f3011eb011f3035e7011eb033e5011fb02d806fd817c0b7740b601bf605d02ddf02e816fb815c02f7c0ae017ee05f02bd902b805fb81640af740aa045e6013b6013e605bae013e6057fa04101ec101e8076080f405be80ec05b0407a03bf204101cc101c8066080e405304072037ea0259402bd407be8057d012f2015,0x727070506e306c1069f067d065b06390624060f05fa05d905c505b10590056f054e052d050c04eb04ca04a90488046704460425040403e303cf03bb03a70393037f036b034a0329030802e702c602a50284026302420221020001ec01d801c401b0019c017b015a0139011900f800d700b6009500740060004d0039002600130000) else (0xe28334193e80c105d82dc148094b002000c205e02e01400412e03700f806002f015009ac007903881840bc0580280082e008003881b00d00500186f02f814009f04d025b841bc0dc06c0340183c50268127f41f20f5fb07582afec1d60cbef07582afbc1d60cbed07582afb41d60cbfb07683afbc1da0ebf7073829fbc1ce0a7f7077839fbc1d20e7e50628297d41ca0c5ed0728317a41ca0c5eb073f38397ec1b609bdb065826f741b609bfb06e836fdc1ae097d7063825fdc1ae0c7df06b831f641ae097f706c835fd41aa0c5dd06a8317641aa0c5db06bf203501980c80628213f41820bdc105e82770417a0adc105e82efe41820b9c105c8267041720a9c105c82dfd01780b80590290129ea0a5a504ade8297d416766095b3052de82ceec16e0b39d04c82572c15608bab047822e6c11e08b,0x9a40981093808e1088a082607cf0786073d071a06f806d606b406920670064e062c060a05e805c605a405820560053e051c04fa04d804c304ae048c046a04480426040403e203c0039e037c035a0338031602f402df0296027402520230020e01ec01ca01a80186013d0128011300fe00e900d400bf00aa00880066004400220000))) else (if page < 12 then (if page < 11 then (0x3ab1c0c2e00e404001c40dc05002480c005bbb0d5f4a035016809c04c025f203881b40cc02d01100480140060027203501980c8022009002800c004bb81c80d4066032008ade07203501980c8022b681c80d4066032008a4e07203501980c80228d81c80d4066032008b901680ac05401100480140060025b40e405a02b01500255f03901680ac05400946c0e405a02b01500250903901680ac0540095b404401200500180095d011004801400600249c04401200500180091b011004801400600245c04401200500180090f01100480140060026362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a82e8075c08dda0e00306b0343833809d6a0afe09c00e5a82bf8260031cb0e060e403271637683900c9c08db20da02d6d835783500a9ac0d0e0cc0267563a083c00e1d58e5a0ea03574038b83a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078e28138081c5060013bb583f80fddac1f807ce286edd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57faa8086042001800910038813405e0200088038019cc0d6064031c10dcc0e406b03501980c806383178a0e5066f141ca0c9,0xdfe0d710d590d0f0c930c240bda0b900b460afc0ab20a4309f909af0965091b08d10887083d07f307a9075f072d06fb06c9069706650633060105cf059d056b0539050704d504a30471043f040d03ce039c035d0338031502f202cd02a8029002780260024802300218020001e801d001b801a00188014900e500a9004600230000) else (0x3201300900448218109b00b805002641280888003fc1ec0ee06f02fa000ff07d03b81bc0be8003fc1f40f606f02fb7817c0a004f825811dbc0be050027c13408eb805802a414c0a40447402e01600a90530293e01e00e90730390191f00e907303901900a8f0070034419c0cc0487803801a20cc0640243f01da0ea0720330159e00ed07503901980ac8003f41f40ec06e7141920858c01d40b002000c8022aa007c02200f0027803301900610288047ab1c0c0fa06d03300b7a01c0e5804d01e00c005a02a01271416e037e806ed03881bc0c802fb604800d8021fa0fa078837019a0c1eac7030b803901000710370140092041016d000fe06102080f007003001780838a0bb01dde010007d03c81d80d0038eac7030b802000e206c028011406002f9d02e80f403e01d80a8035980c805d02600740188003c41dc0ec06802a78a065026ce817403e01d80e405401ae806ed03501980c9c08d63e20e406a034419e0c50425a604e0072d30260031c507c033019009803c0063901a80cc06282a41220898003e01c20dc06a03401900a004c6082f414204eaa800a0030013701780a004e8268119dc0de067833418c08e027554042802800db00c806082a013a0990480210011920b0050024411c08cb002000c205e02e012408a020ed610106081f00f1c00ce03501980c806002775638181c40de064017f002400d40660320180021c00cc03501980c80600265c010007103701a009a030fc07203781a80cc06402700b8045b80bc04e826412208c9701b807c030017808efc08003f81cc0dc03ec104e826813208c,0x124a120111b8116e112410da109110480fff0fb60f6d0f240edb0e920e490e000dc30da00d560d170cce0c820c6a0c130bf00ba40b750b2c0a9f0a2e0a0b09b4093408dd0894084a082707d007910779072306fe06d90682062c05bb058c055a051104bb0489041903d0036c032d02d7028b023501df0188011900d00086003c0000)) else (if page < 13 then (0x5b00f807003681a80c804c9701b807c030017809801d0c026007002000d00500121804c016007001a00a00242009002800c002400c004b002000c205e02c01400416004001840b805802800825006801c00c00520260124b007803001680a804800c9601b007803001680900197804001e40e806802c00e2f008003c81d80e806801c5f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f804001f00b003a3c05e01f008003e01a0074b80dc03001780a804c00eb802000e206e03401400617004001c40dc06c02800c25c03e01800bc0540260074b80dc03e01800bc05400e880140060020008803801110018008002200e006002220050018008002200e0064600b003801000640280088c016007002000c80580291801c008003201600a00223803c01000740340140064700b803c010007402800c88014006002000880300118a0bc0500274134085c505e02c015a0aa042c580ac01e00c005c00d0007e83e81e80ec05dec030416e09f04c8223701780a004e8268129ec0de06c035c18c0968003841bc0dc068028230058010006402c008dc05e028013a0940465e028013a09a04a0232000fd07a03b01b80bce805c02c01520a40446502a813408e046022fe81dc0ec07583281554a035013809804b0057603701a00cd0650233e81bc0dc06d83281350007f83e81ec0ee06f7c03641ac0d40640263e01c00d906b0350191c00d906b0350190098b8050026412c0940444a00d003001480980117804001e40ec06802c7003741b40d406602737817c09f04d025811d0007883b81d80e80584b00d803001680a80190007083781b80d80507403601a00c90630222000f107603a01a00b08003c41dc0ec06802c2000f107703a01a00b0,0x13f3139c134512ee1297124011e91192113b10e4108d10360fdf0f880f310eda0e830e2c0dd50d7e0d270cd00c790c220bcb0b740b1d0ac60a6f0a1809c10978092f08e5089b0852080907c00776072c06e3069a0650060705be0575052b04e20499044f040603bd0374032b02e10297024e020501bb0171012700de0094004a0000) else (0x3d81ce0be05b82c815203694012407003001480980497804001e40ec07402480e220049018008002200e0065e409402a00d003801800b9481e80bc05c02d81280354103b01b80d0067023009ae007f03e81c40a002f016ca00d0030014803c00fd00b805802a4148087fd07c83a01c20c9060c001fa0fa06a83141772c03600f006002d011c7005a02000e806800bb00c906082a413a099d806282e0140099042f382e01600a90520223b817c0af05502a411db80cd06082741340918c016008201d00c8023fc1fa0ee06f0304177bc0c105b827c13208e8d016803c01c00d802a3405a01d007803801bbb01f80ee06602b00da2c05601b007802e006bd01f80f807b03500ea4c06601b00b804e00693019806c028013801a2c05601b006002e006c104e826412c088ba05702b015608aea05d02b81580abea05702b015608ae405602a014a084da05d027013608afe07e03ec1b40bad605b026012e086d404e026012a084fc07c03d41c80d48c01a409204501c0080032014a001fc0c204101e00dc06001196010405a02a01200740231802480e004001900b0053341960c505e028013a09ab002000c205c02b81400411801b8080032014008801e5c04101b80bc054011003cb80dc03e01800bc04c00b8003f41e20ee074033c19ba00c906082a41400910475780fc05f02d015809c01eb601f00da06a03201300590802400a002000900300121c04e017007801e00a00343809c01e008003c014006b701f80de06a033013805d5e03f01800be05a02b013a1804c016007002000d0025200d0058028012408c008bf02000fe07a03b01b807d7c04001f40f407403600f2b807c03001740a804c00e5700f805d02d015009801c,0x13a2134c12f5129e124711f01199114210eb10a11058100f0fc50f7b0f310ee80e9f0e560e0d0dc40d7a0d310ce80c9e0c540c0a0bc00b760b2c0ae20a980a5c0a2009e409a8096c093008f408b8087c084007dc0778072106ca0674061d05c6056f051804c1046b041403bd0366030f02b80261020a01b3015c010500ae00570000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0xeac7030b802000fa0710370190092030008d5400c8044014009d6065d0e28130091ab838a04c024554009fa03141780b8059026410b55022005002680c0040019008803a5806c02680f006002d01200463005801c0080032013e7c6ed8c00e00400190098022aa012402200a004c700c204d01e008003a0140065040d805c02080bc05a02000e8033d81760b805b829813e036ed46af03501980c9980c803501980c804c0244a00ee06702480c0052011eac7032aa04b80dc06401f00c005e02d0070012d008803c01c00d802800c004aa802f008803c009abc1c006002d01580a9da8d5e023e046af009f0235781cfb51c0e5006802480c0052026008d8010007f030815c092020008eb102d01580a9ac40fe06102f8152000c205e02e014006002000880380195806c02200f005c0140060027803001000740340140088038018008bf02000fe07302f00fbf41f20f60708360171ab838a085d620d702d01531b02d815c036017689067013b448330099ab819804cbf00ac0166ae067013b2e02e80758d016c036c680ae01768606401235883581a805602a6d907003680c005ae046af02d01580a9c08d5e0d702d0152000fd07a03841b60bb8e00f004001d00d0064019ac019c0ae02700bbb415c0ac055822b8a0f00380130090023e2833410b960ae05602af141700a004c825810b7804001e40e807102480668007d038810407c029010504076030016808003a00b8003841bc0d00648304133f40f2061024811403a019,0x113c10af107010310fff0fe70f910f1e0eba0e700e580e0e0dcf0d6b0cfa0ca40c650c0f0bb80b1e0abc0a7d0a310a0c09e709c209aa095308ef08bd087e0801079f072406da0691066c063a05fb05d605b1058c05670542051d04f804d304ae046f043003f103b20368031102d20296024c022901fa01b1015a010300ac00550000) else (if page < 16 then (0x17803c81d00e206102480e2f008003e81e40b005701bc001c40dc04901480980237003e81c40d005002080b7e41e20b00548290111abc1c007f02f815003f6a0aaa0e004e0180039f20d705d82dc13e036e046af030817c0a801f8c0094040019007801eec14009f04e823010b1802c010403a01900b4b006002d015007400bcfc1fc0fc03f01f39f83f81e007e0385d204e0240038010c905b827c13a099ba409e048007802174813009000c0042e9027813001e00c55507002600c0018ba409e04e007803974813809800e0062aa83f815c07e01773f07e03c00f8070aaa0cc057013005dc0c0472c03901c40d406601e00c005a02a011004801400600275639685f01fe0fb05d82000fa074016c001e40e806803081780b005001c0082f012804001e40ec06801800a40110004101f00e005a01d00d00500237e04001fc0ec06e03580f80772e037010407c02f015004401d4103e818409a04101800b40190007d03a016c07602000e8053901a80cc02d012804801400680030816009a03c00e80500232803c812406002901200225803b01800b4048011005de010007f03c81d00d0037db05f02f01760b205500eb9c1bc0d0067832811c04ea001f40e204101f00e0040011b802000e206e036012408a030dc060827413208c9601b008a03c01800b400bb80cc05e02b014009d04a02401096004001840bc05802480800231801c00800320160088017a01bb40fe06f03200bf5883c00e17004001c40dc0670308124061ac40d40660324001fc0fc07883a01a00ce06602c015c0aceae6b1d62023d62013be01fc0fa06102680ec05bb00b70500264122087d620e00305c0100071037019c092030008d540880140092030016808003e011e046af03f81840be054,0x141d13c6136f131912c21279122d11e11198114c110210b9106f10250fe60fa70f680f2c0eed0eae0e6f0e300df10db20d730d340cf50cdd0c2b0bab0b2e0abd0a4d09e90985092108be085c07f907a2074b06f4069e064805e40580054404ed047d041903c20376035102ed02bb02300218020001e801910148012300bf004c0000) else (0x6b032e871410b8d8bf20b6057010407f740b6057010407f8d816c0ae02080fc03f7804001f40f206802c00e3441920c505c02c01520a4d6065d0e28156000fd07603901980c806282f01091802c00e004001900a001f4383380fe06f03200bfe01c00d90640262000f907403601820b005702a4140041ff07e830417c0b805802832e02e815c0ac015f403041520a404882235881fc0de064017dc4100079034016008203e01800825c03e01d80c005e02d013003b58197438a0d58c016009204100e806402310038813405e02d010004401ddc0e606f03581a00cf065032009db20c906282c01400910474a00de06701c00c0052024b802000e206502801140617004001c40dc06502280c2c008003081780aa0450104001a008203e01e00c00520260100022fe08003881b80c205e0248114060020d5e17007f02000e206c028011406002fee068033c1940c606082380838d016c0ae02080ff4383380fe0710378193811abc2c008003081600a0045010007f811abc2c008003f81840b00500228083a01cc0b805b02c015c0a90526282e016c0b005702a410b10038812406002000c804401d55028205e02b812407c02000f8064009da8d5e07f03881bc0c9abc1fc071037819005fc507f0330190071037813005fd58e060e607201980c94104001c40dc04902280c004001100775638185e01c807f03c81c40d406402c50410007103701840bc04d02280c00410007903b01d00d00300148098049c5088018405a02000880380180088002080ec07002f016809004000c8882000fa06102680c005a011be04b010007d03580ec06002daa811802c00dc0400190050022000f207102480c005202000ccb80e206701f00dc06002f0154a00e204901c00a4048011ff07083041780b8058027e6c0b602080ec06e02600b5c0100071033814005e0299601b006002d0120074023980a803501980c804c0147803380e006a033019009d2c01e00bc05a024008802e2002f016808002200b00471426c07602080ec06e016,0x172716f516a9166d162115ca1574154214d1147a142e13f21374131e12df1296125711e61182115010f9109510250fcf0f780f210eca0e730df60d780cf80c950c560c0a0b8a0b0a0aa70a5109ed096d092108d50871082507a7072706a9063905c8055804f40490042a03c70363030c02b6025f020801b1015b010500ae00570000))) else (if page < 19 then (if page < 18 then (0x73f080838418207e03e440092041016807402200e9d02e807c03c01d808c035f40f2071030812407002000ec4410007903881240400190047b835c1820a004c825358197438a0e588018409203000c804401d1c02e010404001d00a0033c81840bc058028010407c03c01800831b17441dc0cf05f02a813e02e0145000f206102080f80780300106b108083040fc0709600f005e02d015004400b7401b80c104600700318d016c09e02080ff1a02b813c04101fd5507f02700fc01caaa0ac04f00b003d5541e00cc0380132e802400217481820a100f00700315541fc09e03f007aaa838013c06000f5d004c0063b5169c0b405602a55507f02600fc018aaa0fe07001f80c174013c01eba009c00e5d02d3808ae916a4045748b4e09e011007aec13e09b0430213f819c0ae03881bc0c9f00f007203201700b00548290111c507f035415c071037dd004e024010004101f00b4034019cba1c507f03540e206ff107083041760a904fc001820bb05c02c014009f8003e41e80f106c02e0153c507f03381980c803f013bb585f81fc0f804001f40e203b01b80bf5881ce000e206e028013407803001680900190007e83e41ec0d805c65c09702e815c0ac03700f806000e9d02e807c03c01d80a8027780b803e01d808003e01d00a003a2006102680c005a020008803bf81f60ea06f82eb3418a0c104e8268133ae0c905c028013e09904468833418a0bc05002741350007883b81d80c906282c3b583b01b80c103e01e358197438a0cc0644001f20d806483041600ae0548280083ac0cba1c5032f5638185c01c808003c81c40dc04d018004758197438a005ff06b82f81700b7059026406dfe0fd07a03701820bb,0x1373132712d01279121711b3116a113810e1108a100e0f9b0f370ef80ea10e550e160dd70d980d590d1a0cf50ca90c6a0c2b0c060bc70b880b490b240aff0ada0ab50a760a3a09f10981093708c40878082f07d80781072a06aa0692061505cb055805010492042e03f203a9035302fd02a6025a021b019d016b00de00ac00490000) else (0x5d0060828403c01cba00c10508078031748aaa0f004c01c00318d8aaa0f005701c005d5541c00ae03000bb5815541fc0ce03f013abc13e08f0426362aa833016c04c01b6f02f814009f04b02241093e09104782133c13e08f04267824411e084afc5550096782bc11e0848a04302135885f810007f03701900bc05401f00df5885040fa07903601a00a8041cbe0c1020f141ec0be05c02dc1640a6bc01f40f207102c0124083ac42fc08003f81f40dc06402f015007d7f08003e41e20d406282e010808003e81b00c205e02801340797f03c81d80e205802080f8060020fd06d82f81760b204f80eaaa82b812002e0085802800e006002000c805002200e0046c02800c005a02a0088038018008b002000c205e02c014003bc507f83e409d7104001e40ec06801800a404d7e8ba20ac05400963804d01d808003e01d00a7f83e418204ef00700338190090028813b8a0fa05f02f01760aa04d63405d02d815c0ac04001e808203b01800832e871419c0cc064013b8a0f0067033019007002771419c0cc06402b009c02cc506082e815c0ad04882165c03e01800bc04600ebc02000f207303401072e18d02580ba05702b00d804101e00937817c0a004f826810fc507f033814207e0274400a004902080a40400110077141fc0ce03f013800b97016604101f80bfb51abc0e4071036819805be00e006402b00a202c008f8032015806102880b00237804001e40ec06502280e2740ba03d00f807803b011e282e01600a90530217f41f20f607403063804d01d808003a01a00cc001fa0e506e0314179c0c1e0070e2813400bf40f20710360124060019008f0303901a80cc06488014009a030016808002200ecb05d0270137820b605802b8152085,0x13d713981359130d12c112821236120711bb11651136110710d810b3108410620fe20f7c0f570f000ea90e290d5d0cec0c960c570bdb0b6c0b150ae50a810a4209eb09bc0966090f0882083607df0788073206e8069e061e05d5058b052704dd049e044503ef0399034202eb02a20266020f01c501a0017d011b00dc007800490000)) else (if page < 20 then (0x2aa04400a0045017808002200f0065d02000f404101d80dc05e02d01055408802100a004901780b404001196047008203c01680a803a01a008ce82580ba03d010407602f01680337014007c03001780b4040011005ec02680f807602f016809802200ecf066832c18a0a004c82441096003c81c40c205b02c01400414104001e40b004901800a40113605b01fc0ce03801b80c805fac428207d03c81700b004101c4001fe0fd07703901bc0d405f7f03e41c20cf062830413c099b803c00e206e0308124082029be05b82c815209904380db8a0ff07582f81760b2056c001fe0fd072035019e0be8e018409a02d010007403310028010405a01d008803b781760b7050027c11c084e2a0fe07803380de064017d800f206102f0124082011e7e0fe07803380de064017cb006002d0150074036015db06082f81760b20550107e41c20de0668314182099db067830417c09f04e823bf419a0c105682740f8041ce066032017404e01d6af07001e40b405900cfd03041760b705501079f83f81f007e03c7e83e41d60dc060d5507c03c00f0070fd06d827c13a099aaa0f004e01c00395541e00e003801835783800e6060fb07b83bc1c92e03901b80c803e01b80c005e02d0090038009550220084028012406002f01000740220049401e4092030014809002374005a025009002800d3a035816c07c03c01d80a803f3a05d00f807603201680680173a05d01fc0fa03e01d80c8055820b704f8264128088f105c02a414c0a404470833c1820be04f825811dc20c906082a413a099ed617c07e03e00fe05c01de803141600a004f8244111ac0cba1c506782c0140099048c001fa0eb06d8337601920a9050026412918030812408201d00c8022e804001820be05c02c003c01cba009801b808802e00a0027802b812007000f803c009f80f9078030408203001055507f02b00fc02cf106682a414009f048dd00608284038018,0x15f2157f150f149c142b13ba134b12dc1279121511b1114d10e7108310200fbc0f660f0f0eb80e610e0a0db40d5b0d040cab0c540bfe0ba80b520afc0ab30a670a1e09df09a30964092808e908aa0878084907b1072406cd0681061d05b90555050c04c3046d042403cb0375030f02d20289023201cc0173011d00c70088003f0000) else (0xcbc5f906282bc1560a702280e806ddac2800c1038813808203e01e00e0040011be02000fa07a03c81340797e8ba212c05602a009a03c01800aa2005002680c005a020008801e20030010005c02200c003de00fe07903880f406e029ba40c1050824003c01c008702357858010007f030814009a02000cfe03e41820710208080023978c6c0ba057027808203fcbc6362fc82e816c08003d010406002a0106f033c17c0b704f826811408488014006002d0100074022008ee07203741a80cf066831411c04ec105682a40839781740b604800cc0219781740b605700cc05dee0e705c02c01520a4f805b0260082039f8078038019c0ae03601800a004e022810407c03c01c00c0041e00e006703301200510275d008c02f014009a04c023007002000c8058011978bf20ba05b020008203e01c00c004c02000b7203301900c505e02e01640a40425001f00c005e02a013008002200e0067883141820b605702a410bca0c505e02c015a08c8003881b80a004d01e00c005a024008f6a35783c00e10007e83e81c00da06282f0132095d6065d0e282c0140099048813bb583e41e80f007603801a80cc06082700820300105c00f20710370184092030ba00c105081700a0030016807802200eba409c04c024002a010d605b029c130097cba1c5072833809d97438a0ce0270017a01b00c105c02a414c09904401078a0e706382f81700b70594001fe0ee07203781a80cf06382fbb584001dc0e406f035017c07e03c65d0e283581a806102c8130033d00b0054829811174023009c04c00e004001600466827c13a091cbc0ba056010407bda8e826afcba1c507001a80cc060cba1c507c01c40d406903301338a0ae042813009002ecba1c507801c00d4066d5c1c50308144023ac038a09003881840a36a0aaa0900090043811abc2c008003d81dc0c205e0280082000e206e028013408203e01c00b40417407a03700f807603001780b401c00c8002e010407c03c0180074034019f207103701840bc05002480c0041c50a082d80f205702080ec06e0198003c81d00e206e02c0140052011f807083781b60d00668320182098,0x186017ed176017091696163215db1584152b14ab145513fc136f130c12a81238120911bd1171112810ec10210fcb0f310e970e270dab0d550d0c0c8f0c5d0bec0b860adf0a880a0809bc0980094109020892083b07ca075706f106b5064f062005e105bc0570050a04c00474043503e903aa032a02ad023001c0015100e000700000)))) else (if page < 24 then (if page < 22 then (0x35885e018a08003f81e40d405502280e38a0fc07c03501780b80590217589748aaa09000870830416e09f04b023b8a13a01f00f0076032015006a000f907883841bc0c90504001fe0e406a033c1820b7d6217004001e40e206e032014006002d9601c409a03c01800b4048011bf20fe05701c40de064d620fe03881bc0c9a00a003801800b405202000e80440110007e83e41be0d405e02e3781a80be05d828013e08e0424001fa0f406f83641a80bc8003c41dc0d406803141820a90424001e20e406a033c18a0c10548212000fc07083781b40d40680330193f20f107703901a00cd06082c3b81c80de06a034019e0cd047013aaa03b81c80de06a034019e0c5047021009db40d4067827c13a0990470218109ac0cba1c5078833c13e04ed405d82dc13a099048eb032e87141dc0de068033c11c04ed605c028013e09b04c825810c084ee07203781a80d0067832411c04eee072030417c0af0568238109c80cf06082f815e0a904270033815c07103781900c1c0cba055503501980c90007f83901bc0c105782a411dc20dd06b02775781c80d4066032008801400600278839017c0af0548238109740b6059c001c20de06a03401920a004eff83bc1c80afd406782f814009f04d023b901ac0d406403141780a004f8274129a80cf06082f813e09d04270837c1a80cfea07202dc1520a7f1077839019fd5c0e5fe0f10778393fc1be0d4067ff837c1a809fff077839019ffa0e106e835bbc1c80cf057c001c20d40678334182099df06a033c13fb40d606a7503981c974825809c04801b009a03c01800b4049da0e7fd58e0617c04001f40f407903881980830007f83e81dc0d406782fa3c06102b80f806e01f00e806a3803c016808003a01a00c80465803c01800b404601d008e3509d02e807c02300e806a5004901c00c0052023,0x14ee146e140a13cb1382131e12c7127011f0118c114011011085102e0fcb0f740f030e920e210dbe0d4e0cc10c510bf80baf0b3c0acc0a5c09f909a3094d0901089d086e07fb07a50783071f06f0069a061d05c70598055c052d051504e604b704880459042a03fb03a403750353033102b10299021901c2015e00fa00a3004a0000) else (if page < 23 then (0x3b817c0bb05b82c015e08e04265c05d027808203fd6217e0bc03f81e00e004001e40c803e01bf203501a20cf0628244109960ba05602afe41e00e806c03040820308003c81840a004d01e008003a0190066683141600a004f824411c088e28138063980c8060813009004101600a35882000fe07d03c81b80c806102a010407c03cd6065d2aa07141dc0e406f024410804ec505c02dc1600af0548217e01d60e406a03301900c505f02f01760b805902a8075f00e006a032018a0c104c824410bc80e106a034419e0c50427141de0e406082dc1600af054823b8a10007883b81c80cc06082f01640b0054829010997438a0d5067013b9c1820b005782a4148088e283fc1fa0de06082ef7817c0b7050027c134099e040ce03f81840be05488014006002f016808002200beac7030b802000e2066032014006002f016eb103c81c40d4069d625d02aaee836818209d04c8223b51abcba0555c6c5d106082c405c02cba00c105b825011001e00c76a2aa81a80cc064011002800c004fc07c03901a80cc06403141780b805961026810406002000e805002200eba00ba04e024007c03b01800bc05a02000d73f07c03301900c105f02e81700a904f827011c08c030810407803b01b00c005e02d00d00640157403e01d80c005e02d0100074034011c102080878a0e406082ec1600af056823b041780bb05902a813e08604200eb5c18a0b8050026410bbc0d405f028013e09d04702132e87141fc0ce03780bf5019e0c105b828013e084d406783041760a004f8213fc1a80c1050027c13208e0426b00e283381980c80274001fe0ee06f035017c09b04bef03741b20d405f028013e08ee406a034019e0c506082a4140091cba1c506703200e206f017e282c01400910470216000f906c035c1740b8059e5d0e284001e20e106f03501820a004e82100d4066c6c5f909b02d80fe06701d80e005fd58e0665d2aa071425c09f03f819007c03b01800bc01c004cba1c504281972e871419c07f03780bf58197438a100070835019e0c104cf0837c18209fe283501820bb05b828013a099d406283041760b7050027413208401d00dbd01c80d4066032018a0bc05c02cbf41f40f4078839818a0c1,0x192a18c7188817fb17a51776172016a31640161d15ba152014a0144a1399132912d3126211bd117e112810de1088103c0fd80f4b0f0c0ee70e9e0e6c0e200dc70d540cd70c680bdb0aa50a280a0609a2093208e90886083a07e4078e072b06df067b061805a8054f050604af0408039502d402a2025601e301b4015000c600560000) else (0x1ac0cba5540e284400c2030010006402200ed406782f814009f04d0212e915fc1a80cf06082f810802200f00638a0d506082c81620ac0540106aa04b80dc06701f00c005e02d0070013ac1c20d906783041620ab04281380831002280c0040011007001758997438a17e07f0338100064030815007c037017f030bf02000fe07203701900bc03e01d80de000fe07603881b80d805e02800f8061da8aaa0c10508078031748afe0c1050808803c018e04555060828404401e00c5d2060828412001e00c0042aa008fb51554120010ed45a7009f6b08083040fc07ce2838019e09004001c40d80600288124021c08d5e07d03081740add041fc0e003f01835883f01f00f0072030415c080028011408203e01e4001fa0f407803901b80cc05e02b358997438a0cc06402b813c07d03c81c40c205402800f00700300104001f40f206c02e010407c03001076b07e03e00a004d022810407c03c018008002200ecba1c506603200cbc5066032015802c002c001fe0f807303901bc0d605f02dbfc1c80cf06082bc15a0848003c41c80d406783141820b605802b81531c01e008003a0130064402000c105f02800a002d010007402200ee283f81e00cc06401f80e1c507e03e41e00cf0608107501a00cf06082a413e0918c015408a038010006402d5502820b60280104076037018008002200e0057141fe0fd06a033c1980be05d013b8a0ff07e838409dc507f83f41bc0d4067027809c03fcbc5f909702e815c06e01f00c005a026d6217006603201820ae056023010007903881b80c805002080c2e8027013008002e010407c0300100032000b804101f00e006002000e8050019c5040813a000fd07883841bc0c90628282000f9072835c18a0c18003f41f20e106c82ee000fe07e83e41c80d406783301920c5060813be01c00d406402e014009904a0222000f907a035c18e0b88003f41f20ee07203781b80cf06683141780b80274001fa0f407703901bc0d4067833418a0bc047013a000fd07c83bc1c80cd06283075882d80fe07903201780a804101e00dc06002080030817809a03000e804401dc507c83381980c804c813b6c1820a004e8250119c50b803381900b604001c40d004e01b0040013dc0d4067832818c09f047013b8a0af048813b2e02e813c09c040010407c03801900c0054020d7064031c17c0b805b82c814e036,0x1aed1a601a0a198a192618a6182917d2172b169e162115d5157c152314ca14b21480145b141c139113451306125f11ee111310a30ffc0fbd0f730f020eac0e210dd70d4c0cf50c9e0c480bf10b570ae60aa90a3809b808ea086a07ed07ca0766071c06d2063a05ca058004db043603d2033802d5027e0235019d013a010a00700000))) else (if page < 26 then (if page < 25 then (0x2200ce06082b0108050027012408203000e804401d0107f8338182070030013bfc19c0c104c01380997e8ba25540880304108050024810405e0110027f83f41820b8058027c123c0c1fe0fa07b03901820be03901c3381980c10270133381980c102701300932c07402e01520a603601440780300168044013c00c906082e816e09f03f8138082011a080f807603001780b404001d008803800f7401920c105b828013e061026810406001800a0046fc1550258110060813408203b018006402200ea0813408a041018008003a014008803b381980c504e026012008003f818409c04d022810407c03c018008003a0118003f81f20f0067832418204e020dd10b8044018207f038813809a041017806402374425c0c104001a008203e01d80c005e0260070022e884bc18208002080f807803000e804401c008ba055406f02f813e09c04c023810006102080f8078030017808003a019008802bab1974bf012e06703040fe064027010405e00ed406082ec16e09e0208078038018db06082f81760b705702b013e08a020ef036c1820be05d82c814009f0478210083e20e4070833c1820af04feb02fc835019e0c1050027c082036c6c1c504f013805c01e0086340e2832009c03f0170042000f207603881b80c205802480c2e8035019e0c105f021003c01cd6217007803901c00d4064031418209804001b80c804902080c38a0ce04c021409c018cba1c509703f819c03e01800bc04c00ecb85d0067030416c098027010407c037013006c01dc507d03041760b704d6b032e87141fc0f006701bee807141a80c105d827c13a08ece01ef2037c1a80c5060828013a09904273f08083c418207e03e7703141820bb05782b40758d8ba20ee062830417603a01700b31b17441fe0e406082ec10803a01700b2e807141bc0c105e02ec13a01e00e7e83e41d40d80628304171dac38a0d406082f817609c03f01f0075a80c1056028013a09902080f406c02cba00d7062830417008500e00638a10007e83941c00d405e0272000fd07083781a80cc062830417809de283781820bc05d828013e09dc6c5f90e2835c1820be05d829806d7e8ba20c102080b005197438a0f607003781b009603001580a805102400472e037c1a80c105e0274074036c6c5f906082ec14c09601b50010004101f00f006002000ceb10e283e40de064017df80608104058028ba457f060828404401e00e68832418a0b0054829aaa011402e00a004c001c80e106a033c1920c50500274109740aaa007,0x1c9a1bf51b9e1b551abb1a6519f219b6196d18d5185817cd1726168c160e151c14ab1411136a12d011ce113410c410470fbd0f670ef40e9b0e420dd20d6c0c9e0c540bd40b2d0ae30a8a0a240a0f099f095308fd088a080a0797074106c1064405de057a04fc0498042503d9033202cc0273020f01c30184012b00e200a300250000) else (0x39419e0c806082b815209f0480106aa87141fc0cc06401fb8a0cf06082f815809f04e8240109820af04280ff58835017c0b805b82c813e07f03b819c0a8036d406783141820be05d82e013e0990470217b583e81e20e606283040f2075f007703901900c105f02ec15e0a90520238111c506a8217f01c00d406603041780a004e8250119f00f007203201820af05482901119741980c8062815408b820af042810407f0007f83b81c80de06a02f816f9781740b604f010407fdac1fe0ee07203781a80c105f01f80f97401fe0fc07c03dc1e20e406a03301820be05d02e016c0b0052027c12808a020ff83e01dc0e106a03401900c105f027c131dac38a0ee06a030417c0bb03f01f38a0df06b035017c0bc05d82ca000ff07703901bc0d405f02ef040fe04101fdd00e2830416e08e00f00623811a01e00e804001e00e805001800ad6065d0e282000c205e01e00e003a019008df80e2858418207f030814009a0410180064023c505d82dc13a099048de023008003c81d80920450100066000fd07a03981b80c505e7141f40be05e02ec16408b01d7e83901c20d406783141820a00426b032e87140e406a03301680adfe0f107203841a80ce066832018204e020fc83901c20de06a033418a0c10500210082030eac6af039e5016804c023f40f407903b01c40d003c01c00b63803c016808003a013008ff835018209f047021009c03fde06a033c15c0a004f823810804101fef03501820be04f826411c084ff06a03381820af04f813808203fff07e03b81c80d4066032018a0c105f02dc13e09d8003e81e409a04101800b404001d008e342aa83541820bb057813808203fd601c5067021409d974182079038813808203f017008f04100064030815009c04d024010407c03000e8044009c508e83040d805c028013809a02d00e80640238409204101800b403a019008e340e2833c182091042013807f7401a80cf06082f810801e00c76b07803b01b80c103c0104061c507f03801980c803f018358858010007f03081500a004d01000665806c01d80c005e02d0067141e20e406f03301900c104f824410babc38a0fe066032015c071037f141c20cf048813b8a0ee06f03501a00cf066824409d4104001e40a204902280c0053e007d03c81c40a0049022810405a029aaa0ce0560138059820bc04e826411e084,0x1abe1a4e1a021991196218c8183e17d81741171e16a1163115e515a9154514f91479137712ed127a121611b21183112a10ac101f0f850f3b0eca0e730e0f0d9f0d390caf0c180bf30bc50b560aff0a9c0a1f09bc094c08a8082b07b807790706065505bd055b04f5048f042903d2035202fb027d021701da01690105008800490000)) else (if page < 27 then (0xe282a013e04ecb80d406082f815c0ac04f825c11404101fe352e807141bc0c102080f403d0007f83901bc0d406782f8177ac438a17e09d04d816c08003f81900a804101f00ec06e02fe5a6b10bf04001bc0db06a032014009804001fc0c805402700f807602fcbc1c507f02e815c08502080fe020f90608104060020e284001f80e106f033c19209f047013ae8071419e0be04f8240108061027013409003ed5e16007f03e01e008003801840a805002681140410007203841bc0d4067833418a0a0047021009dbc0d406783341960c5060828013e0990427141c80e106f033c18c0be04f821009d974ba01c50a08270130090030813008203b01c7142000f9077839019e0cd0608107981bc0d4068033c1900c105f028013e08402773032018e097de06a033c1960c105f028013e084e283041700b7059029813e096d4067831c13e09d04d8213781820b104f825811c041d4065032018e0ba05702b013e097047023010997438a0ef072038019e08003801b808203e01d80e0060020cba1c50bf03bc1c80e006782000e006e01f00ef901c20de06a031418209f0488210083c508e04601bc0ce057828013e0900420138070010de06a030416e09f0488212e9155419c0980270063c41c20de0648304133c542020e106703040de064017dd206f03501820be04f823810801c00c6b10a082000c20540248080032011e285801fc0ce03f01840bc04e00c8046e807141c00ce06482dc13e08e03f81840bc04e008e5d0e2858019c07f030815009c04800c8046c0080030817809202000c804758997438a14107f037c1a80ce030813807c02fcba1c5067019409dc506f832416e0ae04f823809c02e008dd00e283781820bc05d8078039fe0d705f02e016e0b204f80db8a0ff067032414209f048013807e03600871419c0ae04f823810804e01ff141aa09f02763405b02b0138090040014008203e01e00c0040008d6265c2aa071418208003f81840bc054028810407c03c018007403200c8c01840a2049022810403a019ba00cc06402b8098048008803c0097e02200ac04e02400a00300100022e80270130090040010407c02d00d6b107f03f01f00f0072030415c080028011408203cde06b034019e0ca064023810c04ede060827c1340960474041bc0c104f825811c041cba0cc06402000c205e01e00e003a019008f2832018a0c105802a41300900427141fe0fd078039019e0c105f02b3fc1a80c104f827411c084ef06082000e204d02080c005a0118003881b809a030016808002200ebf21c506a030417c0a604c821008203a01b00bbf81980c806082c415c09f03f01c409c041014004401d8d02800c104a022010004101f00f006001e,0x1ebc1e8c1dff1d991d351c741b8c1b261adc1a5e19c4191d188517fb177d16e3167215db15ac153c14d81482142c139512d4123a11bd111810c21076102d0fc70f470ed40e560daf0d220cbe0c240be50b670b010a9e0a1309af097f08d807f0078c071906a60633058c051c04d3047c03ef037f030e02b8024801d8013e008d0000) else (0x18d838a0d406703201820be04f813808203c0176f03501820be05d827c122084e2846019c0c804c017c09c04801f00dc03a01b0066f03501980c8062830417c0af054827c120084e283381900bf04f813b8a14107f03381900ba05b02b815804e02400bf8a0df067032013e04ecba1c50a083f81be0d4067018409c03e017f141fc0e006702e816c0ae05601900c004e01f4001840bc050024810407c03c01800800339702fc0c104202000fe07d03701900bc0540208088025ac41a808003f81e40dc06403081780a804101f00f0060020ed60df06a030417007c03c7703901820be05782a413e084,0x74506ab064805a3050c04c2042a03e0035302bb0231017d00bc00630000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1742 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10520 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000104102400000008000000000000000000040021000400000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10521 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10521 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10521 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10521 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10521 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10521 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10521 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10521 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10521 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10521 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10521 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10521 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10521 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10521 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10521 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10521 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10521 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10521 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10521 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10521 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10521 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10521 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10521 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10521 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10521 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10521 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10521 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 14, refAt (1728+i.val)<10521 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1742) : refAt i<10521 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he21_24 : i<1536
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
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10521, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1742) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10521, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1742
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97f0198c21640663098f0198c02f406630a650198c065c0679032b82fa80cae165a032b812782892059305290164c13bc05930d8f0164c364c05930d270164c32bc05930c7b0164c233c05930c730164c140c059302930164c0a54059300b50164c056c0593009d0164c028c05930d9b0164c098c0593052b0164c35fc05930a610164c0654059301ab0164c353405930a230164c2dc405930d990164c2314059302430164c263c1b150299804e80a6602720299805680a661b36029986c980a661b1e029986bf80a661a4e0299829480a660a56029984ae80a660a32029985d280a6616de0299814a80a660526029981af80a660aaa0299839380a6606560299816480a6606d20299827780a66016a0299805b80a660a2e0299846180a66154e0299863980a660a360299851a80a660a1a029982a480a6612ce0299814c80cc6195e0331863d80cc606de0331859580cc618ae033183ab80cc60b9a033180ca80cc61306033186a68310a05330727014cc145c0533051b014cc1524053305b3014cc0b240533032b014cc230c0533050d014cc259c05330369014cc2a9c05330293014cc0a540533035f014cc02dc053300b5014cc14ac05330529014cc35fc05330a61014cc0cd40533095d014cc146405330555014cc056c0533009d014cc02b4053300a1014cc366c05330d93014cc127405330257014cc2dbc05330249014cc25b405330c57014cc1d6c053308d7014cc1644053308fd014cc239c05330367014cc06b41319015b804e8056e0142015b86cd8056e04c6015b86c78056e1afe015b812e8056e04ae015b82948056e0a56015b84ae8056e0a32015b86948056e10fa015b843d8056e012a015b81248056e12da015b82878056e1816015b82518056e1a5e015b81af8056e11fa08d6804ec366c013b0263004ec364c013b0d8f004ec35fc013b025d004ec095c013b0529004ec14ac013b095d004ec1464013b0ba5004ec2dbc013b0299004ec0cc4013b048f004ec0d94013b0cd5004ec027402b70d2900adc210402b7087d00adc21ec02b7009500adc0dbc02b7024900adc25b402b7051700adc302c02b704a300adc2d5c02b70d2f00adc0d7c02b7036900adc251c02b708d700adc146c02b70a3500adc34cc02b7036d00adc23f402b70aa700adc0dac02b7054900adc11ac02b7012f00adc051c02b7015b0268c16cc09a306fb0268c150c09a302890268c1f1c09a30c750268c2c6c0efd0365812b80d961b360365813180d9606620365824780d960532036586c980d961b1e0365861a80d960a560365829480d961afe0365853080d961a4e036584ae80d960a320365859a80d96174a036585b780d96052a0365814980d96181e0365804f80d96119e0365820680d9608260365865780d9606be036582aa80d960e4e0365819580d96066a0365816480d9606d2036581b580d960492036584b680d96016a0365828b80d9611860365855380d96127e036585c680d9613960365846b80d960a1a036581b780d9606ca04d184b38134618ae04d1806d8134600f209fa8247c30d4091f0ba50247c2dbc091f052b0247c14a4091f02950247c11cc091f04770247c1c3c091f09370247c145c091f0841068040cc60532033186cd80cc604c6033186c980cc6186a0331829580cc60a52033186bf80cc614c20331824e80cc61a4e0331812b80cc6166a033185d280cc616de0331814a80cc60ba2033181988123e08de048f82398123e08ee048f83878123e1686048f86398123e126e048f86078123e09de048f84908123e19aa048f80488123e06ee048f81cc8123e1a5a048f862982a5206630d7f0198c09740663052b0198c14a40663048f0198c302c066305d10198c0a6406630d9b0198c098c06630d930198c363c06630c350198c349c06630b350198c2e9406630b6f0198c0a5406630d490198c05e4066308cf0198c303c06630cd50198c34a4066300910198c0cc409a30c7b0268c09b409a304ab0268c271409a304d1030bc134c0c2f0d0f030bc128c0c2f04fd030bc07340c2f0c1b035940cc604920331829480cc61a4e033186bf80cc61b1e033186c980cc60ba2033180bc80cc6119e033186a480cc611ae0331839580cc6186a0331829580cc6166a033185b780cc6052a0331814980cc60a4e033181cc80cc60662061784938185e0702061783a68185e0166061780038185e1186061782518185e09120617860d8185e0a7a061782d78185e18a2061780088185e11fa061781f48185e0e7e0617829f8185e00920617821c823ba091f05d10247c0a64091f0d930247c363c091f0c350247c35fc091f0d270247c14a4091f052b0247c2cd4091f0ba50247c2dbc091f05130247c2b34091f05170247c303c091f09370247c233c091f070f00bc40a661b36029986c980a661b1e0299839980a66186a029986bf80a6604ba0299869380a6604ae0299829480a660a56029984ae80a660a320299828a80a660a220299859a80a66174a029985b780a66052a0299828780a66182e0299828980a660a2e0299828d80a6614660299851a80a661a660299849b80a660a62029982a480a660e1e029982d980a660f22029983a680a66159a0299860780a66013e0299820680a660826029982aa80a660a5a029986a480a66181a029980bc80a661a8e0299814c8123e0eae048f83ad8123e00f2048f847e8123e18f2048f846a8123e01b6048f865e81e1a02f3049d00bcc064c02f30caf00bcc05e4091f0b550247c25bc091f06170247c1204091f048f04f0c278412c50acd828982b360a2e0acd828d82b360a920acd82d982b360e9a0acd849b82b360e1e0acd813682b361b360acd813182b361b260acd86c782b360a520acd86bf82b36093a0acd829582b3612ba0acd828c82b3619aa0acd843e82b3601220acd804a82b360a4e0acd82a682b3618f60acd824482b3603260acd80bc82b3616aa0acd84f082b3611060acc86cdc364c1b370c3506cdc349c1b37052906cdc14ac1b37095d06cdc14641b35) (ReplayFast.packedGroup 3 0x365828b80d96197e0c3e81afc129c1901033185b780cc6013a0331805680cc61b360331849780cc611860331828680cc60a520331829580cc6166a0331805080cc60df20331820680cc601620331805180cc61b1e0331861a80cc61afe0331853080cc604ae0331814980cc6000e033183b580cc60caa033184b380cc6017a0331842c80cc610320331832780cc6118a0331800680cc607b2033181eb80cc607fa0331825380cc618520331857b80cda0593052b0164c0a640593040d0164c0274059300a30164c028405930d930164c363c059305290164c35fc05930a610164c349c059302570164c2cd405930b6f0164c0a4c05930caf0164c233c059302c90198c235c066300070198c0cac0663))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb86bf8002e14c2000b86938002e166a000b85b78002e052a000b81498002e09de000b805b8002e18e6000b82818002e0592000b81248002e12da000b846b8002e0df2000b81988002e119e000b81af8002e118a000b847e8002e18fe000b800580d9619060365839680d9601b60365806e80d960b460365828980d96067a0365819f80d9600ae) (ReplayFast.packedGroup 0 0xb814c8002e02b6000b804e8002e015a000b80508002e1b36000b82958002e0a52))))
def a0 : List (Nat × Nat) := [(5,0x5d00e283381900b604f821009c049), (78,0x38a140067032013e04e), (173,0xe283381900b604f821009c03f), (188,0x1bc0d406082f816e0a904f8264108036), (332,0x5d00e283381900b604f821009c036), (405,0x5d008c03781a80be050027c13008e04200e0040008), (431,0xc104e826411e084), (1382,0x17e438a0ce064027c09c03f), (1741,0x38a0ce064027c09c02e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6f01b2c095c06cb0d7f01b2c298406cb0c3501b2c363c06cb0d9b01b2c098c06cb009d01b2c02ac06cb025d01b2c145c06cb051301b2c302c06cb0d2701b2c002c06cb029901b2c352406cb050f01b2c235c06cb033101b2c364c06cb05d101b2c05e406cb08cf01b2c104406cb00a301b2c028406cb0b3501b2c21b406cb072301b2c001c06cb076b01b2c200c06cb036501b4c092406d3007101b4c007c06d3030301b4c26a40d550365829480d960a56036585b780d9604ae036586bf80d9614c20365861a80d961b1e036586cd80d9604c60365804e80d9601560365812e80d960a2e0365828980d9618160365869380d9600160365814c80d961a920365828780d9611ae0365819880d9610da0365839180d9602520365809580d961b26036582e880d9602f20365846780d9601420365839580d960afa0365829180d96093a0365847880d9611fa036582c980d961a86098c8198c145c066305130198c143c066302930198c11340663044b0198c202c0663092b0198c128c1a5d02c9829480b261a4e02c986bf80b261b1e02c986c980b26001602c982e880b26053202c980bc80b261a9202c9814a80b26095602c9849a80b26035a0d0e814cc002c05330d9b014cc364c05330d8f014cc349c05330529014cc0a5405330293014cc07640533070f014cc329405330c73014cc16cc05330791014cc13bc053305b9014cc1c8c053302990164c0a0c0593086d0164c1644059308ab0164c239c19c90299865280a660e1e0299849b80a660a2e0299828980a660a1e029985a580a660a520299863980a6609de0299800580a66052a0299823980a6608ee029984d080a6618820299829580a661afe0299853080a6612660299814980a6603b20299823c80a6604820299804e80a6602720299805680a660142029986cd80a661b1e0299824e80a66166a029985b780a6602b6029981c880a66191e029984cf80a6605520299812d80a660eae0299800a80a660cbe0299832980a6600c2077c80adc14a402b7070f00adc31cc02b704ef00adc14ac02b70a6100adc24cc02b7029500adc11e402b7047300adc2e9402b70b6f00adc043402b7058b00adc196c02b7027d00adc035c02b7086301544002e013a000b809c8002e1b36000b81318002e0a56000b82948002e1afe000b85308002e174a000b85b78002e052a000b80058056e0e1e015b85258056e194a015b84808056e18e6015b84998056e126a015b82d98056e0f22015b80d58056e09de015b82dc8056e021a015b82c88056e0552015b806b8196a0017009d0005c02b400170d9b0005c364c00170d8f0005c35fc0017025d0005c349c001705290005c14ac0017095d0005c1464001705150005c2cd400170ba50005c2dbc0017015b0005c002c0533050f014cc305c05330513014cc155405330517014cc146c05330a33014cc28d405330d33014cc15240533078d014cc229c053302990164c0924059309af0164c0a0c05930b0d0164c2cac05930b1b0164c239c05930cd70164c17e40593054d0164c0a3413f90299800580a660a1e0299828980a660a2e0299828d80a660a92029982d980a660e9a0299814a80a6605260299839980a660a620299805980a66126e0299813680a661a660299829480a660a56029984ae80a660a32029982aa80a6602b60299804e80a6602d60299805880a66015e029986cd80a661b26029986c780a661a4e029985d280a66195e0299863d80a6617e20299829380a660f0e029986bb80a66032e02998572815320017015b0005c0274001700ff0005c028c001700a10005c029400170d9b0005c364c00170d8f0005c1ccc00170c350005c14ac001705290005c35fc00170a610005c349c00170b350005c2e9400170b6f0005c0a4c001702990005c002c059307230164c14c40593033b0164c152405930b4b0164c0b2406630caf0198c233c066303030198c09540663033101b2c065c06cb019501b2c0e3c06cb08d701b2c346c06cb09db01b2c316406cb001101b2c365c06cb0c7b01b2c2d4406cb084b01b2c348c1a790331839980cc60a620331804e80cc60162033186cd80cc604c6033186c980cc61b1e0331861a80cc60a560331829480cc61afe0331853080cc61a4e0331857280cc60be6033181bb80cc610ca0331812980cc607ea0af68181c095c060708c50181c25fc165902c9839980b26001602c9829880b260a2e02c9828980b260e4602c982a480b26169602c9804e80b26015602c9805080b261b3602c9813180b261b1e02c9829580b260a5202c986bf80b2614c202c9812b80b2616de02c9812480b2612da02c9846b80b26060602c9812880b2605920331846280cc6094e0331861480cc606ee033186c880cc618ce0c7a8164c0c0c059302510164c25b4059308d70164c09240593000b0164c1c8c059305490164c2d2c0593052b0164c14a405930d7f0164c29840593033b0164c1ccc059305310164c0a640593040d0164c056c0593009d0164c02b4059300ab0164c0284059300a50164c366c0593072b0164c15f40593076d0164c30d40593049d0164c2cd405930b6f0164c0a4c059303e90164c004405930a870164c0b2406630c650198c194c06630c3d0198c0f7c066308050198c31ec066302430198c096c066306570198c09640663044d0198c267c13a10303804e80c0e0142030385b780c0e04920303814980c0e0a520303829580c0e166a030384b680c0e11ae030385f980c0e00160303839180c0e0a92030385a580c0e1afe0303853080c0e06760303839980c0e0a620303814c80c0e081a030380ad80c0e01560303805280c0e1b36030386c980c0e1b1e0303861a80c0e04ae030384be80c0e119e030381af80c0e06060331816480cc607720331803080cc60a16033184fc80cc604a609288164c0284059302490164c0044059306530164c2fcc059300af0164c14cc05930c050164c168c059304710164c120c059303cb0164c31ac059300810164c1ca4059302650164c128c1661) (ReplayFast.packedGroup 3 0x29901b2c352406cb009d01b2c02ac06cb0d9b01b2c098c06cb072b01b2c15f406cb052301b2c30d406cb052b01b2c35fc06cb0a6101b2c097406cb025701b2c2dbc06cb0b2b01b2c145c06cb051301b2c143c06cb0c0b01b2c235c06cb033101b2c0da406cb09d501b2c06b406c90369829580da60a520369869380da61afe036986c780da61b260369800580da60ba20369814c80da602f20369846780da60822036986a480da611ae0369804e80da601460369805080da61b360369839580da6166a0369814980da607320369829380da6124e0369849180da6000e036985a380da606560369840180da613f60369829980da609020369805e80da609e603698127818ca06cb052901b2c14ac06cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x26d01b6c13bc06db05b901b6c2c8c06db093301b6c0b2406db02a901b6c0e5406db00d7057840d960a520365869380d961afe036586c780d961b260365800580d960ba20365814c80d9602f2036586cd80d9606ca036d863d80db604da036d82dc80db61646036d816480db60b66036d83c88164206cb052901b2c349c06cb000b01b2c363c06cb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd7f01b6c363c06db0d9301b6c002c06db05d101b6c0a6406db017901b6c352406db009d01b6c04e406db052b01b6c298406db0ba501b6c2dbc06db094701b6c31ec06db) (ReplayFast.packedGroup 0 0x1b6c0d9406db052901b6c349c06db))))))
def a1 : List (Nat × Nat) := [(5,0x38a0ce06402d813e04e), (173,0x1c50b803381900a904281c40dc04e), (332,0x38a0ce064027c10a04e), (356,0x71419c0cc064027c0e004e), (385,0x5d006f03501820be04f823810801c), (408,0xcb81c509603781820ae056019408203c01800b403c011), (434,0x38a0ce064027c0de04e), (436,0x5d00e283f819c0c804f81f809c02d), (438,0x38a0ff067032013e04e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5170164c146c059305490164c16cc0593075b0164c0924059302c9016ac17d405ab0b2d016ac093c05ab0a39035440b2604ae02c984ae80b260a3202c9828a80b260a2202c9859a80b26032e02c9853880b260f0e02c9869080b260e8a0d888105c0cec041702bd0105c0d94041705290105c349c04170d7f0105c363c04170d930105c002c041705d10105c0a64041701790105c0274041700ad0105c02ac041700a30105c028404170d9b0105c098c041707330105c30d40417052b0105c2984041702570105c2cd404170ba50105c2dbc041702930105c082c059307230164c0e4c059305310164c0b8c059305490164c2a9c059305170164c0cc4059304110164c16cc059305130164c143c05930b4b0164c0864059302490164c1d5c0593001b0164c0c0c059303c10164c095405930c590164c0cac0593019701c74086617e6075a8105c0cec041702bd0105c0864041703650105c14a404170d270105c35fc04170d8f0105c364c0417000b0105c1744041702990105c05e40417009d0105c02b4041700a10105c366c041702570105c14ac0417095d0105c1464041705150105c144404170b6f0105c0a54041702930105c02dc0417020b0164c233c05930d470164c0ba40593050f0164c31e4059307570164c2fdc059305130164c036c059308fd0164c195c059305170164c0b9c059308d50164c0b54059300630164c08fc1629020b81498082e052a020b805b8082e0166020b86cd8082e06ca020b804e8082e015a020b85b78082e0676020b82c28082e0432020b82948082e0592020b86398082e0a06020b86938082e1afe020b86c78082e1b26020b80058082e0ba2020b814c8082e02f2020b80518082e0a56020b859a8082e174a020b82088082e000e020b83b58082e05fe020b81248082e0eae020b84b38082e0a1a020b84618082e0a1e020b82898082e0a2e020b828d8082e0a92020b83cc8082e1a7e020b83c38082e032e020b865e8082e04160369857c80da61402036980c082a5205ff0d9b017fc14a405ff052b017fc2cd405ff02bd017fc027405ff00a1017fc001c05ff0803017fc104405ff00a3017fc1dac05ff0293017fc0a5405ff00b7017fc0d9405ff00ad017fc2dbc05ff033b017fc161405ff02c9017fc31cc05ff0503017fc002c05ff05d1017fc35fc05ff049d017fc349c05ff0257017fc257405ff0519017fc145405ff0511017fc23f405ff0655017fc195c05ff067d017fc02f405ff005f017fc096c05ff0633017fc193c05ff024f017fc0f4c05ff024d017fc356405ff05a3017fc1d0405ff048b017fc122405ff0967017fc09c405ff02ff01b4c30241561033b815e80cee06da033b829580cee0a52033b866a80cee159a033b828780da2057b0365015ec14a4057b0d27015ec35fc057b0d8f015ec364c057b000b015ec1744057b0299015ec05e4057b0d49015ec0274057b00ad015ec028c057b00a1015ec366c057b052b015ec2984057b0b35015ec2dbc057b0295015ec0a4c057b029f015ec320c057b02db015ec0cec057b072d015ec001c057b00b7015ec2b34057b0757015ec195c057b067d015ec194c057b0655015ec0f64057b00bd015ec168c057b03d30319408660a5202198693808661afe021986c7808661b2602198005808660ba20219814c8086602f2021986a480866013a02198050808661b36021982958086614c20219859a8086616de0219814a8086605260219810c80af6053e02bd864180af605b602bd819d80af6106a02bd805b81d5a04330b6f010cc027404330139010cc2e9404330365010cc0a4c0433084d010cc0a1404330529010cc0b2404330c73010cc140c04330d27010cc35fc04330d8f010cc364c0433000b010cc174404330299010cc05e404330d49010cc14ac04330295010cc0dbc043302b9010cc0aa4043308d7010cc2a9c043307a7010cc143c0433010b010cc144c043302bd010cc145c0433051b010cc1524043305b3010cc310c043305c9010cc065c04330cbd010cc08f40433021901bbc09bc0b4d036f85b780dbe013a036f809c80dbe174a036f81b280dbe0526036f842680dbe050a036f829480dbe1a4e036f86bf80dbe1b1e036f86c980dbe0016036f82e880dbe0532036f80bc80dbe015a036f805180dbe0142036f86cd80dbe04c6036f839580dbe04ae036f829580dbe12ba036f828c80dbe0a2a036f828880dbe166a036f81b780dde01ba037783d380dde0f0a0377841480dde13f60377832e80dde05020377808480dde0492037786a380dde04fa0377806380dde020a037783b080dde1a520377820880dde0ed60377853280dde0a5a0377864b80dde0b0a037784b380dde18120377858f82dd206df0b6f01b7c027406df013901b7c2e9406df036501b7c0a4c06df084d01b7c0a1406df052901b7c0b2406df0c7301b7c140c06df036d01b7c349c06df0d7f01b7c363c06df0d9301b7c002c06df05d101b7c0a6406df017901b7c352406df00ad01b7c028406df0d9b01b7c1ccc06df052b01b7c298406df0b3501b7c0a5406df072301b7c0e4c06df053101b7c0b8c06df039901b7c152406df0aa701b7c145c06df0cd501b7c16cc06df051301b7c143c06df0b4b01b7c0dbc06ef026f01bbc24f406ef019701bbc32f406ef0a0101bbc2a5406ef018101bbc17d406ef024901bbc2fcc0eb5036f839180dbe0a92036f839980dbe0a62036f828b80dbe0a26036f828780dbe1696036f82d980dbe0e9a036f829580dbe0a52036f866a80dbe0726036f855380dbe16de036f85d280dbe0526036f842680dbe166a036f814a80dbe13ea036f837880dbe15e2036f85a780dbe0efa036f81cb80dbe0b2a036f81ca80dbe04f6036f868e80dbe0952036f827680dbe04360cc68164c0d94059305290164c349c0593000b0164c363c059302990164c35240593009d0164c04e40593052b0164c35fc05930a610164c2e9405930b6f0164c09b4059304ef0164c24cc059302c901b7c0aa406df010d01b7c035c0cb5) (ReplayFast.packedGroup 3 0x9d82ef802761a92009d846b802760a1e009d8289802760376009d827f8027618e6009d82958027612ba009d859a8027613ae009d8596802760be6009d82a6802760536009d81298244200170c350005c35fc00170d270005c14a40017052b0005c2574001705190005c1454001705110005c2cd400170ba50005c2dbc001702950005c0a4c00170d8f0005c364c00170d9b0005c0274001700a30005c02b40017000b0105c1744041702990105c3524041701790105c0d940417036d0105c0af40417033b0105c1614041708c10105c082c052f02b9014bc0a5c055302a90164c0afc059308d70164c1f6c05930aa70164c2844059300b50164c02cc059300b70164c143c059304110164c144c0593))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b9004ec242c013b05df004ec1404013b0d7f004ec2984013b0d27004ec2574013b0519004ec1454013b0511004ec06ec013b0d49004ec0a7c013b08d7004ec2bec013b0d4b004ec143c013b02a1004ec144c013b0517004ec0274041702490105c1d6c041702830105c2184041705910105c2cac041708e70672402760a52009d8693802760016) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb6f004ec14ac013b0ba5004ec30d4013b0529004ec2cd4013b0c0f004ec02b4013b00a3004ec0294013b0411004ec1e44013b05b3004ec002c013b04ff004ec31cc013b) (ReplayFast.packedGroup 0 0x13b))))))
def a2 : List (Nat × Nat) := [(5,0x1c5067032013e04e), (78,0x1ac438a0de06702dc14009f02700f8032010), (268,0x1d58e0655409704400dc06402280f806002f016808002200e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6e804ec14a4013b000b004ec13fc013b0c73004ec16e4013b05df004ec1404013b072b004ec15f4013b0523004ec30d4013b052b004ec35fc013b0a61004ec1274013b0d27004ec2cd4013b0ba5004ec2dbc013b0295004ec0274041702770105c2c2404170aa10105c082c041f096d0107c0654041f0b850107c06ac041f08530107c16a4041f09970107c1664041f0d290107c09bc041f08750107c083c042701e50109c091c042704950109c096404270b750109c264404270213014bc2754052f0297014dc2294053703a1014dc0ba4053703ad014dc03a411d90297861a80a5e0a520297829580a5e166a029785b780a5e05b6029781a180a5e067a02978074823b2042705b90109c30d404270ba50109c2dbc042703330109c0d5c042708bb04524082e1a4e020b804e8082e1542020b82948082e1612020b813b8082e0016020b827f8082e18e6020b82ef8082e0a02020b86bf8082e0a56020b859a8082e174a020b85b78082e0526020b846b8082e056e020b815f8082e0a1e020b866a8082e0a26020b828b8082e0a36020b82a48082e0416021386c68084e0542021380de8084e12e6021386c08084e1576021381418084e104a07988105c14ac041705290105c349c0417009d0105c2a84041702bf0105c3354041708d70105c143c04170b090105c0adc0417000b0105c30d404170d7f0105c2574041705190105c1454041705110105c2cd404170ba50105c2dbc04170c0f0105c027c041708e90105c1f6c0417040d0105c0aec041701710105c155404170217031d402760016009d82ef802760a52009d86bf80276093a009d8693802760a56009d84ae802760a32009d8105802760b66009d804e8084e0e9a021381348084e19aa021382938084e195a021386598084e12da0213846b8084e0542021382878084e01220213804a8084e10fa021381528084e1a56021382448084e18a20213869682a520417000b0105c177c041705010105c13fc041705290105c35fc0417049d0105c097404170d270105c14ac04170b350105c2e94041702950105c15240417051b0105c145c041705130105c143c04170c0b0105c235c0417096d0105c065404170b850105c06ac04170d490105c16a4041709970105c1664041707150105c1c9c041708750105c091c0417040d0105c09640417081f0105c1ca4041701b906cc402760a52009d80058027609fe009d8639802760b72009d82ef802760a02009d8295802761afe009d853080276093a009d869380276166a009d85d28027616de009d814a802760b66009d83c8802760baa009d804e8082e0416021384b68084e032a021385c28084e0356021386a48084e10a6021382d48084e132e021381378084e10ea021381078084e03ca0213824a8084e0a72021385ba8084e13220213852c8084e05ba0213816d8084e0b220a0c8105c0274041705b30105c1d34041705d50105c1e44041702930105c0a54041705290105c002c041704ff0105c31cc041700b90105c177c041705010105c30d40417052b0105c35fc04170a610105c127404170d270105c095c0417095d0105c1464041705150105c144404170b350105c2e9404170b6f0105c0a7c041708d70105c1f6c04170be50105c143c041701710105c2254041705130105c1c84041705170105c0a640417040d0105c027c041700a50105c028c0417015f0105c0a5c04170d4b0105c0adc041702a10105c266c04170d450105c084c0417020b014dc0a6c055305390154c17f4055300170154c28340553024d0154c032c11dd029982aa80a6603760178814bc349c052f000b014bc14a4052f0d7f014bc1274052f0171014bc2254052f0a95014bc235c052f050f014bc144c052f052b014bc2984052f029f014bc13fc052f0c73014bc177c052f072b014bc15f4052f076d014bc30d4052f095d014bc1464052f0515014bc1444052f0b35014bc2e94052f0b6f014bc0a4c052f014d014bc057c052f0297014cc0a6c053304a7014cc1b8c053307df014cc121c05330c1b014cc0d7c053307a1014cc26e405330273014cc085c053305cd014cc153405330b25014cc09d405330525014cc2664053307fd04df40a5e01fe0297805580a5e04aa0297800b80a5e0ece0297807780a5e08120297835280a5e019a0a90804ec14a4013b000b004ec13fc013b0c73004ec30d4013b052b004ec35fc013b0a61004ec095c013b095d004ec1464013b0515004ec1444013b0b35004ec2e94013b0b6f004ec303c013b00a5004ec0274052f0197014bc0654052f0a71014bc1e1c052f09db014f4027616de009d829580276174a009d861a802760a52009d859a80276181e009d807f802760b66009d83a6802760526009d814a802760016009d827f8027618e6009d805c802760bbe009d8280802761afe009d824e802761a4e009d804e80a5e12da029785c280a5e0356029786a680a5e10a6029782d480a5e132e029783c380a5e04de0297810780a5e03ca0297864980a5e16ea0297829380a5e18ee0bd4804ec0274052f0b6f014bc14ac052f0ba5014bc30d4052f0529014bc2cd4052f0c0f014bc05ac052f015f014bc02c4052f00af014bc02b4052f00a3014bc0294052f0411014bc229c052f078d014bc0a4c052f0295014bc002c052f04ff014bc31cc052f00b9014bc16e4052f090b014bc177c052f0501014bc35fc052f0a61014bc349c052f095d014bc1734052f029f014bc235c052f0d4b014bc143c052f02a1014bc144c052f0517014bc082c052f09af014bc0924052f0297014cc06fc053301b9014cc0afc05330d7702a640a5e11ae0297828780a5e0a260297829480a5e00160297827f80a5e18e6029782ef80a5e1a4e0297829580a5e12ba0297859a80a5e15ca0297859680a5e0be6029782a680a5e05360297812982442041705b30105c1d34041707910105c16e404170c350105c0a0c041708610105c3034041705910105c2cac041708e70105c14b4041701bf0105c3384041705f90105c0a3414f5) (ReplayFast.packedGroup 3 0x2950107c14a4041f000b0107c13fc041f0c730107c02e4041f05b90107c242c041f026b0107c30d4041f052b0107c35fc041f0a610107c2cd4041f0ba50107c2dbc041f08250107c3284041f0c0f0107c027c041f03ff0107c1034041f0a470107c0cd4041f02db0107c1f7c05ed020b804e8082e0496020b82948082e1612020b80058082e09fe020b852a8082e1a4e020b85508082e0526020b814a8082e18e6020b805c8082e0b72020b84858082e0bbe020b82808082e04d6020b83958082e0a56020b859a8082e174a020b85b78082e0f32020b84868082e0742020b81d88082e0a92020b866a8082e0a36020b86508082e0a2e020b81878082e0a26020b80c88082e1866020b81748082e199a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x20f813b8083e18e6020f861a8083e0a56020f86bf8083e14c2020f859a8083e174a020f85b78083e041e0213819e8084e148e021381ff82832041f009d0107c0a4c041f) (ReplayFast.packedGroup 0 0x20f81058083e013a020f81258083e0a52020f85848083e0016020f827f8083e14aa))))
def a3 : List (Nat × Nat) := [(78,0x1c5067027c09c010), (261,0x7141e00df067027c0e004e), (263,0xe283c01be0ce04f81b809c03e), (332,0xc6c5f906f03501820a904f8264108036)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20b80b48082e1a4e020b84b98082e195e020b855d8082e013a020b827f8082e18e6020b861a8082e0a56020b85308082e12ba020b828c8082e0a2a020b859a8082e174a020b85b78082e0526020b82a88082e067e020b81a28082e05b6020b81818082e01ae020b866a8082e181e020b812a8082e0026020b809c8082e1752020b80678196a02d3009d00b4c14a402d3000b00b4c13fc02d30c7300b4c177c02d3050100b4c14ac02d30d7f00b4c298402d30d2700b4c2e9402d30b6f00b4c2a8402d301690105c06f4041709730105c360404170abb0105c0a0c0417020b0107c083c04270d090109c3354068901698693805a6154201698294805a616120169813b805a6013a01698005805a609fe01698639805a60bbe01698280805a604d6016985d2805a616de01698295805a6054a016980b48084e0a4e021381d48084e06b20213814d8084e0e9a021386948084e01220213804a8084e0b66021381248084e0702021382a48084e171e021382518084e0a360213860980c4a02d302a500b4c0a5c02d3021300b4c14a402d30b0900b4c09dc02d3009d00b4c0a4c02d3029500b4c002c02d304ff00b4c31cc02d300b900b4c16e402d305df00b4c30d402d30d7f00b4c127402d30d2700b4c14ac02d30b3500b4c2e9402d30b6f00b4c335402d301690154c0d54055307150154c0354055305b30154c36140553074d0154c360c0553052d0154c043c055309570154c35c412a901698295805a60a520169866a805a6054a0169814b805a616120169813b805a6013a01698149805a6052a01698005805a609fe01698639805a60172016982dc805a61216016982ef805a60e56016982be805a6186a016986bf805a6093a01698693805a6166a016985d2805a616de01698154805a60a2e01698289805a60a1e0169815b805a6065a016981d1805a60a9601698167805a6118601698553805a60e9a01698286805a612ce016983ab805a60eb601698056805a602d202b9804f80ae61b0e02b982098360a056f02a9015bc145c056f0513015bc143c056f052b015bc14a4056f0cd5015bc0a94056f0297015bc2c24056f0277015bc0274056f0293015bc0a54056f000b015bc13fc056f0c73015bc02e4056f05b9015bc242c056f05df015bc1404056f026b015bc1cac056f0c35015bc349c056f0257015bc2574056f0519015bc1454056f0511015bc2cd4056f0ba5015bc2dbc056f00d5015bc3284056f029f015bc2314056f097f015bc0924056f0757015bc30cc056f0d3b015bc30dc056f0d47015bc1c9c056f0729015bc27f4056f0c0f015bc3334056f0469015bc05ac056f0bef053740aa60a5602a9829480aa619aa02a9815280aa6052e02a986bf80aa6042602a980d680aa6001602a9810f80aa61a4e02a9855080aa6161202a9813b80aa6013a02a9814980aa6052a02a9827f80aa618e602a9805c80aa60b7202a9848580aa604d602a9861a80aa604ae02a984ae80aa60a3202a9828a80aa60a2202a9859a80aa6174a02a985b780aa60a3602a982a480aa60b6602a983c380aa61a6a02a986c280aa60e9a02a9865080aa6053e02a9860780aa60a5a02a983ab80aa611aa02a986a380aa61ae202a9810b821a2054b0d270152c2a84054b05290152c2c24054b009d0152c0a4c054b02950152c002c054b04ff0152c31cc054b00b90152c16e4054b090b0152c177c054b05010152c09ac054b0c350152c14ac054b0d7f0152c2984054b02570152c2574054b05190152c1454054b0b350152c2e94054b0b6f0152c0ccc054b03210152c1cb4054b05510152c0d14054b033d0152c230c054b05130152c3354054b0ca10152c16bc054b05170152c25fc054b0c330152c3634054b0c0f016d40a5e1a4e0297855080a5e0a560297829480a5e1afe0297853080a5e052e02a5819980a960e5a02a581a280a96161a02a5828b8144a052f02970152c349c054b0aa10152c14a4054b0b090152c09dc054b009d0152c0a4c054b02950152c002c054b04ff0152c31cc054b00b90152c16e4054b090b0152c177c054b05010152c09ac054b0c350152c35fc054b049d0152c14ac054b095d0152c1464054b0b350152c2e94054b0b6f0152c0054054b029b0152c0a84054b0ca10152c0a7c054b02490152c0a94055307150154c34c4055305b30154c1cd40553074d0154c1ab405530b910154c1eec1b0502a5812480a96013a02a5829480a96001602a5827f80a9618e602a5800a80a96161202a5813b80a960b7202a5848580a960e5602a5869380a960a5602a5859a80a96174a02a5858680a96025602a5809480a960eae02a5800f80a96003602a5828b80a960a2602a5828780a96158602a5846280a961a7602a583a780a960ea202a5861b80a960e4e02a583db80a960e5202a582068207a0543072b0150c15f4054303a30150c152c054303550150c04ac05430129048340a7e002a029f806a80a7e1136029f83a180a7e0142029f803480a7e019e029f804f80a7e07fe0770814dc09dc05370293014dc0a54053700b9014dc16e40537090b014dc14a40537052b014dc2cd405370ba5014dc2dbc05370527014dc249c053703a9014dc0d640537074d014dc3284053705b3014dc0c4c05370975014dc30cc05370757014dc0bb40537089b014dc03dc1a790297869380a5e15420297829480a5e16120297813b80a5e013a0297800580a5e09fe0297863980a5e0bbe0297829580a5e1afe0297853080a5e166a029785d280a5e16de0297814980a5e19aa0297869480a5e068a029781d480a5e06b20297812480a5e002a0297806a80a5e00de0297844d80a5e0e860297803480a5e019e060a8109c349c04270aa10109c14a40427000b0109c13fc04270c730109c16e40427020b0109c22ec0427020b0109c349c04270aa10109c0274042705290109c002c042704ff0109c31cc042705df0109c14ac04270d7f0109c298404270b350109c2e9404270b6f0109c083c04270cd50109c34a4042703450109c09241a0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x20f81f48083e18ca0c0e8105c05a40417009d0105c14a40417000b0105c13fc04170c730105c242c041705df0105c140404170c350105c35fc04170d270105c14ac04170b350105c2e9404170b6f0105c0a4c041701bd0105c06a4041709730105c360404170abb0105c32bc04170ab50105c2d7c0417020b0107c0054041f0d090107c1e64041f02d10107c0cbc041f03b10107c0ba4041f03670107c1524041f0cd50107c303c041f051b0107c0294041f00a30107c145c041f05130107c143c041f08c30107c0c0c041f050d0107c0fa4041f07170107c259c041f06a30107c3194041f03db02d14082e0016020b82808082e0a52020b86bf8082e037a020b82ef8082e1b02020b855a8082e0506) (ReplayFast.packedGroup 2 0x20f804e8083e0a52020f80058083e09fe020f86398083e1216020f81058083e06ae020f81688083e065e020f83cc8083e0a92020f828d8083e0a2e020f82898083e0a1e020f84618083e0a1a020f84b38083e0eae020f80b48083e0bbe020f861a8083e1a4e020f82958083e166a020f85d28083e16de020f81498083e195e020f81818083e05d2))))
def a4 : List (Nat × Nat) := [(180,0x1c506f833813e04e), (261,0x1c506702bc13e04e), (263,0x1c5078033817c09f04701c009c03e), (335,0x80030817809a04502080f8078030016808002200e), (336,0x70033815c07f03781900c004e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb350109c2e9404270b6f0109c0a54042702930109c0124042700a10109c01a404270c0f0109c027c042703ff0109c100404270213014dc19b405370281014dc033c05370605014dc23bc05370875014dc23540537049300e940a5e0a520297800580a5e09fe0297863980a5e013a0297810580a5e010a0297812480a5e021e0297829580a5e16de029785d280a5e166a029782dc80a5e05220297866a80a5e041e0297800a80a5e12160297839580a5e0afa0297829180a5e06ae029783cc80a5e05a20297819780a5e13aa029782a480a5e0a360297828b80a5e0a260297828780a5e11860297828680a5e12ce0297810b80a5e120a0297803c80a5e0f7a029785fb80a5e00c60806810bc05a4042f009d010bc092c042f0529010bc002c042f04ff010bc31cc042f0d27010bc14ac042f0b35010bc2e94042f0b6f010bc0a4c042f026f010bc2954042f00cb010bc065c042f0703010bc2adc1751010f82958043e16de010f85d28043e0a52010f859a8043e0b72010f81488043e19aa010f81078043e002a010f83958043e0afa010f82918043e186a010f81498043e1ae2010f80878085e06ae021783cc8085e05a2021781d68085e13aa021782a48085e08260217828d8085e013e0217828b8085e0142021780558085e015a021782898085e120a021783298085e0cfa021783de8085e0a1e021780668085e0796021780308085e135207708087c14ac021f0b6f0087c14a4021f0b350087c35c4021f0cd50087c0a4c021f02950087c02e4021f072b0087c15f4021f0c350087c2e94021f023f0087c08ec021f02170087c152c021f03a50087c0e9c021f074d0087c043c052f0bcf014bc032c17990217861a8085e01aa0217814f8085e179a021783a682d4a010b052b0042c2dbc010b0ba50042c14a4010b0b350042c002c010b04ff0042c31cc010b05b90042c0274010b020b0042c0a44010b0cd50042c083c010b00150042c05a4010b024b0042c177c010b0c350042c35fc010b0d270042c0a54010b02930042c0214042f0217014bc027c052f00ab014bc0a5c05370283014dc0a6c054b0caf0152c0a94055301d10154c08fc0553023b0154c2cb4055302a10154c318c055307bb018840a96035a02a5824e80a9615c202a5844880a9610ea02a5814080a9604b20770814dc06b4053705df014dc1404053704ff014dc0a54053701b9014dc06ec053701c1014dc071c05370ab9014dc224405370b5d014dc0a040537025903b840a5e186a0297829480a5e0a560297859a80a5e16de029785d280a5e19aa0297800580a5e09fe0297863980a5e0b720297804e80a5e04160297814880a5e041e0297804280a5e042e0297804f80a5e015a0297805580a5e0142029786bf80a5e035a0297810f80a5e002a029780b480a5e12160297853080a5e093a029784ae80a5e052a0297814b80a6e031e029b80dc80a6e0376029b80e380a6e041a029b86c580a6e01aa029b844d80a6e14ee029b832280a6e0486029b831580a6e144e029b812c80a6e04b6029b82e980a6e175a029b81ee80a6e10ca029b828780a6e0b46029b828d80a6e169605488106c083405370ba303c940a5e186a0297829480a5e0a560297859a80a5e16de029785d280a5e19aa0297800580a5e09fe0297863980a5e0b720297804e80a5e04160297814880a5e041e0297804280a5e042e0297804f80a5e015a0297805580a5e01460297805080a5e014a029786bf80a5e035a0297810f80a5e002a029780b480a5e0bbe0297824e80a5e1a4e0297814980a5e195e0297814b80a6e053602a5832280a96048602a5831580a9604b202a5833680a96019e02a5815280aa607d206468152c14a4054b0d7f0152c14ac054b0b6f0152c2e94054b0b350152c002c054b04ff0152c31cc054b05b90152c0274054b020b0152c0a44054b0cd50152c083c054b00850152c06b4054b021f0152c30d4054b02170152c027c054b00a10152c0054054b02930152c349c054b05df0152c05a4054b00a50152c028c054b00ab0152c02b4054b0caf0152c0a5c054b029b0152c1914054b02430152c289c054b025b0152c03fc054b02950152c02e4054b026b0152c2574054b03030152c143c054b05130152c2eb4054b05170152c2b94054b08b10152c34e4054b0191018640a6e002a029b824e80a6e12ba029b859a80a6e0196029b806680a6e0ee2029b812c80a6e0812029b831580a6e0bde029b837680a6e11de029b812180a6e04b6029b818180a6e0c96029b828780a6e049e029b85d680a6e117a060e814bc0054052f090b014bc30d4052f0529014bc1274052f052b014bc2574052f0519014bc1454052f0511014bc2cd4052f0b6f014bc0a4c052f02dd014bc351c052f0757014bc2414052f0653014bc19f4052f00cd014bc096c18dd021782948085e1afe021780d68085e02d20217804e8085e05260217814a8085e00160217827f8085e18e60217805c8085e0b72021784858085e0bbe021781358085e1a4e021782958085e12ba0217828c8085e0a2a021782888085e166a021785d28085e16de021782088085e0826021781098085e195e021786a08085e05d6021786508085e1ae2021781738085e032e0af48109c14ac042704130109c10440427040d0109c082c0427000b0109c35fc042705290109c063c042701bb0109c071c0427036b0109c0b7c0427021704454083e186a020f845d8083e01ae020f85238083e07fe0a0c8042c14ac010b05290042c3354010b02910042c0274010b000b0042c13fc010b0c730042c0054010b020b0042c16e4010b090b0042c1cac010b057d0042c148c010b0d7f0042c2984010b0b6f0042c0d5c010b07990042c0b44010b03ab0042c0cbc010b09d50042c1524010b0aa70042c146c010b05390042c145c010b05130042c143c010b08c30042c1434010b09670042c1d5c010b020f0042c06e4010b01bb0042c1ca4010b08a10042c0d9c010b03f50042c282c010b01550042c02140427040d0109c27ac0b69) (ReplayFast.packedGroup 4 0x87c14a4021f0d7f0087c1274021f02950087c06b4021f000b0087c2dbc021f05010087c13fc021f0c730087c242c021f072b0087c15f4021f05b90087c1504021f009d0087c082c021f00150087c0214021f021f0087c14ac021f0a610087c05a4021f010f00f1c084c03c7087500f1c125c03c701e3014bc22b4052f0259014bc2cd4052f0ba5014bc249c052f0359014bc0ecc052f08af014bc104c052f081f01c04084e0e56021383008084e0c0a021385528084e05020213826e8084e0a4e021381ac8084e1526021383a68084e143e0213826c8084e0b660213829a8084e144e021384ba8084e00c6021381218084e0eae094a8087c14a4021f04ff0087c31cc021f05010087c0a54021f026f0087c0354021f06010087c2a94021f09270087c083407510085804e802160a52008580058021609fe0085863980216002a00858105802160a02008586bf802160a560085859a8021616de008580428043e0492010f80878084e052e0213810f8084e035a0213810980a6e120a029b832980a6e04de029b812180a6e0c02029b830280a6e144e029b826e80a6e09b20a928109c14a404270d7f0109c0a5c042701ad0109c002c0427021f0109c13fc04270c730109c02740427020b0109c0214042702490109c043c0427052b0109c3354042700150109c30d40427049d0109c095c0427095d0109c1464042705150109c14440427))
def a5 : List (Nat × Nat) := [(66,0x38a0ce04f81fc09c02d), (135,0xe284001fc0f1067027c09c02d), (262,0x2000fe07883a01c20de06703301920c505802b81580a0), (263,0xfe06702b8100071032013408203e01800b4040011), (267,0xba01c508003c019c09f028813807c00c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13780cb804de047e020c8087c14ac021f05290087c3354021f0d7f0087c2984021f00850087c1cb4021f05130087c145c021f051b0087c1524021f05b30087c0d04021f0aa70087c0274021f000b0087c13fc021f0c730087c242c021f020b0087c0ccc021f0c830087c1d5c021f095d0087c1464021f05150087c1544021f01690087c0a4c021f02950087c02e4021f05b90087c09ac021f0c350087c095c021f0ba50087c2dbc021f02790087c3284021f02f70087c25fc021f04a70087c306c021f03370087c31b4021f0b110087c0cd4021f00ad03564021604160085804e802160a52008580058021609fe0085863980216121600858395802160afa008583b6802160a560085859a80216174a008585b780216010a010f8087804de026e01e381428078e046e01e3811f8078e186201e384738078e06b201e381d48078e103a01e384ba8078e01aa01e383ab82412026f009d009bc14a4026f000b009bc13fc026f0c73009bc2e94026f0b6f009bc14ac026f01e5009bc3424026f013700f1c078c041f0549028d40796021e01e582948079603ca020f811a8083e0a56020f85b78083e166a020f86b88083e03a2020f804e8083e0016020f827f8083e18e6020f800a8083e0e56020f82be8083e0eda020f861a8083e075a020f81078084e18fa021383e78084e0f7608e880f1c027403c7024b00f1c002c03c704ff00f1c043c03c7052900f1c079403c7023900f1c295403c7023500f1c14ac03c70b6f00f1c2cd403c70d7100f1c071c03c7008500f1c082c03c7016900f1c31cc03c705df00f1c140403c70c3500f1c349c03c70ba500f1c0a4c03c705b300f1c1e1c03c70bd500f1c1d3403c70d2900f1c338403c7024900f1c20741209013780f2804de0a5201378295804de021e013780e8804de038e01378105804de02d201378005804de0bbe013786bf804de093a01378693804de0a2e01378392804de026e01e386948078e012201e3804a8078e108201e384908078e0e5201e386968078e18a20a94809bc145c026f0513009bc143c026f0529009bc002c026f04ff009bc31cc026f010d009bc0274026f024b009bc043c026f01e5009bc08e4026f0a55009bc14ac026f0b6f009bc2cd4026f0d71009bc072c026f01d1009bc0054026f020b009bc05a4026f0293009bc0a54026f00b9009bc16e4026f090b009bc09ac026f0c35009bc35fc026f0a61009bc095c026f0ba5009bc04dc03c70aef00f1c182c03c703ff00f1c219403c70a5700f1c32841a5d01378289804de0a1e0137861a804de166a01378055804de026e01e3804f8078e181e01e3832d8078e080201e382068078e158a01e3863481c9a021f020b0087c05a4021f009d0087c14a4021f000b0087c13fc021f0c730087c1404021f0c350087c14ac021f0d7f0087c2984021f0d270087c2cd4021f0ba50087c2dbc021f02930087c043c03c701e500f1c06fc03c7094700f1c078c042700d70109c3424042709e70109c339404270cd70109c17e40427087b0109c0a3404270bd50109c15240427051b0109c145c0427093903944078e0a5601e382948078e03c6021380e68084e021e021380f28084e128e0213804e8084e00160213827f8084e18e60213800a8084e0416021384858084e186a0213859a8084e174a021385b78084e06ae021383cc8084e05a2021381978084e075a021382a48084e08260213828d8084e0a2e021382898084e0a1e021384618084e0a1a021384b38084e0eae021381078084e013e0213810b8084e014209048107c1e64041f05490107c146c041f05170107c082c041f03570107c14a4041f01bf0107c05a4041f000b0107c177c041f0d7f0107c1274041f0d270107c14ac041f0d290107c0244041f00950107c2104041f09210107c0dfc041f0d2d0107c3144152901e380878078e03ca01e384a38078e0a5201e380df8078e013a01e380058078e09fe01e386398078e002a01e381058078e049601e384858078e0e5601e382be8078e1afe01e3824e8078e04ae01e382958078e166a01e385d28078e16de01e380f18083e1a12020f81ab8083e0f32020f84868083e05a2020f81978083e075a020f82a48083e0a36020f828b8083e0a26020f82878083e1186020f84c68083e0a1a020f86548083e12ce020f81d78083e0eae020f85d88083e10ce020f852a8083e0a96020f8077828ea03cb008500f2c082c03cb009d00f2c14a403cb000b00f2c13fc03cb0c7300f2c16e403cb05df00f2c1cac03cb057d00f2c148c03cb052b00f2c2cd403cb0ba500f2c2dbc03cb035900f2c0ec403cb09d500f2c341c03cb020f00f2c09241a5101e381058078e02d201e3804e8078e049601e380058078e0a0201e3827f8078e186a01e382958078e0a5201e386bf8078e14c201e386938078e166a01e385d28078e16de01e3814a8078e052601e380df8078e128e01e384f38078e19ca01e3866b8078e0bf201e382fd8078e10f601e381468078e03c601e5810e8079603ca021385498084e04620213856e8084e14aa021385ea8084e0a920213828d8084e0a2e0213849c81ca203c7094700f1c027403c7024b00f1c002c03c704ff00f1c30d403c7052900f1c35fc03c7049d00f1c14ac03c70b3500f1c2e9403c70b6f00f1c078c042704db0109c296c04270a270109c124c042702430109c05c4042708110109c296404270a550109c027c042700a103224078e128e01e382948078e037e01e381058078e02d201e3804e8078e049601e380058078e0a0201e3827f8078e186a01e386bf8078e093a01e382958078e166a01e385d28078e16de01e3841c8078e178e01e382498078e097601e3825a8078e102201e380e98078e0bd201e3852a8078e032601e383038078e14b201e381218078e013e01e3805081912021f01690087c002c021f05010087c13fc021f052b0087c14a4021f0d7f0087c2984021f0d270087c087c021f01ad0087c043c03c701bf00f1c2a9403c7060d00f1c279c03c705f900f1c137c0bc9) (ReplayFast.packedGroup 3 0x169806b805a6121601698641805a60eae016980b48078e0bbe01e382808078e186a01e386938078e12ba01e3828c8078e166a01e385d28078e16de01e382098078e110e01e3809c8078e025e01e3804f8078e0ee601e3804a8078e053202da809bc05a4026f000b009bc1404026f04ff009bc14ac026f0529009bc35fc026f0a61009bc349c026f021f009bc06b4026f013700f1c06fc03c70aa500f1c08dc03c7060d00f1c279c03c705f900f1c137c0bc901378294804de1afe013780d6804de00160137810f804de0a5601378530804de010a01378396804de0a260137828b804de0a36013782a4804de0b66013783a6804de0416013780b4804de09fe0137814a804de0a4e01378087804de067a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x33f0087c05a4021f03430087c24fc021f02210087c29b4021f06eb0087c149c021f010f019e405a60a5601698294805a61afe01698530805a6010a01698396805a60a260169828b805a60a36016982a4805a60b66016981a0805a6154e01698005805a609fe01698639805a60b7201698105805a606660169809b805a6067e016982c8805a6013a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x52b0005c14a400170d7f0005c298400170b350005c002c010b009d0042c0214021f072d0087c144c021f05170087c146c021f05490087c16cc021f074d0087c04dc021f) (ReplayFast.packedGroup 0 0x17))))))
def a6 : List (Nat × Nat) := [(5,0xe2833813e04e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21384e08084e0e6e021383dc815320413052d0104c1cb4041305130104c145c04130ce90104c2aa4041301ad0104c2a5c0413049d0104c095c041302090109c089c042707870109c08440427098d0109c084c042f08cf010bc25f41735021383968084e0a260213828b8084e01d2021381f48084e1a22021383da8084e0e8a0213819c8084e0a4e0213838083382042301ad0108c06f4042301bb05e14083e02d2020f82948083e1afe020f80d68083e1a4e020f80058083e152e020f82958083e03f2020f80fd8083e1aba020f82708083e1a2606028105c2a5c0417096b00ed4081e052a020781498081e0a06013680edc12ac03b705b100edc2aa415b101698693805a600160169854b805a60a02016982ef805a6040e01698554805a612d60aca8087c1d34021f05290087c14ac021f02570087c349c021f000b0087c2a5c021f095d0087c1464021f05150087c35fc021f0a610087c1544021f072d0087c144c021f0d7b0087c2cd4021f0ba50087c2dbc021f02930087c043c02d3052d00b4c104c02d3016900edc140403b705df00edc05b403b7009f00edc02bc03b7013900edc05ac03b701e300edc154c03b701db0105c06fc041701b90105c06ec041705270105c1534041705550105c2c4c041701270105c04fc041705830105c2134041707bf04834076e0a5601db82948076e1afe01db85308076e0e5a01db84ae8076e0a3201db80058076e02d201db82808076e0bbe01db80f18076e0aa601db812b8076e1a4e01db854b8076e0a2a01db82a88076e0a2601db86bd8076e166a01db85b78076e174a01db83a68076e021e01db82968076e082601db80b68076e013e01db809c8076e015a01db80508076e12d601db81358076e0f9601db84618076e0a1a01db828b8076e052601db864c8076e188a01db86578076e07d201db80098076e03ca01db806f8076e0f0e01db80cb8076e1aca01db84ce8076e165201db80ee8076e03b606b48009c0294002702930009c1dec002708850009c004c04170c650105c2f040417096703ab4078e037a0ac680b4c14ac02d3052900b4c35fc02d30a6100b4c1cb402d3000b00b4c257402d3051900b4c05a403c7050300f1c1c3c03c701e30105c154c041701bd05634078e0a5201e382958078e04ae01e386938078e001601e3854b8078e12ba01e3828c8078e0a2a01e386bf8078e14c201e382a88078e0e5a01e382898078e1af601e3859a8078e16de01e385d28078e0e9a01e380878078e0a5a01e382098078e02d201e383878078e02da01e3804f8078e029a01e3809c8078e015a01e380508078e04da01e3828b8078e052601e380f18082e109e020b80f28082e0ef6020b80828082e0cba020b84968082e154e059080f2c2d2c03b101e382948078e0a5601e3812b8078e1a4e01e380058078e152e01e384ae8078e0a3201e3828a8078e1afe01e385308078e0aa201e383968078e0a2601e386bd8078e166a01e385b78078e174a01e380878078e0a5a01e382098078e0e1e01e380b68078e013e01e380b58078e12d601e382818078e050a01e3814a8078e04de01e3848e8078e15b201e380cb8078e153e01e385938078e165201e386618078e0a9a01e382aa8078e1152052480ecc1e4403b305c100ecc213c03b3059100ecc197403b30b4d00ecc117c03b307bd00ecc1d5c03b303c304ff405b60016016d84b5805b61a4e016d8295805b60a52016d866a805b61966052680b4c14ac02d3074d00b4c043c02d3052d00b4c104c02d3028500b4c092c02d3052900b4c095c02d30d2700b4c002c02d30a9700b4c257402d3051900b4c145402d30d7f00b4c298402d3055100b4c1cb402d3051300b4c35ec02d3051700b4c127402d3025d00b4c2cd402d30ba500b4c2dbc02d3029500b4c0a4c02d30bc900b4c2f2c02d3088d00b4c1e4402d30b4b00b4c04dc02d304ab00b4c11cc02d3047900b4c11d402d308b900b4c33ac02d301cf00b4c154c02d3059100b4c1d5c02d3016900b6c2eac02db013900b6c027c02db0cd500b6c21f402db0af30681405a601ba0169806b82db2026f0a97009bc0764026f0cff009bc06f41b29010f81428043e0a56010f82948043e1afe010f85308043e0e5a010f82898043e0a2e010f86938043e0016010f854b8043e093a010f859a8043e174a010f85b78043e052a010f81498043e127e010f86b88043e1776010f82938043e18c2010f82548043e09da010f866a8043e0172010f86748043e1796010f84468043e15d6010f809b8043e1236010f8087805a60e8a0169813e805a6099a0169832e805a617a60169809d805a604ea04fa809bc1cb4026f0513009bc145c026f088d009bc13b4026f04a9009bc2cd4026f0d71009bc095c026f095d009bc1464026f0515009bc1544026f0d7b009bc0a54026f013700b4c1e1c02d30ba100b4c084402d3019700b4c307402d3060900b4c12ac02d30b0300b4c1b8402d3073b00b4c231402d3027500b4c2c5c02d308cf00b4c12fc02d30a0900b4c06e402d302530279402e60a0600b8809bc0a54026f088d009bc1e1c026f0a9d009bc243c17a5010f86938043e0016010f82958043e0a52010f81428043e1776010f84898043e16de010f85ba8043e096a010f854a8043e0512010f849f8043e0a4e010f866a8043e09da010f82548043e166a010f86b88043e18c2010f86bf8043e14c2010f83968043e0a26010f828b8043e0a36010f84ae8043e0a32010f828a8043e0aa2010f85d28043e052a010f81498043e04f2010f848d8043e0c32010f84dc8043e183e010f84628043e010a010f805c8043e19d2010f85e58043e147e010f81408043e0a76010f83a28043e15d60bec805cc13b401730529005cc12a40173052b005cc2dbc01730b35005cc35c401730d27005cc002c01730a97005cc0a540173070f005cc2e4c0173096b05ca402761292009d80b68199a010b0ba50042c2dbc010b052b0042c14a4010b02950042c0a4c010b04ef0042c242c010b05b90042c02e41941) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xad30103c05a4040f02070104c2aa40413020b0104c11cc041304770104c11e40413070f0104c2c3c041307f70104c18ac041306df0104c33a40413052d0104c2a4c041304130104c0824041f020f0109c05d4042705530109c240404270b430109c084c042f08e7010bc08fc042f023b010bc3354042f0861010bc1e1c042f0b6b02924084e0a52021380dd8084e02d2021380058084e0a56021386bf8084e14c2021383968084e0a260213828b8084e15a6021380d68084e12ba0213828c8084e0a2a021382a88084e1a4e0213854b8084e093a0213812b8084e166a021385d28084e052a021382dd8084e131a021381118084e09c2021382718084e09be021381f48084e0a4a0213842a8084e19e6) (ReplayFast.packedGroup 2 0x87c092c021f05290087c14ac021f02570087c349c021f000b0087c2a5c021f095d0087c1464021f05150087c35fc021f0a610087c1544021f072d0087c144c021f0d7b0087c145c021f049d0087c2e94021f02950087c0a4c021f074d0087c043c040f090d0103c06b4040f))))
def a7 : List (Nat × Nat) := [(9,0xd6065d2bf071428204802080f006002f0100074028011), (66,0x7140c204e02680f803a011), (78,0x10007f03b01b80c205e02c014007c01d), (92,0x38a0fd07c833413e04e), (135,0xe061c504f8138058011), (155,0x72835019e0cc06403141820a904f824008a041), (180,0x1c5078832413e04e), (182,0xed61c504f821009c03f), (236,0x70335895502e012e08802000f2071028011408203e01800bc040011), (237,0x1e20e406f035019e0c8062823810804e), (241,0x39019e0c105782a413e084), (242,0x70335897402e012e08802000f2071028011408203e01800bc040011), (264,0x2000f1072035019e0c506082fc15209f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20b80fe8082e173208b8805dc106401770c0f005dc028c017700a5005dc1044017703c1005dc0f0c017700b7005dc02ec041706e50105c1b640417064b0105c2e9c04170cd10105c0aac0417042d0105c10e40ac90059846b801660a1e00598289801660a2e00598149801660fce00598104801660a16005982d18016608e200598007801660e2e00598337801660c16005981298016607b6005982268016614ce0059832b801660cb200598576801660b9a0059822d8016600b20a168104c06ac041306590104c0f2c041303d30325407c6015a01f18051807c600be01f1809b807c6035601f1842e807c6079601f181e98192a035703cd00d5c0f240c95019582e88065600ae0195801a8203a02e7029500b9c14a402e7052b00b9c349c02e70d7f00b9c002c02e700d100b9c043c02e704ab00b9c235c02e7050f00b9c257402e7051900b9c078c02e7055300b9c145402e7025d00b9c305c02e7041900b9c144c02e7096b00b9c2a5c02e7051100b9c2cd402e70ba500b9c2dbc02e70cb100b9c2c9c02e70b2900b9c297c02e7054d00b9c173402e7005f00b9c103402e7009f00b9c02bc02e700b100b9c227c02e7008b00b9c094c02e70bfd00b9c345402e701c100b9c093c02e7008100b9c0fb402e7005700b9c230402e70a1100b9c04dc02e707e100b9c224c02e706a700b9c1eac02e70d5d00fe404de015601378382804de0fce05a28087c0a54021f02930087c140c021f0501009b40346001600d18294803461afe00d1824e803461a4e00d1814a8034602e600d180ca80346170a00d185dc80346035600d1858c80346165200d185bc80346099200d1826980346099a08388032c14ac00cb05290032c35fc00cb0a610032c1cb400cb05130032c145c00cb051b0032c147c00cb057d0032c095c00cb0d270032c002c00cb0a970032c257400cb05190032c145400cb05510032c35ec00cb0b350032c2e9400cb0b6f0032c0a4c00cb010f0032c16cc00cb087f0032c23cc00cb08890032c221400cb08730032c2b4c00cb01e30032c154c00cb01f10032c019401a3026b0068c1dec01a302090068c152c01a300d50068c082c01a302690068c06fc01a301c70068c027c01a30c610068c028401a300ff0068c04e401a30d6b0068c2bb401a308450068c209401a300d10107c1e04041f05090107c26140ead020b82958082e0a52020b86bf8082e14c2020b83968082e0a26020b828b8082e0a36020b828f8082e0afa020b80878082e0412020b82a58082e0b66020b80328082e04d6020b83bd8082e12ba020b828c8082e0016020b84798082e10fe020b80f18082e0aa6020b84b58082e110a020b81258082e0a2a020b82a88082e1a4e020b812b8082e166a020b85b78082e1932020b86228082e1ada020b81f48082e167a020b866a8082e1966020b84c281d5a0413010f0104c16cc0413052b0104c14a404130d7f0104c29840413072d0104c144c041305170104c01940413026b0104c1dec04130d270104c002c04130a970104c21fc041301f10104c23cc041301e30104c25ac041302570104c2574041305190104c1454041305510104c35ec04130b350104c2e9404130b6f0104c0a54041301970104c330c04130cb10104c2c9c04130d6f0104c027c0413054d0104c071c041300a50104c326404130c450104c2ff4041302530488401960a5200658295801961a4e006586bf8019600160065854b8019614c200658396801960a260065828b80196021e006582d98019610fe006580f88019612ba0065828c8019611e6006580f1801960aa6006584b58019615a60065828d801960a3e006582be80196174a006585b780196052a006584468019600ca020981048082e0a96020b80cb8082e0402020b86b48082e038e020b86af8082e1ab607aa8104c1cb4041305130104c145c041305b30104c23cc04130a9f0104c1484041305310104c21cc041308850104c21fc0413051b0104c147c041307510104c095c04130a970104c2574041305190104c1454041305510104c35ec04130b350104c09e40413091b0104c081c0413054d0104c128c041301b90104c34bc04130c990104c001c041300e70104c0fa404130ccf0104c2534041307810104c26140ead020781418081e0526020780488081e013e020786a88081e015a020784148081e0b0a020783ab8081e1186020782868259a03e3095d00f8c146403e3051500f8c298403e3055100f8c1cb403e3040d00f8c104403e30299046740196021e006582d9801960a4200658295801960a52006586bf8019614c200658396801960a260065828b801960a62006584468019612ba0065828c801960016006584798019610fe006580f1801960aa6006584b58019610e600658442801960a360065828f801960ea2006583a7801960afa0065812b801961a4e0065854b801960a2a006582a8801961af60065859a80196174a006585b780196052a00658567801960b3e006581378019616c2006580f88019603ea006582a580196040e00658032808260946020980dc808261af2020986978082619320209820880826000e020980738082607d20209866780826129a020983c080826130a07568032c1cb400cb05130032c145c00cb088d0032c09b400cb05210032c14c400cb095d0032c146400cb05530032c21fc00cb096b0032c21cc00cb08850032c092c00cb02570032c2a5c00cb05150032c154400cb0d7b0032c2cd400cb054d0032c354c00cb00910032c345400cb0d570032c231400cb00650104c064c0413097d0104c104404130d6306074019612d60065854b801961a2a006581298019612ba00658396801960a26006582a68019601220065828c801960a2a006582a880196166a006582fa80196189a006580df80196081a006581fa80196013e006580508019601620065807f80196135a0065847d80196010e0065804580196130a006586008019602ae00658032808260e92056a8103c25ac040f0a970103c0744040f0d130103c2c9c1aa5) (ReplayFast.packedGroup 4 0x5dc14ac017700d1005dc095c01770529005dc257401770519005dc145401770511005dc05cc01770be5005dc104401770191005dc064c01770a39005dc29c4017701d1005dc071401770295005dc349c01770d7f005dc002c0177010f005dc12ac0177026d005dc2a5c0177096b005dc076c017708d7005dc143c017701e3005dc154c01770513005dc145c0177025d005dc305c01770419005dc2cd401770ba5005dc2dbc01770c0f005dc028c017700ad005dc02c4017700bb00c3c2bec030f088900c3c1dec030f06a900c3c0f8c030f024f00c3c2844030f0d1500c3c2304030f025300c3c1614030f029d00c3c2a0c030f0d790576402ee16de00bb8295802ee174a00bb8294802ee12ba00bb828c802ee0a2a00bb86bf802ee04ba00bb8068802ee11ae00bb860b802ee083200bb812b802ee0a2200bb80b9802ee17ca00bb859a802ee181e00bb8056802ee015600bb8051802ee014a00bb8208802ee032200bb80c9802ee147200bb8538802ee03a200bb82d2802ee039a00bb80e2802ee052a00bb8693802ee001600bb854b802ee12d600bb8087802ee03b600bb8255802ee0a1e00bb80f1802ee0aa600bb8289802ee093a00bb8149802ee0eee00bb80f8802ee0a9a00bb86bc802ee00b200bb812f802ee00c200bb805d8061e0a66018782388061e03d6018780c38082e0c52020b82ff8082e1662020b83078082e03ea020b82468082e0922020b82448082e0d6a))
def a8 : List (Nat × Nat) := [(44,0x155038a12e09604702300fe078037819e0be057027c12008401f00f007003001780b405402000e8064028010), (50,0x1c504f8138058011), (93,0x71419009f042013807c010), (104,0xe2827c12204e), (135,0x1c5072835019e0c1054827c120041), (155,0x5540a080ec06002d015008003a006), (185,0x7141900a004f821009c010), (202,0xe284d808203b01b80bc032007), (213,0x46007002000c805001e007), (248,0x2aa050407c03b01c00c005e02d0100074032014), (259,0x1974ba01c507783901c00cf040012408203c01d80e006002f0100048022004), (260,0x4b823003e01c00c005e02a0100064028007)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17000fc0194003f0419000fc017c003f0b35000fc2dbc003f0ba5000fc027c003f00b1000fc227c003f0b29000fc1274003f095d000fc1464003f0bfd000fc3454003f01c3000fc012c003f0059000fc007c00b7008b002dc0fec00b703f5002dc207c00b70555002dc091c00b7050f002dc16041675005980588016601560059802f8016612ba0059828c80166166a005984fb8016614d20059812380166002200598287801660b0208c48025c093c009704190025c027c009700ab0025c2394009700ad0025c1464009705150025c1444009708cf0025c143c009705550025c2944009706a10025c096c009703ed0025c2304009705450025c259c009705a30025c142c009708050025c11ec0097025902f84007e087a001f81468007e0a52001f80058007e12d6001f86938007e152e001f868a8007e164e001f86bf8007e0a56001f80688007e021e001f80f18007e1962001f800b8007e00ca001f820c8007e00be001f859a8007e16de001f85d28007e013e001f80588007e113e001f85308007e04ae001f814a8007e0526001f80bd8007e02ee001f854a8007e12c6001f81228007e03de001f83108007e04ea001f80258007e0da6001f800f80166048e00598314801660d7e005982738016614c6005980fd80166170e005980ef812aa003f0469000fc1064003f005f000fc027c003f00ab000fc2394003f00ad000fc207c003f0c91000fc0fac003f044d000fc1174003f055b000fc15b4003f001f002cc016c10b9004b80558012e014a004b80088012e139e08ee800bc14a4002f0d7f000bc002c002f052b000bc349c002f00d1000bc043c002f01e3000bc25ac002f0a97000bc1274002f025d000bc095c002f095d000bc1464002f0515000bc1444002f0b35000bc2e94002f0b6f000bc0a54002f08d7000bc143c002f0c17000bc144c002f0419000bc154c002f00bb000bc005c009707db0025c2f94009701710025c225400970caf0025c1b54009702990025c32c400970b270025c2a54009701c30025c297c0097040d0025c027c0097054d0025c02bc009700b10025c017c0097008b0025c094c00970d150025c093c009701770025c0204009709630025c096c009701ef0025c301c00970a270025c078403f9001780688005e11ae001782878005e0a52001782958005e12ba0017828c8005e1afe001780058005e1a4e001780878005e03c6001782a98005e0a2a0017812e8005e182e0017820c8005e0a26001784b58005e152e0017812b8005e0a220017859a8005e174a001785b78005e04a2001782088005e002e004b81fe8012e0812004b81268012e07d2004b851c8012e14e2004b82538012e1836004b86588012e0a9a004b86078012e00be004b840f8012e0162004b81238012e0116004b8129818ba002f004b000bc02ec002f026b000bc0344002f08d7000bc143c002f0529000bc14ac002f095d000bc1464002f0d7f000bc002c002f0d27000bc043c002f01e3000bc154c002f0513000bc1454002f025d000bc305c002f0a97000bc2cd4002f0ba5000bc2dbc002f0059000bc0714002f01d1000bc005c00c70a9f0031c2bcc00c70d790031c2a2c00c705cd0031c153400c7028d04fe4016608220059846b801660a1e005984ae801660a32005982a9801660a2a0059860b801660832005982898016612d60059854b80166166a005981498016619620059859380166165200598607801660a9a005982e68016614be005980578016601620059802f8016613fa005980ca8016601160059844f8016608d20059821e8016604a60059868a80166049e0059840080166176e00598326801660c9600598215801660782005982b181a52002f004b000bc14ac002f0411000bc02ec002f0169000bc13fc002f00d1000bc235c002f050f000bc14a4002f095d000bc1464002f0d7f000bc002c002f0d27000bc043c002f01e3000bc154c002f0515000bc0974002f0c17000bc2a5c002f0257000bc1444002f0b35000bc2e94002f0b6f000bc0a4c002f01c5000bc065c002f01d1000bc29c4002f0c61000bc0164002f02c1000bc0b0c002f02af000bc049c002f0cd5000bc005c00c70a0d0031c032c174d005982088016611ae005982878016612ba0059828c801660aa600598289801660a2e0059828d8016608320059828a801660a220059859a801660526005980698016619aa005982e380166014a0059805580166015a0059809c80166029a005984ed801660a7600598158801660566005982d9801660f220059857d80166024e005980748016600b2006384268018e00c608268069c235c01a7050f0069c144c01a705170069c146c01a7051f0069c15f401a7076d0069c0b1401a702b50069c26fc01a700170069c034c16e5004b82958012e0822004b805d8012e09fe004b82948012e12ba004b828c8012e0a2a004b86bf8012e04ba004b80688012e11ae004b860b8012e0832004b80058012e1a4e004b80878012e03c6004b84b58012e152e004b812b8012e0a22004b859a8012e174a004b85b78012e009601318051804c6013e0131866a804c6196201318659804c6032e01318538804c6056a013184ed80b0a017700d1005dc235c0177050f005dc14a40177052b005dc257401770519005dc35fc0177000b005dc349c0177010f005dc078c01770553005dc144c01770517005dc146c0177051f005dc15f401770515005dc097401770c17005dc25ac01770a97005dc095c01770511005dc2cd401770ba5005dc2dbc01770295005dc0a4c017701db005dc05cc01770193005dc064401770197005dc2f9401770a39005dc1044017700bb0098c3354026300910098c02540263087d0098c32cc0263016d0098c0b14026302ad0098c0b0c026302a70098c0b1c02630a1f0098c2f84026300b50098c02dc026300d90098c039c026305cf0098c06840263013100f5c211403d70797048f406860d5201a1843780686049e01a182858068603420c1080c3c028c030f013900c3c1abc0cb9) (ReplayFast.packedGroup 4 0x1f828c8007e166a001f85b78007e052a001f802f8007e003e004b81fb8012e07fe004b82008012e081a004b82098012e0aaa004b82878012e119e004b864c8012e164a004b80e38012e15be004b80258018e04a60063868a8018e02f6006380bb8018e152a006384b18018e03de0063802c8018e00d6006380468018e02ba006380448018e051a006383108018e04ea0063802d8018e0c8e006384628018e112e0063855f8018e1372006384c38018e06e6006381ba8018e06e2006383c580d8a00b70247002dc004400b70581046240166083200598355801660cde0059846280166048e05808025c233c009703ff0025c017c00970b270025c25ac00970b370025c16dc00970b3b0025c0234009704870025c19bc009702470025c238c00970b8b0025c2b540097016f05a44007e002e001f80328007e00be001f82948007e0016001f86938007e1652001f85938007e1afe001f82958007e01a2001f80878007e03c6001f854b8007e12d6001f86588007e0832001f84ae8007e0a32001f828a8007e0a22001f859a8007e174a001f85b78007e013e001f80588007e003e004b81298012e166e004b80458012e1a82004b81fd8012e07ea004b80c68012e103e004b82aa8012e048e004b82878012e11c6004b84678012e1676004b82618012e0d86004b80b782b52003f0d27000fc002c003f0529000fc2c9c003f0d7f000fc14ac003f00d1000fc043c003f01e3000fc2a5c003f096b000fc32c4003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f86938007e1652001f85938007e1afe001f82958007e01a2001f80878007e03c6001f854b8007e12d6001f86588007e002e001f80328007e0832001f812b8007e12ba) (ReplayFast.packedGroup 0 0x1f82948007e0016))))
def a9 : List (Nat × Nat) := [(11,0x1c504f821009c010), (15,0xe2828013e08402700ec05e018), (44,0x17402580c104d026408203001680a8048011), (45,0x174018209a04c80b402200d), (195,0xa082000e206e028012408a0380180080032014)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb35001fc2e94007f0b6f001fc0a4c007f007d001fc00e4007f003f005dc012c0177074d005dc03dc0177012f005dc16cc0177054b005dc20ec0177065d005dc0214017700c303bd401f60a56007d8294801f619aa007d828d801f60a3e007d859a801f6174a007d8486801f60f32007d8177801f6110a007d8439801f6010a007d83ab801f60f02007d83bd801f611fa007d806d801f602ce007d807b801f60cce007d850781992007f0cd5001fc0a44007f051b001fc147c007f0011001fc1064007f0b35001fc0a4c007f0039001fc012c007f0049001fc0284007f012f001fc027c007f0845001fc1004007f0413001fc0a04007f08ef001fc09d4192d0039806e800e601ae0039806f800e60f0e077a8013c095c004f05290013c007c004f097d0013c143c004f05130013c145c004f0d7f0013c002c004f052b0013c349c004f00d10013c043c004f01e30013c2574004f05190013c154c004f02950013c0744004f0adf0013c1454004f05110013c2354004f01970013c064c004f01c50013c005c004f00650013c1064004f0a970013c2cd4004f0ba50013c2dbc004f097b0013c2fac004f07d70013c05b4004f00df0013c0214004f0027001cc153400730d79001cc232c00730127001cc00e4007f0a85001fc2fec007f0be7001fc259c007f0427001fc1e34007f0cb5001fc2a9c007f077b001fc04cc0b9100398035800e600fa0039865a800e60b0a003985fd8259a004f0beb0013c25f4004f050f0013c144c004f05170013c2574004f05190013c1454004f05110013c2354004f00110013c0744004f01c50013c1064004f0b350013c1714004f005f0013c2cdc004f03e50013c00fc004f09670013c2fa4004f03eb0013c0fb4004f04430013c111c004f04490013c1e3c004f0a850013c207c004f0cc10013c1dec004f00fd0013c01f4004f04130013c1d24004f04f90013c0a0c1455001f82958007e002e001f80328007e0832001f82948007e1afe001f80058007e1a4e001f80688007e021e001f80f18007e12d6001f854b8007e04ae001f84ae8007e0a32001f859a8007e174a001f85b78007e052a001f86588007e164e001f85948007e003e002782a98009e0e4a0027852e8009e0e6a002782878009e0a2e002782a68009e081a002784678009e19320027804f8009e164a002780e38009e0142002780558009e015e002780588009e01fe0027809c8009e15be002780318009e0176002784bc8009e0fa2002786008009e1696002785858009e12ee0027806f8009e0072002783288009e004e00c781ed8269200730529001cc14ac00730b6f001cc35fc00730017001cc01940073000b001cc349c00730b29001cc257400730519001cc03440073010f001cc078c0073001f001cc1cd400730553001cc143c00730b27001cc1c940073054d001cc233c00730419001cc2cd400730ba5001cc2a5c0073096b001cc32c40073040d001cc027c00730517001cc0284007300ab001cc0a5400730257001cc3264007301c7001cc2b7c00730063001cc02ec00730247001cc005400730011001cc016c007308e3001cc1f34007308c5001cc355c007301f3001cc359c03f90027806f8009e1afe0027812e8009e04ae002782948009e0a560027859a8009e174a002785b78009e0526002783288009e0c8a002783498009e0072002780138031e0cee00c783a48031e018e01318062804c60c7e0131832e804c60f3e013180b282002017700af005dc028401770b35005dc02ec0263013100aec168c02bb0a7500aec203c02bb03cf00aec0f2c0ca5013181dc804c60e0a01318285804c6118a013180b7804c602ee06c28069c02c401a700a10069c023401a706450069c0f2401a705a30069c0f6c134900bb8008802ee001a00bb802d802ee118a00bb80c1814ca011b00a10046c1944011b000d05da4007e0a52001f80058007e1a4e001f85948007e164e001f86bf8007e0a56001f80688007e021e001f80f18007e152e001f84b58007e1962001f800b8007e00ca001f820c8007e04ae001f84ae8007e166a001f85d28007e16de001f814a8007e003e008d82a6802360e52008d8289802360e4e008d828780236081a008d8467802361932008d804f80236164a008d80e3802360142008d805580236015a008d8057802360272008d80b58023615be008d803180236011a00bb8137802ee16a200bb805d8034e0eae00d382998034e13b200d383288034e118a00d380c18016a01770729005dc146c0177051f005dc2d1c01770b4b005dc149c01770889005dc02ec01a701270069c04ac01a70129050b402ee0e5200bb828d802ee0a3e00bb82c2802ee0b0600bb8461802ee154e00bb8286802ee12ce00bb81f3802ee0ea200bb8166802ee13d60b4e8046c14a4011b0b6f0046c14ac011b0b350046c349c011b000b0046c35fc011b00d10046c043c011b00170046c0194011b04190046c2c9c011b07290046c2e94011b01e30046c2a5c011b096b0046c32c4011b0b290046c2574011b054d0046c1c9c011b040d0046c027c011b00a10046c02ac011b02950046c2b7c011b00630046c05ac011b01390046c02bc011b00ad0046c2c94011b051b0046c147c011b05130046c143c011b00890046c2d1c011b0b4b0046c149c011b08890046c2c2c011b0acf0046c0a0c011b05850046c160c011b08c30046c2a9c011b050d0046c259c011b03e70046c1d44011b02cb0046c0b34011b09eb0046c037c169d0089829580226002e008980328022608320089829480226166a008985b780226174a0089820680226013e00898056802260142008980058022612d600898693802261afe0089806880226021e0089854b80226052a008981498022615ae008983ab80226050600568031c0a5400c702930031c0f0400c703c30031c221400c707a30031c191400c705b30031c1e6400c7074d0031c037c00c7010b0031c1e1c00c70cc302924015e17e6005783de8015e0cfa005780308015e00ae05a28025c27fc13b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x10f000fc078c003f096b000fc2a5c003f0257000fc2574003f0519000fc1454003f0511000fc2cd4003f0ba5000fc2dbc003f0295000fc0a4c003f001f0013c0714004f01930013c065c004f05a50013c0744004f097d0013c2354004f0adf0013c143c004f00110013c144c004f05530013c145c004f051b0013c147c004f0027001fc00fc00fb007d005dc00e40177004b005dc0124017700a1005dc01a40177012f005dc213c017700bb0063c027c018f0cb30063c05b4018f02f10063c2114018f0aed0063c1d34018f091f0063c0434018f05b30063c1e140ef500bb8289802ee002200bb820c802ee12ba00bb828c802ee166a00bb81ff802ee080200bb8206802ee0d5600bb8324802ee0aaa00bb812f802ee00be00bb8129802ee14ce00bb82a6802ee08e200bb824482cc200fb0017003ec019400fb0529003ec007c00fb0193003ec065c00fb0257003ec14ac00fb095d003ec146400fb0515003ec144400fb08d5003ec35fc00fb0d27003ec0a5400fb000b003ec034400fb010f003ec074400fb0adf003ec078c00fb097d003ec143c00fb0553003ec144c00fb0517003ec009c00fb003f003ec146c00fb051f003ec15f400fb076d003ec071400fb096b003ec2a5c00fb0a45003ec1f8c00fb02ef003ec05b400fb0a9f003ec28b400fb0085003ec167c05c9003f801f801f6024e007d8095801f602520a16801fc14ac007f0529001fc3354007f051b001fc147c007f057d001fc0044007f) (ReplayFast.packedGroup 1 0xfc14ac003f0017000fc0194003f0419000fc14a4003f0d7f000fc002c003f0d27000fc0344003f))))
def a10 : List (Nat × Nat) := [(15,0x1c504f821009c018), (28,0xcba1c507001c40a2011), (37,0x1550220050022810405e02d010007402200c), (43,0xaa812e08801b808a04101f00dc06002f016808002200e), (49,0x65d0e284b02200f0072035019e0c105002100780300168080022005), (68,0xaa81c5068027c10804e01f00dc05e004), (70,0x2aa050416c05002080ec06e030016808002200e), (105,0x2aa05041740b6028010407c03b01b80c806002d0100044018004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef8077803f6049e00fd801b803f61a2a00fd8079803f6153e00fd86bc803f6145a00fd848182e1a01e7050f0079c144c01e705170079c15f401e7076d0079c0a4c01e704290079c14ac01e704110079c14a401e70b350079c2e9401e700f3007ec04fc01fb0cc9007ec246401fb0b7b007ec1dec01fb00cb007ec317c01fb0d6b018a403ce0b5e00f3818b803ce0a4e00f383f1803ce01d200f3806f803ce13de08cc8077c106401df0c0f0077c05ac01df014d0077c04e401df00af0077c02ac01df00a30077c145c01df05af0077c15f401df076d0077c104401df02930077c03bc01e7054d0079c35e401e700cf0079c119c01e7013f0079c050401e703170079c149c01e707e30079c247c01e700df04224033e052600cf86648033e123200cf803f8033e16f600cf81fd8033e0ef600cf806781dc201df00af0077c0a4c01df04290077c171401df0a050077c27f401df08010077c0a3401df04370077c0a2401df013f0077c233401df05f70293403b6164e00ed85fe803b60a9a00ed8129803b600be00ed81fa8022a01b700b9006dc007c01b70251006dc002c01b7096b006dc14a401b7052b006dc349c01b70d7f006dc034401b7010f006dc2a5c01b70295006dc065c01b70b61006dc18d401b700bb006dc2ca401b701c7006dc344c01b704b7006dc359401b706b5006dc07740c39006b813a801ae0822006b820c801ae12d6006b854b801ae04ae006b859a801ae0526006b828f801ae0a36006b828b801ae0a26006b8392801ae0a1e006b8622801ae12fe006b8462801ae04d2006b80dc801ae0376006b80e0801ae181e006b8394801ae10ca006b8393801ae0146006b8055801ae0162006b81fa801ae0116006b8129801ae1a2a006b831c801ae0b42006b8127801ae049a006b8123801ae0d52006b8648801ae019e0778801fc09d4007f00b9001fc14b4007f074d001fc0a4c007f0429001fc0384007f0001001fc007c007f052b001fc005c007f0065001fc1064007f0529001fc35fc007f000b001fc349c007f00d1001fc043c007f01e3001fc25ac007f095d001fc1464007f0515001fc1444007f0b35001fc2e94007f0b6f001fc15f4007f0753001fc2914007f076d001fc152c007f08c1001fc037c007f006b001fc00fc01b70c0f006dc028401b700a3006dc03fc01b700db033a40386001600e184b5803860a5200e18295803861a4e00e186bf8038601a200e1808780386152e00e1814a8038602d201da806dc15f401b7076d006dc14b401b7074d006dc1d4401b70781006dc10d401b700f3006dc26fc01b7071d006dc342c01b70431006dc151c01b702fb006dc18cc01b70967006dc2d440ef900c780038031e1a6e00c783198031e086a00c7821881c7200d7000b0035c25ac00d70d270035c14ac00d705290035c335400d70cb304df400fe0afa003f83b6800fe151e003f8296800fe0e9a003f82d9800fe0526003f8214800fe152e003f812b800fe166a003f8073800fe01c2003f838e800fe17b2003f8076800fe086e003f8297800fe0ef6003f8254800fe0a2e003f8289800fe0e4a003f8287800fe188a003f8697800fe0376003f8394800fe13fa07268000c14ac0003001f0000c1044000300170000c0194000304190000c002c0003096b0000c14a400030d270000c35fc000300d10000c043c00030a970000c2cd400030ba50000c2dbc000302950000c0044000303e90000c00fc00030c0f0000c2e9c000307c10000c028c000302750000c094c000304390000c34540003024f0000c1fa4000302730000c000400d705170035c146c00d7051f0035c02e400d700bb0035c01ac018f09c30296402ee16c204f0805cc14a40173052b005cc349c01730d7f005cc002c017300d1005cc043c01730a61005cc2cd401730b6f005cc0a5401730d71005cc2b7c01730bbb005cc12a4017304ed005cc02e417a50001800b80006003e000181f4800060a5600018208800060a520001859a8000616de000185d28000600ca0001820c80006007e00018607800060146000180058000612d60001869380006152e000183e08000604a60001868a80006049e0001832580006000200bb83ce802ee015600bb8542802ee07ca00bb8050802ee002200bb86bf802ee01a200bb8087802ee03c600bb8149802ee0a2600bb8392802ee0a1e00bb8461802ee0a1a00bb84b3802ee009600bb8285802ee04de00bb80bf802ee011207268035c1d3400d705b30035c007c00d700170035c019400d7000b0035c2b4c004d003f800f800fe002e003f8032800fe0a52003f86bf800fe0016003f8295800fe1a4e003f8068800fe021e003f80f1800fe12d6003f854b800fe052a003f8658800fe02da003f80cb800fe03a2003f856f800fe004e003f828b800fe0e4a003f800b800fe00ca003f800f800fe02da003f8294800fe1afe003f8005800fe0a56003f8693800fe01a2003f8087800fe03c6003f854b800fe12d6003f8658800fe032e003f814a800fe03a2003f856f800fe004e003f828b800fe0a26003f82d2800fe1966003f866a800fe04d2003f820c800fe14c2003f824e800fe166a003f85d2800fe16de003f8048800fe012a003f8394800fe1242003f8393800fe007e006b8543801ae04a6006b8533801ae036e006b80d2801ae090a006b8549801ae145e006b837f801ae09ae0b86801fc143c007f0011001fc1064007f0293001fc0124007f006b001fc2a14007f08c3001fc1434007f003f005dc2914017703b5005dc0b4c01770a15005dc259c0095003f8099800fe0092003f8287800fe04aa003f8149800fe007e00bb803e802ee13b200bb868e802ee00ee00bb8003802ee0cb600bb808681de200fb00dd003ec035c0ef1003f83a6800fe0022003f82be800fe168e003f82a5800fe01be004a8013c1d34004f05b30013c14a4004f052b0013c2cd4004f0b6f0013c146c004f051f0013c15f4004f0a450013c152c004f00390013c3274004f077b0013c276c004f00ef0013c0434193d) (ReplayFast.packedGroup 4 0x358055800d6014600358050800d60386003580e0800d60372003580df800d6031e00358693800d61afe00358530800d6001600358068800d6021e003580f1800d6000200358035800d604ea0035806d800d6007e0035805c800d6052600358214800d601c200358128800d612d60035854b800d6093a003584ae800d6052a003581f1800d6049e0035801b800d6006a0133868a804ce04a601338077804ce1aae01338079804ce0a1e01338098804ce050601338099805760e4a015d852e805760a2e015d82a680576010e015d84d28057600c6015d847d8057608d2015d821b815aa026700fd0099c1ca4026700630099c16140267098b0099c006c02670061032b404c603f2013182cf804c60956013183d0804c6092a0874807ec017c01fb03f50045403ce0a3200f38289803ce0aa600f382a6803ce00be00f381fa8022a01df05290077c14ac01df095d0077c146401df08c50077c143c01df00f302a9403b60a5200ed8295803b616de00ed85d2803b61a4e00ed86bf803b614c200ed8005803b601a200ed8087803b603c600ed800b803b600ca00ed800f803b6000200ed8035803b604ea00ed806d803b6007e00ed805c803b601c200ed820c803b612d600ed854b803b604ae00ed84ae803b60a3200ed859a803b619f600ed8622803b60a1e00ed8289803b60aa600ed843e803b60aaa00ed8607803b6014200ed8051803b6016200ed807f803b6027200ed80a6803b602d600ed8076803be03a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3585d2800d6002e00358032800d608320035800f800d60a520035859a800d601da00358134800d6181e003580b5800d6029a0035809c800d601fe00358058800d6015a) (ReplayFast.packedGroup 0 0x3585b7800d60a56))))
def a11 : List (Nat × Nat) := [(0,0x1c504f821009c01d), (19,0xed465d0e283c01c004e0168074032011), (26,0xe282d813e08402e813806e017), (31,0x35787141c009f04201e00ba04e), (53,0x35707141a80cf06082b815809f04202000ba04101800b4038019), (62,0x6ae0e281c40a2011), (92,0x38a0f906e027c10804e), (93,0x1c80e106f03701b00d40678314182084), (99,0x702357858023008003081740b00540248080032011), (103,0x65d0e285f82f013609604601fc0f007002d810007903b017407c03c01c00dc06002d010006402c011), (109,0x38a0e106e027c10804e), (112,0x1c5078827c10804e), (118,0x71417c0b604f82100ba04e), (119,0x1abc38a17e0bc05c02c011808803f81f00f007002b813807902e815809c03e01b8070032011), (121,0xcbc5f909d02e815c03e01e00dc05a01a), (126,0x13a05d00f807803b01b80bc05a01a), (152,0x3b81c80de06e035019e0c606282f01700b005602a414009d048023810804e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8003800fe01d6003f82ee81c220077028b001dc144c00770517001dc146c0077051f001dc0a4c0077084f001dc211400770aed001dc04240077065d001dc0404143500358070800d6000200358295800d6003e00358208800d6002e00358032800d6083200358294800d61afe00358005800d61a4e00358068800d6021e003580f1800d614c20035812b800d612ba0035828c800d6166a003585d2800d616de0035813a800d6017200358035800d601b60035801f800d6006a003b80dd800ee1652003b867d800ee188a003b80e8800ee0a1e003b8579800ee0a26003b82a9800ee0a2e003b801d8033e11ba00cf84db8033e19aa00cf80938033e007200cf86078033e141a00cf809c8033e0cb600cf832e8033e021200cf80808286a007700cf001dc14a400770d7f001dc002c0077052b001dc349c007700d1001dc043c007701e3001dc257400770519001dc095c00770001001dc00d4007701bb001dc31140077050f001dc154c0077001f001dc005c00770065001dc10640077096b001dc2a5c00770b35001dc2e9400770b6f001dc0a5400770293001dc2b5c0077026f001dc00ec01db0c0f0076c028401db0b510076c1df401db06550076c191401db03c303ab400ee1a4e003b8005800ee04ae003b8294800ee0002003b801a800ee0376003b8622800ee0a1e003b8289800ee0a2e003b86bf800ee0a56003b8068800ee021e003b80f1800ee12ba003b828c800ee0aa6003b8594800ee03a2003b8579800ee14c2003b867d800ee16de003b85d2800ee002e003b8032800ee003e003b8035800ee04ea003b806d800ee007e003b82be800ee0eda003b8149800ee0852003b8070800ee166a003b866a800ee02da003b83f1800ee062e003b83a6800ee01d2003b82d9800ee110a003b8444800ee0eae003b8576800ee17fe003b8683800ee007600ed807b803b6018e077a8067c349c019f000b0067c095c019f05290067c0004019f00350067c06ec019f0c450067c143c019f05130067c145c019f0d7f0067c14ac019f00d10067c043c019f01e30067c2574019f05190067c154c019f0b290067c0744019f0af30067c2984019f0cfb0067c2dbc019f0ba50067c005c019f00650067c007c019f006b0067c09d4019f00db0067c00fc019f057d0067c1db4019f00e10067c1274019f0b350067c033c01db0cd50076c05b401db07e30076c237401db074d0076c342401db00390076c16cc01db077b0076c001c01db08f704fd4033e050600cf828b8033e0ba200cf82088033e083200cf812b8033e12ba00cf828c8033e0a2a00cf82888033e166a00cf81498033e181e00cf80508033e014600cf80558033e015a00cf80588033e0b0a00cf84608033e181200cf803f8033e011600cf8067803b60eae00ed81e0803b6078600ed81e2803b6110a00ed8322803b60c9e00ed807a81e1a019f02830067c195c019f067d0067c097c019f025b0067c2704019f09b103b14022e12ce008b83f98022e01d2076e803fc106400ff054d003fc017c00ff089f003fc239400ff07bd003fc259c0ead00358294800d60a56003585b7800d6174a00358693800d61afe00358530800d6001600358068800d6021e003580f1800d6002e00358032800d6003e00358000800d600d60035813a800d601b60035801f800d601c200358208800d604a20035820c800d612d60035854b800d6093a003584ae800d60a320035859a800d6052a00358149800d601da00358134800d6031e003580dc800d60382003580e1800d6181e00358050800d6015600358058800d60272003580b5800d6006a007f839a801fe0e4e007f82aa801fe0a2e007f82a6801fe0a1e007f8031801fe00be007f8462801fe113e007f801b801fe0262007f8141801fe1a9e007f8103801fe1a12007f8426801fe0072007f857881dea006f096b001bc2a5c006f0d57001bc021c1a29003585b7800d60a56003585d2800d6002e00358032800d608320035800f800d60a520035859a800d601da00358134800d6181e003580b5800d6029a0035809c800d601fe00358051800d60142003580e1800d60382003580dc800d6037e003580c7800d61a4e003586bf800d614c200358005800d601a200358087800d603c600358000800d600d60035813a800d601b60035801f800d6017200358070800d604a2003584b5800d6152e0035824e800d604ae0035814a800d6006a0037801b801fe1a2a007f803f8022e0506008b80438022e0262008b80fc8022e0b3e008b80778022e0956008b81388022e146e0c068043c12f4010f047d035a401fe0822007f820c801fe181e007f8051801fe0f3a007f80b5801fe029a007f809c801fe0162007f8057801fe015a007f8055801fe00fe0087828b8021e0e52008784508021e12720087821b8021e0e4a001b820c8006e0b0a001b80ca8006e01fa001b800d81d6200ff057d003fc1db400ff00cf003fc119c00ff013f003fc050400ff0527003fc1f8c00ff091f003fc00e40cb50037801a800de16de00378295800de174a0037800b800de00ca0037820c800de003e00378294800de166a00378076800de04d200378607800de02d6003780a6800de027200378058800de015e00378055800de0146003780e1800de0382003780dc800de037e003780c7800de1a4e003786bf800de14c200378005800de01a200378087800de03c600378000800de00d60037813a800de01b60037801f800de0afa003783b6800de01c200378208800de12d60037854b800de093a003784ae800de052a00378129800de01e600378287800de118a003780c2800de1aae0037854a800de026200378138800de05060037801b801fe01fa007f8394801fe019e007f8233801fe027e007f80a0801fe0a4e007f83f1801fe123e007f801c8196a006f0283001bc0a4c006f0725001bc2974006f0517001bc1534006f0087001bc022c006f0081001bc01fc006f0d4f001bc11a4006f0465001bc10dc006f0459001bc00e4006f084f001bc2bc41981) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1b82538006e152e001b80c88006e1836001b85b78006e0a56001b85d28006e002e001b80328006e0832001b859a8006e181e001b80588006e015e001b80568006e0146001b80508006e0002001b82088006e1afe001b80688006e021e001b80f18006e12d6001b812b8006e12ba001b828c8006e052a001b81498006e04d6001b805b8006e000e001b82558006e0ed6001b832a8006e0b3e001b84b38006e0506001b82868006e0b0a001b84618006e0a1e001b82898006e0aaa001b82a68006e01e6001b800d8033e087a09fc805cc2dbc0173052b005cc2e9401730017005cc019401730419005cc007c01730529005cc2cd401730c0f005cc04e4017300ad005cc02ac017300a3005cc0284017300e1005cc000401730411005cc35fc0173000b005cc349c017300d1005cc043c017301e3005cc29840173095d005cc146401730515005cc144401730293005cc2314017309b7005cc143c0173084f005cc144c01730517005cc01ac0173003b005cc01c40173077b005cc001c0173076b005cc259c01730547005cc230401730585005cc0bd40173093f0576401c60f1a007183c7801c612ce007184608151a00770b35001dc104400770419001dc303c007700a1001dc02ac0077006b001dc04e40077003f001d401ae002a006b842b801ae021a006b8506801ae00e2060a801dc0a2c00770513001dc145c00770419001dc0a4c0077003b0035c1dec00d701bf0035c343417a9003f80a6800fe0146) (ReplayFast.packedGroup 1 0x6e0a52001b86938006e0016001b800f8006e04a2001b805c8006e155e001b80dd8006e006e))))
def a12 : List (Nat × Nat) := [(13,0x5550e2827c108050027012407c02f), (26,0x1c504f82100ba04e), (27,0xd4067831c1820b604f8274130084), (29,0x2fc87141e00e4067830415c0ac04f82000f2071028010407c03001780b4032011), (31,0xa082000f20710248080032011), (53,0x25811004001c40a004d02080f807003001780b4040011), (56,0x6b12e9155413801c), (63,0x65e31a95f827412e09602e80dc04101f00bc05a011), (67,0x6382d8130097), (69,0x16a0afc55508c038013807901c0080038019), (92,0x5550e2827c138084028013807c02f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd001dc139400770a93001dc1364007704d5001dc17bc00770259001dc1ec400770533001dc262c00770183001dc11fc14a500358294800d616de00358295800d6166a00358693800d60016003586bf800d601a200358087800d6002e00358032800d60832003580f1800d6003600358392800d60a2e00358000800d604ae003584ae800d60a32003582a9800d60a1e003584bf800d6174a0035800f800d6188a00358134800d6181e00358055800d601c200358050800d600c6003580dd800d60e6a00358128800d6118a0035801b800d60372003582a6800d60386003580e0800d612d60035854b800d6093a0035814a800d6011a00358137800d615ae003580fe800d609ca00358549800d609b20035826a800d6144e003582f7800d604860035824a800d604b200358329800d60f6200358123800d60a66003580c1818ba003700e1000dc007c0037052b000dc005c00370065000dc106400370529000dc35fc0037000b000dc349c003700d1000dc043c003701e3000dc2a5c00370a61000dc2cd400370ba5000dc2dbc0037001b001ac00d400770c0f001dc0284007700ab001dc00ec00d704a70035c064400d70c1b0035c01ac00ff0757003fc01fc0113026f0044c2d440113077d032a401fe002e007f800d801fe0a52007f85b7801fe0a56007f859a801fe1a4e007f86bf801fe14c2007f8005801fe01a2007f8087801fe03c6007f8032801fe0832007f8070801fe174a007f800f801fe006a007f8607801fe0142007f8055801fe0076007f80c8801fe094e007f854b801fe1836007f8035801fe0eae007f8557801fe0376007f8056801fe12d6007f84ae801fe052a007f8044801fe15ae007f8393801fe0506007f82a6801fe00be06568035c239400d700630432400ee16de003b8295800ee174a003b800b800ee00ca003b820c800ee003e003b8294800ee166a003b801a800ee181e003b809c800ee0162003b8056800ee0156003b8050800ee12ba003b828c800ee0a2a003b8288800ee0036003b85f1800ee1182003b8070800ee0002003b86bf800ee0016003b8693800ee01a2003b8087800ee03c6003b84b5800ee152e003b8530800ee052a003b8462800ee0a8e003b8287800ee0a26003b805c800ee0b66003b83cc800ee00fe003b83a6800ee00d6003b854f800ee128e003b856b800ee0a5a003b8137800ea01730001005cc23140173050f005cc144c01730517005cc2dbc0173052b005cc2e9401730017005cc019401730419005cc007c01730529005cc2cd401730035005cc303c017300ab005cc02840173001b005cc03840173000b005cc349c01730293005cc221401730757005cc018401730bff005cc1dec017309fb005cc20d40173026f005cc0c5401730089005cc065c18990061800a801860ee600618066801860ca6006183058018600c2077c803fc145c00ff095d003fc2cd400ff0293003fc16cc00ff0791003fc1e6400ff0127003fc213400ff007f005cc086401730b27005cc1d5c01730197005cc0f04017303c3005cc00e40c89006b8462801ae0a1e006b8289801ae0a2e006b828d801ae0a3e006b818c801ae0a4e006b83a6801ae0b66006b8442801ae1112006b83ab801ae105e006b8683801ae106a077a801ac006c006b00350035c038400d700010035c007c00d700170035c019400d705290035c35fc00d7000b0035c14ac00d70d270035c034400d7010f0035c078c00d7096b0035c2a5c00d70a610035c095c00d70b350035c2e9400d70b6f0035c09a400d70cd50035c32c400d70cb30035c05b400d70cfb0035c311400d703190035c065c00d703170035c1d3400d7050f0035c037c00d705b30035c144c00d705170035c146c00d708850035c222400d7051f0035c1d5c00d7082f0035c2ffc00d70d070035c03dc00d7077b0035c039c0ce5001b80008006e0016001b84b58006e01a2001b82958006e0a52001b86bf8006e14c2001b86938006e0036006b8134801ae19aa006b8659801ae19f608dc800dc038400370001000dc005c00370d27000dc002c00370a97000dc14a40037052b000dc257400370519000dc145400370511000dc006c00d700af0035c129c00d70aaf0035c064400d70c1b0035c06ec00d500af8462802be136e00af8038802be0a1e00af806e802be01ae00af83bd802be0a2e05128035c006c00d7026f0035c2dbc00d7052b0035c2e9400d700170035c019400d704190035c007c00d705290035c2cd400d70c0f0035c02b400d700a30035c028400d700e10035c000400d704110035c094400d70d7f0035c002c00d70d270035c034400d7010f0035c078c00d7096b0035c2a5c00d702570035c2abc00d701910035c00dc00d701c30035c07f400d701f90035c139400d702830035c2a4c00d705850035c136400d704d50035c289c00d702430035c1dac00d708030035c259c00d700af02864006e16de001b82958006e174a001b800b8006e00ca001b820c8006e003e001b82948006e166a001b86078006e01fe001b80558006e0142001b801a8006e01c2001b80008006e0822001b86bf8006e0016001b86938006e01a2001b80878006e03c6001b84b58006e152e001b85308006e04ae001b814a8006e0172001b82538006e155e001b80c88006e1836001b86858006e0376001b80e38006e0036006b806d801ae04da006b8035803b6095600ed8630803b6180600ed84dd803b6136a00ed8074819ca01b70b35006dc106401b70c0f006dc028401b70b51006dc04e401b700ad006dc1de401b700cf006dc02bc01b7050d006dc259c01b70427006dc1e3401b70cb9006dc1d4401b70aa7006dc1dec01b7090d006dc2d3c01b70517006dc219401b7081503934033e0ef200cf821f8033e0e2200cf841781612015f04190057c2cd4015f0c0f0057c02c4015f00af0067c02ac019f00a10067c2574019f05190067c230c019f050f0067c144c019f05550067c145c019f054d0067c03cc019f00630067c0654019f09fd0067c10f40eb1) (ReplayFast.packedGroup 3 0x358128800d617c60035801a800ee0076006b8069801ae048e006b8006801ae0056006b8299801ae1316006b80c18294a00770035001dc2f8c00770529001dc2dbc0077052b001dc2cd400770d27001dc002c00770d7f001dc03440077010f001dc005c00770065001dc1064007701e3001dc006c00770725001dc145c00770001001dc095c0077095d001dc146400770553001dc143c0077097f001dc2e940077001f001dc311400770269001dc303c007700ab001dc0384007700a1001dc018c007700a3001dc06ec00770735001dc0944007708c5001dc00dc007701b9001dc1534007701c3001dc070400770411001dc25ac00770a97001dc127400770295001dc09bc0077002d001dc2b5c0077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x35800b800d600ca0035820c800d603c60035800d800d60e4a0035828b800d600020035812b800d612ba0035828c800d60aa600358287800d612fe003585d2800d6003e00358622800d604d200358607800d6015600358070800d6014200358031800d60146003580dd800d60e6a003580dc800d60a9a0035852e800d6038200358462800d60822) (ReplayFast.packedGroup 1 0xd60a52003585b7800d60a560035859a800d61a4e00358005800d61afe00358068800d6021e))))
def a13 : List (Nat × Nat) := [(13,0x1c504f821009c02f), (26,0x5540e2827c10804e), (48,0x2aa04b022004d02280c005e02d010006402200e), (87,0x2e9155438a0f004e0144038011), (103,0x38a12e07f03c009804801f00c005e023)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3781c6800de11ce003780df800de13ba003782fd800de15e6003786bc8337a006b0251001ac0194006b0001001ac177c006b070f001ac0904006b0529001ac14ac006b0d27001ac35fc006b000b001ac0344006b010f001ac2a5c006b0a61001ac095c006b0ba5001ac2dbc006b0285001ac006c006b0035001bc1c8c006f0037001dc00ec00c7026f0031c037c00c700d70031c0e0c00c707310031c0e1c00c7053b0031c14c400c70aa70031c16cc00c705170031c144c00c7050f0031c347c00c70b4b0031c018c00cf038d0033c06fc00cf0a9f0033c251c19b90063820c8018e166a006381498018e19aa006380938018e181e006380508018e0156006380568018e06620218801dc000400770065001dc14a40077052b001dc35fc0077000b001dc349c007700d1001dc043c00770285001dc006c00770035001dc00dc00770411001dc1064007705df001dc1c3c00770b35001dc2e9400770b6f001dc0a4c0077003b0031c335400c701270031c303c00c70a0d0031c028400c700ad0031c04e400c706450031c196c00c7084f0031c197400c700670031c042400c7075f0031c114409f1003b8000800ee00ca003b8294800ee0a56003b86bf800ee0016003b8693800ee01a2003b8087800ee050a003b800d800ee006a003b801b800ee0832003b82ef800ee0e1e003b8530800ee166a003b85d2800ee16de003b8031800ee0c8a003b801d801ae0142006b8086801ae0216006b8607801ae071a006b81c5801ae04d20d0c8031c000400c705df0031c1c8c00c705290031c14ac00c70d7f0031c002c00c70d270031c034400c7010f0031c006c00c700650031c106400c7070f0031c0a5400c704750031c298400c70ba50031c0a4c00c700150031c004400c7038d0031c14ec00c703010031c06fc00c70a9f0031c251c00c70d0d0031c064400c707eb0031c32ac00c7087b05ea400ee0832003b8322800ee0142003b8034800ee025e003b8607800ee0c16003b80378196a006f052b001bc1064006f05df001bc14a4006f0b35001bc2e94006f0b6f001bc2864006f0327001bc0d24006f05b9001bc0054006f010d001bc035c006f0645001bc0284006f0069001bc04bc006f0c0f001bc182c006f065b001bc13d4006f0cd5001bc118c006f044f02c4400d60a5200358295800d61afe00358005800d61a4e00358068800d6021e00358000800d6050a0035800d800d600ca003582ef800d60e1e0035839c800d6152e003585d2800d616de0035806e800d6006a00378392800de0a2e0037843f800de0b66003783a6800de006e003b8148800ee037e003b854f800ee128e003b8670800ee0a5a003b808582422006f04ef001bc0d3c006f0aa7001bc1064006f0b35001bc3234006f0353001bc15fc006f0cd5001bc04e4181d0035801a800de01ba00378277800de050a00378295800de00ca0037820c800de0002003782ef800de0e1e0037839c800de048200378294800de166a003785d2800de16de00378149800de0eae0037841a800de014200378097800de11ee00378607800de04d20037866a800de01220037804a800de006e003b8416800ee108a003b8293800ee073e003b83c28247a006f0001001bc1c3c006f0295001bc11e4006f0477001bc14a4006f052b001bc349c006f0d7f001bc002c006f00d1001bc043c006f0a61001bc251c006f0d0d001bc0df4006f0363001bc1ac409f90035806e800d609de00358294800d60a56003586bf800d6001600358693800d601a200358087800d6000200358142800d6003600358032800d60832003582ef800d60e1e003584ae800d60a320035859a800d6174a003585b7800d60f9a0035801a800de039e0037801b800ee0492003b841a800ee0142003b8607800ee19aa003b804a800ee19fa003b8579825c2006f01c3001bc073c006f01cd001bc2a5c006f0d55001bc2acc006f024f001bc00dc00770a9f0590400de09de003782ef800de0e1e0037859a800de05260037867e800de105a0037866a800de181e00378051800de027200378319800de0186065c801ac0004006b070f001ac14a4006b052b001ac35fc006b000b001ac349c006b00d1001ac043c006b0285001ac006c006b07cd001ac177c006b0295001ac11e4006b0473001ac1274006b0b35001ac2e94006b0b6f001ac18ac006b08b9001ac09f4006b093f001ac33f4006b082d001ac3354006b065d001ac04e4181d001b82ef8006e052a001b823c8006e08ee001b82398006e093a001b80de8006e0352001b854d8006e02ea001b85b38006e19d6001b86788006e1776001b855c8006e0952001b827681262000305290000c14ac00030d270000c35fc0003000b0000c03440003010f0000c2574000305190000c078c000300170000c007c000300e10000c006c000300350000c25e400030001001bc001c006f00dd001b400060a52000186bf80006001600018295800061a4e0001806880006021e000180f18000612ba0001828c800060036000182a9800060a1e0001801a800061696000182908000601c2000184bc8000616de000185d280006002e000180328000608320001800f80006166a0001812b800060002003b8622800ee04d2003b8607800ee0156003b80e1800ee0e4a003b828b800ee12d6003b854b800ee093a003b814a800ee0ef6003b8298800ee1a12003b8577800ee1596003b812c821d2006f0529001bc35fc006f000b001bc14ac006f0d27001bc0344006f010f001bc078c006f095d001bc1464006f001b001bc154c006f050f001bc00d4006f0b4b001bc0384006f0979001bc2dbc006f0ba5001bc005c006f0065001bc1064006f001f001bc2cd4006f0257001bc0004006f0c45001bc09a4006f0c0f001bc028c006f00a1001bc0944006f08c5001bc06ec006f0037001dc071c00770725001dc145c00770411001dc25ac00770a97001dc1dac00770645001dc259c00770015001dc1434007707cd001dc1dec007708c3001dc167c00770d61001dc00fc0651) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x64f001dc155c00770559001dc093c0077042d001dc1a4c007706cd001dc355400770263001dc1744120100378391800de08220037820c800de093a0037812b800de166a00378398800de070e0037829d800de070a00378298800de154e003780d6800de1552003783fb800de0a2e00378315800de0dbe003781c4800de0a260037813e800de152600378287800de04fe0037801b800ee19aa003b8607800ee0142003b80a6800ee15fe003b801d8018e07160063811d8018e0446006383018018e04de006381088018e14ca098c801dc0534007705b3001dc257c007705c3001dc04f40bad00378398800de0a620037828b800de0a2600378287800de070a00378554800de0e460037829d800de152e) (ReplayFast.packedGroup 2 0x1dc019400770015001dc14ac00770411001dc106400770001001dc090400770d27001dc002c00770a97001dc35fc00770257001dc14a400770b35001dc2dbc00770293001dc0284007700a3001dc02ac00770645001dc194c0077076b001dc033400770249001dc1b9c00770771001dc182c00770409001dc1fb4007703dd001dc192c0077))))
def a14 : List (Nat × Nat) := [(0,0xe2827c10804e), (13,0x38a0f0072033c1820af054827c10a041), (26,0x71413e0710270064022008), (27,0x72035019e0cc06403141820a9052027c12808a04402000e004c02401140820300168064022008), (29,0xe2850413e04e0268064022008)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78f0035c1e4400d707990035c2c3c00d7074d0035c230400d70aeb0035c149c00d705450035c335400d709670035c1d5c00d7075b0035c341c00d700790035c0b8400d700dd032a400de0832003782ef800de0e1e0037814a800de08ee00378239800de04820037824e800de04ae003784ae800de0a320037828a800de0a220037859a800de1202003780dd800de1342003785a1800de0a1e00378289800de0aa60037828b800de10fe00378587800de0b66003783c6800de0f1e003783c8800de0e9a00378460800de0a4e003782a2800de19aa00378430800de12ce003783ab800de0eb600378056800de18b60037804f800de11aa003783e9800de082600378253800de0b56003786b88074a006b0001001ac14a4006b0d7f001ac1274006b052b001ac0a54006b0251001ac019c006b0035001bc06ec006f01c3041b400d604a200358033800d6006e00358277800d6006a006b8295801ae0822006b8032801ae0832006b801d801ae0002006b82ef801ae0e1e006b814a801ae08f2006b8239801ae08de006b8294801ae1a4e006b86bf801ae0016006b8068801ae021e006b854b801ae093a006b812b801ae12ba006b859a801ae174a006b85b7801ae0526006b8035801be0492006f8037802e6122a00b98315802e6120200b9812d802e604fa00b9803f802e61ae600b98607802e6014200b98051802e6015a00b980a6802e60caa00b9847e802e6017a00b982ee802e60cd600b98044802e61ae200b983fb802e6131a00b981a6802e618ba037a8044c0df40113085d01a8401fe0ba2007f824e801fe0dbe007f8549801fe14c2007f814a801fe0946007f8244801fe18a6007f854a801fe0fe2007f845c801fe167e007f811d801fe045e007f80e9801fe03120c3a8037c0a4c00df02950037c02d400df04ef0037c106400df07390037c15f400df05df0037c1c3c00df0a610037c2cd400df01c90037c06b400df0bbd0037c1e6400df034d0037c0e7400df0cd50037c21fc00df0aa70037c303c00df05170037c14e400df00a10037c02b400df05130037c1e6c00df08fd0037c143c00df0d2f0450401ae04a2006b8033801ae0526006b814a801ae006e006b805a801ae09de006b801a801ae0a56006b8032801ae0832006b801d801ae0002006b839c801ae0afa006b82ef801ae0e1e006b8120801ae1a4e006b8005801ae152e006b8294801ae1afe006b8530801ae04ae006b859a801ae174a006b85b7801ae00d6006f80e4801be039a006f80d6801be1566006f85de801be0f32006f846c801be069a006f81ce801be04a6006f866a801be10fe006f83ab801be154e006f8607801be0a2e006f829c801be014a006f8056801be0a26006f83cd801be150e006f8287801be1a5e08a08035c094400d700670035c00dc00d700350035c019400d7003b0035c000400d705df0035c1c3c00d702950035c11e400d704730035c11bc00d705290035c14ac00d70d270035c35fc00d7000b0035c034400d7010f0035c298400d7049d0035c2e9400d70b6f0035c245400d706df0035c240400d70a930035c174400d7006b0037c128c00df05c50037c122400df0c530037c2a5400df07f10037c2e0400df08b90037c2d9400df0aa90037c1c34170d006b8480801ae0ba2006b8277801ae0822006b820c801ae0e72006b82be801ae0eda006b82ef801ae0e1e006b814a801ae08ea006b823c801ae08e6006b854b801ae12ba006b859a801ae1ae6006b8607801ae014a006b8050801ae0146006b8035801be049e006f80c0801be0c66006f8354801be152a006f8075801be07d2006f84e4801be0616006f83fb80c2200d704190035c127400d70b350035c17d400d70d150035c267400d701910035c094c00d70a870035c0c2400d702f90035c0c1c00d702fd0035c1fdc00d70803059c4019e0002006782ef8019e0e1e0067814a8019e08f2006782398019e08de006782948019e0a56006786938019e1afe006780058019e01a2006780878019e152e006785308019e093a006780de8019e03520067854d8019e02ea006785b38019e16b20067836e8019e1526006780d18019e16ee006785c38019e010e006782828019e0bea0067868a8019e095a006780c881ae200770001001dc177c0077070f001dc0a5400770479001dc11cc00770529001dc14ac00770d27001dc35fc0077000b001dc03440077010f001dc2a5c007701bf001dc251c00770067001dc08dc0077003b0035c05d41581006785308019e093a0067814a8019e1172006786868019e0392006780e78019e167e006785798019e1af20ab8801dc000400770d7f001dc14a400770295001dc06b4007700670525400de006a00378295800de00ca0037820c800de0002003782ef800de0e1e0037814a800de08f20037823b800de08e600378237800de0a5200378693800de1afe00378005800de01a200378087800de152e0037859a800de174a003785b7800de05260037801b800ee0076006b8607801ae04d2006b867c801ae19aa006b8035801be039e006f80d6801be177a006f8579801be1af2087a8035c14ac00d705290035c2dbc00d70ba50035c019400d704190035c2cd400d702930035c0a5400d70d270035c35fc00d7000b0035c034400d7010f0035c000400d7046f0035c11cc00d704770035c11e400d7070f0035c177c00d700350035c00dc00d7003b0035c303c00d70cd50035c33e400d700150035c104400d707390035c15f400d7076d0035c090400d7049d0035c257400d7062b0035c240400d7027d0035c019c00d70cfd0035c0d2c00d7039b0035c35cc00d700630035c1d5c00d707f70035c13f400d708210035c26fc00d702870035c051c00d700e903354019e0002006782ef8019e052a0067823c8019e08e6006782948019e0a56006786938019e1afe006780058019e01a2006780878019e093a006784a38019e15e60067811b822e200c70cd50031c33e400c705df0031c1c3c00c7095d0031c0e6c00c70d730031c22c41929) (ReplayFast.packedGroup 3 0xa61003cc2acc00f30b1f003cc33d400f304c7003cc131400f30ab9003cc345c00f305e7003cc085400f30b3f003cc178400f305e3003cc137400f304cb003cc3574170d006f820c801be0482006f828a801be0a22006f8467801be0a1e006f8289801be0aa6006f843e801be0aaa006f828b801be081a006f843f801be161e006f804f801be0f1a006f83c7801be114e006f83cc801be015a006f8460801be15d6006f82a2801be135e006f84b381d5a00d705df0035c1c3c00d702950035c11dc00d704730035c090400d702570035c257400d705190035c145400d705110035c2cd400d705d10035c268400d70b430035c143c00d705130035c154c00d70c4d0035c145c00d705b30035c1e3400d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb98137802e60caa00b98692802e6014200b98034802e60a2e00b9804f802e610fe00b981ff802e6081a00b98209802e60f3200b9857780d8a00f30d27003cc14a400f30d7f003cc127400f30001003cc0a5400f30b2f003cc2a5400f3070b003cc1b8400f305df003cc1c3c00f3046d003cc14ac00f3000b003cc034400f3010f003cc2a5c00f3) (ReplayFast.packedGroup 1 0x2e6083200b982ef802e60e1e00b9814a802e61ae600b9855c802e6167e00b9854e802e60c6a))))
def a15 : List (Nat × Nat) := [(26,0x38a09f0270064022008), (27,0x7141fc0c105802b815209f04282000820300168060022008), (29,0xe283fc13e04e), (49,0x7141fc0c1054827c10a070030012008203f), (51,0x1c5057827c13004e), (53,0x38a0fe078035019e0c105b82b814009f04282000820300168060022008), (55,0x18d838a0fe07802d815c09804282000820300168080030011), (60,0x7142000f005f02f016c0a004f826411c04e), (63,0x38a0e406a03301900c105f02ec16e0b005702a414809f0478228110041), (68,0x9703e01980ba05701e009803e01800b404c00e), (92,0x65e0e284001fc0f807803901c20de06b03501780ba05c02d815c0ac0500270120085040010406002d010004401c008)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6380658018e0f32006381a38018e060a00638031801ae0eca006b843f801ae0a2e0d008033c1c8c00cf04770033c11cc00cf02570033c1cc400cf02e10033c14ec00cf038d0033c0e0c00cf05310033c1b8400cf0b2f0033c268400cf05b30033c335400cf06350033c145c00cf02730033c085400cf035d0033c1d3400cf02750033c2a7400cf0d010033c0e2400cf040d0033c27a40a490037800d800de006a00378032800de007600378000800de0bbe00378387800de052a0037823c800de08ee00378239800de08de00378294800de0a5600378693800de1afe00378005800de01a200378087800de152e00378530800de093a0037812e800de04ae003784ae800de0a320037859a800de174a003785b7800de05260037848a800de12020037812d800de1556003780dd800de134200378035800de0322003780cb800de0b4a003780e8800de01b600378554800de0fee00378435800de00ce0037854a800de011200378138800de030200378358800de15fa0037827e800de0366003786b9800de0d820037805c800de0d6e0037831b800de1a2a003780fb800de049200378313800de05020037806a800de1686003782de800de006e00e784758039e018200e784f980b8201ab0419006ac0a5401ab0293006ac001c01ab0c0f006ac028401ab00ab006ac038401ab002f006ac182c01ab0865006ac33a401ab0531006ac305401ab00d503984038613b200e1848280c0200cf05290033c14ac00cf0d270033c35fc00cf000b0033c034400cf010f0033c0a5400cf00010033c11cc00cf04770033c11e400cf070f0033c177c00cf049d0033c245400cf001b0033c240400cf09a10033c01ac00cf01910033c065c00cf05a50033c074400cf00db0033c2aa400cf01bb0033c11bc00cf0a610033c12b400cf0c53003340226052a00898294802261a4e00898000802260e1e008986bf80226093a008982398022608f20089836f802260a56008980058022601a2008980878022600360089848080226122a008985558022600d6008980c880226032e008982d28022603a20089823b802260bbe008984d08022601b60089806f80226050e0089824880226155200898111802260c0600898137802260fee008980dd802260ba2008983158022604fa0089812d8022600ca0089820c8022600760089812e8022612ba0089828c80226166a008985d28022616de0089854a802260c22008980c0802261702008982f080226036a0089827580226045e00898274802260512008986b980226170e0089812480226006e0089820880226181e0089805080226015a008980a680226120a008983348022201bf0223006fc2c0401bf062d006fc08b40c2100db85558036e093a00db845c8036e177600db82768036e137a00db824c8036e0c2200db80d98036e095a00db830c8228a00d705290035c006c00d70d7f0035c000400d709010035c06ec00d705df0035c0a5400d704790035c11cc00d7052b0035c349c00d7000b0035c034400d7010f0035c127400d70b350035c2dbc00d7006b006dc22e401b70d71006dc2eec01b704a900e9401ae0a52006b800d801ae1afe006b8000801ae1202006b80dd801ae093a006b814a801ae122a006b8387801ae08ea006b823c801ae08ee006b8239801ae0a56006b8693801ae0016006b8068801ae021e006b854b801ae1552006b83fb801ae00d600db80e58036e047600db83588036e15fa00db827e8036e036200db82798036e017200db811f833b201730001005cc11bc01730067005cc12b40d71006b8294801ae0036006b86bf801ae0002006b8480801ae0376006b8237801ae1a4e006b8005801ae152e006b824e801ae115e006b80e9801ae094e006b8033801ae095a006b80c0801ae0d7204f28033c000400cf046f0033c14ac00cf05290033c35fc00cf0a610033c006c00cf06c10033c257400cf003b0033c35cc00cf0d270033c002c00cf00d10033c043c00cf09010033c127400cf02950033c245400cf0aab0033c096c00cf04730033c11e400cf06df0033c00d400cf00650033c106400cf05df0033c1c3c00cf04770033c11b400cf0a970033c097400cf05190033c2cd400cf0ba50033c2dbc00cf0a950033c141c00cf01ed0033c07fc00cf0b870033c09bc00cf02490033c00dc00cf00070033c303c00cf00a10033c276400cf09050180400de1342003780dd800de04ae0037828a800de0a22003785a1800de0b7a003783e9800de11d600378008800de00be0a4c800dc0004003705df000dc0a5400370479000dc11dc00370473000dc14a40037052b000dc349c00370d7f000dc002c003700d1000dc043c0037049d000dc06a40037001b001bc019c006f07f7001bc313c006f019305cd400d6006a00378032800de007600378000800de0e1e00378237800de0a5200378295800de1a4e003786bf800de001600378068800de021e00378530800de093a003784ae800de0a320037859a800de174a003785b7800de052a0037801b801ae0392006b80e6801ae039e006b80e1801ae035a006b8035802e600de00b98385802e6165e00b9854a802e600f200b980c5802e6017200db85dd8036e09da00db83ba8036e17a600db855c8036e098200db831e8036e0e26093a805cc000401730529005cc35fc0173049d005cc14ac01730b6f005cc2e940173003b005cc019401730035005cc00dc017301cd005cc0a5401730b35005cc257401730519005cc06b401730d27005cc002c0173006b005cc01bc0173070b005cc0724017301cf005cc070c01730079005cc062c01730249005cc11dc017305df005cc03440173010f005cc2cbc01730ab1005cc2a54017306e1005cc10640173070f005cc11cc0173046f005cc2a5c01730a61005cc2e6c017300b9006dc171401b700c3006dc124401b70719006dc036c01bf026f006fc18d401bf04c1006fc24ec01bf0bf5035e4036e08de00db859a8036e052600db868c8036e10fe00db828b8036e1afa0d248061c2544167d) (ReplayFast.packedGroup 3 0x1ad0034c006c00d3003b0034c000400d307390034c15f400d3076d0034c177c00d3070f0034c097400d3052b0034c340c0fc5006782948019e1afe0067801b8019e035a006780328019e00360067801d8019e0002006782ef8019e0e1e0067812e8019e04ae006782958019e166a006785d28019e16de006782778019e120a006780508019e00d200678033801ae19aa006b868180e6a00cf04190033c0a5400cf04770033c11cc00cf0b350033c340400cf009f0033c145c00cf03ff0033c21fc00cf0aef03cc4018e0832006382ef8018e0e1e0063814a8018e08ee006382398018e093a0063812b8018e166a006381498018e04de006382ec8018e0182006380178018e00ce0063806b8018e019a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70f0006c0a54001b04770006c11cc001b07390006c2574001b05190006c1454001b05110006c2cd4001b02930006c3234001b000d0035c145c00d70d010035c028400d708290070400360bbe000d843f800360a62000d82d9800360f22000d82e480036025e000d837c8003611fa000d8006801ae00e207688034c14a400d30d7f0034c00dc00d3) (ReplayFast.packedGroup 0 0x1b04190006c177c001b))))
def a16 : List (Nat × Nat) := [(6,0x1a2038a0fe072030415c09c04282000e205002080f806002d00f004401c009), (13,0xe282bc13e04e), (26,0x38a0ae04f8138022008), (27,0x1c5058027c09c011), (49,0xe284001fc0f006f030415c0a9050027c13808504001440820300168060022009), (51,0x71413e050027013402200e), (52,0x38a09f03f013802200e), (97,0x1f00e406d83501980c806282f81780bb05c02c813e03a), (109,0x1c508003c01c80e006a033c1980c806082f016e0b0054829c14809c04c0250110041), (111,0x10007e83d01e20eb07303801a80cc062830417809c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0f0015c02b40057075b0015c09240057016b0015c094400570d270015c002c0057010f0015c150c005702930015c0a540057070f0015c177c00570ce90015c11bc0057046d0015c2a5c00570a610015c0724005701cd0015c073c005701c30015c355400570ab30015c094c0057002b0016c0604005b0a950016c314c005b0d7502a6400ae0832002b866a800ae166a002b8607800ae02d6002b8058800ae04a2002b84ae800ae0a32002b846b800ae0a1e002b82a9800ae10c2002b828a800ae0a22002b82e6800ae0d6a002b8079800ae12c2002b839b800ae1836002b821a800ae141207e0800ac006c002b0529000ac14ac002b095d000ac1464002b00d1000ac0034002b08d7000ac143c002b0553000ac0004002b0513000ac145c002b0b0f000ac21fc002b003b000ac16cc002b074d000ac149c002b0861000ac3354002b0515000ac1444002b0afb000ac1e44002b0d7f000ac0974002b0c17000ac1064002b0295000ac11dc002b0473000ac0904002b049d000ac095c002b0b35000ac2e94002b0b6f000ac1f6c002b0be5000ac2684002b05cd000ac292c002b0837000ac1034002b01c9000ac073c002b01c3000ac027c002b0079000ac02b4002b024903ad400360036000d801d800360002000d82ef800360e1e000d814a8003608ea000d823b8003608e6000d839c800360a52000d8295800361a4e000d86bf800360016000d806880036021e000d854b80036093a000d812e8003612ba000d828c80036166a000d85d28003616de000d81498003600ca000d801b800360392000d80e680036035a000d80068005604aa001583f5800560c860015831880056171600158558800561ae6001581298005616920015800a800ae1842002b82de800ae00de002b8287800ae0ba2002b80c0800ae0a26002b82a9800ae189a002b86aa800ae0a2e002b802f800ae0f32002b8124800ae19d2002b8646800ae1a06002b839b800ae0cae002b80ab800ae011e05be800ac14ac002b0529000ac2574002b0001000ac00ec002b001b000ac00dc002b01cd000ac0a54002b0475000ac0034002b07eb000ac35cc002b0d7f000ac06b4002b0035000ac0194002b0419000ac177c002b070f000ac1ce4002b0241000ac2984002b0b35000ac2e94002b0b6f000ac001c002b0c0f000ac02b4002b00150015c1cc40057002b0016c14c4005b050f0016c145c0a25001585b7800560a56001585d28005600ca0015820c800560a52001584ae8005600020015801d8005600360015801b80056039a0015814a8005608ea00158006800560fd6001586b980056166a001586078005601620015805580056006a00158003800560822001580e4800560c86001581298005608ee001582ef800561a4e001586bf8005600160015806880056021e0015855880056035a00158387800560e720015854b8005605260015800a800b600ce002d8124800b61aaa002d80c0800b6005a002f864682832005b03470016c0de4005b00fd01b040056002a002d806b800b6019a002d81a3800b6192203788015c1cc400570d1f0015c0e14005705310015c32341141000d8294800361afe000d801b80036035a000d8295800360386000d80e780036039a000d800d80036006a000d8032800360832000d8000800360bbe000d8387800361a4e000d800580036152e000d859a80036174a000d85b7800360526000d80318003604a2000d8003800360056000d81298003609e6000d855980036049e000d81248003600d2000d8006800b619aa002d82ec800b6005e002d8607800b60146002d801680126118a004985d4801260fd20049813a80126019600498139801260c1203828016c2dbc005b052b0016c2e94005b00650016c1064005b00630016c14a4005b0b350016c349c005b00370016c0734005b01c30016c002c005b002b0016c094c005b0ab30016c0924005b00690016c3354005b0c0f0016c04e4005b00a10016c006c005b00350016c001c005b0d7f0016c06b4005b00010016c177c005b070f0016c2574005b05190016c143c005b05130016c154c005b05170016c21fc005b05310016c1e64005b0c5f0398400ae0036002b801a800ae00c6002b8003800ae0a52002b86bf800ae006e002b80d6800ae0a56002b8032800ae0832002b801d800ae0002002b82ef800ae0e1e002b8068800ae12ba002b828c800ae166a002b85d2800ae16de002b8015800b600d2002d866a800b6181e002d845a800b6014a002d8050800b60272002d8287800b6150e002d82a9800b60602002d862f80c12005700070015c1044005705df0015c1c3c005702410015c2574005705190015c1454005705110015c00b40057002b0024c01240097050f0025c144c009705530025c145c009707570025c21fc00970cfd0025c01c400970cd50025c0fa40f810049820c80126166a0049814980126118a0049845a80126150e0049866a801260092004b867e8012e0096034a8031c14a400c70d7f0031c00dc00c701ad0031c14ac00c701c30031c073c00c701cd0031c072400c7001b0031c00d400c700650031c00ec00c700010031c090400c70d270031c002c00c70a970031c257400c705190031c145400c705110031c2e9400c70b6f0031c018c00d7000d0035c092400d7006b0044c143c011305130044c154c011305170044c1d5c0113087f0044c1e340113078f0044c259c011308c10044c1514011306d5003c401ae0a52006b86bf801ae035a006b8295801ae0386006b80e7801ae039a006b80e4801ae04ae006b8467801ae19a600788006c14a4001b0d7f0006c00dc001b01ad0006c14ac001b01c30006c073c001b01cd0006c006c001b00350006c0194001b04190006c00ec001b00010006c1c3c001b02950006c11dc001b04730006c349c001b000b0006c0344001b010f0006c095c001b0b350006c2e94001b0b6f0006c019c001b07310006c01a4001b0cd50006c003400d707990035c0c2400d7087f0035c2efc00d705170035c02841a01) (ReplayFast.packedGroup 3 0x1585878005619d2001582d9800560f220015857d800560e9a001582938005619aa0015843080056002a002b8607800ae015a002b83ad800ae0056002d848a800b60c56002d836f800b61202002d812d800b604fa002d8415800b60ba2002d80dd800b60d3e002d85d6800b60b3a002d8244800b607a2002d867b81bca005700010015c09040057001b0015c14a40057052b0015c2574005705190015c03440057000d0015c235c0057050f0015c154c005705130015c145c00570b0f0015c21fc0057003b0015c16cc0057074d0015c149c005708610015c1e4400570cd50015c145400570d7f0015c097400570c170015c144400570afb0015c2dbc00570ba50015c106400570b350015c00540057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1828c800060a2a0001828880006166a000185d28000616de0001814a80006052600018693800061afe0001812e80006093a000180058000601a200018087800060002000d81208003608e6000d823c800360e1e000d82ef800360076000d800d80036001a0015846b800560a1e0015860b800560a26001582a98005608320015828b8005610fe) (ReplayFast.packedGroup 0 0x60a52000182958000612ba))))
def a17 : List (Nat × Nat) := [(0,0x71413e04e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b843f8006e00360023828d8008e0a92002384b48008e052a0023842d8008e11e6002385bc8008e0a52002382958008e12ba0023828c8008e0a2a002382888008e01220023859a8008e0002002385b78008e082e0023802f8008e0b8a002381308008e014a002380558008e01620023844f8008e12ce002382868008e004600258135800960ef6002582e9800960812002581f58009611820025846180096117e0025853c8009612820025834d80096033605468011c0534004700ff0011c006c0047051b0011c152400470c8b0011c21fc004709690011c0a540047085b0011c23cc00470b790011c21cc004708890011c2214004705210011c147c0047057d0011c1db4004705290011c14ac0047095d0011c1464004705150011c2cd4004700010011c2e9400470b6f0011c1714004702630011c0a4c0047088d0011c14c4004700330011c00a4004705270011c2324004708d30011c0edc0047074d0011c1d4c00470b470011c1fbc004705970011c32ec0047050f0011c00d400470c890011c008c004b0aed0012c1f8c004b01af0012c2b6c004b09bf0012c104c004b00e50012c20f4004b00bf0012c321c004b08770012c153c004b0c31056f4008e04ea002382938008e04da0023802f8008e082e002380488008e01620023844f8008e12ce002382868008e02be0023809c8008e015a002380558008e014e0023832b8008e09f2002380128008e0046003782ae800de0abe0037801b800ee1682003b813f800ee1036003b84d3800ee1132003b83f2800ee0d02003b8466800ee0b96003b801e800ee1512003b83f1800ee13c606c6801bc2de4006f095d001bc1464006f0515001bc0154006f0797001bc153c006f07e3001bc2c74006f01d1056f400d60b8a0035802f800d6082e00358295800d6012200358058800d6113e003580b5800d6027200358056800d60156003585d2800d616de00358149800d605060035832b800d61a9e00358012800d60046003583d3800d60212003583cb81f220053001b0014c00cc0053026d0014c17140053005f0014c105c0053052b0014c0244005300b10014c227c005309670014c1434005300ad0014c322c005305290014c2574005305190014c1454005305110014c2cd4005300010014c2e9400530b6f0014c00a4006b0283001ac1614006b08c3001ac22fc006b050f001ac1fd400690029800d800a6006600298136800a60b8a0029802f800a6082e00298295800a6012200298058800a6113e002984b3800a60a1a00298645800a60a52002984ae800a60a320029828a800a60a220029859a800a60002002985d2800a616de0029814a800a6052600298644800a614c60029813b800a600520037801a800de0a1e00378461800de11f600378129800de007a0037836d823120053005f0014c105c005300b10014c227c005309670014c1434005300ff0014c02b4005300ab0014c22fc005308d10014c0fac005303bb0014c0ef40053092f0014c23ec005305970014c19bc005306910014c011c00530029033d400d602d60035839e800d600be0035820b800d601620035844f800d6015a00358053800d6006a00378331800de0cc20037842e800de125e0037832b800de07a600378020800da006b016b001ac1cf4006b005f001ac105c006b00b1001ac227c006b00ad001ac0094006b0023001ac00d400770037001dc13e400770665001dc199c00770155001dc1164157900378095800de02520576801ac02c4006b00ad001ac02ac006b0417001ac017c006b0263001ac0fac006b03f1001ac111c006b06e7001ac1614006b08fb001ac19bc006b09a3001ac2bb4006b003d001ac19ec006b0111033f400ce153e003385518322200370529000dc14ac0037095d000dc146400370515000dc144400370091000dc000400370b6f000dc105c0037005f000dc171400370263000dc0a54003708d7000dc1f7400370be1000dc2bec00370033000dc143c00370513000dc145c0037051b000dc216c0037087f000dc23cc00370885000dc222400370873000dc22340037051f000dc15240037053d000dc00d4003700ab000dc02b4003700b1000dc227c00370a11000dc2304003707cb000dc24bc00370585000dc23ec00370917000dc092400370283000dc094c00370045000dc0a3400370a63000dc14fc003701e7000dc188400370aa3000d400d611ae00358287800d60a260035828b800d60a360035828f800d60a5200358295800d612ba0035828c800d60a2a00358288800d60002003583ee800d6166a003585d2800d616de0035814a800d6181e0035804f800d60fb600358133800d6080200358207800d60826003582a7800d60a5a0035849f800d61ae2003586b0800d60a4e003584f2800d615be003583fa800d6130e00358254800d615ce00358276800d6172e003585ca800d604ea0035810d800d604920035844e81f820067052b0019c2574006705190019c1454006705110019c2bec006708d70019c143c006705130019c145c0067051b0019c1524006708f30019c21fc0067085b0019c2f8400670b350019c2e9400670b6f0019c105c006705c50019c0a540067026b0019c13fc0067077b0019c00cc006b009f001ac103c006b0413001ac153c006b052d001ac24fc006b0d71001ac2e74006b0adf05dd400ce082e00338055800ce0162003382e9800ce113e003381f5800ce11820a108018c0f1c006303c3040f400be0e6e002f83a3800be1452002f801981932005b02510016c1f84005b0a3900f8400ae014e002b8419800ae0cc6002b8330800ae0e3a002b8018800ae008605a2800dc14a40037052b000dc257400370519000dc154c00370419000dc2dbc00370295000dc0fac003703ef000dc24bc003706e7000dc16140037066f000dc092400370281000dc0a0c00370aed000dc091c00370a63000dc2624003705b103114005607c6001581f081aa2001b05c50006c128c001b06570006c19f4001b025f0006c096c001b07ad0006c30641529) (ReplayFast.packedGroup 3 0x407001ec1064007b041b001ec1074007b07b3001ec1ebc007b0525001ec305c007b08cf001ec2314007b0981001ec271c1845003b8082800ee01ca003b842f828f2006f057d001bc1db4006f074d001bc287c006f0a45001bc152c006f00d9001bc00d4006f09bf001bc0394006f0a3d001bc281c006f0c47001bc04ec006f042f001bc27bc0e390035806c800d60afa0035866a800d60f0200358423800d60cca00358333800d6141e0035809d800d60f4e003583cb800d608ba05b48014c261c005304a90573400960a520025829580096166a0025814a800960a5a002586b8800961ac20025856f8009615b2002584c380096051e0d828011c16b4004707530011c2f7c004708c10011c151412cd))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51f0021c0a4c008701d10021c073c00870bdd0021c16540087023b0021c265400870cd50021c04f4008701030021c24340087003d0021c048c0087065d0021c1e14008700bd0021c1f74008709530021c1fd40ccd0041811e82a62007b0cd5001ec104c007b0139001ec04d4007b0153001ec217c007b009f001ec03ac007b00c5001ec100c007b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5490021c01040087028f0021c09b40087077b0021c14ac00870b350021c000400870ba50021c2dbc008705210021c1474008705190021c1454008705110021c21cc0087) (ReplayFast.packedGroup 0 0x87074d0021c216c008705290021c146c0087))))))
def a18 : List (Nat × Nat) := [(6,0x18d8bf21c509703501820be05d82c80dc03e01b00c005e00e), (10,0x23004901c0080032013), (13,0xd6065d2aa871428204e01d80bc05a010), (17,0xed46af2e91554130018), (18,0xed61c507203501a00cf06682e015208e04201e009c030), (20,0x2000f9078037c1a80c105c0104060020), (21,0x702357955028205e02a012407c02000f806401c004), (22,0xba45540a0827012003e01d80e006002f0168080032010), (23,0xd6265d0e284601a806102d0150098038010007c032014), (24,0x80022810407603801780b4040005), (25,0x1c507f83901a80d0067833412204e), (26,0x3a01c08d5e0c104001fc0e206e03201840a80490228104060020), (27,0x3b51abc1fc0f8078038018208003701900a80490228104060020), (29,0x10007903881b80c204902080f8060020), (30,0x1dacbf417106a033418208003f81e40d00490228104060020), (32,0x3f41c20d40678334182099), (33,0xe066b032e87142020fd06682640ce04e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x817003cc041400f30413003cc335400f30097003cc026400f3006b003cc195400f30645003cc092400f30247003cc01bc00f30283003cc197400f307fb003cc04d400f30153003cc204c00f307c3003cc102c00f3075d003cc280c00f306c9003cc038c00f301430367401be0002006f8463801be0a56006f804c801be012e006f8049801be0a52006f866a801be1696006f8467801be0826006f814a801be0526006f8059801be04d6006f859a801be16de006f8037801e60a3600798446801e610fe0079842d801e611e600798651801e60a3e007982a4801e61186007985a3801e614c600798286801e60a4a00798293801e611c6007984b3801e615460079847c801e6084200798212801e615b2007985b081d5200df0b350037c145c00df07290037c144c00df08df0037c238400df0c2f0037c33e400df0ca70037c347400df01990582401ae020a006b8209801ae00ba006b8097801ae028e006b83a5801ae1502006b827a801ae0cba006b8496801ae08ae006b822d8162200d301050034c104c00d30b350034c2f8c00d305db0034c249400d300a10034c017400d3012f0034c051c00d308130034c1d2c00d304f50034c197400d3092d0034c100c00d304570034c116c00d3009f0034c15cc00d30cd50034c02640d1d006783fc8019e025e07828032c249400cb00a103834018e09de006383978018e050a006381498018e052a0063805a8018e04d6006382948018e0a560063859a8018e0002006385d28018e16de006382968018e192e006382508018e127e006386b88018e130e006382768018e137a006386138018e099e006382938018e191a006385758018e0952006385e98018e095e006385718018e19aa0063808f8018e0246006380d38018e111a006385308018e0956006385818018e0b1a006383208018e1012006381328018e183a006385cf8018e04be0063820782e0a009704ef0025c1cbc009702850025c09ac0097026f0025c09e4009705e70025c2e1400970c8d0025c251c0097005f0025c14b400970b850025c0a54009702930025c02cc0097026b0025c14a40097052b0025c2cd4009700010025c2e9400970b6f0025c104c009700e50025c012c00c7041d0031c21dc00c7014d0031c23a400c708df0031c145c00c70bd104464017e09de005f83978017e0afa005f81498017e052a005f805a8017e04d6005f83a68017e143e005f82d98017e0b9e005f84468017e0a2e07248025c0a4400970b850025c14a4009704ef0025c31c40097052b0025c2574009705190025c0004009702950025c149400970bdd0025c12a40097090f0025c012c00bf0269002fc29ac00bf09dd002fc08ac0dd1004b814a8012e0a52004b82548012e121e004b80728012e0522004b85c28012e04d6004b82958012e12ba004b859a8012e174a004b85b78012e10be004b80038012e09ea004b813b8012e0502004b85ab8012e10e2004b80258017e1262005f80a68017e144208e8802ac1f6c00ab07a503f04012e01ca004b82098012e12b2004b83ff8012e0a4a004b85ee8012e050e004b8254818b2009301050024c0394009302950024c0a4c009300b30024c02d4009302790024c14a40093052b0024c2cd4009300010024c2e9400930b6f0024c0a4400930cd50024c011c009300070024c147c009300f10024c146c009308c70024c145c0093051302874000e0a360003828f8000e052a000380fa8000e03e6000381018000e04de000381368000e0a52000382958000e12ba0003828c8000e0a2a0003859a8000e174a000385b78000e0526000384428000e1112000384398000e0ef600038001801260a5a00498293801260826004980728012619aa0049802380126121a004983c08012610760049847680126000e0049807c80126080a0049820c80126083600498083801260d5e0049860b8238a008f052b0023c14a4008f05270023c3354008f00e50023c104c008f095d0023c1464008f05150023c2cd4008f00010023c2e94008f0b6f0023c0414008f003b0023c20bc008f00070023c1fd4008f01650023c231c008f0c4b0023c184c008f014d0023c052c008f0a7d0023c100c008f04190023c26ac182d000782098001e11da0007820381f120007057d0001c1db4000702030001c08140007026f0001c1c3c000702930001c0a54000701d50001c140c000704ff0001c14a40007052b0001c2574000705190001c2cd4000700010001c2e9400070b6f0001c1d3400070a450001c00dc0007082f0001c20c4000709bf0001c0414000700e50001c01140007045b0001c1d840007027b0001c114c000704550001c17b4000706130001c05440007014f0001c20f4000709ef0001c1a24000708d30001c312c0007031d0001c1c6c000702430001c000c000f00090003c001c008f061b0023c142c008f031b0023c0b5c008f019f0023c12741461004582be801160a960045808280116008a004780728011e0276004780a98011e13de0047827b8011e0c260047821781c72008b01050022c13d4008b0a130022c037417b50043842d8010e0a520043828d8010e0a92004380208010e0a3e004384d98010e154e004384798010e1112004382be8010e0a96004382a18010e0e9a004382ea8010e051e004381368010e0ef60043824f8010e174a004385b78010e0a56004382908010e0a3a0043828c8010e0a2a004384398010e0a7a0043843f8010e052a0043850e8010e0a6e004380f48010e044a004380218011613260045854a801160e3e004580238011617ae00458022801260a5a004986c180126111e004986b08012609da004985cc8012603e601fe8022c09ec008b04ff0022c0a54008b02930022c0a2c008b00450024c14e400930aa90024c2b7c009305eb034e4011e152a004782548011e153e004785518011e13ba004781148011e0c3e004780e28011e148608f48022c040c008b0b350022c3354008b013d0022c00f4008b01230022c1974008b00bd0022c254c008b06670022c10ec0d0d) (ReplayFast.packedGroup 3 0x111033c40066001200198082800660826001980448006609ea0019832e8006608b60019800e8006601520019802e800660f520019804f800660caa001983228006608320019820d8006600320021834b8008602220678800ec0414003b0413000ec0224003b065d000ec13d4003b045b000ec0024003b0813000ec1d2c003b0a81000ec100c003b0457000ec027c003b00a1000ec0534003b0655000ec24b4003b07c3000ec0074004300210047c1624011f056f0047c04fc0d910089809c80226026a0089804f8022608060812803cc14a400f3052b003cc2dbc00f30ba5003cc0a4c00f30295003cc02d400f300b7003cc000400f308c7003cc01a400f30c01003cc002400f3024b003cc2cd400f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51b0047c147c011f057d0047c09a4011f08170047c0974011f00b70047c09ac011f095d0047c1464011f05150047c1444011f00690047c024c011f00970047c1534011f05550047c1224011f0b7f0047c073c011f0bf90047c336c011f074d0047c008c011f05b30047c152c011f088d0047c2a640a9100218467800860b3608c4800ec1a5c003b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x90047c2dbc011f05290047c14ac011f0b350047c2e94011f02930047c0a54011f00b50047c3354011f02630047c01ac011f06550047c0924011f05130047c145c011f) (ReplayFast.packedGroup 0 0x47c0374011f))))))
def a19 : List (Nat × Nat) := [(1,0x1ac0cba1c507f03e01c00d106783340c204e), (3,0x2000f206803081780b005002080f8060020), (12,0x4001e40e2064028013809804902080f8060029010007c022004), (14,0xf806d035019009802c00e0034014004), (16,0xba00d806403041500900420070030008), (33,0x6b032e87141fa0cd04c81a80c004e), (34,0x3811ac0d5e1c5070033c12008003c81c40d80540280124060020), (35,0x76b35787141fc0e003c81c40c806102a014009c049), (36,0x76b0e281fc0f2071030814009c049), (37,0x38a0dc06883300e206f034018409c049), (42,0x2e903701820900460070030010), (47,0x1da838a0cc05701c40de049), (49,0xed61c506e03300f0071037818009c049), (50,0xfa071028012408203e014808002200e), (51,0x2aa01f40e20680280124082030016808003e011), (52,0x155018208003c81c40c80500270124082030014807c022004), (53,0x22208003f01e40e2064028013809204101800b8052011), (55,0x5d02aa87142200fc077024011c08c03c81c40a004e02480fc030008), (60,0x174038a0fc03c81c40a004e02480fc052011), (68,0x5c4100071024810407c03801800a4040011), (71,0x2fc87141dc0af05602100f8079038818009c04901f80a403e011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50f0028c144c00a305170028c146c00a3051f0028c041400a304130028c022400a3065d0028c0a0c00a304f50028c116c00a3095d0028c146400a305150028c144400a308170028c1f6400a300090028c09ac00a30aed0028c154c00a3080d0028c2c6c00a307950028c1d8400a3088d0028c216c00a30aa30028c014400bb0525002ec1b5c00bb0043002ec153400bb00e5002ec105400bb09ed004f4014600120051806e80146083a005180328014600ea08488008c0374002302930008c0a54002300b70008c02d4002300010008c2e9400230b6f0008c14ac002305290008c09a400230cd50008c004400a308df0028c017400a305170028c143c00a3051b0028c231c00a300790028c147c00a300690028c026400a3028f0028c2d2c00a30b470028c1f4400a3085b0028c23cc00a305490028c2f7413b900118295800460a520011866a8004604d2001180048004601ba0011814980046052a0011805a8004612ba0011828c800460a2a0011859a800460002001185d28004616de001181318004619f200118035800460caa00118322800460492001181238004600a200118008801ce0a1e00738289801ce0a9a00738049801ce00e6007782a8801de168a0077803b8023e094a008f85248023e1536008f855a80c7a00e700110039c14ac00e705290039c098c00e700010039c014400e70b7d0039c328c00e70cf90039c335400e700090039c037400e701050039c104c00e702930039c0a5400e700b50039c2cd400e70ba50039c2dbc00e703f30039c2ba400e709ab0039c029400e701350039c01cc0cb900778131801de0a2a007782a8801de168a00778252801de14920ac88008c00040023052b0008c014400230b7d0008c146c0023051f0008c004400ef0529003bc335400ef00dd003bc0a4c00ef0295003bc02dc00ef00b5003bc2e9400ef0b6f003bc231c00ef0079003bc01a400ef028f003bc2d2c00ef0b47003bc216c00ef08f3003bc152400ef0527003bc2f7415e500518008801460a520051867c8014604c6005181348014600120051806e80146020a00518295801460826005184ae801460a320051859a8014616de0051814a801460b8a00518244801460142005181418014600a200778287801de185a0077803b8023e15d200a48028c09a400a302630028c14a400a30cf90028c004400a305d10028c171400a302950028c122400a300a10028c0a0c00a30c2f0028c097400a3052b0028c037400a300090028c2dbc00a30b350028c2e9400a302930028c02d400a30cd50028c01ac00a306550028c092400a30b7f0028c2fe400a300910028c03ec00a301cd0028c092c00a308170028c000400a308c70028c233c00a300790028c0144011f0b050047c0a3c011f09d30047c023c1a39009185b7802460a520091829580246166a009185d280246102e0091812e80246020a009182098024612ba0091828c802460a2a00918409802460e96009181f98024612860091812d802460e5a009186828233a00230b6f0008c0374002305290008c14ac00230b350008c002400230ba50008c0a4c002302950008c02d400230cd50008c098c0023006b0008c1914002302470008c1954002303d50008c0924002301050008c02dc0023095d0008c1464002300010008c338c002304a30008c00440123065d0048c04d4012300b10048c069c01230a490599400460a56001180008004611c20011828b800460a360011828f800460a5200118131800461946001184ae8004619c6001182e28004616de0011806e80046166a0011800480046174a0011814980046052a0011805a8004619aa00118035800460c8a0011832a8004607aa0011867c8004604d20011840b8004604ba001180828004608260011805b8004609de00118135800460a320011814180046185e0011805880046026a001180a58004600e60011827a80046125a001181398004601ca0011822d800460b1200118229800460b86001180088024600d20091804b802460146009185a38024612e2009180ea8336a0023024b0008c1454002305110008c231c002300910008c0044185900b18082802c6082600b18409802c60dde00b181f9802c60b4600b1846d802c60e5a00b1804b8155200ef05c5003bc037400ef0009003bc2dbc00ef0529003bc14ac00ef0b35003bc2e9400ef0293003bc0a5400ef00b5003bc335400ef005d003bc098c00ef006b003bc195400ef0249003bc144c00ef0517003bc328c00ef0269003bc205c00ef025d003bc041400ef0413003bc257400ef0519003bc145400ef05d1003bc122400ef00a1003bc0a0c00ef0c2f003bc2dfc00ef0bf9003bc01cc00ef0813003bc1d2c00ef0943003bc096c00ef0d050467401ce020a0073809a801ce0192007380a5801ce09ea00738344801ce125a0073822d801ce08aa0588802ec09a400bb00dd002ec041400bb0529002ec14ac00bb095d002ec146400bb0b35002ec000400bb0b6f002ec29ac00bb0553002ec21f400bb0489002ec028400bb0077002ec01cc00bb0925002ec01740e9500ad8294802b60a5600ad84ae802b60a3200ad8000802b619de00ad8673802b614d600ad82a9802b610fa00ad804c83152014b00e50052c09cc014b050f0052c0024014b024b0052c2dbc014b05290052c14ac014b0b350052c2e94014b08170052c0974014b026b0052c2574014b05190052c1454014b05110052c0004014b00910052c028c014b009902a94028e04d200a382878028e0a5200a382958028e12ba00a3828c8028e012e00a382aa8028e0a2600a380498028e0a9a00a382448028e014200a381418028e01ba00a381428028e052a00a381498028e04c600a386168028e190a008e8050c14a40143049b0050c0024014300dd0050c041401430ba50050c2dbc0143065d0050c1fec014301350050c054c0143025b0050c1f0c0143028904ad4023e0a52008f82958023e12ba008f82898023e0126008f82a68023e052a008f86178023a012307d50048c166c0fb1) (ReplayFast.packedGroup 3 0x9822d80026050600098287800260a260009828b800260a360009828f8002600a20009813180026001200698148801a6106200698091801a6107e00698575801a6116600698024801a6111a0069843f801a611e60069850e801a612ca00698100801a6155a0ad88004c0414001300dd0004c104c001300890004c1974001304f50004c116c001300090034c01ac00d306550034c191400d303d50034c017400d304190034c106c00d3041d000e401760826005d804f801761092005d80a68017607da005d822b80176125a05888028c000400a3052b0028c2dbc00a30ba50028c14a400a30b350028c13bc00a302930028c0a5400a300b50028c02dc00a300dd0028c004400a300190028c231c00a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19828d800660a3e0019814a8006605260019805980066016a001983b080066008e058e8008c080400230aad056c40026020a000982958002608260009814980026052a0009805b80026016a000982778002604d60009829480026166a0009800080026174a000985b78002601ba000980088002601120009800c8002609ea0009832e80026118e) (ReplayFast.packedGroup 0 0x19846b800660a1e00198289800660a2e))))
def a20 : List (Nat × Nat) := [(4,0x7140f20710270124052011), (8,0x7703901c20d4067833411c04e), (12,0xe283f81c009003c81c40d40660280138092010), (46,0x4001f80f206f03501a00c804e02080f807803001700a4040008), (86,0x17e438a08502700fc038018)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f828b8013e0a9a004f86518013e009a004f822b8013e08a6004f813d8013e0a36004f828f8013e0afa004f804b8013e0506004f812e8013e0826004f81458013e0a2a004f82888013e009e0051846b801460fb6005182e6801460a1e00518616801460912005182a98014604c2005181f98014619f2005184b28014616fe0051837e801461046005180e78014617f2005180a58014608d6005183098014619b600518072801460e9a005182d9801461616054a8027c14a4009f04a30027c14ac009f00970027c024c009f02830027c3354009f02690027c0a4c009f02950027c02d4009f04ef0027c09ac009f095d0027c1464009f0b850027c322c009f05530027c21e4009f050f0027c1224009f08cf0027c0674009f004f0028c0d4c00a308b70028c1f4400a30aeb0028c140c00a3070f0028c081400a309f10028c2da400a309690028c210c00a304b9066c4013e0912004f824d8013e0946004f814a8013e0526004f84418013e009e005186778014603ae005180ea801461526005185278014613be06ba8027c0674009f04890027c128c009f02950027c2d8c009f0a950027c186c009f02330027c1e24009f0cc504b1401360a36004d828f801360506004d8295801360826004d82948013612ba004d828c801360f2a004d82c4801360ec2004d843f8013610b6004d8479801360a92004d82338013608d2004d82938013619b6004d855180136196e004d866b801361856004d80e880136039e004d846b80136148208ce8007c0a4c001f02950007c02d4001f026b0007c14a4001f052b0007c2574001f05190007c1454001f05110007c0004001f02630007c0264001f01250007c237c001f08c70007c1f74001f07950007c145c001f050f0007c2234001f085b0007c23cc001f0b1b0007c2bb4001f02050019400160012000585b7800160a520005829580016166a000585d280016102e000580828001608260005814980016052a0005805b8001601660005805a8001609de000580008001600a2000580398001609ea0005832e8001600d60005822d80016009a0005812180016018a000580028003e001e004f82018013e080e004f861a8013e0832004f820d8013e083a004f820a8013e0cd6004f834b8013e0292004f80a58013e02a2004f808d8013e022a004f80888013e023a004f808b8013e0232004f85408013e0ce2004f84288013e0d16004f82b88013e084e004f820f8013e0846004f82b08013e0af6004f83408013e0ce6004f80278014e024e005380368014e00ea00538029801760d1a005d837b801760d8a005d833181b42009f02a30027c322c06b5000f822d8003e166a000f840b8003e020a000f82098003e12ba000f828c8003e0a2a000f82888003e013e000f80538003e0152000f80558003e029a000f85408003e125a000f843b8003e0cd6000f83098003e0816000f82298003e0ce2000f82b78003e0aea000f82b98003e0ae2000f834b8003e001e004f80938013e027e06c88007c114c001f045b0007c1a3c001f006d0007c01d4001f00530007c19bc001f06cf0007c091c001f04210007c10bc001f04330007c15e4001f06630007c003c009f07dd0027c1f64009f07d50027c2354009f04a70027c161c009f04870027c2e2c1691004d808280136174a004d8149801360a56004d85b7801360a52004d859a8013600e6004d8028801360cba004d827a8013608b6004d8004801360826004d814a80136016a004d80268013e013e004f84248013e014e004f80548013e029a004f84f68013e07da004f822b8013e0f66004f84968013e0f86004f80718013e0ade004f82ba8013e0816004f80278017600ba0077802981b3a009f04570027c14a4009f052b0027c2574009f05190027c2cd4009f00010027c2e94009f0b6f0027c049c009f07af0027c0594009f0c4b0027c1b24009f06ef0027c0f4c0cc5004d808280136174a004d8149801360a56004d85b7801360a52004d859a8013600e6004d8028801360cba004d827a8013608b6004d8035801360012004d840b801360826004d814a801360166004d805a8013609de004d81fc801360806004d8203801360832004d820d80136083a004d820a801360f66004d834b801360296004d808d8013602b2004d80a2801360232004d8096801360226004d8496801360cd6004d83ff801360df6004d83418013601c6004d8229801360ae2004d81dd80136077a004d81f680136077e004d81f78013617c6004d8312801360ad2004d80268013e0522004f80938013e14e6004f845b8013e129e004f816c8013e05e6004f81918013e15a203248026c114c009b00830026c01ec009b0b6f0026c1b2c009b068f0026c1b3c009b06590026c1744009b00810026c1a44009b004f0026c01340de900738209801ce01820073805e801ce190e0073804f801ce080600738203801ce0f66007380a5819aa00d700090035c2e1400d708d70035c098c00d702930035c14ac00d70b6f0035c2e9400d705290035c2cd400d701050035c014400d704130035c0a5400d700b50035c13d400d7065d0035c116c00d702830035c006400d702910035c01a400d7009f0035c017400d700a90035c053400d700c50035c2a0400d7092d0035c184c00d7045302c4401a60a1e00698289801a612ba0069828c801a60a2a0069820c801a6082a006982a8801a6185e054c8028c104c00a301390028c04d400a3085f0028c027c00a300c50028c100c0f65001985c28006611ae00198287800660a260019828b800660a52001982958006612ba0019828c800660002001981318006618960019808280066050a0019814a8006605260019805980066016a0019813580066166a001985d28006616de001981418006615d60019861c800661166001984468006610fe001984798006612ca001980088006600a20019808f80066024600188028c235c00a3050f0028c144c00a305170028c146c00a3051f0028c149c00a302c30028c1d3400a300e50028c1fbc000d) (ReplayFast.packedGroup 3 0x26b0026c2574009b05190026c0004009b000f0026c312c009b0c490026c024c009b00970026c145c009b054d0026c146c009b0ca30026c0134009f027b0027c114c009f04570027c2514009f004f0028c2d6c00a30a350028c152400a309370028c2a4c00a305b30028c2bac00a3070f0028c1d3400a30cdb0028c11ac00a305c30028c208c00a3014b0028c0fcc00a306150028c30ac00a30b890028c235c00a304890028c2e1400a309df01994013e0526004f814a8013e016a004f80828013e16de004f82948013e0a56004f859a8013e174a004f840b8013e0012004f80028013e04d2004f866a8013e0136004f80078013e12ba004f828c8013e0002004f86258013e0126004f81358013e1892))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f82098013e174a004f85b78013e0526004f85ad8013e0a92004f82d98013e0e9a004f866d8013e151a004f80b08013e02c6004f827a8013e017a08768026c0a0c009b052b0026c14a4009b00050026c026c009b0cd50026c09a4009b00090026c2dbc009b0b350026c2e94009b08170026c0414009b04130026c0a4c009b02950026c02d4009b) (ReplayFast.packedGroup 0 0x4f828d8013e0a56004f82948013e19aa004f81348013e020a))))
def a21 : List (Nat × Nat) := [(2,0x7140f2071027012407c029), (7,0x1c503881bc0d404e02480fc05e010), (12,0x7141fc0af03c81c40de050027012407c010), (38,0xe281e40e206f0350138092029), (39,0xeac65d0e283b819c0bb03d01e40e206c033013809203f), (52,0x17441dc0c506082bc08203d), (57,0x2000f2068028812408a04101f00c0052020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x293003dc098c00f70b85003dc33e400f70c4b003dc235c00f707db003dc024c00f70097003dc143c00f7049f003dc153400f705cd003dc341400f70489003dc096c00f70a7f003dc185400f709cd003dc052c00f70a95003dc184c00f7017d003dc0a24036900798000801e60a560079846f801e604c60c48803bc0a1400ef0009003bc001400ef0051003bc013400ef052b003bc14a400ef0cd5003bc2cd400ef0001003bc2dbc00ef051b003bc01dc00f30549003cc16cc00f3074d003cc149c00f30525003cc2ec400f30baf003cc1e1c00f30277003cc0364140d0077828d801de0a3e007782be801de0eda007785d2801de020a00778295801de02a600778496801de027600778142801de001200778002801de00a200778026801de0a520077866a801de04d2007785b7801de166a0077840b801de052a00778149801de016600778135801de00d600778281801de00ba0077803a801de0e9a00778293801de0a4a007785ee8277200eb057d003ac1d4400eb054b003ac036400eb00e5003ac281c00eb0c47003ac27bc00eb083d003ac10bc00eb0567034c401b60a4e006d854f8336a00d7052b0035c14a400d70cd50035c09a400d7088d0035c16cc00d7074d0035c149c00d705250035c2a8c00d70b5705d9401460a56005182948014619aa005181348014609de005184ae801460a320051800080146052a005181498014619de005180eb8014603aa00518258801460966005186388014600a2006b828b801ae10b6006b82d9801ae0e9a006b8293801ae0a4a006b8027801ae1a1a006b85e2829aa00a305290028c144c00a30c9b0028c143c11ad004f82938013e110205248026c14ac009b05290026c0014009b009b0026c0024009b04130026c09ac009b095d0026c1464009b00010026c2e94009b0b6f0026c0a54009b02930026c0134009f04610027c116c009f01210027c312c009f0c490027c024c009f05170027c1534009f00530027c013c00a304b10028c12cc00a3085b0028c22cc00a308810028c16cc00a3052503a64013e0526004f85b78013e174a004f82958013e0826004f82948013e000a004f804d8013e009a004f82308013e08b6004f80298013e0506004f82208013e088a004f85538013e0012004f81358013e0242004f86248013e0a2e004f84ae8013e0a32004f80008013e1896004f80498013e0a9a004f8027801460a360051828f801460afa005183b68014619aa0051859a80146102e005180828014600a2006b82d9801ae111a006b802e801ae0a96006b806c801ae01ca006b841e801ae027604f4802ec14a400bb052b002ec257400bb0519002ec145400bb0511002ec322c00bb08ff002ec2a640fb5005380828014e08d6005383428014e02c2005380b18014e09ea0053805e821da00a3052b0028c14a400a30cd50028c09a400a301050028c104c00a30ba50028c2dbc00a302930028c1d3400a30cdb0028c2a3400a301610028c058c00a304f50028c02f410ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x519003bc145400ef0511003bc000400ef0293003bc014400ef00770040c197401030a3d0040c0304010300bd0040c01ec01030a6b0040c1714010300810041c0264010700950041c231c010707dd0041c1f640107050f0041c0674010705550041c2c1c01070c250041c1d34010705b30041c152c01070c8b02a4402060a52008182958020612ba0081828c80206000200818535802060b8a0081828f802060afa0081866a8020604d200818625802060aa60081843c802060a1e0081846b80206119e0081866580206184a008183a6802060b66008182a58020619160548803dc09a400f70529003dc14ac00f7095d003dc146400f70515003dc144400f70001003dc2e9400f70b6f003dc0a5400f7) (ReplayFast.packedGroup 0 0x3bc2dbc00ef0b35003bc2e9400ef0817003bc041400ef0285003bc257400ef))))
def a22 : List (Nat × Nat) := [(38,0x7140f20710378138092029), (39,0x1dac1e80dc06082ec0fc07c), (40,0xe283c01aa07c027012407e010), (41,0x2000fa07a03c81c40d804902280f0070030), (46,0x1cfc38a0e106a033c19a07e03e0138030010), (53,0x65d0e2835019e0cc06401f009c03f), (54,0xed61c5072035019e0c105f02ec0fc07c), (58,0x3811abc2c00e004001f80f207203881b80a804e0248114060020), (59,0xdda68732e98d438a0c105f01f80f807903881b809c04902080fc052010), (60,0xc681c5064013807e010), (61,0x6350e2835015e079034016009c03f0148060020008)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1742 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1742 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1742 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1742 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1742 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1742 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1742 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1742 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1742 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1742 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1742 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1742 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1742 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1742 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1742 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1742 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1742 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1742 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1742 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1742 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1742 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1742 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1742 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1742 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1742 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1742 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1742 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1742 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1742 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1742 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1742 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1742 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1742 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1742 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1742 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1742 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1742 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1742 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1742 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1742 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1742 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1742 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1742 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1742 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1742 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1742 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1742 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1742 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1742 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1742 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1742 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1742 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1742 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1742 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1742 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1742 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1742 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1742 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1742 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1742 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1742 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1742 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1742 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1742 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1742 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1742 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1742 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1742 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1742 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1742 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1742 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1742 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1742 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1742 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1742 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1742 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1742 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1742 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1742 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1742 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1742 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1742 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1742 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1742 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1742 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1742 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1742 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1742 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1742 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1742 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1742 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1742 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1742 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1742 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1742 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1742 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1742 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1742 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1742 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1742 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1742 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1742 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1742 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1742 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1742 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1742 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1742 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1742 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1742 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1742 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1742 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1742 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1742 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1742 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1742 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1742 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1742 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1742 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1742 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1742 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1742 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1742 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1742 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1742 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1742 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1742 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1742 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1742 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1742 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1742 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1742 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1742 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1742 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1742 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1742 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1742 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1742 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1742 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1742 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1742 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1742 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1742 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1742 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1742 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1742 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1742 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1742 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1742 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1742 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1742 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1742 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1742 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1742 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1742 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1742 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1742 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1742 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1742 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1742 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1742 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1742 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1742 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1742 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 59, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1742 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10491) : outRef i%2≠0 → outRef i/2<1742 ∧ newAt (outRef i/2)=i := by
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
    · by_cases he123_143 : i<9152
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
          · by_cases he138_140 : i<8960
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
      · by_cases he143_153 : i<9792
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
          · by_cases he148_150 : i<9600
            · by_cases he148_149 : i<9536
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · by_cases he151_152 : i<9728
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
        · by_cases he153_158 : i<10112
          · by_cases he153_155 : i<9920
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
            · by_cases he155_156 : i<9984
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
              · by_cases he156_157 : i<10048
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
                · have h := routePg157 ⟨i-10048,by omega⟩
                  rw [show 10048+(i-10048)=i by omega] at h
                  exact h
          · by_cases he158_161 : i<10304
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10491 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10491 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10491 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10491 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10491 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10491 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10491 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10491 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10491 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10491 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10491 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10491 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10491 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10491 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10491 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10491 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10491 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10491 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10491 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10491 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10491 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10491 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10491 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10491 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10491 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10491 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10491 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 14, newAt (1728+i.val)<10491 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1742) : newAt i<10491 → wantedMask (newAt i)=get4 s23 i := by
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
    · by_cases he21_24 : i<1536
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
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
