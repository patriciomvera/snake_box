import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x31ccc6c31adc9f6c64c6e6c71cc2ac05b166dcdc091765b70ae2db156a75acaac22b82adf2b72ada2b5aad26b3caca8ce733889f929451fa29205cd11e53720f0936e0f0136b47d822e47b422b11d0cdd0ec0cd80eb8cd40c8ca440870a370868a33abd01f70e1838511dc14b04f01e3 else 0x6811a05682eb92ae458626191872618d871ae41cdd76b5cda73717475d4d756ae3dc6e71bdc71769ebb7aed6b99545d51654b9c3854a544d6e1d44151293324cc53406c9d33875edb254cedb24766ab8e7185c637352bb3ac32afa3de8f903decf8eac2db763984e533968e5faec4c62) else (if page < 3 then 0x272089317904890f3433908ec1a0aae292fa2ce8bca0ba7ec9fd677d9dfa66299a6a479812a2ea8a2a2b9572562a7e29fa909a42990ae42582e69d6809e9bd95cd88362017655da176287860b48d7a3888e7258d87262dc8b762d88b5e1af895625789462507f0a19c850e13e67dd9f8 else (if page < 4 then 0x2b9cae62b94ae42b8cae22b84adf2b68ad92b5cac62b04aba2ad8aa12a48a7b29e4a7624e493724c892c24a8919243890d240490023548d4796de577941e38786de177751dc376eddaf768dd8a7579d1473f5cf1737dccc72b5c756ca5536513d3824d092084684f973990cef31e0a59 else 0x441110243e10f743b90ed3bf0ef73bd4ef43bb8eea3b50ea63a8cea23a84ea03a54e933a48e8f3a2ce823a00e7f39f0e7839d8d9e366cd97363cd8d3618d8535dcd7535d0d4b3520d4534f8d3b34e4d3234b0d2433e4cf433c4b3d2ce4b372cd8b352cd0b302cb4b272c98b192c60b17))) else (if page < 8 then (if page < 6 then 0xb026bf86e5db576bf5afc6b8d4b252c54a4528d4a15271496525548c522948652153ea4fa53e74f953e44f8d3e24f753db4f593d24f413c84f1d3c54e513934e493914e392a04a7d29d4a652984a5d2954a5128f4a2d28a4a252884a1927f49f924b4921247490d222488521e44cd120 else (if page < 7 then 0x7609e137829e08781ddb87665d7a44c512d76e512c7685d9d44add7d75e4cea33b1ceb7399cc1727893824c1cef24bdcca7311ca972881285bec9c746809bb4648186463918c43c90e8439c9b7059c9b023788cd23303870dc836d07f81fa07d41e50778149051813523e03bc0e74184 else 0x4a91d4f7211c003698b467641b6a77f41b76c2de2b78c4000608688e5bd5e56792ec00affebf7afdabf5afcebf2afc6bf0afbebeeafb6beb329c9dd324c9ee53409df47017a057baa6eab1aad89b9aac2aafa59da9eea64a3f65ec9f5653d9daa44f9ba28ed80526e09b6dca872adcaa)) else (if page < 9 then 0x5c94b7610297525d2804462b4060475516190f951fa1f854488919407596bfc6b152ae8ae909807c003a37dd60154815d05cb9d664d180092854b5557e5b4f4420e2a3221b9164294019ddebf93194006425005022bc013437d0de43508c422e08b600900230088021005899b52dd3f0 else (if page < 10 then 0x2951797577096241e03be0e811662614004069c1a86e406bd1af02fa5e89af862dcd7b013d07d421d07b450916310d043e5e717aa13d95fb57c04eb155c2922c5662a25c1fd0924669fa5f29817ec66d4890e719848c1d173ca9699315cd0112669b849e0e683c20c09a660ea88a6a9a else 0x71f4f9b4fc52a552e1b0c7005b6b6db13f24a99c0275394b96c3523248cc2bd0f1cf21323cbb571edcb6721d8b0a4789cf10214986a211550edc9f1062d8a437491bd46b9d1561bc96d61c0b545e3d360478518128a897507ee56b43ea234843a1b9a46637385d4feb3e601b225057a5)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x90bdcff77e41750528c35292d1c4759115f5762bfd44e50742839168278508d6164bf047f91fd0bf537c7201d4d3e1d4483cb1c2b7fc9d950b4c8dc00c113a449ac010a45d6371da02f44e11c124f1e0cb010f9a71e1d5f71f251d734c52f46fc42e41789f09a689e59a701fc0bb8bc0 else (if page < 13 then 0x5f54104d38e0a00acddc32b91954bbc2242eb114e10804fb0e98c275e389525d0d85f25814234ca82234a6cf822f752be2d41e489de5df12aacb333424a8924d1deb4a714ac44f0f162274af800f4511338c5462e903bd4bd0061500d83f06c4f4406b09800dc516b5d54190507c9a5 else 0x2d35dfba9f22465cdd2f57580951a8c0dcea07e4598a38e0467a411c3e649d7190d0779949c86a5e88f50e88f013bc8b4871e9b683c1cda843950e6399a6d18c6d4e757b1e0e23dd06f08a5799759c2132a4eaa52ed89a6871844656e42ca75a416c14e114330049d10b194bd2e40431)) else (if page < 15 then 0x67fd1ba31c231f67c0ba64bc57455025e2f778dde43bfa37b3be0d9a74b0e8674c660b42841ae5e90f3406242344bd89ec307934ca4f66195c8406784c52a20194b38529603f7b761ef7b7c8cb79860d013e18504cf4be44688e652874973745dbbb6804fe1542144462a0424279e167 else (if page < 16 then 0x5145a40294c4238c94e4519397425d45dfa77e1d7206d245816042a4766ebfa6090b953001080160d0662fa0b4f03f0f0e246971f5c3268641e42cb06e09d33c914d831f532407d8be63cb41f90e055bb05c59d525c4c815d0573f7b19305393c98a6750c2d3bccd950ea49e90df621a else 0x891402f00d6a61a0c6664a901e067816a419996a4da9d282b997aa5daae8cbe5be4ff595e167fb01eab38da694a2ea893e9f64e3431f0f3643c535943c18a24d4550698558dc9e354e83d563dc2a104f00a59a078d1655b61ad4d6470a8fb16f68eaa40cbeb27acbea00f05fc691d2b1))) else (if page < 20 then (if page < 18 then 0x262d37a4919c790bac42d57a9c9061851372fa4caf457a8b772ee2d22eee3e22624f810fcda4c6935a485cb51705c20f835114d1244c0529769abea38d9c8373a0c76afa513d39280374ce95cf64253775e5a37075b978da56234b6f2e7f71891d62643a390a8aa386983e3f7887a37d else (if page < 19 then 0x1965bcc3d18a8317fea005eacf506860bba6840fb438083513a24b3f4facd9f77a9d4b78a9d4c4e60ccf791c03b81ed13b74d0b45236c211253c1f4072931d5d7a1f9239de0d514a5ef97b51572408911246ccac2e1696777f0a494b1d7955e85d587544f8ba25c23c30d0c5d8e90cd7 else 0x75d45806895fea7f317138ab99e5687639a4531171614d1c7609986a01a0a0101989c6373017e03f427b2fdd1529fcd3436c7e31c91e0c284b8d827947e5f35d4003f0b30e1f3e7406f998da2c345c17c2790e0d23758522d2cb5b48968b968ca07c26929ec84506020fe80024c65061)) else (if page < 21 then 0x297ce3c3454de43700dcd303178a3830df32f5cf423cfd00a195553b5328dc536f0dc13794dae37c0db737c4bd82f54bd63755a065615597562158c6789a6668ece2f50dd42c8eecb923dd4382018c22142a915a54f54d55e2e36f57fd58f4c012e853b60db452d4c2688141287c584d else (if page < 22 then 0x378cb7536b0bae36ad5072d74cb12eccdbf30e8cb239d0e565300e0836b4ea9344c1cb187cdca18ecb704c10bd13cf863a3798dbb2e44e1c32594bb53054c72a04a8237ec89c14fcf11372cbd405d0de9564549f542cbe036d46543d34db63788f3a3c48f3b3aa0f4077dcf43469d4c5 else 0xb028db837acdc72a30b685684e3b71fd6fe609636b3170b5f2f48f412f40dba3720db92f4ca782f3cde838e8dc63c7cbcb38e4dfa3a78f702f30d143908def3710b6f29a0be1)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xaf5ebd7045c5e7231899c6b98a80af5ebd740fcbe7527ce1976bcb8d2a04c7eaf5ebd7af5cc94af5ebd7af5ebd7af5cb9c01b6bd730aebd7af5ddd62e3ebd701aabd7af5cc264dc061f4ecabd7af5ebd7af5c45d2e3abd7070cc7faf5d3e42dc2bd732ad6c8af5ebd7385149c0001563 else 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5cda82e6d480448abd7187abd72586bd71792bd72e7ebd730babd7af5ebd7af5d55faf5ebd74f6949597de886378abd72f9abd72a0abd72e19e0536d53dbaf5cf99308149a2ea897106f4b943c5cb52) else (if page < 3 then 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5d499af5ebd7af5ebd73e68b73af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7342abd7af5ebd7af5ebd74b02bd7af5ebd7af5ebd72f22bd7af5d494af5ebd7af5ebd7af5ebd7 else (if page < 4 then 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd78dd2bd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7 else 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5e39baf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd75262bd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ccb7af5ebd7))) else (if page < 8 then (if page < 6 then 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7 else (if page < 7 then 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7 else 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd72ff6bd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7)) else (if page < 9 then 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7522abd7af5ebd7af5ebd7af5ebd7af5dc42af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7 else (if page < 10 then 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd75d66bd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd752e6bd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7 else 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7 else (if page < 13 then 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5d496af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7 else 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7)) else (if page < 15 then 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7 else (if page < 16 then 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5cc7daf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7 else 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7))) else (if page < 20 then (if page < 18 then 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7 else (if page < 19 then 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7 else 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7)) else (if page < 21 then 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7784ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7 else (if page < 22 then 0xaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ce3eaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7 else 0x2bd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x3c81840b2019f205902a8067081640aa019f206102c8157081640aa049f205902b8067c81640ae049f206102c815ea210de20610288127881840a204de2061028813e8813c08e00fc205d028813692141c20590288126c8144092045b2051024811e8e10fa084ee82137a084be8212da084a68211fa0847682119bb03d80ec0377603b015806e6c07601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02f780ac04e00fb4056025006eb01d80bc057d80bc05600bd603b01680afb01680ac017d80bc05a02bce037017809f7017809c00f9c06e029013ee029013801ee807403600db603b00f806fb00f806c0176c07601d00df601d00d802fb00f807403764032015004d701b807c02fb807c02e007ae03700c805f700c805c00fb807c032017878426f00f803c00f3c03e00f005de01f007802e680b403a00d9a02d0068016900c802400b48064012007,0xa8a0a5c0a2e0a0009d209a409760948091a090408d608a8087a084c081e080807da07ac077e07680752073c0726071006fa06e406ce06b80689065a05f605c705980569053c050f04e104b404860459042c03fe03d103a303760348031a02ed02bf029202650237020901dc01ae01810154013e011100e300b60088005a002d0000) else (0x1020790388106040fa071020c081f40f2041bf8506fa141f606b02d80eff81ec0b603bfe07b03580efe81ec0b603bfa07b03580eef21418103c81d40b30207903a81a7c81dc0d2059f207703a8167c81dc0ae037f207703380dff81e40ee037b88507881b40d2051e206f0348147881bc0da051e206f03681a6de159b78546de145fe06f02780bf881bc09e02ffe07103780bff81c40de04fe206f03380bfe81c40da02dfa0710368137881b40ca02de206d03580b7c81a4092029e206902480a7c81c40d2029f20710348127881a40ca029f20710348197c81a40ce049e206903380a7881a40ce049f2071034819ec2141c205d02c81470817c0ba051c205f02e8166be151af843ebe109be05b027807ff81840be01fc205f027807f0817c0b601fae843fe81740aa04dfa06102e80770817409a01dc205d02a8077081740b601dac8547c8164092019,0xa4d0a1e09ef09c009aa099409660938090a08dc08ae08980869083a080c07de07b007820754073e071006e206b406860670065a0644061605e805ba058c055e0530050204d404a60478044a041c03ee03c0039203640336030802da02c402960268023a0224020e01f801ca019c016e0140012a00fc00ce00a000720044002e0000)) else (if page < 3 then (0x9500ac880463c01f1a00d8b005c480261c00f0a0058083fc1fa0e1ff07e83ec177fe0f706b82dffc1ee0e705bff83bc19e0affd076833415bfa0ed07282b7a41ca0c9054f4839c1920a9ff06f833c13ffe0e106f827ffc1c20df067f0837419a09dfd070837419bc20dd06a8337841ba0db066f08364192099e106c8354133c20d906a8327841b20d7064f08344192091e10688334123c20d106782474419e0c9048e7832418e087d7067832418f9a0c906282179419a0c9062fd02f81780bb05902a8135f60bb04d80eeec15609b01dfb82dc12e037f705b829c06f6e0a704b80deec15a0ab045db82bc14e087e10508264123c20a104e82478414209f048ed82ec13e09bbb04e826c117620af048823f3c15e091047e7827c12208faf04f824411f5e091047822ec415a091046e682b412208dcd04e824411b5a09d04882367412208d042ce824411a08bc90548244113920990488226040e2061020c081e40c2041,0xb180b030aee0ad90ac40aaf0a9a0a850a700a400a1109e209b309840955092608f708c80899086a083b080c07dd07ae077f0750072106f206c3069406650636060705d805a9057a054b04f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 4 then (0x7f02b813007e0170063f015c09803e00b8031f00ae04c01e005c018ae04c01cc05c018f005702600e002e00c7002b813006001700633815c09802700b8031900ae04c012005c018fc05602600f802c00c7c02b01300780160063c015809803800b0031e00a804c01c0050018c8054026009002800c5702a013002e0140063e01300780118063c013c09803800780315009e04c00a003c018f804e02600f001c00c78027013007000e0063801380980300070031fc0f803f01e0027fc0f003f01c0027f00e003c0180027f00ce03c0138027f00c803c0120027f00ae03c00b8027f00ac03c00b0027e00ac03800b0027f00a803c00a0027e00a803800a0027f009803c0060027e0098038006002701040ff81fff40fbf607bf703bfa81d7bc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f540aba2051c9024d780beb405b5602ba9014d3809e9404b3e01f9d00ecd806e640332e017,0xb0b0ac20a790a3009f409ab0962091908d00887083e07f507ac0763071a06de0695064c060305ba0571053504f904bd04810445040903cd03910355031902dd02a1028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x3e015c078017008f8015c060017008fe0158078016008fc0158070016008fe0150078014008fc0150070014008ff81f009e03f01e003dfc0f004f01f80e001ef807802780f007000f7802780e607000f7c038013c078030007bc01c009e038018003df00c804f01e009001efc05702780f802e00f7802b813c070017007b8015c09e03000b803d9c0ae04f013805c01ecc057027809802e00f7c02b013c078016007bc015809e03800b003dc00ac04f018005801ec8056027809002c00f5702b013c02e016007be015009e03c00a003de00a804f01c005001ee005402780c002800f6402a013c048014007ab815009e01700a003d580a804f00b005001efe07c02700fc07800e7c02700f007300e7c03c01380780380073e01c009c03c0180039e00e004e01c00c001cf806702700f004e00e7803381380700270073e019009c03c0120039e00c804e01c009001ce006402700c004800e7c02b813807801700738015c09c03000b8039900ae04e012005c01cf805602700f002c00e7802b013807001600738015809c03000b00395c0ac04e00b805801cf005402700e002800e5702a013802e01400732013c09c02400780395c09e04e00b803c01ca804f027005001e00e7f03e013007e03c0063e01300780398063f81e009803f01c0031f80f004c01f00e0018f807802600f007000c7802600e607000c7c03801300780300063c01c00980380180031f00ce04c01e009c018f006702600e004e00c7c03201300780240063c01900980380120031c00c804c0180090018,0x11be11821146110a10ce10921056100d0fc40f7b0f3f0ef60ead0e640e1b0dd20d890d400cf70cae0c650c1c0bd30b8a0b410af80aaf0a660a1d09d4098b094f090608bd0874082b07e207990750070706be0675062c05e3059a0551050804bf0476042d03e4039b0352031602cd0284023b01ff01b6016d012400db009200490000)))) else (if page < 8 then (if page < 6 then (0x3b51d5f611abfe01c00ce03c018009df00e006601e00c004cfe07003200fc0600247e038019007c0300123e01980c803c0130091fc0f805701f80f002efc07c02b80f80780177f038015c07e03000bbf01c00ae03e018005df00e005701e00c002ef007002b80e00600177c033815c07802700bbc019c0ae038013805df00cc05701e009802ee006602b80c004c0177c032015c07802400bbc01900ae038012005dfc0f805601f80f002cfc07c02b00f80780167c02b00f00730167f03c015807e03800b3f01e00ac03e01c0059f00f005601e00e002cf005601cc0e002cf807002b00f006001678038015807003000b3e019c0ac03c0138059fc0cc05601f809802cf806602b00f004c0167c032015807802400b32015807302400b3801900ac0300120059f00ae05601e005c02cae05601cc05c02cf005702b00e002e0167002b815806001700b32015c0ac02400b8059fc0f805401f80f0028fc07c02a00f80780147c02a00f00730147f03c015007e03800a3f01e00a803e01c0051f00f005401e00e0028fe07002a00fc0600147e038015007c03000a3c01c00a80380180051f00ce05401e009c028f006702a00e004e01470033815006002700a3f81980a803f0130051f00cc05401e0098028f806402a00f00480146402a00e60480147c02b815007801700a3c015c0a803800b8051c00ae054018005c028c805702a009002e0147802b015007001600a3801580a803000b0051900ac0540120058028fe07c01f80f0023f006401c0090023,0x1176115e114610fd10b4106b10220fd90f900f470efe0eb50e6c0e230dda0d910d480cff0cb60c6d0c240bdb0b9f0b560b0d0ac40a880a3f09f609ad0964091b08d20896084d080407c8077f073606ed06a4065b061f05d6058d054404fb04b20469042003d7038e034502fc02b30277022e01e5019c0153010a00c10078003c0000) else (if page < 7 then (0x1e40ea065fa07903afb039f7039f5039fb03781af781a40cfb40d2065e6023d6023e606bce023e6067d6067ca023d6065ce065b604b00ddf02d806fd817c0b77c0ba05bbe05902bdd02c81579804ed804f9816eb804f9815ed815f98156d8156880c402a01300900450024101c80dfa8057a8096500ae50168096d0128017280a404b680a404b5808e7011ca023aa01d00ae402a005e806402bb009dc0275009d600f005ec01a00bf006802e3803c00f3803c00f7007801e7004801fc0120079401a005a803400ba009002c60138c0173005c6005,0x6a10680065f064b06370623060205e105c005ac059805840570055c054805340520050c04eb04ca04a90488046704460432041e040a03f603e203ce03ba03a6034f032e031a030602f302d202b202910271025e024b0238021701f801d901c701b501a30183016401460125010500e600c600a800880069004b0038002500130000) else (0x2fd1744150028e046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04e0072d415fc130018e8071507503980d4066d606870660133ab1d041e0070aa808a043002800da20cba0c802476907e03e00f8078ed60f803c710175c401d71016dc401b76b07f01fbb583f00f9c50ddbc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698aff3a03d00f807803b015006a3c04f01f008003e01a00b4780b205701f008003e01a8f01780b603e01d808003e016b802000e2068030813c06002f8f017807c02000f806802d2e03700f806002f015009af007903b01d00e205801c5c010007103601a00a0030fd07a8357f41ea0e5ef07683afa41ca0a5eb072f383977c1b609bdb06beb8357f417a0bbbd05d8276f41760adb905b8266e416e0a9f405e02e01640a404a7a8297d4173ca0a5042f282b414bca0a9052f50328157e81d40abe40ea055,0xab20a800a4e0a0209d0099e096c092008ee08bc087d084b080c07e707d107bb07a5078f076a0745072d071506fd06e506cd06b5069d0685066d0655063d0625060d05b6055f050804a4044003e90392033b02e402c202a0027e025c02470232021001fb01e601c401a20180015e013c00f300de00c900a700850063004200210000))) else (if page < 9 then (0x17e04001fc0f406102b80f806fc4030815403e01d00cc7007601f00e80640197804001e40e807103380def008003c81c40ce05801bca00e406a03200dc06002d01480480140080025f010007d0398170079c80d406401b80a404e01200500138813602c815c08202696013407803001680a8049ae0c705c0280132094e806ed03881bc0c802fe202cf0008203e01e00e006002f015009804000ef506e028013a08ce2010407fd00dda06a0330193811ac7880c5022cb80dc03e01b80c005e02a014f702f815e0aa053023b801bc0c005f027c13809a04c02580412e01f00dc06002f015003800f5500140060024700c205501d807c03be00e806002e015c0ac0548298148030eac70303881bc0c802fb802000e206e03401340617e04001fc0f407103380f806fd58e0606a03301925807103280f006002d0154e0170088024010007802800c0049b01bc0ce03e01c00dc064016e204780bc04100f80680337004001d40e206e03280c2b807c03001740b40540264b80dc03e01800bc0474103c8154078038019009003bc409b04780ae038013008003e01aaf01f80c005f02e815809d7e04001fc0e606e01f4b00e206501d80bc05be80ec07283241880a9dd86afbc01f40f20710248066600b004401200800340140060027003401800b004f027012208e04600821804c016004001a00a0027203501980c805a02b0150044012e406a033019004401200500180095f03901a80cc0640115740e406a03301900450f03901a80cc06401157c0e405a02b01500250f03901680ac0540094240e405a02b01500255f0110048014006002574044012005001800959011004801400600254404401200500180090d01100480140060025040e803c01c00c8048014c6c5f905700bafd174415802c,0x146113fd13b31369131212bb122311d9116a112010c910801034101e0f940f580f350ef60ede0ebb0e570e0e0d910d2d0cfb0cb10c340be80b910b2d0aee0a970a2809c4096d091608bf0875081107a0074906ff06b5066c0654060a059b051e04c7045803e9039f0355030b02c10277022d01e30199014f010500bb006400320000) else (if page < 10 then (0x17804001e40e805701c005ef008003c81d00be05701c5c010007103601a009e0308c01840ae03701000640296004001840b805702800825c06e01f00c005e026005c700b803c010007402800b9601c40d803b01780b40491c03d816c07802000e805210048014004001200600243809c01e008003c01400687013805c010007802800d5e03f01800be05a02b013aa007002881380980480085400c00510270130090010a401a00b004902301100117804001e40ec07402c00e2b007803001640ac0540245f010007d03d01d00d803cae01800ba05a02a01300390c026007002000d0050012c008003081780b005001058010006102f01700b0020b002000c205c02c01400412803400e006002901300925806c01e00c005a02a0124b007803001680a804800c9601b007803001680900197804001e40e806802c00e2f008003c81d80e806801c4780bc03e010007c02c00eb802000e206e03601a00617004001c40dc06802800c23c03e010007c0340160074b807c03001780a804c00e8c00e004001900b00500115803001640ac0540240063841b80d7068032414009f8e017007802000e8068029a00c5050024411c085f606f03601ae0c604b4001c20de06e03401410107e03e01e00e00604041fc0fc07c03c0181880a404a0230110085f407603a01ca0c40527603701a00cd0620233c01800b105702b0151b00d00648318188088a3019809c048023801af808003e81e80d805cff07d03d81dc0de05f7c03801b20d606a0262f008003c81d80d00589601b006002d0150032000e106e03601a00a0e806c03401920c40446c02e013209604a0223601700a004c8258111a00a00488238118088e106f03701b00d00506c02e014009904a0223b01780ad05502901190007e83e81d80dc,0x145d140613af1358130112aa125311fc11a5114e10f710a010490ff20f9b0f440eed0e960e3f0de80d910d3a0ce30c8c0c350bde0b870b300ad90a820a2b09d4097d092608cf0878082107ca0774071d06d4068b064105f705ad0564051b04d20489044003f603ac0363031a02d00286023c01f301aa0161011800cf0086003d0000) else (0xdd805a02b01531a030015c0ac03601040760380120082e982b005974c150028bf60ae01765f064012344833809da2419804cd5c0cc0265f805600b2fc02a0051ab819c04edb60e003063405700bb4303200917441580a801600a2fd02b015002c01470235784600c205a01b80800320089d01ac0b603e01e00ec017c40bf047810007f02b808003f1e030815c07c037010007c0351802c015406e02000f8067811abc0b405602a70236183540b4056e046af06b81680a97c04001f40f407902e00f2000fd07a03841b60bb8c016006e02000e806402d1c01e008003a01a00c803358033815c04e0177101820419401c40ce03701800a40494101d80c005a02000e802e3c07f02d80ec04001f00b4a00d004901c00c0052005be02000fa06c03081540791c03e815407602000f80765c04f01f00c005e02a0134a00e206501c00c0052026f807001e00d40660320182f808003e81e40d806b01dc7009a03c0100074034014be02000fa07403881ac0771e027810406e01f00d0066f008003c81d80e804901c5040f406e03601ac09402aa081d80dc068033811804d4103a01b00d006502200928207602f01600ae04600b4700b803b010007c03a0149401a0060029007801f5418a0bc05002741352c03600f006002d011f283341780ad05502339c1920b70548290111760a004e825012208b8003fc1fa0f406682ef8419a0bc04e8268123be09e04e026c1158008003081780b805002080f8060020c0036010407603801780b4048020e405a02b008803a015005001a3004901c008003201600a5e010007903b01c40ca038,0x1260122e11ae11891164113f111a10f510d010ab10861061103c10170ff20fcd0f8e0f4f0edc0e850e210dbd0d660d270ce80ca90c520c080bb10b5a0b1b0af80aa10a4a09f3099c094508ee0897084007ea0793073c06e5068e063705e00589053204db0484043a03f103a7035e031502cc0282023901fd0180011000ae00570000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0xe203e4123d58e061c40bf02000fe071032017b5883c00e12808e00f0070030014809804001d00d00165003801800a404c00d002f6a35785040d406602d015807803801900b4033c40a082000fe07101800bc02f2e03881ac07c03b01800bc04dac40d40660324a00e206702080dc052024b802000e2068033818409e030eae6b1d62023b002000e206102e016c09e020e204d80ce05701c00bc02d2c03e81c407602f016809358871023c06102a008003e01a00b7100fe07d0105f010007d038816c09a03be204a023005802480c005202000ce3405702a006e027c6c5d105702a006e027aa802700680280138d015c0ac01d80af6d1abc1c20d904c81580a9ac41c0060e046af03f817c0a801fe806ed03e81b40cc02d9b019c0ae03e01c00dc06402600ff6a35781c40de064027ec032417009904b0217b51abc0fa071036819a5003801800a40460088c016007002000c804fa001c80b405602a0048014006002740376808fb501680ac054011f3e376c6007002000c804c011da8d5e06a03301935783800c005a02b0153d01b80d806a833410bda8d5e02397013c07c03b01800bc05a026e046af009f0235781cfb51c0e8208003081780aa03c01c00c8048020ed407203501980c805a02b0153b51abc0e406a03301935881680ac054e106f037019e0c90500267811abc0f206102d01663c06102d80f807602000f803adc12e03f01c00d406601f00c005e02a01371028208003e818404001d00658010007d03081540a00490104780c205b01f00ec04001f00b7f83841b80d806802823c05e01f00ec04001f00e805bf41c20de06c0340141c409b01d8082029007801e5007103280e006002900471023c07f02d808003e019,0x13b0138d131a12f5126a12131179111510b1107f10280fc40fac0f940f300ed90e820e0f0ddf0d880d170cd80c8c0c4d0c0e0bb50b900b440af80a870a3b09f209a6095c0912089f087a083b082307d9079a074e070506e0067c06570632061a059c053604ea04b80462041603b2032702c3025f01fb01b2014e010500ae00570000) else (if page < 13 then (0xe204b0238030016808003a005be04b010007d03580ec06002d9701c40ce03e01b80c005e02abe047010007d02d80ec04001dc802c014009402400a00300138814102a810404801f00ece80fe06b01f00ec05a01ab801fc0e206502080bc04b7004001c40ce05001780a65003701800a4048019003d8010006102a814003a0199401a006e03001780a40491c02e00ec04001f00e80338811e020807c03401900747009a03b010007403200ba081e40aa03c01900900337803c81d00e206102480e23005801b808003e01900a5e010007d03c81600ae037be02000fa06c030816c0771802c015c06e02000c80538814104001f40ca030016dc00f2071036013c0820298c015c09202000c801efd169c1e00a803800a3811abc0c205f02a007e3006102a80dc03e0199401a006e02f01680a63805c0208074034019e7e0fe07e01f80f9fa0e50668324153cfc1fc0f003f01c2e9027813001e00c55507002600c0018ba409e04e007803974813809800e0063b501a80cc064009f3f07e03c00f8070e820f005401c0051d041e00ae03800bb81808efc11e05d82dc10007f038813c076037010007ef008003c81d00d006002d015009003800c004af015804001e40ec07403001580a803800c460210038014008003a01900b004000c00497047816e06e01b80c005e02000f806801d7c09602ec10007d03880ec06002d00de002000dc04101f00c005e026010003a820bb04001f40d804d02080ec03a0199d04b00f403e01d80c005a024005de02500b704001e40ca03701800a7901a80c8037017809c02400a0025f025808003e81e80e203b01780b6fc08003f81d80dc06b01f00ef901680ac02200c8054014006e2038010007103000c005e01fe406a03300a404a012005001a3806102d80ec04001d00a47807c02000f805801a00b9601c40d603b01800b40497804001fc0f207403400de5806c02280f006002d002dc010007d03881a009e030016d040d206501e00e0064014,0x16a0163c15d81574151014ae1457140013a9135212fb12a4124d11f6119f114810f1109a10430fec0f950f3e0ee70e900e460dfa0dae0d640d1a0cd00c910c550c160bd70b980b590b1a0adb0a9c0a5d0a1e0a06096e08d6084b07c0073506b7063a05bc054b04da046b03fa0396033402d0026e021701c00169011200bb00570000) else (0x11c02680ec04001d00d00678183c00e1c408003fc1fa0de06bfe83b01aa0d00668324119ac428207d03c81840b404101bd04100079038819c06e030014f0303901a80cc0648c012406e02000f80640290007e83e81d60e1066c700aa04501d808003e01de202fc15ffa0ed07282f01700b204a7101bc09f04d025811dc40a082000f206102a80f007002000ee002fc0c2055020f6a357955025c072032013c07c03b01800bc0094104001840aa05001e00e00640240104600b005501c0080032016e202b813c07801700780216004001840bc0550280083880bf04feb107c01840b405902a7101fe0bfc0040013c08203e01e00e004001f009c7807602f010007c02c00baaa0fe04f01f803d5541c009e030007ae80260031da8b4e05a02b0152aa83f819807e0265d004f007ae80270039740b4e022ba45a90115d22d3827804401ed906a82f01700b20526c02e01520a004c8250123dac2fc0fe07c02000fa07101d80dc05f7004001c40dc06502800c35881ce3c05e01f008003e013b002000c205c02c013c0412803c8124060029012001ef008003e81e40d005701c73e03501980c91802c00e004001900a001ee416e09e0140078031c408003fc1f40ee06f4600f205501b808003e019a081b40ca03c01c00c8029c407d02f015e09a045cb00d803c01800b405200cb802000e206e03281140610006802080f80780300148098040008eac70307303900cc064e806c03401940780380190080032016002f02357871023c06102d015004001f0076002000d004101f00f00600290130092f011805b82000f206802c00dc040019e046af08c01840b403700e806402dc40bc04601000790308080032008b704001fc0d604101d80dc06002fc003a010407c032018009003a0198002080ec07002f016809004000c,0x14b1145a143513eb1395132f12cb128c123511eb11941171111b10d1105310170f7d0eff0ea80e510dfa0dd70d8b0d680ceb0c940c550c160bf10bb20b730b4e0b290b040adf0aa00a570a010981092a091208c80871081a07c30791073a06f106a7065005f905af055805010484043803af032f02b2023401c1015000e000700000))) else (if page < 15 then (0x2f007903b01c40ca0419401c40ca041014809b5783800f205a02c80677015a0a004e82501237c03e81e40d805b020c700c205b01d8074033c409701c40d602f014de00fa079030815c06fc409701c40ce02f016f3f07f03e00fc078aaa0f807801e00e1cfc1f00f003c01c3a083e013c07800f71015e09f04e8246aa83c013c07000f55507802700e001caaa0f007001c00c155415009e014007b5783800e60608003841bc0d80680277b587101fc0fc0105d0016809402400a0035e010007903b01b40ca0389d01ac0b603e01e00ec05401fbf05540e2024404a005e204b80dc04f01800bc00f7809402000f206701b80c0053740aaa13a08f016c07c03c01d808003e016e205e023008003c81a00c202000cf032fc04b81e00e806002e015c0ac053029009e03e01b80c005e02afd07d03941b80cd05e7e83801b00d506683241800a104f5f80fe079038817809e03e01bdd004c00dc04401700500132412208a044d5507e02a00f8028afc03700c805c014004ba455507802600e0018aaa0e0057018005d5a091046821a7c12208f0426803341520a004882381199e0910478212bf1554025140860427803401800ae054028012208e0444780c205e02080f803e0160075d008e027813809802e0104077d00dda07103501a4053c408f01840b601f00cdfa2e882b0150025ba411c04f027013006102d80ec04001ee204d80d206701f00e002d1c02680ec04001f00e80535783800d40660320183b81bc0d0067833413608b0275e010007903981a0083c40a001040780300107030b803f81e006c034010405fda8d5e07203881b40cc02dbe02000fa07103281700791c030816c07602000e8033811abc23c06102a00f807601f00e805b880de068033c1980c604e826c11c08a,0x144213f813ae1362131912cf1285123b11f111a71168112910ea10ab106e102f0ff00fb10f720f400ef60eb70e6b0e140db00d640d0d0ca90c1c0bab0ad00a870a1709b3095a092b08ec08a00854081507e607b707610732070d06eb067b061705b10565051b04dc045c040503ae036202ff02b5026b020501ac015500fe007e0000) else (if page < 16 then (0xb803f01f00f006402b810007802780c005dda8dda0f0070020408374013c09801b805f8805c02080c005a02000e80338419209904b02475885e01fa0fa07602f0100079030817c0ba05401c0077880fc04f01f00f001e0086af0bc038010007903881a80c806002d015806fac42f00f804001d00e206a03200dfb51bb41e0070ed46af07801c358871028207d03c81c40c955038812808c00e00600290100064014006e506282f01700b204a5f825c0bb05b82000fe06e01f00ec06e030017803ae8046013809801c008002c008f806402a00e2069033f6a3a09abef808003e81e40be05b01e00ef811abcaa81c408e04600c203c01480740338008003c815c08203e01e00dc040019e046af0b002000f607703081780a0020eac70309701c40c803b01b80c005e00ed6216004001e40e206102f014009a020bc046016e08003c816006e0250100066000b804101f00f006001d00d0066aa071028203c01800bc04001f0027102fc11e03f81c40bc027010007fb5071026c07f035019007002f009df810007f038815c09e03e01bdf810007f03c816c09e03b01bfe83841ae0d4068033c1920a0b001e40e206102d81600a0020c004001a008202d014808001155025806c01d80c005a00c0035040d004901800a404001900b7102fc11e04001fc0b602000ff102fc12e04001fc0ce030017eec0e205040c205a00f8074035c40bc01e40e205802080f80538004101f00c003a019007801e000f204901800a404802000cf1026c07902b80e004c01f9400dc060029012003c00f1c01d808003a014007802ee0080038819c09e04901846006e029010007c032005be01f40e807103081340831c03e818404001d00d00523806102a80f004001d00d5e010007f03c81840aa037bc02000fe07902c015406fbc0bb05b828013e08e0427101000790328104060029be01f40e8071026810403bc403f81e40ca0410100052f807d03a01c40b804d020ca00e204901800b4052019f004f01c00d4066032007bc013807003501980c801ce2047805e02000f80640171e03f818407601f00e805b8811e010007c03200e005f101fa0ec06e02b413608c,0x1898180d17c11782171e16e2162e15d7153d14ca14981466140d138013371292122c11e311be115a10cd10500fd00f500ed00e520de20d6f0cfe0c8b0c270bc30b600afc0a990a3309cf096b090708a1083d07da0777072006c90672061b05c4056d051604bf0468041103bb0364030d02b6025f020801b2015c010500ae00570000) else (0x7603981b80cf0668324119e007203801680ac054009002800c004d5e07203501980c80220050018009fe0e106f8353fc1de0e4057f0837c1a809fe106f835019fd5c0e5da8e82072ff06f835019ffe0df06a027ffc1de0e4067fe83841ba0d6ef072033c15fbe0d4067827f681ac0d4ea07303938813a03681ac07c01abc02000fa079037819c070037e205c02c013a04001c40d606102d814007c0300107101fe0eb05e02bc135c4019f6839ff101fe0fd07b03878419a0b00578264123fa0fa07a03b01c20bcd621c406002000fe079038810403a019dd8013fd07d03d01b80cd05e02b78813a03f816c05401d8f01840ae03e01b807c03a01a9d01f40b603e01d80a803f2803c81c4070030014808f8813a02e816c07c02a940124070030014808ef808003e81e80f204d01e5fa2e884b01580a802680f006002ae2030010007f038817808202fe203fc1fa0e106f02778803dfd07503981780b005682aafc08003f81e80f207101f00dc05f7e03f81e80f206101f00dc03fc405682a41237481aa09500e00623c03e01d808003e01d00b003b0010004101e00dc03e01900a0023f01f00e004081c4083c404e8264123b40d906482678181f40f606603200efa01bb438812e03c81dc0dc06401800bf8812e03700c005e02d0137f83f41e80ec06e02f0177740aa81c408c016007002f010006402c00fff07c03bc19e0c005cff83f41ec0e106f02f8177740aa81c4094047023009c04c00f007003001580a40400198f02ec07c03b01780ac04e02000f805b880c004001e40b004101380800335f838811e01f008003e0190070018009c4064026009001e00e0060021cfc1f80f807802040838d8bf212e077839019e03e01b80c0054029,0x13cb137512f812851256122711f811c911b1118c115d112e10ff10d010a110721050102e0fe40f800edb0e910e7b0e630e260ddd0d940d140cfc0ca60c5c0bf80ba10b4a0b000ab60a5f09ec0988093e092808d2086107fd07cd078e072a06ba06710641061205c6054604ef0499040c03c3036d02ac022e01bd013d00d9008d0000)))) else (if page < 20 then (if page < 18 then (0x2e807102380c004c82440b805b0100052e882b815806b01d80af880f807002440f006001700a3e01e00ea06a03481980b405602a76a357871025c12803880bc052008e046af0e204700c205c02b008003a00ce0617004001fc0f207203881a80c805001870235787102f817804001f40f206102a5f010007d03c81840b603baa8023e205e023008003c818404a02000cf1027407f03580b4035c40bc04a010007903881600600290127e83dc1ea0ea06d02df811abc0fa06102e815b880ee06f034019e0c60476b10e204781c20c003c810404001f00cf1015e0a9048dd008e027813804d01d80800296004001840b8058028007e3803c010007402600ced60fc07c0204083dac1fc0f804081079f83f81f00f004081075885f82f00fe078038010007903200f806f2c03781ac07803001680935885040fa0790308104076037d6206102f815003fda8198071036819805b7403880e100f0073b503c00e0023e204b823c07b01800bc04001f0076b103c81c40d4069d625d02aadf010007d03c81c40c203c01680775883841b20c902b01538817e04001fc0f205d02deaf2e815541c007902c8067b51abcba0555e7c023be01f40f407903080f003bda8aaa06a033019004400a00300135783e00e206a03481980537004001c40d00650308134061c40bf02000fe07903881ac07d7004001c40d606801800aef008003c81d80c205501c7e83841bc0d706802641237e41fc0ae03881bc0c9d00dda17804001e40ec06a0308124071c408003fc1fa0cf06682fb880c004f8264123dc0e406f03501a00cf064823809dfa0ed07302b6e8071003c01c0087032e815540d406603275734385f819c08003f80fa000e106682ec13a091e106e835819bac0cd05d828013a091e106e835813bc405782b4123c20d605d828013a08ce2027c13a091,0x14f21472142613c2135312e0126011d3115310fc10e4107310290fab0f620f160ebf0e3f0e0f0da90d520d080cc90c8a0c3e0bb10b5a0af40ab50a690a2a09f809870948092308b20866080f07b60784076c071506a2064905e50581052a04d3047d043103b1035a031d02ad027e023f01f3019a0150012100d800a9007900300000) else (if page < 19 then (0xe205041e00cc0380130040010ff07203501a00cf064823809d7e04001fc0f207103080dc05e01fba01c40488070031c407802b80e002e00e0060021c20da06c8327b587102f00fd07082000f207403400e3880f8078038015c08003c018006001fdda1c40700244102041e2030010007f03c816008202000f8066040fe041e201b00ca04101780b40418d0aa814105702b00dc03e01d80dc06002000ed540e204a023003801800a40400190055540e203e01e009103c01c008203e01800a403d748afe0f804c01e00317e8aaa0f805601e0059748aaa0f804e01e0039740aaa0fc07801f00e1abcba05550700182e815541f80f803e01e3b51740aaa0e00306340e2024405c02ce2050410007f03b01ac035dac3880f407081f80f9c409d04240fe07c03001740a804c011007401a00600267832416e0a604c823810fda8dda023ba055507c03800f0060ed46af2e915541300188c012407002000c804e5c11801f00e006002f0150080032014003d540a080f807603801800bc05a02000e80640291801c0080032014007801eaa050407603001680a804001d0035e010007d03c81d80e2038014ff83dc1c80be05d82dc15e08e01bfe838417809d04d02441191c02e00f004001d009f5635781cee016e04001f80e206c03501a00cc0300177f83f41e80e606682ec13bfe0fd072833417609d9401e40ce03701800a4049d0038814103f819007c02d014804f57871028208003c81c40a003e01c00c005a013e205c026c080038819c0a003e01c00c0027c40b804e8100071035814007c030016806b5887102f008003e81e407802000e8066000ff07d03e01ce0de06b02fbb51cfc1e0070e205e025008003c81c4052017ed46af0bc04b02500b704001e40e203b01b80c005a029bc02000f206803081540717804001e40e605801c7403811abc38817c0bc02000fa079030f0235787102f817804001f40f206c030f0235783800be05400fc001fe0ee072037817c0bb05bdd02aa801f1a1740aa81c40a0827012204101580671a174038814104e02440ba05b0208067841bc0dc06c032413e091f007203001640ac05402400ec03a01b,0x188c182817c51754171516b1168216021584153814ba1498144113a71327128d124111f511a9115d111e10d2109310540ffd0fb10eff0ea90e840e380dec0da20d170c7d0c260bb30b4f0adf0a890a3f0a1a098f093908f008990826078c0701067605f60592056004fc044803f103a7032702a7025b01f701d2015200d2007c0000) else (0x1ac438814107f83840e2064d6212e078019007c03b01b80c005e00ee7e1c407c03c01c20d0050027c102041d806b034019c0c9062024410ba00a5050024411c085e106a834019e0bb05b82c814009f0488238076037e203841a80a004f823b2f850419c08002f0150083cfc3880f8078038414009f04d0204083c406a033c14009f048d5406002000d806802080f806002d01480925807b03580f006002d0125f00fa07903781ac08203bed61c40a083f81f008003700f806002f0137030be03f010007903601980c803c01df030be03f010007903901b00cc06401ddd00e2030012202200b8028009dac38813607f03e007c02600b57e01b807c02e00a0025d00e203840aa0158f03841b80d006482e013209101f00ec04001f00ec700c205b01d808003a005ed46af2e807101f80f8078010406002f010007c009740388118012808003801000471010007902480a404001994012408203701780a4049c407f83f41c20add5c1c4097033815c0a8048810407c02c0156ed07c03c01c007002c8127841920b80500264128091e106a82dc14009904b76a357955028207103701a807c03801800bc05202600ce002f015a08c04001c40ce04101f00f007603701800bc053ac0d0e17c07082ec15a0a004e824410007d03d01e407803b8003841bc0d00668280133fe0fd07a038417609dba011804f027013005801beaf0e204e823c07203681980c805a02b015007c02000f8064024006002710100079038810406002901000238817c08e02000fa06c02e008003bc40b004d810006102e015c08202601076a2e815543881410350198070030014809804400a0027102000ff072033c13fbb4ba01c407802b4102041d625d00e204781c20790208080039c40a081d007002000f807400b5e08f01f80c005a02b00f807602000f807402d74038811e07081e40b205701f008003b74038814107082000f807903601a80980410180074034013be01f40f206c0358104077c40a0838418007902080c004602000e8068033abcba05550e205040f20410100074036019e203e015e09103c00b0051c408003fc1fa0e507082df7687101f00f007282dc102041cf06482dc15e099047021e8208003881940a003c01c00c8060014f807b83c01d20e40647283241700b70548298111c407f03e00fc07800e0060021c408e008003e01d00a00324008803001200800280120060026b10bc02000f207103401840b4037014f102820f006601c0098020,0x1c2d1bd41b541ad41a711a281984193a18e118611817178a173316dc164f15cf154f14e91483143713f8135312fc125511ef1198114111041077101e0fc80f7f0ecb0e0d0d4c0cf50cac0c530b6b0afa0a890a0b0957090d08b4084107dd074506c5060405ad05150488043103da0374031e02a002570201019d014600d700570000))) else (if page < 21 then (0xba41c404f024403c01c00c5d107803901c20c80570244100079038810406002f00edd00e20384122078024810406002f00f8072e815541e00e1057028013209103c013809204101800bc03e01dafc5550e205041e00e1067830015c0a004c824407c030017808003e01d8f03841be0cf05b828013203e01d808003e01de205041000790340124040019bc02000f206802a81240711c07c03c01c20d8068030014007202f81680ac05402700f004001de046af2e8155438814107c0384100079038812407c03800f8076fc155038809102080c005e01f00cf10100071027810406002f00ff403811abc38808003c81840b0054024810406002f00ff023578504100079038818409203801b8082e887101f008003881840a804e024810406002f00f80438185e02e00f804001c40c204901c00dc06174438814107803901900c0057024410007102400c005fc08d5e14104001840b003e01d80dc04001f00edf82aa071028209101c00c005e02000f8076bf071028205c01800bc04001f00ee5d2e807101f00c804001c40c204e02080c005e01f00ef6a2bf071028207c03c01a80cc06402a00e006002f011008003e01de046af0e202000c205002080c003e01dbf05e02e016005d82000f207103081580a804e02480e006e030017808003e01dd5e6342e8071015c09104001e40e206102f010406001f00edd00e203e01c00c805702000e2041018007c0337403880f8070032010007102080c005e01f00ceaf2e807101f00e004001c4082030017807c033ac42c00f807002000e204f010007c03bac438814107f83c01c208003881078808003881b80d804902080c32e97403880c804f027013008002080c31a03c01900ae04f0270130091040018009c04101865d2e883c01c20cc06402b8122080027810406174038811e04f027013004f020f141e0091020ff03e01e00e004081065807102680c005a02900edf00fa079038817008202d8003881b80c204d02080f807002dff07083701b00cf050024757955025812807001c40c806001d80c005a02900e80675783800be054027807e3803c010007403200f005dfa2e8955025011805602a0070030010006402800a00260010407c030013807403200782021d5e1c40bc04a016e0af050026412208003c81d80e206a03400e00600290126af2e885e025c12807002b815008003c81c40c004101f00ec06e030e806ed0e204b80f2077036819006002fed61c40bc03e01c208003881a00b004901c7f83f41c20cf04c8246e987102820b7056824410007903880c2e887101c00c005682741220800388180082030ed66b10e205041c20b704001e40e203e01800a75887102820b704001e40e203001780a7b585f81c20dc06c034014008003c813c06e02fd005802bc14009d0488223581a1c25812807c034014009d04882380e204101e00ec06e03001680a4049dacd5e1c40bf05e02e00f807803841000760278124070030017f3f07c03c01c20de068028013a081020eb10e205041c20d005002000f207102080f806002df0068030015c0ac050024411c08cbf02000fe07102d813c08203b,0x2384232b227721ea211c20341f9c1f381ee11e081d3a1cc71c631baf1b221a6e19e1192d18931806179316df16041584148413c31329128f11f511751102109e101e0f770edd0e770e470dfe0da70d500ce00c8a0bd60b8a0b330a7f0a1c0a080913083807b8072b06e2066205c8052e04ae041403be02c901fb017b00d400640000) else (if page < 22 then (0x3c01c20c905702440f207102080c005c01f00ef1028205b020807c03a019e202b813c09104001e00e206102d810406002f00f00778814104f02440f0071037019c07c03801800bc03c019e2050415c09e04881e00e2064030816807c03801800bc04001e00ee362e887102820ae04881c40ca041017f101c009104001e00e205a02080c005e01f00e00678808003881ac0a004101800bc0354105e0274122080030815c07c037010007c033c40a0832412208003c01840b603e01800bc04001f00eeaf0e2038010007903881840b404101800bc0333a035816c07c03c01d80bc035c40a083f013c09104001f00e4071033019006002f012007ac008003881840b00570278077ab1c0c2f012e07f83a01c80cf06482dc10007903881980c803e01d80e006002fe066b034387102820ff07e839019e0c904c824410007903881980c20380100077880e0057027812208003c81c40c004101800bc03c01df007002b813c09104001f40f207102080c005e01ee2050410007c03c81c40c205a02b8138090038017808003e01ce2050410007c03c81d80e206a03381900ac04e02400c005e026003710100079038818409004101800bc03e0190085041920b804c82200c205b01f00ec04001f00ef6a2aa871010007903881840b404101800bc03e01d0084600f206101b807c03a019aa81c404001e40e206a03301680ac05402080c0053abc3880e004001e40e205a02080c005e01f00cdd00e2024410007d03c81c40c204802080c005e01fe2050410007d03c81c40c204c01c00c005e02000f8074021c4070832413c09104001f00f004e02080c005e01f00edfa2e8955038814104880e006002f010007c03bc40a0815c08202600e80678814104001f40aa02000edd00e2050413c09c04c01f80f006002d015009c048020807c035da8c6c5d10a082dc15c0a804001e40e203e01d80dc06002fe061c40bf05e025c0e4070833c10007c03c81c407c03801800bf5887101e00e104001e40e204101800bee9038414209100e0063b51abcba457f2aa871012201c00c6b10e205041e00e104001e40e204100f8076fd174438814104882000fa07903881800ac05402400f8070022010007c030012e202000fa07203881a80cc06002d0158082030017807c01d740388141067824411e03e01800bc04001fa0838419e0c905b826412203e01d808003e01dd5e5d00e202000fa079038810406002f00f80678814104001d008201f00c80175797403880e1064827812208003c81c4082030017807c03b7e038809104001f40f206502080c38810007c039015c07e03e01e00c002eba21c40a083e01e00e407082040e2041017f403811abcaa81c40a082000f2049020807c033c40a083c01c20cf06002b814009904882000e006802480f8070030017008003e01de205041e00e105702000f2070027812408202e00f80435787101f008003c81c40c204902080c003f74038814107003201800ae048812007c02e010007c03b7401e00e1067832015c0a004f0244100078038810406002e00f8076e803c01c20ae0500244100079038813809204101800b803fabcba01c40a0838412208003c81c409e04901f00e006002000fdd00e205041f00f0070832015c080038812008202e00ff101e009e04001fc0f2070024810406002f00f7403811abc38808003f81e409204101800bc03fabcba055507801c3811a20ba01c4064024409e04101800bc03fd00dda17009403c00e2061024810407003001780a404da20ba21c40640244100071027810406002f,0x284a27b3275c26aa25f8251f249f23fa238922f1223f21a521412082201e1f1c1e1a1d681cc41bf81b1f1a8719ef193b18e4183d17a316fc163d158b14f1149a1443137512b411e61166111a10a7101a0f180e590dcc0d340c9a0c360b750b020a8409f7095d0850079e0711065d058204c103f3033f02a7020d01ce0141008d0000) else (0xe205f82f01700b0050423c11c07803941900ae04f0244100079038816809c04101f00ec07003701800bc04001f00e806afc1740aaa1c40a083c01c20d0060026412208003c81c80e2054027012407c03801800bc04001f00ef02357871028207f03c81c408202f00f8077811abc28208003e81e40b403e01d80dc04001f00ef032fd07102820e5070824410007903880f8070030017808003e01d00c7101220790388168082030017807c03a019f007202b813c09102080c2820f006482b813c091038010405c01ddb46af07e83a01b00cf06482ec13a09104401580a9cfc2820f807803841b00d00500274100079038016c07803b01bf3f0be03e01e00e106e827410007002d80f0077c20da06482dc132091e046af0e2050410007902d0104033e009e04881e40e005a02080c005e01e00e8067c01c0091038016c082030017807c033c4030813c082030017807fc01c009103c81c00b404101800bc03e019e205041e00e004881c00c003801800bc04001f00ef0235785041c005a01f00ec06e02000f807788141078038012207002780f8070030017808003e01dbf41c407082b812208003c816c082030017807c0335543880f004881c0038018e041c4048815009e04101800bc03e019f0070832413c09103c81c0082030017807c03bc40a083841920ae04f02440f005b02080b803bc08d5e141030816807c03b01b808003e01dd5e1c40a083901c20cf064827412208003c01680a804e010007f880e1057027412208003c01c409e04101800b803e019e205041c20c9057027812207802d010405c01dba01c408f038419209e048813c08201f00ef102820f007082b813c079038810405c01ecbe16004001c40c204f020807f880e005702440f20710308168082030017007c033c408c038015c09104001e40c005a02080b803e01ce065f80e202440fa079038818408203000ee362fc15f83880ae04f02440f2071030813c08203000f8077ab1abc2820e003e81e40e206002d00ec070037010007c03babc2300e003c816806e01f00e8067c01c20d005702440f207102080c005c01c00c76b34387102820e104e82440f2071027810403e019,0x18c0173e15fb156e14c713df135412fe128011d9110b107110280fb50f1e0ea10e4a0dc00d1b0c8e0bdc0b350adc0a5c09c5092d08a007d20720068805fb0570050a046503c00333027201b1013e00a70000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1448 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11274 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x1000000000000000004101000100000002000000005000000000010020000001000000400040020001020200000400400249818001a4000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11275 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11275 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11275 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11275 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11275 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11275 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11275 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11275 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11275 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11275 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11275 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11275 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11275 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11275 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11275 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11275 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11275 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11275 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11275 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11275 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11275 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11275 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 40, refAt (1408+i.val)<11275 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1448) : refAt i<11275 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
  · by_cases he0_5 : i<320
    · by_cases he0_2 : i<128
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · have h := seedPg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
      · by_cases he2_3 : i<192
        · have h := seedPg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · by_cases he6_7 : i<448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
      · by_cases he8_9 : i<576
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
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
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11275, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1448) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11275, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1448
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d81e880236079a008d81e480236078a008d855b802360346008d80468136e0b3204db85178136e07e204db831c8136e02920888826cc0f0c09b303c7026cc0f2c09b303cf026cc0df409b303d5026cc0f4409b303cd026cc0f2409b30831026cc0f9409b303e3026cc012409b30623026cc153409b304db026cc20e409b30401026cc068c09b301b1026cc0fc409b30111043f40d2601d6034981ef80d2606fa0349823c80d2601ee034981f180d260a560349831780d260de6034981a280d2606a2034981a482ac2081b037d0206c03dc081b00570206c013c081b004b0206c0f7c081b033f0206c1184081b08550206c20c4081b03e30206c288c081b00110206c1e1c081b069f0206c2cdc081b0aa70206c18bc081b06f30206c206c081b03510206c0de4081b04730206c20e4081b00450206c1364081b002d02064109e01fe042785118109e1062042783868109e084e06a981e981aa6079e06a982b181aa6079606a9805981aa6078e06a9853981aa6078609788213c03fc084f01a90213c288c084f08310213c1c34084f00f90213c03ac084f00550213c0f7c084f033f0213c1184084f04270354c19240d530b370354c25e40d5303c30354c0f1c0d5303cb0354c0fac0d5300b30354c29c40d5305530354c03840d530073024a419260352064982d181926149e06498453819260f6a0649806381926085e06f28213c03fc084f0a230213c20c4084f070d0213c03dc084f00eb0213c0f7c084f033f0213c0f8c084f037d0213c14ac084f04790213c109c0c9309790324c0f0c0c9303c70324c0f2c0c9303eb0324c02cc0c93070f0324c29c40c9306a90324c1bcc0aa50427807f8109e1446042784188109e0e1a042780758109e084e064985548192607d6064981e181926079603c682bec28e40afb00ff02bec29a40afb0b4302bec06a40afb0a2302bec20c40afb070d02bec03e40afb00f702bec03ac0afb00db02bec02940afb005902bec01540afb004f02bec01340afb03df02bec0cfc0afb046102bec150c0afb03e502bec0f8c0afb03e102bec00740afb057d0324c0d0c0c93034f0324c0d340c9303470324c2ba40c9306790324c192414a306110528c024414a3058d0528c165414a300850528c275414a3060d0528c2944154b05090552c005c154b003f0552c010c154b00090552c0cf4154b0ad90552c1074154b04c50552c035c086d0649851181926147206498418819260e1a064980268192601ee0649807f8192607c6064982be819260cf2064980278192601f2064983db8192608c20649802c81926003a064985748192615fa064981a381926069a06498534819261686064980d48192607c206498527819260f42064981e9819260ad20649832482a96079e0aa5855582a9607960aa5836482a96078e03c28527c0f6c149f03ab04a741e8610de005c8324c069c0c93057d0324c0d340c9303430324c061c0c930a390324c03fc0c930a690324c288c0c9308310324c1c340c9303df0324c0cfc0c9304610324c150c0c9303d30324c15a40c9303cf0324c158c0c9301430324c0f2c0c9303c70324c28fc0c9303c30324c2d3414b5005d80758017601b6005d802a80176009e005d81f08017607be005d8214801760b62005d823480176014e005d823b8017601be005d8017801760a46005d831280176097e005d818b8017600ba0ad882bec28e40afb03e302bec00740afb00ff02bec2d0c0afb0a2302bec20c40afb070d02bec03e40afb005102bec013c0afb004d02bec0f7c0afb033f02bec11840afb046702bec0f940afb03e102bec05f40afb0b4502bec2d3c0afb0aa502bec18440afb097b02bec113c0afb055702bec166c0afb03d502bec0f440afb03cd02bec0f240afb07a102bec15f40c9303d30324c0f3c0c9303cb0324c0f1c0c9303c30324c296c0c9306c90324c2b4c0c9303950324c0f740c9303db0324c0e6c0c9303ab0324c05b40c9309250324c14740c9306490527c05fc149f083f0527c0e44149f038702b542496034609258044824960e86056e82bec05f40afb07a102bec0f8c0afb0a2302bec20c40afb070d02bec01340afb044f02bec00740afb03df02bec013c0afb046102bec155c0afb059b02bec0f540afb03d102bec0f340afb03c902bec03fc0afb00f902bec25ec0afb0b4502bec01640afb005502bec0cfc0afb054302bec0f940afb0b1d02bec18bc0afb05a302bec0f740afb03db02bec0e6c0afb03ab02bec05b40afb064902bec068c0afb0ac902bec20540afb03cf02bec06c40afb016302bec0f2c0afb05d102bec15f4124b03c70492c0efc124b03390492c0f0c124b0a5b0492c15b4124b08c10492c1e9c124b0a4f0492c2424124b07550492c02841249064981d58192607ca064981cd81926078a0649835e8192600a2064980268192608ce064981f18192607c2064981ef819260a3a0649852c8192602fe064981e08192607ea0649835f81926072a06498374819260fca064981c8819260856064981c48192607fe0649820081926016a06488564c068c159300890564c1d0c07e107a1807f81e86144607a1841881e860e1a07a1807b81e8607be07a1819f81e8606fa07a183d082b22154b0a390552c2d14154b00ff0552c29a4154b0a230552c20c4154b070d0552c1184154b03e30552c0f84154b0ab90552c2a94168f03d305a3c15a4168f03cf05a3c2aac168f03cb05a3c1b24168f03c701e142a9614460aa5823082a9607be0aa5819f82a9610620aa5838682a9601fe0aa585a282a9607aa0aa581e882a96079a0aa581e482a96168e0aa581e282a9614d20aa581f182a9607c20aa585a482a9616960aa5855282d4607860b51856282d46078e0b5181e582d46079e0b5181fc82d4615560b5184a282d4607b60b5181d58253a169f0a3905a7c0f8c169f001d05a7c03fc169f0a6905a7c2d0c169f0a2305a7c20c4169f070d05a7c03e4169f00eb05a7c036c169f00a505a7c013c169f004d05a7c0f7c169f033f05a7c1184169d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8d81ef80236067e008d82ff8023608c2008d81f18023606fa008d82958023608f2008d82d8802360d6a008d82068023612f2008d81e180236078e008d81e580236079e008d81fc802360692008d826c80236011a04db81dd8196a011b05a70046c1694011b00ff0046c29a4011b09790046c0f0c011b03c70046c0f2c011b03cf0046c0fe4011b0a230046c20c4011b070d0046c03ac011b03df0046c0df4011b04790046c03dc011b03e30046c14ac011b03d50046c0f44011b03cd0046c0f24011b01a70046c1184011b05430046c0f94011b05530046c2abc011b000d0046c0024011b008d026dc28cc09b70401026dc20a409b705d5026dc0ffc09b700b5026dc183c0d19008d80ac8023607aa) (ReplayFast.packedGroup 2 0x69303df01a4c0f6c06930a4f01a4c161c0693019f03cc4023607aa008d821380236032e008d81e880236079a008d81e480236034e008d807f8023614d2008d80d4802360746008d8511802361062008d83868023601f2008d807b8023601d6008d802980236009e))))
def a0 : List (Nat × Nat) := [(46,0xed4740357871028208003e01e40e206a032015809c030017808003e01a), (70,0x3581abc3880e507082b812207d03c81c40b404101800bc03e01c), (420,0x3b587102f00e507083781a00a004001f00f2055), (531,0xd101c4072838419009103c81c40b404101800bc03e01c), (702,0x3c015c09e04881e40e204101800bc03e01d), (804,0x7030e205f825c0e507082000f807903880f806002f), (976,0xed46af0e2050410007c03c81c80e206a032015809c030017808003e01a), (1170,0x35703f41f40e505e01840ba01d), (1319,0xed61c407283840fc07c), (1380,0x6b034383f41f40e505e01840ba01d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14f81e48053e0786014f81e38053e0796014f81e78053e07a6014f80d48053e01d6014f81f08053e07be014f82a98053e0702014f823c8053e09b6014f81f58053e028e014f81a48053e09a2014f859c8053e029e039f81fc80e7e0b62039f81cf815f6141e057d843380f6a09b700b305384036607aa00d981e880366079a00d981e480366078a00d9836180366078600d981e380366079600d981e78036607a600d9807f8036601f200d9807b8036601d600d981ef80366067e00d982ff8036607c600d985118036606fa00d98560803660a5600d983c980366083600d9823c8036607e200d9859b803660aa600d982a7803660b6200d980a2803660c7e00d9832d80366111600d9835a80366024e00d980cf8162a011b00ff0046c2d0c011b01a90046c288c011b0a390046c20c4011b070d0046c03e4011b00f70046c03ac011b00590046c0144011b004f0046c17fc011b04610046c0f8c011b03e10046c0f7c011b017d0046c29a4011b057d0046c023401b30343006cc0d3401b30347006cc009401b30ae9006cc1edc01b300d9026dc184409b7071d026dc23bc09b7058d026dc25e409b70017026dc00fc09b70043026dc246409b703c3026dc298c09b70ad9026dc0f1c09b705ef026dc0f2c09b703d5026dc0f3c09b703eb026dc0f4409b703d3026dc0fe409b703cd026dc1e8409b703c9026dc0f6c09b703dd026dc136c07fd00d9851180366147200d98418803660e1a00d980278036601f200d9807f80366011a00d983db8036607c600d982308036600b200d980128036615d200d981a380366069a00d9853480366035200d981ef80366067e00d980d380366157200d981ea8036607a200d981e680366079200d985938036612f200d981e180366078e00d981e580366079e00d981e98036601b20599852781e8201b30347006cc0d3c01b30343006cc03dc01b300eb006cc016401b3004f006cc20c401b303e3006cc0f8401b303df006cc0df401b30841006cc1f6c01b3032f006cc0ee401b30ab1006cc010c0a4d008d807f802361472008d82ff8023602fa008d8046803660c2200d9806c8166607a6059981e7816660796059981e3816660786059984bc8166615ae059980cb8292a01b30a39006cc06a401b300ff006cc023401b30611006cc03640b330a2302ccc20c40b33070d02ccc03e40b3303df02ccc25ec0b330a6902ccc03ac0b33005702ccc01540b33033f02ccc17fc0b33046102ccc150c0b3303e302ccc0f840b330a9702ccc2b340b330adb02ccc25e40b3303c302ccc0f1c0b3303cb02ccc0f3c0b33042702ccc0f540b3303f902ccc0f440b3303eb02ccc0f340b3303c902ccc13440b3305990307c154c0c1f05970307c228c0c1f07b10307c11dc0c1f00410307c010c0c1f03ff0307c16c40c1f09dd0307c136c07b5059981ea8166607a2059981e6816660792059984bc8166601fe059980d481666144605998418816660e1a059980758166607be059982d18166607b6059981ee8166609b6059981ff816660dea0599805a816660e1e06f2826dc1b4c09b703e5026dc05b409b703ab026dc0e6c09b703d5026dc0f4409b703cd026dc0f2409b703c5026dc25e409b703c3026dc0f1c09b703cb026dc0f3c09b703df026dc0cfc09b70461026dc119c09b703e1026dc20a409b70393026dc041c09b70387026dc190c09b70401026dc0e4409b7098b026dc0fc409b70827026dc04bc09b70a31026dc21b409b701b3024c4134607c604d181f0813460ee604d182f88134607fe04d180c681346105204d181c981346070e04d180b081132084f059b0213c228c084f09150213c0104084f05f1045f4036601fe00d9851180366106200d983868036601ee00d9807580366014a00d981ef80366067e00d981be803660ee200d9837b803660cbe00d981ea80366159600d981e880366078600d981e680366078e00d981e480366079600d981e78036607a600d9820d8036611e200d984878036611c600d982cb80366122a00d9806c81342083700eb020dc0f7c0837037d020dc11e4083700f7020dc0f8c0837052b020dc014c083706f3020dc206c08370379020dc185c08370939020dc10040837082901ff402361472008d807f8023614d2008d80d4802361446008d8418802360e1a008d802a80236009e008d80258023608c2008d82a18023607be008d855c8023607aa008d821380236032e008d80a380236011a041b81e98106e079e041b81e58106e078e041b81e18106e12f2041b83608106e0f0e041b834f8106e0fae041b85358106e024a041b84848106e083604db826c8136e09b60599836381666078205998394816660c6e0599806f81666005e0ad8826dc03fc09b70543026dc288c09b703db026dc293c09b70835026dc25b409b701a5026dc067c0b0d04d981f18136607c204d983b9813660be204d982b581366031a04d981c981366020e098a820dc03fc083703df020dc288c08370461020dc150c08370831020dc1f5c0837004b020dc1a7c083701a7020dc03dc083700eb020dc013c083703e3020dc17740837037d020dc14ac08370479020dc2a9c0837040d020dc10f4083704e7020dc105408370351020dc0dbc081d0415820a8106e060e041a8206c0f94081b03990206c20c4081b03e30206c0614081b00490206c1434081b083902b74023607aa008d82138023607a2008d81e6802360792008d81e28023601fe008d8534802361446008d8418802360e1a008d807c8023600ae008d802a8023607be008d819f8023608c2008d81f080236011a040d832481036166e040d84bc81036156e040d81e181036078e040d81e581036079e040d81fc810360692040d83d581036031a040d82ea810360726040d80838262a0693005501a4c03e40693064901a4c0bf40693014701a4c06a4069300eb01a4c0f8c069303e101a4c0f7c0693055301a4c15440693038101a4c21cc0693047901a4c0d24081b05b10206c2af4081b05f10206c0e4c081b01070206c06341315) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb43006cc06a401b30a23006cc20c401b3070d006cc0f7c01b3033f006cc053c01b3041b006cc036406930b37053f4053e1472014f807f8053e1572014f81ea8053e07a2014f81e68053e0792014f81e28053e011a014f83618053e0786014f81e38053e0796014f81e78053e07a6014f85a18053e1446014f84188053e0e1a014f807c8053e01d6014f802b8053e00aa014f81ef8053e067e014f82308053e0a86014f842a8053e07c2014f83248053e166e014f831f8053e072a014f80a780d2601c20349803980d2607d60349808280d260fee034980c080d26025a0349802280d26131605d48039c02cc00e70073024a4053e024e014f802a8053e01f2014f83248053e07aa014f81e88053e079a) (ReplayFast.packedGroup 2 0x14f81e48053e01f2014f802c8053e07c6014f81f08053e07be014f841e8053e116e014f80188053e149e014f82008053e10520abc806cc28e401b300ff006cc2ae401b303d5006cc0f4401b303cd006cc0f2401b303c5006cc023401b306c3006cc0f0c01b303c7006cc0f2c01b303cf006cc0f4c01b3))))
def a1 : List (Nat × Nat) := [(57,0x5e010007903b01c40ae049), (70,0x1e00ae04f02440f207102080c005e01f), (108,0x3c01c20ae04f02440f207102d010406002f), (167,0x6362e887102820e507082b812208003e01e40e205d02d80f806002f), (518,0xd5c1c40be038413a09104001f40f201b), (522,0xaf81c80d406603201680ac054), (525,0x7032fd174438814104882000fa079038819007002f), (531,0x35885e025c0b704001e40e206102d015807c03b01c00dc06002f), (616,0x17e8ba21c409703c01ca0c906002b812207103580f806002f), (620,0x17e038812e072832412207103580f806002f), (621,0x5e01000790388154092038)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b80958086e069a021b84388086e048e021b81f68086e08ba021b85088086e119e021b82e68086e0b46021b85308086e0896021b81ed8086e043e021b81258086e0792021b81e68086e07a2021b810d815f60ae2057d8035815f60892057d842c822fa0437092b010dc190c0435024b83618092e078a024b82688092e14fe024b845f81d1a043f06c3010fc0f0c043f03c7010fc0f2c043f03df010fc0cfc043f0461010fc0f94043f03eb010fc092c043f021f02bec28c40afb092b02b840fb6147203ed85a180fb6011a03ed806c80fb601fe03ed856e80fb6025603ed812380fb6069a03ed836180fb6078603ed81e380fb6079603ed81e780fb6035203ed851180fb6106203ed838680fb601d603ed805280fb600aa03ed802580fb608c203ed82a180fb607aa03ed81e880fb6079a03ed81e480fb6078a03ed831d80fb614fe03ed81cf80fb607d603ed826880fb607da057d83a3815f600fe057d8475815f6016a057d8053815f60f7e057d81ff815f615ce057d8035815f60c8603f081f6c1b0c07db03c301f6c0f1c07db03cb01f6c0f3c07db03d301f6c288c07db083101f6c1c3407db005501f6c150c07db071301f6c285407db076f012b4091e069a024783618091e0786024781e38091e0796024781e78091e07a60247807f8091e0352024785118091e1062024783868091e01d60247802c8091e009a024781ef8091e067e024782ff8091e08c2024782a18091e07c6024780108091e15be024785748091e010a024783068091e029e0247819c8091e067a0247823c8091e0fde024785738091e07aa024781e88091e07d6024781e68091e0692024781e48091e0baa024781ff8091e016a068c8095c03640257008d0095c1b0c025703c30095c0f1c025703cb0095c0f3c025703d30095c03fc02570b430095c06a402570a230095c28e4025708310095c1c34025700eb0095c036c025700550095c0f7c0257033f0095c17fc025704610095c150c025703e30095c0f840257012b0123c077c048f0a7f0123c0f14048f0a170123c0f24048f057b0123c0f34048f076f0123c0f44048f03d50123c1174048f0a110123c1734048f05ef0123c2984048f06a30123c15e4048f05f10123c15d4048f03870123c0584048f018d02264077e01fe01df85118077e106201df83868077e01d601df802a8077e08c201df82a18077e07c601df81ef8077e15d601df83eb8077e0ef601df83f88077e101205f08095c03fc0257008d0095c036402570add0095c1b0c025703c30095c0f1c025703cb0095c0f3c025703d30095c2d0c025701a90095c0e8c02570a230095c28e4025708310095c1c34025700eb0095c0294025700550095c014c0257004d0095c0f7c0257033f0095c17fc025704610095c150c025703e50095c0f8c025703e10095c2b7c025706e50095c2bac0257014f0095c15f40257045d0095c2844025709fd0095c166c025706d50095c168c025706a30095c05ec025700e10095c11dc02570ae50095c0f6c025703b10095c17bc0257039b0095c0cf40257033b0095c17c4025707a70095c18240257018d0095c00b40257024b0095c1344025703c90095c0f34025703d10095c15cc025702550095c091c025701df0095c1d74025708950095c0e240257094b0095c0fb4025707310095c04ac0905025580838262a0497024b012ac20a404a9057d8511815f61472057d81ef815f60bfe057d819f815f61062057d8386815f601fe057d8046815f60d86057d81e1815f6078e057d81e5815f6079e057d81e9815f601b2057d856f815f6029e057d856e815f61686057d80d4815f601d6057d802a815f600a6057d8230815f60a86057d81f1815f607aa057d81e8815f6079a057d81e4815f607d6057d8268815f60afa059980388166601c2059983d88166608ee059981d88166607fe059982d8816660676059984148166607b605998200816660c86059980188166608da03f082bec1b0c0afb03c302bec0f1c0afb03cb02bec0f540afb0a2302bec0f7c0afb05ff02bec0cfc0afb083102bec1c340afb00ff02bec0f3c0afb03d302bec053c0afb03eb02bec0f440afb03cd02bec0f240afb03c502bec1b940afb00f902bec11840afb03e502bec154c0afb062f02bec168c0afb06bb02bec0f6c0afb03c102bec0e6c0afb057d02ccc2b240b3301b902ccc05b40b33082d01ee415f607aa057d81e8815f6079a057d81e4815f601fe057d8511815f61062057d8386815f6009a057d81ef815f61266057d8394815f60692057d81ff815f60dea0ace81a4c0f54069303d101a4c0f34069303c901a4c0f0c069303c701a4c0f2c069303cf01a4c288c0693082901a4c190c0693040101a4c0fc40693000703fc4053e01d6014f806d8053e14c20a64806cc023401b306c3006cc0f0c01b303c7006cc0f2c01b303cf006cc0f4c01b300ff006cc2d0c01b301a9006cc288c01b30a39006cc20c401b3070d006cc03e401b30055006cc118401b30543006cc0f8c01b303e1006cc0f7c01b30ab9006cc0f5401b303d1006cc0f3401b303c9006cc0f1401b300d900a7c053c0693063b01a4c29fc0693034902bec0e7c0afb03eb02bec13440afb04b302bec293c0afb05b102bec2af40afb076f02bec20a4080104b38079820b2073f00b3053940d26024a034981ea80d2607a2034981e680d260792034981e180d26078e034981e580d26079e0349807b80d2600a60349841880d2607ca034981f180d2601de0349830b80d26137a040080a7c0684029f034700a7c0d0c029f03d100a7c0f34029f03c900a7c0f14029f06c300a7c0f0c029f03c700a7c0f2c029f03cf00a7c0f4c029f00ff00a7c288c029f083100a7c1c34029f00f900a7c03dc029f005500a7c0144029f004d00a7c1184029f03e300a7c0f84029f03df00a7c0084029f067900a7c1924029f03d700a7c053c069307cd01a4c12cc0693063f01a4c0ce40693017f01a4c0e540693012701a4c173c06930b3901a4c1adc069303eb01a4c273407fd) (ReplayFast.packedGroup 3 0xd0004c0024015305b10054c1dbc015300a9010dc00bc04370449010dc10cc04370553010dc141404370675010dc261c0437030d0212404ae1446012b851c804ae07be012b819f804ae1062012b8386804ae0bfe012b81f3804ae01b2012b80c3804ae034e012b81e3804ae147e012b81e1804ae14b6012b8093829e201b305a3006cc117401b303d5006cc0fac01b30563006cc0f2c01b303d3006cc0f1c01b303c3006cc22cc14b5008d85a1802360352008d8511802361472008d8418802360e1a008d807c8023601d6008d806d80236014a008d802c8023600aa008d80258023607be008d819f802360bfe008d8230802360a86008d81f28023607c2008d807f80236011a00d9806c804ae15ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5a30004c0bfc00130b430004c06a400130a230004c20c40013070d0004c036c001300590004c015c001300550004c013c0013004d0004c0f7c0013033f0004c1184001303e10004c05f4001300d90004c04ac001303cb0004c0f3c001303d30004c10a4001307dd0004c16ac001309310004c169c001304690004c290c001306250004c21740013) (ReplayFast.packedGroup 0 0x4c28e4001303e30004c007400130a690004c17fc0013008d0004c0f9c0013))))
def a2 : List (Nat × Nat) := [(4,0x1e00e106402b813c09104001c40b404101800bc03e01d), (70,0xf00570278122079038810406002f), (108,0x3b507102820c80488120070030017808003e01d), (149,0x18d01e00e106402b813c09104001e009c04101800bc03e01d), (167,0x35785041f008003c81c40c204901c00dc060020), (239,0x1abc3880e003c81c40c805a02080c005e019), (298,0x3941920b805b82a414c091), (420,0x35817443880fd072832415209102e010406001d), (463,0xe205041000790388124040019), (601,0x2fc08003f81e40e205b01f00ec06e02f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x778511801de106200778386801de014a00778025801de07ca007781ef801de02fa00778045801de025600778036801de0156007781e1801de14c6007781e3801de068a00778325801de00ee0095836c802560b1e009581e58025610de0095846c80256012a015981e7805660346015984c48056607a601598214805660b6a015982348056610a6015985218056607d2015980d8805660736015981d582052015705ff0055c293412f1008b85348022e0bfe008b81f38022e1446008b84188022e0e1a008b80278022e009a008b81ef8022e067e008b82308022e0a86008b81f18022e02fa008b800e8022e01b2008b82278022e0aae008b85318022e00da008b852b8022e15e2008b81e58022e078e008b852d8022e0106008b8045802ae012200ab804281422011700db0045c015c011706c70045c16dc011703c10045c1ca401170923052a4020e07c6008380268020e089e0083807b8020e01160083833c8020e14b20083836380f0200130a390004c17fc0013008d0004c0f9c001305a30004c1174001303d50004c0f44001303cd0004c0f2400130b430004c06a400130a230004c20c40013070d0004c036c001300550004c1184001305430004c0f94001303e10004c0f7c0013017d0004c0024010706c30041c1d9c010703c30041c0f1c010703cb0041c0f3c010703d30041c10a40107021f0041c11a4010702730041c02a4010707f30041c081401070a430041c1304010702670041c1344010705b10041c1c7c0107076f0041c094401070829012d400261472000982ff80026011a000981f3800261686000980d480026144600098418800260e1a0009802c8002600aa0009802980026009e000982308002607c6000981f08002607be000985348002600120083810d8020e0256008380a38020e010600ab81e9802ae0ad200ab81e7802ae079600ab81e3802ae078600ab826c802ae12f200ab8360802ae155a00ab8008802ae14d600ab8092802ae121200ab83a4802ae02b200ab8353802ae0c6e00ab8429802ae0e5200ab81e0802ae0d7e00ab821b802ae018e00ab80558091e0eda0247805480fa202b3004f00acc28e402b30a2300acc1e1c02b303df00acc004402b3005700acc015402b3033f00acc150c02b3083100acc0da402b3036700acc1dbc02b305e300acc184c02b3056d00acc208c02b3082900acc05d40e4900ab8092802ae028e00ab82ff802ae07ce00ab81f2802ae07c600ab8353802ae0c6e00ab83b6802ae0e5200ab80ac802ae078200ab835f802ae065600ab821b802ae0bc200ab80d9802ae04f600ab8470802ae021a00ab809e8220a01070a390041c0234010700090041c2d0c0107021b0041c04ac01070a690041c069c010705ff0041c0f9c010705a30041c1174010703d50041c0f44010703cd0041c0f24010701a90041c288c010708310041c1c34010700f70041c036c010700590041c015c010700550041c014c0107004f0041c012c010703df0041c0cfc010704610041c0f94010703e30041c0f84010704290041c1f74010705b50041c11a4010708530041c087c0107076d0041c02a4010703e90041c02ac010703430041c0d1c010701a10041c009401070ae90041c03bc010705db0041c2ce4010706250041c16c4010706170041c020c048f02050123c1004048f04c10123c20a4048f071f01ff4020e0bfe008381f38020e07be008380be8020e12f2008384598020e0ff6008384098020e0e2e0083826e8020e097e008380418138a043f0a23010fc20c4043f070d010fc03e4043f0055010fc0f8c043f03e1010fc0f7c043f07b5010fc1a140b6100ab851c802ae0bfe00ab81f3802ae0fba00ab80d4802ae085200ab8234802ae0b6a00ab810d802ae025600ab80a3802ae0b4600ab822e802ae07aa00ab81e8802ae079a00ab81e4802ae144600ab8418802ae0e1a00ab806d802ae00aa00ab8230802ae0a8600ab81f2802ae07be00ab82ee802ae0eda00ab810f802ae09a200ab8102802ae0b6200ab8260802ae0ede00ab80558091e08020247841480ffa043f01bb010fc168c043f0a23010fc28e4043f0831010fc1c34043f004b010fc17fc043f03df010fc25e4043f06c1010fc274c043f0125010fc2a9c043f0327010fc0e0c043f065d010fc153c043f019f010fc221c0b15021b82ff8086e07ce021b80d48086e1446021b84188086e0e1a021b807c8086e00aa021b82308086e07ca021b81f18086e07c2021b81ef8086e14f6021b81e18086e078e021b81e58086e079e021b81e98086e0852021b83ee8086e0b6a021b82348086e10a6021b85218086e040a021b81f48086e0152021b83b68086e0f6a021b8342816c2040b03c30102c0f1c040b03cb0102c0f3c040b03d30102c168c040b045d0102c0f54040b03d10102c0f34040b03c90102c1704040b00c10102c02fc040b067b0102c1004040b03f10102c0644040b03970102c04440a29012b82ff804ae07ce012b82d1804ae08ba012b81ea804ae07d6012b811b804ae0ac6012b81e5804ae103e012b81e9804ae078e012b8102804ae0786012b8459829aa00130a390004c29a40013008d0004c2d0c00130a230004c20c40013070d0004c03e4001300f70004c013c0013004d0004c17fc001303e30004c0f84001300090095c1edc025706790095c2b1c0257012b010dc0f2c043703cf010dc0f4c04370429010dc16d404370853010dc1db4043703e90054c05bc13290009851c8002607c60009800e80026030e0009853480026034e000982ff80026011a000981f3800261686000980d480026144600098418800260e1a000980268002607be0009819f8002608c2000981f080026001200a980cb802a6158e00a982ee802a60a6e00a9800c802a607a600a982b4802a6079e00a98555802a6079600a9855f802a6078e03c2800cc168c00330059000cc015c0033004f000cc20c4003303e5000cc0f8c003303df000cc154c003300190054c10cc015305e30054c202c015305b10054c03b4077d) (ReplayFast.packedGroup 3 0x8b82d18022e08ba008b81ea8022e07a2008b81e68022e0792008b80d48022e01ee008b802b8022e00aa008b82a18022e10aa008b81f28022e15e6008b84bc8022e09a2008b81028022e0b62008b829c8022e005e008b82e38154a010705ff0041c0f9c010705a30041c06a4010700570041c01540107004f0041c0134010703e50041c0f8c010703df0041c00740107044f0041c2bb4010705570041c2cac010707b30041c1b1c010700830045c0f4c011705b50045c0f04011703cf0045c214c01170a590045c0f2c011703e90045c068c011700890045c0f1c0117039b0045c15bc01170a5b0045c1364011707430045c1ca40117016d0045c1f1c03ad00778534801de0bfe007781f3801de0352))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b80418022e07ce008b807b8022e00aa008b80278022e012a008b85798022e0116015984bc8056607a6015981e180566079e015981e580f1a012b03e5004ac0f8c012b03df004ac1c74012b0659004ac081412f1008b85118022e1472008b82308022e07be008b819f8022e1062008b83868022e0bfe008b84b88022e00ee008b80418022e07ce) (ReplayFast.packedGroup 1 0x8b85118022e1472008b82308022e07be008b819f8022e1062008b83868022e0bfe008b84b88022e00ee))))
def a3 : List (Nat × Nat) := [(4,0x1e00e10570278122080038810406002f), (12,0xed46af0e205040fa06402d015007c038017808003e01a), (59,0x3880e5070032015c09104001e00e206102080c005e01f), (65,0x1c40a083941c00c904882000f007103080f8070030017808003e01d), (69,0xf0072838015c09104001f40f007102080c005e01f), (84,0x3880ff07e83941c20b7), (85,0x2e807101c00c8057024410007102080c003e01c), (149,0x3880c804881e009004101800bc03e01c), (271,0x76a357871010007f032010406002f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c7004cc0f2c013303cf004cc0f4c0133008d004cc05640133078b004cc1d2c0133085b004cc00bc0133024f004cc205c01330829012c4022e0012008b82fd8022e07aa008b81e88022e079a008b81e48022e1686008b80d48022e1446008b851c8022e1062008b83868022e00ae008b80258022e0bfe008b82308022e0a86008b81f08022e07be008b8045802660132014d80468053607a6014d81e7805360796014d81e3805360786014d80418053612f2014d84ad805360022014d834f80536164e014d83eb805360152014d82bf805360b6a014d83f6805360c82014d84ee8053612da014d80c6805360bae014d8040805360726014d812a8158a013301a7004cc17ec013303d5004cc0f44013303cd004cc0f24013306fd004cc288c01330a39004cc20c40133070d004cc03dc013300eb004cc01440133004f004cc012c013303df004cc0cfc01330461004cc150c0133017d004cc17740133037d004cc053401330197004cc075c013303d3004cc0f3c013303cb004cc0f1c013303c3004cc020c01330979004cc1b0401330909004cc004401330787004cc1a7c01330b27004cc1f5c01330b23004cc2a9c0133040d004cc0ed4013304e7004cc026404370205010dc086c048f087d0123c1054048f05b30123c1d2c09d9021b81a88086e06de040e8102c03dc040b00590102c0f8c040b085d02974075e0bf601d781ea8075e07a201d781e68075e079201d7837e8075e144601d7851c8075e106201d783868075e01d601d7802a8075e00a201d781ef8075e067e01d782148075e0b4a01d780898075e10e201d784bc8075e07de01d780ac8075e08be01d783a58075e10b601d780178075e07fe01d7840b8075e1052040080acc288c02b3083100acc1c3402b300f700acc015402b3005300acc118402b303e300acc0f7c02b3003900acc279c02b3067d00acc116402b3040100acc20a407fd014d81be805361446014d851c805361062014d83868053601d6014d802c80536009e014d80258053607be014d819f8053608c2014d81f18053607c2014d80a68056607a6015981e7805660ac6015981e5805660a4e015981e38056606f201598070805660086015981e180566010601598367805660e92015984bc8056612120159834f80566128601598553821f2029b037d00a6c17ec029b03d500a6c0f44029b03cd00a6c0f24029b06fd00a6c288c029b0a3900a6c20c4029b070d00a6c03dc029b00eb00a6c0154029b03df00a6c0cfc029b03e300a6c10a4029b05a500a6c21c4029b03ef00a6c044c029b097900a6c0f0c029b03c700a6c0f2c029b03eb00a6c149c029b00df00a6c2874029b099d022f4044e1446011384188044e0e1a0113859382cda011701a70045c002401170b430045c06a401170a390045c2c840117008b0089c0234022703d30089c0f3c022703cb0089c0f1c022703c30089c28e402270b430089c0024022701a90089c069c02270b210089c022c0227008d0089c0f4c022703cf0089c0f2c022703c70089c020c022701870089c17ec022703d50089c1bf402270a230089c20c40227070d0089c03ac022700570089c013c022703df0089c0cfc022704610089c150c022703e30089c0f8402270a850089c15a4022701430089c28fc022701270089c256c022709090089c29d402270a770089c2284022705870089c0f040227019f0089c0534022706bf0089c244c022708610089c0cac022703050089c0cb4022703010089c0c1c022701a10089c19d4022707ab043e402360dfa008d80d4802361446008d8418802360e1a008d807c8023600aa008d81f18023607c2008d81ef802360852008d83f5802360b4a008d85278023610e2008d83da802360d0a008d81f78117a011706fd0045c288c011708310045c1c34011700f70045c03ac011700550045c013c0117004d0045c0f7c0117033f0045c1184011703e30045c0f84011705dd0045c0df4011705370045c19e401170b490045c0f4c011705630045c149c011703790045c0384011700df0045c010c011708710045c15fc011709a30045c0fbc01170a1d0045c26740829000985a1800261472000982ff8002607c200098046800260012008b84b58022e1326008b807e8022e0206008b82148022e1092008b81e98022e079e008b81e58022e078e008b81e18022e0d86008b80418022e00ee09468041c0f0c01070a230041c20c40107070d0041c0f7c0107033f0041c296c01070a6b04bc401de07c200778394801de12ae007781e0801de01520077814181afa00130a390004c17fc0013008d0004c0f9c001305a30004c1174001303d50004c0f44001303cd0004c0f24001303c50004c2d0c001301a90004c288c001308310004c1c34001300db0004c0154001303df0004c0cfc001304610004c150c001303e30004c0f8400130009003bc01dc010706c30041c1d9c0107026b0041c0f0c010703c70041c0f2c010703cf0041c0f4c010704290041c11a4010700830045c29fc01170af90045c16c4011707730045c17c4011704d10045c09440117018d0045c099c011708290045c0e4c011703870045c11340117006d0045c06b4097d008385118020e1062008383868020e07be0083819f8020e08c20083857d82bda00ef0a23003bc28e400ef0831003bc1c3400ef004f003bc0f7c00ef033f003bc17fc00ef0461003bc25c400ef00770041c020c0117008b0089c0f4c022703cf0089c0f2c022703c70089c0f0c022709790089c1c7415e5008b80458044e14460113851c8044e08c2011381ef8044e067e011384188044e0e1a011382ff8044e12e20113803b8044e0106011381f38044e00aa011382a18044e0852011382da8044e10a6011381f48044e012a01138524825e2012b03e5004ac0e6c012b05a3004ac1174012b03d5004ac0f44012b03cd004ac0f24012b01a9004ac0e94012b03a3004ac0f7c012b04d1004ac16c4012b076f004ac19ec012b0401004ac0644012b0895004ac0e24012b082f004ac044c0905) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3df00a6c2cac029b0a8700a6c27540f95000d837e8003601ee000d807580036001a014d84bc805360786014d81e3805360796014d81e78053607a6014d8214805360b4a014d81fe8053610e2014d81f78244201330b3305974003606fa000d807b8003600aa000d802780036009a000d84188003607c6000d81ef80036003a000d859680036089e000d833c80036134a000d82ab800360f3e000d8457800360b22000d818f8003606f6000d8460800360632000d8006821f2011700090045c17ec011703d50045c0f44011703cd0045c0f2401170b430045c06a401170a230045c28e4011708310045c1c34011700eb0045c0154011700510045c0f7c0117033f0045c022c013306c3004cc0f0c0133) (ReplayFast.packedGroup 2 0xebc242403af03e300ebc013403af044f00ebc007403af07b300ebc1fb403af01d7010dc0f04043706bf010dc0c1404370301010dc0c1c0437036f043e4075e07ca01d781cd8075e009e01d781f18075e0e5201d7852c8075e064201d784928075e0f0a01d780b680f72029b06fd00a6c0134029b083100a6c0f8c029b))))
def a4 : List (Nat × Nat) := [(4,0x7802b813c091038810406002f), (6,0xe205041e00e004882000fa07903800f8070030017808003e018), (59,0xba05550e203e01ca0e103f01f00f0012), (65,0x2fc155038809102080c005e01f), (69,0x1e00e1057027812208003c810406002f), (70,0x1abc3880f0072838410007c038010406002f), (74,0x3b51abcba21c409703f41e00e5064830015c09103880f806002f), (76,0x1e00e004881e40e004101800bc03e019), (137,0xe046af2fd07101c20ae04882000f204101800bc03e019), (166,0xd5e5d00e205041e00e0038018407c030017808003e01d), (172,0x17e8ba21c404882000fa079035810406002f), (235,0x6ae2e8155438814107e83c01ca07003081680ac030017808003e01d), (258,0xe2050410007d03c81ac07c01a)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x982ff80026168600098002800260aca000981e580026079e000981e9800260852000984c980026144600098418800260e1a000981ef80026067e000982308002615fe000985598002607aa000981e88002607d6000981e6800260806000981e18002614820009854780026024e0a908002c28e4000b05ff0002c0024000b00050006c09bc001b076b0006c0f9c001b00830006c1fac001b03c70006c0f4c001b03cf01e5400160012000585a1800161472000582ff8001607c2000580028003612d6000d84c98003601f6000d8080800360852000d84248003607a6000d81e7800360796000d81e3800360786000d8361800360106000d83af800360e52000d8527800360782000d846181afa000b00090002c17ec000b03d50002c0f44000b03cd0002c0f24000b03c50002c1bf4000b0a230002c28e4000b08310002c1c34000b00a50002c0164000b00510002c012c000b03df0002c0cfc000b04610002c0f8c000b008b0002c0014001b06c30006c09a4001b03c30006c0f1c001b03cb0006c0f3c001b03d30006c003400c30a7f0030c2cdc00c3007f0030c018400cb083d0032c134c00cb03590032c0d6c077d006183b18018607c60061801b801860062006184b28018604b2006184148093a001b0b430006c0024001b06fd0006c022c001b00050006c09a4001b0a230006c28e4001b08310006c1c34001b00f70006c03ac001b026d0006c21c4001b03ef0006c1b0c001b03c30006c0f1c001b03cb0006c0f3c001b03d30006c2444001b07eb0006c0f6c001b03ab0006c0f94001b039b0006c17ec001b03d50006c0f44001b03cd0006c0f24001b03c50006c06a4001b00590006c0144001b004d0006c1184001b04670006c0f8c001b03e10006c0f7c001b01870006c003400c3060d0030c008400c307190030c05fc00c30ae90030c0e5400c303910030c1e2c00c303870030c1d2c049d000d8511800361472000d81ef80036067e000d8004800360116000d80028003604d2000d8418800360e1a000d83728003607ca000d837e8003601ee000d80758003604da000d84388003607de000d8361800360786000d81e3800360796000d81e78003607a6000d8488800360fd6000d81ed800360736000d82fd8003607aa000d85a18003601f2000d8230800360aa6000d80068018607d600618030801961592006580dc8019602da0065823f809c200c303d50030c0f4400c303cd0030c288c00c308310030c1c3400c300a50030c015c00c303df0030c26bc00c3034902ea400361446000d851c800361062000d83868003601d6000d8004800360116000d80028003604d2000d837e800360d86000d81e180036078e000d81e580036079e000d81e9800360b2e000d81ef80036067e000d8372800360aa6000d807080036092a000d80d68003607c2000d859a8003603c2000d81ca8003607ca000d807b8003604da000d84388003607de000d8488800360fd6000d81ed800360736000d82fd800361686000d80528003600ae000d82a1800361516000d805c8003604e2000d81278003602da000d841480036070e000d856480036089a000d80c6826ba000b008b0002c0024000b05fb0002c0f54000b03d10002c0f34000b03c90002c1bf4000b0b430002c06a4000b0a230002c28e4000b08310002c1c34000b00eb0002c0164000b00510002c013c000b03df0002c0cfc000b04610002c0f8c000b03e10002c05f4000b00990002c0034000b00610002c25e4000b0b250002c0f0c000b07cb0002c0f1c000b03cb0002c0f3c000b03d30002c10a4000b07eb0002c1694000b03fd0002c0f6c000b08710002c0fbc000b00650002c0094000b0ae90002c1634000b045f0002c010c000b074b0002c2274000b03ff0002c0fac000b08290002c190c000b04010002c2604000b03350002c00140d01006580d4801960786006581e3801960796006581e78019607a600658214801960fd60065837e801960b4a006584388019607de006582fd801961662006581fc80196029a006581ea80196144600658418801960e1a006581ef80196067e006582cb8019600ca0091804880faa029b0a2300a6c20c4029b070d00a6c03ac029b005500a6c0f7c029b033f00a6c150c029b03e500a6c066c029b06e300a6c1e6c029b08a300a6c0f74029b01b700a6c2064029b016d00a6c21b4029b01b3024c401960dfa006581e180196078e006581e580196079e006581e9801960b2e006582fd8019607aa006581e880196079a006580528019600ae006581ef801960c9a006582a98019609a60065826a801960f5600658032805360baa014d8321825fa012304290048c288c012308310048c1c34012300eb0048c0154012303df0048c0cfc012305430048c0f9401230a890048c299c012303dd0048c066c012306e30048c228c0123016d0048c21b4012301b70048c2064012301b3024c401860012006182fd8018607aa006181e880186079a006181e480186078a0061837e8018614460061851c8018610620061838680186009e006180268018607be0061819f8018608c2006181f18018607c20061859680186089e006180488018607860061856280186078e0061839a801860796006181ca80186079e006181e9801861656006185298018614ba00618381801860c1a0061803080536033e014d80c08053602fe014d81f580536020a048c8048c288c01230a390048c0f7c0123033f0048c20c40123070d0048c002401230b2d0048c013c012304610048c0f8c0123001d0048c155c01230b290048c061c01230b430048c02940123004d0048c150c012304670048c0f94012303e10048c1b24012303950048c0534012303d30048c15a4012303cf0048c2ab4012303cb0048c0f1c012300830048c256c0123039b0048c0eac012301d70048c024404370085010dc1c140437060d010dc1424043704d3010dc05e40437017f010dc066404370061010dc1ba4043707e5010dc0e4404370423010dc158c0437042b010dc0e240941) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa390030c0f7c00c303e30030c118400c308310030c1c3400c300090030c001400c305650030c0f2c00c303cf0030c0f4c00c30b2b0030c168c00c3062f0030c012c00c30b050030c007400c303e10030c17fc00c30b430030c10a400c309930030c03e400c3004f0030c013400c305430030c119c00c303e50030c1b2400c306bf0030c0e5400c303c10030c018400cb0a970032c113c00cb05570032c2a5400cb059b0032c0f5400cb03d10032c0f3400cb04030032c2c2400cb0b0b0032c151400cb03db0032c0e6c00cb00650045c2b24011701b90045c05b40117082b01ee401960756006580a080196030e00658333801960a3a006580bc8019602fe00658374801960fca006581c8801960856006581c580196071200658250801960e5604228030c0f8400c303df0030c012c00c305650030c0f2c00c303cf0030c0f4c00c30b050030c1b2400c303950030c0f8c00c3001d0030c06a400c300f90030c03ac00c3004d0030c0cfc00c304610030c150c00c303e50030c288c00c3075b0030c21c400c30b070030c0bac00c3039b0030c003400c30a950030c018400cb05af0032c1fc400cb03290032c229c00cb07150032c147400cb02ed0032c0b7c00cb01a30032c05b40e85006180758018600ae006180278018607be0061819f8018608c2006181f0801861446006183d5801860776006180c6801860f620061812a80a32001b04db0006c16bc001b00e1003940026030e0009851c8002607c2) (ReplayFast.packedGroup 0 0x30c288c00c3))))
def a5 : List (Nat × Nat) := [(2,0x3c015c09e048810406002f), (4,0x3c01c20ae04f02440f207102080c003e01d), (6,0x1abc2f00e004001e40e206002d0124070037), (48,0x2e803c015c09e04881e40e205a02080c003e01d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e70032c271c14b90061851c80186030e00618002801860aca006181e5801860012006182fd8018607aa006181e880186079a00618201801860786006181f0801860bfe006185a180186079e006181e9801860852006184c980186144600618418801860e1a006185a08018614820061816d8018607c60061800e801860fd6006183188018603520061802c8018607be0061819f8018608c2006182a18018602fa0061854c80186024e006181718018615360061805c80186015a006181478018608be0061841480186040a0061815b8018611d20a4e8004c28e4001303e10004c17fc00130b430004c0014001305650004c0f2c001303cf0004c0f4c001304290004c264c001305770004c06a400130a230004c20c40013070d0004c03ac001300a50004c01440013004f0004c0f8c001300090030c018400cb00650045c0d0c011700250045c022c012303c30048c100c012303cd0048c0f44012303d50048c1174012307e90048c1734012308c90048c177c012305a30048c0f6c01230a970048c2464012305750048c0ffc012306430048c15c40123006b03e84022e1446008b84188022e0e1a008b80278022e01f2008b83db8022e07c6008b80128022e068e008b81a18022e0aca008b81e58022e079e008b81e98022e01ee008b802c8022e00a2008b80258022e07be008b819f8022e0bfe008b82308022e08ce008b81f28022e07c2008b80558022e12f2008b83608022e0306008b80088022e0e3a008b82948022e087a008b83328022e0732008b83a48022e0b9a008b82b38022e05da008b82a28022e034a008b81ac8022e0fb6008b80bd8022e0da6008b80a08022e077e008b81758022e0322008b818e8022e02da008b84958022e026e008b84b28022e023e008b81468022e0e76008b83808022e0726008b81c38022e02c2008b859f8022e027a008b835c8125a00cb00610032c002400cb0a390032c0f8400cb05ff0032c2d0c00cb00050032c159400cb03cb0032c0f3c00cb03d30032c10a400cb09930032c15dc00cb01a90032c288c00cb08310032c1c3400cb00f90032c03ac00cb00a50032c012c00cb03df0032c0cfc00cb04610032c0f9400cb0b0d0032c2c3c00cb0a970032c25e400cb03c30032c100c00cb03cd0032c0f4400cb0b110032c15d400cb03d50032c15cc00cb045d0032c1fa400cb08cf0032c168c00cb03db0032c1b4c00cb016d0032c01940117019b0045c228c011700790045c21b4011701b70045c1ec4011704990045c0ffc011701b30045c20a4011706430045c100401170a3102b84019607aa0065822e801960b46006580d4801960fd2006581ed8019601d6006580528019608c2006585118019611920065836a8019609aa006583d88019600d6006581ff801960c8605708030c002400c30a390030c0f8400c305ff0030c2d0c00c300050030c159400c303cb0030c0f3c00c303d30030c10a400c309930030c288c00c308310030c1c3400c300590030c014400c3004f0030c012c00c303df0030c0cfc00c304610030c150c00c303e30030c019400c303d50030c0f4400c303cd0030c100c00c303c30030c25e400c306c10030c0184011700110045c0e7c011701250045c0684011700250045c1d24011703b90045c2a34011709750045c14a4011706650045c0694011703590045c051c011707590045c15140117017b0045c161c011704870045c0efc011704a90045c221c0117031d0045c04f40117016b0045c2594011708e10045c12bc0117056b0045c20440117012d012a4019600120065851c8019607c2006582ff80196168600658002801960aca006581e580196079e006581e9801960852006584c980196035200658511801961062006583868019601f20065806d80196009e00658230801960a860065822e801960d62006583f48019611be006582d180196149e0065858180196114e006580cc823ca00c30a390030c0f8400c305ff0030c159400c303cb0030c0f3c00c303d30030c10a400c309930030c06a400c300f90030c015c00c3004f0030c118400c305430030c0f7c00c30a230030c269c00c309790030c1b0400c300110030c2cdc00c3039f0030c049400c305a30030c2a3400c301470030c018400cb0a4f0032c0f6c00cb01bd0032c25b400cb09dd0032c067c00cb07c90032c06940b0d00618092801860aca006181e580186079e0061807b8018601d6006184188018607ca006181f18018607be006180dd8018606fa0061823c801860a560061840d8018613c60061837980186137a0061806080ae200130a390004c0f84001305ff0004c2d0c001300050004c1594001303cb0004c0f3c001303d30004c10a4001309930004c288c001308310004c1c34001300a50004c013c0013004d0004c1184001303e30004c0f7c0013017d0004c0074001300090030c018400cb03430032c0d3c00cb00650045c0f0c011704030045c0f34011703d10045c0f54011705e70045c291c011705cd0045c177c011705950045c2754011707050045c005c01170319022040196144600658418801960e1a0065857e801960aca006581e580196079e006581e9801960bfe00658230801960a86006581f18019607c20065836480196072a006580328022e152e008b854a8022e020a0ad48032c013400cb00f70032c0f8c00cb06790032c159400cb03cb0032c0f3c00cb03d30032c06a400cb00db0032c016400cb08310032c0f9400cb03df0032c0bac00cb039b0032c0eac00cb00650045c0a34011706f50045c1c4c011700b50045c22940ea10065813e8019600a60065802780196009a006582338019607c60065841480196070e0065815a8019607220065833f801960a7e006580bf8019613be0065828e8019606ae05888030c002400c30a390030c0f8c00c3001d0030c001400c30a230030c20c400c3070d0030c013c00c3004d0030c118400c303df0030c018400cb03c30032c100c00cb03cd0032c0f4400cb03d50032c173400cb044f0032c155c0b35) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x658386801960d86006581e1801960806006581e68019607a2006581ea801960fd200658132801960756006581f2801960736006581ef801960bfe0065819f801960aca006581e580196079e006581e980196029e006582ba801960aee006581e280196014a006580268019608ce006581f18019607c2006580c3801960dca0065803080196034200658042801960c1a0065838c80196103a006582f28019602fe006581ca80196020a0065812f801960fca006581c8801960282006581d38123a00c306c30030c0f0c00c304030030c0f3400c303d10030c0f5400c30a230030c20c400c3070d0030c03ac00c300530030c0f7c00c3033f0030c17fc00c304610030c0f8c00c3059b0030c1b5400c300e10030c1ec400c304770030c0ec400c302490030c17bc00c3033b0030c20a400c306090129400261472000981f0800260bfe000985a180026000a000982b2800260796000981e78002607a60009821480026132600098511800261062000983868002601ee000980278002608c2000981f18002607be000980be8002600120061837e801860fd6006180308019612ee0065800880196166e0065838e8019607720065829e8019605ce006583ed8293a00c300090030c1bf400c30a390030c0f8400c305ff0030c2d0c00c300050030c159400c303cb0030c0f3c00c303d30030c10a400c309930030c288c00c308310030c1c3400c304610030c0f8c00c303df0030c2d0400c302db0030c018400cb) (ReplayFast.packedGroup 0 0x196035200658511801961062))))
def a6 : List (Nat × Nat) := [(4,0x7802b813c09103c810406001f), (48,0x71015c09e04882000f207103201840b405402080c005c01e), (50,0x3880e5057027812208003c81c40c204101800b803c01d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91844c80246144600918418802460e1a0091807c8024600aa009181ef80246067e00918230802460d9200918192802460fae0091859b802460c5e009182d180246012200ad80a3802b6013200ad81ed802b6015600ad81ee802b6114e00ad83da802b6018e00ad83c8802b6085e06f28055c0f84015708510055c05bc0157015b0055c05ac01570867025640266064a0099807c8026601ee0099807580266009600998026802660bfe0099842a802661062009981f18026607c2009981ef8026606fa00998560802660d6a0099823c80266080a009982958026602b6009983e780266033e00998481802660346009984998026608e6009983838107a01230a230048c28e4012308310048c1c34012300ff0048c150c012300090048c2264012306c90048c0e7c012303250048c2ae4012303d50048c03e4012300eb0048c0154012303df0048c0cfc012305ff0048c1184012305630048c0fac012303cb0048c0f1c012300610048c2aec012303f90048c0244013308a7004cc1ed401330791004cc223c0889009182d18024607b6009181e38024607c6009181f08024607be009181ee80246129e00918428802461396009181c780246071a009184c680246025e009182e881d1200c30a230030c20c400c3070d0030c03fc00c3039f0030c0f7c00c304610030c150c00c307d70030c0c9400c300f70030c03ac00c3033f0030c0f8c00c3037d0030c2a8c00c30ac10030c11e400c3052b0030c224400c30acf0030c1bcc00c3093f0030c0a4c00c30829015f4002614460009851c8002610620009838680026009e00098025800260bfe000982308002607ca000981f08002607be000980be80026168600098002800260aca000981e580026079e000981e9800260852000984c9800260012006181f3801860db6006182d18018608ba006181ea8018607a2006181e6801860806006181e18018600c2009181188024612f2009181cc80246012200998174802660c960099838e8026615de05528048c28e4012303df0048c05f4012300050048c0024012306db0048c17fc012303e70048c168c0123045d0048c0f54012303d10048c0f34012304030048c0f0c012300610048c25e4012300110048c0f94012302310048c0e64012305650048c0f2c012303cf0048c0f4c012304290048c16d4012307690048c0f8401230b430048c264c01230a230048c20c40123070d0048c03e4012300f70048c01640123004f0048c1184012303e30048c024401330025004cc1edc013303b9004cc0bc401330359004cc0d5c013300a9004cc0efc013302ef004cc0644013305db004cc126c013302e1004cc03040133010f004cc1454057500918002802461472009182ff802460012009181f0802461686009182b2802460796009181e78024607a600918214802461326009180be802460db600918030802460462009181f3802460b460091822e8024607aa009181e880246079a00918201802460786009184bc802460b6a009183b480246163200918172802460286009180928024605fa00918511802461062009183868024601f20091802980246009e009180258024608c2009181ef802460116009185468024601220099817780266015200998178802660ab2009982a9802660aa2009982aa8026610e6009980cf8161a012301250048c17fc012303e70048c168c012305650048c0f2c012303cf0048c0f4c01230a230048c20c40123070d0048c03dc012300530048c1774012302f10048c024401330149004cc153c0133058b004cc0e0c013301a3004cc055c0133078f017040246024a009182ff8024607ce009182b2802460796009181e78024607a6009182d18024608ba009181ea8024607a2009181e6802460806009181e1802461166009181f28024607c600918444802461106009181708024602f20091808580246021a0091808480246017e00918393802460576009180b981eea011701250045c17fc0117027f0045c0f9c011705a30045c1174011703d50045c0f44011703cd0045c100c011703c30045c1afc011703c10045c1594011703cb0045c0f3c011703d30045c22cc011708310045c0f94011703df0045c1bc4011703390045c05fc011709d90045c0c9c011705530045c153c011706510045c221c011708830045c201c011704510045c1de4011701790045c0c74011704cb015d401861472006182ff80186000a006180048018604fe006181f3801860b460061822e8018607aa006181e880186079a006182018018607860061835f801860782006180be801860db6006182b2801860796006181e78018607a6006185118018610620061838680186009e006180268018608c2006181f18018607be006180308022e05d2008b85958022e0b1a008b82ca8022e13aa008b83828022e063209da8030c002400c300050030c288c00c30a390030c20c400c3070d0030c018400cb0b1f058b40186030e00618002801861472006182ff801860012006181f3801860b460061822e8018607aa006181e880186079a00618201801860786006180be801860db6006182b2801860796006181e78018607a600618214801860b6a006183b48018607c2006185a180186132600618511801861062006183868018601f20061806d80186009e006181f28018607c6006181ef80186148200618093801861526006182a2801860c5a006183ff80186015202f08004c28e4001303e10004c17fc00130b430004c0014001305650004c0f2c001303cf0004c0f4c001304290004c264c001305770004c0f14001301a90004c288c001308310004c1c34001300f90004c03ac001300db0004c0294001300590004c012c001304610004c2154001303e50004c0f7c001300090030c1b0c00c302630030c2c4c00c303c30030c098400c304030030c0f3400c303d10030c0f5400c307e90030c233c00c302650030c019400c3021d0030c29fc00c3092b0030c1d1c00c308eb0030c097400c308bf0030c198400c3006b0030c216400c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3d50048c0f44012303cd0048c0f24012303c50048c0024012301230048c150c012308990048c288c012308310048c1c34012300f90048c03ac012300550048c0f7c0123033f0048c1184012303e30048c0f8401230091008fc0f0c023f0af5008fc29f4023f03c7008fc051c023f03cb008fc0f3c023f00ad008fc02fc023f05a5008fc169c023f0b37008fc0434023f00ab008fc227c023f0437008fc1af4023f03f5008fc1ca4023f003d008fc2af4023f0829008fc1004023f0031008fc205c023f002d049d400f60792003d807c800f600aa003d82ff800f607ca003d81f1800f607c2003d81ef800f607ba003d84f2800f60fc6003d8016800f60baa003d801e8047e1052011f849d81002021b04290086c0f24021b03c50086c0154021b03e30086c0f84021b03df0086c0f6c021b086f0086c2514021b0abd0086c11a4021b08290086c07bc021b00310086c205c021b002d049d402fe0b4600bf855d802fe07b600bf8055802fe07ba00bf8453802fe0f6a00bf844781112015b03c30056c0f1c015b03cb0056c0f3c015b03d50056c0f44015b03cd0056c0f24015b00ff0056c288c015b08310056c1c34015b00f90056c03dc015b00eb0056c0f7c015b033f0056c17fc015b03e30056c0df4015b041b0056c0564015b0ac10056c1e4c015b04790056c154c015b054f0056c0fc4015b05b10056c196c015b088b0056c1ad4015b019f02c54024601fe009180048024602460091851c802460a86) (ReplayFast.packedGroup 0 0x48c28e4012300ff0048c2ae40123))))
def a7 : List (Nat × Nat) := [(4,0x1e00ae04f0244082030), (30,0x3b598d8ba25540e205041fc0ae04882000dc03e01800bc04001d), (48,0x1c0cbf05d00e2032012207d03c81c40b404101800bc03a019), (50,0x7102820e106482b813c09103c010405c01d), (69,0x1c409604782300e1057027412207802d012407c030017008003e019), (72,0x6af07803901c20ae04881e40e205a02080c005e01d), (76,0x1dac388141070832413e09104001f40f207102d015807002f011008003a019), (85,0x7101fe0fd070834014009f), (86,0x6b035797443880e1068028012207d03c81c40c805a02080c005e01d), (95,0x3819a1c38817e0bc04b81c80e1068028013e08003e01e40e206401f00e006002f), (134,0x6af31b174438814107e02b813009104001f00f2072038819007c030017808003a018)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72f05014020614720081807f802061572008180ca80206000a008180eb802061102008182a1802061132008180c48020602fa008180488020611260081836480206010200608048c0f54012303c30048c2a04012303c70048c0fe4012303cf01e54020607c6008180108020607aa0081807f80206144600818418802060e1a0081823080206073e008183e6802060ac6008181f58020607f2008181e58020615020904801ec0184007b05fb001ec0f54007b03d1001ec0f34007b03c9001ec0f14007b06fd001ec28e4007b0009001ec075c007b0123001ec150c007b0899001ec288c007b0831001ec1c34007b0461001ec0204007b0197001ec051c007b0091001ec1b24007b0735001ec083c007b01c1001ec081c007b03c3001ec21c4007b03c7001ec0fbc007b03cb001ec0f3c007b03d3001ec10a4007b07eb001ec16d4007b0095001ec18d4007b00ab001ec1904007b00cb001e402560786009581e3802560796009581e78025607a60095821480256034e00958511802561062009583868025601ee009580758025600ae009580268025607be0095819f8025608c2009580dd8025606fa009580ac802561582009583ab802560c56009582a9802560cb60095827f80256033e0095838b802560b160095822f802560346009581b8826c2012306fd0048c288c012308310048c1c34012300f90048c0154012303df0048c0cfc012304610048c150c012308550048c0f8c012303e10048c0c94012307d70048c053401230b370048c15fc012305690048c16d4012307ed0048c0124012306350048c02ac012306410048c1ed4012306850048c032c012307910048c10bc0123045f0048c21c407dd00498511801261062004983868012601ee00498075801260096004980268012608c2004982a18012610aa004981f28012607c6004981f08012607be004980dd8012606fa004983ab801260d06004983e780126033e004982c5801260346004982a680126009206468040c0184010306fd0040c28e4010300090040c075c010301230040c150c010308990040c288c010308310040c1c34010300f90040c03ac010300db0040c0f7c0103033f0040c17fc010300810048c1b24012302070048c080c012303c30048c0f1c012303cb0048c0f3c01230a3d0048c0f4c012301450048c10a4012307eb0048c2824012305b50048c0384012300dd0048c154c012306410048c2b04012300ab031a40206144600818418802060e1a0081802a8020608c2008182a18020607c60081859b8020607a6008182b480206079e008182b1802060796008184e7802060102009181e3802460ad600918404802461052009182d4815b200c30a390030c002400c301d70030c048c00c305430030c226400c30a230030c20c400c3070d0030c03e400c300550030c118400c303e10030c03fc00c30ab90030c0f5400c303d10030c0f3400c303c90030c0f1400c300910030c06a400c30061004ac051c012b0099004ac1b24012b03c3004ac0f1c012b03cb004ac0f3c012b03d3004ac0fe4012b00ad004ac0324012b0649004ac10dc012b05a5004ac169c012b06bd004ac0434012b03f5004ac02a4012b0095008fc1ca40079009980a38026603520099807f80266024600998511802661062009983868026601f20099802a8026607be0099819f8026608c2009982a18026610aa009981f0802660fae009980a6802660132011f83248047e025a011f859b8047e0d8e011f81e98047e0782011f81e78047e0796011f81e38047e09b2011f80a48047e037a011f831b81ca2013300ff004cc0f7c01330a23004cc118401330543004cc20c4013307d7004cc1c34013300f7004cc03ac0133033f004cc2154013303e3004cc0df40133011f004cc11e40133052b004cc1a0c013303d3004cc16c40133032b004c4018607aa0061807f8018600c201e1836480786078601e1854080786078e01e181fc80786079e03ca80ebc048c03af046700ebc0f9403af03e300ebc0f8403af03df00ebc046403af014300ebc27d413d90061807f80186144600618418801860e1a0061807c8018600aa0061823080186073e006182b18018607d6006181e98018607960061859b80186078e0061832480186078600608048c03fc012300090048c048c01230a390048c150c012308990048c288c012308310048c1c34012300550048c014c0123004d0048c0f7c0123033f0048c1184012308550048c0f8c012303e10048c024403af03d300ebc0f3c03af03cb00ebc0f1c03af03c300ebc1b2403af032500ebc1f5c03af039f00ebc158c03af014700ebc047c03af012d00ebc052403af014d00ebc1b1c03af03c100ebc058403af01bd00ebc1ca403af032300ebc18dc03af06ff00ebc1a74133d01bd8511806f607be01bd81f0806f6106201bd842a806f6067e01bd8386806f601fe01bd80a6806f6029201bd8230806f60a8601bd83eb806f6064a01bd81f1806f6127e01bd8567806f60ada01bd8414815aa02c303e300b0c0f8402c301af00b0c1dcc02c3085f00b0c15ac02c3082900b0c041c02c3051300b0c15b402c3018b03044053601d6014d802580536086a014d803e81f3a0293005500a4c0f7c0293076f00a4c1bd40293056d00a4c20a40ad5012d8511804b61062012d8386804b60096012d82a1804b607be012d81ed804b60156012d81ee804b6106a012d82f9804b6034a012d82a4804b6033e0586808fc288c023f0831008fc1c34023f00ff008fc150c023f0899008fc0f3c023f03cb008fc0f1c023f03c3008fc1b24023f039f008fc158c023f03df008fc1184023f07d7008fc0c94023f0881008fc03dc023f00eb008fc0164023f0055008fc012c023f033f008fc2154023f03e3008fc0df4023f0ac1008fc2a8c023f0479008fc14ac023f0683008fc15fc023f045f008fc0cac023f06bf008fc0264023f03c1008fc21bc023f0637008fc1ca4023f037b008fc241c023f093f008fc2b3c023f074f008fc0efc023f0941008fc007c0ced) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x34d0048c12cc012306790048c008401230ae90048c0244012b06c9004ac0f0c012b0af5004ac0f1c012b03cb004ac0f3c012b03d3004ac0434012b00ab004ac0f74012b0abd004ac1674012b0829004ac1dbc0801009180d08024612ea0091851c8024607c60091801080246028e009180ca80246000a0091809180246144600918418802460e1a0091802c8024600a20091802580246009a009181ef80246067e009182ff8024608c2009182a1802460dfe009183e6802460a8e009180d180246107a009180bc80246096a009182c58024609220091801b8024600620091843080246095200918048802560d8a009581628025612ca0095841480a62012303ad0048c1be4012305ad0048c05940123) (ReplayFast.packedGroup 2 0x30c020400c301470030c28e400c300ff0030c2ae400c303d50030c0f4400c303cd0030c0f2400c301950030c001400c301230030c150c00c308990030c288c00c308310030c1c3400c300f90030c03dc00c300590030c015400c3004d0030c118400c303e30030c0f8400c303df0030c01840123))))
def a8 : List (Nat × Nat) := [(30,0x3c01c20ae04882000f205a02080c005e01d), (36,0x3b587101c20d005002000fa07902080c003a019), (48,0xf007082440f207102080c005e01d), (64,0xf00708320122079038810406002f), (164,0xbf01c40a08244100079038819c06002f), (166,0xa082dc10007902a80f0070037019008003a019), (176,0x17e038812e096039019209103881ac06002f), (222,0x5f82aa071012207903881a80b404101800bc03a019), (235,0x1c4070833c13e091)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12d81e2804b60d92012d8511804b61062012d8386804b600ae012d802a804b607be012d819f804b608c2012d842a804b607c6012d8317804b60d7a012d81fa804b6023e012d81ff804b61052012d8200804b60062012d83b7804b60de6012d81a8804b606f2012d8394804b61276012d8016804b608a6012d818980112023f00ff008fc03ac023f06f5008fc02d4023f070f037940436032a010d81f18043607c2010d80d7804360ee6010d82f88043609a2010d842f8043607fe010d80c68043602be010d8414804360726010d8226804360802010d80c58182201df06c90077c0f0c01df03c70077c0f2c01df03cf0077c0f4c01df04290077c03fc01df01950077c288c01df08310077c1c3401df00eb0077c015401df00510077c118401df03e30077c0f7c01df03fd0077c1d6c01df063d0077c287c01df08710077c20a401df044b0077c100401df00310077c205c01df002d049d402fe010200bf8030802fe01fe00bf80ca802fe000a00bf8511802fe147200bf8418802fe0e1a00bf81ef802fe067e00bf82ff802fe10aa00bf81f0802fe064a00bf80a6802fe019600bf80ef802fe017e00ef81e9803be078600ef81e7803be079603c68065c03fc019703df0065c288c019704610065c150c019708310065c1f5c0197057f0065c1b5c0197070d0065c03ac019700db0065c012c0197033f0065c2154019703e50065c06a4019700af0065c1dfc0197069d0065c1d1c019701b70065c13ec019704c10065c0ff4019705af0065c15a4019701b30065c1c2c0197015d0065c26ac019704990065c05b4095500bf807f802fe07be00bf8511802fe08c200bf82a1802fe106200bf83eb802fe07c200bf842a802fe067e00bf8386802fe029a00bf82bf802fe032e00bf8075802fe00aa00bf8029802fe009600bf80be802fe03be00bf81e9802fe079e00bf81e5802fe078e00bf80a4802fe015a00bf80de802fe112200bf8484802fe07fa00bf83a3802fe00fe00bf8343802fe016a00bf8489802fe0b7a00bf8208802fe083e00bf8180813b2015b04d900b04020600c20081807f802061472008180ca80206000a0081836b802061102008182a1802061132008180c480206144600818418802060e1a008181ef80206067e008182ff8020602fa00818040802b6015a00bf8364802fe078600bf81e3802fe079600bf81e7802fe07a600bf8065802fe017e00ef80ec803be029e08048065c28e4019705430065c0654019700050065c2264019708810065c1b5c019700610065c0204019700ad0065c1b24019703c30065c0f1c019703cb0065c0f3c019703d30065c03fc01970a230065c20c40197070d0065c0f7c0197033f0065c17fc019701a90065c2bd401970a5f0065c0f340197014f0065c0f44019705cd01ea402fe07c600bf8418802fe08c200bf8511802fe0e1a00bf802c802fe004200bf8574802fe01fe00bf8075802fe009a00bf82ff802fe07be00bf805f8032e07aa00cb82e68032e0fde00cb819e81832017f03c3005fc0f1c017f03cb005fc0f3c017f03d3005fc03fc017f0195005fc288c017f0831005fc1c34017f00eb005fc0154017f0051005fc0f7c017f033f005fc17fc017f0461005fc0f8c017f03d1005fc0fac017f03cd005fc053c017f03c9005fc287c017f0713005fc20a4017f076f0200402b607be00ad81f1802b608c200ad8511802b6106200ad8386802b601f200ad807f802b6096600ad80ca802b601d600ad802a802b6009600ad82a1802b6073e00ad82ba802b6079a00ad8056802fe0d8200bf8119802fe078600bf857a802fe0e8e00bf803f802fe078e00bf8053802fe101200bf81e5802fe0be200bf81f5802fe0bde03d48056c158c015b0a230056c20c4015b070d0056c03dc015b00590056c0134015b04610056c119c015b03e50056c0f8c015b03250056c19e4015b00210056c1dd4015b04ef0056c0bd4015b06ff0056c1f34015b05470056c1734015b02f70056c0efc015b039b0056c05b4015b03f10056c068c015b01790056c0644015b00310056c04dc015b02bd0056c05940f01008180308020601fe0081851c802060a86008180ca80206000a0081844c80206031200818511802061062008183868020601d60081802a8020600a6008181ef80206067e008182ff8020608c2008181f18020607c2008180be80206010200ad8364802b6078600ad81e3802b6079600ad81e7802b607a600ad8048802b60aea00ad8100802b614be00ad81f5802b6079a00ad80d4802b607aa00ad81e4802b6142200ad8213802b603ce00ad8070802b6105200ad8200802b6012a00ad8402802b60dca06d4804ac11dc012b03b1004ac17bc012b033b03044024601d6009180a780032010300ff0040c288c010308310040c1c34010300eb0040c012c010303e10040c0f7c0103039f0040c158c010303d30040c1dec010301df0040c02bc0d150061807f801861472006180ca80186000a00618440801860a860061844c80186031200618511801861062006183868018601f20061802a8018607be0061819f8018608c2006181f18018607c2006180918018603ae0061855c8018607aa006181e880186079a006181e480186078a0061804080186028e0061803080246118a0091831c8024607860091857a80246078e009181e580246079e009181e98024607f20091806480246086e0091835e8024607ee0091804880256166e009582d2802560b4e009580d0802560966009583948025612ea0095804a802b6013200ad855e802b60dc200ad8414802b6080200ad83b7802b60e1200ad819a8141a013303db004cc02ac07b9009581e180256078e009581e580256079e009581e98025601fe00958511802561062009583868025601f20095807b8025601d6009581f18025607be009581be8025602b2009580778025608f2009582a6802560b62009580d18283a012303c30048c0f1c012303cb0048c0f3c012301230048c03e4012300eb0048c01540123041b0048c1924017d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x195002dc001400b70899002dc02fc00b706c9002dc020400b70197002dc018400b700ff002dc062400b70a23002dc20c400b7070d002dc03e400b700eb002dc029400b70055002dc014c00b7004d002dc0f7c00b7033f002dc17fc00b70461002dc0f9400b703e3002dc0f8400b7017d002dc034c00b703c9002dc0f3400b703d1002dc0f5400b7045d002dc17a400b70a11002dc1fa400b709fd002dc233c00b705cd002dc168c00b703db002dc05b400b706e5002dc109c00b7039b002dc1b5400b700e1002dc11dc00b70ae5002dc125400b703b1002dc025400b705ef002dc15cc00b701ad002dc0cf400b701b5002dc17c400b70ae3002dc1e9c00b7018d002dc00b400b7003f002dc13ac00b7005b0077c127401df051f0077c03bc025b05610096c0e4c04a900ef81ea803be01d600ef8052803be071200ef80b1803be0fea00ef8252803be09ee00ef809c803be00d605708069c28e401a705430069c065401a700050069c226401a700bf0069c1b2401a703c30069c0f1c01a703cb0069c0f3c01a703d30069c020401a700610069c03fc01a70a230069c20c401a7070d0069c03ac01a700550069c014c01a7004d0069c0f7c01a7033f0069c118401a703e30069c03bc01a706e50069c043401a7012d0069c169401a705a70069c154c01a705970069c038401a707b10069c125401a703b10069c0ffc01a7033b0069c20a401a704010069c19fc01a7053f0069c13c401a706190069c034c102d) (ReplayFast.packedGroup 0 0xb70a39002dc150c00b7))))
def a9 : List (Nat × Nat) := [(45,0x1e009103c81c40c805a02080c005e01d), (48,0x780384122079038810406002f), (64,0x780320122079038810406002f), (72,0x6af0a083e01c008003c81c40b404901c00dc060020), (74,0xd6217809602000f207603881900b003b01c00dc06002d), (76,0x3b587101c20d0050027c0fc07c), (86,0x17e038812e096032412207103580f806002f), (95,0x1e009103c81c40b404101800bc03a019), (101,0x7101f00f0070027c0f207103281680a804101800bc032014), (134,0xbf45d10e204b82580f0064830012207103580f806002f), (143,0xe0614103c81c40d406402080dc060029)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74b0034c00bc00d303730034c07a400d308170034c20a403d50061851c801860a86006180ca80186000a0061844c801860d92006181e180186078e006181e580186079e006181e9801860852006182da801860bf6006181ea8018607a2006181e6801860792006181e2801860e6a00618511801861062006183868018600aa006180298018607ca006181f18018607c2006181ef80186007200618342801860c82006180b68018600c2006980f5801a6127600698466801a6005a08168030c28e400c303e50030c0e6c00c305fb0030c0f5400c303d10030c0f3400c300a50030c015c00c303df0030c05f400c30a230030c20a400c305d50030c26bc00c301a30030c022400c3084704bf4016e032a005b801e8016e0086005b837e8016e1472005b80028016e1102005b80c48016e1446005b84188016e0e1a005b80758016e00aa005b80258016e009a005b81ef8016e067e005b82308016e0a86005b842a8016e07c2005b80be8016e0fae005b81928016e029a005b859b8016e0afe005b81e98016e07fa005b81e78016e00fe005b81e58016e1226005b82de8016e1012005b83528016e078e005b84388016e0826005b81e18016e07de005b82dc8016e0d7e005b81e08016e0e52005b84838016e0a6a005b82328016e145204ea8021c28e4008701950021c0014008708810021c150c008708990021c288c008708310021c1c34008700590021c0154008700530021c1184008703e30021c0f84008700ff0021c0184008700810021c016c0087034d0021c21c4008700430034c01a4010b06390042c0f14010b0a170042c15ec010b03c90042c10b4010b00310042c1dbc010b03cd0042c0f44010b03d50042c1174010b05ef0042c112c010b0ae90042c03d4010b00bb0042c0d740a490069851c801a6032a00698002801a6110200698030801a601020069802d801a6008600698360801a60786006981e3801a60796006981e7801a607a60069807f801a6144600698418801a60e1a00698075801a600aa00698029801a600a200698025801a608c2006981f1801a607be0069803480216015e00858216802160e8e008581138021610520a1e8034c016c00d3034d0034c03fc00d301950034c001400d301890034c288c00d30a390034c20c400d3070d0034c03ac00d300a50034c015400d3004b0034c118400d305430034c0f8c00d3017d0034c021400d307470034c01fc00d306870034c029c00d308090034c1efc00d305f10034c01a401af00d70077c10dc01df06210077c13d401df04170077c0c3c09d50085851c80216032a00858002802161102008580308021601020085802d80216008600858360802160786008581e3802160796008581e78021607a60085821480216069a0085807f80216144600858418802160e1a008580758021600aa008580298021600a200858230802160a86008581f18021607be008582e680216143e008581fe8021607aa008584148021607a20085811380216079a008583b78021607920085808681bca008703df0021c0f8c008704610021c288c008708310021c1c34008700f90021c03fc008704b30021c065c008706d70021c2204008705430021c2264008701950021c03dc008700eb0021c036c0087004d0021c0f94008706790021c010c010b06c90042c021401df01a90077c02bc01df077f0077c2bd401df01b70077c0f3401df03d10077c0f5401df045d0077c173401df05a30077c0edc01df03dd0077c0f6c01df05730077c05b401df015d0077c21a40931008582a18021611320085844080216032e00858021802160d92008581e180216078e008581e580216079e008581e98021607c6008584188021608c200858511802160e1a0085802c8021600420085857480216009a0085807b8021601fe0085833c80216069a008584388021607be0085807c802160966008581a38021601d6008580528021600a600858028802160bfe0085803380216010a00ef8382803be0c1a00ef82f2803be02f200ef819c803be067a00ef823c803be0fde00ef82d8803be07aa00ef81fc803be07ba00ef81ed803be07a200ef808c803be028200ef81e6803be079200ef8069803be07fe00ef8414803be069200ef8200803be12fa00ef8003803be09e200ef81f8803be036206f88069c02d40cd1004381f18010e1062004382308010e1446004383868010e00b2004380108010e15d2004380268010e01ee0043807f8010e0cf2004381a68010e10e2004381a38010e01d60043806d8010e07be0043819f8010e10aa004381f08010e02fa004381928010e0eea0043837f8010e0f9a004382a38010e107a0043801b8010e0062004380618010e0796004381e78010e07a6004380338010e015e004381bf8010e0efe0043834e8010e131e004380218034e09f600d383488034e09c600d3803781082018703c70061c0f0c12090067806d8019e00aa006781f18019e07be006782148019e0e26006781fe8019e0186006780538019e01be006780178019e0a46006783e98019e097e0067818b8019e00ce0ad8802dc018400b700ff002dc28e400b70195002dc001400b70881002dc150c00b70899002dc288c00b70831002dc1c3400b700eb002dc015400b70053002dc0f7c00b7033f002dc118400b703e3002dc0f8400b7005b0069c1b0401a703c30069c0f1c01a703cb0069c0f3c01a703d30069c02fc01a706390069c076401a703c50069c285c01a703c90069c15ec01a703cd0069c10b401a703d10069c0f5401a704270069c01c401a700e1004a402fe01fe00bf8511802fe106200bf8386802fe01d600bf8025802fe07c200bf81ef802fe0ef600bf80ef802fe015e068a802dc018400b700ff002dc28e400b70543002dc065400b70005002dc226400b70a23002dc20c400b7070d002dc03ac00b70055002dc0f7c00b7033f002dc118400b703e3002dc0f8400b700bf002dc1b2400b7005b0069c1dfc01a70af50069c038401a703cd0069c0f4401a703d50069c109c0b99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x145004c400f60086003d837e800f61472003d80ca800f6000a003d8440800f60a86003d844c800f61446003d8418800f60e1a003d801e8016e0d82005b80ed8016e0786005b859b8016e078e005b81e98016e079e03ca801ec010c007b06fd001ec28e4007b0543001ec0654007b0005001ec2264007b0a23001ec20c4007b070d001ec03dc007b00eb001ec0154007b0051001ec0f7c007b033f001ec00f400b7005b0030c1b2400c3020b0030c083c00c303c30030c1b9400c308710030c0f1c00c303ef0030c0f2c00c303cf0030c0f4c00c304290030c154c00c305970030c23c400c305b50030c038400c304950030c18d400c304df0030c0cec00c301b50030c0dfc00c300610034c117c00d3) (ReplayFast.packedGroup 2 0x2dc28e400b703e3002dc008400b70a23002dc20c400b7070d002dc013400b700f7002dc19e400b706fd002dc220400b700f9002dc118400b7017d002dc1dd400b706ff002dc1f3400b7097f002dc22dc00b700c3002dc0f2c00b703cf002dc0f4c00b70429002dc1fac00b703fd002dc048c00b7))))
def a10 : List (Nat × Nat) := [(30,0x78024410007902d010406002f), (33,0x3c0122079038810406002f), (45,0x3c013e09104001e40e005b02080c003a019), (51,0x3ab1abc38814107002000f807903881a80c806002b012006002f), (95,0xd5e1c407001e40e205a02080c005e019), (97,0x6340e2050413809102e816c082019), (105,0x9401e40e203701800bc052024)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37801b800e61392003982b7800e6008e052c801bc0f4c006f03cf001bc0f2c006f03c7001bc0f0c006f0461001bc288c006f0831001bc1c34006f0055001bc15a4006f00c9001bc10dc006f0195001bc0144006f004d001bc0f7c006f033f001bc150c006f03e5001bc0f8c006f0193001bc20a4006f0397001bc0444006f09c9001bc175c006f056b001bc26fc006f0037001cc00e4010b00470042c241c010b05f904d64010e064a004382ff8010e07ce0043836b8010e1446004384188010e0e1a004381f28010e07c2004382148010e0b6a004384298010e0086008581f48021600ea008583b68021602b6008580548021602da008580b7802160df60085848e802160d42008584338021610be008581d48120200eb0a23003ac20c400eb070d003ac036c00eb03df003ac0cfc00eb0855003ac031c00eb021f003ac19c400eb0697003ac10ec00eb0601003ac1a740a41004382148010e0b6a004380918010e064a004382ff8010e07ce004382d18010e01ee0043802b8010e0096004380268010e07be0043819f8010e07ca004381f18010e1446004382ee8010e1582004383b68010e0aa6004380ad8010e002a0043832b8010e0bc6004382818010e033e004382e08010e13620043830f8010e0346004382c58010e1206004380a280bca005f0a390017c0654005f00050017c2204005f05ff0017c010c005f002f003ac03ec00eb0101003ac01f400eb00750042c1b04010b023d0042c0f0c010b01230042c0f1c010b003d0042c0f2c010b03d301e7401f61472007d82a1801f61132007d82ff801f60d92007d8105801f60786007d8091801f6078e007d801e801f60796007d81e980f3a00eb002f003ac03ec00eb0043003ac28e400eb0195003ac001400eb0881003ac288c00eb0831003ac1c3400eb004d003ac17fc00eb03e3003ac01f400eb0123003ac01d4010b003d0042c0084010b03d30042c191c010b03cf0042c0f2c0185007d8192801f6005e007d8080801f60086007d80ca801f61446007d851c801f61062007d8386801f600aa007d8028801f60096007d8026801f607be007d819f801f608c2007d81f1801f612de007d83af801f60852007d849f801f607a6007d8164801f6079e007d8414801f60796007d82eb801f60542007d84b2801f61452007d801b812ea00eb002f003ac03ec00eb0043003ac065400eb0005003ac288c00eb0a39003ac20c400eb070d003ac015400eb004b003ac17fc00eb0461003ac0f8c00eb03e1003ac0f7c00eb0123003ac075c00eb003d003ac0f4c00eb0569003ac0f3c00eb03cb003ac0f1c00eb0075003ec0f0c00fb003f003ec018400fb05a902b6401d6024600758192801d61472007581ef801d6067e007582ff801d61446007582a4801d60a060075803a801f600fa008582b1802160afe008580a38021613f605b48030c0f4c00c303cf0030c0f2c00c303c70030c28e400c301950030c001400c308810030c150c00c308990030c288c00c308310030c1c3400c300550030c014400c3004b0030c013400c303df0030c0cfc00c304610030c064c00c308290030c26a400c3056b0030c272400c308490030c0cbc00c3080d0030c1afc00c303c10394400f612d6003d80df800f607ca003d8214800f60fd6003d82da800f611a6003d846a800f6129e003d84f7800f602b6003d81d6800f60242003d837d82182005f00430017c28e4005f01950017c0014005f08810017c150c005f08990017c288c005f08310017c1c34005f00eb0017c0164005f00550017c014c005f00510017c012c005f03df0017c0cfc005f04610017c0f8c005f003d0017c0184005f01db0017c00bc010b023d0042c1d1c010b007f0042c23ac010b08090042c0204010b02230042c20a4010b02290042c141c010b08170042c0dc4010b03730042c23340f11008183b0802061062008181f18020607c2008181ef802060c36008183a58020612ca008182ad81e22005f00430017c28e4005f01950017c0014005f08810017c0184005f06c10017c0f0c005f03c70017c0f2c005f03cf0017c0f4c005f07eb0017c10a4005f07610017c150c005f08990017c076c005f003d0017c0d34005f08710017c0fbc005f05fb0017c0f54005f03d10017c0f34005f0a230017c20c4005f070d0017c03e4005f00f70017c03ac005f00db0017c0154005f00510017c012c005f03df0017c0cfc005f05ff0017c1184005f03e30017c0f84005f01230017c075c005f02390017c1f0c005f00690017c20a4005f02290017c16a4005f002f0040c010401030a090040c08d4010301470040c0264010305c903bb401a60792006980ca801a607c6006981ef801a60baa006981ff801a60a6a0069801b8259200c300430030c00f400c3034d0030c21c400c303ef0030c17ec00c303d50030c0f4400c303cd0030c0f2400c303c50030c1bf400c30a390030c150c00c301950030c001400c308990030c288c00c308310030c1c3400c300f90030c03dc00c300eb0030c029400c300590030c015400c300530030c014400c3004d0030c0f7c00c3033f0030c17fc00c304610030c0f8c00c3017d0030c19e400c300210030c2ba400c3005b0030c1b2400c307350030c0f0c00c303c70030c0f2c00c303cf0030c0f4c00c304290030c018400d303fd0034c183400d303390034c0cf400d300690040c117c010307950040c07a4010308290040c07ac010300310040c25a40103093b0040c11b4010308450040c0efc010307530040c0dc40103002d0040c0d64010307d50040c131c010305a90040c164c010309c70040c033c09c9006981ef801a60e960069806f801a6005e006980f4801a6098a00698414801a606e60069840b807aa00c306c90030c0f0c00c303c70030c0f2c00c303cf0030c0f4c00c307eb0030c084c00c303470030c0d0c00c306fd0030c0f5c00c305fb0030c0f8c00c303e10030c0f7c00c301d70030c0fe400c307c30030c085400c3094f0030c214400c303ad0030c05ac07f5) (ReplayFast.packedGroup 3 0x398021800e60b6a00398010800e609de0039833c800e610a6003983b6800e60dfe003981df800e607d200398055800e60062003984e5800e6028a02c2801bc17fc006f03e7001bc0654006f0a23001bc20c4006f070d001bc0154006f0053001bc012c006f004d001bc0f7c006f033f001bc1184006f03e3001bc0f4c006f0569001bc0f3c006f00c9001bc1d34006f03cb001bc10dc006f03c7001bc0f0c006f06bf001bc0f04006f0037001cc15b400730967001cc10b40073076f001cc19fc0073053f001cc1ca4007308ad001cc250c007301cf001cc136402c100378192800de032a00378511800de106200378386800de00aa00378026800de08c2003781f2800de07c6003780c9800de1052))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2fd0021c10a4008700750021c16d4008703fd0021c1db4008707750021c1a24008704f90021c0604008705530021c15440087079d0021c21ac00870185022a400e6064a003982ff800e607ce00398440800e6144600398418800e60e1a0039807b800e600b200398026800e608c2003981f1800e60246003980eb800e6006e00398214800e600ea) (ReplayFast.packedGroup 1 0x8703250021c0f9c008705a30021c1b5c00870a230021c20c40087070d0021c012c0087004d0021c150c008703e30021c0f7c0087))))
def a11 : List (Nat × Nat) := [(23,0x1e009103c810406002f), (27,0x6ae0e2033813809104001e00e204101800bc03a019), (28,0xe2038413e09104001e00e204101800bc03a019), (30,0x1abc3880f8078038414009f04081f00e0041), (33,0x1abc3880f8070027c13809804001e00e204101800bc03a019), (48,0x1ab8ba00f006702b412208102080c005e019), (52,0x18d8ba25540e204b8250118054013c07c03801800bc040019), (58,0xed46af0e202000fe07102080c005e014), (62,0xf004f824410207c0380180082018), (64,0x38817809d04a02300f004e02000f207002d80f80700300148080038019)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3250018c258c0063093f0018c0a9c006308290167400b61472002d82ff800b6005e002d81f3800b60b46002d822e800b607aa002d81e8800b6079a002d82a1800b6032a002d8002800b61132002d8511800b61062002d8386800b600aa002d8230800b6005a003184b5800c602060031801b800c6006200398364800e6043200398106800e615ea00c2801bc17fc006f03e7001bc168c006f045d001bc0f54006f03d1001bc0f34006f0881001bc0654006f0a23001bc20c4006f070d001bc0154006f0461001bc1b04006f0245001bc08fc006f0af5001c400c6005a00318081800c61472003182ff800c6005e003181f3800c6032a00318002800c6110200318511800c6106200318386800c607be0031819f800c608c2003181f1800c6064a00318018800de12de00378214800de07a6003781e7800de0796003781e3800de0786003784aa800de127e00378042800de105202ca8018c0c940063002d0018c28e4006305ff0018c00bc006303e70018c0654006300050018c288c006308310018c1c34006300550018c014c0063004b0018c0134006303df0018c0cfc006304610018c150c006303e30018c075c00630031001bc0f4c006f0569001bc0f3c006f00c9001bc1d34006f03cb001bc10dc006f03c7001bc0f0c006f0061001bc259c006f05d1001bc15b4006f067b001bc10b4006f067f001bc14fc014d003180ca800c6000a00318091800c6064a00318016800c61472003182ff800c6005e003181f3800c6144600318418800c60e1a00318026800c607be0031819f800c608c2003181f1800c607c200318214800c60b6a003184c9800c611a200318401800c613de003184fd800c6153e003184e5800c6030a003180a2800c611660031837f800c6127e02c28016c28e4005b05ff0016c00bc005b03e70016c168c005b045d0016c0f54005b03d10016c0f34005b03c90016c0f14005b01950016c0014005b08810016c150c005b08990016c288c005b08310016c1c34005b00550016c1184005b03e30016c0f7c005b017d0016c00dc005b01dd0016c1b24005b01e30016c085c005b01c30016c2584005b03c30016c2bd4005b086f0016c1ca4005b03c70016c0f2c005b03cf0016c0f4c005b04290016c087c005b04690016c0864005b00c30016c0834005b00c70016c20a4005b01ed0016c00c4005b08170016c00b4127500c781e18031e078e00c781e58031e079e00c781e98031e085200c782d18031e08ba00c781ea8031e07a200c781e68031e079200c780ca8031e144600c784188031e0e1a00c7806d8031e00aa00c780288031e009a00c781ef8031e067e00c782308031e0a8600c781f28031e07c600c782ea8031e07fe00c782f88031e076600c7827a8031e0c4200c7847b8031e150600c7838f8031e008e00c7828d8031e0bf209848061c1b24018703c30061c0f1c018703cb0061c0f3c018703d30061c17fc018701c30061c0f9c018705a30061c1174018703d50061c0f44018703cd0061c0f24018703c50061c2584018707290061c085c018703e50061c0f8c018703e10061c048c018701d70061c056c018702090061c1b84018701710061c1cbc0f2d0037851c800de0bfe00378017800de07ce003782d1800de08ba003781ea800de07a2003781e6800de0792003781e2800de032a00378002800de110200378511800de106200378386800de00aa00378029800de07be0037819f800de08c2003782a1800de07c60037801b8030e0d8200c381218030e12ba00c381e18030e15ea00c384378030e078e00c381e58030e079e00c381e98030e085200c382348030e008600c384148030e045600c383b78030e0b6200c383848030e021a00c38521808da008703c30021c0f1c008703cb0021c0f3c008703d30021c168c0087045d0021c0f54008703d10021c0f34008703c90021c0654008700550021c1754008703ff0021c17c4138100398440800e60d82003981e1800e6078e003981e5800e6079e003981e9800e60bfe003981f3800e60b460039822e800e607aa003981e8800e6079a003981e4800e6078a003984ae800e60486003981f2800e607c6003981f0800e60246003980eb800e602b60039811d800e60dc2003980b8800e60e5e0796801bc2204006f0543001bc2264006f0a23001bc20c4006f070d001bc17fc006f0461001bc0f8c006f0039001bc010c006f03d3001bc0f3c006f03cb001bc0f1c006f03c3001bc00dc018700210061c24140f99003782ff800de0a860037844c800de11020037801c800de0086003781e9800de079e003781e5800de078e003781e1800de064a003781f3800de032a00378511800de106200378386800de014a0037802a800de00a600378025800de009a003781ef800de067e00378230800de07c60037801b8030e105200c382b68030e0ba200c382168030e0ede00c3833f8030e0a7e00c3849f8030e128200c384a38030e09f200c380538030e086e00c382db8030e0a2e00c3806a819aa014f03cf0053c0f2c014f03c70053c0f0c014f09df0053c22b4014f05030053c02b40ac5008981f28022607c60089831181e7a006f05ff001bc150c006f0899001bc2204006f0039001bc010c006f03d3001bc0f3c006f03cb001bc0f1c006f03c3001bc00dc011301190044c0f9c011301950044c288c011308310044c1c34011300550044c01440113004b0044c0134011303df0044c0cfc011304610044c0f8c011305d70044c15ac011305f10044c2b0c011305330044c0214011300890053c251c014f057f0053c066c014f079d0053c01ec014f06dd0053c218c014f01850053c06040dcd008982d18022601b60089802580226009a008981fe8022612920089835f80226078200898394802261266008982de802260c6e00898051819ba010b03c70042c15ac010b03df0042c0654010b05d70042c0f0c010b0a230042c20c4010b070d0042c0144010b004b0042c0134010b033f0042c1184010b05430042c241c010b09650042c28a408c9) (ReplayFast.packedGroup 3 0x318228800c6079200318512800c60026003181e6800c613ba003181e8800c6148a03d48017c0f84005f04010017c1584005f03c90017c284c005f03cd0017c0f5407a1002d8192800b6030e002d80c1800b61446002d8418800b60e1a002d8027800b6009a002d8230800b60a86002d81f1800b607be002d8361800b61476002d83fd800b60e42002d846d800b608f6002d857e800b6104a002d8305800b60f5e002d8274800b6011e002d804d800b60872002d82ee8268a000b0a230002c28e4000b08310002c1c34000b03df0002c0cfc000b05ff0002c1184000b05430002c0f8c000b01950002c0014005b01890016c2264005b08810016c00bc005b002d0018c08440063076b0018c09040063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d3001bc03fc006f0a23001bc20c4006f070d001bc03ac006f0053001bc0144006f03df001bc0cfc006f03e3001bc0ffc006f071b001bc26cc006f06f5001bc02d4006f083f001bc0004006f0609001bc1c3c10f500318192800c6144600318418800c60e1a0031802b800c600a200318025800c607be0031819f800c608c2003182a1800c6144e) (ReplayFast.packedGroup 0 0x6f03c3001bc0f1c006f03cb001bc0f3c006f))))
def a12 : List (Nat × Nat) := [(2,0xf0048810406002f), (22,0x2e8071013c06002b01500820300170074032010), (23,0x76b2e887102820e105602a010007903880f806002c), (24,0x76b2e895503880f807803841580a804001c408203000e8064014004), (27,0xbf45d10e202b015007903881900820300168064014004), (33,0xed45d12aa050415007103700f807603801b80c005e019), (66,0x18d0aa81c4054027012204101800bc03a019), (68,0x1c40be04b023808003e81c40c2030016808003a014), (99,0xed47402e887101e00a804001c40dc06102080c005e02200e8060024010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa781ef8029e067e00a782a18029e079e00a781e98029e014e00c3845e8030e133200c381ea8030e0a8e00c384cd8030e07d600c380bc8030e13be00c380a38030e0fc200c380ba81222014f0a230053c28e4014f08310053c1c34014f03e30053c0014014f00310053c0184014f008f0053c14fc014f004d0053c014c014f067f0053c075c014f00ff0053c0c94014f00db0053c015c014f004b0053c0f7c014f033f0053c17fc014f04610053c150c014f08550053c23b4014f04510053c277c014f0a250053c1a94014f00450053c2774014f01b70053c0394014f0a450053c2144014f03f90053c180c07b5008f808b8023e03ae008f80918023e1446008f84188023e0e1a008f807f8023e073e008f806d8023e009a008f82308023e07c2008f84a98023e0796008f81e78023e07a6008f80478029e142600a784d98029e016a00a781ea8029e07f200a780ba8029e09f600a781f58029e028e00a7804d8029e091200a784cc8029e02f20546804dc0f7c013700ff004dc288c01370831004dc1c34013706f5004dc0f8401370855004dc0cfc0137014d004dc118401370543004dc1f5c01370325004dc061c01370183004dc016401370051004dc012c0137004d004dc0f8c0137080d004dc25940137001f004dc13cc0137085d004dc20f4159d008f846e8023e110a008f80918023e1446008f84188023e0e1a008f807f8023e073e008f82a18023e0abe008f81428023e0792008f80a38023e079a008f80248023e0132008f81e88023e109603d48030c28e400c300310030c075c00c301230030c288c00c303df0030c0f8400c308310030c215400c3033f0030c1c3400c300ff0030c053400c3039f0030c118400c305430030c1f5c00c300050030c013400c303e30030c159400c303cb0030c0f3c00c303d30030c0184011f008f004dc168c0137045d004dc154c013703d5004dc068401370021004dc0fac01370975004dc1bfc013707cd004dc151c01370147004dc0fc4013701a3004dc05e40137072d004dc12d40137072f004dc04ec13f1008f851c8023e000a008f80188023e00c2008f84148023e031e008f82b28023e0796008f81e78023e07a6008f80918023e034e008f85118023e07be008f81f08023e1062008f842a8023e067e008f83868023e01fe008f80a68023e073e008f802c8023e00a6008f80258023e009a008f82308023e0a86008f81f18023e02fa008f80478026e0cfe009b829f8026e013600a7845e8029e121200a784cc8029e07aa00a7837f8029e0f9a00a782a38029e133600a781f58029e13be00a780a38029e0c4e00a780248029e129a0098804dc288c01370a39004dc20c40137070d004dc0f8c01370005004dc00c401370061004dc20a40137008f004dc14fc0137004d004dc014c0137067f004dc075c013700ff004dc0c94013700db004dc015c0137004b004dc0f7c0137033f004dc17fc01370461004dc150c01370855004dc23b401370451004dc277c01370a25004dc1a9401370045004dc2774013701b7004dc039401370a45004dc214401370545004dc180c07b5008f80918023e1446008f84188023e0e1a008f807f8023e073e008f82a18023e0566008f82b68023e028e008f82018023e0092008f804c8023e079a008f84258023e07aa03d08030c159400c303cb0030c0f3c00c303d30030c288c00c303df0030c0f8400c308310030c215400c3033f0030c1c3400c300ff0030c053400c304610030c150c00c307d70030c0c9400c301870030c060c00c300590030c014400c3004b0030c013400c303e30030c0184011f05a30047c22cc011f045d0047c154c011f03d50047c0084011f04ef0047c0f44011f03bf0047c0f34011f080d0047c100c0ad5006182b2801860796006180eb80186024600618511801861062006183868018601fe006181cf8018601f2006180758018608c2006181f08018607be006180308023e1426008f83d88023e07aa008f82a28023e033e008f81f58023e028e008f80248023e07b6008f804c8023e0b0e008f80d281cfa00c301230030c288c00c308310030c1c3400c300ff0030c0e7c00c305430030c0a2c00c3056b0030c051c00c304030030c012400c303cd0030c026400c303d10030c212c07a900318511800c61472003181ef800c607c200318418800c610aa0031819f800c60e1a0031807f800c6029a003181cf800c608c2003182a1800c60fae00318192800c6000a00318075800c600a600318025800c6009a003182ff800c607c6003180be800c6001200318442800c611ba00318018801860072006181e180186078e006181e580186079e006181e98018600c2008f83a38023e00fe008f83438023e0eea008f805a8023e1226008f82de8023e0d4a008f82088023e0ac2008f833f813b200c30a230030c0f7c00c303e10030c20c400c308550030c0cfc00c3070d0030c03fc00c3014d0030c118400c305430030c1f5c00c300eb0030c014c00c300510030c0f8c00c305af0030c2bf400c306cb0030c093400c302570030c186c145900398511800e6106200398386800e60096003981ef800e60d8600398568800b200630a230018c0f7c006303e10018c20c4006308550018c0cfc0063070d0018c03fc0063014d0018c1184006305430018c1f5c006300eb0018c014c006300510018c0f8c006301a70018c00b4006303c30018c0f1c006303cb0018c0f3c006303d30018c00c4007305a3001cc1174007303d5001cc0f44007303cd001cc0f2400730401001cc245c07fd0031807f800c6144600318418800c60e1a00318075800c600a600318026800c607be0031819f800c608c2003181f1800c6005e0031833f800c60a7e00318018800e60072006183ca80186015e006181bf801860caa006184b981ce200730a23001cc20c40073070d001cc0f8c0073053f001cc013400730053001cc19fc007300ff001cc150c00730037001cc0f24007303cd001cc0f44007303d5001cc27fc00730ab3001cc212c0d99) (ReplayFast.packedGroup 4 0x53c288c014f08310053c1c34014f03e30053c14fc014f004d0053c014c014f067f0053c168c014f045d0053c03fc014f03250053c036c014f00570053c0144014f004b0053c0f7c014f033f0053c1184014f05430053c2154014f08ed0053c1144014f09650053c277c014f0a250053c1a94014f056b0053c0114014f03c70053c0de4014f00df0053c0394014f03cb0053c0f3c014f03d30053c0fe4014f0709027d4026e0b46009b822e8026e07aa009b81e88026e079a009b81e48026e1446009b84188026e0e1a009b806d8026e12a6009b82af8026e0796009b81e78026e07a6009b81fc8026e1166009b804d8194a011f0a390047c0184011f08dd0047c069c011f00310047c288c011f03df0047c0f84011f08310047c2154011f033f0047c1c34011f00ff0047c0534011f00050047c03ac011f00530047c0144011f004d0047c1184011f05430047c0f8c011f008f0053c19fc014f053f0053c029c018703cb0061c0f1c0187056b0061c186c018706f50061c02d40187083f0061c28d4018703310061c1c3c018706830061c1a34018706090061c0df4018704710061c10640187034f0061c10e4126500a785118029e147200a784188029e0e1a00a781f18029e000a00a780188029e00c200a780478029e0a7e00a780268029e00a600a7833f8029e022e00a780918029e01fe00a781cf8029e030e00a780c18029e0096))
def a13 : List (Nat × Nat) := [(24,0xf004f02440f207102080c003a019), (28,0x2e8071013c07902b01500820300170074032010), (48,0x17401e00e105702440f207102080c003a019), (71,0x1dacba00f007082440f207102080c003a019), (77,0x1da8ba01c406702b015009103c81c408203001700b003a019), (83,0xed45d02aa071019c0a804881e40e204101800b403a019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7814a8029e144a00a7849e8029e02ea00a782378029e028e00a784128029e0d8600a780918029e022e00a784f98029e091200a780cd8029e02f200a784808151a002b0885000ac17fc002b03e7000ac168c002b045d000ac0f54002b03d1000ac0f34002b03c9000ac0c94002b0187000ac060c002b0831000ac0f8c002b03df000ac254c002b0997000ac257c002b03cb000ac2594002b080d000ac0f3c002b0a29000ac007c002b04f3000ac198c002b03d3000ac1e0c002b0547000ac20f4002b02c3000ac0bf4002b06c3000ac05e4002b0145000ac048c002b0117000ac27cc002b0489000ac1544002b0175000ac005409710037851c800de0bfe00378018800de07ce003782d1800de064a00378002800de144600378418800de0e1a0037807c800de01ee0037802b800de00a600378025800de009a003781ef800de067e00378230800de0a86003781f1800de0012003782b2800de04fe003780e6800de0246003780eb800de07960037835f800de05ca003781e7800de0782003781e9800de0e520037817e800de006e00a7815d8029e0cfe00a7829f8029e0e6e00a782288029e0a9200a782818029e144a00a780cf8029e08de00a7816e8029e028e00a780538033e0aa600cf82a88033e158200cf843a8033e0b0e02ee8053c0f8c014f0a230053c19e4014f0a010053c0bbc014f00ab0178400de0aca003781e5800de079e003781e9800de05fa003782ff800de039a0037813f800de0d7e003781e0800de0e52003780eb800de05ca00378091800de07ce003782d1800de064a003780c3800de03060037807c800de00b200378028800de009600378026800de1062003781f1800de07be00378414800de0522003784b2800de101a0037800f800de09e600378331800de0a8e003780d1800de107a00378170800de02f2003780a2800de006e00a782a98029e0aa200a785608029e06a600a784f98029e05de00a782ec8029e0e5e00a780b28029e05ba00a7809d8128a006f0657001bc1f14006f019f001bc162c05e100318002800c614460031851c800c6106200318386800c601d600318029800c600a200318026800c607be0031819f800c608c2003182a1800c610aa003181f1800c607c20031807f800c60fae003180a6800c6006200378061800de07aa003781e8800de079a003781e4800de014e00378442800de11ba00378067800de0802003781ff800de0cfe0037829f800de0c3600368067c029c019f08dd0067c2214019f03e30067c288c019f08310067c1c34019f004d0067c03fc019f03df0067c1184019f05430067c1f5c019f03e10067c2154019f033f0067c0534019f00c30067c0f54019f03d10067c0f34019f03c90067c0e7c019f00eb0067c014c019f00510067c05f4019f00c90067c19fc019f053f0067c033c01ab09b3006ac1ec401ab061b006ac1bd401ab00b5006ac20fc01ab0331006ac000401ab007f006ac1c3c01ab0609006ac047c01ab041d006ac0ff4109100cf85118033e106200cf83868033e009a00cf80298033e0cfe00cf81ef8033e07c200cf842a8033e067e00cf80a68033e08c200cf82a18033e0fae00cf80758033e009600cf81f18033e0ad600cf81e38033e079600cf81e78033e07a600cf801d8033e12b200cf84848033e116a00cf83438033e0eea00cf84898033e0b7a00cf8208813b2019309530064c157c019303cb0064c023c019303d301e74029e07c600a785118029e106200a783868029e009a00a7807f8029e07be00a782308029e0a8600a783eb8029e07c200a7842a8029e067e00a780a68029e018600a781ea8029e07a200a781e68029e014e00c9820180f0a018705cd0061c1dd40b3500a782b28029e079600a781e78029e07a600a785118029e07be00a781f08029e106200a7842a8029e067e00a783868029e01fe00a780a68029e073e00a782308029e0a8600a783eb8029e01d600a780298029e009600a780268029e07c600a780be8029e011e00a7804d8029e105200a780308029e0cfe00a7801d8029e0e6600a784848029e116a00a783438029e0eea00a784898029e0b7a00a78208813b200770a23001dc20c40077070d001dc0f8c0077053f001dc013400770053001dc19fc00770325001dc060c00770059001dc015c0077004b001dc0f7c0077033f001dc118400770543001dc2154007708ed001dc11440077073d001dc2894007706a5001dc01140077077b001dc038c00770021001dc13bc00770683001dc151c0077003b01df4026e051a009b82b58026e0eea009b82018026e0b36009b81e68026e07aa03d08047c03fc011f0a230047c20c4011f070d0047c03ac011f00590047c0144011f04610047c0f8c011f03e10047c0f7c011f09b30047c1ec4011f061b0047c1bd4011f00010047c000c011f007f0047c1dec011f08b50047c1c4c011f055b022840186056a006182b6801860eea00618201801860b36006181e68018607aa03d08018c00c400c30a230030c28e400c308310030c1c3400c300ff0030c0e7c00c300050030c03ac00c300530030c014400c3004d0030c0f8c00c303e10030c0f7c00c301230030c075c00c300610047c0f0c011f008f004dc0f34013703c9004dc100c01370885004dc237401370401004dc0ffc0137067f004dc14fc0137061b001b4023e1446008f81ef8023e07c2008f84188023e10aa008f819f8023e029a008f82308023e0a86008f83eb8023e01d6008f81e88023e0aea008f84f88023e07aa008f80a38023e034a008f822e8023e123e008f845c8023e0b0e008f81ed8168a00c30a390030c00c400c301d70030c03fc00c300050030c288c00c308310030c1c3400c300eb0030c014c00c300510030c013400c303df0030c0cfc00c303e30030c0f8400c300610047c2214011f08dd0047c023c0137009b0053c19fc014f053f0053c029c018708b30061c2424018703d30061c0f3c018703cb0061c0f1c0187056b0061c186c018706f50061c20fc018703310061c18241159) (ReplayFast.packedGroup 4 0x3780d3800de1472003782ff800de0062003781f3800de064a00378002800de144600378418800de0e1a0037802c800de00a600378028800de009e00378025800de009a003781ef800de067e00378230800de0a860037842a800de07c6003780be800de006e00d5846e80356002a00d5833f803560a7e00d580538035607a600d581e780356079600d581e3803560ad600d583c680356146a00d581988035612ca00d582b1803560ade00d58341803560bda00d5830480356028e00d5806780356024600d580eb80356022e00d582b48035613e600d580cd80356029600d580a980356092200d582c580356095200d580dd8035601ae00d5806a80396069600e58561803960e5200e58196803960d7e03c0806bc061c01af0a23006bc20c401af070d006bc118401af03e3006bc008401af090503e64035606ee00d5806d8035611f200d582cf803560d3a04fa8067c061c019f01830067c288c019f08310067c1c34019f004f0067c012c019f04610067c0f8c019f03df0067c1b0c019f09b70067c0074019f06750067c0eec005900a7846e8029e034e00a782ff8029e07ce00a7817f8029e064a00a780c38029e030600a785118029e106200a783868029e00ae00a780288029e009e00a780258029e009a00a781ef8029e067e00a782308029e0a8600a781f18029e0b5600a784598029e126200a7839e8029e12ca00a782288029e0fc200a782a48029e0a06))
def a14 : List (Nat × Nat) := [(10,0x174038813a094047823811807082bc12207801f00e006002e016008003a019), (24,0x7802440f207102080c003a019), (27,0xba00f0070824410007102080c003a019), (29,0x1abcba05540e203800f204101800b403a019), (48,0x4701c00ae05601580a803b01700b003a019), (71,0xd5e5d00e203800f207102080c0052019), (77,0x4701c00ae05401580a803b01700a003a019), (83,0x6af2e807101c20af04881e008203000e8064014004), (97,0x35884701c005602a00ec03a019), (100,0xbf45d00e203801580a804881e40e204101800b8058019), (103,0x174038809e030010406002e0120074032010), (107,0xc685d00e2024410005b02080c003a019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d0007c2c04001f03f90007c046c001f00870007c028c001f000f0053c0c0c014f00330053c008c014f060b0053c110c014f03bf0053c10f4014f04cb0053c124c014f037b0053c0d64014f033b0053c11e41369000f81ef8003e0022000f802c8003e009e000f80258003e067e000f82308003e1062000f81f18003e1446000f82288003e0e92000f859b8003e0c5e000f835f8003e0782000f84038003e0e52000f82748003e0b66000f8007813b2014703df0051c0044014700ff0051c03e4014700570051c013c0147004b0051c0cfc014704610051c215401470a230051c2a9c014703270051c06d40147037d0051c19740147094f0051c0f6c0147019f0051c038c014705870051c0114014701a503e44021e028e008780928021e0bfe008781f28021e02e6008780438028e02fe00a382888028e0e4e00a3839d8028e13ee00a382588028e021604a68043c0f7c010f00110043c288c010f08310043c1c34010f00f70043c015c010f00530043c013c010f004b0043c0cfc010f04610043c150c010f03e50043c0f8c010f08230043c24f4010f03110043c130c010f04bd0043c2774010f01a50043c188c010f083301ed401ee07aa007b81e8801ee079a007b81e4801ee024a007b846e801ee110a007b8375801ee1446007b8418801ee0e1a007b807f801ee073e007b8075801ee01b6007b8028801ee08c2007b81f2801ee07c6007b81f0801ee07be007b84a9801ee0abe007b81e5801ee1366007b83d8801ee0c36007b805a801ee079e007b81f5801ee02ea007b80cf801ee07a6007b80a3801ee141a007b808e801ee0912007b8085801ee021e007b8084801ee07e2007b8393801ee0892007b8094801ee0366007b822b801ee0266007b803d8021e07f2008785808171200f703e5003dc0e6400f7013f003dc238400f7049f003dc146410e50031807f800c6000a00318511800c6147200318418800c60e1a00318230800c607c2003180be800c60012003180c4800c6110200318091800c6112600318116800c60786003180a3800c60806003181e6800c607a2003181ea800c608ba00318502800c60b4600318112800c614260031841480882002b0005000ac288c002b0a39000ac20c4002b070d000ac0144002b004b000ac0134002b03df000ac0cfc002b05ff000ac0f8c002b0031000ac0f9c002b0015003dc004c00f706eb003dc221400f708dd003dc007c00f7053f003dc021c00f7007b0051c040c014708fb0051c255412c9008782d18021e08ba008781ea8021e07a2008781e68021e0792008781928021e1446008784188021e0e1a008780298021e00a2008780258021e009a008782308021e0a860087842a8021e07c6008781ef8021e07860087838d8021e07fe008781e38021e0d06008782f68021e0c12008781e58021e06ee008781e78021e07a6008782148021e0b3a008781fe8021e070a008783ba8021e09f20552803dc288c00f70831003dc1c3400f703e3003dc14fc00f7004d003dc014c00f7067f003dc17fc00f703e7003dc0c9400f70187003dc060c00f70051003dc012c00f703df003dc0cfc00f70461003dc150c00f70855003dc00dc00f703d3003dc0f3c00f703cb003dc0f1c00f700d7003dc15ac00f70331003dc259400f70683003dc17b400f7066d003dc182400f70947003dc0ddc00f704f9003dc021c00f7047d003dc1e7400f7007b0051c1684014706c30051c0614014705490051c069401470181022a4021e10de008781928021e0096008780268021e0b76008782cf8021e1266008782de8021e0146098e801bc168c006f004b001bc0134006f03e3001bc0f7c006f0429001bc16ac006f03fd001bc277c006f077503444007e110a001f82ff8007e07ce001f82d18007e08ba001f81ea8007e07a2001f81e68007e0792001f84188007e12a6001f84cb8007e0596001f84af8007e0796001f83ec8007e07a603ce8009c0f9c002705a30009c1174002703d50009c0f44002703cd0009c0c94002708310009c0f8c002703df0009c1594002704030009c09fc002701cd0009c0ba4002703cb0009c0f0c002706bf0009c1dd4002704f90009c0f3c002703c10009c0f4c002707290009c1a240027055d0009c154c00270013000fc1e74003f0087000fc007c006f08f5001bc0c2408a10015851c800560bfe001580188005607ce001582d18005608ba001581ea8005607a2001581e68005607920015800280056144600158418800560e1a001580298005608c2001582a18005610aa001581f280056006e001580df8005612d60015807e8005601aa001584428005611ba0015800a8029e078600a782008029e0e3600a781ff8029e078e00a783418029e146a00a781e58029e036a00a781e78029e07a600a781f88029e085200a782da8029e11a200a782878200a002b08dd000ac069c002b0a23000ac20c4002b070d000ac0164002b0053000ac0144002b004f000ac012c002b004d000ac0f7c002b033f000ac17fc002b0461000ac150c002b0855000ac0f94002b03e3000ac05f4002b00150053c19fc014f053f0053c029c01cb03d30072c0f3c01cb03cb0072c0f1c01cb056b0072c1e3401cb0a350072c0cc401cb09650072c158c01cb056f0072c1a0c01cb00cf0072c255c01cb01470072c06d401cb01230072c055401cb054b0072c25d4092100d580d38035607c200d585508035605e200d5805480bba006f01a7001bc28e4006f05ff001bc00c4006f03e7001bc168c006f045d001bc0f54006f03d1001bc0f34006f03c9001bc0bfc006f0005001bc288c006f0831001bc1c34006f00db001bc014c006f0051001bc0134006f03e3001bc0f7c006f017d001bc00dc01ab03c3006ac0f1c01ab0403006ac0f2c01ab0885006ac237401ab03cf006ac100401ab071b006ac0ffc01ab03d3006ac19fc01ab053f006ac17b401ab066d006ac182401ab078d006ac28d401ab05ab006ac24c401ab05a7006ac22ac01ab0709006ac102401ab03af006ac13ec09c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf83868003e01f2000f80758003e00b2000f80298003e00a2000f80278003e0096000f819f8003e10aa000f81f18003e07c2000f80be8003e1126000f84d38003e0d82000f80088003e0d3e000f803d8003e001e009784d98025e0f620097830d8025e0dea0097805a8025e107e009781988025e0f46009780008025e0036009783878025e0d1a0097835f8025e080a009783048025e0782009780da8025e06fa009784038025e010e009784a78025e0b3e0097831b8025e0772009782388025e06b2061c8043c105c010f03e50043c0f8c010f03e10043c0f7c010f062d0043c1edc010f04e90043c0c0c083d000f80928003e07aa000f81ef8003e0022000f846e8003e1446000f84188003e0e1a000f807f8003e073e000f807b8003e009e000f82308003e07c6000f82b58003e078e000f81e58003e079e000f81f58003e07a6000f80a38003e0852000f82da8003e001e008782d18021e166e008780d08021e0b02008781dc8021e004a008784ba8021e034a0087804b8021e0fb6008783328021e0b0e008782438021e07f2008780bd8021e0c8a008784438021e02ce0087809e82382001f03d50007c288c001f08310007c1c34001f00ff0007c0e7c001f08dd0007c15ac001f03c70007c0f2c001f03eb0007c051c001f03cf0007c0f4c001f007b0007c0494001f03df0007c012c001f069f0007c0044001f04610007c150c001f07d70007c03ac001f00590007c014c001f004f0007c0f8c001f) (ReplayFast.packedGroup 0 0x3e01fe000f81ef8003e1446000f82308003e0a86000f84188003e0fae))))
def a15 : List (Nat × Nat) := [(7,0x2e807101c20af04881e40e204101800b8038019), (9,0x71023811807c038015c078017008003a019), (10,0x3c012207102080c003a019), (15,0x71023811807002bc12207801700b003a019), (24,0x1e00e105702440f2071024010406001c), (27,0x3b51abcba01c40a0838018009100e8064014004), (67,0x7102fc11e04001fc0e407103501980c805602a00b804402000f804001e006), (106,0x1c408003e01c20ae03f01f00f002e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9780e88025e0322009784328115a00ab0331002ac0cbc00ab05bf002ac132c00ab0175002ac05e400ab0a0d002ac04740911002381988008e05fe002384988008e1166002384558008e0e1209ea800dc1b0400370125000dc0f7c0037017d000dc224c00370011000dc17fc003703e7000dc03dc003700db000dc015c00370053000dc013c0037004b000dc215400370831000dc0f94003703e3000dc0ab4003701c7000dc15ac003703c7000dc0f2c003703cf000dc0f4c00370429000dc16d400370853000dc015400370709000dc006c004705b10011c008c012f0655004bc1604012f03b9004bc0fa4012f02b1004bc06941065001b80be8006e1126001b81f18006e006a001b800d8025e0c1604928011c16c4004703370011401560ad6005581e3801560796005581e78015607a600558214801560b6a0055842980156024a005581f2801560732005582ff8015610aa005581f18015607be0055838b80156087e00558260801560892005580d88015601820055814b8015607d2005580ab80156021e005582868015608c60055809a82132004700530011c1c24004705f50011c13240047019d0011c05e41105001b81f28006e0d82001b81cc8006e02fa001b84498006e0bfe001b81f18006e0cfa001b83048006e0176001b801a8006e07d2001b84e88006e0eaa001b82498006e061e001b80bc8006e097a001b80c2824d2001700150005c1b04001701250005c28e4001703df0005c05f4001708930005c0044001700010005c003c001708850005c17fc001703e70005c168c0017045d0005c0f54001703d10005c0f34001703c90005c001400170a230005c20c40017070d0005c036c001700590005c015c001700510005c013c0017004b0005c0cfc001704610005c2154001703e30005c254c001709970005c0b540017095f0005c15b4001703cb0005c21bc001709650005c0f3c001701770005c1e0c001700230005c002c003703d3000dc05ec0037031d000dc10f4003702c7000dc10a4003703bf000dc069400370143000dc0f64003705b5000dc0d6400370a07000dc006c00ab071f002ac1ee400ab02c1002ac0154012f073b004bc0e8c012f03a5004bc1224012f03f3004bc043c012f043f004bc11240585005580a1801560bfe005581f3801560b460055822e8015607aa005581e880156079a0055802a8025e07be009784008025e112e009780cd82c6a003703e3000dc03b4003700f1000dc0b5c0037083303b64003e000a000f851c8003e0bfe000f80048003e110202308000c288c00030a390000c20c40003070d0000c03ac000300530000c01440003004b0000c0f8c000303e10000c0f7c000300ff0000c003c00030001000dc0f0c003703c7000dc0f2c003703cf000dc0f4c0037001b004bc2214012f08dd004bc025c014f00a30053c0f54014f03d10053c0f34014f03c90053c1c6c014f03ff0053c17b4014f08e70053c1824014f061b0053c01fc0e2500a381f18028e0b9a00a383a38028e11d600a38304822fa012f0461004bc1004012f0561004bc0f24012f07b1004bc0f34012f007f004bc0f44012f05cd01ea4006e0002001b81e18006e001e001b807f8006e002a001b80028006e1446001b851c8006e1062001b83868006e01d6001b80298006e0096001b81f18006e0012001b82018006e1102001b81e68006e045e001b81e88006e0e8e001b84758006e07aa001b805a8006e117e001b81108006e0c12001b8414808920003000f0000c03fc00030a390000c0f7c00030a230000c1184000305430000c20c4000307d70000c0054000300050000c1c34000300eb0000c0164000300530000c01440003004f0000c012c0003033f0000c0f8c000303e10000c05f4000308930000c0624000300110000c1a7c000300090000c2214000308dd0000c006c000300970000c26cc000307b10000c186c000306f50000c02d40003083f0000c0cc4000307a30000c00040147007f0051c1c3c014706090051c047c014703fd0051c21240147057f0051c1074014703b90051c0d640c39009783758025e07be009785118025e1062009783868025e00960097834f8025e00220097807f8025e01ee0097802c8025e009e009782308025e07ca009781f18025e07c2009782b58025e078e009781e58025e079e009781e98025e0062009782c08025e0e3a009781dc8025e004a009781528025e034a009785158025e06b2009783ed8025e0cca0097814d8025e077e009781518025e02f6009780b38025e0322009780b68025e08ae0097809781262006300ff0018c288c006308310018c1c34006300eb0018c014c0063004b0018c0f7c0063033f0018c0f8c006303e10018c2cdc0063077b0018c244c006304770018c1f3c0063068b0018c21c4006306090018c02bc0889001b81ef8006e1446001b84188006e0e1a001b80258006e0d3e001b807f8006e08c2001b82a18006e0fae001b80278006e12a6001b80648006e0796001b81e48006e079e001b81e68006e07a6001b81e88006e011e001b81ea8006e050e001b838e8166a001f0a230007c28e4001f08310007c1c34001f00ff0007c0e7c001f00150007c0014001f00eb0007c0164001f00530007c0144001f03df0007c0cfc001f04610007c2154001f03e30007c0f84001f00310007c2214001f08dd0007c003c003703c3000dc0f1c003703cb000dc0f3c003703d3000dc01ec00370097000dc26cc003707b1000dc186c003706f5000dc02d40037083f000dc0cc400370001000dc000c0037001b0051c1c3c014704050051c1824014701b50051c0df40147011f0051c21ec01470b370051c1874014700f30051c253c122d009785118025e1062009783868025e01fe009781cf8025e009e009782308025e0a86009782bc8025e07fe009781e48025e079a009781e88025e0aea009781ea8025e028e0097846f8025e140a009780918025e024a063a803dc100400f7002f003dc0f2400f705a3003dc0f3400f7045d003dc0f5407a1) (ReplayFast.packedGroup 4 0x5c28e4001700150005c00040017000f0005c2374001705ff0005c0f9c00170a230005c20c40017070d0005c014c001700510005c013c0017004b0005c0f7c0017033f0005c1184001703e50005c0f8c0017017d0005c224c001706c10005c0044001701250005c002c0037001b0053c06fc014f096b0053c03f4014f088d0053c029c0183078d0060c0cc4018305ed0060c231c018306990060c145c018304cd0060c05e40183060b0060c1afc018300470060c220c018309650060c0f04018305290060c0e74018308b30060c255c018307290060c15a4018301cf0060c050c0f8100a781f28029e056200a781578029e106600a784dc8029e075a0878800dc1b0400370125000dc0f7c0037017d000dc224c00370011000dc2374003705ff000dc0f9c00370a23000dc20c40037070d000dc014c00370051000dc013c0037033f000dc118400370543000dc0f8c0037001b0053c1e34014f03310053c17b4014f06090053c008c014f03d30053c158c014f01470053c0154014f00970053c00cc014f060b02654025e1446009784188025e0e1a009780278025e07be009780258025e0f46009782308025e00a2009781988025e0cda0097835f8025e0782009784038025e02f6009781f18025e00a6009783048025e0bda009783758025e07ce0097819f8025e0a86009784b28025e115a009784d68025e0e52009780d48025e0886009780c68025e0da2))
def a16 : List (Nat × Nat) := [(0,0x3c01220790388104060019), (5,0x2e803c01c20910388104060019), (7,0x3c015c09103c010406001c), (17,0xed46af2e803e018008003881a80cc04101f00c005a029), (24,0xd5e1c407001e40e205a02080c005a019), (42,0x12c094034015e0a004e824407803801800b4052023), (61,0x2e887102820e105602a010007903880f806002c), (75,0x17403880f805782000f007102080c005a029011007c03200a), (81,0x6b10e205e025811807002000f207101800b4040019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e3000dc19fc0037053f020e4005601fe00158511800561062001583868005601f2001580758005600a6001581ef80056067e001582308005607c60015822e800560bd200158522800560b46001581ee80056114e0015806e80056117e0015828080056012a00158262800560bde001582fe800560702001582238005606aa001581ac8166a001f000b0007c000c001f03c30007c03fc001f00010007c0014001f0a230007c28e4001f08310007c1c34001f00f90007c036c001f04610007c150c001f00090007c100c001f08990007c048c001f01d70007c0f34001f01f90007c07cc001f03d10007c0f54001f045d0007c2914001f0a050007c07fc001f01990007c229c001f00c50007c1acc11e5000b80018002e01fe000b85118002e1472000b84188002e0e1a000b82308002e0016000f84428003e11ba007a8005c000c001703c30005c03fc001700010005c001400170a230005c28e4001708310005c1c34001704610005c150c001703e10005c0024001705770005c100c001708990005c1004001703cd0005c20a4001703d10005c0794001703d50005c117400170a1302d14000e01fe000380008000e000a000385118000e1472000384188000e0e1a000380758000e00a6000380288000e009e000380268000e07be0003819f8000e08c2000382a18000e07c6000381f08000e02fa000383648000e12f20003844c8000e0012000383618000e110a0003846e8000e003a000385598000e0006000b833f8002e0a7e000b80058003e0796000f81e38003e0ad6000f848c8003e0c36000f837a8003e016a000f841f8003e0662000f84128003e077a000f83878003e0c12000f83d48003e082e04e88005c28e4001700ff0005c150c001708990005c1b0c00170ab30005c0f54001703e30005c0074001701270005c0f84001703950005c03dc001700eb0005c015c0017004f0005c0134001703df0005c0cfc001704610005c288c001703cf0005c0f4c001704290005c16d40017000f0005c1624001708250005c0ef40017000b000ac0694002b017b000ac0fe4002b05a3000ac22cc002b0143000ac2aac002b03d7000ac1144002b03eb000ac0c54002b04db000ac1eac002b05cf000ac172c002b0553000ac161c002b0487000ac19e4002b0357000ac1914002b0667000ac1474002b0167000ac001c002b017f000ac2384002b03f1000ac11ac1115000f81e78003e07a6000f844c8003e0d86000f82ff8003e07be000f80c08003e002e000f84ef8003e0fee000f82288003e0c5e000f853680faa001703cf0005c28e4001700ff0005c150c001708990005c1b0c00170ab30005c0f54001703e30005c0074001701270005c03dc001700eb0005c013c0017004d0005c0f7c0017033f0005c17fc001704610005c20c4001703e10005c288c001705890005c0ef4001701a50005c0fe4001701430005c2aac001703eb0005c02cc001704db0005c1c3c00170a1b0005c067c001709a10005c161c00170a6f0005c19e407b5000381ea8000e07a2000381e68000e0792000381f18000e003a000380938000e07c2000381ca8000e01fe000385118000e1062000383868000e01d6000380288000e009e000380268000e08c2000384a98000e0abe000381e58000e1366000383d88000e1232000381e78000e02ea000380cf8000e104a000381de8000e090a000380bd8000e07f2000380bf8000e0286000384c38000e02f204888000c001400030a230000c28e4000308310000c1c34000300db0000c014c000300510000c0f7c0003033f0000c17fc000303e30000c05f4000300150000c0004000703e70001c0bfc000705a30001c1174000703d50001c0f44000703cd0001c0f240007000f0001c2214000708dd0001c002c0007001b0001c0f0c000704010001c1c6c000703ff0001c0f1c000705ed0001c19b4000706090001c0f2c000703cf0001c0f4c000704290001c16ac000709310001c169c000705b10001c22ac000707090001c1ff4000703fd0001c110c000705830001c22a4000706990001c00cc00070003004bc101c09ad001b84428006e0bfe001b81f38006e1446001b84188006e0e1a001b80298006e00a2001b80258006e07be001b819f8006e07c6001b80be8006e1126001b83608006e00360097804b8029e020600a7847d8029e12aa00a781988029e12ca00a782f68029e0c1200a780198029e08860530804bc288c012f0831004bc1c34012f0885004bc006c012f03df004bc0044012f08dd004bc014c012f004f004bc1184012f03e3004bc029c012f0331004bc025c018300330060c182c0995009781f18025e1446009784188025e0e1a009780298025e0662009783048025e07be009780288025e0bda009781f28025e0732009780088025e0bfe009781f38025e00b2009780278025e00960097819f8025e08c2009784b28025e012e00c184a3803060e9200c181b18030606de00c183258030615de059e8053c0f94014f03990053c17fc014f03e70053c168c014f004f0053c012c014f03df0053c23ec014f056b0053c1c74014f064b0053c2bbc014f03c70053c154c014f03cb0053c0f4c079d001b81f28006e0732001b82ff8006e07ce001b82d18006e009e001b80258006e08c2001b81ef8006e1446001b84a98006e0596001b81e58006e0206001b838e8006e0c96001b85778006e079e001b82a980f4a00170a390005c0054001700010005c003c001708dd0005c2214001705ff0005c0f9c001705a30005c1174001703d50005c0f44001703cd0005c0f24001703c50005c0bfc00170a230005c20c40017070d0005c014c001700510005c0f7c0017033f0005c0f8c0017000b000dc0f0c00370401000dc1c6c003703ff000dc0f1c003705ed000dc18240037078d000dc0f2c003703cf000dc0fac003703d3000dc051c00370931000dc16c400370709000dc110c0037077d000dc160c00370699000dc00cc00370175000dc174c0037095d000dc049400370a0b000dc04741419) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xad502cd4000e01fe000380008000e14460003851c8000e1062000383868000e01f2000380758000e00a6000380288000e009e000381ef8000e067e000382308000e0a86000381f18000e07c2000380018002e0786000b81e38002e0796000b81e78002e07a6000b80058003e0326000f8007801ee11ba007b800a801ee07aa007b81e8801ee079a007b81e4801ee078a007b838d801ee07fe007b82f6801ee0c12007b84d9801ee0c36007b805a801ee107e007b848b801ee023e007b8387801ee0d1a007b82d3801ee0082007b8188801ee1272007b8262801ee036a007b81c0801ee129e007b800d801ee156e007b8510801ee0c72007b8440801ee14fe007b82e581f2200370053000dc01340037) (ReplayFast.packedGroup 2 0x1703e30005c0074001703e10005c0e54001700ff0005c288c001708310005c1c340017004f0005c0f7c0017033f0005c17fc001704610005c157c001702870005c0f24001706e50005c2a5c001705570005c0f34001705750005c0f44001701050005c0f540017))))
def a17 : List (Nat × Nat) := [(0,0x1e00910388104060019), (1,0x3c01c209103c81c4082030), (5,0x1abc3880e005602a013209103c81c408203001600a003e01d), (10,0x6b10e203c01c2079038810406002d), (13,0x1c40a081c80d406603200c005a0220100074024006)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c90057c0f34015f03d10057c0f54015f00a702e64027e1446009f81ef8027e067e009f84188027e0e1a009f807f8027e013e00af81e1802be078e00af81e5802be079e00af81e9802be07c600af829f802be009a00af8029802be0cfe00af80c9802be01d600af8028802be08c200af82a1802be07c200af802f802be0dca00af80a7802be00f600af81ea802be07a200af81e6802be079200af838d802be07fe00af84d9802be0c3600af805a802be107e00af8387802be0d1a00af8188821ea013f0193004fc03ac013f0053004fc0134013f0831004fc0f8c013f03df004fc0d84013f0609004fc0ce4013f071b004fc0f24013f03cd004fc0f44013f03d5004fc1734013f06e5004fc1834013f059b004fc1b54013f00e1004a4027611ba009d8511802761062009d83868027607c6009d829f8027601fe009d807c8027601d6009d806d8027600b2009d80298027600a2009d802780276009a009d81ef80276067e009d8230802760a86009d81f08027602fa009d8364802761132009d836180276003a009d804e8027e013e00af81e5802be078e00af82b5802be123200af830d802be0dea00af805a802be107e00af8412802be077a00af8387802be0a3600af820b813a2013f0a23004fc150c013f0461004fc0f7c013f033f004fc20c4013f070d004fc0134013f004f004fc014c013f0059004fc036c013f00eb004fc03e4013f00ff004fc0f8c013f053f004fc1b24013f0899004fc1b0c013f009d004fc19fc013f05ff004fc0f3c013f03d3004fc027c015f005f0057c02bc016706e50059c2a5c00f5009f80758027e00ae009f80278027e009a009f842a8027e07c6009f81ef8027e06d2009f823b8027e01be009f823c8027e13be009f80228027e067a009f82c48027e104a009f818a8027e0a3a009f82288027e013e09588057c0f54015f03cf0057c0f4c015f0a230057c150c015f04610057c0f7c015f033f0057c20c4015f070d0057c0134015f004f0057c014c015f00590057c036c015f00eb0057c03e4015f00ff0057c0f8c015f053f0057c1b24015f08990057c1b0c015f009d0057c0074015f03e10057c0e54015f06eb0057c19fc015f00f70057c015c015f05ff0057c2154015f03e50057c017c015f08bb0057c2a5c015f03eb0057c0414015f0ad50057c2cac015f062f0057c168c015f09df0057c0f6c015f05890057c2094015f07850057c0ef4015f01a50057c0f74015f03f90057c05b4015f01670057c2b84015f04990057c06a4015f01b70057c2244015f00450057c0c5408a1005f807f8017e1446005f84188017e0e1a005f80758017e01b6005f81ef8017e067e005f842a8017e0e26005f80578017e06fe005f83bf8017e066e005f805e8017e075e005f82638017e0a42005f83038017e01c2005f821a8017e125e005f802f802ce01a204b6804ec0f8c013b001d004ec19fc013b017d004ec0db4013b08a7004ec1824013b000f004ec2484013b09df004ec0ce4013b033b004ec02cc013b0589004ec0ef4013b0715004ec1474013b04fd004ec0284013b0431004ec027409c500c1800580306144600c1851c80306106200c1838680306009a00c18029803060cfe00c180c980306000600c1807f80306000200c180028030601ee00c181ef80306067e00c182ff803060a8600c181f180306001200c182bb803060aca00c1844c80306079600c180fa803060d9200c180fc80306079e00c1837280306117600c181e18030610e200c181e98030603fa00c1820180306029e00c181e68030603e200c181e88030607aa00c180538030600f600c18304803060e3600c180838001a014f00eb0053c0134014f04770053c11e4014f06d50053c0cf40c19007b845f801ee01d6007b806d801ee07be007b82f7801ee06fe007b819b801ee017a007b8454801ee0a42007b8303801ee125e007b822d801ee019a03408003c0f54000f045d0003c064c000f03e30003c0f84000f03610003c0d94000f06090003c02ec000f08fd0003c062c000f04930003c144c000f0007003dc1a4c00f7064302b84002e0006000b807f8002e0002000b85118002e1472000b84188002e0e1a000b80758002e00a2000b80278002e08c2000b82a18002e07c6000b81ef8002e0016007b803d8029e012e00a784428029e11ba00a782008029e0af600a782b08029e079200a7848c8029e016a00a781e68029e07a200a781ea8029e0b9a00a784c18029e0b1a00a7853f8029e113200a783b2818e2012f0005004bc28e4012f0543004bc0024012f0577004bc2264012f0881004bc0f140c71007b8005801ee0006007b807f801ee1446007b851c801ee1062007b8386801ee01d6007b806d801ee00b2007b8028801ee08c2007b81f1801ee07c2007b81ef801ee00f6009784428025e11ba009782008025e0ac2009781e48025e0c360097837a8025e016a009781e68025e07a2009781ea8025e0b9a009782f78025e1306009780108003a00f7000b003dc0f0c00f70003003dc03fc00f70001003dc001400f70a23003dc28e400f70831003dc1c3400f700eb003dc036c00f70059003dc014400f703df003dc0cfc00f705ff003dc118400f70543003dc0f8c00f703e1003dc002400f70577003dc100c00f70899003dc100400f703cd003dc07d400f70829003dc0f4400f706e5003dc079400f703d5003dc1ec400f7061b003dc1bd400f700b5003dc1b5400f705ef003dc0084001d000b851c8002e000a000b84a98002e0796000b81e78002e07a6000b80018002e01fe000b80008002e1446000b84188002e0e1a000b80758002e01b6000b802c8002e00a2000b80278002e07be000b819f8002e08c2000b82a18002e07c6000b81f08002e0d92000b84bc8002e1132000b80048002e0d86000b84428002e11ba000b800e8002e0016007b848c801ee0c36007b837a801ee016a007b82c4801ee001e007b808f801ee0e26007b837282432001f08310007c0f8c001f085d0007c2294001f04c10007c0dd4077d) (ReplayFast.packedGroup 3 0xb381f1802ce07be00b381b0802ce06ca00b381b5802ce0c1200b3805d802ce066200b3838d802ce0af200b381e4802ce079a00b381e8802ce07aa00b3822e802ce0b9a00b38467802ce13c200b380b6802ce016600b5853f802d6113200b583b2818e2016703d10059c0f54016700350059c0d84016700ff0059c0cfc016707510059c2c44016705730059c059c016700af0059c066c016708a30059c21b4016701b7024c402be0b3600af836a802be01c20094804ec002c013b0003004ec03fc013b0001004ec0014013b0a23004ec28e4013b0831004ec1c34013b00eb004ec17fc013b03e3004ec0f7c013b00c1004ec2374013b009d0057c027c015f06f50057c11e4015f03ff0057c0e04015f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb380c9802ce000600b3807f802ce144600b38418802ce0e1a00b3807c802ce01ee00b38075802ce014a00b3802c802ce00a600b382ff802ce08c200b382a1802ce07ca) (ReplayFast.packedGroup 0 0xb3851c802ce000200b3804e802ce012e00b3846e802ce0dd600b384bc802ce0016))))
def a18 : List (Nat × Nat) := [(3,0x1d58d125d10e204b01fa0c905702a411007103580c005a01d), (5,0x3c0122079038810406002c), (7,0x38817009d02000e206b03400f806001a), (47,0xd5e1c407001e40e206a033018008203001700b403a018), (61,0x1ac438814104001e40e206a03301840a804801800b805a004), (75,0x3c015c09102080c0038018), (78,0x3c0122079038810406001d), (79,0xba21c407c0380150079038819808203001700b403a018), (83,0x6b10a083e0100079038819c0c205401d80dc04001d), (87,0x35885e02580f804001e40e206403081680a803b01c00dc06002d), (89,0x3c012207903881ac082030)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e30031c00ac00c7053f0031c013400c700530031c19fc00c708dd0031c17fc00c703e70031c03dc00c700590031c014400c7004f0031c118400c705430031c0f8400c703df0031c05f400c706c90031c226400c701270031c1b0c00c7001d0031c01c400c70063004ec0cc4013b0a35004ec17b4013b0023004ec0f4c013b056f004ec0514013b084f004ec0474013b0097004ec158c013b00b7004ec1ef4013b0079004ec05d4013b08d7004ec05e40911009780a28025e072a0097859c8025e02a209d6803cc0cc400f303e3003cc007400f30a23003cc20c400f3070d003cc14fc00f3004d003cc014c00f3067f003cc013c00f30461003cc150c00f303e1003cc0f7c00f307bd003cc1a3400f3032d003cc00fc00f30311003cc209400f303bd02204018e07c6006382a18018e1132006383618018e003a006380938018e0bfe006381f38018e0b460063822e8018e07aa00638031801e600ae00798027801e6009a007981ef801e6067e00798230801e607c2007980be801e6144600798156801e604ee007980e3801e60ad6007984ef801e6078e007982c4801e6104a007981de801e60796007980d2801e6053e00798220801e6079e007980a1801e615560079818a801e6061e0079818b801e607a6007981f5801e608660079803c8025e0dda009781948025e0cea0097828e8025e066e009781a98025e0b3a009783ef8138200f3056b003cc0f1c00f303cb003cc0f3c00f303d3003cc0f9c00f305a3003cc0f5c00f300f7003cc013400f30553003cc173c00f30679003cc161c055d0071844c801c60d86007182ff801c607c6007181b6801c60cfa00718304801c60ce6007184ef801c6066200718158801c6077a00718157801c61432029e8015c061c005708850015c17fc005703e70015c168c0057045d0015c0f54005703d10015c0f34005703c90015c288c005708310015c1c34005700db0015c01640057004d0015c1184005705430015c0f8c005703df0015c254c005709970015c0b54005704010015c07b4005703cb0015c2264005701270015c0f3c005706c30015c0f4c0057001d0015c01c4005702c10015c02dc0057000f0015c01e4005703290015c19d4005708db0015c261c005703330015c0b0c005701790015c1674005701450015c213c0057002b004bc0474012f0695004bc05d4091100798230801e6144600798418801e60e1a0079802c801e601b6007981f1801e60bfe007981f3801e60b460079822e801e607aa007981e8801e6079a007981e4801e6110a00798200801e60a860079844c801e60d860079800e801e6132e00798038801e605820079805b801e6001e00798028801e607be0079819f801e60a76007984a9801e60796007981e7801e607a6007980e5801e604f60079816a801e60dd60079802b801e6009e00798026801e607ca007981f0801e602fa0079803c8025e0b3a009780d48025e0efa009782c18025e007e009781888025e0b12009784128025e077a009782208025e034a009782e58025e02f6009781638025e063a0097816c8025e10ca009781df8025e126e009780dc8126200f305ff003cc0f9c00f305a3003cc117400f303d5003cc0f4400f303cd003cc0f2400f30401003cc226400f306c3003cc049c00f303d7003cc215400f303e3003cc0f8400f303df003cc00ac00f30541003cc1e9400f305c7003cc0ce400f302c7003cc173c00f30553003cc23fc00f30143003cc29d400f301a30243401c60bfe007181f3801c60b460071822e801c607aa007181e8801c6079a007181e4801c60802007182a1801c6113200718361801c6009e00718230801c607c6007181f0801c614460071858a801c6155602c68005c000c001700010005c001400170a390005c17fc001705430005c00240017089900fd4000e0002000380028000e14460003851c8000e1062000383868000e01d6000380298000e07be0003819f8000e0bfe0003807f8000e0006000b8005801c603260071804e801c612f20071804b801c607860071846e801c6078e007181e5801c6079e007181e9801c601660071805a801c6029e00718038801e60792007981e6801e607a2007981ea801e6117e0079848a801e600f200bb81af802ee06fe00bb819b802ee017a00bb803d802ee0c0a0520803cc28e400f303df003cc0cfc00f300ff003cc288c00f30831003cc1c3400f300eb003cc000c00f30001003cc027400f30979003cc025c00f308dd003cc02cc00f300b5003cc002c00f30193003cc01c400f303c9003cc0f3400f303d1003cc0f5400f308bf003cc245400f3045d003cc168c00f303e3003cc232c00f303db003cc17fc00f303c3003cc0f1c00f303cb003cc0f3c00f303d3003cc053c00f30575003cc03e400f300db003cc014c00f30461003cc150c00f305ef003cc047c00f307ef003cc233c00f300af003cc06ac00f30477003cc17ac00f30579003cc06d400f3019f003cc01e401770a7f005dc226401770765031c401e60ae6007980b3801e602820079808d801e607ca007980b6801e60736007981ea801e6014a00798027801e607c6007981f0801e60312007982c6801e61192007980c0801e600d6007982b8801e6125a0079831c801e6072a00798082801e61322007982e1801e6091600798393801e60e820079834d801e610da07108035c01ac0fa1007184bc801c60786007181e3801c60796007181e7801c607a60071846e801c601fe00718511801c6106200718386801c601d600718028801c6009e00718230801c60a86007181f1801c607c2007181ef801c6078a0071838d801c607fe00718473801c612320071830d801c600f200718038802ee023e00bb82a9802ee0b1a00bb853f802ee113200bb83b2818e2016b03c3005ac0f1c016b03cb005ac0f3c016b03d3005ac10a4016b00ff005ac288c016b0831005ac1c34016b00eb005ac0144016b03e1005ac0f7c016b05cd005ac0ff4016b03d5005ac0f44016b03cd005ac0f24016b03ff005ac186c023d) (ReplayFast.packedGroup 3 0x4010031c1c6c00c703ff0031c0f1c00c705ed0031c182400c703cb0031c0f3c00c703d30031c24c400c705a70031c1c2400c708ab0031c27ac00c70ab50394400ae11ba002b8442800ae0dd6002b82ff800ae07ce002b82d1800ae08ba002b81ea800ae07a2002b81e6800ae0792002b817f800ae1446002b8418800ae0e1a002b806d800ae00a6002b8028800ae08c2002b82a1800ae07c6002b81ef800ae005600638031801c607860071838d801c607fe007181e3801c60bda00718304801c60796007181e7801c607a600718498801c60e1200718455801c609820071827d801c6099a00718346801c60366007181fc801c60322007180c6801c6023604568031c288c00c708310031c1c3400c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7181e5801c61132007181e7801c60d86007181e9801c61656007184ea801c60e0a007182c6801c60b2a0071818c8277a00c705a30031c117400c703d50031c0f4400c703cd0031c0f2400c703c50031c0bfc00c70a230031c20c400c7070d0031c014c00c700510031c17fc00c704610031c150c00c703e30031c0f7c00c709790031c0f0c00c7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7181f3801c60b460071822e801c607aa007181e8801c6079a007181e4801c6009e00718026801c607c6007181ef801c612a600718165801c604f600718200801c603da) (ReplayFast.packedGroup 0 0x1c60bfe))))))
def a19 : List (Nat × Nat) := [(1,0x1e009103c81c4082030), (5,0x1e00ae04881c4082030), (21,0xe2038415e09104001e00e204101800b803a018), (49,0x1da83880ac054024410007102080c0038018), (53,0x6b10b002000f2071030817809a020), (56,0x1c40a083801800ac04881e007c02e016008003a018), (60,0xe202000d004101800b805a02900f8074024010), (75,0x8f038419a0c905b826412203e01d808003e01d), (90,0xba21c407002a00f20710350180082030)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a70015c0004005705fb0015c0f54005703d10015c0f34005703c90015c00140057070d0015c014c005700510015c012c0057004d0015c0cfc005708550015c0f8c005703e10015c05f4005703250015c05340057067f0015c14fc0057002b001ec016c007b0afd001ec00b4007b07630513400ae1446002b8418800ae0e1a002b81f1800ae0a7e002b8026800ae00a6002b833f800ae07be002b81f0800ae10aa002b819f800ae029a002b8230800ae0a86002b83eb800ae0dfa002b8075800ae00a2002b859b800ae0afe002b81e9800ae0fda002b81e7800ae0796002b81e3800ae0ad6002b830d800ae0662002b8341800ae0cda002b81bb800ae036a002b81be800ae10fa002b8438800ae129e002b81f78249a004700010011c17ec004703d50011c0f44004703cd0011c0f24004706fd0011c001400470a230011c28e4004708310011c1c34004700eb0011c0164004700510011c012c004703df0011c0cfc004704610011c0f8c004703e10011c254c004702790011c0b34004701c90011c10040047055f0011c0f2c004708710011c1afc0047061b0011c1d2c004703cf0011c0fbc004703c10011c0f4c004707290011c10a400470b370011c25940047055b022f4002e0002000b80028002e1472000b82ff8002e0012000b82b28002e0246000b81e58002e079e000b81e98002e0006000b807d800f2000700050001c1594000703cb0001c0f3c000703d30001c0004000705fb0001c0f54000703d10001c0f34000704030001c0f0c00070a390001c05f4000700090001c0624000708930001c1bf400070a230001c20c40007070d0001c016c166d000180028000614460001851c800061062000183868000600a60001802880006009e000182ff8000608c2000182a18000607c6000181f08000607be000180008000e0006000b80058008e0dd6002384428008e0046002b80df800ae0206002b80158018e146e006384108018e11f6006381068018e0596006381988018e103e0063844c8018e0bda006383048018e047e006381358018e0a620063851a8018e003a006383be8018e05f20063801f8018e1136006381de80bea00570a390015c0014005700010015c000c0057000b0015c008c005700fd0015c25ac005701bf0015c2374005708850015c17fc005703e70015c168c0057045d0015c0f54005703d10015c0f34005703c90015c0f14005702ff0015c288c005708310015c1c34005700530015c0144005703df0015c0cfc005703e30015c00ac00c700630036c25e400db03c30036c1c6c00db03ff0036c0f1c00db05ed0036c182400db03cb0036c0f3c00db03d30036c24c400db05a70036c167400db07090036c110c00db077d0036c160c00db06990036c00cc00db05d30036c2ad40e510063851c8018e0002006380018018e0016006380028018e0046006380df8018e12d60063807e8018e00560063846e8018e110a006383758018e0bfe006381f38018e0b460063822e8018e07aa006381e88018e079a006381e48018e05fe006385118018e1062006383868018e00a6006380288018e08ce006381f28018e07c6006381f08018e07be00638031801b60786006d838d801b607fe006d81e3801b60bda006d8304801b6146a006d81e5801b6079e006d81e9801b607e2006d8214801b61262006d82ce801b60b6a006d84c9801b60886006d8468801b61006006d80c8801b602da006d843b801b60736006d8428801b60a1e006d809b801b60dde006d8350801b6074208e48031c288c00c708310031c1c3400c703e30031c14fc00c7004d0031c014c00c7067f0031c17fc00c703e70031c014400c7004f0031c0f7c00c7033f0031c118400c705430031c0f8400c706c90031c226400c701270031c1b0c00c7001d0031c018c00db03310036c28d400db05ed0036c182400db006d004ec0f4c013b056f004ec0514013b0097004ec26ec013b0563004ec0694013b083b004ec277c0b11006d817f801b61166006d8498801b60b3a006d8228801b60052077c8031c226400c706c30031c17fc00c702770031c0ac400c702af0031c277c00c70a190031c0ef4053d002b8442800ae0bfe002b81f2800ae07c2002b81ef800ae03da002b816c800ae05ae002b8093800ae0152002b80b6800ae10ee002b8428800ae0d42002b8098800ae138608788011c2374004708850011c17fc004703e70011c168c0047045d0011c0f54004703d10011c0f34004703c90011c0bfc00470a230011c20c40047070d0011c036c004700530011c01440047004d0011c0f7c0047033f0011c1184004705430011c0f8c0047017d0011c018c0047002b0011c01c40047067f0011c14fc004700230036c0f0c00db071b0036c0ffc00db03c70036c17b400db06090036c0f2c00db03cf0036c0f4c00db04290036c16ac00db09310036c169c00db059d0036c22ac00db07090036c0ff400db077d0036c160c00db03af0036c0c4400db006d04c24008e1446002384188008e0e1a002381f18008e0a7e002380268008e00a60023833f8008e0bfe002381f38008e01b60023802c8008e00ae002380288008e009e002381ef8008e067e002382308008e0a860023842a8008e07c2002380be8008e0d920023844c8008e072a002383618008e003a0023804e8008e0166002381988008e0bda0023833a8008e004600a181e980286014200b1803c802c6016e00b18058802ee0ac600bb8298802ee020a00bb8421802ee15aa00bb8363802ee0b6e00bb82cf802ee078200bb84ef802ee06f200bb8394802ee104a00bb82c281142014303e70050c013c0143004d0050c0c7c014301d30050c24cc014306af0050c18dc014300a104c7402ce0bfe00b381f3802ce0b4600b381f1802ce11f600b3813b802ce0ad600b38227802ce13be00b381e3802ce0e0600b381e5802ce07a603ce804ec0f8c013b001d004ec19fc013b05ff004ec0db4013b0609004ec2484013b09df004ec0ce4013b0331004ec1624013b051d004ec028411f5) (ReplayFast.packedGroup 3 0x4b0031c0cfc00c704610031c0f8c00c70b370031c2a1c00c703b90031c259400c70359030e400f60056003d8360800f6024a003d851c800f602fa003d8449800f60016003d846e800f60002003d82fd800f607aa003d81e8800f6079a003d81e4800f60dfa003d8511800f61062003d8386800f601ee003d8027800f60bfe003d81f1800f60c9e003d8319800f6038a003d82b5800f60782003d81e3800f60e52003d81e5800f6079e003d81e9800f60852003d859b800f6153a003d82da800f60342003d82c0800f61676003d81f5800f60c82003d80a3800f612ea058a8015c28e40057000b0015c2214005708dd0015c008c005703df0015c288c005704610015c150c005708310015c1f5c0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7a3004ec1184013b0807004ec0144013b033f004ec150c013b07e7004ec1ca4013b0351004ec1b44013b04170274401b606d6006d84f4801b6006a006d8438801b60c3a006d83a8801b6077e006d81f7801b6064605ba8031c0cc400c703df0031c004400c706fd0031c288c00c708310031c1c3400c700590031c014c00c700510031c013c00c7) (ReplayFast.packedGroup 0 0x13b0a23004ec20c4013b070d004ec013c013b03df004ec012c013b))))
def a20 : List (Nat × Nat) := [(0,0xf004881c4082030), (1,0x7802b812208003c8104060019), (5,0x78038415c09103c8104060019), (17,0x1e00ac054024410007902080c0058019), (21,0xf0070824410007902080c003a019), (30,0xba00f0070824410007902080c0050019), (49,0x6af2e807101e008003c81c008203001680a403e019), (54,0x9d04b01e007003581580a803e01e00ec06002d012007c00c004), (78,0x2bf071010006a033019008203001700a404401f00c8040014006)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f846e800fe00a6003f8028800fe009e003f8026800fe07c6003f8364800fe12f2003f8361800fe103e003f800e800fe0056003f833f800fe0a7e003f801f801160662004580238011612b600458031801160b6a004584588011610920045835f8011607820728801fc09d4007f02ab001fc0aa4007f09df001fc2864007f03bd014e400f60002003d82fd800f607aa003d81e8800f6079a003d81e4800f60dfa003d8002800f61446003d851c800f61062003d8386800f601f2003d807b800f601d6003d8029800f600a2003d8230800f607c6003d81f0800f607be003d801e800fe0786003f81e3800fe0806003f81e5800fe110a003f846e800fe079e003f8200800fe0e36003f81ff800fe07a6003f8494800fe0c36003f8214800fe0fd6003f82d2800fe0b6a003f8438800fe07de003f822f800fe0cfa003f8466800fe07b6003f8031800fe01ba0614801ec002c007b01a7001ec0004007b06fd001ec0014007b0a23001ec28e4007b0831001ec1c34007b00f9001ec03ac007b0059001ec014c007b0051001ec013c007b004d001ec0f7c007b033f001ec1184007b0543001ec2154007b03e3001ec0f84007b06c9001ec25e4007b081f001ec2264007b0009001ec1b0c007b06eb001ec2374007b001d001ec00f4007f067f001fc14fc007f003f0022c186c008b074b0022c0cc4008b04350022c011400db00470036c242400db095b0036c015400db06a70036c018c00db00dd0036c156400db07b70036c15fc00db045f0036c0fbc00db08710036c0d4400db036f0036c0ddc00db040b03144018e1236006383758018e07ca006381f08018e0c82006384a78018e149e006380b78018e075a0063843b8018e10f2090a802ac20c400ab03e3002ac00d400ab085d02664011e07c6004781ef8011e11da004782288011e13be004783d482092008b03310022c049c008b03e10022c0e54008b0a230022c20c4008b070d0022c03dc008b004d0022c0f7c008b033f0022c1184008b08550022c0f8c008b017d0022c0df4008b06790022c1014008b0b490022c0c7c008b017f0022c0f4c008b00790022c2714008b00b902b1400fe0bf6003f81ea800fe07a2003f81e6800fe0792003f837e800fe01ee003f802b800fe009e003f8026800fe0bfe003f842a800fe07ca003f81f1800fe07be003f8327800fe04ea003f80e2800fe0ad6003f81e0800fe13be003f81e3800fe0e52003f82c4800fe104a003f81e5800fe08a2003f80d2800fe079e003f818a800fe07a6003f8022800fe0852003f83f5800fe036e003f82da800fe13ba003f8407800fe0c6a003f833c82d22007b08dd001ec2214007b05fb001ec0f54007b03d1001ec0f34007b03c9001ec03ac007b0051001ec0f84007b03df001ec254c007b02cd001ec157c007b03cb001ec21c4007b061b001ec1d2c007b03cf001ec0fbc007b03d3001ec10a4007b045f001ec0814007b002b001ec037412a1002b8442800ae05a2002b8169800ae02de003c8005c000400170a390005c17fc001703e50005c0f840017000b0015c00ac007f01bf001fc25ac007f00fb001fc00fc008f03c30023c0f1c008f03cb0023c0f3c008f03d30023c10a4008f07eb0023c264c008f08d30023c2354008f094f0023c21dc008f016d0023c0eb4008f08790350400fe0056003f807d800fe12d6003f80df800fe1472003f8005800fe11ba003f8442800fe0002003f8002800fe1446003f8418800fe0e1a003f8029800fe00a2003f8027800fe0096003f81ef800fe067e003f81f2800fe07c6003f80be800fe007e004784498011e0d82004784468011e13020047802a8011e00c6004781988011e0f46004783368011e08da004781978011e008e006d8019801b60a52006d8332801b6087a006d84b2801b60882006d80d2801b612b6006d84198075200c703e50031c0aac00c702a90031c26e400c708330031c0eb410f1005581f28015605a6005581688015613720055841980156075a0878801fc00ac007f00fb001fc25ac007f01bf001fc28e4007f000b001fc2374007f0001001fc288c007f0831001fc1c34007f0053001fc0144007f004b001fc0134007f03df001fc0cfc007f0461001fc150c007f0855001fc0f8c007f03e1001fc061c007f003d001fc19fc007f053f001fc0154007f0331001fc1a0c007f00e7001fc03a4007f04cf001fc00fc0a91005580c1801560bf6005581ea8015607a2005581e680156079200558511801561062005583868015600ae005581ef80156067e00558230801560a860055842a801560c9e0055813a80156038a00558155801560552005581e0801560e7a00558428801560e52005580db8015608a20055851280112007b0885001ec1bac007b03e5001ec0f84007b03df001ec0b4c007b02d1001ec0e6c007b0851001ec02a4007b016d001ec05a4007b0877001ec24dc007b085f001ec1a84007b0117001ec0454007b050b042b400ae1472002b8005800ae11ba002b8442800ae0002002b82fd800ae07aa002b81e8800ae079a002b81e4800ae0dfa002b8511800ae1062002b8386800ae01d6002b802c800ae00a2002b8025800ae07be002b819f800ae0bfe002b8230800ae07c6002b8015800f6007a005581e1801560e36005581ff80156078e005583d6801560796005581e78015607d6005581e980156028e0055821480156166e005582da801560342005580408015612ea0055809282cf2007b002b001ec28e4007b000b001ec2214007b08dd001ec008c007b03df001ec288c007b0461001ec150c007b0831001ec1f5c007b0001001ec0014007b070d001ec03ac007b0059001ec014c007b0051001ec013c007b004b001ec0cfc007b03e3001ec0f84007b017d001ec224c007b06c1001ec0044007b069f001ec0494007b003d002ac273c00ab061b002ac1d2c00ab0331002ac1e8c00ab066d002ac018c00ab03d3002ac158c00ab0147002ac015400db06bf0036c0f0400db006d004ec0274014300330050c182c0995) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa230004c1184001305430004c20c4001307d70004c002c001300010004c1bf4001300050004c1c34001300eb0004c014c0013004b0004c01340013033f0004c2154001303e30004c0f840013017d0004c0c940013014d0004c19fc0013053f0004c00e40013005b0004c15fc001303fd0004c01fc001309130004c16f4001306a5043e4000e0002000380028000e1472000382a18000e001200038001800f6113201f68005c000400170a230005c28e4001708310005c1c34001705ff0005c1184001705430005c069c0017000b001ec00f4007f096b001fc03ec007f007d001fc0024007f003f0022c0f0c008b03c70022c0f2c008b03cf0022c0f4c008b04290022c1fac008b05b50022c018c11a9) (ReplayFast.packedGroup 2 0x7b03df001ec1e8c007b069f001ec0044007b0831001ec0f8c007b0965001ec1d7c007b0749001ec01fc007b0913001ec16f410f90039837e800e6009e00398150800e60ad60039838e800e6078e0039859b800e60796003981e980f3a00130a390004c000c001308dd0004c2214001300230004c0f7c0013))))
def a21 : List (Nat × Nat) := [(1,0x3c015c09104001e4082030), (4,0x5d0078024410007902080c003a019), (5,0x1e00e104881e4082030), (21,0x3880f007082bc13809103f01f00e002c), (28,0xe205041e00e005402000f207002080a003e019), (30,0xba01c40bc04e825011e08c03c01c008003c81c00ac03e01c00c005202000f8064014006), (35,0x2e8155038812808f030012203e01800a404802000f8074014004), (42,0x1c409d04b00d603e01800b404801a), (49,0x73f0e203f41e00e105781f80f8070)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x51000bc0f7c002f033f000bc1184002f0855000bc0f8c002f03e1000bc0094002f082b000bc165c002f0641000bc005c004705f70011c0c2c004700410011c1014004708a30011c06d40047064d0011c2054004701a302694005e1446001784188005e0e1a001780288005e009e001781ef8005e067e001782308005e10aa0017826b8005e08a2001780378005e002e002383d48008e0d56002383918008e0d1e002380498008e09ca06de8010c0c6c004305a70010c288c004308310010c1c34004300eb0010c0294004300570010c014c0043004d0010c0f7c0043033f0010c2154004303e30010c19fc004304350010c0084004700270011c165c004705530011c13dc004709af0011c1ab4004700e10011c00a4004704950011c1024004700b90272400760012001d851c800760006001d846e80076110a001d8005800760002001d8002800761446001d8418800760e1a001d80758007600b2001d80298007600a2001d802780076009a001d81ef80076067e001d8230800760a86001d81f18007607c2001d80be800760d92001d84bc800761132001d81ca800760d86001d800e8008e00460039830d800e60e960039801c800fe0cfe003f829f800fe0662003f802a800fe008e003f83af800fe1212003f801e800fe10e2003f81f7800fe08be003f8424800fe0f66003f803c800fe08ea003f800d800fe0172003f80ba800fe15aa0280801ec0d44007b036f001ec1ca4007b06bf01e0400e60dfa0039802c800e6009e00398026800e61062003981f1800e607be003984a9800e604f200398166800e60592003981e5800e610e200398372800e6079e003981f7800e607a600398214800e6165600398381800e608be003984ea800e60ab609de8011c17ec004703d50011c0f44004703cd0011c0f24004706fd0011c014c0047004f0011c0134004708310011c0f8c004703df0011c193c004702890011c0a840047056b0011c0f040047067f0011c14fc004706e50011c0f1c004709db0011c0f2c004707030011c0f4c079d0009851c8002600060009846e80026001600098000800260bf6000981ea8002607a2000981e68002607920009837e80026144600098418800260e1a000980758002600b20009802880026009e0009802580026009a000981ef80026067e000982308002607c6000981f0800260012002381e18008e07fe002381e38008e0c36002383a58008e0796002381e78008e07a6002382148008e0b4a0023859b8008e07fa002384388008e0eea0023838e8008e07de002380408008e08be002384408008e0ab6002383b18259200130a390004c000c001308dd0004c2214001300230004c0f7c00130a230004c1184001305430004c20c4001307d70004c002c001300010004c1c34001300eb0004c0164001300530004c01440013004f0004c012c0013033f0004c0f8c0013017d0004c002400730893001cc004400730039001ec0cc4007b066d001ec00f4007f0033001fc182c0995) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x98198800260796000981e3800260786000980048004612f2001184498004612ca001180088005e0066001783058132a00130a390004c002c001300030004c25bc001304290004c0f4c001303cf0004c0f2c001303c70004c0f0c001300010004c0404001300050004c0b9c001308dd0004c0a84001308850004c0b24001303310004c1d7c001300fb0004c288c001308310004c1c34001300530004c01440013004f0004c012c0013004d0004c0f7c0013033f0004c1184001305430004c0f8c0013067f0004c14fc001300470004c25940013007d03614000e0016000380008000e0bf6000381ea8000e07a2000381e68000e0792000381e28000e0dfa000385118000e1472000384188000e0e1a000380758000e00b2000380298000e00a2000382308000e0a86000381f18000e07c2000381ef8000e02fa0003800180026110a0009846e8002600120017800e8005e0786001782008005e0e36001781ff8005e078e0017830d8005e0e96001781e58005e079e001781e98005e0852001782d28005e07fa001784388005e07de0017822f8005e0b720017801a8005e00aa001784f48005e099a0017841b8005e0996001780d88005e0042001785928005e002e0023853f8008e1132002383b28076a002f03e5000bc10a4002f05b5000bc1bf4002f0a23000bc20c4002f070d000bc03dc002f00eb000bc1694002f0871000bc0fbc002f0911000bc18d4002f039b000bc0c6c002f00f9000bc0294002f) (ReplayFast.packedGroup 1 0xe001600038001800260202000984b78002605ce000983af800260852000984428002611ba000981e98002605920009815080026079e))))
def a22 : List (Nat × Nat) := [(1,0x71025812808f04601e009103c81c008203e01e00ec07003701800b8040010), (16,0xe046af0e202000f2070030813008203001680a404802200e806c02000d), (30,0x1740aaa073)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1449 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1449 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1449 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1449 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1449 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1449 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1449 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1449 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1449 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1449 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1449 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1449 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1449 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1449 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1449 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1449 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1449 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1449 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1449 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1449 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1449 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1449 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1449 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1449 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1449 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1449 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1449 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1449 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1449 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1449 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1449 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1449 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1449 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1449 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1449 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1449 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1449 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1449 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1449 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1449 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1449 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1449 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1449 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1449 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1449 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1449 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1449 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1449 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1449 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1449 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1449 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1449 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1449 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1449 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1449 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1449 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1449 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1449 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1449 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1449 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1449 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1449 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1449 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1449 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1449 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1449 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1449 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1449 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1449 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1449 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1449 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1449 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1449 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1449 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1449 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1449 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1449 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1449 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1449 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1449 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1449 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1449 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1449 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1449 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1449 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1449 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1449 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1449 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1449 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1449 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1449 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1449 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1449 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1449 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1449 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1449 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1449 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1449 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1449 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1449 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1449 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1449 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1449 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1449 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1449 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1449 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1449 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1449 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1449 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1449 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1449 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1449 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1449 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1449 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1449 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1449 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1449 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1449 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1449 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1449 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1449 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1449 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1449 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1449 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1449 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1449 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1449 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1449 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1449 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1449 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1449 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1449 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1449 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1449 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1449 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1449 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1449 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1449 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1449 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1449 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1449 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1449 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1449 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1449 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1449 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1449 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1449 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1449 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1449 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1449 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1449 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1449 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1449 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1449 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1449 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1449 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1449 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1449 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1449 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1449 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1449 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1449 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1449 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1449 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1449 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1449 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1449 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1449 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1449 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1449 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1449 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1449 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1449 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1449 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1449 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 23, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<1449 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11223) : outRef i%2≠0 → outRef i/2<1449 ∧ newAt (outRef i/2)=i := by
  by_cases he0_88 : i<5632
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
        · by_cases he77_82 : i<5248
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
          · by_cases he82_85 : i<5440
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
  · by_cases he88_132 : i<8448
    · by_cases he88_110 : i<7040
      · by_cases he88_99 : i<6336
        · by_cases he88_93 : i<5952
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
          · by_cases he93_96 : i<6144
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
          · by_cases he104_107 : i<6848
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
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · by_cases he108_109 : i<6976
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
      · by_cases he110_121 : i<7744
        · by_cases he110_115 : i<7360
          · by_cases he110_112 : i<7168
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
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
          · by_cases he115_118 : i<7552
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
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
              · by_cases he119_120 : i<7680
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
        · by_cases he121_126 : i<8064
          · by_cases he121_123 : i<7872
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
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
          · by_cases he126_129 : i<8256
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
            · by_cases he129_130 : i<8320
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
              · by_cases he130_131 : i<8384
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
    · by_cases he132_154 : i<9856
      · by_cases he132_143 : i<9152
        · by_cases he132_137 : i<8768
          · by_cases he132_134 : i<8576
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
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
          · by_cases he137_140 : i<8960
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
          · by_cases he148_151 : i<9664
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
      · by_cases he154_165 : i<10560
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
        · by_cases he165_170 : i<10880
          · by_cases he165_167 : i<10688
            · by_cases he165_166 : i<10624
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
              · have h := routePg166 ⟨i-10624,by omega⟩
                rw [show 10624+(i-10624)=i by omega] at h
                exact h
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
          · by_cases he170_173 : i<11072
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
            · by_cases he173_174 : i<11136
              · have h := routePg173 ⟨i-11072,by omega⟩
                rw [show 11072+(i-11072)=i by omega] at h
                exact h
              · by_cases he174_175 : i<11200
                · have h := routePg174 ⟨i-11136,by omega⟩
                  rw [show 11136+(i-11136)=i by omega] at h
                  exact h
                · have h := routePg175 ⟨i-11200,by omega⟩
                  rw [show 11200+(i-11200)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11223 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11223 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11223 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11223 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11223 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11223 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11223 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11223 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11223 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11223 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11223 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11223 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11223 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11223 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11223 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11223 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11223 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11223 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11223 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11223 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11223 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11223 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 41, newAt (1408+i.val)<11223 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1449) : newAt i<11223 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_11 : i<704
  · by_cases he0_5 : i<320
    · by_cases he0_2 : i<128
      · by_cases he0_1 : i<64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · have h := newPg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
      · by_cases he2_3 : i<192
        · have h := newPg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · by_cases he6_7 : i<448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
      · by_cases he8_9 : i<576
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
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
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
