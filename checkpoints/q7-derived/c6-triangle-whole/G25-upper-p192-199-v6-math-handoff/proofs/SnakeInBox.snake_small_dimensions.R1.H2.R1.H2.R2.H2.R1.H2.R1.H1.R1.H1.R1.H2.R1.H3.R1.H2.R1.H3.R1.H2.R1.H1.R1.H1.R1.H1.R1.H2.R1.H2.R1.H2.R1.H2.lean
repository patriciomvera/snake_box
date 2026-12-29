import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x16099d564419c166e04240dcd9060b982e561da8d7620e924a47a90aa3f68eca37e8cfa2f54913a895843a4d68d3a6d556a3ae8ea27d50ad290c882201c82ba2e521c0daa8caa2e28c9a2dc35f31ec35ba2d42d807a8a2e0b0855f154c32e104040b049031e0c742cd0b242c704641b5 else (if page < 2 then 0x605181d6082932a54e931a4416a35a8a952a4c28c36a015a456a292fa4068d3a30a94c67a59e267912e24bc52ee47691eb63fd1e363e91e6a51a92ea4028f0a305a153ad4eb23accecc3ad0ec63b21a8a652a9333074c0c63d4c15305da6823148b222c48b522e48b822ce92d1524583 else 0x9e498996261dc9903a5da902a5e290325d859416545b116c154915b856d64fa820a5677e0a56e7e0656995a24d19315e559349e5479464c689de36e897223688ce33a8cfdf678cf233b7d9a22788d5e3a78e622c78de22981fe07e788df528005d6c75adf3c7b9dd627581e0e604981c)) else (if page < 4 then 0x53153d04bcd23047bd0ba4170ed13238c22294c9ce16184280bac20905ea86ba1be8a3a24e8a59b9a6f29b966f4a28667a9a0a6799a06685a0ea549955a42e90b68008f323dc8f2e3d98f2a30c8c667bc9ebe7ab81a598967d208867fd9f36801a03802677c7e2df8a7e1e7c67975e5c else (if page < 5 then 0x44711124358ff43facfe93fa0fe73f98fd93f58fd53f4cfc438f8e32385ce1634a8d2934a0d1d33cccec3308b212c78b1c2aa0aa52a4ca92255494e251093a24449109db186a6ff1bf86f41bcc6eb9ba96da1b5a6d49b486cf1af96acda9f6a51a8369c5a53689995964057935c4d4db else 0x6d310b762a9b363fc8ff13fc0c8c3229a8c6448a5227258846209a476204956254495004217024b5566e5828c02470554f5c449c7415561341514d7535504e4124fd23f08fba3ee4918242c90a0cc43230c8031b04b092d06fa99ba66298b6b15ac358e963754394fd539125f4959147))) else (if page < 9 then (if page < 7 then 0x8160c4a81649df3d3d474513e37fa28257895da4db9366883a12e24389067899e228219e1e834a08a81e752e3bc8e8e3ad8bce53e8b8264e8baa537878a20487ee1fd98ee63776d5db492721fa763a1f47dadf3e78f9e3b7835db675bdd6d758dd646c71a506c6db9948bd22e6d41b4e else (if page < 8 then 0xcc69b7f262cf64a1b0147c99dd2cf5b3e4baa98c3aedf13004cfb3004490223e4903007c016005401d26955444a551565991aea66c4b336cc9b11690993d6e39b4a01918e36ef5bc99cdd9a19aed667992d54a6fd9be6a65e991a62a989a622986a616984a60e982a606980a5f403a else 0x258025976a9dc096ca1d47e85fa08f9a80c098e08f9ce273d9c260917559e9c92fdf2b8295fe27faa728a16a7089c2a02b81564b50fb1ec379fde849ca672b80c9e036ff67d47f3dfcb7096581774269e09e699540b01d5407d5c04b5e63e5b35fc646bcc4c5df9b0034e0b34818a056)) else (if page < 11 then (if page < 10 then 0x5ab829305090012cf15e2319920e0c5972995181d3793e31d3f195fea16e05c0c141a498f234b9921d0f9ad9deba071a09471471b2ec897851796dc57ad46407492e449d01834cdd8ae57d8b045d1d6ef34380490014f4c3d290040f6028d0f8573d5cfc4a4132547651e02350854383 else 0x245c0293ff8feca64c25823d46ee80fc0970e79afe02f492e6785a27110c02f04f23c80d041db04c49596e781d9a6586aa5cc1dc11f65a2910819cb13899c78b0da780a9ddd66c99a2d64fd29745619b359995466395a5d43a06fd399a6ed68ada5c68d15d93f95fa27748c0f419c26c) else (if page < 12 then 0x4b184c11f6d5df6541da24534ebd2e31e9e7905b812a70b1f329ca7f6de9e9654290003958a0e320425312dc27108d84bd06281870d1102b5825fb309f41339b64b9d4075b307a842b03e842b21d5087c7691b0709e02b14bb1fa98b758cb633227e677095888241890a306e58dcdfc7 else 0x3ee0db4702893711c644c8e9e33569819fd3ac04c712648c4a0b27a16961b24230c17d5949dd457c649091e84406958b776c7c17fa0aa3da01e8f252ee91b567251b611119db745db042ed847b20308294b206fa0be51c71bcc7524acc79d1e4c20c15611f71b487cd781d6921aac96a)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x700a4b912c165b9caa25751364bda0765622e5105d6ad92e88cb07f25770fda7f68798400db8c7fa5afb92ac4701b9920525a4c3e1f3886697a152704d844c220c2cf4f813162388ed43d192504410ce3677cf4099f0a595da4d3364d0e4338d11482cd5a2a2cb9adb3920d39238cfb7 else (if page < 15 then 0x9c88e687110e71676544054697fb30851d29c6d58f46a88960e4880f0cf6563671a36a87663db60312eb949e48c78cdbc6971db738861b7438e8d2b6b258e26b363d21f30f760621f02467c9ea21f9f7578c9574744e8290171ad7390805a2c90dd34a19c4971b5c0c7b29c562425c70 else 0x111971596c50c9940106a8c6a51c227d81e7e4446f7f0e3ce5aa9c2d4ae0ca1a0f183b610e48560f8a4d6979d0e51c5b8b6e25fad7d8dd3362527207cbcf2150e59c57aae5507f5d70aa635abc7d152c4316c23846cc6e31e08f503d48f1d11286cc2edc3911a941d7556dcf03d2271d)) else (if page < 17 then 0x9c6998f734a71989b5d169c5c8e08a61f7b6629cf574da21974463f56bf63d67efdfe8624a38600a23838d9d99b00ba63697e1c587155cdf9fea34596d1b976e5a7fb90c5dfc000642aa05e87131850ed99eceea8cb6557884c6e0537299976c670b9638c19256c7654819d393f001da else (if page < 18 then 0x774dafc545e6fa6965b9f1a45b3a8e82061250091957edb8d1a50a4457a4ec50829efe04c07c08db11073fede2e740267e0e11a626b71fac7d8417c9904eb96dfc9d6605984860f5815611176b749a4c45c25d5268d8caea5e806647952254b0e23031184bf73f1d27a2910c173e24fe else 0x99882872295ad20bd88865a4dea920ce7a81eac7af9514ee850e0b8d649d59d0bb27bb773dd7858025858b8983c6e15b8059a58dc6e0980d527e392608e26b9edc0be13ba77294f0e3f2cacd306de5ae66ef141f8d3dbe168a0c620fcd8b73ffdad165d19912cc49161bbd5d79e8dbf3))) else (if page < 22 then (if page < 20 then 0x2ed15de68bcc083a29b8660e91b245e92be3ad981b6040c00422d74e6b4cbea9c6156a55a16ed439977c5d358be6ed564845f4ef32ef8b785c05717740d82c50040d82fe9f322de582f60b8eb76f549f13dfdc2f5279c4067f21cc8a0de4374f5c788e2a02578bcee7016ca5421f4f31 else (if page < 21 then 0x61058113d78f5c1bfe97ca5f9b882fcd4034bd584560a182922fc8d296356b423062d36c9d1ae391dbc00b704976e1e5de528d83f4ad0c4f8fc42a49665d126f1489e23c48f359ad08987c0abc002d6850bf01800de58507a15db247f67165bc84a1320c8e66e74c41315cbe0318cee5 else 0x7821e061a487a01e787b01ec9fb939948301c082fa1db878c1bad0321df23d70addcc77a4848208a486c72e8bc1898c2b84fa48a13d16278604c70c94e479620180b9367949d8f9d8341d8cfa39b1963f74a12c1591088452888634bdc870582d2f8229d31563258c022ec8a85165dfa)) else (if page < 24 then (if page < 23 then 0x568969d7df265920984855711dad0a7de9b4fb8eac5b453dc12115c8088956b3a453e557253e81a390fe6f7d4a62bc88bc52b41350d1a7e03f0550356409b094814117915a1e8de9db39b89d9322b54a750da95c52a5ced34e9dbd291849553a477b4d6886559a886b02e076601ec469 else 0x6038058432dcc94b29f256dedaf368f46a32fe423b500940e24b092b4fe12cc4b39408502540671347c56df4c5f713980a710e41362454a02cbe26680dd5b09fe44ed1b21569950dc08286a25e897e4198b59825557e29a60aca1b1a66661717dc0989847ee5d6d6db1c4265e5d147d5) else (if page < 25 then 0x8e6086d1df8709609c4478df5e6a8f7c4908d917531dcd6ba7c1e4022a748f48ea0f163b718615d480c00a125e42010eb85d623778a122a321a0f2b018c07259dd3d809b983354c52b228dcef51c1c2f01235c4253792012e3dd151e84bbc035d9ef5b3c23a1d7c2211e3cfe48b7d1bc else 0x299c110874e20248a31e2a27f237e2dc1e255591e1ce591ba66514fac76f73b1f0a399078522608db1e6c70b2282280202a1df20bc6fe1dc95532fdc7e37c723231bb08da209c7e21e0c7911e2d81a8a208ab1f7816d21a5d3f349070d1d788ac)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xa5924a0671a964a5929641b9a964a592964a591725115e964a59296423229641b62964a5913fb5cbd55b42b16648881c455fd487f20598a01fe99bb1dc95201bed4b54a4a34472b84a51dbc2475ffe3381db48641bfc85d1a81d7722197e81e78ec42284eff22257fa221c8851fdc8a0 else (if page < 2 then 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a59043b58507caa592964a59296421a07f8a59076b25852a01bea96402ec896a592964a59024f64b10b820887ef993c81f58b87511e3572664b5c8b475e96422f07a1a5917e92aa88212a3cec0 else 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a5929648ee2964a592964a592964a592964a592964a592964a592964234a964a592964a592964a5929641e26964a592964a592964)) else (if page < 4 then 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a591295a592964a592964a592964a592964a592964a592964a591f9ea592964a592964a592964a592964a592964a592964a592964a592964 else (if page < 5 then 0xa592964a592964a592964a592964a592964a592964a59296450e4757a590fcaa592964a592964a592964a5929642255534a592964a592368a592964a5929641fe6964a592964a592964a592964a592964a5929641bbe964a592964a592964a592964a592964a592964a592964a592964 else 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a5929642352964a592964a590b68a592964a592964a592964a592964a592964a592964a592964))) else (if page < 9 then (if page < 7 then 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a5929648902964a592964a592964 else (if page < 8 then 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964 else 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964)) else (if page < 11 then (if page < 10 then 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964 else 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964) else (if page < 12 then 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a5929641fba964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964 else 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964 else (if page < 15 then 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964 else 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964)) else (if page < 17 then 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964 else (if page < 18 then 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964 else 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964))) else (if page < 22 then (if page < 20 then 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964 else (if page < 21 then 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964 else 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964)) else (if page < 24 then (if page < 23 then 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964 else 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964) else (if page < 25 then 0xa592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964 else 0x2964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964a592964)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x19e05f027803f3c0de05f027e7817c09e04bcf037814409f9e05f028813f6813408a00db604d025802ed813c09a04bd20490228026c812408a009d205902481168a11bc5032815408b4109dd0426f41096d042534108fd0423b4108cd042230204101f80c7f810407e01ffe04101f80de080fc06e01ffe04101f80ee080fc07601f8203f01d80de7611f9b847e6c07601f00e006e032013005adc0ee037013db80dc04e017e20410188046080c40520118203101680465a111d603b01680afb01680ac0172908cca42231f08cc7c2236c07601b005db01d807c037d807c03600b8c8446c806402e009dc03e017003ee01f00c805e8804401e009a204f008803e7807c02200f9e011007802e8813402200d9a02d0088036d008803400b3402200d005da011006802e480a4022009920190088026900c804401348044012005c8044012007,0xa1d09ee09bf099009610932090408d608a8087a084c081e080807d907c307ad07970781076b0755073f072906fa06cc069e06700642061405e605d005ba0556052704f804ca049c046e0458042a03fd03e703d103bb03a503770349031c030602d802ab027e0250022201f401c60198016a013d010f00e200b400860059002c0000) else (if page < 2 then (0x2040fa061020c081f40e20418103e81e40837f0a0df42c37d0a0df425bfc0f605b01dfd03d816c077790b0de428379088f903b81d40b3e40ee06701bff03c81dc06f710a0dc42537108cdc42236f0a8ff03881bc09fc40de067027f103781ac09fc40da04d016fd03881b405bc40da06b016f10348124053e40e2069014f903881a4093c40d2065014f10348194093c40d2067014d8429f610a0d842536108fd84223840be059028ff02f813c03f7c0ae04f00fdf02d813c03ffc0c205f00fe102f813c03f840be05700fe102f816c03ff40c205d02de102e816c09b590a2f90308164033840b204900cf90308164093840b205500ce102c815c033e40c205902bf10308144023c40a2049008e10288124023c40a204d008f1028813c023840a204f008d102781340234f0a0d3819c06e02f013c0940460076781bc09e00f,0x9f209c309940965094f09390923090d08df08b1089b0885086f0841081307e507cf07b907a3078d07770749071b06ed06bf069106630635060705d905ab057d054f05390523050d04f704e104b304850457042903fb03cd039f03710343031502ff02d102a302750247021901eb01bd018f01610133010500d700a90093002f0000) else (0x1ce0cf064831f5419a0c5022ea832418a045cd064831410bfe0bf057827ffc17e0b7057df82dc15e09fff05f82ec15f7e0bb057827efc1760b7057df02f01760b20550268075f40be05e02ec16409a01d7d82ec13603bbb055826c077ec0b805b82c814c09601b7b82dc12e037b7053825c06f620af05682a6c415e0ab047d882bc15a0abeb05782ac117d60bb05782aeec15e0ab045f582bc15a0abbb05782b41577e0b7057829ec415e0a9053f382bc14e087e705b82bc14f6e0af053821ebc1520a7043db82bc1520a7e10508274133c20a104f82768413e09d04cef82fc13e097df050827c12f4209f04e826f6c17609d04ddd827413608bdb04f82741377609f04e826e7c13a09b045d0827c132097d705b827c12fae09f04b821edc13e097043eb82dc132097b704c825c10fae09f04c825f7c19e09f047e782bc13e08fcf057823c10f9e0af047822f3415a09d046e6827411a085ad04e823410b5a09d046822f24152099044e482a4112085c904c822410b52099044821e040e2061020c081e40e2041,0xc350c060bd70ba80b790b4a0b1b0aec0abd0a8e0a5f0a0909b30984095508ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 4 then (0x2c40635e02fad016d580aea40534e027a5012cf807e6c037320199700bca80563c01f1a00d89004c3801e1400b0107e83e41c30107f83f41c30107f83f41f30107e83d41db0107f83f41f7fe0fb06d82effc1f60eb05dfe83ec1b60bbff07e83ec1770107f83e41effe0f706b82dffc1ee0e705bfc83dc1ae0b7f907b839c16ffe0f907b82dffc1f20f706bf4839c1920a9f9074839c153fe0df067827f841be0cf04fff83841be0cffd06e833413bfa0e106e8277841ba0cd04efe83741b609ddd06d833413bf20d90648267e41c20d904cfc83841b20c9e1068833c193a20cf0668327b81bc0d0067832818c08eee06f034019e0c6047013b7c19e08f027ef833c19608fcf065831c09fa20cf047813f4419e0c7027e8833c19604fcd065831411bda0cd0658317ac19e0cb045ed833c19608bcf066832c117d60cf066832f9c19e0c7043eb833c18e087,0xa5a0a450a300a1b0a0609f109dc09c709b2099d09880973095e09490934091f090a08f508c5089508650835080507d607a707780749071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870458042903fa03cb039c036d033e02e8029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0xf005d02a00e003a0147802d815007001b00a3c01580a803800b0051f80f003e01c0047c00ce0300138047f00cc03c0130047c00cc0300130047f00c803c0120047c00c80300120047e00ba03800e8047e00b603800d8047900b602400d8047740b601d00d8047e00ac03800b0047fc0f804f01f80f001efe07002780fc06000f78032013c070024007b8019009e030012003dfc0f004e01f80e001cfc07802700f807000e7c03c01380780380073c01c009c0380180039e00ba04e01c007401cf005b02700e003600e7802a01380700140073e01e009803c01c0031fc0e004c01f80c0018f807002600f006000c7f02600fc02300c7802600e002300c78027813007000f00638013c0980300078031f80f003e01c0027c00ce0300138027e00b603800d8027e00ac03800b0027e00980380060027c00980300060027c506271408901040ff81ffec0f7f2079f703bfa81d7bc0dfda06deb035f481a79c0cfc2061df02fee81776c0b7b2059d702bea8157440a39a04dc9024df80fef407b66033,0xc040bbb0b720b290aed0ab10a750a3909fd09c109850949090d08d10895084c080307ba0771072806df0696064d060405bb0572052904e00497045b041f03d6038d0351031502d9029d02610225020f01f901e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x3781b40d7dc0ce027d2067023f7034819f5808f3808f2808fd816c037740b601bf605d02ddd02d812fb815c02f5408a015ea055022dd02a8117a81640ab640aa045e6013b6013ae013a201900a804c0240114009f408203d8203d016c101e80efc81040730407201982039014c101c80dfa80f7d00afa025ea039e404be80cfb01b80cf280b404b680a404b9808eb011ce02394047b009dc0275009ec01e00bac01a00bd8034017e00d005c500680163009d801fb51d5fa01cb7611abff81e00e003f01c00c1f00f007001e00e0060fc07c02e80f807801d7e03c017407c03800ebf81e00b603f01c006de00c805b01c0090036f005d02d80e003a01b7802e815807001d00b3c016c0ac03800d8059fc0e005401f80c0028,0x8be089d087c085b083a0826081207fe07dd07bc079b077a07590738071706f606d506b406a0068c06780621060005df05be059d057c055b053a05260513050004ec04d904c604a6048504650452043f042c0419040703f503e303c403a403850367034603330322030a02f202da0291024801ff01b6016d012400db009200490000)))) else (if page < 9 then (if page < 7 then (0x1dc0bb05802bc14c08e9d01e807c03c01d80a8035dc0be05802bc14c08e8f017807c02000f806802d6004001840bc05c0280082e008003881b00d00500185c010007103701b009e04d0187e83841ae0cf064827c13bfa0f907afd83ac157da0eb055fb839c14fd20e7053fb83a41cff60dd06dfb835c12fb20d704bfa835418bba0d5062fa83641abb20d5062ed835f6c1abae0d5e406a03301900c50427e82f413b7a0ad04ede82ec13bf20b904cfc82e4153720a904cfc82e416f720b704cdc82dc153e80bc05c02c8148094f504ad28256cc12b7a0b3bb05b82ceb414a085a90528216b41520a5d504e82567412a0859d04c8256ac13608bab046822f1c12e087a704b821e5c112087c505282171411a085a50468217141120858b042fd03a8197c81d40abe40ea065ee073f606b015ef03580afd81bc0d7ec0da06b,0x9e909a00949090008a9085207fb07970741071f06fd06db06b90697067506530631060f05ed05cb05a905870572055d054804ff04dd04bb0499047704550433041103ef03cd0384036f035a03450330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000fb00da00b9009800840063004200210000) else (if page < 8 then (0x554005001800918030812407001900a0046f01600ad0550290119fa0d505e02e01640a404cf003300d40660320180099d58e0606a03301925807103280f006002d01575638181c40de064027f1023c05e020807c034019eac70307201e40e206a034f5638183900e206d03300b7761abf761b0c0be04f00fed02e813c09b0457203501980c8022009002800c004b681c80d4066032008b901680ac05401100480140060025640e405a02b01500250f03901680ac0540095740e405a02b01500255d0110048014006002434044012005001800909011004801400600251404401200500180094103a00f007003201200531b17e416c036bf45d105600b2fd1744150028cbc63505d00eb811bb41c0060d60687067013ad415fc130018e58717073019b8b1bb41c8064db06af06a0153581a1c19804ceac74107801c3a01c5c1d406aaa808a0420028009a20cba0c802476907e03e00f8078ed60f803c71419c0c0e2830009dc405d710075c405b71006ddac1fc07eed60fc03e73e38bf0236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bfd54043021000c004,0xd3f0d0d0cb60c6d0c170bc10b820b2b0adf0a880a2f09d609be097f094308d4088a081b07d10787073d06f306a9065f061505be058c055a052804f604c404920460042e03fc03ca03980366033402f502c30284025f023c0219020301ed01d701c1019c0177015f0147012f011700ff00e700cf00b7009f0087006f0057003f0000) else (0x8c016007002000c80580291801c008003201600a00237018a0bc04e826810b8a0bc05802b41540858003f41e80dc06682b7701780a004e8268129b80bc04e826812808cdc05002741340940467f030017e0ba05b027a000e106f03701b00d08c016004001900b0023801800a104e02601210107e03e01e00e00604041fc0fc07c03c01810007e83d01d80dc05e70030014209e04c024310148094046022010bd00b80548298148088f607703a01ce0c60536502a813408e046022fc01800b105602a0121b80d0066832818808cec06e034019a0ca0467f83e81ec0ee06f02fa000ff07d03d81dc0defd07d03d01d80dc05e4001fa0fa07a0370179bc0be04f826812c08eee05802bc1540a60477702f81600af055029a5806c01800b405400ce806c03401920c60446c02e013209604a0223601700a004c82501110007f83d81dc0de05f4001fe0fa077037817dbc0be050027c12c08ec6053025811c088043d402601200890430213f01e00ed0750390199d80bc05802b414808cec05e02b41540a404656027012008d0450213c01da0ea0720330159c50648216000ff07c83d01ce0d805c4600c205701b8080032008e807038003e81d00d603b01800b40491e01f00dc04001f00d004400f2c02680f006002d01500938a0b701bf5638185c01c808003881b80a004902080b7880b3e282ec077ea0dc0500274119d58e0617004001c40c804f02680c00533a05d01e807c03b015006b8804101ff4037681a80cc064b4c09c00e5a604c0063b817c0b005782a811ddc0be05782a814c08e,0x11f4119d114610fd10b4106a10210fd80f8f0f460efc0eb20e690e1f0dd50d8b0d420cf90cb00c670c1e0bd50b8c0b430afa0ab00a670a1d09d4098b094208f808af0866081d07d30789074006f706ae0665061c05d3058a0541051e04c70470045803f50391033a0317028a0274025102150195013e011b00dc00b7009200490000))) else (if page < 11 then (if page < 10 then (0xbe02000fa07903601ac0772801b80c005a02901300225803c01800b4054011002ca009203801800a404c0248f013c08203700f80680337804001e40ec07402480e23e07a02f01700b604a00d5040f406e03601ac09402aa0812805401a00700300177e03f81d80e206102780fa000f907a03601920a98c016003e019008801fa01700b0054829010faa0c505e028013a09a9601b0078030016808ef008003c81cc0d0038e203fc1f40f9077037bb817c0af05502a411d1a02d007803801b0054980cc02e014009c00df20e706b8324167f80fb07502e8137fc0f807b835816dc80ac0540294109fc0fb0750368175ac0b604c025c10df80f807a83901a9c4067813f00100071037014009204101f00f00531e03f813c07c02000f80680236004001840bc04f024808003318034812408a03801000640297006782000e206c02f813c0617c04001f40f405502280f2f008003c81d00be05701c5c010007103601a009e0308c00dc04001900a004400f7c03e81e80e807103080b6d807c03681a80c804c01643809c02e00f003c014006b701c00de06a033013805d5003801800a204e0260122f008003c81d80e805801c5600f005902b0150090018bf02000fe07a03b01b807d7c04001f40f407402e00f2b807c02e81680a804c00e43009802c00e003401400484012005001800480180096004001840bc0580280082c008003081700b00500104a00d003801800a404c0249600f006002d01500900192801c00c005202601200225806c01e00c005a0240065f810007f03b01b80bc03ebf02000fe07a037017807d1e02f008003e01a00b003a3c05e01f008003e01a0075c010007103701a00a0030b802000e206e03601400611002800c0040011007002220030010004401c00c0044400a0030010004401c00c,0x14a4144d13f6139f134812f1129a124311ec1195113e10f410aa106110180fce0f840f3a0ef10ea70e5d0e210de50da90d6d0d310cf50cb90c960c190bb50b510aed0a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x8c016007002000c804fa001c80b405602a0048014006002740376808fb501680ac054011f3e376c6007002000c804c011e00e406002d01640ac054024004a3005502480e0040019008f0837817c09f04e826811d55009e0110078012aa04400a004f02280c004001100676a35781a80cc064aa8110027813408a03001480800220049b02d807c03801b8098027d00dda07f037819009fabc1c006002d01580a910027812406002000c804401d2703501980c8022005001800910027811406002d010004400bf20d5066832413b10028013c06002d0100044017100278124060020008801e20050018008002200e002f02357804f811abc0e710028013c060029010004400fda8e071e02f013c07c02000f80580237e04001fc0e604f01f7603141780ad05502165006802480c0052026008f6a03901a80cc06402d01580a97c04001f40e804d02280f001bc08d5e07f02f815009f1e02d813c07c03b010007c01dc08d5e06102f815009fc20de06e033c1920a004cf0235781e40c205a02cca00e206501c00c0052008d5c1c5042eae0e281977601680ac054d5c0cc0265f805600b2fc02a0051ab819c04ecb80ba01d63405b00db430320091bb01b40d602d015afd02b015002c01471025011802c0104052019008f102fc11e04001fc0ae02000fff83f41f20dc05df0235781680ac054e046c306a81680adc08d5e0d702d0152f008003c81d80aa04501c7141e00700260120047c20bc04e826812808ce2833410b7804001e40e807102480665007103280e00600290134600b0037010007c032008,0x121c11d2115f113a10fb10e31099102a0fd30f7d0f3e0ecb0e8c0e0c0db50d690d1d0cb90c550bf10bb50b510afa0aa30a7e0a5909f509dd0979092f08e6088f082907c50779071506c90673062705d005ab05860554052f050a04e504c0049b04760451041203d3036f030b02cf02900251021201bb01710128010500ae00570000)) else (if page < 12 then (0x71028208003e819406002d8f017808203700f806401d000710370124052026008de00fa0790388160092038be01f40f40710308137d01780b2054826410b7e8b4e0f005401c0051c08d5e06102f815003f18030815406e01f00cfc83241520a60520222dc1520a004e826410fcfc1fc0f003f01c2e9027813001e00c55507002600c0018ba409e04e007803974813809800e00639f83f01e007c0387c838413a0990447002d810a06001b703011df823c0bb05b82000fe07102780ec06e02000fdb02000fe076037017807c03801b80c802d7c09602ec10007d03880ec06002d00dd5408802100a004f02280c00400110045b01780b003e01b809804001f00c803a5011805b81a006e03001480800320088801c40c2030010004401c0088f015c09e03e010007c03200ee405a02b0088032015005001b901a80cc02d01280480140069600ec06002d01200440172c03881ac0760300168093c016c0980380104073b80bc050027413208c8c01840aa03801000640111801c00800320160088017f41e80eb06e0334177c409404600c204901800a40400199401c40ce04101b80a4049d58e0607d03881b40cdf20c905b82bc1520a40445540138034014009e407003681a80cc06402600b00455500520110050026aa04400a004901800b404001f008dc010007f03881b009e030008e6832415a099042f5638181fc0e206f0324600ae04901b8080032008aa80190088028013d00dda07d036819805bb60cd05d827412808ce203e41920af054826758197438a04c0246ae0e28130091c407c832415209d04cf6a35781c40de064027d54009fc838413a09904b7400e283200e405a02b015002400a0034a0070030014808c01155022004f02680c0040019008f0833c1760af04f8277b01c20cf066832813a08c,0x149f144813f1139b134412fa12b11265121911cf1186113d10fe10bf1080104110020fc30f870f4b0f330e9b0e110d930d130c960c180bb40b500aee0a8c0a3509de0995094c08f5089e085507e4078d074106eb06ac063d05fe058b052704eb049f0448040903bd0374032a02eb02b9026f0223020b01cf014f0105009f00560000) else (0x2e916a4045748b4e09e011007aec13e09b0430212740ba01f00f007602a009c400c204d01800b40400110074001c20de06a83141410007e83d019a0ad04efe83e81bc0db0678334135bb038a05a02b4001c20d5067831414004fe046af02f815009e01f8f018409e03e010007c03400e8f00f804001f009803b5707140a204f008eae0e2835758197438a0cc0646ae0e2815758197438a065d6065d0e2814409e011d6065d0e28017e817c0bb0550268075ac0cba1c5042de010007d03c81a00b0038cd06583141780b005682932418a0b805802a414c0a48801c40a0029010006402200ed6065d0e281563007902a80dc04001f00ceb00e282140cbab838a005d6065d0e28357fc1fa0f9070836c13bbb0aa811e02f015007c037010007c01c004b002000c20550280114041c08d5e16004001f40c20500278080033da8d5e17004001f40e206e02800c0053bb00c205f02a013fab1c0c2e008003e81c40dc05001800a62007102480c0040019008803b5783f80e206f032013e000f907803901980c806282e0150084eac70307303900cc064e046af0b002000c205e0280134040019a082000e206e0248114060020008803bb51abc2e008003f81c409a029008df025808003e818409a0300168047ab1c0c38814104001f40cc030016f0235784600c205a01b80a4032011aa812801c00c005202601200440158007903881b80a004101f00f00538004101f00f00520260120064023100278124060029010007c0237c09602000fa06b01d80c005b55022004f02480c005a020008d54088014009e02d014808002355023005801b808003200a004554088013c08a030010004401f7c09601f40f407102080b405510027812406001f00c80465007102480e0052024008e7832416e0af04b022010f7e03f81f40dc05e02080ee3c06102780f803e016008c600b0037010007c032014,0x1582155d151e14e2148b142713dd1393133d130b12b41268120411ba117b1156111710f210c0107410420ff90fc70f700f1a0ec40e600e2e0dd70da50d800d4e0d050c780c210ba10b210ae20a6209fe09b2093408e8086807ea077707060693062005ad053d04cd04690405039f033902d3026d020901b2015b010500ae00570000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x450218109c507b02f81700b7059029a3c06102f010407c01f00b003bf41b60be05d82c813e03aff07d03e41dc0de05f7e838413a09a04cdc0100071035813c09a030f6077039c1b20c9062829b6107141a9f40ee07603ac19e0cd05571023c06102d807c0337e8ba20ac05400975783800d40660320183b51abc0e4071036819805bc407d02bc15a09a9601c409a03c01680a40237804001e40ec06502280e2740ba03d00f807803b011fe03c01c80dc06803341880ac0466b032e955038a11002780c0052020008c001c40dc06802800e006002901300938183c00e1fa0ec06a834019a0c904670303901a80cc064c906282e01600ad054829a2005002680c005a020008803b57155038a11002780c0040019008e5c09d02e80e603e01e00aa3004901b808003e01900a4e817403e01e00ec04601a9601b007802d0150090023dac1fc0fc06001b80bc04101f00dc060011e202fc15fec0be05b829812c03694046016e03701800a404001900880162006102480c00320110075fa05602a0082031008e8606b82dc132094014804401340060018408203e01d80e006197017e09f01d00bbf81f20f506000468208003081540a003c01c00c8048020b002000c205e02a81400419781ec0ee07382f815e0a904700e806c02cc6c5d1077033c17c0aa04f80b80518d01bc0cf05f027c12c02e00e75635783c00fe06f032013f58197438a16004001840bc0580278082000ff07c83d01b00b7ba40b704e025c03c01c00c63405b027808203faaa0fe04e01f80395541e00cc0380132aa83f813c07e00f55507002780c001eaaa0e00540180051740130018ed45a702d01580a95541fc09803f0062aa83f81c007e0305d004f007ae80270039fc0fc07c8300023740b4e022,0x141f13fd13a6134212ec12a31267121011ba1195113f10f510b6106a10110fd40f7d0f260ecf0e5f0ddf0d620d3d0ce70ca80c520bee0b7b0b220acb0a740a1d0990096d092408a6084f0803079d073906fa06be064005e9055c04e90483042a03aa0360030702c80289024a020b01cc018d0168012900ea00ab0086006100250000) else (if page < 15 then (0x4001fe0f907703901bc0d405f7102fc11e04001fc0b602000fef036c19a09f04e826411c084e204d80f205701c009803fc507f03c01c006f030013ee0080038819c09e0490185f02dc1640a904c821c06d7c03e81d00e20610268106f008003c81d80e806100cdc00f207103701400820298003fc1fa0e406a033c17d7804001fc0f205802a80df8808003c8194082030014d800f206102f012408201188014008202900c80440197003c81c40d806101480478811e00f806402200bff07e83ac19e0cd0556af07f01840be054027ea83141760a004f8277f41b60a004f82741290007f83f41e80db04edf00fa0790360170083abc1f8071036819805bec0e7067832415e0a9fd07582c015e0ad05267832415e0a904b021f9f83f81f007e03c7f83f41f20eb056d5507c03c00f0070e203d815e0a904b73f07c03c00f0070aaa0f004f01c003d5541e009c0380072aa83c01c007003055507f03200fc048d5e0e00398182000e106f03601a009d9401e40920300148090023dac3880fe07e0082e800b404a012005001bb81d40b005782b014c08e0455e025008003c819c06e030014dd02aa84e823c05b01f00f007602000f805ae008003881b00d00610180047880fa05e02bc13a08be10648280132096043df80fe079038817809e03e01bf7033c17c0b00578298109da8aaa1c506add004c00dc0440170050012aa83f01c007c03055507e02780f801eafc03700c805c014004ba455507802600e0018d5c1c4077029809c02e016007aaa83801580600167702dc15e0ad054826411c084af04f823c109dc0e605f02d815e0aa04f8218109920a90450227b817c0af05682a411c084afc5550096782bc11e084,0x1377131312af124c11f5119e114710f1109a10430fec0f950f3e0ee70e900e390de20d980d4f0d030cba0c710c270bdd0b910b480aff0ab60a770a3b09fc09bf09800941090208c308840852080807b10772072606c3065f05d2056e052404db0477042103ef03960357031802cc0280021a01db0178014900d900aa0054002f0000) else (0x55408801c409a030010006402200ee200f7880fd07d83e41b00c9056e340e200b8058028e202bc15a0a98003c81d80e203d01800a404dc408003fc1f20ee04cf101600af054f100fa07903b01a0082011fc07c0380102071020e002f013c09d04d026012809004644009e04d01800b40400110077101fe0fa072033c19a0a004e82338810007f83f41f40ee06682778181f40f606603200ef7819e0be05b827c13408a04275638185c01c808003881b809e04901800b6e8035019e0be050021003c01c8003e41ec0e806c6ed07c03c01c0081020f3f07e03e01e0081020fb839c1700b00548293b51bb41e00e00408106e8027813003700bf0232e87140b4056e4066032018a0bc05c02c8148084a082000e807103601a00ca05001876a37683c00e1da8d5e0f00387e833417809d04d0264119c507d02f81760af04d022f9019e0be05b82c015e0848003fc1fa0f0072033c18a0be05e02b008bab838a10007f83f419e0bedc05e02ec13a094046022f5785801fc08003081600a004f0228082e0080038819409e0450187f03c00e006102f815009fd00b00548298111f20f607a03a01b00a9ec05802b415408ccbc0ba056010407bda8e826afcba1c507001a80cc060e106f02f813e09d047022fab1c0cd6065d0e285c0100071037013c06002d9d03b81d80eb06502e807c03c01d80dc03580061028010407c03b01c00c002200e0047563819ac0cba1c50b802000e204f01800a6aa0440108050027811406002d01000640230007f03701840b205702780f803e011e046af0b002000f607703081780a0020e0465d0e2858010007d03081780a0020dd816004001f40c205e028012408a020c002c014009204101f00c00320110074a023003701800a404c01f00c804776058010006102f014009a02000ce0014008203e01e00a40320110064a0230030014809804001900b00463c05e027810406e01f008801efc08003f81e40b604f01d80dfb81bc0be05802bc14009f0425800f2071030816c0b00500107f83f41f60f9072038419e0be,0x176f16fc16e6168f1650162015bd1573154314ec14a3143313cf135e12fa12ae124b11be1158111b10cf1083103a0fee0faf0f700f000e8f0e5d0e2b0dd50d7e0d280c9d0c440bee0b6e0b170ac10a850a3c0a0009c1099c095008fa086007d5074b06be063105b4053404b4043403b7034602d3026301f2018e012a00c700630000))) else (if page < 17 then (0xff07e83e41c80d406782fbb81c80de06a034019e0cd047013b5019e0be050027c132084ff07d03d81c80d406782fb8809f04e82679016e0af055829c109fe0f907203841a80cf05f7101f20e10600047880e104e82679019e0b005782b414c08bee07203781a80d0067832411c04ed406782f816e0a004f82139019e0be05d82c015e084e203e41d40e405f02a412dc80cf05f02bc1540a604272033c17c0af055029813fc0cba055503501980c9c20dd06b0277841ac0bb0500274119d80e606e033c19a0c90467083781ac0cf064831413a099022f101c209f04ef801c80e005a02b015002400a0030013841b80d806a034013e09de2033415e0a004f8277b81a80cf066832415e09f0276af03901a80cc064011002800c004ba05b02cffc1de0e4057f7039017c0b005782a411c084ee07202f815e0a90538238109a80cf05f028013e09d04270837c1a80cfe203fc1be0d405c0298137da0e606682b7ab81cbb51d040e5fe0df06a033ffc1be0d404ff141cc0cd05782ac10dde0e406782bf7c1a80cf04fed03581a9d40e607271027406d03580f80357e8ba21c405780b0051fe0f907a03a01b00b7e205c02c013a04001c40d606102d814007c0300107101fe0eb05e02bc135f20ea07482a7880ff07c83781620af04f825b8814107c83d81e80300148080032011e200cfb41cfeec1600af056827410bfa0fa07a03b01c20bce203fc19a0b005782b7b5169c0c205a02c806776004e3c05b02780f807602000f80478813a02e816c07c02ae203b819e0b005782125004901c00c005202388014009a0300168080022007,0x126c121611a6115010fa10ca1081102b0fee0fbe0f680ef80ea20e4c0df50d9f0d490cfd0cce0c850c2f0bbf0b8f0b120abc0a720a0f099c097a094b08e80885082f080007a9077a0762073d070e06df069506660637061505f305a9055d0514046f042503f60392031402fe02e6029d0254020a01be01a6014200f800ae00640000) else (if page < 18 then (0x1c506a8217579740afc55503501980c9c80d406783341960be05b821006d0007e83d01cc0dc06282f381071410a06a03301900b4056eac6af039f1005a013008f102f00fd072037019a08003c81c40cffa0f407303341920bb0548277880ff07c83b81bc0af054823b8817009b02000e206702800f8070030009eaf2e8071023007901c008003c01c009f5638185e01fe0f707202dc1000790388198071da8e7e0f00385002780dc06002900f8064028011e205e025008003c81c4052017bc02000f20680308154071c08d5e0e002f815003f740aaa007cc06282b012008d04544008a030010004401c005b002000c205e02c013c040011d6065d0e2833c17c0a004f82771b17443880b001700a2aa008f601920b804c8258128087e203fc1c80bc05782a813e084fd07b83d41d40da05bdf80e2044015e050010004401c00ce046af03e81840ba056e820fe07001f80c1b80bb04e826813208cdc06682f017609d04a022f5807141980c8002c001fe0f807303901bc0d605f02db811b0c1c005f027807f8a0fe078033019007e0384600aa04501c0080032016fc07c03c01c80e00408190083dac1f80f804081077683f81e00e004081079f83e01e008103081079f83f81f00f004081072e02e813c04101ffb03a01c80cf05f82bc15a0ab0426382d81500a7cb85f805782ac08203de407083501a20cf06282138103380fe06102f8152e807101c201e00e76a3579740aab55023c03e01d808003e016008802c009abc1f007103501a40cc029b802000e206b03400c0057ac02e00cc06402000f2071037013c06002d8003fc1dc0de06a02f8136097e284e807c03c01d80c805401add85540e284780bc03e010007c03200eee06a034019e0be050027c109c80cf05f02c015e0ad0427101fe0fd07ce362e8839019e0be047021005c02c0146a033c17c0bb050027c109fa0f907202bc15a0a9,0x159d157a152114b1145a13f413cf139f132112be125a11cf114f10b5108310140fb00f590f0d0ee80e9f0e480de40d7e0d320d1a0cc40c600c170ba40b580b190ad00a7a0a3b09ca097e092708d0086d082e07e20796074a070b069b066c062005ca057e053f050d048d043403dd035002ec0288020801a5014f011f009f00490000) else (0x7f83f01f40f007703801bc0c005f02df8808003c81c40820300148080011c40568204082011e820f807001e00c17e0ba012808c02a013003801b80c004c020008802b880410188046f807d03c81b00d604101ddc02bc15a0a90530222fd1744aa81c409604a016e0af05380b4023f00f707803a41c80c8e0465d2aa0714180080030814008203e01800800234106782000e2061028013c09a0450180080023f20f607a03601920a9e046af078030010007f03201840a004f02080f8060020d5e17007f03c010007e036014009e04501870235784600c205f01b807c033c08db268705d827412808c02d0133b585e01fc0f804001d00b0037bf00a804c0240013c20da06c8327a01b00d0064831810bd80e106e033c19a0c90478217b587102f00fd07082000f207403400e3f01e00ed06602b2000f907a0324152099dda0fc0780380102041aaa1c507803540e155438a0fe07803900fc070ba055509d02e80f403e01e00eee815541e00c80380122aa87141e00850385540e283f01e009d04081f00e005e020e3407c83b819e09d0480210082031d5c1c508003841bc0d00500276040fe041dd80fd07c835013e09d04cc001f20e706b8326aa044009e04d01800b40400110025d008f027813005702780f80440200074001f20f4073838019e0c7062c001f20f407382dc153748b4e0f804f01e003d748afe0f804c01e0031748aaa0f804e01e0039740aaa0fc07801f00e1abcba05550700182e815541f80f803e01e38a17007c03301900a804001c40d804f02080c3741ac0c504df6b0e203d01c207e03e5740e406a03301900b405602a7102fc13a04001fc0ec06b01f006a580ee072032417c0bb05b82bc15208e01e00c005a00ce283c01aa0700260123b51bb4047740aaa0f807001e00c1c80e106a033c19a0af042013bb81c80e106a033c19a08e02776a3579748aaa09800c46009203801000640274104001e40e204901000640237804001e40d005502280e35707141980c8aaa1c507f033019007e,0x170b168e161d15e015a114fa14ca1473142a139d135412ad121511cc1118108b10250fb20f4c0f0d0ede0e950e320db20d760d2c0ce00ca10c480be20b960b570ad70a6409fe09dc0983094608d3085307ef07a50759070d06c10675063605ea0552052304d7047304020350030602e10295023201cf0183013900d5007e004c0000)))) else (if page < 22 then (if page < 20 then (0xe205041000790388124040019bc02000f207102a8124071b68d5e0ff07d03901a80cf05f02dc0ac054e046af0e2050410007902d0104033c0cba05550e202000fa079038810406001fd5e5d02aa83c00e1fc0f80780380102041cba1c50b80380100071030013c060029d5e0fe078030010007103201840bc04f02080f806002d014f6a35785c019808003881980c805002780c005bb0c1fc0e002f813c03fc507803901c00cc06402dc13208404081c0083fc0f0070032415209904081f00c0041cba1c50780380180080038013c08203e01e00e003397026c0ba05b027813004101365c0e283c01c80e006a033c1980c805782040e004101ff142000e4070035019e0cc06402f80fc07c03070235783fc1c80d4067830017c07d03d81e408203e01d80e0060019ff07e83901c20d406782fbb583f81f00c0037017808203c01bf141fc0f80780380180070030015008203c01bf3f0be03f01f00f004001e80e005c01e5f807202bc1560a701600a32e02e816c04101fff038017409e030010407f55438a0850260123b587141fe0f0072033c17c0bc05601f00f17c0bb05902bc13a08b01d75638185c01c808003881900a004f01800b4053ac0cba1c50a083f8100071037018409e03001065d0e285801e00e004001c009e02000cf1423c0f007001c00c004f01f008003e019f005d02700e004101eeaf32e974038a0f004f0260100070030813c08203ee406782dc1600af04f82137687141e00e006782bc13e081020f02357830010006102f813c08a04101f00c3811abcaa811e030815009e04101f007c032004d5e5d02aa04782300e004f026009e04502080dc0335e0ad054827411808bdd85540e2847809e03e010007c033bb41e00e006783141760af04081077683f41f20f007203801bc0d4067832415a081020e5d0e283800be04f00ff6b080038419e0be05d82bc0fc07c9b02d807c03801b808c02d04043c5070833c19a0be057829814009d04a022c109ac0cba5fa0e283841a80cf06402bc14009d04c8240108041018f703901ae0be05d82bc1520a004c825011c084fd07c83841b00cf050027409fc20c90548280132094e106682b413a099da06a0324140099043f203781ba0cf066831818a0af0427141f00e407083581a80cf05f82f016c0b0057828013e09d04c0240109ac0cba1c507f03f01f00f007083781800a004ee783141700a004f826813209604754828013e09904a021f57838018007f03901c40c806002a014009e04101f00c00415f806e01f00b80280097403880f605f029813c017b802000e206c0338184060011e203c01980c004001c0098020,0x1dfc1d981d411cb41c411bb41b751b2c1aac19eb19511905186d17f0174916e3162f159714bc146613f3135b12db1282124311ed11ae112110cb10310f970f170e8c0e430d9c0d460cd30c460bac0b050abc0a4909d6092f08e3087008190805076d069f060805a5055c052004d70467038102e70277022e016d012100c800640000) else (if page < 21 then (0x1dace7e1c40708204083cfcdda1c407f03c010207c0300107b587101c207801073f0e203f81f80e103f01e0041c404001e40e20410148064023cf8aabcf8b4fd04d5e0f00385fa2e887102820f0070030015e08003c81840b40410180067b59abc1fc0f0070030010007103201500a004f02080f806174438a17007203801800be047021010007103001040700300176af2e815541f00f004081078a0ff07803b81c80e006782c015e0ad0548264102041d6065d0e283fc1e00ee0700300132081020f141e00e0028813c023cfc1fc0fc06001f80f0011d6065d0e2833c17c0b005782b6e8155438a0fc078030015e09f04c81ec0e003bba05550e283c00a204f008e7831416e0af05682a4133bb4ba05550e283c00e006a0336af0b803e0100078038819009e04d01800a7b51abcba455504f007b579974ba05550e283f419e0be03f01e32e87142c00c004001c40de0640308130040009cf06002000e2061027812408a04101f004401dda8aaa0f00384001fe0e406f035016e0afd5c1c507e8264082031dda1c407002040832c06782f815e0a904701c40ca03c01800b67406b02d80f807803b016806b880ff07b83901780af050827fb51abc100071035019008203e01e00dc0600290047101fe0f7067833415e0adff06782f815e0aa0530212e815541fc0f803f01e2c007103081780b8041008dd02aa87101e008003801840b405002080f0025740aaa1c40a083c010007003081680a8050020804b579740aaa1c403c01840b404101e00ef8814104001840ae050020809bf41b00d50668324129740aaa1c40a081e40e206002080a4031abc2f017009402dc10007903901c40c203801b80c00520110050018009c0c38817e0bc03f81c008003c81d00e206002d80f807755038808003c81c4082029008802ae8155400b740aaa00b91020ed03501920b704c8250111fa0db06282ec13a085d605d109603301580a801e00c00550107f83f01ec0ee07003741a80cc05f76b0be03f01f008003d0170079abc2820e006a013c08a03e01c008003e01900b003ae8155426c0de05b028013e08e01f00e006e01bd5e65d2e8155438a160070030010002000c804ae815540e7c409d04b00d603e01800b404801ae205c027408003881ac0d003e018006b5787101c0079038816808203001680678814104001f40f206b01f006b5785041f008003c81c40c204901c00dc060020,0x1b711b251ab21a731a0d19a9199119791947188617c516f7169e15ec155f151514bc145613bc1363130d12a7121a11ce114e10b4101d0feb0f940f480f090e7e0e1a0db60d0f0cb80c620c160bbf0b250a7e09fe099a095108d107e9073506c2069d06780663060d05c4055104d3046d03c6032c0292026d01fc017e00fe009a0000) else (0x36013e09d04c822010fb00b704c8250110087c685d00a083b819e0c505d02c015e0a9047018409e04101f00f0076013008eae2aa071422004f01800b4040011e046af2e8155038a14105d827410006102780c005a020008f023579550282080030815009e04d02280c0040011e046af32e955038a141040018409203001000475419a0bc04e8268119da8b4e1c40bf047810007f02a008003fac0ba25550e203e01c00ac054026410004f02080b4023550388080028013c08202d00c8046fd1744aa81c409604a01dc0cf06002bc15803801800a40480110055540e204400c204d02080a403e011e046b034387101c00cc04001e408201f008de02300b704001e409203701000640232c077035419a0be05d82dc15e09f04e80f006002d012554067830010006f027811408203e018007c023fe0fd07c83841b209ded46af2e804780a804f02280f804001f0070034013a80cf05f027c13a0990427c836013e09d04c82238a080027812408203e01800a402200ec0040014008203000c805802200e0046b032e974038a0e0060027810004101f00c0023a80cf05f02ec13e09d04b021381197438a160070020009e02000ce002f816e09f04e8266aa04780bc04501f008003e00e00680278a140040013c08203e01c00c3811ac038a16007002701000790208047811ac0cba1c50b002000f20610278083880f405202741337e038812808c02a01300790308107811abc38808003c818409e04100c8047b81d00e406a033c19a0cb05b82a75787102fc17c0bc04a01fc0fc07c038018008001f00c0052020008f1028208003c8124060029008d5408f0178076037010007c0220048201ddda63407803901c008102080c7801be0d5067027bb583fc1c80d406782f81020418f015c09e03e01b808003e011ba0555060027809e04101f00f00700300114001fe0f907703901bc0be05dff83c01c80e006a030017c0bb05782b413e09c0480210075c507f839019e0be05d82dc15e0ad04276a32e87142e008003881b80a004f01800b7f41f20e406782ec16e0af04200eb1a03f81f20e40600104062011d601c505d82bc10a041018eb035798d0aaa17007f03b01c80c005f02ec15e09f04202000f0071037014008203a01b00c0023ac0cba5d10e285c01c80c005f023810007903881b80a004101800bbb59ac0cba1c50b803f81f80f004001c40dc04f02080c0023da4ba21c507f039019e0be05d82bc10807e02080e75798d02e00fe06603201760a904001f80e2064028013c08a0300177f03f01c00c00408104023978bf20e406782c013e08401d00bb5807141aa04c0246b00e28214098048d601c5042814409e011fe07e03c01800810208046e008003c81c40ce05002780c33c18a0b705782b4152086,0x1f6a1f211ed81de31d701caf1c081b6e1b251aa519f1197e18a3183017a31725167315d9159014e91493144a13cc134f12b5125211df1196111610b210320fb20f750f020e820e120d370cd30c600c4c0be60baa0b440ae00a5309ef093108b3082607b6075006f705c104e60425037e02a3024d01da019b015c011000ba00560000))) else (if page < 24 then (if page < 23 then (0x17804001f40f206f03380def808003e81e40be05b01df3839019e0af05682a4117fe0eb072035c19e0bb05bcb00d604d01d80c005a011880140092041014804401d4006002000fe04101d80e3141780ba050027813a085c004001a008202d0148023a81920b70548298148088a003000fa07102080e00617e03f81e80dc04f020807e800c003c818408203e01e50018004101f00f006e03088013c092041014804401d4006001c408203e01e00e38804f02080c002200c00450018008003f8104078037a0030010004101e00dc03f40060010407c03c01c00c2800c0040010407c03c01c50018008002080f00700308c00a40400190098046e8871015a07001700a3b587101c20cf03f01f2fd15541e00a802080c6e813c09802080fc031e00cc064014409e011c680fd07c83900820318c00dc03e01900880165803b01680a402200be204001fe0fd06783365007903880c0052023f005b02400a204f01b5e00fe079030815406fc403f81e40ca04100a7141ec0bb05b82bc15340060020008203e0185782b4152099043f101f20cc0308147e41c20c004f82776c19a0bb04e8217f41f20e106c82efe419209904b0217881790208046fc02a0082031e20500082030e2c6b032e8716fc02b0082031e283901bc0d4068033c1760b705782741098d01c20d406782dc15e09f04e80731416e0b005782a410bac0cba5d00e283901c20d0067831815e0ad04f0210082037018805efc04401c80e106282ec15009d0420140082030008803b8a0e406f03501a00cf05f02ec16e0af04e8210074036aa814106782e816c04f022810407c03b01b80c003e011d601c507c03841a80cf056827c13a099047021005d5502820ba05b014009e04502080f80760370180047579740aaa13a07f03f017403e01e00eefc955038a14105b014009e04101d80c00235f823c05e02780f8076037010007c022004e0465d2aa07142fe06e030814009e03e010007c023978bf255408f03fc17e0af02f008003e00e002554088014009a030014808002200e,0x175116fa16a3164d15f715a0154914f2149c144613f01399134212eb1294123d11e6118f113810e1108a10330fdc0f920f460efa0eae0e650e1c0dd00d860d3c0cf20ca80c5f0c150bcb0b810b370afb0abe0a820a460a0a09ce099e096c093c090a08d8084d07da079106b606020550049c03f5034e02ce024101b4010d00730000) else (0x17443880e005401e40e206a03001072e974038a05a00f806402e00a0025f80e283fc19e0af04f80c4058028d6065d0e2838419e09f04e8264109d58e061c40a081f40f207101800b78a0f9075039017c0b705902bc115c506782f81600af05302100fc070e8070235787102f817803e81e40c3c08d5e1c40be05e00fa07903081538814104001c40ca06101c00500238008003c815c08203e01e00dc03380080028010407c03000880380118008003081540a004502080f80618008003f81d80dc05e02080f806180080027810407c03c01c007c0278004f02080f8078038018007c027e40c205e02c014008203e01e00c2000e206e028013408203e01c00b700100071037013c09a04101c00b7000fe07103381780a004101f00c3000fe07103581780a004101f00c30010006102f01700a004101f00c3b81760af05682a413a08e04273f0e203f81f80c003c0080023cfc3880fd078038415e07e03865c09d02e816c07a01f00f0035f20ee05782b415209d0470212fc071025011805402600b0041de056827c13a09a04c82381090007f83e41dc0e406a02bc13fc20cf064831416e09d04c8116fc039019e0be0578210082031d5c0e1067828013e09d04200636819e0c505e02ec13e09d04cf141c20de05f027c13a0990477f83dc1c80bb05b82bc11c037ff07e83e41dc0eb06b835019fc08d5e1c408f01840a801f0074600aa037014808003e019008e001fc0f206e02f0104078037ff07e83e41dc0de06b8314153b40d4067827c13a09904302138817e09b01fc0f4067020805b701b00ad054827c13a099dc06c02e015a09f04e8266000ff07703901a80b704ff141fa0cf05782b4152099bf014006002b0150080020df80fe079030816c076037d406782ec15e0a004f8267b59bb43880f804e820408397026c0ba05b01d80820168c01e409202000c8050023c508003fc1dc0de05d82dffc1c80b705802bc11c084fd067827c13a09904302138a0ff06782bc13e09d04cca00e204901c00b4052011ba055507f02e810a04101fdf00fa079035817008203cb002000c205e02480640230007f83b81c80de05d82df8817e03f81e40e206b01f4b00e204d01e00b4048011,0x191518a2182f17bc174916d6166515f41581150e149d142d13bd134d12dd126d11fd118e111e10ae103e0fce0f5e0efb0e950e2f0dc90d660d000c9d0c390bd60b700b0a0aa70a4309e0097d091708b3085007ed078a072606d0067a062305cc0573051c04c6046d041403bd0366031002ba0263020c01b3015c010500ae00570000)) else (if page < 25 then (0x358197438a10007f83f41c20d906802c015a0a904eeb032e9740aa81c5070836418009e04c020408203e0180047581974aa81c5060020008203e018007c023ac0cba5540e2830010004101f00c0032011e283f81c80e106a033c13a0990408107581974aa81c5088013c06002000c804401d0007e83841a80cf062827c13bc209d04d026412c08c0447101fe0fd070827758197438a0c004001c40dc05002080f80600110074001fe0fd06a831414009e04eeb007f83f41dc0e406f02e810204101fd540e203000bc05002080b403e0118003fc1ec0e4067833417c0bb05b827411803bfd06d03241780b705902a41320940457101fe0fb07c83901a80a904fdd00e2027403c018d5e5d02aa87102820800308140082012e203f419a0ad04edd02aa87102c013a04001840b605001f00838816009d02000c205b02800f8054020f1020eb007f83b81c80e006782bc13e08102080ffb51abcba011e04f02600a804f01f00800220048883000b004101f00c00320088003fc1c80d406782ec15fac0aa81c5088021409e04101800a4023c0838a0e002f813c03f978c6c5f9072033c1600af042010407fac0cba1c5070833c17c09f04eeb032e87141c20cf05b82bc13a099d6065d0e283fc1f80f006002f816e0b1054827c133740aa81c408f0470230110070827407c03801800475785801f00e006782000e206f033019009e0490105d00e284d813007f03c810407c03b01b8028009c08d5e55408f015009e03e010007c03200e0027403811abc2fc0f004001fc0c805402780f8077d00e2e0c005b01fc0bc04f02080f807603701865c08f833c18a0c005802bc10003e00f8064011cfc1fe0f007203841bc0d406782f8102041d606362fc87141fe0fd06782bc13e09901b4b01920b7054829811007103580ec06002de0465d2aa071429c06e028013c03e01b00beb032e871428208003881b80c205e018008357155038a0c0027810407c03c01800640235502820b60280104076037018004401c00aed60fc07c014009a04502080f80600110076a033c18e0b6050027c13a0980470213b598d8ba20ff05f02bc12c04101c80dafc13a04001fc0f205b01e00ec06e02ad5e1c407c0274100079038010403e019e283e41c80cf05f02ec16e0af0530213880fc07c830015e07c03000b4040011e0465d0e28580100061028013c040019aa811e042018409e03e01d807c0320048003901c20d4067831413a099042013f811abc180079030813c09a04101f00f30010005002080f0070030008803801141040018409e04d02280c004001f008e0014008203e01e00e00600110060023811abc38811e030815009e01f008eaf0e2050410006102d01400820238003f41f20e406a033416e0a904cf030a081e40e206a032010406e029,0x1fb21f0b1e4a1dbd1d301cb21c251bc11b6b1b2e1a871a2319a319301898181b17b7177816f816bb162e15b0159b150e1474141013b9133912ed126d1207119410ed10460f9f0f050e6b0dd10d370c9d0c100b830af80a6b09de095108c4083707ba073a06bc063c05be054004c0044003c2034202c5024701ca015700e400730000) else (0x6b02aa07101f00e4070033c1800af04c02000e2061028010405001e008d5408801c40c203001680800320110076b02aa07101f00e4070033c180099040018408201e008d540e201c40c204902080a4023ac0ba05540e203901c00c00400104023ac0ba05540e203e41c80e006783000c004100f8047d01c80cf05f02ec16e0b205782b413a099e203e41ea0e4067830015e011e203e41e80e406782f015e0a904ceaf2aa07101f00e407003381800af04e8264100071030010403e011eac7030be05e01fe0fc07c03b81c00c005f02000f207102080ec06fd58e065540e203fc1fa0f807703901c00ce066830017c09d04001c40c0050020807c023abc38817e0bc04781c008003f81e40e206001f00e004001faa811807e83e41e80e406682f81760b705902bc13e09d01c00dc040019008ff83e01ec0f007703901c00de06002f81760b7e061c40bf05e02e008003f81e40e407102800f8070030aa81c404001e40e2041014807c023c80cf05f02ec16e0af0568274109c407f83901b80cd05782a413a09a04c822b811abc38817e0b0047810007f030814004001fe065540e203f8180061027010403e011e046af0e2030010007f038818409e041008f101fc0f907203341920c005782a413e09d008d5409604400e205002680ec06002d0100046aa07101800710308124082019008eb02aa07101c80e006001c0082011e203fc1f20cd06482bc15a09d04cd540e2014009e04d02080a4023f20d606683241760ad04e82535787101fc0f907203241800af054827c13a080038018409e04101680479f87101f20c004001c00c205b02080a4032011aa81c4060018409e041016807c023bb4d5e17e0bc05801fc0fd070030017808003c81c00c204101f00ec06fbb02fc17804001fc0f205602780ec06e019c6c5d10e203e41c80cf06002bc13e09d0140047880f9072033c1920af05502a4115c407f833c1620af055827c135c08d1065d0b0046019008003080dc040019008f101f20e406783241800bc05782680235502580e4067832417c0bb05b82bc15209f01e00c005a011bf45d12aa071025812807c83c01c80e006783001780af04c80a0023c08d5e1c406002000fa061024810403e011bf45d10e204b02200ee072032415e06102680c0050020008e8832e87101c80e0067832018008003c81c008201f008eaf0e205f82f016007f03901c00cf06002f01000790380107880ee06783341920af04e82675807101c80c004e0104023da8bf45d12aa07102e012c094032415e08804001e40e407102780c0050011bf45d10e2050415e07402a80e000bd00bf45d10e205e02820af04001f40f204901c00c0023c407f83901c20cf06482bc109748aaa0e004e01800397e8ba25540e202bc1000710278104032011bf45d12aa071025011005781c4092038018008003e011d600e406002b8082011,0x209b1fb31f331e7f1e191d991cf21c681c041b931ab819dd18c11800170b167415c0154d14dd145213b8133812ab12131186111310a0102f0fc90f660e7e0de40d710c890bfc0b620af10a8d09f3097508b407d9074c068b05d7051604b20459036402f1023d01d9018d0100004c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1655 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10652 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000100001100008001000080000100000100020002000100020000010040020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10653 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10653 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10653 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10653 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10653 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10653 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10653 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10653 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10653 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10653 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10653 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10653 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10653 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10653 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10653 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10653 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10653 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10653 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10653 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10653 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10653 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10653 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10653 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10653 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10653 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 55, refAt (1600+i.val)<10653 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1655) : refAt i<10653 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10653, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1655) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10653, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1655
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a780f180a9e0b2e02a782ac80a9e0b5e02a782f380a9e065a02a7866080a9e0e1602a7842380a9e106608ec8130c0e5c04c303930130c0e3c04c3038b0130c0f2404c30c810130c209404c303850130c0e2404c3038d0130c32ec04c303a70130c324404c303490130c25d404c30b230130c018404c3005f0130c015c04c306bf0130c0e9404c303870130c315404c309a30130c20bc04c30c9d0130c32a404c305e70130c32f404c30ceb0130c0ec404c301e70130c328404c30165026e4042e19ca010b81c28042e0712010b81c68042e0722010b81ca8042e07d2010b865d8042e1922010b84ba8042e1646010b807c8042e01ea010b80708042e0742010b81648042e1902010b835f8042e164e010b82058042e074a010b81cb8042e0726010b81c78042e0716010b81308042e0786010b80458042e021602a7839b80a9e078a02a7841c80a9e084202a784bc80a9e150602a7866780a9e118602a7842380a9e19b202a7813180a9e07d602a7841280a9e079602a7865b80a9e18b603b88131c12e404c704870131c034c07d9010b81cb8042e0726010b81c78042e0716010b86408042e19ca010b865d8042e070a010b81c48042e071a010b81c88042e04c2010b81e18042e190a010b80458042e072a010b81d38042e1922010b81a48042e12ea010b85918042e01f2010b807a8042e017a010b802f8042e00ae010b85938042e0816010b81d18042e070e010b862a8042e1346010b80858098e19ce026383098098e196e026381d88098e0796026381dc8098e02260263862d8098e1572026382338098e108e026385c28098e042e0263851a8098e042a0263813180a9e0bce02a7809680a9e15e20ba48131c044c04c703a70131c0d2404c703a30131c21dc04c703250131c0cfc04c705a30131c230404c70aaf0131c22fc04c7083d0131c05140dfd010b81cb8042e0726010b81c78042e0716010b86408042e19ca010b865d8042e070a010b81c48042e071a010b81c88042e04c2010b81e18042e190a010b80458042e074e010b86488042e0692010b84ba8042e1646010b80308042e00ae010b835f8042e074a010b81d18042e070e010b862a8042e1346010b84128042e0792010b830a8042e197e010b81d88042e0772010b80858098e0bce026384278098e04c602a7842380a9e147e02a783a180a9e026e0cd08131c209404c7000f0131c078c04c703850131c0e2404c7038d0131c0e4404c703950131c0fa404c705770131c0a9c04c703ad0131c1d2404c7054b06614003e12ea000f85918003e00ae000f84d18003e0b96000f85af8003e001e056c8085c3394021703850085c0e240217038d0085c0e44021709a30085c0e94021709750085c2c8c021700570085c018402170cbb0085c0984021703c30085c022c021703970085c0e4c0217038f0085c0e2c02170c810085c209402170cbf0085c0ee4021706150085c0ec40217005f0085c0e8c0217096f0085c0f2402170c910085c0e9c02170c550085c21dc0217010b0131c098c06b3030b01acc119c06b3035902a3c211c17090359819280d6610ee035981d180d66067a035981d380d660692035984ba80d6616460359805e80d66042e0359855780d66146a0359841e80d66042a0359845f83322061703250185c0e9c061703490185c1054061703a30185c06cc061708bf0185c33240617013306314098e070a026381c48098e071a026381c88098e072a026381538098e075a0263813180c2e0a960cc28153c022c054f09750153c2c8c054f00f90153c0384054f03a10153c0b24054f0b270153c102c054f02a70185c152c0617039f0185c151c199d02a781c280a9e071202a781c680a9e072202a781ca80a9e12ea02a7859180a9e01c202a7803080a9e00be02a782a780a9e198602a781cf8323a04c30ce50130c0e1404c303890130c0e3404c303910130c0e5404c303e90130c32ec04c30c910130c25d404c30b230130c038404c300650130c018404c3005f0130c015c04c303a10130c0b2404c3040b0130c320404c303970130c0e4c04c3038f0130c0e2c04c309a30130c20bc04c30ae90130c0f1404c304210130c25e404c302610153c07dc054f05c30153c288c054f00c90153c2ffc054f0a3b0153c281c054f03b90153c0a9c0617008d058040986070a026181c480986071a026181c88098612ea026185918098600c20261802b80986074a026181cb809860726026181c7809860716026184d180986104a026181e48098604c2030b81dc80c2e011a0cbe8130c0e4404c303950130c0fa404c303c50130c152c04c309750130c1cdc04c308390130c2c8c04c30bf70130c0e7404c3082f0130c03e404c300e10130c018404c303a10130c0b2404c306bf0130c2c9c04c3040b0130c1ff404c303a70130c0e8c04c301b30130c23c404c303eb0130c031c04c303b10130c324c04c30c9f0130c090404c30a050130c0984061708e70185c07340617074f0185c21e4061708ef0185c0ca40617035905154098607d2026181e280986074a0261813080c2e144a030b85c180c2e061606e68063c0244018f00c701ba42ba619020ae9841782ba619ca0ae981c282ba607120ae981c682ba607220ae981ca82ba619760ae981d382ba619220ae981a482ba612ea0ae9859182ba601c20ae9803082ba600be0ae9802b82ba607420ae9816482ba60d7e0ae981d182ba6072e0ae981c982ba6071e0ae981c582ba613460ae9804982ba619d20ae982e182ba6029e0ae9866582ba614760ae9819782ba6021e0ae981dc82ba6085a0ae9858082ba604420ae980f382ba60e4e0ae984c182ba608020ae9844b82ba6028e0ae9810f820a20b8701f702e1c0e940b8706e902e1c0f2c0b8705c30574428ee12ea0a3b8591828ee01f20a3b807a828ee00be0a3b835f828ee164e0a3b8205828ee074e0a3b81d2828ee07460a3b862a828ee13460a3b8089828ee18b60a3b855c828ee08ce0a3b851d8319219d30ce90676c32ec19db00930676c33b41901) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2a7813080a9e078602a7864280a9e0c2602a7865b80a9e079602a781dc80a9e029e02a7862d80a9e0ab202a7834180a9e197202a7840780a9e0bce02a7846580a9e106602a7819380a9e103602a78093832d204c303a30130c0d0404c303a70130c0d2404c306bf0130c105404c3082f0130c337c04c305c30130c332c04c303270130c0cbc0675000f865d8003e0126000f80858003e19ca000f81c28003e0712000f81c68003e0722000f86488003e12ea000f85918003e00c2000f802b8003e074a000f81d18003e1902000f81cb8003e0726000f81c78003e0716000f81c38003e1346000f84128003e0792000f865f8003e0772000f81308003e0786000f86428003e0c2a000f800780a9e0762) (ReplayFast.packedGroup 2 0x3e0216000f86728003e070a000f81c48003e071a000f81c88003e1976000f81d38003e1922000f81a48003e12ea000f85918003e00c2000f802f8003e00ae000f81d08003e0592000f81d18003e1902000f81cb8003e0726000f81c78003e0716000f81c38003e1346000f80498003e001e02a7867380a9e0762))))
def a0 : List (Nat × Nat) := [(7,0x1ac0aa81c40720380180080030810403c011), (99,0xb802000f20710360124060011), (133,0x1ac0aa81c407c03901c00c0040010403c011), (304,0x2fd1744aa81c409604a01f20e4067830015e09d01c00c0052011), (305,0x1d58e0617007202000f2071036014009e030), (389,0x3880ff07e839019a0c905782a413a099), (737,0x17e8ba25540e204b02500ee067830015e0ac01c00c0052011), (1309,0x1abc3880f8072038019e0cd06002bc15a09d0400104052011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22f0054c3154015309f30054c2d040fd9000f865d8003e1922000f84ba8003e1646000f80328003e00c2000f802f8003e00ba000f802b8003e0742000f81648003e0816000f83fe8003e074a000f86408003e072e000f81c98003e071e000f81c58003e1346000f86728003e070a000f81c48003e071a000f81c88003e072a000f814a8003e001e00a980548056e02b6024181308090607860241804580906002e024182a6809060902024182a98090607fe0241855a80906004a0241815280906042e024184f58090606fa0241842380906045604de80adc02a402b70ce500adc0e1402b7038900adc0e3402b7039700adc268c02b7039300adc0e3c02b7038b00adc320402b7097500adc0e8402b702c900adc2c8c02b7005700adc017c02b70cbb00adc003c02b70c8300adc0ec402b7039100adc324402b700f900adc03d402b7006100adc017402b7040b00adc0e9c02b703a500adc0e8c02b7082500adc0f2402b7059700adc0a9c02b703c300adc022c02b70c8500adc175c02b7001700adc155c02b70caf00adc092c02b7055300adc0ffc02b7088700adc107402b705d3060b402a6001e00a98672802a6070a00a981c4802a6071a00a981c8802a6072a00a981f4802a6052a00a9865d802a612ea00a98591802a6017a00a9802e802a6134600a980548056e199a015b81d68056e0a96015b81e28056e0126015b80ad8090607860241860380906117206aa80adc320402b70ce500adc0e1402b7038900adc0e3402b7039100adc0e5402b703e900adc15dc02b70cbb00adc003c02b700a900adc333402b709a300adc25d402b70b2300adc017402b700bd00adc03e402b703ad00adc152c02b703c500adc024c02b70cc700adc1d2402b7084700adc015c02b70ae700adc0ee402b70c9100adc018402b7005f00adc0e8402b702c900adc0e5c02b7039300adc0e3c02b7038b00adc28ec0b8500a98007802a619ca00a981c2802a6071200a981c6802a6072200a981ca802a607d200a9814a802a6197600a98648802a612ea00a98591802a601ea00a98030802a600ae00a98640802a60d7e00a98593802a6074a00a981d0802a6072e00a981c9802a6071e00a981c5802a6134600a98412802a6021600a981dc802a60152015b81e18056e0116015b86428056e195e015b86338056e0e6e015b81e28056e19b6015b84f58056e1072015b81248056e108e015b866b8336201530ce50054c0e14015303890054c0e34015303910054c268c015303a50054c25d401530b230054c015c015300610054c32ec015303970054c0e4c0153038f0054c0e2c01530c810054c20940153010b0054c0ee40153005f0054c0e8c0153096f0054c0f24015303a10054c0b240153000f0054c320c015303b10054c07c4015303950054c0fa4015303a70054c3244015303490054c03e40153005d0054c2c9c0153040b0054c2874015300a900adc1cdc02b703c500adc20e402b7042100adc152c02b7097900adc335402b70bf700adc230c02b7039d00adc073402b700ad00adc1c9402b7070706164042e011a0cbe8056c0e9c015b01cd0056c1cdc015b08390056c0fa4015b03c50056c20bc015b07fd0056c324c015b01b30056c1184015b08f10056c1f9c015b06e70056c0fac015b01e50056c0ae4092500a98640802a6105e00a984ba802a6164600a9802f802a600c200a98672802a6074600a981cb802a6072600a981c7802a6071600a98412802a612de00a980fe802a611a200a981e4802a6070a00a981c4802a6071a00a984d1802a6074200a98164802a600ae00a9865d802a6001e00a98641802a6076200a981c8802a6072a00a9835f802a6074e00a9862a802a6012600a9864c802a618ce00a981dc802a6042e00a980d0802a6015200ad8668802b6170a00ad80e3802b6177200ad8233802b6105200ad80ad81d72015300ad0054c02a4021700a70085c085c0217082f0085c1324021703a30085c0cf4021703e90085c15dc021702950085c0e84021702c90085c25d402170b230085c2c9c021708170085c1ff4021709a30085c3314021707490085c17c4021705110085c237c021706ad0085c21ac0217021d0085c07cc021701150085c1c1c08b9000f86728003e070a000f81c48003e071a000f81c88003e072a000f81f48003e1976000f86488003e12ea000f85918003e01c2000f80308003e00be000f802b8003e0742000f81648003e1902000f81cb8003e0726000f81c78003e0716000f84d18003e0216000f8007809060e6e024181e2809061072024182a5809060482025d8130809760786025d8045809760c26025d865b809760796025d81dc8097618b6025d81ce809760c6a025d806a8097607e2025d82d880976061e025d806281f2a0483000f0120c042c04830ce50120c0e14048303890120c0e34048303910120c32ec04830c910120c25d404830b230120c0184048300570120c0e9404830c810120c0e5c048303930120c0e3c0483038b0120c268c048308250120c0f240483025d0120c0f0c0483008b0120c3214048306150120c32fc048303b10120c0ee4048305970120c156404830241019fc3304067f0c61019fc20cc067f0847026f4097619ca025d81cb809760726025d81c7809760716025d81e4809761902025d841280976070a025d81c480976071a025d81c880976072a025d81f480976001e025d81e2809760842025d839b809761072025d8085809761976025d81d3809761922025d81a48097612ea025d85918097601c2025d80308097600be025d802c8097600ae025d81d0809760592025d835f809760816025d83fe809760746025d81c38097618aa025d84d180976105e025d864e809761952025d866f809760bce025d81538097604ba033f804880cfe082e033f831980cfe000e033f80f380cfe1812033f852180cfe09ba033f815080cfe0b42033f80aa80cfe0c22033f846180cfe103a033f81088208a054f03a70153c0d24054f03a50153c3284054f01310153c0594194d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3950054c0e440153038d0054c0e24015305290054c042c0153052b0054c02a4048305250120c022c048306150120c147c0483015b0120c305c048308870120c09040493061301404090606de02418497823ba02b7022f00adc0e9c02b70c5500adc27cc02b707ed00adc211c02b701cd03f2402a6001e00a98522802a607d200a984d1802a6074a00a984ba802a6164600a9802b802a600c200a9865d802a612f600a981ca802a6072200a981c6802a6071200a98294802a6021600a98295802a6070a00a9807e802a6020600a98648802a600b200a981d0802a6059200a98640802a60d7e00a9820a802a6074e00a981d1802a60152015b86718056e182e015b866f8056e0d0e015b86698317a0153) (ReplayFast.packedGroup 2 0xa980fe802a6104a00a983fc802a613ea00a981c6802a6072a03908007c3244001f09750007c2c8c001f00610007c015c001f03a70007c0e94001f03a30007c3204001f09a30007c32ec001f000f0054c08bc0153093b0054c29140153097b0054c040c015300fd0054c0fa40153))))
def a1 : List (Nat × Nat) := [(7,0x35815503880e40700300082011), (84,0x2fd15543880f005781c0058028), (86,0x1abc38817809603fc1fa0e4070033c19a0c906002bc13c09d04802000f2071035018006002d), (133,0xaa812c08801c409a03b01800b4040011), (173,0x3880f8072038019a0af04e82040e2041), (339,0x3880f9072033c1920c005782a413a011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bd8483806f613fa01bd82f2806f60a5a01bd83e2806f6042601bd8394806f602ce01bd80b2806f6130a01bd8226806f60dda08c880d0c0684037b06d300dec2164037b045300dec06f41575025d82648097600c2025d835f809760ffa025d81d3809760746025d83438097618be025d85708097613fe025d84268147a013708db004dc282c01370a1f004dc20bc01370975004dc2c8c013700bd004dc019401370061004dc0e84013702c9004dc1afc0137040b004dc205c013707fd004dc07f401370ab3004dc268c01370093004dc316401370241004dc0e5401370391004dc0e34013707f9004dc23cc01370703004dc1cbc01370383004dc2e04013706ad004dc1a040137052b004dc0ac4013704e3004dc28b4013700cf004dc15e4013703d9004dc0eb4013704a3004dc126c0137009b012ec027c04bb051f012ec324c0d1d024184d1809060816024184ba8090616460241803280906017a024180498090618b2024185058090610720241807c8090601c2024180318090600ba0241802c8090607420241816480906164e024183fe80906074e024181d28090607460241862a8090615660241844d8090618ba024185178090605560241815480906055a024182a88090611d6024184748090617da024181bc80906199e0241831680906042e024181cf80906038e0cd0808dc003c02370a75008dc324402370975008dc2c8c023700f5008dc2c9c0237040b008dc1ff402370397008dc0e4c0237038f008dc0e2c02370387008dc3154023706d5008dc1cec02370741008dc046c04830241012ec07dc04bb024b012ec0e1404bb0389012ec0e3404bb0391012ec0e5404bb03c3012ec29c404bb0c0f012ec2af404bb0bf1012ec1a5c04bb0713012ec177c04bb0c5b012ec2bb40795024b84ba8092e1646024b805e8092e00ca024b802f8092e00b2024b81d08092e0592024b82058092e0ffa024b862a8092e1346024b84fa8092e072a024b82928092e0722024b80448092e071a024b862c8092e0712024b85198092e157e024b814e8092e10ee0aa88120c003c04830c550120c1cec048306d50120c29d4048303a70120c3244048303490120c25d404830b230120c03e4048300f50120c02f40483005d0120c2c9c0483040b0120c1ff4048303a50120c0e8404830c810120c0e5c048303930120c0e3c0483038b0120c0e1c048309a30120c02a4048308f30120c1c0c048303830120c17cc0483021f0120c0e14048303890120c0e34048303910120c0e54048303c30120c0fa404830a710120c303c04830abd0120c2fc40483057b0120c1a5c048307130120c177c048301b30120c21dc048303250120c32b4048308bf0120c33240483067d0120c07bc0483001703344087e11e6021f84ba8087e1646021f805e8087e00ca021f81d08087e0592021f82058087e102e021f83fe8087e18aa021f84d18087e143e021f846d8087e13ea021f83978087e0a4a021f80448087e18b2021f8356828c20237000f008dc29d402370c55008dc1d040237073b008dc0e9c02370c91008dc0d2402370975008dc2c8c023700f9008dc02f402370065008dc01840237005f008dc3204023706bf008dc2c9c0237040b008dc1ff4023703a5008dc0e8c023703a1008dc0e5c02370a1d008dc20bc02370241008dc07dc02370ab7008dc1d9c0237072b008dc092c023701fb008dc029c023702b7008dc115c02370385008dc201402370389008dc0c4402370327008dc0e3402370391008dc0ec402370395008dc0fa402370a71008dc3254023703bd008dc102402370297008dc0efc0237021f008dc00d402370a09008dc051c023701c7008dc1cb402370a17008dc07bc02370cd1008dc046c04bb0c93012ec04440fd5024b84ba8092e0742024b85938092e1646024b802f8092e001e024b853a8092e18aa024b83a08092e0482024b83958092e0ece024b855b8092e03ee024b839d8092e0daa024b86488092e00b2024b86408092e0d7e024b81d38092e0746024b81cb8092e0726024b81c78092e0716024b812580976070a025d81e5809760712025d80a780976071a025d81c880976072a025d81f48097614e2025d851d80976077a025d814b8097615ca025d81df809760e7e025d80a38218204970a750125c3154049707410125c1afc049704150125c0e9c049703a30125c27d4049709450125c0e54049703910125c0e34049703890125c14a404970abf0125c332c049703250125c33840497032f0125c043c049701070125c117c0497035d0125c286c04970a1902654090619020241841780906001e0241853a8090618aa024183a0809060e760241836a80906074e02418648809060692024184ba8090616460241807c80906017a0241859380906072e024181c980906071e024181c580906070e024180548090611e602418381809060706024182f9809060fe20241805380906070a024181c480906071a024181c880906072a024181f48090614e20241864a809060af6024181208092e0cfa024b864b8092e15ca024b860d8092e192607128120c1afc048303a70120c07f40483012d0120c32940d4d00a784798029e0e0600a781c18029e12ea00a785918029e017a00a780318029e00c200a7802e8029e00b200a781d08029e059200a783fe8029e18aa00a784d18029e143e00a785058029e11b600a783408029e107200a783978029e05e600a781588029e056600a7817a8029e05ee00a781db8029e083600a782048029e0d2e00a781208029e0ef200a781258029e0d1e00a786498029e128a00a783b28029e011e00a78053828ca049703a10125c1924049706eb029640926173e0249859d814b204830c550120c25d4048308f30120c287c048308db0120c1cbc048307fd0120c2c8c048300610120c1c0c048303830120c1a04048302b30120c106c048306970120c1324048300590120c1afc04830b270120c0e9c048303a30120c0e84048309a30120c1a1c04830c5f0120c2b8404830ae30120c21341289) (ReplayFast.packedGroup 3 0x25d8032809760816025d84d1809760566025d862b83012037b082f00dec0d24037b012d00dec0464037b084d00dec245c037b01e505784026e105e009b81d38026e0692009b84ba8026e1646009b80328026e00c6009b80308026e00ba009b81d08026e0592009b835f8026e164e009b82058026e0ffa009b81d28026e0746009b84d18026e143e009b846d8026e013601bd8492806f6122201bd8348806f6072a01bd83fb806f6028201bd8387806f611e601bd8381806f60e5e01bd81c1806f6170201bd8340806f604e601bd8158806f6056601bd82ec806f609c601bd824b806f6078a01bd8110806f6019e01bd80f2806f60e3201bd80d9806f604ba01bd80f8806f60ef201bd80d0806f604de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3930130c0e3c04c3038b0130c0e1c04c3067f0130c0e1404c303890130c0e3404c303910130c0e5404c303830130c20bc04c304c90130c2c8c04c300610130c017404c303a10130c0b2404c306bf0130c1ff404c303a70130c0e8c04c30c550130c268c04c30a010130c0ec404c30c930130c06f404c303c10130c19f404c306eb053740976017a) (ReplayFast.packedGroup 0 0x4c3))))
def a2 : List (Nat × Nat) := [(77,0x1740aaa1c407c03901c00cf06002bc13a0800388104050011), (83,0xba05550e203b819e0af04e82000f2070030810405a011), (141,0xd601c407c03901c00c004001c0082011), (208,0x3f41dc0ec072037019e0cd06482dc15208c), (222,0x96039019e0cd06482f81760b705782a413e09d02700f006002d), (271,0xba05550e20338100070030810405a011), (288,0x1abcba05550e203e01dc0e4070030017c0800388184082011), (292,0x6ec0bf05e00fe0790308158076037), (293,0x5d02aa871019c0c005402741000790380184082011), (302,0x35787102820800308140082023), (304,0x6882e895fc3880f8072038019e0cd06002bc15209d04001e40e206102080c005a022)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x650068c018401a303a10068c0b2401a3040b0068c205c01a307fd0068c0e9401a30ab30068c268c01a30a1f0068c282c01a308db0068c316401a300ad0068c0e4401a3038d0068c1fe401a308f30068c1cbc01a307030068c317401a305c10068c2e0401a306ad0068c0e0c01a305250068c1a0401a302f30068c0ac401a302f50068c138c01a30a2d0068c033c01a305790068c246c01a303ad0068c128c01a30a350068c126c01a300ab0068c027c18bd00ad84d1802b6081600ad8591802b600ca00ad805e802b618b200ad802c802b6074200ad8164802b60ffa00ad81d2802b6156600ad81ca802b6078600ad862e802b6145e00ad85f0823a20137011b004dc003c01370c91004dc25d401370b23004dc03e4013700f5004dc038401370065004dc018401370c81004dc1afc01370b27004dc102c013707fd004dc0e9c013703a5004dc0e8401370397004dc20bc0137009b0056c07dc015b00ad0068c031401a303850068c0e2401a3038d0068c0e4401a303950068c0fa401a307370068c0f1401a308390068c108401a309790068c29dc01a30ab70068c032401a30bff0068c179401a303b10068c225401a30b830068c281c01a30c930068c1a2401a301ef0068c285c01a30cd90068c07340dc500c584ba80316164600c584888031614ee0a288056c026c015b0c810056c20bc015b011b0056c003c015b0c910056c25d4015b0b230056c0184015b005f0056c0e84015b02c90056c1ff4015b03a50056c0e5c015b03930056c0e3c015b038b0056c0e1c015b00930056c02b4018b08f30062c1b84018b02b70062c2e34018b07030062c16cc018b05c10062c0e0c018b00c50068c0e1401a303890068c0e3401a303910068c0ec401a303950068c0ee401a3025d0068c225c01a30c930068c19fc01a30b6f0068c0014078100c584178031612ea00c585918031600be00c5835f80316081600c583fe80316048200c58340803160a5600c5815880316167e00c5813880316192600c5830d81a3a015b009b0056c3204015b082f0056c046c015b000f0056c29d4015b03a70056c3244015b03490056c25d4015b0b230056c0384015b06bf0056c0e8c015b03970056c0e4c015b038f0056c0e2c015b00ad0062c0e14018b03cb0062c0e24018b014f0062c332c018b038d0062c0cbc018b010f0062c0e44018b042d0062c0e54018b02210062c0fa4018b0a3b0062c1d84018b07270062c260c018b03b90062c0eb4018b021d0062c032c018b00c50068c189c01a307ab0068c0ec401a303bd0068c1d2401a302970068c0efc01a301470068c05fc01a301c7022d402b6012600ad80fb802b6105e00ad8264802b614ea00ad81d3802b6069200ad84ba802b6164600ad807a802b601c200ad805e802b600ca00ad802f802b600b200ad81d0802b6059200ad835f802b6081600ad820a802b6074600ad80fe802b6143a00ad84d1802b6144200ad850f802b6141600ad846d802b6048200ad862c802b6072a00ad81c8802b6071a00ad81c4802b60a5200ad80a7802b6199600ad8197802b6021e00ad8216802b6044200ad83b0802b60e4e00ad810e802b6019600ad828f802b6015a00d182958034601a201078083809860d1e026184ad8098616a6026182f7809860b0e0261821180f7a020f0ccb0083c043c020f032f0083c0c9c020f0ce10083c041c04c302250130c117c04c307710130c0d7404c309230130c2864143500d181ca80346072200d181c680346071200d181d0803460d0e00d183888034610ee00d180fa825da015b03a30056c316c015b083b0056c2f44015b01470056c05fc015b01c7022d4026e0236009b80078026e1922009b84ba8026e1646009b80708026e00c2009b81d28026e1902009b81cb8026e0726009b81c78026e0716009b804d802b6070a00ad8412802b6079200ad81c4802b6071a00ad81c8802b6072a00ad81f4802b604c200ad839b802b6078a00ad841c802b6084200ad84bc802b6015a00d181dc80346011a00d185bb8034601a2028181f680dd2015b000f0056c25d4015b03910056c0e54015b03e90056c0f14015b0b230056c1cdc015b08390056c2fdc015b07190056c3204015b082f0056c1324015b0c910056c03e4015b00e10056c0194015b00610056c0174015b03a10056c0b24015b06bf0056c2c9c015b040b0056c1ff4015b03a70056c0e94015b03a30056c0e5c015b0a1d0056c268c015b01b30056c23c4015b03eb0056c031c015b03b10056c324c015b01bd0056c1794015b06930056c2814015b0cd50056c009c015b06890056c2904015902618640809861922026180078098602360261804d80986070a026181c480986071a026181c880986072e026181c980986071e026181c58098607920261841280986105e026184ba809861646026180308098600ae0261835f809861346026180498098604c2028181dc80a0600220281836680a0601a2028180f380a060886028180fc8137204c309750130c2c8c04c30c810130c324404c3000f0130c046c04c3009b0130c0e1404c303890130c0e3404c303910130c0e5404c300930130c097404c303970130c0e4c04c3038f0130c0e2c04c308250130c23cc04c307030130c0e0c04c303a30130c0f2404c3033d0130c050404c3082f0130c29d404c308150130c0e9c04c303490130c03e404c300bd0130c018404c3005d0130c016404c306bf0130c105404c303a50130c0e1c04c309a30130c0984050303ad0140c152c05030281015cc19f405730cc7015cc1d240573029d015cc242c05730325015cc324c057303b1015cc326c057303af015cc06cc057301cd015cc22fc05730cc9015cc04cc05730165015cc218c0573075d015cc0cb4057305f5015cc2324057303f9043c40a760a96029d81d080a760dd6029d84b080a76101a049c8140c0eb40503054b0140c1324050306bf0140c1ff4050303a70140c0e8c050303a10140c0e4c0503038f0140c0e2c050303870140c21dc050301bd0140c328c1255) (ReplayFast.packedGroup 3 0x2718130809c6125a0271843b809c6078202718651809c6026e0271864c809c6109e03b8809bc211c026f06bf009bc0e9c026f03a3009bc28fc026f0cd1009bc04dc0e8502618055809860d560c068120c25d4048309a30120c209404830b230120c015c048300930120c155c048303850120c0e240483038d0120c0e44048303950120c0974048308f30120c02f4048303a10120c0b24048303870120c315404830a010120c041c04830a6f0120c027c0f050107833f8041e0706010784ba8041e16460107802e8041e00ae010781d08041e1346010781e08041e10ee0107833e8041e002e010780558041e090a010782a98041e0f12010781e98127a01a300930068c25d401a30b230068c02f401a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x241802c8090600ae024181d0809061902024180fe80906072e024181c980906071e024181c580906070e0241862a8090613460241806880906070a02418412809060792024181c48090611e6024181c6809060e06024181c8809060706024181ca8090607860241812e809060cfe02418120809c6075a027182a5809c61986027183a4809c6108e) (ReplayFast.packedGroup 1 0x906023602418049809060136024180078090614ea024181d3809061922024181a48090612ea0241859180906017a024180308090600ba))))
def a3 : List (Nat × Nat) := [(77,0xd601c407c03901c00cf0600200082011), (86,0x3581a1cba05550e203381800800308140082030), (98,0x1740aaa1c407c03801000710300104052011), (104,0x1ac0ba05550e203e019c0c004e82000e206102080b8050011), (131,0x1748afe1c404e81840a004f024010405002200c004802200a), (155,0xe203fc1f00f007203801800bc05782a414209f), (288,0x1ac03880f807203801800800308104050011), (304,0x3811abc38816008f02000c2050027808003e011), (334,0x76a357969c38816008f0460100061028008003e019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5e805ac003c016b009b005ac3154016b073b005ac046c016b01f7005ac1b54016b0a75005ac0e9c016b0c91005ac0d24016b0975005ac2c8c016b00bd005ac0174016b03a1005ac0b24016b0c81005ac1afc016b0817005ac1ff4016b0415005ac0e94016b03a3005ac0e5c016b0393005ac0e3c016b038b005ac0e1c016b0a1d005ac268c016b082f005ac337c016b00b5011bc0e14046f0389011bc0e34046f0391011bc0e54046f021f011bc1c4c046f0877011bc0c94046f0ce1011bc2b04046f073f011bc1ba4046f0457011bc1344046f0315011bc023c046f06ad011bc2374046f0bb5011bc0ddc046f01e7011bc0854046f0403011bc059408e5008f8047808de16620237864980ec2043f0c55010fc1b54043f0975010fc2c8c043f0059010fc0e84043f0cb10310402d6190200b58648802d6023600b5866f802d6043e00b580fb802d612ea00b58591802d6017a00b58032802d6081600b583fe802d618aa00b584d1802d6016a0237862c828ca043f0975010fc2c8c043f0059010fc1afc043f0415010fc0e9c043f03a3010fc3154043f09a3010fc23cc043f0239010fc2d4c043f0ce1011b402d618aa00b584fa802d6072a00b581c8802d6071a00b581c4802d6190200b58417802d6099200b581d3802d6192200b581a4802d612ea00b58591802d600be00b5802e802d600b200b581cb802d6072600b581c7802d6071600b581c3802d6011e00b58598802d6128a00b58649802d60ab200b58650802d60e2600b585e4802d6109a00b580f7802d6016a021f81f781a1a02370c55008dc1b5402370a75008dc324402370975008dc2c8c023700bd008dc017402370059008dc0e8402370c81008dc0e5c02370393008dc0e3c0237038b008dc0e1c023709a3008dc02a4023708f3008dc1c0c02370383008dc17cc0237011b010fc0e14043f0389010fc0e34043f0391010fc0e54043f021f0120c0f0c048300890120c09840483073f0120c21dc048307130120c328c0483063b0120c32cc0483088702ef4087e1902021f86488087e18aa021f81cb8087e0726021f81c78087e0716021f80548087e11e6021f83818087e0706021f82f98087e0236021f81c28087e0712021f81c68087e0daa021f81d38087e0692021f84ba8087e1646021f805e8087e00b2021f81d08087e070e021f84d18087e054e021f866f8087e1946021f866e81c4a023708f3008dc25d402370b23008dc02f402370065008dc0e84023702c9008dc102c02370817008dc1ff402370c55008dc268c02370a1f008dc236c0237021f008dc1cbc023702a7008dc25140237008f008dc3164023706ad05184026e001e009b84ba8026e0816009b83fe8026e0236009b804d8090604820273813980a060d220281806280a06070a028181c480a06071a028181c880a06072a028181e180a0607d20281839b80a060116028181e280a0610720281821080a0612f2028183b380a0607e2061c8139c090404e7009b0139c046c04e7000f0139c324404e709750139c2c8c04e700e10139c320404e707f70139c1c3c04e702730140c0e14050303890140c0e34050303910140c0e54050303c30140c0fa4050307370140c022c050303c50140c20e4050304210140c25e405030a830140c0fac04c5027383fb809ce0e1e02738479809ce0e06027381c1809ce12ea02738591809ce01f202738030809ce00ba0273802c809ce074202738164809ce164e02738205809ce0ffa027381d3809ce074a027381d1809ce13460273850f809ce11b602738492809ce122202738340809ce0e5e027381ca809ce0a4a027382ec809ce09c6027385c0809ce078a02738067809ce04e60281838c80a06050202b9840480ae6155602b982eb80ae60a5a02b9834480ae60c9202b984fe80ae60bca02b981858147a050309110140c0e9c050303490140c102c050307fd0140c0e94050303a10140c3154050306870140c317c0503084f0140c2fac05030cab0140c04dc0d110241804d80906023602418007809061922024184ba8090616460241805e8090600ca0241802e8090600ae024181d080906059202418205809060ffa024184d18090601260241812080a06050202b981ca80ae60a4a02b981c880ae60a9a02b981c680ae6071202b981c280ae6144202b9850f80ae6141602b9862c80ae60572030f81d680c3e106e030f818780cfe18be033f85f180cfe1556033f805580cfe0d56057c8187c25d4061f0b230187c017c061f00590187c268c061f0b530187c1464061f07030187c2034070502b984ba80ae6164602b9802f80ae600ba02b9859380ae6081602b9853b80ae611c202b983018317a050300930140c29d4050303a70140c3244050303490140c25d405030b230140c0384050300bd0140c01940503005f0140c0174050300590140c015c050303a10140c0b240503040b0140c0e8c05030c810140c0e5c050303930140c0e3c0503038b0140c0e1c050309a30140c09740503067f0140c09c4050303850140c0e240503038d0140c0e44050303c30140c1534050300030140c0eb4050302990140c152c050308f50140c154405030cc30140c0984050307030140c1d2405030a530140c21dc0503012d0140c0f040503081f0140c1934050306bb0140c0014050306210140c20a4050300150140c14cc050308210140c086c07c5000384ba8000e16460003802b8000e1346000380498000e0a9a0003812e8000e01ea000380708000e00c20003802f8000e0742000381648000e164e000382058000e0ffa000381d28000e0746000383b38000e0192000384be8000e0e56000383b08000e0c3a0003846f8000e09c20003800180a0601a60281851380a061802028181f080a0616860281860780a0617de04b28138c024c04e309750138c2c8c04e300e10138c02f404e300650138c017c04e303a10138c0b2404e30b270138c102c04e307fd0138c0e9404e303a30138c268c04e30a210138c287c04e30a0b0138c236c04e30c590138c289c145d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb58293802d611e600b58397802d6054e00b5866e802d60d5a00b5828f802d60d1e00b5835c802d6000e00b5804e802d6084600b58280802d607b604b08044c026c0113000f0044c29d401130c910044c25d401130b230044c02f40113005d0044c0e5c011303930044c0e3c0113038b0044c0e1c01130c550044c268c011306d50044c1cec0113011b0044c02d4011302370044c0e14011303890044c0e34011303910044c0e54011303c30044c087c01130089011cc1c4c04730261011cc21dc0e7d023784ba808de16460237805e808de00ca0237802c808de074202378164808de0816023783fe808de18aa023784d1808de13ea02378292808de01120237862c808de1466023785f0808de16a6) (ReplayFast.packedGroup 2 0x2d619be00b58264802d6045200b581d3802d6069200b584ba802d6164600b5805e802d600ca00b5802c802d600ae00b581d0802d6059200b58205802d6102e00b583fe802d6074a00b580fe802d6134600b5850f802d6141600b5846d802d618b200b58517802d6072a00b581c8802d6071a00b581c4802d60ff2))))
def a4 : List (Nat × Nat) := [(1,0x1abc3880c004001e40e20610278104052011), (68,0x6b00e203901c00c004001c0082011), (71,0x34419743880f9077033c15e09d04c81840a2011), (77,0x6b00e203e01c80e00600200082011), (90,0x1740aaa1c407c839019e0c005782741000610280104050011), (271,0x39f9abc3880f906002000e006102080a4032011), (283,0x2e815543880ce06002741000700308104052011), (312,0xd5e5d02aa87101000710308104052011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9384798024e0e06009381c18024e105e009381a48024e054e0093866e8024e0bca009380208024e0c66009380038024e03ce0093826e8024e02aa009384148024e103a009384328024e0386009383d88024e03d600938108811aa008303b10020c09bc0083038d0020c1a040083038901c2400560452001586488005612ea001585918005601f2001580308005600be0015802e8005600b20015802b800560742001581648005619020015835f800560816001583fe80056074e001581d2800560746001581cb800560726001581c7800560716001581c38005618aa0015850e8005613460015804980056016a001580568005603ee0015804b80056070a001581c480056071a001581c880056072a001581e18005604ba001582a6800560156001583818005607060015804c800560f1a00158326800560a320015835d80056000a001582da8005603ce0015800b80056002a00418108801060a66004181d8801060cfa004181ea80106025a004180838010603f60041815b8010609fa0041822b801060b82004180fa80106008201c5851e8071606f601c5827680716108e039e8083c0e84020f02c90083c2c8c020f005f0083c14cc020f03850083c0e24020f038d0083c0e44020f03950083c03d4020f00e10083c102c020f07fd0083c2acc020f03cb0083c1284020f06e30083c1bcc020f022b0083c1fec020f0a3d0083c17dc073900ab8049802ae01c200ab8032802ae00c600ab8154802ae055a00ab816e802ae0aa200ab8475802ae17da00ab841c802ae07ea00ab81f8802ae104e0486804cc0e4c0133038f004cc0e2c01330387004cc19fc013303a3004cc0d0401330383004cc0f0401330877004cc0c940133067d004cc005c01330619004cc180c01330485004cc0ec4013301eb004cc078c013301a9021f4025e0126009784ba8025e16460097805e8025e00ca0097802f8025e00b2009781d08025e0592009782058025e1346009785108025e143e009785058025e11b6009781388025e18b2009782928025e0156009785a98025e0a32009780028025e01320097804b8041e0b0e03de8055c25d401570b230055c02f40157005d0055c015c015703a10055c0b240157040b0055c1ff4015709a30055c317c01570be30055c2aac015706190055c02ac020f06ab0083c1274020f03dd0254402b6016a00ad8049802b6192200ad84ba802b6164600ad805e802b600ba00ad802c802b600ae00ad81d0802b6059200ad8205802b6190200ad80fe802b6072e00ad81c9802b6071e00ad81c5802b6070e00ad84d1802b6015a010781c28041e104a010781e48041e0712010784798041e071a010783818041e0722010781c18041e072a010781e18041e04ba0107808380716044601c581d880716038a0239833e808e6003a06028111c130c044706b90111c15c4044702170111c1d6c044701e70111c211c11d901c581c280716071201c581c680716072201c581cb80716072601c581c780716071601c581e480716190201c5841280716192201c584ba80716164601c580308071600ae01c581d080716059201c584d180716023601c581dc80716193201c5811182f6a02370559008dc330402370847008dc318402370833026f4041e0cfe010784ba8041e1346010785918041e00ae010780498041e0aae010781c18041e11e60107807a8041e017a010780308041e00ba010782058041e074e010781d28041e1566010781e08041e020e011b843b8046e0aaa011b833e8046e002e011b84048046e0156011b82a98046e0fd2011b83348046e146a011b83558046e07ae011b82e98128a015b00930056c25d4015b0b230056c02f4015b00650056c0184015b03a10056c0b24015b040b0056c205c015b07fd0056c2acc015b09a30056c287c015b0a0b0056c236c015b0c590056c02b402370391008dc0e34023707f9008dc23cc0237072f008dc1c0c02370b81008dc1ab402370383008dc1a04023702b1008dc1764023704e3008dc28b4023700cf008dc1a34023703d9008dc0e74023704a3008dc221c02370a35008dc227c073d00b58049802d6074600b581a0802d6192200b584ba802d6164600b58030802d600be00b581d0802d6059200b58640802d60d7e00b583fe802d6082a00b581d3802d6072e00b581c9802d6071e00b581c5802d6070e00b5862a802d6143a00b584d1802d6105e00b5866f802d6016a011b80fb8046e023601c581c280716071201c581c680716072201c581ca8071604ba01c5833f80716047201c5812080716079601c5822b8071611e601c5837080716171a01c58402807160e0601c581dc80716076201c581e0807160ab201c5859680716103201c580e2820aa048303490120c332c048303270120c0cbc0675023981c2808e60712023981c6808e6072202398417808e60d7e023983fe808e6082a023981d3808e60746023981cb808e60726023981c7808e6071602398670808e6079602398370808e6171a023981dc808e6192603b0808dc07dc02370093008dc25d402370b23008dc02f402370065008dc01840237005f008dc0164023703a1008dc0b240237040b008dc2874023709a3008dc288402370a1f008dc282c023708db008dc09c402370c59008dc0e5402370391008dc0e3402370389008dc046c0473068f011cc256c04730b53011cc161c047305bb011cc108c07bd011b81ca8046e0722011b81c68046e0712011b84178046e0d7e011b83fe8046e082a011b81d38046e0746011b86708046e0a52011b83708046e171a011b82958046e1926051e805ac3204016b0cdf005ac0e9c016b0c91005ac0d24016b0975005ac2c8c016b0059005ac0e84016b0397005ac0e4c016b038f005ac0e2c016b0387005ac268c016b00b5008dc0e1402370825008dc0f2402370ca9008dc0e24023708f3008dc0a9c02370cdd008dc0e3402370703008dc0ec402370391008dc0e0c02370395008dc09740237067f008dc19f4023703c1008dc007402370007008dc027408d5) (ReplayFast.packedGroup 3 0xaf1004cc0d7c10550097813b8025e0786009783408025e0722009781c28025e071a03888049c003c0127009b0049c0224012700150049c0e8c012703410049c0e9c01270c910049c0d24012709750049c2c8c0127005f0049c0164012700570049c0e84012702c90049c3204012706bf0049c102c012707fd0049c1054012703a50049c0e5c01270c550049c2874012709a30049c20bc01270cdf0049c09040127070f0049c23cc012707030049c0e0c01270093004bc1a44012f0457004bc0adc012f0b8d004bc2014012f0041004bc3284012f0165004bc1114012f01f5004bc057c012f061b004bc2ca40bc9009381d18024e074e0093820a8024e0d7e009381a08024e19be009381208024e0e1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x383004cc0e9c01330349004cc1ff4013303a5004cc0e8c013308db004cc1a040133072f004cc0bcc013302b3004cc0bd4013302f7004cc138c01330b81004cc0fdc01330497004cc0884013300cf004cc079401330719004cc0dbc013301b3004cc16dc0133044d004cc20a40133081d004cc219401330167004cc073c013301c3004cc1ec40133) (ReplayFast.packedGroup 0 0x13308f3004cc1c0c0133))))
def a5 : List (Nat × Nat) := [(10,0x1ac0aaa1c407c83901800800388184082011), (32,0xd105a707003200c0048), (73,0x6b00e203901c00cf0600200082011), (75,0xd605a707003380c004e), (76,0x2e8155438812c07c83901c00be05482740e206001800b402200a), (141,0x7101f20e406683241800af054827c13a011), (288,0x3d01c80cf05f02ec1700b705902bc15a09d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20b0009c0e8c0027033d0009c20bc002709a30009c3154002709750009c102c00270b230009c016c0027005d0009c015c002700590009c0e84002702c90009c30fc002703850009c0e240027038d0009c0e44002703950009c1f1c00270a7b0009c0fa4002705770009c0a54002706d50009c21c4002703a70009c0d24002700f90009c03d4002700610009c1afc00270b270009c1ff4002704150009c0e94002700290009c260400270013001ac245c006b0115001ac1c04006b0707001ac077c006b0327001ac0cb4006b0ab5001ac0cec006b045d001ac0894006b021d001ac12ec006b0953001ac177c006b04cb001ac2df40a210029862a800a6035e00298014800d618de00358644800d60222003580bc81b6a005301af0014c0e8c0053033d0014c20bc005304c90014c268c00530c550014c1f1c00530a7b0014c0fa4005305770014c0a54005306d50014c0e9c005303490014c1054005303a10014c17a4005307310014c1df4005305170014c144c005305110014c1da40053083f0014c21f40053090f0014c0844005307350014c2554005303270014c0cb4005301d7019d40056105e001584d18005618aa001584ba800560816001585918005600b60015802e8005600ae0015802c8005607420015816480056187e001581c2800560712001581c6800560722001581ca800560f8e0015853d800560daa0015842a8005610de001584388005601f2001580328005600c600158030800560d7e00158593800560ffa001581d380056074a001581d180056070600158202800561836001585718005613f20015812f80056002a002984c0800a600260029848b800a603ce00298241800a60b3a00298019800a6005200358039813ba002b04c9000ac268c002b0c55000ac1f1c002b0a7b000ac0fa4002b0577000ac0864002b0209000ac12b4002b00d9000ac0054006b05e9001ac3224006b0327001ac0cb4006b0109001ac0444006b0179022f4005609920015835f800560816001583fe80056074a001581d08005603fa0015807180056183a001580788005603f20015801a800560066001582538005610c6001582578005603be0015838a82eaa001f0c910007c25d4001f0b230007c0184001f07fd0007c3204001f000f000ac00540127093b0049c29140127097b0049c0fa40127080b0049c0e54012707030049c0e44012703830049c0e34012703890049c0e14012705290049c287c012708db0049c1a040127072f0049c0acc0127041b0049c14ac012700890049c040c012700fd0049c056c012706890049c221c0e310089852280226101600898381802260706008981f480226072a008981c880226071a008981c480226070a008983408022612760089853a8022618aa0089839d802260bd20089807f80226115a00898443809e2002b000f000ac3244002b0975000ac2c8c002b0059000ac0e84002b02c9000ac102c002b07fd000ac268c002b009b000ac0224002b00150049c024c013300990056c1a44015b00ab0056c02b4016b0be1005ac2d4c016b0235005ac21dc0d2500ad84ba802b6164600ad802b802b6134600ad8044802b6001e00ad804d802b6002a00ad8049802b6015600ad8045802b6013200ad8348802b60a9a00ad8648802b601f200ad8070802b600be00ad802e802b600b200ad81d0802b6059200ad8205802b60ffa00ad81d1802b6190200ad81cb802b6156600ad8381802b6070600ad8056802d6070a00b581c4802d6071a00b581c8802d6072a00b581f4802d60e6e00b581e2802d6107200b582ec802d6016a00c382f28030e0f1a00c383268030e0d7600c380028030e054200c382998030e07aa00c384e38030e081e04a0805ac022c016b06bf005ac0e9c016b03a5005ac0e8c016b03a1005ac21dc016b0325005ac1a4c016b0017005ac2024016b0aab005ac1864016b05d7005ac1214016b0481005ac1584016b0041005ac1a24016b01e3005ac0794016b020d005ac221c016b0847005ac0704016b07f3005ac286c016b0133005ac1664016b0a150460402b6011200ad8007802b6013600ad800a802b6012600ad8055802b6011600ad804c802b60d2200ad81d1802b6068200ad8648802b612ea00ad8591802b601f200ad802f802b600ba00ad802b802b6074200ad8164802b6190200ad835f802b6081600ad83fe802b6074e00ad81d2802b6072e00ad84d1802b6124a00ad8340802b6072a00ad8157802b6056200ad82ec802b60b0e00ad8401802b6072200ad830d802b6078a00ad80f1802b6008200ad81c6802b60bca00ad862f802b6071200ad8192802b6035200ad835a802b6002e00ad8404802b6155600ad82eb802b6118e00ad821f802b60a3a00ad8344802b603ca00ad80b0802b606a600ad8099802b6110e00ad8423802b60fe600ad82cc802b6142a08c08055c08f4015700970055c0e0c0e050099804980266001e0099804d8026601120099800a802661922009984ba802661646009980708026600c20099802b8026619020099835f80266072e009984d1802660fee009983878026611e6009983818026607060099804b802660116009982ab80266013200ab81c2802ae071200ab81c6802ae072200ab81ca802ae07d200ab839b802ae078a00ab841c802ae015600ad82f2802b6015a00b581dc802d6016a00c383498030e023600c380208030e0eea00c383ef8030e07d600c381f88030e018604b8805ac2c8c016b00f9005ac03d4016b0061005ac0174016b03a7005ac0e94016b03a3005ac0e84016b09a3005ac175c016b04f7005ac1a24016b05d3005ac221c0e3100ad84ba802b6134600ad8591802b600ae00ad8045802b60aae00ad8479802b600c200ad81d0802b6059200ad83fe802b6074a00ad85c0802b616ee00ad85ed802b6100200ad806a81712015700f90055c03840157005d0055c0e9c015703a50055c0e8c015703a10055c21dc015705910055c1a4c015700410055c175c015707750055c1a24015706230055c221c0e31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3a1000ac0b24002b06bf000ac25d4002b07fd000ac0e94002b01f9000ac00cc002b04dd000ac1674002b01e706064004e1902001384ba8004e16460013802f8004e00c2001380078004e0816001386488004e00b60013802e8004e00ae0013802c8004e0742001381648004e187e001381d18004e072e001381c98004e071e001381c58004e104a001384b78004e03fa001385a88004e0792001384d18004e18aa001381c28004e0712001381c68004e0722001381ca8004e0f8e0013853d8004e14e2001384678004e0daa0013842a8004e01f2001385938004e070e0013800a8004e0cfa00138009800d6076200358645800d6169e00358071800d60efa0035828b800d609ea003581868144a0027) (ReplayFast.packedGroup 2 0x5613460015862a800560f8e0015853d8005607d2001582bb800560daa001584388005612ea001585918005601f20015807a8005600ca00158205800560ffa001581d2800560742001584fc80056002a0033860e800ce100e003385a7800ce179e0033807782752002b))))
def a6 : List (Nat × Nat) := [(7,0x1ac03880e40700300082011), (9,0x35815503880e406783001000700288104050011), (10,0x35795503880ee070833c1800af05482000e005002080b4032011), (20,0x1abc38817e0bc04781c80e1068033c19a0c905782b015209d04001c008201f), (68,0xaaa1c407002040e0041), (85,0xd6055507003380c004e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x358007800d6081600358648800d616460035802d800d600ba0035802b800d600b2003581d0800d605920035861f800d6070a003581c4800d6071a003581c8800d6072a003581f4800d60aee003581cb800d60726003581c7800d60716003581c3800d6119e0035833f800d600260035842a800d610de003581d3800d606920035807c800d601ea00358070800d600c600358030800d600be0035840b800d6074a003581d1800d61902003584d1800d6104a003581e4800d60216003584b7800d60772003580d7800d6006a007381e1801ce011600738642801ce0c2a007382ab801ce0782007382f3801ce0762007382eb801ce002e0073800c801ce0aa600738242801ce0902007381d9801ce07fe007384c3801ce03c6007382d6801ce03ca00738098801ce0f760073820e801ce00860073819b801ce0672007382e9801ce0612007385b6801ce123a007382db801ce103e00738647829e2006b0975001ac003c006b040b001ac3244006b0b23001ac016c006b005d001ac015c006b0059001ac0e84006b02c9001ac30fc006b0385001ac0e24006b038d001ac0e44006b09a3001ac0e94006b0061001ac004c006b0397001ac0e4c006b038f001ac0e2c006b0c81001ac2094006b010b001ac0ee4006b005f001ac0e8c006b096f001ac0f24006b0855001ac21bc006b03a7001ac0d24006b06bf001ac1ff4006b0387001ac1324006b082f001ac00cc006b03b1001ac0244006b0c83001ac179c006b0633001ac001c006b01e7001ac3024006b090d001ac1374006b01e5001ac059415e100338417800ce06920033800c800ce0e0200338487800ce10c60033848b800ce0652003380b2800ce03ca0508800cc042400310029853d800a6099200298487800a6191200298106800a615de0748800cc0c9c0033032d000cc044400330179022f4004e001e001384388004e1922001384ba8004e16460013802e8004e00b20013802b8004e00b6001381d08004e0592001382058004e18aa0013800980066002a001981ca800660722001981c6800660712001981c280066187e0019853a8006614fe0a4a800ac3154002b03e9000ac2e6c0f8d001386488004e001e0013842a8004e10de001384388004e12ea001385918004e00ca0013802e8004e00b2001382058004e0ffa001381d28004e0742001386408004e03fa001381cb8004e0726001381c78004e0716001381c38004e18aa001384d18004e0026001583a2800560e260015839f8005617d60015860d80056168a00158324800560ebe0015800e80056072a001581c880056071a001581c480056070a001585058005611b6001583948005610a6001584798005616a607f88009c003c002708710009c3244002709750009c2c8c0027005f0009c0174002700590009c015c0027005b0009c0e84002702c90009c2c9c0027040b0009c0e9c00270c810009c0e5c002703930009c0e3c0027038b0009c3154002709a30009c30fc002703850009c0e240027038d0009c0e44002703950009c0fa4002707c70009c29c4002705770009c29ec00270013000ac0f0c002b0015000cc2094003303cb000cc1d9c0033072b000cc053c00330409000cc0064005309810014c021c196d001981d38006606920019807a800660816001981d28006618aa001980898006618b6001982ef800661406001984b98006603de00198110800660a120019819b810b2002b0c55000ac25d4002b040b000ac2c8c002b005b000ac0174002b0057000ac0164002b03a1000ac0b24002b0c3f000ac0e14002b0389000ac0e34002b0391000ac0e54002b0a71000ac1f1c002b03e9000ac0e1c002b08cf000ac19fc002b0855000ac21bc002b03a5000ac268c002b0029000ac2024002b0015000cc179c003300190575400a613460029862a800a6070a002981c4800a6071a002981c8800a6072a002983e3800a614f6002981f4800a60aee00298538800a6052a0029836a800a610aa00298437800a6074e002981a4800a612ea00298591800a601ea00298030800a600ba002981d0800a605920029835f800a60816002981d2800a60746002984fc800a60486002981e0800a6155600298289800a60a2200298186800a6191a00298583800a6042e00298059800a60bd2002985e7800a6108e002982ef800a60c2e002982ff800a6077a002981da800a6103e002980e8800a6026600298228800a60392082a800ac268c002b0a7b000ac15dc002b0975000ac2c8c002b00f9000ac03d4002b0085000ac0184002b0b27000ac1ff4002b03a5000ac0e84002b0c55000ac1e1c002b0bcf000ac177c002b0617000ac17fc002b0b7d000ac03bc002b0409000ac284c002b0b7f000ac0394002b02eb000ac020c002b02fb03f74004e001e001384d18004e18aa001384ba8004e0816001386488004e16460013802d8004e00ba0013802b8004e00b2001381d08004e05920013861f8004e070a001381c48004e071a001381c88004e072a001383e38004e14f6001385388004e07d2001381d38004e06920013807c8004e01ea001380328004e00c20013802f8004e19020013835f8004e164e001381d28004e0746001381cb8004e0726001381c78004e0716001384178004e0026001582e1800560ece0015839580056029e001586658005608120015819380056065e0015808780056085a00158284800560442001580f78005609fe001585a78005601c609188009c32040027082f0009c25d40027000f0009c102c00270c910009c2c8c0027005b0009c0174002700570009c0164002703a10009c0b2400270c3f0009c0e14002703890009c0e34002703910009c0e54002708550009c21bc002700f90009c0184002706bf0009c2c9c002707fd0009c0e9c002703a30009c07f4002703970009c0e4c0027038f0009c0e2c00270c550009c268c002708250009c0f2400270b510009c004c002b00150014c090c005305a70014c0ec4005301a30014c00a4006709810019c0044006706cd0019c079c122d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7381c9801ce071e007381c5801ce105e007382e1801ce029e00738665801ce064e00738197801ce021e00738284801ce085a007380f7801ce0442007380398020e06ea008382438020e01820083844b8020e06060083818280df200e703a50039c0e9c00e703490039c043c00e703270039c142400e701670039c04cc00e7014f0039c0cbc00e7042d0039c0e4400e703950039c0fa400e705770039c1afc00e709750039c0e8c00e703970039c268c00e7020b0039c024400e7008d0039c0ec400e703b90039c256400e701af0039c316c00e701790039c20ec00e7045f0039c115400e701470039c05fc00e701e30039c100400e709570039c25f400e701990039c0d9400e7045105e8400d612ea) (ReplayFast.packedGroup 2 0x73801a801ce12ea00738007801ce081600738648801ce16460073802d801ce00ba0073802b801ce00b2007381d0801ce05920073861f801ce070a007381c4801ce071a007381c8801ce072a00738009801ce10e2007381d3801ce069200738070801ce00ca00738030801ce00be00738640801ce0d7e007383fe801ce074a007381d1801ce072e))))
def a7 : List (Nat × Nat) := [(9,0x1ac03880e406001c0082011), (10,0x1abc3880f804e82040e0041), (12,0xcd06482a413a085), (20,0x73f2d387102fc11e07c03901c20cf066832415e08404001e004001f), (25,0x2580e4070833c19a0c905f02ec16e0af054829813a04e01e00ec06002d), (26,0x6b02aa07101c80c00400104050011), (57,0x6b02aa07101c80cf0600200082011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11801a8004614ea0011840a8004600260011864880046001e0011842a8004610de001184388004612ea001185918004601f20011807a8004600c20011802e80046074e001181d2800460746001181d0800461902001181cb800460726001181c7800460716001181c38004613460011801f80046070a001184128004607120011847980046071a00118381800460722001181c180046072a001180088021e0786008780428021e1256008784968021e0bae0087827b8021e0e92008782e98021e18de03ae8042c022c010b08f30042c1c0c010b03830042c25d4010b0b230042c03e4010b00f50042c0384010b00610042c0174010b00590042c102c010b07fd0042c0e9c010b03a50042c0e8c010b03a10042c268c010b0a830042c020c010b0beb0042c0214010f08090043c1924010f05d70043c13dc010f068d0043c0e7c010f05d30043c31bc07390085842a8021616460085807c8021600c2008583fe80216074a008581d0802160cfa008582ec8021609c6008584fc802160ea2008583c38021618de06948041c21540107086f0041c1ff4010703a70041c0e94010703a30041c0e84010703c10041c179c0107067f0041c175c010704e30041c091c01070c6f03a840046006a001181cb800460726001181c78004607160011864080046007e001184128004611e600118381800460706001181c2800460712001181c6800460722001181e48004600260011864880046001e0011842a8004610de0011843880046074e001181a48004612ea001185918004600c20011802c8004600ae001181d08004605920011835f80046164e00118205800460ffa001181d2800460746001181c38004613460011826480046105e00118021800460022008381d88020e01060085849580216125a0085831980216000e008583638021603ce008586048021603d20085826e8021603ca008580b281422010700f90041c018c010700610041c0174010709ff004140046105e001180a0800460066001181dc800460022008583668021603ce09168041c0e44010703950041c23cc010707030041c21540107086f0041c1ff4010703a30041c0e5c010703930041c0e3c0107038b0041c0e1c010703c10041c242c010705e70041c19fc010702af0041c0ac4010702b30041c0bd4010705d90041c138c01070b810041c1de4010704970041c0884010707510041c033c010703b90041c0794010701b10041c068401070b4f0041c0ec40107077d0041c27f40a25004381c88010e0282004381cb8010e0122004380468010e07620043801980ee2007f0035001fc004c007f0c91001fc003c007f0855001fc21bc007f0219001fc0e9c007f0349001fc25d4007f0b23001fc0194007f0063001fc0174007f0059001fc015c007f03a1001fc0b24007f040b001fc205c007f07fd001fc0e94007f0c81001fc07f4007f0ab3001fc268c007f089d001fc282c007f068f001fc1f44007f0729001fc00fc008700730021c022c00870be30021c2aa4008700170021c13dc00870aab0021c182c008702af0021c0ac4008704810021c07bc008700430041c0794010705090041c07a40107047f0041c0f3c010700e70041c0b840ae50073846d801ce14160073850f801ce144200738559801ce113a007384ba801ce16460073802c801ce0816007383fe801ce0742007384d1801ce078600738292801ce07220073844d801ce071a0073853d801ce0ff200738324801ce17d6007384fc801ce11e6007382ec80f7a007f09a3001fc102c007f0975001fc2c8c007f0065001fc0174007f000f001fc2acc007f089d001fc3244007f086f001fc0e84007f0855001fc1f44007f0035001fc0e94007f07fd001fc1ca4007f068f001fc236c007f0a1f001fc004c007f0061001fc0164007f02c9001fc3204007f06bf001fc2c9c007f03a7001fc0e8c007f01fd001fc1324007f003f0039c01cc010703950041c0e440107038d0041c0e24010707f90041c149c010708f30041c1cbc010701410041c1c0c01070b810041c0e0c0107052b0041c1a04010700330041c147c010709ff0041c001c010705710041c167c01070a7b02bc401ce141600738559801ce113a00738591801ce01f200738070801ce074200738164801ce0816007384d1801ce11360073853d801ce13f200738667801ce13ee0b4e801fc1324007f09a3001fc102c007f0975001fc2c8c007f0065001fc0174007f000f001fc2acc007f089d001fc3244007f086f001fc0e84007f0855001fc1f44007f0035001fc0e94007f07fd001fc1ca4007f068f001fc004c007f0871001fc0184007f0c81001fc1afc007f0b27001fc0e9c007f03a3001fc07f4007f0091001fc0234007f003f0039c0e4400e7051f0039c0e3400e703890039c1fe400e705270039c23cc00e701410039c1c0c00e700330039c0e0c00e7052b0039c1a0400e705d90039c27e404e9003f84d1800fe0816003f8591800fe00ca003f802e800fe1566003f844e800fe10de003f81d0800fe10aa003f83e8800fe074a003f83fe800fe0e52003f8347800fe11b6003f8505800fe143e003f807c800fe072a003f81dc800fe1136003f80d7800fe14f6003f85f5800fe13f2003f82ec800fe13ee003f8340800fe0b8e003f85a7800fe073a003f81c1800fe1672003f85c1800fe11e208fc801ac004c006b0c91001ac003c006b0855001ac21bc006b0871001ac25d4006b0b23001ac0384006b005f001ac0174006b0059001ac015c006b005b001ac0e84006b02c9001ac102c006b03a5001ac0e8c006b0c81001ac0e5c006b0393001ac0e3c006b038b001ac0e1c006b09a3001ac30fc006b0385001ac0e24006b038d001ac0e44006b0395001ac0fa4006b0577001ac2054006b0035001fc01cc007f03c3001fc022c007f0c85001fc184c007f0cb7001fc1534007f05e7001fc0f2c007f03b9001fc3334007f0017001fc316c007f0a7b001fc154c007f03af001fc0ffc007f0639001fc2264007f058f001fc00fc0a05) (ReplayFast.packedGroup 3 0x38b0014c0e1c005309a30014c082c005300910014c0234005303b10014c0ee40053001b0014c29dc005305190014c001400530b530014c29ec005302110014c14cc005305cd0014c1c0c005307ab0014c294c005303bd0014c0874005300c10014c0e0c005302970014c00a4010f03bf0043c05fc12ad001b801f8006e070a001b81c48006e071a001b81c88006e072a001b84ba8006e1646001b802f8006e00ba001b82058006e1346001b84858006e0bce001b853d8006e12fa001b859f8006e00360087833f8021e0cce008781e081c0a007f0975001fc2c8c007f005f001fc0164007f03a1001fc2acc007f09a3001fc2274007f068f001fc1e44007f0b53001fc0ac4007f0703001fc1a040705))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x87853d8021e0ece008780648021e0c3a0087859f8021e06ea0087833f8021e05fe008781e08021e1802008782a881c0a0053003f0014c0e14005303890014c0e34005303910014c0e54005303e90014c29d4005309750014c2c8c005300f90014c017c0053005d0014c0164005303a10014c0b24005303a30014c0e5c005303930014c0e3c0053) (ReplayFast.packedGroup 0 0x8785918021e01c20087802f8021e0816008783fe8021e0742008784d18021e1216))))
def a8 : List (Nat × Nat) := [(8,0x35807101c80c00400104050011), (13,0x5d22aa87101c209e04c02000e205102080a4030011), (20,0x35815543880f8072038419e0af04f02601000710288104052011), (26,0x35815503880e40600200082011), (31,0x2e815543880e104c0104052011), (33,0x35819742580e4070833c17c0bb05b82bc15209d038814409c03c01d80c005a011), (57,0x1ac0ba05550e2038419c0c0040016809c04101700a0032011), (65,0x6af2e915fc38817e09604781c209d04001c40cc04f01800b4040018), (66,0xd5e5d22aa87101c20c004e82000f2071027810405a011), (67,0xd5e5d22aa87101c20c004c02000e205002080c0052018)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9985448026615ae0099821f802660e02009983438026603d6009985e5802660c06009982948026615ee08a8801ac0e34006b0389001ac0e14006b03a9001ac3154006b0a63001ac0eac006b09a3001ac0b3c006b0035004cc14c401330701004cc024c01330057004cc0244013306cb03474024e071a009381c48024e0752009385638024e16aa009381028024e114604dc8048c14c40123038d0048c0e24012302310048c268c012300570048c2be4012305290048c1c140123070d0048c2f4c012302050048c148401230b0d0291400d6059e003581c6800d60712003581c2800d618aa0035836a800d6075200358531800d6075600358118800d61346003581f4800d6078a0035801a802460d1e0091804f80246011a0091805e80246016e009185638024616aa00918307802460b0a009182af80246040a009184518024615120091838081372011b063d0046c14e411a9003581f4800d60aee00358167800d6070a0035862a800d60daa003581d5800d6075200358118800d61346003581a1800d6006a008d85aa8023605aa008d8169802360bbe008d85d1814a2006b0325001ac015c006b005d001ac02f4006b060f001ac1214006b063d001ac078c006b0539001ac1274006b0377001ac0844006b0535001ac10f4006b043f001ac0bbc006b013b001ac07ac006b048d0343400360022000d862a800360daa000d8007800360752000d8531800361902000d81d580036105e000d80fe80036072e000d81c980036071e000d81c5800361346000d81c8800360c86000d832a800361642000d81ca800360e02000d81cd8003607d2000d853880036078a000d84b5800360026000d810280036001a003583a0800d600520035801a80236070a008d81e480236110a008d81c480236079a008d84218023609ba008d8169802361832008d85aa80236078e008d815f802360582008d8026802360bd2008d843f80236106a008d82ef8023612fe008d820f8023606da03b4801ac268c006b000f001ac0ea4006b0c55001ac1b54006b005b001ac00d40d1d005b832c8016e0ada005b860a8016e016e0c74801ac3154006b000f001ac2c84006b039b001ac0034006b0741001ac1b54006b09a3001ac25ac006b0205001ac0ea4006b064b001ac0e44006b0395001ac14e4006b0013001ac190c006b03bb001ac1964006b0655001ac3204006b03ab001ac20bc006b0231001ac0c94006b0ad9001ac1a1c006b004b001ac014c006b05e9001ac21fc006b0835001ac177c006b06f7001ac0b54006b0797001ac08ac006b0b55001ac02dc006b00f7001ac0b04006b056b001ac14fc006b04a5001ac0794006b0595001ac0294006b0615001ac1554006b095f001ac0e04006b0285001ac2ccc04fd00298102800a618aa00298164800a600a2002985aa800a60bd20029816a800a610fe05de8006c3154001b06d50006c003c001b09a30006c25ac001b02050006c0ea4001b00130006c1964001b056d0006c2c84001b039b0006c0eac001b0c810006c1954001b07010006c0e44001b03950006c192c001b06430006c0e64001b02310006c07f4001b03970006c0e4c001b038f0006c0b3c001b0ac30006c2d54001b00b70006c03b4001b02c70006c0b44001b02d50006c0b4c001b056b0006c31d4001b05df0006c2214001b068f0006c2b64001b06870006c013c001b00530006c17a4001b076b0006c0754001b08790006c089c001b04f50006c12ac001b05950006c0254001b000d0014c27ec005303b30014c0a1c0053013103e14004618aa0011836a80046001e001181d48004614c6001181d580046190200118559800461346001183428004604aa001181c2800460712001181c6800460c860011832a8004612d60011810280046002600118008800a605960029836c800a616aa0029805b800a605a2002984df800a605aa00298561800a604b20029812b800a610fe0029854f800a604b60029802880942002302050008c003c002303ab0008c320400230ab30008c1a14002303850008c0e240023038d0008c1954002307010008c3154002304070008c29cc002308e50008c1b540023082f0008c07f4002303970008c0e4c0023038f0008c0e2c002303870008c093c002308850008c210c002302d30008c0044005302570014c2d54005302cd0014c0b24005302510014c3064005302530014c01340053004b0014c096c0053069d060f4004e0722001381ca8004e0c96001381188004e15e60013857a81652002302cf0008c2b14002300bd05aa4003e0742000f82058003e12ea000f85918003e0592000f802d8003e00ae000f802c8003e00ba000f86488003e001e0011843880046002600118008800a6127600298080800a601fa00298014800d607d2003581ca800d60722003581c6800d60712003581c2800d6187e00358491800d618de0a368014c086400530c550014c15dc00530a7d0014c31bc0fad00118009800461922001180078004610aa001184378004612ea001185918004600ae001181cb800460726001181c7800460716001181c38004613460011801a8004600220029801f800a6070a002981c4800a6071a002981c8800a6072a00298014802360786008d804580236010e008d853b802360c9a008d853d80236002e0a528014c003c00530c910014c21bc005300350014c00440053003f0014c0e14005303890014c0e34005303910014c0e54005303e90014c29d4005300130014c2154005308710014c25d400530b230014c03e40053005f0014c0174005300590014c015c005303a10014c0b24005303a30014c3204005303970014c0e4c0053038f0014c0e2c005303870014c268c005304c90014c20bc005300290046c021c011b0a770046c0014011b0b530046c1934011b0a7b0046c14cc011b05cd0046c1c0c011b01e70046c1eac011b0a530046c0ef4011b00cb0046c0304011b03830046c0a5c011b0bb30046c0ec4011b0aef0046c0efc011b01a30046c1d24011b017f0046c06d40339) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xad808b802b60a5200ad854081a6a014b03e90052c15dc014b0c550052c1b54014b09a30052c015c014b00bd0052c183c014b04850052c18ec014b059d0052c177c014b05570052c22040a51009981f4802660aee009981c6802660712009981c28026618aa0099836a802660756009981d480266013200a5859a80296040a00a5804d8029616aa00a58164802960a4200a58565802960d0e00a584548029600a600a5859b80296038205e8804dc3154013702d5004dc0b4c013705df004dc2e8c0a510099819280266068a009981c6802660712009981c2802660462009984d18026600ae0099802e80266017a0099830780266090a0099831e80266011a009980f18026615ea009981088026600da) (ReplayFast.packedGroup 2 0x358640800d6001e003581d5800d6105e00358008800d6001a003581c6800d6071200358293800d6006a009981c28026618aa0099836a80266075200998531802660466009981188026607d2009983e380266078a009981d680266013200a5834780296059a00a58052802b6166a00ad85aa802b6012600ad8169802b60232))))
def a9 : List (Nat × Nat) := [(6,0x3581974aa80e4070030010007002080c0050011), (7,0xd601c40720300082011), (8,0x1ac0aa80e407003001380800380104060011), (9,0x3811ac0cba5540e2850410006102780c0040011), (20,0x73f0a003e41c80d4067830010007002080fc06e030), (26,0x3581abcaa80e4070030010007002080c0050011), (45,0x7023581974aa81c504001840a004f0180080032011), (70,0x1c08d5e16004001840b00500278114040011), (72,0x3571970aa81c50a083b815e0a904e826411c0500278104060011), (73,0x32e07142800ee06002bc15208e0400104070030), (77,0xe7e5f80e2833c15e0a904c81c008203d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3581c9800d6071e003581c5800d6070e003584fa800d6072a003581c8800d6071a003581c4800d60a4e0035801a8028e166a00a380498028e040a00a381678028e059a00a381648028e108600a383a28028e0e2600a382908028e15b200a3860c822a2006b0c55001ac0034006b09f5001ac0e54006b0391001ac0e34006b0389001ac282c006b0839001ac0edc006b000f001ac0eac006b0c81001ac250c006b0701001ac252c006b06ef001ac1cec006b06d5001ac0ea4006b0a63001ac20bc006b09a3001ac015c006b0059001ac0184006b00bd001ac03d4006b00f9001ac0274006b073f001ac00d40147068f0051c0b34014700b50051c15ec014706810051c0e0c014707030051c2424014705750051c15fc014700a30061c164c018709450061c078c0187009f0061c0814018707450061c210c018707050061c1374018705ed0061c14a4018701f90061c228c018701f3020d402d60cbe00b5831b802d60f1e00b585c38164a014702cd0051c3154014709f50051c0e54014703910051c0e34014703890051c250c014707010051c2acc0147073d0051c20bc014709a30051c24240147057f0051c164c014709450051c08440147009f0051c1d1401470bcb0051c14a4014706250051c19dc0147023f0051c01fc014700810051c0dbc014704eb0051c259c014701d90051c089c0147049104a4400d618aa003584fa800d6072a003581c8800d6071a00358007800d61286003584a5800d615660035839e800d6075600358640800d615b20035804a800d6040a00358290800d605920034804ec02f4013b0057004ec08c4013b08b9004ec005c013b0c0b004ec1274013b0485004ec01b40b25009580b982b62006b0c81001ac003c006b03ab001ac3154006b09f5001ac0e54006b0391001ac0e34006b0389001ac29d4006b009b001ac02f4006b0061001ac197c006b0943001ac1c04006b094b001ac2acc006b073d001ac20bc006b03a9001ac08c4006b09a3001ac0044006b080b001ac18dc006b0703001ac0ddc006b0383001ac1a04006b0029001ac1274006b02af001ac0acc006b0745001ac2f2c006b0529001ac106c006b050b001ac01b4006b0795001ac3034006b0279001ac005c006b0939039f400a617be002983b2800a6012a002982c9800a60146066e8008c3154002309f50008c0e54002303910008c282c002308390008c0edc0023065f0008c14bc002309430008c252c00230ab30008c1cf4002303ab0008c0ea4002301fd0008c0ef40023057b0008c1a0400230aa90008c0e0c00230ad90008c2e3c002306b10008c1c0c002301730008c2524002307b50008c30d40475000d862a800360daa000d8007800360756000d81d4800361902000d81cb800360726000d81c780036143a000d84d1800360022000d8006800a603ee00298165800a6006a002981c2800a60712002981c6800a6072200298321800a60caa00298590800a60db2002981ca800a607360029802b800a6016e002981f4800a6166a002985aa800a6078a00298102800a6188e00298168800a615860029822b800a6078e002983a0800a619960029801480f32006b000d001ac0b2c006b01f7001ac0044006b000f001ac0ea4006b0c55001ac298c006b03ab001ac3204006b0a1d001ac00d4013b038d004ec0e24013b009d005ac198c016b0531005ac0294016b0057005ac00bc016b0b35005ac2d54016b0ba1005ac0814016b02c3005ac0b44016b08a3005ac148c016b0863005ac332c016b01f5005ac1a6c016b0495005ac2b6412b500a58322802960ada00a5811880296134600a582b38029616ea0592804ec00d4013b038d004ec0e24013b000d004ec0b2c013b01f7004ec0044013b0c55004ec1b54013b000f004ec0ea4013b0a63004ec0eac013b0231004ec3204013b0a1d004ec268c013b03e9004ec0f14013b00a5004ec1a3c013b095b004ec02b4013b0057004ec008c013b002f004ec02dc013b0b35004ec2d54013b05bb004ec0234013b0205004ec0b0c013b08a3004ec14e4013b009d005ac1254016b062b005ac07d4016b0a890431402b60c1e04848052c0fa4014b05770052c0e34014b03890052c0b2c014b01f70052c3154014b06d50052c003c014b03ab0052c0ea4014b02310052c3204014b09a30052c0294015b0b350056c2d54015b0ba10056c080c015b02c30056c0b44015b02d50056c148c015b05df0056c02b4016b002f005ac02dc016b063d005ac0234016b0539005ac0844016b0377005ac0854016b00b50061c1d04018703470061c145401870ba70061c17a4018700530343402d6040a00b58119802d60e6600b5829a802d6042600b58051802d6177a00b58544802d61996069a8056c0814015b02310056c3154015b09a30056c183c015b05530056c312c015b05670056c2dd4015b0ccb0056c2454015b0ad9034d40296064a00a5811880296134600a5802b8029600ba00a5805e802960ad600a5830780296090a00a582a980296189600a582a680296011a00a580f1802960b5200a581c080296042200a581518029615fe00a5857e802960d0e00a5834d819a2006b000d001ac0b2c006b0011001ac3154006b06d5001ac003c006b03ab001ac0ea4006b09a3001ac0e44006b0643001ac1954006b0b21001ac1b64006b0395001ac0e6c006b0057001ac02dc006b03e9001ac2cd4006b0b55001ac270c006b03c5001ac0814006b02d5001ac1a3c006b0ac3001ac2b64006b05df001ac1d04006b0687001ac21fc006b005302f4400360022000d8007800360752000d862a8003614c6000d8640800360756000d8417800361346000d8006800d6071a003581c4800d6070a00358293800d6006a00a58298802960e0200a5804c802960d1e00a58166802960d9600a5802b8024a013303ab004cc14c401330701004cc198c0133038d004cc0ea401330091004cc2cd401330093004cc0814013302c9004cc2b64013304dd004cc1484013308a9004cc054c01330331004cc1dcc0dfd) (ReplayFast.packedGroup 3 0xc3836a8030e001e00c381d48030e001a00c3839d8030e006a00c381c28030e071200c381c68030e072200c381ca8030e0c9600c3829c8030e0cba00c381cb8030e072600c381c78030e071600c381e48030e128600c384a58030e156600c3839e8030e14ea00c385318030e075600c381198030e046200c381c38030e134600c384e18030e158600c380468030e0f2e00c381bb8030e0e2600c383a28030e042200c382ef8030e042a00c381a18030e069a00c380518030e129200c384b28030e040a00c380298030e15b2073e8051c0dbc014701d90051c109411f100358007800d6075600358640800d618aa00358006800d6128600358380800d6129600358559800d60e7a00358417800d6072e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab3001ac1cf4006b082f001ac07f4006b0397001ac0e4c006b038f001ac0e2c006b0387001ac00d4018703850061c0f24018703890061c030c01ab00bd006ac2cd401ab0205006ac210c01ab0885006ac0b4c01ab0b55006ac0b3c01ab02cd006ac0b2401ab0745006ac1c4c01ab03cd006ac2b6401ab0c19006ac1cfc01ab004b01e34030e18aa) (ReplayFast.packedGroup 1 0x6b000f001ac0eac006b0c81001ac3154006b000d001ac250c006b0701001ac252c006b))))
def a10 : List (Nat × Nat) := [(6,0xd6055407203801800800380104060011), (8,0x1bb4ba05550e283901800af04c81c00c204101f00f0070030), (20,0xdd86ae0e285800f206102f01740a004101f00f0060011), (26,0xd600e4070030010007002080c0050011), (74,0x6a033c16e0af04f8274132084), (76,0x1ab8cb85540e283b81800af05482741320800280104060011), (78,0xe046c335707142820e004001840a004f018008003e011), (81,0x7f83f41f20dc06c03141780b8), (82,0xd5c5540e284400a004f02080c0052011), (86,0x554088014009e0450180080022008), (90,0x1bb0d5c1c50b002000c20500278080032011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x389004dc24fc01370527004dc2c7c013704cb004dc0d0c01370a59004dc0cac0137034b004dc2f4c01370849019d400d6156600358342800d6190200358007800d60752003581d5800d6000a00358008800d600760035862a800d60daa00358531800d60466003581f4800d60f8e003582bb800d6078a0035801a8026e071a009b81c48026e0a4e009b858f8026e013600bf852c802fe0a4200bf85ad802fe16ba00bf8343802fe171e039e801ac0fa4006b0577001ac2acc006b0685001ac00ec006b0039001ac07fc006b0c81001ac003c006b03ab001ac20bc006b0c55001ac1954006b0701001ac00d4017f0527005fc2c7c017f0bc1005fc026c017f0bcb005fc0814017f0b6703a0400d6001e003581d4800d60cb2003582b6800d618aa0035836a800d60c960035829c800d6075600358640800d60caa00358380800d60cba00358321800d60a9e0035841c800d607d2003582bb800d6156600358342800d6105e003581cb800d60726003581c7800d60716003584d1800d6188e0035801a802fe0d0e00bf806a802fe0a3600bf852f802fe018600bf805c802fe017e00d9837d80366160600d98334803660bd200d98351830aa018703e90061c15dc01870c550061c1b54018709a30061c2b0c018700c3006cc0d1c0e8100d5832c803560ada00d5862a803560daa00d58325803560a7200d5832e803560caa00d582a780356107200d581f4803560aee00d581cb80356072600d584d180356068600d5842280356018600d5805c80356017e00d5837d80356160600d58334803560bd200d58351830aa01870c550061c1b540187064b0061c14e40187065d0061c153c018708390061c0fa4018705770061c08cc018702310061c268c0187008d0061c2b0c018703770061c1e5c018702110061c1d04018702150061c177c0187034d0061c028c018705e90061c1a8c0187079b0061c2c14018707cf0061c0bb4091d003581d5800d603fa003581c7800d618aa003585c7800d6151a0035804a800d60bd200358168800d616ba03cc8008c00ec002300390008c3154002306d50008c298c002303970008c0e4c0023038f0008c0e2c002309a30008c02f400230011001ac0e14006b03c9001ac0f2c006b0389001ac2e8c006b038d001ac0e44006b064b001ac2c84006b0395001ac0e6c006b03e9001ac177c006b03c5001ac14e40f2d0011801d80046105e001181198004615660011850e800460d0a00118192800460022003581ca800d60cc600358298800d6148e003581c8800d60e02003581c6800d607120035849f800d60a4e0035858f800d60996003581a1800d606960035852c800d60656003585e9800d61092033a8008c2acc002306850008c02f40023005d0008c00ec00230c550008c1b5400230a630008c08cc002302310008c268c002303e90008c15dc002303c50008c18f40023008d0008c14e4002302110008c0ddc002302150008c0044006b038d001ac0e24006b0527001ac2c7c006b0a59001ac2e8c006b0ba9001ac1484006b069b001ac177c006b0687001ac2aac11890011805e8004613460011862a800460daa00118118800460c7a0011829c8004606ee0011810a800460a9e0011841c8004607d2001182bb8004603fe0011811980046072e001181c980046071e0011832a800460cba00118561800460f2e001183a0800460bbe001181a380046069a00118051800460bd20011835180046001a0011810280046188e0bc08006c03e4001b00bd0006c123c001b079902484001618aa0005836a80016001e000581d48001614c6000581d5800161902000581cb800160726000581c7800160716000581c380016143a000584d180016001a0005839d8001612860005801a8001603ee00058165800160022000581c2800160712000581c6800160722000581ca8001607d200058538800160aa2000582bd800160e060005833f800160186000581e080016182a0005800280356017a00d5805d80356166a00d585aa80356040a00d5862380356058600d5822b8035602b200d5824a8035603ea08628061c0e240187038d0061c0e44018703950061c003c0187065d0061c07dc01870c550061c250c01870ab30061c1cf4018703ab0061c0ea401870c810061c0e5c018703930061c0e3c01870a1d0061c268c018700c3006ac252401ab0b8f006ac1cfc01ab00d5006cc2cd401b30205006cc311c01b3004b006cc013c01b30457006cc0f1c01b30aa301e640356046200d5802b80356181600d5830c8165201870c550061c250c0187094b0061c2acc0187073d0061c1b54018703ab0061c0ea4018709a30061c2594018700530061c081401870ad9039f40046006a001181658004603ee001180078004618aa00118006800461286001184a58004615660011839e8004607560011864080046143a001184d18004613ea001181ca800460722001181c6800460712001180088030e0d1e00c384ad8030e005200c3859a8030e174200c385aa8030e040a00c381618030e058a00c381688030e114600c382918030e10c600c386658030e03ea00c3834d8030e092a00c385678030e006200c380f5811f2005300590014c017c00530b530014c161c005307030014c1a0407050011862a80046001a001184fa80046072a001181c880046071a001181c480046006a001181658004603ee00118007800461286001184a58004615660011839e800460756001186408004600220029859a800a61742002985aa800a6040a00298168800a615b200298291800a61996069a8008c31540023000d0008c27d4002303950008c0e440023000f0008c197c002300350008c0b2c0023094b0008c1bbc002309430008c1cec00230ab30008c1cf4002306d50008c0ea400230a630008c0eac00230c810008c07f4002309a30008c0194002300bd0008c02740023073f0008c2b6400230b8f0008c08140023016f0008c1ac4002307b50008c2f54002302d10008c0044005309470014c00a401870a5d0061c24e40e89) (ReplayFast.packedGroup 3 0xbf83da8235201370c55004dc1b54013709a3004dc0fa401370577004dc0f140137008d004dc18ec0137009f004dc177c01370b4703a0400d6000a0035801d800d60072003580ff800d6001e003581d5800d6075200358119800d61902003581cb800d60726003581c7800d607160035862a800d600220035801a8026e070a009b81e48026e0796009b81c48026e14b2009b85d18026e071a009b81e68026e0caa009b85908026e0592009b86238026e0736009b85ab8026e05aa05de801ac0014006b003b001ac3204006b000f001ac0eac006b082f001ac08cc006b0ab3001ac2874006b0685001ac0c94006b0035004dc0e5401370663004dc14c401370a47004dc0e4401370701004dc0e340137))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x527004dc2c7c0137009b005fc197c017f0531005fc1c04017f0845005fc24fc017f0bd3005fc0814017f0523005fc0b44017f00bf0061c2704018706870061c26ec01870bfb0061c275c0a4100bf8298802fe0cbe00bf8322802fe007600bf801c802fe18aa00bf84d1802fe016a00bf8609802fe0aee00bf8343802fe0e8200bf85fd802fe013e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1ff004dc003c013703a9004dc315401370a63004dc3204013703ab004dc20bc01370231004dc2874013709a3004dc0174013700bd004dc270c0137038d004dc0e240137) (ReplayFast.packedGroup 0 0x4dc00d40137068f004dc2acc01370685004dc00140137003b004dc00e40137))))))
def a11 : List (Nat × Nat) := [(2,0x6b007203801800800380104060011), (6,0x1c08d5e14104001fc0dc06102f014007c020), (8,0xd601c50a083901c00cf05782641000700278104062011), (20,0xba05550a080e00600290100064022008), (26,0xd60554072038018009904001c0082011), (77,0x1ac0ba05540a083901c00c004001c0082011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1d0008c268c0023056d0008c0044016f068f005bc0b34016f0c75005bc31e4016f0057005bc00bc016f0205005bc2d54016f02c3005bc0b4c016f00b7005cc14a401730a5f005cc1c1401730159005cc149c0173095b005cc218c017301f5024a402de134600b78007802de075200b7862a802de14c600b78002802de007a00b78008802de0d1e00b78166802de0cb200b782b6802de18ea00b78011802de01b600b7802b802de16aa00b78162802de017e00b7805b802e6159a00b982a5802e605a200b98163802e6040600b985b5802e618f200b98102802e601d200b98015802e6072200b981ca802e60caa00b98321802e6156600b98342802e6075600b98118802e6190200b981cb802e6072600b981c7802e6143a00b981c4802e6188e00b981e3802e6017200d3822b8034e02b200d386658034e10c600d381e68034e136600d3825b8034e159e00d3818e80e02017303ab005cc195401730701005cc20bc017304dd005cc02e401a701550069c1ea401a7021b0414402fe046200bf8069802fe0de600bf8244802fe09820594805cc0eac01730655005cc1c040173082f005cc137401730155005cc20a401730153005cc1bfc01730705005cc0e7401730643005cc0e5c017303fd005cc1654017303b1005cc08240173074b005cc1d3c01730429005cc089c01730361005cc1dbc0173082b005cc0eb4017309cb005cc073c017301ad005cc1abc0899001180078004607520011832c800460ada001181c880046072a0011832a800460c8600118559800460d0a0011800280046007a001181d5800461902001181cb800460726001184d180046064a00118008802e6040a00b9856c802e60d0e00b984d4802e600a600b98025802e6009e00b9801a802e6016a00b98293802e6059600b9836c802e600ae00b98017802e6016e00b9806d802e6174200b985aa802e613e200b9852f802e602b200b98161802e60d4200b98431802e60c1200b98108802e603ea00b982ca802e6076200b9830f802e6093200b98379802e6053600b98060802e6112e00b981c0802e6068e00b9818e82332016b000f005ac0eac016b0c81005ac1954016b0701005ac0e44016b0395005ac1974016b003d005ac20bc016b03a9005ac3154016b09a3005ac1c14016b04dd005ac14a4016b01f9005ac0b4c016b009b005ac015c016b0037005ac036c016b0b55005ac0afc016b02cf005ac1b0c016b041b005ac033c016b00cd005ac1654016b0775005ac1d44016b0569005ac0d34016b09cb01cf4026e0cb2009b849a8026e0c2a0594801ac0814006b038f001ac3154006b0a1d001ac0e24006b0c47001ac0f1c006b03cd001ac0cc4006b0ccb001ac2724006b0457001ac1dcc0dfd001181c880046072a0011832e8004615660011834280046007a001181d48004618aa00118531800460756001185688004618da001185c7818c2000b0c810002c003c000b03ab0002c20bc000b03a90002c0e5c000b03930002c0e3c000b038b0002c3154000b0ab30002c268c000b06d50002c0014002301ff0008c00e4002300350008c1cf40023073b0008c250c00230b4d0008c1c04002308450008c081400230011004dc0e14013703cb004dc0e2401370bcb004dc2f4c0137038d004dc1d14013703c7004dc0b3c01370ac3004dc0b44013700bd05ab4004619020011862a80046000a001181cb800460726001181c78004607160011801a80046169a001180ff80046001e001181d58004612860011838080046105e0011842280046040a0011839d8004615660011839e80046075200118531800460466001181c380046143a001184d1800461416001184fa800461072001181ca80046076e001181c880046071a001181c480046127e0011858f800460e8a001185e980046059e001182918004601860011816880046017a001180088026e15f6009b83898026e0e06009b805a8026e0706009b82bd81a02006b0005001ac00ec006b0039001ac07fc006b0c55001ac1b54006b0c81001ac003c006b03ab001ac20bc006b03a9001ac07f4006b0397001ac0e4c006b038f001ac0e2c006b0035004dc026c01730385005cc0f24017303cb005cc0e240173038d005cc0e4401730655005cc192c01730b21005cc196401730395005cc1c0401730c47005cc0e6c017303e9005cc0f14017300bf005cc02f4017300b9006ac035401b30bcb006cc2f4c01b30741006cc0f1c01b302d105b34035618aa00d5836a80356071200d581c680356072200d581ca8035607d200d581e280356075600d581d480356071e00d581c580356070e00d58559803560bc200d581668035613ca00d584da8035605a200d585468178a017f0c55005fc1b54017f0391005fc0e54017f03e9005fc0f14017f0655005fc0e5c017f0393005fc0e3c017f038b005fc0e1c017f0ab3005fc268c017f09c3005fc2b0c017f05e1005fc2f2c0499009b801a8026e000a009b801d8026e0072009b80ff8026e001e009b81d58026e0466009b86408026e1566009b83428026e0d1e009b81668026e013600bf805f80356071a00d581c4803560a4e00d5858f80356069600d5806180356153600d5858c8035608f200d584e88035611460b568061c0e34018703890061c2c7c0187082f0061c1c0401870bc10061c2f4c018702050061c148c018702d105ab402fe0d1e00bf8166802fe156600bf8342802fe03fe00bf862a802fe0daa00bf81d5802fe105e00bf81d4802fe072e00bf81c9802fe134600bf81c8802fe0caa00bf8590802fe159a00bf81ca802fe0e0200bf81cd802fe01da00bf81f4802fe0f8e00bf81e2802fe017e00c382938030e163e00c385e08030e179600c385e98030e040a00c383a08030e137a00c384f28030e013e00c384dd8030e17f600c381638030e05a200c384ae80a1a017f0c55005fc1b54017f0391005fc0e54017f03e9005fc0f14017f068f005fc0b34017f03ab005fc0ea4017f01fd005fc0e3c017f0c47005fc26f4017f09e5005fc0b441519) (ReplayFast.packedGroup 3 0x1f5006ac294401ab076b006ac1fd401ab01d5006ac089c10f100d381c88034e072a00d3844d8034e073e00d381d58034e0e0200d3801e8034e0e0a00d3826e8034e0a5200d380fc8034e05a600d385aa8034e057e00d381608034e059e00d381d68034e14a200d3837b8034e073a00d381158034e019e00d3825a8034e01e606c2805cc1974017303ab005cc0ea401730231005cc015c017300bd005cc25a401730c29005cc293c0b9500b781c8802de072a00b7832e802de0c9600b78559802de0d0a00b7801e802de075200b7862a802de14c600b781d5802de15a200b785c7829b20023000f0008c0eac00230c810008c1954002307010008c1964002300050008c00f40023082f0008c0ea40023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3a9005bc3154016f0a63005bc3204016f03ab005bc20bc016f0397005bc0e4c016f09a3005bc02dc01730205005cc2b6401730687005cc26a401730017005cc014c0173004b005cc013c0173039f005cc00d401730835005cc02e401a700d3006ac149c01ab0ba1006ac0b2c01ab0a5f006ac056401ab0b55006ac2dac01ab0863006ac0e7401ab) (ReplayFast.packedGroup 1 0x16f0391005bc0e54016f0011005bc226c016f0925005bc003c016f0655005bc190c016f0ab3005bc1a14016f0005005bc00f4016f))))
def a12 : List (Nat × Nat) := [(2,0x35803901c00c004001c0082011), (8,0xd6065d2e815501c80e00600200082011), (26,0x65e2fc839019e0c0057827413208402080fc074036), (77,0xd6065d2aa071422004f01800b4040011), (90,0xd6065d2fc15501c80c005f02a413a08003f01c4082011), (91,0xd6065d2e803901c00c004c8200082011), (95,0x1ac0cba1c50b80460100071035814009e0380180080032014), (97,0x65c0a0039019e0c005782a413a0840400104070031)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5802b80356006e00d5806d8035616aa00d5815f80356059e00d5816480356170200d5829080356151200d58565803560eea00d5834380356115200d584f68035600a600d5859b80356152200d580e080eb201770a59005dc05740177081304e840266040a009981c68026607120099864080266001e009981d580266105e009981d48026604660099804c802ee0a4e00bb8165802ee017600d5802b8035616aa00d585d080356040600d58168803560a4600d58665803560d3600d5809d8035615b200d580968139201770205005dc0e3401770389005dc08c4017709a3005dc183c01770613005dc2c0401770b75005dc14a401770a8b005dc2b64017708a9005dc332c0d35009981d5802660e020099810280266071a009981c4802660752009983828026609ba009982948026603f20099845180266013200bb802b802ee006e00bb8049802ee09f600bb815f802ee059200bb824b802ee0a4200bb8005802ee159600bb81d9802ee02a608a8804cc081401330231004cc268c0133055b004cc24d401330557004cc185401330a8b004cc0ecc01330ad9004cc054c11510001800880006071a000181c48000615660001834280006000a0001801e80006001e000181d48000618aa00018531800060756000181188000619020001850e8000613460001859a8000600ae0001802e8000600ca00018070800060ad60001830780006015a000183db800060002009982938026612b6009982d48026615aa0099862580266014a0099858080266054a0099815180266052a0099854580266013200bb805d80356017200d583438035615be00d58564803560cd200d5824380356091200d586248035613d600d5839b80356018200d583688035602e200d5818080356081a0522805cc0e3401730521005cc07f4017306b1005cc05bc16190099800780266000a0099801e802660752009981188026613460099859a8026600ae00998307802660022009981c680266071200998000802660a4e0099856a8026618aa0099853180266160200998545802660ad60099814f802661896009982a680266070200998309802660a5200998056802660b520099815180266014a0099850e8026612b600998070802660f6e0099802e80266156600998342802660756009986408026615b200998444802660d0e009980ac8026615be00998564802660cd20099843180266091200998624802660e6e009980a48026601820099841c818b2000309a30000c003c000302310000c0ea400030c550000c298c000300050000c00f400030b350000c015c000300ad0000c078c0003056b0000c0a7c000301e50000c183c000300e10000c00440003038d0000c0e2400030ab30000c1a1400030c810000c02640003068f0000c1674000307ff0000c18cc00030001005cc155c01730a89005cc0e0401730529005cc050c0173034b005cc05740173032b005cc10bc017307b3005cc08840173021d025c4026603ee009984d180266001e009981188026607520099862a8026614c60099800280266007a0099859a8026600ae009980568026603c6009982b580266053e0099800880266071a009981c480266156600998342802660466009986408026606860099804c802e6016e00b98294802e6069600b980ae802e612e200b984e9811e2016f0935005bc18541511009984d180266000a0099801e80266001e009981d48026618aa009985318026604620099859a8026600ae009982b58026603ca0099800880266071a009981c4802661566009983428026619020099804c802de0a5200b78599802de136206fe804cc32040133000f004cc0eac0133082f004cc0ea401330c55004cc298c01330005004cc00f401330ab3004cc1a1401330011004cc0264016f0295005bc08c4016f09a3005bc2cd4016f0057005bc15ac016f029f005bc02b4016f060f005bc0174016f038d005bc07f4016f0935005bc155c016f0615005bc2a2c016f00b7005cc02ec017300b9006ac1ac401ab0523006ac1a1c01ab0171006ac27ac159100bb804a802ee02ea00bb8343802ee13d60ac8805cc30940a4100b78007802de046200b784d1802de000a00b7801e802de075200b7862a802de14c600b7859a802de00ae00b782b5802de053e00b782ab802de076600b7830a802de126a00b78545802de05a600b781d5802de190200b78380802de015a00b78307802de01c200b78032802de00ba00b78008802de156600b78342802de105e00b7856c802de09ba00b78343802de03f200b780a9802de02ae00b7856f802de159200b78364802de105200b78243802de189200b7841c802de043603ea8008c00140023003d0008c003c002303a90008c315400230a630008c3204002303ab0008c20bc002302330008c0e5c002303930008c2874002309a30008c0e44002306430008c1954002303950008c1c0400230011005bc282c016f089b005bc20e4016f00b7005cc1a3c017302cd005cc02e401770b35005dc2d5401770b6b005dc081401770203005dc0b0c017702d1005dc0b4c0177039d005dc035401770529005dc297c01770705005dc056401770527005dc256c01770863005dc07d401770495005dc037c017700bb006cc1e7c159900d5810280356156600d5834280356071e00d5862a80356143a00d581c480356188e00d581e38035601aa00d9822b8036602b200d9866580366079a00d9802880366009e00d981cf803660d0e00d980e680366025a0656806ac0e2401ab03c7006ac081401ab0701006ac2acc01ab0685006ac20bc01ab038f006ac287401ab0705006ac137401ab0153006ac055401ab0829006ac034c01ab0687006ac014c01ab004f006ac0e7c01ab03cd006ac071c0d5100d3837f8034e105a00d380968034e159e00d380928034e105600d380e78034e035a00d3837c8034e0ce200d3819a8034e11b20472805cc0e4401730395005cc2494017303ab005cc0ea401730231005cc0164017300bd005cc25a401730a0d005cc24240b29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbb8049802ee0a5200bb802b81e7201330205004cc0e3401330389004cc2acc01330685004cc00f40133000f004cc0eac013303a9004cc08cc01330c81004cc026401770531005dc141c01770427005dc23fc01770647005dc02ec01ab0527006ac0b2c01ab0c4b006ac015c01ab002f006ac036c01ab0b55006ac2dac01ab0ba1006ac080c01ab02c3006ac228c01ab0609006ac151401ab0a89006ac088401ab0373006ac248401ab058f006ac18c401ab087f01ce402ee0c8e00bb8213802ee0a0e00bb8298802ee03be00bb8102802ee071a00bb81c4802ee156600bb8342802ee007a00bb81d5802ee075200bb8119802ee046200bb80fe802ee134600bb805d803560a5200d5816980356016e) (ReplayFast.packedGroup 2 0x5dc0b340177038d005dc0e2401770c81005dc003c017703ab005dc20bc017703a9005dc08c401770a1d005dc268c017700bb006ac149c01ab095b006ac02b401ab0057006ac00bc01ab0b55006ac0b0c01ab08a3006ac125401ab01f50431402ee075600bb8380802ee059a00bb81c6802ee071200bb81d4802ee046200bb84d1802ee0e0a))))
def a13 : List (Nat × Nat) := [(0,0xd605d02aa03901c00c0040010407c011), (8,0x6b032e97401c80e00600200082011), (76,0x6b032e1740aa80e40600264100071028010407e011), (91,0x1ac0aa81c5088021409e0300168080022004), (92,0xcb85540a082fc16c0af04f814009e04502080f8060011), (93,0xd6065c2aa03901800be04c021010005002080c0032011), (105,0x1fa0d4067831417c0bc05d82b013e09d048022810803a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17006cc182c01b305d9006cc2fa401b30a8b006cc164c01b30c49006cc249401b30a11006cc0084093900698007801a6000a0069801e801a6166a0069802b801a6013200698347801a6059a00698008801a6071a006981c4801a61902006981d5801a60e0200698417801a60e0a00698294801a6014200698070801a600b2006981d4801a618aa00698531801a60462006980fe801a61566006984d1801a600d200d98331803660b2600d984168036600d600d980f581a920143003d0050c0eac014303a90050c268c014307e90050c020417b5006b8319801ae000e006b8040801ae08d6006b80358122200d300990034c1a3c00d3000f0034c0ea400d300050034c00f400d302310034c2cd400d300e10034c1edc00d300bd0034c019400d300570034c000400d300110034c315400d30a630034c0eac00d30c810034c268c00d309250034c039400d30be70034c25a400d300690050c130c0143007f035c401a61566006981c6801a60756006980fe801a6037200698352801a603e2006981c4801a60e0200698417801a609ba00698451801a603f200698382801a6108600698510801a60d0a00698119801a604620069862a801a6143a00698545801a605ae00698034802860a4600a181a48028602a600a180698028602aa00a18626802860dfe00a184148028608ce00a180e580286063e00a180dd8116a00d300690050c236c01430a1f0050c2884014304130050c251c014306790050c0f44014306c50050c0bc409b50099800280266007a0099859a80266000200998559802660d0a009980078026607520099862a8026614c6009981d5802660462009986408026613460099804c802860a6200a184928028601ca00a184b480286171e00a18544802860d0e00a1800b8293201330001004cc00440133038d004cc0e2401330ab3004cc1a1401330005004cc00f40133000f004cc0ea401330c55004cc298c013303ab004cc3204013301fd004cc0e5c01330701004cc036401330527004cc02840133034b004cc037c01330687004cc04ec01330b8f004cc026401cf06b10073c0b4401cf00e50073c0e5401cf06630073c20b401cf0bc70073c039c01d3051f0074c04ac01d3012f0074c26540dfd00e7801e8039e166a00e7802b8039e075600e781d48039e16c600e780408131a01cb03a90072c08c401cb0b350072c038401cb07b70072c315401cb09250072c226c01cb0be705364037e156600df83428037e064a00df801e8037e166a00df805e8037e00be00df802e8037e00ae00df81d48037e18aa00df85318037e134600df800b8037e0c3200df83338037e17d200df82408037e0e0600df80f18037e03ca00df81c18037e0d0200df82ec8037e167e00df86248037e0a9200df82458037e03d600df80f78037e08e600df810a8037e146a00df84888037e008200df81a38037e0352043e8050c00440143038d0050c0e24014300d90050c149c014302cb0050c003c014303ab0050c3204014307010050c07b4014303a90050c00140143003d0050c08c401430b350050c0384014307b70050c02f4014300610050c017c0143005d0050c000401430a0b0050c20e401430a210050c2acc014306850050c315401430a630050c2874014309a30050c115c014305290050c0b4c014306e10050c2e34014309c70050c164c014305510050c2494014309b70050c1c0c01430be70050c1274014309ef0050c0e0c014302d70050c2e3c01430b930050c1a04014300a1006fc1a1c01bf0521006fc2cfc01bf0aab025440366156600d9834280366190200d9806c8037e166600df837f8037e021a09b0806cc320401b3000f006cc0eac01b3082f006cc001401b30011006cc000401b300df006cc0d0c01b303a9006cc00f401b30231006cc2cd401b300e1006cc1edc01b300bd006cc019401b30063006cc018401b3005d006cc015c01b3038d006cc0e2401b30ab3006cc1a1401b30c55006cc298c01b309a3006cc14a401b302d3006cc039401b30687006cc005c01b30667006cc2fa401b30481006cc1fa401b30703006cc078c01b301e5006cc0e0c01b300d9034040396071a00e581c4803960a5200e5816980396068600e5800780396075600e58640803960e0200e58559803960d0a00e5819280396105e00e581198039603fa00e5862a80396027600e585c7803960d6200e580b78039602e600e584c5803960a4200e5837f80396172200e5816480396025600e58585803960d0600e584c6803960cc600e5808e80396027200e585d68039609a600e58507803960ef600e580c480396120600e584a8803960f4600e583a7820a201bf0343006fc0eac01bf0701006fc0ea401bf003d006fc08c401bf0b35006fc038401bf07b7006fc02f401bf0061006fc017401bf0057006fc0e3401bf0389006fc2acc01bf0685006fc315401bf0a63006fc268c01bf0705006fc137401bf0529006fc228c01bf0099006fc1a1c01bf0017006fc2fa401bf0481006fc1fa401bf01e3006fc079401bf00d9006fc199c01bf0681006fc0e0c0e0500d9800b80366064a00d9817a8036605ee00d982ec8036609c600d9862480366019e00d982a480366091600d980f58036603de00d9821f80366042200d9846a803660e3200d981fb80366069a07c4804cc0ea401330231004cc2cd4013300e1004cc1edc013303ab004cc315401330b8f004cc2b640133020d004cc198c01330a6d038e400060022000181c68000607120001800280006007a000180078000607520001862a8000614c6000181d580006046600018118800061902000184d18000600020099810280266013200d9834780366059a00d9805d8036603be00d98298803660a0e00d982138036611fe00d98323803660ada00d9806a8036600ae00d9806d8036616aa00d985b580366040600d9816980366114600d982948036608f200d980ae803660a8a00d9811080366124200d982d280366090e00d984b1803660b1e00d9843f80e7201ab07ff006ac18cc1511) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7801e8001e166a0007805e8001e00ba0007802b8001e0002000780088001e071a000781c48001e001e000781d48001e18aa000785318001e1902000781d58001e105e000784d18001e00d200078003800860d0e0021800b800860c16002183338008617d2002183818008603c6002181c1800860d02002182ec800861892002182fe800860a920021829080086004200d980ba80366029a00d9819e8036611aa00d980728036612e200d983bb803660b2600d985ee814a2000f03ab0003c1c04000f068f0003c0b34000f003d0003c2cd4000f00e10003c02f4000f00650003c018c000f00590003c015c000f0a1f0003c2884000f038d0003c0e24000f0ab30003c1a14000f03a90003c3154000f0a630003c08c4000f01fd0003c268c000f01770003c1ac4000f016f0003c05cc000f00e50003c0b44000f09470003c1484000f0007006cc164c01b30969006cc028401b30689006cc14a401b30c3b006cc2f2c1221000783478001e0462000783198001e000e00d98035803660b3e00d9803f803660e3600d985c3803660bb200d9836280366078a00d98178819ba00d3000f0034c0eac00d30c810034c1c0400d300990034c1a3c00d302cd0034c001400d3003d0034c2cd400d300bd0034c015c00d300010034c004400d3038d0034c0e2400d303a90034c315400d30a630034c20bc00d302310034c268c00d307050034c137400d305290034c228c00d300a10034c01a401b30687006cc2aa401b3) (ReplayFast.packedGroup 0 0x7804c8001e0d1e000781668001e000a))))
def a14 : List (Nat × Nat) := [(0,0x6b02e815501c80e00600200082011), (3,0x1ac0ba00e40700300152084040010407c011), (53,0x5c023011006782000e2050027812408a030010006402c011), (76,0xd605d00720380180099040010407c011), (80,0x38a11006002000e204d02080e005a011), (106,0x1ac0aa81c508802140e2030010006402200e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1182b4800460ea2001180a980046075a001181e38004610fe0011802680e7a000f00010003c0e14000f03890003c0e34000f03910003c0e54000f03e90003c003c000f03ab0003c3204000f06550003c1c04000f06590003c1974000f064b0003c0014000f003d0003c0ea4000f0c550003c298c000f01fd0003c0e5c000f03930003c0e3c000f09a30003c2cd4000f00e10003c001c002309f10008c1cdc002303c50008c2624002308390008c152c0023039f0008c0fc400230c6d0008c1e94002308850008c005c0023056d0008c05dc0d250007801e8001e166a000781d58001e0752000781188001e1346000784b48001e0b2a000785268001e00fe00078040830a2000300050000c003c000303a90000c315400030a630000c3204000303ab0000c20bc00030ab30000c1a14000300110000c0e34000300010003c001c006302050018c00c400d703110035c14c400d705070035c109c00d708ff0035c249400d7006b0049c024c01bb0687006ec22a401bb069b006ec014c01bb004b006ec0cc401bb0901006ec20d401bb009f006ec20ac01bb0b79006ec072401bb0bf506684027e0692009f80998027e03a601688049c0e34012703890049c149c012702cb0049c08cc012703170049c0c64012708ff0049c08140127003d0049c0eac012703a90049c07f401270ab30049c2874012709a30049c20b40127009f0049c1a940127068f0049c00840127095b0049c07ac01270b550049c2e8401270ad30049c080c012702c50049c228c0127042d0049c02040127047d0049c0884012700dd0243401ae001e006b8119801ae0626006b818c801ae084e006b8283801ae071a006b8640801ae0756006b8417801ae18aa006b80358024e0d0e009384548024e0d36009380298024e067a009380a08024e166e009384808024e08ba009380e0825b200d708ff0035c081400d7038d0035c00f400d703ab0035c0ea400d702310035c07f400d70ab30035c268c00d701190035c20b400d706a50035c07ac00d7009f0035c1a3c00d702cd0035c024c00d700570035c016400d700e10035c25a400d7006b05444027e11fe009f85598027e0d0a009f809d8027e171e009f85ce82e2a006300070018c0814006300010018c00440063038d0018c2acc006306850018c00140063003d0018c003c006303a90018c315400630a630018c0eac00630c810018c28740063009f0018c00c401bf08a9006fc1a6c01bf0867006fc332c08ad003181c6800c6071200318293800c6059600318102800c6156600318342800c6001e003181d5800c6046600318640800c6143a003184d1800c600d200318347800c60042003184ad800c616aa00318101800c6058600318162800c605a200318451800c60a4600318431800c6025a003180b5800c603ea0031819a800c6092a003180188037e005e00df823e8037e0ec600df80f58037e03ca00df85678037e06b60472804fc003c013f03ab004fc3204013f0701004fc001c013f0205004fc0004013f0011004fc0e34013f0389004fc0014013f003d004fc20bc013f03a9004fc1c14013f04dd004fc14a4013f0099004fc1a3c013f02cd004fc024c013f0057004fc0284013f009f006fc1a1c01bf08a9006fc1a6c01bf0053006fc182c01bf0155006fc2cdc01bf0593006fc20a401bf089b006fc071c073d009f80078027e000a009f86408027e0022009f80038027e0756009f83808027e105e009f81028027e09ba009f804c8027e0d1e009f81668027e071a009f81c48027e0e0a009f82948027e007a009f80498027e00ae009f80508027e01c2009f802c8027e0752009f862a8027e14c6009f81188027e03fa009f85598027e1346009f804f8037e0cc600df82c98037e105a00df80358037e03d606a4804fc037c013f0c81004fc003c013f03ab004fc1c04013f082f004fc001c013f0205004fc1374013f01f9004fc0044013f038d004fc0e24013f08a3004fc0014013f003d004fc1c14013f0529004fc0264013f068f004fc0b34013f0093004fc0184013f03f3004fc0384013f00bd004fc0004013f03a9004fc3154013f0a63004fc2494013f009f044d4037e001e00df80028037e190200df80088037e000e00df81d58037e0e0200df84178037e040a00df826e8037e013200df83478037e059a00df81c68037e071200df83828037e0a5200df801e8037e012600df802b8037e014200df80708037e00b200df85598037e0d0a00df81d48037e18aa00df85318037e046200df80fe8037e134600df806f80396037200e58545803960d4a00e580f5801aa01bf03ab006fc1c0401bf082f006fc081401bf04dd006fc210c01bf038d006fc07f401bf0ab3006fc210401bf082d006fc04d401bf06a5006fc036401bf09d1006fc0cf401bf07e1006fc049c01bf0157006fc20ac01bf0829006fc071c01bf06fd006fc21e401bf0333006fc0cd401bf0363006fc0c8408e500d981d5803660e0200d984178036609ba00d9838280366108600d981198036618aa00d9850e80366082600d981a48036602a600d980698036602aa00d98626803660dfe00d984148036608ce00d980e580366063e00d980dd8116a013f0205004fc0e34013f003d004fc003c013f03a9004fc08c4013f0c81004fc268c013f039f004fc18c4013f07b9004fc1694013f0051004fc0134013f009f006cc088401b30a99029140266040a009981c6802661566009983428026600d2009983438026611520099834d80266009e009980a9802660662009983b981bfa00d302050034c0eac00d302330034c04ec00d30ad90034c2b2c00d3075904e84001e0002000780088001e071a000781c48001e000a0007801e8001e001e000781d48001e18aa000785318001e0756000781188001e13460007859a8001e00ae0007805e8001e0132000783478001e004200078003801a60a6200698492801a612d200698544801a60c660069803f8130a0043068f0010c0b3400430a1d0010c268c004305270010c256c0051) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdb0008c218c00230b550008c2dac002301f50008c0b0c0023061f0008c13e4002304990008c0a6c002305950008c0324002300c10008c0e04002306f30008c2954002305690008c05140023039d0008c0f340023087f0008c0144073d000b81028002e001e000b81d58002e1902000b81c28002e0712000b81c68002e0caa000b83808002e0722000b81ca8002e0cb2000b832e8002e0c86000b801e8002e105e000b81d48002e03fa000b81cb8002e0726000b81c78002e1346000b80fb8002e09ba000b84428002e03f2000b81698002e0136000b802b8002e006e000b806d8002e16aa000b815f8002e059e000b85c08002e0d86000b824b8002e0b2a000b80668002e0016001183ba800460766) (ReplayFast.packedGroup 2 0x5c3204001703970005c0e4c0017038f0005c0e140017000f0005c0eac001703890005c0e34001706550005c311c001702050005c0e44001703950005c19640017065d0005c190c0017003d0005c0ea40017038b0005c315400170a1d0005c268c0017000b0008c0f24002304570008c0b2c002306d90008c0564002300570008c00bc0023))))
def a15 : List (Nat × Nat) := [(0,0x35817401c80e00600200082011), (3,0x35803901c00c0040010407c011), (5,0xd605d12aa0390180080038810407e011), (16,0x5f82e815542820a804c0104060011), (52,0x65c0e2830013e09d04c821008203f), (76,0x1970ba01c506002bc1560a904c821008203f), (79,0x3fc1b60be05d82c813a03a), (108,0x7141fe0e407003501800be05d82bc15209f04e825c108041)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1860c80f1a00d70c810035c003c00d700050035c00f400d700010035c001c00d7000b0035c00c400d700490035c0eac00d703850035c0e2400d7038d0035c195400d707010035c20bc00d702050035c137400d701f90035c07f400d703970035c0e4c00d7038f0035c07dc00d708850035c197400d706430035c0ea400d70c550035c298c00d700570035c038400d700bd0035c024c00d702cf0035c01ac018300a102ca402f6072200bd81ca802f60b1e0aa08049c03d4012700610049c20d4012703ad0049c21fc012706f70049c0e740127022b0306401ae01c2006b81d4801ae0eea006b805e801ae070a006b81c4801ae071a006b81c8801ae072a006b832e801ae0756006b84d1801ae0452006b861e82a5a009303ab0024c0e14009303890024c0e34009306550024c1c04009302050024c07f4009303970024c0e4c0093038f0024c07dc009308850024c0b4c0093082f0024c210c00930b210024c0e6c009308150024c0ea40093038b0024c0e1c009309a30024c004400930b550024c0b3c009302cd0024c0b24009303cd0024c012400d7004d0035c0f1c00d700350035c2a4c00d7005302f340136009a006b802581a5200630c810018c0e5c006303930018c0e3c006300010018c0e140063000f0018c0eac006303890018c0e34006306550018c001c00630c470018c0814006307010018c190c006303a90018c315400630a1d0018c20b4006300310035c115c00d701590035c218c00d7006b0049c234c01270ad90049c04d4012704490049c0c74012704330049c1bfc0127010d0049c1164012701910049c065c012701870049c06240127018b0049c19840127082b0049c20a40127035f0049c0d9c0881006b80358024e1902009380078024e0002009381c28024e0712009381c68024e0caa009381d58024e000e009381028024e072e009381c98024e071e009386238024e18aa0093850e8024e00620093822b8024e02b2009384318024e03ea009381c58024e0792009381658024e000a009380058024e0c860093801e8024e0752009385318024e070e009385598024e1346009386438024e00be009385aa8024e05a20093855280f1a00bf0231002fc017c012709690049c1654012700cb02a1401ae1902006b8007801ae0002006b81c2801ae0712006b81c6801ae0caa006b81d5801ae000e006b8102801ae072e006b81c9801ae071e006b8623801ae18aa006b850e801ae0062006b822b801ae02b2006b8431801ae03ea006b81c5801ae0792006b8165801ae000a006b8005801ae1642006b81cd801ae0722006b81ca801ae0cba006b8321801ae007a006b81d4801ae14c6006b8417801ae0462006b84d1801ae0c62006b82fd801ae0b2a006b81d8801ae00d6009380408024e16aa009381018024e0586009381688024e0dae009381e38024e0192009384418024e08d20093809a8024e159e009386658024e02d60093818e8024e079a009382668024e0e12009380288024e09ae07488040c1974010303910040c0e54010306310040c0384010309c504f8401ae105a006b8102801ae0e02006b81c4801ae007a006b81c7801ae0716006b81c3801ae1566006b84d1801ae15b2006b843d801ae0252006b8643801ae0d32006b8224801ae12d2006b8028801ae16e6006b81e6801ae078e006b80a2819ea0063000f0018c0004006303850018c0e240063038d0018c190c006303ab0018c20b4006300050018c001c0063000b0018c3204006303970018c0e4c0063038f0018c195400630c470018c0814006307010018c0e44006303950018c00f40063082f0018c07f40063038b0018c0e1c00630c550018c07dc006308430018c1374006308850018c07e4006302d30018c00c400d70b550035c0afc00d702c10035c0b3c00d702cd0035c0b2400d703cd0035c01ac010300810049c17940127090b0049c0eb40127087f0049c1bdc0127039d0049c08ac012700cf0049c12d4012700f3036140206072e008181c980206071e008181e6802060712008181c6802060756008186178310200d702050035c21a400d7082d0035c012400d70ad90035c04d400d7068b0035c1f8400d7004d0035c054c078d0049810280126071e004981c580126070e00498559801260d320049849480126009a0049860c80f1a0063000f0018c0eac00630c810018c0004006303850018c0e240063038d0018c1954006307010018c001c006302050018c07f4006303970018c0e4c0063038f0018c07dc006308850018c00140063000b0018c190c006303910018c00f4006303a90018c268c006300e10018c0044006300310024c012400d70a6b0035c0b340bc90049864080126001e004981d480126075600498002801260002004981c2801260712004981c680126072200498321801260caa0049800380126040a004980058012613460049801e801260e02004980fe80126072e004981c980126071e004980fb80126110a00498008801260062004984178012609ba0049842180126105a0049862a8012614c600498118801260716004981c3801261566004984b4801260b2a004981dc80126006e004982f08012611a60049809a8012608920049806c80126078e00498024801ae079a006b819e801ae0fc2006b8091801ae024e006b8190801ae1062006b8415801ae038e006b80d5801ae0dfa006b8199801ae066a0472801bc02f4006f0057001bc1ae4006f007f05c3400c60e0200318417800c609ba00318382800c6108600318416800c6007a0031862a800c614c600318119800c60462003181cb800c60726003181c7800c60716003181c3800c615660031850e800c61346003185c7800c610f600318094800c6190e00318224800c612d200318191800c607720031837f800c6085600318082800c6086a003180c9800c6032e003180c0800c603060031848f800c61052003181b58114a002300e10008c0e44002303950008c0fa40023065d0008c18c4002309c50008c1cdc002303c50008c20e40f49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4980fb801261086004984428012605a600498024801ae00d600c185aa80306059e00c1816480306079a00c1806080326059a00c985a580326121600c9860c80eb2018303ab0060c0e14018303890060c20bc018307010060c0814018308430060c0b3c0183038f0060c0b24018303cd0060c0304019308350064c13740193038d0064c0e44019303950064c0e2c019303870064c0d0c019303250064c00d4019304130064c012c01930a530064c307c019303ad0064c047c019301210064c21fc019306f70064c0704019306ff0064c20ac0193036d0064c1354019306fd0064c0c84019303630064c0ccc08e500c1810280306071e00c181c580306070e00c18559803060bc600c18494803060096) (ReplayFast.packedGroup 2 0x126006200498002801260002004980038012600160049810280126001e004981d5801261902004981c2801260712004981c6801260caa00498380801260722004981ca801260c860049801e80126105e004980fe80126072e004981c980126071e004981c580126070e))))
def a16 : List (Nat × Nat) := [(8,0x358197438a14107f038010007102780c005a020), (24,0x35803901c00c004f8200082011), (27,0x14106782000c204f02480c0032011), (36,0x35803901c00c00548200082011), (38,0xaaa0fe04f010407e03b), (47,0x1ac0cba1c50a0833c100071030814009e0300148098040011), (64,0x358197438a14107f038010007102780c0052020), (73,0x76b0a083fc1dc0e406a033c17c078038810405a02a), (94,0x1da8cba1c50b802000e2064028013c06002d)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4780ba8011e0a460047806081482001300010004c08bc00130c810004c003c001303ab0004c20bc00130c550004c0024008f052f0023c198c008f07bd0023c20d4008f077f0459400260596000980078002607520009800b8002618aa0009836a800260002000981178002614c6000981d580026046600098118800261902000981f4800260f8e000983ec80026135a000984a680026078a000985568002606de00098291800260f42000980bd8002606ae0009834f8002601820009800480a22008b00550022c003c008b0c550022c1b54008b03a90022c00c4008b06870022c3124008b00170022c0014008b038d0022c0e24008b0ab30022c1a14008b00010022c08bc008b0c810022c0eac008b082f0022c2874008b09a30022c01ac008b01710022c05d4008b05230022c1484008b02d10022c0304008b01ff0022c2ac4008b093f0022c2c7c008b0a670022c0fa4008b032b0022c1a3c008b07d10022c14bc008b06450022c198c008b088d0022c22cc008b08350022c0114008f00470064c1d3401930b990064c20a4019302270064c2dec0193044f0064c0ecc0193022b0064c0094179900c1816880306075600c181d480306046200c1858882d9200d707010035c08bc00d7082f0035c08cc00d702310035c315400d707050035c017c00d7094d0035c250400d703e90035c03fc00d700fb0035c198c00d702910035c20d40efd005f81a681efa00ab000f002ac315400ab06d5002ac0ea400ab0031002ac1a1c00ab0c49002ac005c00ab0005002ac0e3400ab0389002ac000400ab093b002ac298c00ab0c81002ac268c00ab0a8f002ac22bc00ab09f3002ac0a4c00ab0b47002ac0fa400ab0645002ac197c00ab0055002fc017c00d705270035c0b2c00d700a50035c015c00d7002b0035c1acc00d7063f0035c148c00d7016d01454017e001e005f80008017e18aa005f84578017e07d2005f83318017e13e6005f83578017e000a005f81c68017e151e005f85a38017e0756005f86408017e0e02005f81c48017e1566005f83428017e1276005f81178017e105e005f81d48017e1346005f85e58017e0a52005f81698017e15f2005f86138017e00ae005f83478017e16ca005f84a78017e0516005f8601827a200ab000f002ac000400ab0c55002ac22bc00ab03e9002ac197c00ab0645002ac27cc00ab0005002ac0e3400ab0a8f002ac2d1c00ab093b002ac0a4c00ab06d5002ac0ea400ab0031002ac1a1c00ab0c49002ac005c00ab0389002ac2acc00ab0685002ac298c00ab03ab002ac320400ab09a3002ac015400bf0527002fc0b2c00bf00a5002fc015c00bf002b002fc2d6400bf06b3002fc18fc00bf02d3002fc148c00bf028b002fc332c0a51005580078015600020055862a80156115e005581f4801560cc6005584f9801560d5e0055800280156071a0055854780156168e005581d5801561902005583808015607120055849d80156045e00558417801560752005584d1801560e0a0055826e801560a52005584518015615f2005586138015600ae005583478015616ca005584a780156051600558601827a2006300050018c0e34006303890018c2acc006306850018c00040063093b0018c08bc00630c810018c003c006303ab0018c20bc006303a90018c07f400630c550018c2874006309a30018c07c4006309b90018c0fa4006306630018c20b400630031002ac001c00ab0205002ac314c00ab0055002fc01a400bf07dd002fc1a9400bf0a8f002fc27cc00bf068f002fc04d400bf01eb002fc1abc00bf06cb002fc008c00bf002f002fc013c00bf0527002fc1e2c00bf01f5002fc2fcc00bf0863002fc056408ad004f81028013e105a004f83808013e105e004f850e8013e0e0a004f826e8013e0092004f84e88013e0fc2004f84978013e02ae08288024c0d34009302330024c104c009301530069400c6127600318117800c618aa0031853a800c60e76003184a4800c6178a08ac8003c003c000f03ab0003c3204000f00010003c3154000f09b90003c0fa4000f038d0003c0ea4000f0a630003c08c4000f01fd0003c001c006301770018c1ac40063016f0018c05cc00630a8f0018c27cc006302d10018c148400630b470018c2c3416c9000780078001e0756000783318001e105a000786408001e0e02000781c68001e0712000785598001e0d0a000784178001e0752000780fe8001e143a000784d18001e1782000783528001e15b2000780f58001e0d1e000781668001e0d96000786138001e0046000781628001e11460007823e8001e09ba095a8002c2acc000b06850002c3154000b06d50002c0004000b093b0002c08bc000b0c810002c003c000b03ab0002c20bc000b03a90002c08cc000b03970002c0e4c000b038f0002c0e2c000b09a30002c0e44000b06430002c192c000b0b210002c1964000b03950002c0e6c000b03e90002c27d4000b05e90002c1f64000b09ad0002c2534000b09b90002c0f14000b056d0002c2994000b08350002c31a4000b036f0002c1a1c000b068f0002c1d54000b09b50002c20ac000b002b0002c2edc000b0baf0002c31d4000b08290002c1adc000b09370002c19cc0cc1000180078000607520001862a8000614c6000181d5800061902000181cb800060726000181c7800060716000181c380006143a000184d180006000a0001801e800060002000781c28001e0712000781c68001e0722000783218001e0caa000781ca8001e000e00318102800c6188e00318005800c60062004980248013e0792004f822b8013e0596004f80ac8013e10c6004f80fa8013e00d6004f802f8013e16aa004f85b58013e05a2004f81e38013e1546004f81e68013e009e00c18529803060e2e00c1843f80306039a00c181d68030610f200c1811381fd200bf00e1002fc017c13e1006b8102801ae0712006b81c7801ae0716006b81c3801ae009a006b81e3801ae00a6006b8665801ae079a00518028801ae009e06948029c2acc00a705e30029c014c0d31) (ReplayFast.packedGroup 3 0x45822b801160cc60045842180116189a0045860c827ca001300310004c1a1c001300050004c0e3400130ab30004c1a14001300010004c24ec0013022f0004c32040013000f0004c0eac0013082f0004c0ea400130c550004c2874001309a30004c0024008b0a750022c1cec008b094b0022c282c008b09490022c03fc008b08ad0022c20d4008b0c4d0022c2924008b08390022c249c008b093f0022c0dbc008b05230022c1484008b03b70022c1d54008b02d10022c0b24008b0b650022c20ac008b0aa90022c0174008b020f0022c15ec008b080903374002600620009834380026000a000981c6800260712000980078002619020009802a80026008a00098592800260a4e000980048011e02e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9e10018c26b4006309b90018c2ac400630aad0018c148c006306870018c05d4006300c1029040026000a000981c6800261566000983428002600020009811780026190200098007800260756000984178002604660009862a80026143a000983808002600620009800480116040a0045834d801161152004583e080116135a004586658011607d2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf0002c0eac000b02330002c3204000b0c550002c00140013038d0004c0024006309430018c14c4006305070018c109c006308ff0018c0fa4006307c70018c22dc0063) (ReplayFast.packedGroup 0 0xb00010002c24ec000b))))))
def a17 : List (Nat × Nat) := [(0,0x1ac01c80e00600200082011), (2,0x35817401c80e006001c0082011), (3,0x3581970ba0554072038018009f042010407c011), (36,0x1c507e835019e0be05d82bc1580ab04f8274120084), (39,0x65c0e284001fa0f907a03901a80cf05782a413e09d04d021008203f), (40,0xaaa0fe04f010407e037), (41,0x1748aaa0fe04f027008203f), (47,0x4001fe0fd078039019e0c505f02b013a045), (96,0x2aa07141800ba05b010407c03b01b80c003e011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f85d88007e01c6001f800f800c6057a05d48017c3154005f06d50017c31ec005f003b0017c07fc005f03a90017c1964005f056d0017c2c84005f039b0017c0e44005f03950017c192c005f06550017c2acc005f06850017c0eac005f02330017c0e5c005f03930017c2874005f09a30017c05b4005f014d0017c310c005f068f0017c0b34005f0c390017c0174005f002d0017c2d5c005f0b730017c0b14005f07ad0017c0f1c005f027f0017c24fc005f032b0017c0cf4005f07410017c193c005f0b9701d84001e000a000780078001e0756000786408001e0caa000783808001e0002000781198001e0c86000784508001e107e000785598001e0d0a000784178001e18aa0007850e8001e165e0007809e8001e0b06000785fc8001e02e6000784c78001e1842000783478001e0362000781a68001e033e0007863c8001e03fe000784c88001e06aa000781b88001e0cc2000780c68001e031e000780c28001e08220007826782042000b000f0002c0eac000b0c810002c1954000b07010002c2acc000b06850002c0004000b082f0002c3154000b0c450002c1a1c000b0c7b0002c07fc000b00390002c00f4000b003b0002c2114000b0889013d40006190200018007800060756000184178000607520001811980006072e000181c980006071e0001862a80006134600018531800060002000580028001e007a000780818001e000e002f81c2800be0712002f81c6800be0722002f8321800be072a002f81f4800be135a002f83e9800be115e002f84dc800be078e002f8556800be14ca002f8168800be040a002f80ba800be079a002f85b2800be00ba002f8584800be0d26002f82f2800be1352002f800e81522000f00050003c0004000f022f0003c3204000f000f0003c0eac000f082f0003c2acc000f06850003c001c005f02050017c00bc00630c530018c011c006300550018c23fc0ed5002f8003800be0002002f8002800be0206002f8007800be0756002f8640800be18aa002f8547800be115e002f84f9800be07d2002f81ca800be0a62002f81c8800be071a002f8017800c60d0e003184e7800c60d360031802582a7a005f00010017c3154005f08af0017c0fa4005f03950017c0e44005f038d0017c0e24005f000f0017c14c4005f06630017c27cc005f06af0017c24ec005f00050017c040c005f06890017c2a3c005f00070017c0814005f0ab30017c1a14005f003d0017c08bc005f0c810017c0eac005f082f0017c0ea4005f01fd0017c2874005f09a30017c20b4005f09390017c1a94005f08410017c1a3c005f01eb0017c04d4005f06cb0017c013c005f00230017c00bc006305270018c1e2c006301f50018c218c0063071f0018c056408ad000785598001e0d0a000780008001e000a0007807e8001e0202000780818001e007a000781178001e1902000780078001e0756000784178001e0752000780188001e000e004584928011612220045838c80116072a0045833180116178a004581b7801160f7a004581c880116189a0045841a801160eaa004580ba80116071a00458291801161056004582908011605a2004580df801160592004585b2801161552004582278011600ca0045811581b72000f00310003c0004000f00050003c03f4000f01030003c00f4000f093b0003c08bc000f000f0003c0eac000f0c810003c3154000f00450003c001c00bf0531002fc141c00bf0427002fc23fc00bf03e9002fc277c00bf0c4d002fc26e400bf0175002fc148c00bf0687002fc03040bb5000780228001e071a000780188001e1566000783428001e000a0007801e8001e0002000780078001e1902000780038017e0d0e005f802a8017e02e2005f80ba8017e0a46005f80608148200ab03ab002ac1c0400ab022f002ac20bc00ab0233002ac08c400ab0c55002ac287400ab0047002ac1ef400ab005f002ac1dac00ab03e9002ac1c1400ab017d002ac05ec00ab0c6b002ac1f6400ab062f002ac0d1c08c1004781178011e18aa004784a68011e0fda004781f48011e0cc60047841a81dfa008b00310022c0014008b003d0022c0004008b022f0022c3204008b000f0022c0eac008b082f0022c0ea4008b03970022c0e4c008b0c550022c268c008b06430022c1964008b0a650022c0024008b0c4d0022c15b4008b068f0022c1eb4008b02cd0022c31d4008b005705b0400c6000200318002800c601fa00318081800c6007a0031849d800c6045e00318007800c6075200318119800c619020031862a800c6134600318547800c6115e003184f9800c6073e00318344800c607d2003182a5800c6072a00318331800c60a62003181c8800c6000e003181c6800c60d0e003181c4800c6189200318018801160a4e00458440801160a52004581698011615f2004586138011600ae004583478011616ca004584f3801160a420045860180d3a006303e90018c0e54006303910018c0e340063000f0018c0ea4006306450018c15b4006305310018c197c006300050018c00f400630c550018c298c006303ab0018c3204006309a30018c0b2c006300a50018c015c0063002b0018c2d840063063f0018c0b44006305210018c2a7c0a4500058000800161276000580078001607520005862a8001614c60005864080016075600058417800160466000581cb800160726000581c7800160716000581c3800160daa00058002800c6070a003181c4800c6071a003181c8800c60c8600318325800c61642003181ca800c60736003181f4800c60f8e003182f4800c6135a003184a6800c61372003181e2800c6155a00318532800c6106a00318634800c6078e0031829c800c602ea003182df800c6079a00318004800c607960031801c800c60d660031802e800c616120031839f800c60e260031800b817f200130c550004c0e44001303950004c0fa40013094d0004c1f640013036f0004c190c001308350004c19540013022f0004c08cc001307470004c26ac001308290004c1984001309310004c264c08ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x65b0003c0e54000f08a10003c001c003f0a1f000fc282c003f08db000fc27d4003f089b000fc00f4003f0631000fc0e7c003f0b35000fc31b4003f00e1000fc03ac003f00f9000fc005c003f007f000fc2a54003f05a5000fc123c003f0687000fc2f5c003f0bd9000fc06c4003f034d000fc0884003f022b000fc3114003f0b2f000fc04f4003f0bf9000fc05cc003f084b000fc2144003f0811000fc0eb4003f068f000fc0ce4003f0225000fc1c84003f0505000fc1d5c003f095901344001e001e000780038007e0d0e001f863d8007e007a001f80038007e0d0e001f80028007e001e001f85908007e0736001f832a8007e0002001f81198007e0756001f83218007e1142001f841f8007e1566001f83428007e1902001f84178007e18aa001f82f48007e005e001f82378007e003e003183a0800c60d06003180ee800c616560734800fc3204003f000f000fc0eac003f082f000fc1954003f0701000fc1a1c003f0c7b000fc07fc003f037f000fc0004003f0005000fc00bc003f0c55000fc0e44003f0395000fc29c4003f03a9000fc0fa4003f065d000fc158c003f064b000fc1b54003f053d000fc00ec003f0039000fc08cc003f0643000fc2284003f0659000fc2acc003f0685000fc0e5c003f0393000fc0e3c003f038b000fc0b3c003f001f0018c1adc0063027d0018c229400630bb10018c038c00630b170018c0af40ba9001f81678007e18aa001f85e98007e0286001f81418007e0702) (ReplayFast.packedGroup 1 0xf0ab30003c1a14000f00010003c003c000f03ab0003c0ea4000f02330003c3204000f0c550003c0e44000f06430003c1954000f065d0003c1964000f))))
def a18 : List (Nat × Nat) := [(0,0xd600e40700300082011), (2,0x1ac0cba5d02aa03901800be040010407c011), (3,0xd6065d2e803f81c80c0040010407c011), (4,0x1ac0cba1c507f83901c00cf05782b4102041)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2310012c3204004b09a30012c00bc004b06870012c005c004b004b0012c009400d7003d0035c022c00d70b350035c2b7c00d7004f0035c015c00d700e10035c03ac00d706290035c121c00d704890035c02cc00d700b10035c02bc00d704810035c088400d7021d0035c0e7c00d7066f0035c079400d700750035c0a6400d7054b0035c15dc00d70a890035c164c00d708f50035c19ac00d7005f0035c0b3c00d7076d0035c2a0c00d7050d0035c149c00d706e50035c089c00d705290035c229c00d7015d03d74017e0e92005f85308017e0d5e005f80ee8017e0362005f81a68118a004b004b0012c003c004b03a90012c00bc004b06870012c005c004b00070012c0e34004b03890012c08cc004b02310012c3204004b0c550012c009400bf0507002fc109c00bf0a87002fc22dc00bf00b3002fc013c00bf01ff002fc2a6c00bf0b25002fc2c6408dd0025802580096001e002581d480096005e0025834380096002e00258467800960b1a0025800380096071a002581c4800961566002583428009600020025864080096075600258417800960466002581188009618aa0025850e800961346002583808009600be002580ff80096127e0025858f80096164a002585e9800960656002582918009608de00258168800960832002580a68009614b20025854080096067a00258223800960d1e002580f08009609ce002584b8800960d9e002580fc80096059a0025810e8009612da002580f1800960636002585ab800961866002580b18009600ca00258075800960a760025849980096135e00258100800960d9200258447800960aee0025841c80096004a006b83a0801ae076e006b84828162200bf0c55002fc1b5400bf03a9002fc1a1c00bf0017002fc0e3400bf0ab3002fc1a1400bf03ab002fc08c400bf09a3002fc2cd400bf0adf002fc015c00bf0059002fc017400bf00f9002fc235c00bf0047002fc0e7c00bf00b3002fc131400bf0b69002fc013c00bf0be5002fc152400bf01ef002fc0bc400bf0665002fc0ba400bf03e9002fc144c00bf0577002fc0b7c00bf005f0035c148c00d7016d0035c148400d706c10035c1bd40fa1005f80f78017e1566005f83428017e18aa005f83028017e004a005f82ef8017e07fe005f837a8017e09d2068e8025c003c009703a90025c00bc009706870025c005c009700070025c0e34009703890025c2acc009706850025c000400970c810025c0eac0097082f0025c08c4009709a30025c012c00bf003d002fc022c00bf0b35002fc2b7c00bf004f002fc015c00bf00e1002fc18a400bf0487002fc02cc00bf00b1002fc02bc00bf0481002fc088400bf039f002fc19bc00bf0075002fc15dc00bf0a89002fc164c00bf0701002fc015400bf0749002fc298400bf06af002fc077400bf01b1002fc0d3408c50055814c8015611ea00558243801560eda00558541801560a4e00558372801560e0a05288025c003c009703a90025c00bc009706870025c005c009700070025c0e34009703890025c08cc009702310025c320400970c550025c012c00ab0531002ac141c00ab0427002ac2a1c00ab0647002ac0fa400ab07c7002ac29c400ab08b7002ac158c00ab00b3002ac013c00ab01ff002ac2a6c00ab0a9d002ac2c9400ab0b19002ac148c00ab03ad002ac148400ab02d105d84013e1346004f859a8013e17d2004f802b8013e00ba004f8564812020097002f0025c1a1c009700070025c0e34009703890025c2acc009706850025c00040097000f0025c0eac009703a90025c08c400970c810025c268c00970bc10025c2cd400970adf0025c015c0097005d0025c03e4009700470025c0e7c009700b30025c00c4009704910025c1524009705210025c038c009701eb0025c1f440097058b01d64011e002e004781188011e18aa004784d18011e0f8e004783e48011e0cc6004783328011e0dde004782e88011e0902004781f382b2200630c810018c003c006303ab0018c1f04006304190018c1c04006303a90018c315400630a1d0018c268c006300b30018c1314006304910018c1524006301ef0018c089c006301eb0018c1af40063014b0018c21d4006301450018c051c006304570018c1bfc006308290018c04340063018b022c400be000e002f81c6800be1566002f8342800be0002002f8007800be0756002f81d4800be0462002f8640800be18aa002f8597800be0b06002f8291800be05a2002f8017800c602e600318290800c60592003185ab800c601d60031807c800c6008a0031801c800c60a6200308022c00f4008b008b0586400c6001e003181d5800c6190200318000800c60b0600318291800c605a2003181c6800c602e600318290800c60592003185ab800c601f200318075800c602320031809e800c6165e003180db800c6071200318417800c6075200318119800c60462003180fe800c618aa0031850e800c600620045805c8011603fe0045858f80116164a004581a58011606560045801c801160cc60045845080116161e0045849e801161322004586108011608ca004581b880116033e0045832880d3a007306d5001cc1f1c00730a71001cc0e7c007303ad001cc038c007306df001cc1434186d003181d5800c607520031862a800c60cca0031803c800c600ee003184ec81f1a005f00070017c003c005f03ab0017c2acc005f06850017c3204005f00010017c160c005f05230017c0b44005f01190017c06dc005f038d0017c0ea4005f02310017c07f4005f0c550017c268c005f06a50017c2eec005f01eb0017c1a3c005f02cd0017c2d5c005f00570017c0164005f00f90017c22d4005f05b90017c15b4005f001f0017c14c4005f05070017c109c005f06470017c00bc0063003d006a400be0daa002f8538800be186e08b6800fc003c003f0001000fc3204003f03ab000fc0464003f01b7000fc2eec003f013d000fc0e34003f0389000fc0ea4003f0233000fc08c4003f0c55000fc2104003f0bc1000fc05f4003f017b000fc2d240175) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc550018c003c006303a90018c009400630a5b0018c268c0063004b0018c00f400630b350018c015c00630c810018c0eac0063082f0018c0004006300070018c0e34006303890018c01ac006306870018c005c006304810018c079400630be90018c078c006302310018c0384006307b70018c03e40063005d0018c2acc006306850018c18c40063089b0018c0e7c006300b30018c131400630031003cc152400f301ef003cc148400f301eb003cc31c40fa1006b81d5801ae0e02006b81d4801ae007a006b8118801ae01c2006b83db801ae1566006b8342801ae0466006b80db801ae165e006b809e801ae1776006b83c2801ae1082006b8010801ae02ba006b8331801ae0e3a006b80be801ae02f6006b8294801ae0c62006b844980eb200970c550025c003c009703a90025c009400970a5b0025c001c0097038d0025c0e2400970ab30025c1a14009700010025c3204009703ab0025c20bc009702330025c2874009709a30025c25240097094b0025c250c009708a10025c1c0400970bc10025c2cd4009700570025c01740097002f0025c1a1c009700170025c199c009700b30025c131400970be90025c1204009707030025c1524009701ef0025c078c009701e50025c0e0c009701eb0025c1a0400970c710025c09140097095b0025c157c009707050025c142c009707e90132400be027a088a8012c001c004b038d0012c0e24004b0ab30012c1a14004b00010012c003c004b03ab0012c0ea4004b) (ReplayFast.packedGroup 0 0x63))))
def a19 : List (Nat × Nat) := [(15,0x6b032e15501c80c005f027c13a0840400104032011), (18,0xd605d02aa03f81c80c0040010407c011), (23,0xee07083501a00cf05f027c13a084), (24,0x3581abcba00fe072030017c084040010407c011), (28,0xd5e17e0bc03f81f00f004001c009e04501f00ec070037), (34,0x2aa05041740b6038813c08a04101f00ec06e011), (35,0x76a2aa071423c11004201c009e04101f00c003e011), (37,0x1ac0ba00fe072030017c080038010407c011), (39,0x2aa030010005e028011408203e018007c02200e), (42,0x76a35797e02e00ee05f02bc11c08404001e40e206e028013c082030), (47,0x73f07f03b01c20c004e81f80f0011), (53,0xd605f82e8155438a14107f03b81c20c005f02bc13e08404001c4082011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25862a80096150a00258018800960d0e002580d8800961902002584178009607520025811880096134600258012801fe007a007f8035801fe071a007f803f802be0cc600af8298802be107e00af863b802be114200af8347802be08da00af8365802be184e00af8108802be004600af8162802be05a200af8300802be0a4600af85898148200ff038d003fc0e2400ff0101003fc022c00ff003d003fc2acc00ff0685003fc08bc00ff0c55003fc2a1400ff0031003fc1a1c00ff034d003fc06c400ff093b003fc0e7c00ff09a3003fc0fa400ff0577003fc22ac00ff005f003fc1abc00ff0221003fc112c00ff08f9003fc08ac00ff021b003fc012c00ff007b003fc1a3c00ff02cd003fc2d8400ff02d1003fc228c00ff0523003fc2cac00ff007d003fc100400ff019b003fc06540e69007d81b4801f606ce07da803dc04fc00f701a704cd401ae001e006b8119801ae0756006b8000801ae1566006b8342801ae000e006b8117801ae18aa006b8542801ae0062006b80d8801ae0c86006b832a801ae107e006b863b801ae1142006b863e811b2009700170025c015c0097005d0025c02b40097056b0025c078c00970ac90025c2b6c009705dd0025c01ec0097007d0025c019c0097068f0025c15a40097059d0025c0a9409e1003180db800c6027a0031833a831ca004b093b0012c0e7c004b022f0012c2acc004b06850012c08cc004b0c550012c268c004b05e90012c1f1c004b07c90012c0e6c004b06630012c14c4004b0b210012c31dc004b0c730012c0e34004b068f0012c1a1c004b03890012c26bc004b0bc10012c00ac0d95000785598001e0d0a000780008001e001e000781d58001e0752000781188001e19020007862a8001e13460007800380096071a00258012800c614160031852d800c60062004b8025801ae007a006b859a801ae00ae006b802c801ae00ba006b8031801ae00ca006b8070801ae0f6e006b8035801fe0d0e007f800b801fe0cce007f85f4801fe0902007f8381801fe03c6007f80f2801fe0706007f8340801fe00fe00af832f802be0cc600af8377802be016200af81cf802be122600af81f3802be0a9200af8245802be03d600af80f7802be18e200af8057802ce0fa200b38404802ce0a4200b380b68148a016300e10058c08c4016300d70058c1694016306290058c01d40b2500af817b802be05ea00af800b802be122600af82a0802be07ce00af82e4802be0a9200af8347802be03d60c70803fc268c00ff03a9003fc1a1c00ff0017003fc00f400ff0b35003fc017400ff0667003fc1c0c00ff0383003fc1a0400ff05d9003fc0ad400ff02af003fc315400ff0a5b003fc015c00ff0481003fc079400ff0be9003fc078c00ff0231003fc038400ff07b7003fc03e400ff038d003fc0e2400ff0ab3003fc1a1400ff0631003fc226c00ff039f003fc02cc00ff04c5003fc2da400ff0549003fc2f9400ff01ef003fc0bc400ff01eb003fc089c00ff02e9003fc31c400ff0513003fc1a3c00ff07d1003fc008400ff02e5003fc0b9c00ff02cd003fc148400ff0b37003fc0f3c00ff02d10291401ae11b6006b850f801ae1442006b81c6801ae1566006b8342801ae03fa006b84d1801ae036e006b809e801ae0b06006b808c801ae0d62006b80b9801ae05a2006b8290801ae128e006b8164801ae0576006b8507801ae0d8a006b8447801ae0d02006b8183801ae0706006b8381801ae0556006b816c801ae05b6006b82b2801ae1732006b817e801ae10be006b847b801ae0aba006b847e801ae09b2006b85a982efa009700310025c009400970a0b0025c20e4009708db0025c287c00970a210025c001c0097038d0025c0e2400970ab30025c1a14009700010025c32040097000f0025c0eac0097082f0025c0ea4009702330025c0e5c009703930025c0e3c0097038b0025c315400970a1d0025c268c009709490025c27d4009709430025c0edc0097065f0025c1c040097004b0035c1a1c00d700170035c01ac00ff0b4d003fc24fc00ff0b1f003fc1d1400ff0bd3003fc0b3c00ff0523003fc11bc00ff0b73003fc0b4400ff0a59003fc017400ff0be3003fc1a3c00ff0809003fc172410a5006b81d4801ae0d0e006b8059801ae002e006b862a801ae14b6006b81c6801ae1566006b8342801ae1346006b859a801ae17d2006b802b801ae00ba006b80f1801ae0902006b8333801ae098a006b82a4801ae03ca006b8381801ae03de006b80f5801ae0706006b8638801ae0d02006b8347801ae0fa2006b82bd801ae0b92006b8290801ae0cde006b80b6801ae101205228025c3154009709430025c252c009709f50025c287c00970a210025c0e3400970ab30025c1a14009703ab0025c07f400970b2f0025c04f400970b1b0025c1ac400970bbf0025c1d14009705210025c0b44009701ed0025c2d7400970063061d400c618aa00318007800c6075200318012800c614b60031850f800c6144200318003800c6000200318118800c61902003184d1800c600960031801e800c6166a0031802b800c600c600318070800c60f6e00318018801ae0a62006b8283801ae084e006b847f801ae0c62006b844d801ae1202006b8243801ae00d6007f8343801fe002e007f8240801fe0c52007f803a8273200d703ab0035c20fc00d7038d0035c2acc00d706850035c2cbc00d705830035c046400d70bbb0035c2c6c00d703ad0035c148c00d70c3b0290400c600960031801e800c6166a0031802b800c618aa00318007800c6075200318012800c614b600318003800c6071a003181c4800c6156600318342800c6000200318640800c6075600318417800c60466003184d1800c600d600318343800c6002e003185f4800c60902003180f1800c603ca00318018801fe0cc6007f803c801fe027e007f82ee801fe1822007f8232801fe0362007f81a6816f200f303ab003cc1c0400f30057003cc00f400f309a3003cc1a3c00f30021003cc0b3400f30633003cc1c1400f30593003cc02840a51) (ReplayFast.packedGroup 3 0x2d8108800b6005a00af8015802be09d200af8365802be070200af80ff802be163e00af8592802be028600af8223802be065600af85e9802be02a200af8237802be105200af819e802be030600af83ea802be0de200af80cf802be0ca208b6803fc003c00ff03a9003fc08cc00ff03ab003fc000400ff0ab3003fc1a1400ff0007003fc08bc00ff0c55003fc2a1400ff0031003fc1a1c00ff0017003fc06c400ff093b003fc0e7c00ff0a75003fc296c00ff0949003fc1c7400ff089b003fc22ac00ff003d003fc20fc00ff0c77003fc14c400ff068f003fc228400ff046d003fc084400ff01a5003fc1e4c0e7100258007800960466002581d580096000200258559800960d0a0025800380096045e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8117800b618aa002d8542800b60062002d8343800b6002e002d81a6800b60362002d849d800b6073e002d8640800b6105e002d84d1800b60bd2002d83e3800b60f92002d81cd800b60c8a002d8331800b60a62002d8590800b60dde002d841f800b618ee002d8380800b61142002d81c6800b607ce002d8347800b608da002d81c4800b6111a) (ReplayFast.packedGroup 1 0x2d803f800b6004a002d8007800b60752002d8119800b60756002d8000800b61566002d8342800b6000e))))
def a20 : List (Nat × Nat) := [(3,0x6b02e803f81c80c0040010407c011), (18,0xd605d02aa03f81c80c005f010407c011), (22,0x6b02e803f81c80c0038010407c011), (24,0x4001fa0e1067831413e09d), (37,0x76a3579740aa814107c838419e0c504e81e80d8066028013c08a03e018008003e011), (53,0x1ac0cba5d02aa03f81c80c002080f8060011), (60,0x6ae2fc1740aaa1c50a083b81800be0578260108080038810402200e), (61,0x3f41f20e1067827413204f), (62,0x10007c839c1b00a7), (63,0x6b02e815541fc0e4060010407c011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2584fa800961136002581d680096073a0025800b80096059e002585f4800961846002582ca8009600da05f88002c001c000b0ab30002c1a14000b00010002c003c000b03ab0002c0ea4000b02330002c08c4000b0c810002c3154000b09a30002c0014004b01770012c05c4004b01750012c1a1c004b08490012c005c004b00230012c07fc004b003d0012c00ec004b06d50012c009400b3038d002cc148c00b30389002cc148400b302d1002cc2c7c00b30b25002cc0b2400b30b57002cc016400d7005d0035c018c00d7004b0035c1a3c00d707d10035c278c00d705fd0035c2d1400d708990035c22d400d701f50035c19ac00d703ff0035c21b400d705310035c07840dfd004b81958012e0696004b809f8012e064a004b84cb8012e1332004b81a18012e16e207cc8012c3154004b06d50012c07fc004b01770012c1a1c004b01750012c05c4004b03ab0012c06d4004b0ab30012c1a14004b03a90012c08cc004b03970012c0e4c004b09a30012c0e44004b06430012c1954004b064b0012c1964004b03950012c2284004b00250025c1a3c009705bf0025c30e40097005d0025c2d5c009702d10025c0b54009707ad0025c09fc0097028d0025c06c4009701db0025c31fc08d90025862a800960daa00258325800960722002581ca800960cd6002585908009607360025832c800960caa002583218009602e2002580da8009604660025811880096072e002581c980096071e002581c580096143a002584d180096027e002584cf80096064a0025860880096040e0025842b8009613320025829b8009603b6002582ca800960a1e002585928009604fe0025810a800960bbe0025803880096004e002580778009609e60b028011c31ec0047038d0011c148c004700c1029040016000e00058559800160d0a0005800080016001e000581d580016075200058118800161902000584d180016000a002381c68008e0712002380168008e166a002380128008e00ae0023802e8008e01c2002380458008e0c1e002380118012e015a004b82b58012e0d0e004b85648012e15be004b825f8012e0c52004b81108012e00ea004b85448012e1516004b8025801ae0176068e8025c1c04009709a30025c08c4009700570025c15ac009701e50025c183c0097038d0025c0e240097082f0025c08cc0097004b0035c148400d7004f0035c2c340a45004f81928013e027e004f858a8013e133a085a8025c08cc009702310025c106400970bc30025c0d3c009708fb02c0400b60466002d862a800b603fe002d85e0800b6163e002d8283800b611fe002d818c800b6062e002d81a5800b613b6002d81fd800b6085e002d80a8810c2004b00050012c0e34004b03890012c2acc004b06850012c3204004b000f0012c0eac004b082f0012c0ea4004b09a30012c2cd4004b00570012c0094005b05310016c1994005b06cb0016c1c04005b00a50016c1a3c005b0091029340096000e0025800280096166a0025802b8009600460025834380096134600258007800960462002581d4800960c1e0025846b8009601ea002580758009600ba0025862a800960daa00258467800960d02002581c1800960002002581d580096036a00258559800960d0a002581198009619020025850e8009607d2002582bb80096004a002d8439800b613b6002d83a0800b60bbe002d8167800b605aa002d8033800b6009e002d82a4800b60416002d8543800b6005a004b83e88012e0d1e004b859e8012e1872004b858e8012e097a004b84ee8148a005b000f0016c0ea4005b02310016c268c005b0b350016c015c005b060f0016c013c005b0a870016c0094005b08d70016c0174005b038d0016c0004005b02330016c00b40097004b02904019e07d2006782bb8019e18aa006782ef8019e05aa006783a08019e059e0067836a8019e0a9e006785388019e0f8e0067803b8019e0cd6006786118019e05c600678033801ae120a006b8286801ae0ea6006b85c4801ae05f2006b82cd816aa009703250025c04fc009709a30025c122c00970b070025c1e24009705490025c07bc009705230025c0e04009701eb0025c0d24009707230025c11d4009701af01a7400960466002581188009602f600248016c003c005b03ab0016c3204005b07010016c0c94005b00010016c04fc005b082f0016c08cc005b02310016c3154005b0a1d0016c1f04005b0bc30016c0094005b034f0016c265c005b04570016c210c005b05eb0016c26840dfd002581d4800960462002584d180096166a0025802b800960c1e002581198009618aa002581068009602fa00258335800961692004e8011c003c004703a90011c08c4004709a30011c183c00470ab30011c1a14004703ab0011c320400470b8f0011c1a3c0047001f0011c16140047055f05444001e1566000783428001e0002000780078001e0756000781d48001e0466000786408001e18aa000784d18001e000e002381178008e150a002380d88008e0062002383438008e002e0023803f8008e005a0023801e8008e0116002380358008e071a002380128008e072a002383228008e0cc6002382988008e107e0023863b8008e1142002383478008e08da002381668008e0d96002386138008e0422002380118012e189e004b81628012e0f26004b83008012e08fe004b82748012e03c6004b828f8012e0a42004b80f58012e0c0e03808012c01fc004b002d0012c00f4004b006b0012c0e34004b03890012c001c004b01010012c003c004b03a90012c022c004b00250025c08cc009703ab0025c000400970ab30025c1a140097022f0025c315400970a850025c00c4009706870025c0d34009701b10025c24ec0097039f0025c08c400970c810025c268c009703e90025c15dc009708ab0025c017c009706af0025c01ec009702210025c112c009708f90025c1a3c0097022b0025c086c009702cd0025c012c015f0b610057c0b14015f02d10057c0b4c015f05230057c14a4015f016d0057c2204015f05210057c238c0a4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x59837f8016603d60059816880166128e005980918016617320059811580166044e0450801dc2cd4007700eb001dc31540077000f001dc0ea400770005001dc296c00770007001dc2acc00770685001dc000400770c81001dc0eac0077082f001dc08cc00770231001dc292c0077094b001dc250c00770873001dc276c007708a1001dc1d1400770927001dc00bc007702cf001dc0b5400770687001dc2aa400770017001dc2fa400770c23001dc142c0077006d001dc01bc0ca50025859a8009601d60025862a80096001e002581d480096000a0025852d80096000e00258559800960d0a00258000800960756002581188009607220025832180096188a002581ca8009610e6002584ed800960d0e) (ReplayFast.packedGroup 2 0x9f09a30027c1204009f01e50027c0e34009f03890027c2acc009f06850027c04fc009f03250027c013c00d705230035c0b4400d709470035c1b1400d7022b0035c07bc00d704510035c31c400d704710035c0d8410b90059838080166071a005980da801661566005983428016603fa005982c1801660f4e00598352801660a46))))
def a21 : List (Nat × Nat) := [(2,0x6b02e815501c80c0040010407c011), (3,0x35817401fc0e4060010407c011), (17,0x358155038a0c005d02d810004101f00c003e011), (18,0x1ac0cba5d0072030017c08002080f8060011), (22,0x17e038a0ff072038419e0be0578274082031), (29,0x1ac0ba00e406002f810007002080f8060011), (37,0x1c80e106282e81640ad054827813a099), (39,0x32e1740aaa13a08803fc1dc0e4070837818a0be057826411c088042014008203e018008c02200e), (44,0x1970ba055509d04d81fe0ee070833c17c0af04f821008203e), (51,0x1abc2f817807e03e019e0c504001c00be04f022810407c030011007c02200e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8a30023c148c008f0a390023c3134008f0b950023c2a9c008f03690023c0d441175003d809f800f60cea0c10800bc3154002f06d5000bc005c007b022f001ec2acc007b0685001ec08cc007b0231001ec268c007b0057001ec0174007b08d7001ec011c007b0aad001ec0834007b0663001ec19b4007b0c39001ec04fc0d1d002780da8009e18aa002783218009e16420027861880e6a004b01b50012c04f4004b01190012c15bc004b04370012c19d41121000580038001615660005834280016000200058007800160756000581d4800161902000581cb800160726000581c78001607160005862a80016000a002580128009e02ee002780b88009e02ea002783438009e004e003d801e8013e169a004f84fa8013e1286004f801d8013e072a004f802e8013e0722004f81c68013e0186004f816481482004f03a90013c1a1c004f00170013c3154004f0a5b0013c287c004f0a210013c2acc004f06850013c268c004f0b350013c2fa4004f00570013c0174004f00630013c0194004f01e30013c1204004f06670013c0794004f07030013c0e0c004f06810013c0ac4004f00270027c0e34009f05230027c278c009f05210027c0b44009f06c50027c0b24009f09a50027c07bc009f01eb06384009e0bb2002783438009e002e002781c88009e0c96002781ca8009e0cd6002782458009e0a92002780f78009e03d6002786388009e0d1e002783e88009e17fa002780138099a007709a3001dc005c00770667001dc1c0c00770383001dc1a04007702f7001dc0bd400770c55001dc09b40077026b001dc295c00770809001dc2aac0cdd00258002800961902002580078009607560025841780096072e002581c980096071e002581c58009618aa00258012800ee03fe003b801e800ee169a003b84a1800ee0e0208448012c3154004b000f0012c0ea4004b00050012c296c004b00070012c0004004b03ab0012c08c4004b0c810012c2cd4004b00650012c0384004b00eb0012c00940077003b0027c1edc009f004f002cc14c400b308ff002cc226c00b30873002cc276c00b303ad002cc0e7400b302cf002cc2a0c00b300590030c1a1c00c300170030c2fa400c30c230030c2a2400c3006d02fc401661136005981d58016613b6005981ce8016605aa0059843980166075a0059816780166156600598342801660b06005985c7801660a460059834780166128e005983f182772009f003b0027c0094009f038d0027c0e24009f0b350027c0194009f00630027c0184009f005d0027c015c009f0c550027c003c009f03a90027c0014009f0a5b0027c0004009f03ab0027c001c009f01b50027c3204009f082f0027c08cc009f09a30027c1c04009f00590027c1a1c009f00170027c199c009f0be90027c1c0c009f01e30027c0e0c009f06810027c0bd4009f004f0035c1a3c00d700210035c01e400d702cd0035c182c00d707050035c137400d705290035c228c00d700a10035c138c00d70a8b0035c276c0ea1) (ReplayFast.packedGroup 4 0x2d863e800b6114207348015c0e34005705230015c03040a41001780028005e045e001780008005e001e001781d58005e000e001780da8005e1566001783428005e1902001784178005e0872001780138005e071a001781c48005e0056001780168005a005701b50015c315400570a750015c30c40057094b0015c198c0057071d0015c03f400570a690015c1e040739001780078005e0756001780008005e000e001780028005e004e001781c68005e1902001781198005e105e001785598005e0d0a001781178005e004a001783438005e036a001781168005e07520017800b800ae0202002b807e800ae008e002b847f800ae007a002a8023c0004008f000f0023c0eac008f01b50023c3204008f08730023c276c008f0a490023c3134008f028f0023c03040a41002b8347800ae059a002b8343800ae0756002b81d4800ae0466002b8118800ae1346002b8106800ae0cc6002b80be800ae02f6002b845e800ae008e002b802b800ae0056004f85b08013e18a2004f81688013e134e05228023c1614008f060b05454005e000a001780038005e001e001781d58005e18aa0017800b8011e0a620047847f8011e155a07c6800bc003c002f03ab000bc0004002f0007000bc0014002f0027000bc0e34002f0389000bc3204002f0233000bc20bc002f0ab3000bc1a14002f022f000bc0094002f0687000bc06d4002f043b000bc0ea4002f00170023c00f4008f068f0023c0b34008f0b590023c0b44008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d80da800761566001d8342800760752001d811980076007a001d834780076059a001d802380076071a001d8291800760a42001d816880076003a004f85ac8013e1552004f803182692008f022f0023c06d4008f0ab30023c1a14008f02330023c3154008f03910023c190c008f03950023c2284008f09f50023c226c008f0a690023c1cd4008f00fd0023c2b740739002d8003800b61902002d800b800b602ee002d8343800b602ea002d80b8800b6001e002d8015800b60caa002d8007800b6000e002d8640800b6002e002d80b8800b602ea002d80bb800b60d0e002d8015800b60c86002d8002800b6045e002d8000800b60756002d80da800b61566002d8342800b60752002d8119800b6007a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d80fa800b603f20446800ec001c003b0c81000ec005c003b0175000ec05c4003b0177000ec0014003b0ab3000ec1a14003b0001000ec003c003b0233000ec3154003b002d000ec0074009f03110027c250c009f05310027c03f4009f089b0027c29a4009f039d0027c06c4009f034d0027c1904009f03e5023d400760d0e001d8117800760756) (ReplayFast.packedGroup 1 0x9f0c550027c0e44009f03950027c1f1c009f022f0027c09f4009f02830027c2f2c009f0c7f0458400b60576002d82e7800b6111e))))))
def a22 : List (Nat × Nat) := [(2,0x35817401c80c0040010407c011), (11,0x35817401c80c005f010407c011), (14,0x35817401c80c002080f8060011), (18,0x2000ff077038419e0c505f02bc13e09d), (19,0xd6065d0e283fc1c80e106782f8102041), (21,0x1970aa81c506002e816c04101f00c003e011), (22,0x38a13a07702d81600af04701780b003e01e00ec06e02000f806803200e), (29,0x2e8155438a11e05d02d80e004f02080f803e011), (30,0x2000e4070837819e0c504e826410804f), (35,0x3581974ba05550e283fc1c80e10678210102041), (39,0x358197438a0ff07703841b20d005b02c015e09d047021010207002080d8058028)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1655 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1655 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1655 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1655 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1655 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1655 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1655 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1655 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1655 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1655 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1655 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1655 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1655 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1655 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1655 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1655 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1655 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1655 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1655 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1655 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1655 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1655 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1655 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1655 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1655 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1655 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1655 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1655 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1655 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1655 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1655 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1655 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1655 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1655 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1655 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1655 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1655 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1655 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1655 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1655 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1655 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1655 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1655 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1655 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1655 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1655 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1655 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1655 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1655 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1655 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1655 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1655 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1655 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1655 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1655 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1655 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1655 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1655 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1655 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1655 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1655 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1655 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1655 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1655 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1655 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1655 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1655 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1655 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1655 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1655 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1655 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1655 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1655 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1655 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1655 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1655 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1655 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1655 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1655 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1655 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1655 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1655 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1655 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1655 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1655 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1655 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1655 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1655 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1655 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1655 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1655 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1655 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1655 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1655 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1655 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1655 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1655 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1655 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1655 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1655 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1655 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1655 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1655 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1655 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1655 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1655 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1655 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1655 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1655 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1655 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1655 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1655 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1655 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1655 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1655 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1655 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1655 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1655 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1655 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1655 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1655 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1655 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1655 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1655 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1655 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1655 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1655 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1655 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1655 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1655 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1655 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1655 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1655 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1655 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1655 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1655 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1655 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1655 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1655 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1655 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1655 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1655 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1655 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1655 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1655 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1655 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1655 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1655 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1655 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1655 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1655 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1655 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1655 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1655 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1655 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1655 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1655 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1655 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1655 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1655 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1655 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1655 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1655 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1655 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1655 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 36, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1655 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10596) : outRef i%2≠0 → outRef i/2<1655 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he83_124 : i<7936
    · by_cases he83_103 : i<6592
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
          · by_cases he98_100 : i<6400
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · by_cases he101_102 : i<6528
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
                · have h := routePg102 ⟨i-6528,by omega⟩
                  rw [show 6528+(i-6528)=i by omega] at h
                  exact h
      · by_cases he103_113 : i<7232
        · by_cases he103_108 : i<6912
          · by_cases he103_105 : i<6720
            · by_cases he103_104 : i<6656
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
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
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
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
        · by_cases he113_118 : i<7552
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
          · by_cases he118_121 : i<7744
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
    · by_cases he124_145 : i<9280
      · by_cases he124_134 : i<8576
        · by_cases he124_129 : i<8256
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
        · by_cases he134_139 : i<8896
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
          · by_cases he139_142 : i<9088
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
      · by_cases he145_155 : i<9920
        · by_cases he145_150 : i<9600
          · by_cases he145_147 : i<9408
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · by_cases he148_149 : i<9536
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
          · by_cases he150_152 : i<9728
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10596 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10596 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10596 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10596 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10596 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10596 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10596 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10596 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10596 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10596 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10596 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10596 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10596 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10596 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10596 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10596 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10596 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10596 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10596 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10596 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10596 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10596 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10596 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10596 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10596 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 55, newAt (1600+i.val)<10596 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1655) : newAt i<10596 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
