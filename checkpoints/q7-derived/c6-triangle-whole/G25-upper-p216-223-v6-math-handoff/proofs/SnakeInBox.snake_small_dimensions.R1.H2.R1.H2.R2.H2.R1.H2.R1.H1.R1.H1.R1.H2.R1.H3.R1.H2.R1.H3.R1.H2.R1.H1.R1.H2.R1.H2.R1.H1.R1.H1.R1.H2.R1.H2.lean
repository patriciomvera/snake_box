import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0xd9d1ca97425c596de5a70b8907407f106c41a46e91d3471497125b69698a192874a1596d65a530f4c460d5c35530fa5a42ebca0f28801ea2850a1020444061540547157c1d10730551152454807201c70c9c326108440f106c12a104040c102c1270c602d20b4c2cf0b3812304781bb else (if page < 2 then 0x5fdd7e92f88bf25a357b92fb08b122d08af5a008b822c168322cd6d459fe5f90dc437058d417439e8e773a2d31839e54614c365f797b65d49724c504768c4b97da5d397209db2770a2741dca2220e884621b112197ae5e0974a5c796e65a941ba5df97465c696a041d47251d10da51cd else 0x6b29ac96ddd86198b6628982a60497fa5f597a65dc973e5c196ce62c989e609980e5fd97d25e8976e5ce97025b255ad57855f18bf989a60297f25f3979e5da97365bf96c57eb62d549752994aa49f928a463519b987660697ea5d8972e5bd96bce9f3ad0e9e3ac0d863654d855b917bc)) else (if page < 5 then (if page < 4 then 0x84fe0405625590561a062564d58f56495877c954b552e94b252e54bb52cde997a9e22f89062ae733dccd6eede167989fb48229f6b82e5d43814dcb972e2058815605472d5fdd710dc3d7d05f426e89ba17ce9b9f7cd9b9e7af9c3774e5b8876a1b837519d456b59ad37241c8d7109c34 else 0x8e263888d025898c2e31294262d293b656f89d24c395b21a3869a15c93f24fe94ba0f583ca0f483f251c93921018402542939e01f930a01c80a64b880b252a7b4decc92de4e392c5ed193da4b4937171a5de9774735a4c96f09bc0926562858c64896ce6483920213a85061368522138) else (if page < 6 then 0x53414c2668912242032105a812c04a49210494116998265791dd60765d996b657993e64f191f646d90763498c862d989561bd81c601d7f05f7d7c35e6569a58015bc4f7934f4a411e2468d08440c8fa13ae4c582fdca2f26b48dd15d04280dcc2eb082817b957e560958659196563ec else 0x925256d95ae56e95aa5417c41f11946252c946e517580a0e58b060cb8f260d58aee006897dff08d75ffd8965ef17c39f0d8ede34a6c9a1d08731f097c15f027291c896de9b786dc5b7b6b01918642d63f6298a2e49d8d7749c0bdc460cbc45174bd045f10314fb816905a10223ef814f))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x40904263498726109854ba9237444d8575cad8a35fd57b65ed56d1015819259f192d64e63c654ea35a515d96765666569956654994a64f993a64d993264900b9b6871ec26e306dd9093be4c58c349c02708f434124f3e57795e64395f1f6da651f95ca5718756496875e49595c21d6 else 0x7769c1c813642f90d64157d702a081e24d675a9bc7942e32f707dbe2864e3308cd23328ec1be7770a43090c9d66759dd18744a1b70221288998500f91ca244400ded6023634f848a2cf8c8c50361da65a58c8cf27d5d99a3da41c600a22b534a8191898e6582768c1a304dc7d71f2528) else (if page < 10 then 0x8cd9bb67ebdbad764d18a7a6e0338d661ec6d7db618a0db638f09a1c5df53c1063495b0eb1d69098d5ea56d15a81400f4e0a583e00a554dc085c21a125c4f912284f71460234085838009a03aa08823f98fbdd6b7bf5ee57cbe195942826c7711ce8910a2e19049b476ffe1c574b6474 else 0xea250161d22b01ff40777204fe20cf41db04da6621fdd79f10884db82d04dc3c8c9d2771a3ac3bde1927bb57a859f572c5b4923944557f6514d2ec5e950ac5ac82840dba0dc1a217cc8f523fd8fa62ea10bdceb8a1016e34410470e981483f9d4d00df90650c5499641781b38c7e2cd)) else (if page < 13 then (if page < 12 then 0x119c4950a61181051501049d5274679d9ea73e822e1b7973e6c382867b50b13139533e27903615589875278512f87b42ba0d8e65b3f8c93d27a84893d8435f0a8907b41e81a8476d6b361542b71dfdb0f3aac0be1cf12876c0a3a475d02941b84196997c2180e09cac01d07c60ae008a else 0x5c990004218b691fcd31c309037a348cd26030028c0f547184460238800d2551f7c84808309e746a86c11d4420f46bc3cc0cd0d4025c86902535e843aa9bab3a9cb7044a65026ea548c89985b71678a7587820f63f9849012f43c0045cf043be0b8f0904ffc35c15590d04b7225d84e3) else (if page < 14 then 0x3d09c1861c640e8d44e968e3c4a501e62ff95d23070bf5d6d11322e84ca215190f53291332399906434919acb0138b0cf3239d9c43ed1a29366998387099ef205895c116896d09b44741be84b6115a42d7a5e321254e5755b8d4de8ba43c90fba30804e2554039cb5b7d8133d13ece9b else 0x2fbe0857ba86b12d208375255f7923a007c23c8d5c03104b5763881e3dc132414f53d922a93d741546c46a1ce64459a2392eacf877f61a326371c29675e18470a19dd6789c6d24199e465f147c6fc409214105402de0bd840cc9d1607c83051fcf9275ec3d409d0ed251f96965a41cae)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x56fa27a1a2df93135e01e55c904c69a1d686e922a531a622828a4f9657fcf947bee2a45f10b97638992b13f265901b40f003606d91290ed110fc455124a0e62184f020e14f2414a46f65c3ce3f10ec6891c7409f067cbca2de43eb2c8ce672fd86c7209c46008ec3f321307a41af8324 else (if page < 17 then 0x69b618b8f365928ca5e0992b9a3e8ade3f4239597f7de9fb038c1fab963c5a4174de54939a0fe78e9d27964202e86300248d1e0b37b625138beda4e857a4f86f4190993e615f949a535856651057ca38a3e4d3f599964142f8dd5269bcb672fe0e371e49aa60c221de8dd187947da24f else 0x3b940ad0729cc566a5a4d0c8d7570b1609958886743ff58d48b7533b611131f70908c002a54d6153d9980ae420b6b7d4e70faa3b4308db971265cf372c17423a8c21e923d03557ae0743aa0e6390cc871991c67342d4b600d4ce9201054d75ec042b66f1eee8b7008e0e4a3e13e20f85)) else (if page < 20 then (if page < 19 then 0x6f957f34d51e4603bcf48043ce4e31459112d19e6c653a37f69ad0a13a5c34a6145fcd021237e71fdb9854f5571012c17326a8b866d41ed508e9d537c691b78ae1e1a725c60747de32835b9ff77fd99f541e415d397ca503e642ec93062d6626a10777880938b9d85301e986e8f314db else 0x58b11893d7ce421ef01461ff1fff1e007691ae48627e10f2a5965a2d0af5a1e10f86ce7bdc8097e0d167567c39902c63dd81cc79012c445c1cf874302190924bc9464689dfd681d62f57f28d512205fc83d49fde3085a8568a0182423d0b60bd83756fa17cb7f41fcf3dbd9d967719db) else (if page < 21 then 0x139887d1bbd981271033b142556082f5a1288e94b07eb867c6c05da34f559828da602472199d159560b22ea0b411c80e89860c6af3a207240e34b820f6e30e837612f8c91caa850daf14c25e4f0d09568365d12d6e50d91075cb435245ee07b6883882818667e0046a2389d1a0be87b7 else 0x8065d1568e883583362ee82edd636a9e0db5c263fa67dda2c096df977e760847dbca76834624a03b046e116d46e0a48ba2534d5ce8878055570ce7b050468c5711f6c58b55c50d160708f544660c0d70e3b148731c68c14663c7a92031a565efce7002dcb6366c94b15db5a1f7dcd583))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x16e85db2288f0b1ecc71c203d3353e188a020c887282009eb48f0db91f0058a065c7ab4338e341ef8e5a0b207c50ce884521ec8ca1ef487447e07c72060f560ee8961157019a3b20d753458d3934cd23e07809b145e0f573d54d320654f583b387cd0bfd14b1ca02f54bdc0b60849b21 else 0x80e488f027076a1c587771e687961de082639007681ee44630bd07d020d07ac13847ba27344985fc8b8d1bd46cb1a288691e117c9124c54604bc0a31db876f1dc011b1dc47721de87a619bc4d31dec13f1e140b908c08c661642c41140758092c81d2314a4e11e88023de45d925c05bb) else (if page < 25 then 0x174464218f065019806631804664166c65d595c6122a84dc542a92cf374d1f24318f108ff202611cc9bf26449d4428cd1b78a44ba4d38d792f18a353450b321630bc32d909d912fa3a97f6ce5e3974e6544c8b8739d04d121687a51c9c7d145648901f307061e8827980d07564168868 else 0x2a50a44368d10843f8fdb3f54fd060dca5331b8a7336d491e37d18406521845649983b2a49230489521d4861211443d10d644190d3870af32b94adc59d9674599cc9c4b04e035bf16f35988ce83394cd63334cc833056c95ac4dfd4b7ce1f388ce1164cd0f143d4c8c442c5b41920620)) else (if page < 28 then (if page < 27 then 0x304edf2ce186c04198627f450343b64f471fbc0e051b42601301d1680a0e9502cd182060c81c1e399e666d07f61f9c83b1eec800201047e2965a36911805c4f68f5c6054a68199888005f18c733b4667656111260d96d033b8e2a2bf15344b9d111613995793d6448911e4495cb9536 else 0xedc0ab65b8514494218e09505dd237cb7a18980a011b197242dd2e50e708603b2a4ba8614b6a77502e452dd15565d450107d133f6b8c3b12d502441efcec2342473a1c9451338d481423687a31e6c76502a8e6e65c5b521d9c1ab3d6484b11b58ef5b5c0ae141997465c197302e0435) else (if page < 29 then 0x1d3066200051413af4ed31ca472a1d5c24a09546d117622e645601a00685ff11cc605e20347da1995dd74289dd81fc511f1d1514051c05a0213c853211c7375abc8637784d3620388151f207c91f286d21f586df469c3d03b40d31432c5f5458c841463e2655a664442f491571c889b4 else 0x26683d81952)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x965e597641a597965e597965e597965e597965e5972c4e597965e597965e597965c3a8965e597965df022c0a597965c2161b88ab8965c7be76c6597681cb9777a621224253e80001f47635dd4a2adc0371d047a037f84c576ece5d89a878e34bc73c7b48d6b017026a5f2d8d67621d35 else (if page < 2 then 0x115a597965e597965e5977cca597965e597965e597965e597116a597965e597965e597965e597965e597965e597965c13414a6597122a597965e5970282597965c66a965e5977c8a597965e597965e597965e597965e597965e597965e597965e597965e597965c130965e597965d7bf else 0x81190c9965e597965e597965e597965e5970e1a597965e597965e597965cc91965e5971e36597965e59712ce597209e597965e0cf965e597965e597965e597965e597965e597965e597965e597965e597965e597965c2f5965e597965e597965e597965e597965e597965e597965e597)) else (if page < 5 then (if page < 4 then 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965de56965e597965c54c1baa59732f25971e8cfd02c165977c8c150965e597965e597965e5978362002965e597965c6f6965e597965e597965e59711ae597965e597 else 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597) else (if page < 6 then 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597 else 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597 else 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597) else (if page < 10 then 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597 else 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597)) else (if page < 13 then (if page < 12 then 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597 else 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597) else (if page < 14 then 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597 else 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597 else (if page < 17 then 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597 else 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597)) else (if page < 20 then (if page < 19 then 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597 else 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597) else (if page < 21 then 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597 else 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597 else 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597) else (if page < 25 then 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597 else 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597)) else (if page < 28 then (if page < 27 then 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597 else 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597) else (if page < 29 then 0x965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597965e597 else 0x2597965e597965e597)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0xec05a02b005f602f01680ae5211f94847652119948447480c4052009ce037017809f7017809c00f9c06e029013ee02f014809f08084032011c202100e8046100f80740231f08ec7c2331f088df00f806c02f7c04201f00bc201f00d805e3a1198e8446100f80740376c07601f00df601f00d802fb00e806c017d807c03a01b8c8447081640420198403e01900bd701b807c02fb807c02e007ae03700c805f700f806402f840a2021008d1008803c01b880bc02200f8403e011007cf017807c01f3c05e00f003de01f007801e780bc02200f9e01f008803ef00f804401f7804401e007f804401e007bc02200f005fc02200f005ed02680b401b880b402200d9a02d00e8036d00e803400b3405a011006cd00e804401b6807402200db402200d002da011006802f1014804401324052011004c900c8044013480640220099202900480169008802400b48044012007,0xa700a430a160a0009ea09d409be099009620935090708da08ac087e0851083b0825080f07e107b307860770075a072d06ff06d206a5067806620634060705d905ac057e0551052304f504c8049b046d043f041203e403b60389035c0330030302d702a9027c024e022101f301c50198016b013e011100e300b50088005a002d0000) else (if page < 2 then (0x1f40c205d02dc081e40c2059f20590248067c81840b2019f206102c8127c81840b2055c205902b806708144092011c2051026804688134092011c205102681270814409e011a204f02480470814409e049a204f02680470814409e04da204f02681269e12fb604f025802f5813409600bce04f024811e6812408a005fe03f017807ff01b80bc03ffc07e03b00fff01f80ec05ff80ec05e01ffe03f01d80dff01d80dc05f3b097cec25b3b08fcec23b7607b01d806eec0f603b015dd80ec05601b9b84be6e11f9b84766c07601f00e006e032013005a6c0b601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02f880b4052011c405e029008e202f0168047101780b40532f096cbc2532f08fcbc23b2f08ccbc223880bc0560279684a65a11f9684765a111da02d0128037101780b4057ac07602f015f602f015802f580ec05a02b,0xa390a0b09dc09ae09800952092408f608c8089a086c083e081007e207b407860758072a071406e606b8068a065c062e060105d305a50578054a051d050704f104db04c50496046704380422040c03f60392032e02ff02d002a102740247021a01ed01d701c101ab0195017f0169013c0126011000fa00e400b60089005b002e0000) else (0x1920990448216a4132089042e482641120878103e81e40c37f0bcdfc2c37f09ddfc26f7f097dfc25b7f094dfc23f7f08edfc2337f088df42f37d0b0df42777d09bdf425f7d096df42537d08fdf423b7d08cdf4223fc0f605b01dfd03d81ac077fc0fa07b01dff03e81ec0d7790b0de426f79097de425b79094de423f7908ede423379088f903b81a40b30207903b81a7c81dc0ae037f207703380dff81e40ee037fa06d02680b7e81b40d602df206902480a7c81a40ce029b0853ec213bb084bec211fb08476c2119b08447f817c09e01ffe06102f807f0817c09e01fc205f02b807fe817409a01dfa06102e80770817409a01dfa06102e8137e81840ba055,0x7f507c60797076807390723070d06f706e106cb06b5069f06890673065d06470631061b060505ef05d905c305ad05970581056b0555052704f904cb049d04870471045b0445042f0419040303ed03d703a9037a034c031e02f002c20294026602380222020c01f601e001ca01b4019e01700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x2fc1760b704ffd02f81780bb05902a8135f60bb04d80efec1760ab01ddd82ac13603bfb05d82ac137f60bf05d80eefc1760ab01dfd82f417603bbd05d826c077ec0be05c02dc1640a604b7b82dc12e037f705b829c06f6e0a704b80defc16e0a701bfb82e416e037b905b825c06fe20b10548247c41620ad048f882c415a0a9f105882bc153e20b105782b6ec15e0ab045dd82b415608bb7057829c10fc20a104c82478414209f048f0828413e099e1050827c13b4209f04e8267841ba0a104eee827413608da104f8274137b609f04d822eec13e09b045ed82ec13a09bdb04f82741377609f04e826e7c13a09b045f08364142099d905c82641134209904a8226fc16e09f04beb82dc13e097d704f825c10f6e09f04b821f5c16e09904bdb826412e087b704f826412f3e09904b821fc41a20b1048e88284122089d1050824411b9e09f047821f3c13e091047cf824411e087dd066827411b9a0ad04e8236b413a08d042d6824411a085cd04e82341179a091046822f24152099044d48264122089,0xc0e0bdf0b890b5a0b2b0afc0acd0a9e0a6f0a400a1109bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xff07b835c16ff20f706b82dfc41de0e9058c041fe0f1077f883bc19e0afff07883bc15ffe0f1077833fc41da0e5056f883b41ca0cdfd07883b41cbe20e907282a7c41d20e5064fc83c41d20e5e106e8344143c20df06c8287fc1be0cf04fff837c1b60cfff070837c19ffe0e106f835ff41ba0cd04eee835419a09de106e833413bc20dd06a8277f41c20dd06af083741aa0cdfd06e836c13bc20dd06d8277f41c20dd06df083741b60cde106c8324133f20e106c8327641aa0c904cf083641aa099e106c8354193c20d906b8267e41c20d906bf883841a2091f10688324123e20e10688327c41c20d1066f8834419a0c9f1068833c123e20e1068833fc41a20cf064f8834419e0cdee06f034019e0ca047013b7c1a20cf027e8833c18e04fdb067832c117b60cf066832f5c19e0c7043e7832418e087d7067832418fca0c50428117941aa0c5022f2835419a0c5e5064831410bca0d506483179419a0c9062ff82fc15e09fff05f82dc13f7e0b7057827ffc17e0bb04fdf82ec15e09f,0xbe80bb90b8a0b5b0b2b0afc0acd0a9e0a6f0a400a1109e209b309840955092608f708c80899086a083b080c07dd07ae077f0750072106f206c3069406650636060705d805a9057a054b051c04ed04be048f04600431040203d303a4034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0xe805400b900a8017a01900aec0277009cb006802e2809400b2803400b500680163009d801780178b1c0f611abf8a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f481a7940cbc2061df02fee8177640b3ae057d502ae88147240937e03fbd01ed880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e6c037320199700bca8056440231e00f8d006c5802e240130e00785002c041f20f1070c041fa0f1070c041fe0f1070c041fe0fd078c041fe0fb07bff83ec1b60bb,0x624060505e605c705b505a30582056105410522050f04fe04ee04d604be04a80492047c04670452043d0428041303fe03e903d403bf03aa03950380036b03560341032c0317030202ed02d802c302ae02990284026f025a02450230021b020601f101dc01c701b2019d01880173015e01490134011f00ef00bf008f005f002f0000) else (0x1d20e5062fa83a41cbda0e9072f583979c1cbbe0dd06dea831412bb20d504aee83641abb60d7db06aeb8357501980c80628210089fa0bd04efe82f415b7a0ad04efe82f41777a0bb04ede82ec15bf20b904cfc82e4153720a904cfc82e416f720b704cdc82dc153e80bc05c02c8148094bd04adc8256f4173720b3e505282179415a0a5e505482975413a095d504c825674132095cb047822e3c11a08bc7044821e9c1120878f044821e2c10f0e085fa07903af7039ef033811fb81a40cfdc0ae017fa03d016fa02d00efa03b016f901c8067c80e4053c80a4033e4072037e406e019e406e029ea025ec06e033b404a005a404a005b4052025ac0475402a005,0x7f907d707b50793077e076907470725070306e106cc06b706a206590637061505f305d105af058d056b05490527050504e304c104780463044e04390424040203e003be039c037a03580336031402f202d002ae029902840263024f022e020d01ec01cb01ab018b016a01490129010800e800c800b4009400740054003400210000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0xe405a02b015004401200500180096903901680ac0540095e40e803c01c00c80480149481d007803801900900291903a00f007003201200523a07401e00e006402400a6362fc82b805d7e8ba20ac0165fa2e882a0051c08dda0e00306b0343833809dcb0e2e0e603370236c83680b5b68d620d402a6d835783500a9ac0d0e0cc0265540450210014004aa808a043002800da20cba0c802476907e03e00f8078ed60f803c710175c401d71016dc401b76b07f01fbb583f00f9ac0d13ab8d0fa20cbfa18cbb8d8bf78d0bf37e8ba77e0ba3698aff55010c0840030013981ac0c8063821ba819c0cc065822a3005502480e00320160044e80f403e01e00ec05401aee05f02c015e0a60477141ca0cde283941930007883b01d00d0057c7809e03e010007c0340168f017807c02000f806802d6004001840bc05c02800825c06e01f00c005e02a0135800c205e02e01600a0020bf01fc0f4076037017807d7e04001fc0f407602f00fad007003481980c80480146f02f814009f04d025b981ac0ce063821bd41ca0d5fd07a8397e41ea0e5e50628297d41ca0c5ed0728297b41ca0c5f50768397a41ca0a5,0xd440cd50c8b0c340bdd0b860b2f0afd0acb0a990a670a350a0309d1099f096d093b08fc08bd088b084c0827081107fb07e507cf07aa0785076d0755073d0725070d06f506dd06c506ad066e063205f6059f054804ff04dc04b9046f041803c1036a031302bc0265020e01b7016e0132011000ee00cc00aa00880066004400220000) else (0x1800b105702b0150090e8068032418c0c40447d03781b80db065026bfc1f40f6077037817d0007f83e81ec0ee05f4001fa0fa07a03b0179c00d906b03501900989401a00600290130023801ba0da06a0330139f80e006e83681a80ccde05f027c1340960476802c012208e0460222000f107703b01d00d0f107703b01d00d00587403601a00c906202236017009904b02501110007083781b00d00504001e20ec07403401610007883b81d80d00584001e20ee07403401610007c83d01d00d805c6c02e014009904a02230014209e04e02601210007f83d81dc0de05f4001fe0fa077037817d7c0a004f826812c08ede050027c1340960477602f01600ad0520233b01780ad0550290119d80bc05802b41540a4aa801f008803c009d58e0607d036819805bd00e070007d03a01ac0760300168093a01b00d00648318189e20e505b82bc1532c02680f006002d0150093601700a004c825812955005e01f0078013880b3f106782f815e0aa053027e000fd07a03c41b80ad8003c41dc0e506282c25c03e01b80c005e02a014803ba01bb40d4066032702358f1018a045b4c09c00e4001f00e106e03501a00c80500263301380900468228109c00de06002f813e09c04d026012c0209700f806e03001780a801c007aa800a0030013c41d80e8068033c15e0ad8e01840aa03b00f8076aa0214014006f407603941920c4054eec357c001fc0f407603700f8070037019009802d0007f03d01d80dc03e01e00ec05401af406e01f00f007603001780a804c01aea06d033819608aea06d033019608afe07c03dc1cc0d6,0x123d11f411ab1162111910cf1085103c0ff20fa90f600f170ece0e840e3b0df20da90d5f0d150ccb0c810c370bee0ba50b5b0b110ac80a7f0a3609ed09a4096509190901089e0855081907c20779073a072406ce0684063a05d60597057f055c053704c6047d0400039c036a031402ca0298024f023701ad013000b40078003c0000)) else (if page < 10 then (0x3c41dc0ec0740384161d00b805802a4148087d805e82dc14009f04cdb82c01520a404c821fb817c0af05502a411d7803e81e40c2049014f883941780ad0550247f41aa0a004e826bf81f00f707302db9816c0ae054029f9815c0a8053821b9816c0a8053821ba81740ae05602af9816c0ae053821bf81f60ea06d02eb5013809804a8213880cf027c001e20ee07403401800ae0540240061c80b4056011007402a00a0034600c205701b80800320148e01f40c202000e8050019fe0cf05f027c1340960474600b003800c8058028008bf02000fe07a03b01b807d7c04001f40f407403600f2f807d03d01d00d805c01e4b80dc03e01800bc04c00eb002000c205e02e01600412803400e005202601200225803c01800b40540240064a00700300148098048008bc01e40ec074034016007110028008002200e006002220050018004401c00c0044780bc03e010007c02c00e9701b807c02f015009801d1e01f008003e01a00b003a5c03e01800bc0540260074b80dc03e01800bc05400e880140060020008803801110018008002200e006002220050018008002200e0064600b003801000640280088e017007802000e80500191002800c00400110060022000fd07d03d01d80bb8003f41e80ec06e02ef8417c09f04d025811de80dc06c0354188094dc05e028013a09a04a7b03781b00d7063025a000e106f03701a00a08003841bc0dc06c034230058010006402c008e006002841380980485e028013a09a04a0232020fe07e03e01c00c0fe07783a81cc0ce0574001fa0f407603701795c09e048023c114086e805c02a414c0a40447a03b01d00e50620293b01b80d00668310119d80dc06803341940c4,0x1366131d12d4128b124211f911af1166112a10ee10b21076103a0ffe0fc20f860f4a0f270ea90e470df00d990d430cec0c950c3e0be70b900b390ae20a8b0a3409dd0986092f08d80881082a07d3077c072506ce0677062005c90572052804de0495044c040303ba0370032602dc0293024a020001b7016d012400db009200490000) else (0x11c030813407802000e8050019f20f107703b01d00e1067f6a35781a80cc064f107282ec15e0adb002000fa06102c0134040011eac7032aa04b80dc06401f00c005e02d0070012ec14009d04a0230117da8d5e02388014009e030016808002200b88013c092030010004400f1002800c00400110070017b51c0ec008003081700aa04901000475881680ac054be02000fa074026811407800d8f016c09e03e01d808003e00eff07883841bc0cd05002763c06102d80f807602000f803ac008003e81840aa05002480823c06102d80f807602000f805a000e106f03601a00c004f0260121f20f607a03c41c20d805c4001e40ec06102f01540a00380107e83841bc0d80680283841b60bb0500274129ac41ae05a02a65f064012344833809da2419804cbf00ac0165f805400a36d83680b58d016c036c680ae0176b106b03500ac054bf40ac05400b0051a1c19c0cc0270133811abc23006102d00dc0400190044e80d605b01f00f007600b8003f41e80db05d827630058014807c032016008f0236183540b4056fd07d03e01e80f107003701800bbfe07e83e81f00f407003701800bc8003f41e80e106d82ee000f1076034019e0b0057c7807c03700f80680320110077082f013a09a04a02332c15c0ac055ca00d004901c00c00520058e01f40aa03b010007c03b2e02780f806002f015009a3805c01e007c03a0140064b007803001680a802200594012407003001480980497804001e40ec07402480e220049018008002200e0065fc0ec06e034019c08c026bf812805401a00700300171903a01700b005502200523a07603701a00ce04601347c08c02600b00380100078003c41ca0cf06282c2000f107703a01a00ad,0x1391132d12d71298125c11f8115e111510f0108c10350fde0fc60f620f300ecc0e680e120dae0d4a0ce60c750c1f0baf0b660b1d0aeb0ac60aa10a7c0a570a320a0d09e809c30984094509060893083c07f2079b075c06ec067c063205db0577052e04ff04a8045103fa03a3034c02f5029e024701f00199014200eb0094004a0000))) else (if page < 13 then (if page < 12 then (0x22004f02480c0052020008803a3c05e01d808003e0160074a00f204901800a4048008bc02000fa07903380dc0532801c00c005202600880165807d03580ec06002d0125f010007d03c81ac07602dbe02000fa07403580ec05bb00c805c02a014009904a0240109b80cc05e02b014009d04a0240109b80bc050027413208cdc05001f00c005e026010004401c00888013c0920300178080032011d6206102f815009fe80bc05c02c815a099042c600c205501c0080032008e203e412355038803001780b403e01d00cf1010007f037017806002f015007c01dd00dda07f037819005fc409b01fc0ce03e01c00a402d2c01d80c005a02400e802fb51abc0f606603201580a803bd6206a03301938807f03d01d80dc05e01f00e004c016e201b80d802f01680a71c15c0a8053d540148064014009f406c01f00ec06002d012007c017d5cd63ac4047ac4027c409b04b80ce03801800bc054016f806002f015009804001f00d005801dc403f81f4041e80b803e01d80b404001d005dfa2e884a01580a801b80c004c008c680ae05400dc04f8d8ba20ae05400dc04f55023803b01680ac04001d00d001b1a02b815803b015e8707883841a204e0266b10700182aa00a402200a004d540880140092030016808003e011cd06482b4132085e046af03f817c0a801faa814e08802100dc05e027813408a030010004400955022004f02480c004001d008f4037681f40da066016e6832414809d04c8216000f907283601920b8de05d82dc13e09a04c823a5003801800a4046008aa8110027813406002000c8046aa013402200d00373e376ec02800f005a0290088038018008eac7030e201f40a004901680a402200e0065d82b414009d04a022fab1c0caa812e037019007c03001780a401c004aa8110028013405e0290100046aa012402200a004d54027804401e004,0x153214ce1477142013c91372131b12c4126d11fd118d114410c8106410250fcf0f780f550eef0e710e250dc10d6a0d040cd20c540c0a0bdb0b9c0b2d0b150afd0ae50a7409f909c9096708f408b5086907f607b7076b0746070706940658060c056504ff04b3046a042003ca0380031a02db02c3025401c7017e00e4007e003f0000) else (0x3b81cc0de06b034019e0ca064013a5006f03380e006002901263405b02b8150027e046af2aa07100c203001780a403e0198003e81e80e806102c0134078020008f5638185f810007f03b01900bc03b017db82000fe06b01e00ec06e030017806a480f006002d0150090040011007003358955038817f03f818405a01f00ef02357955038812f03080bc03e01daa812e01f00dc05e02a0148044009c40bc04601000790308080032008b082ec10007d03080ec04001d0067a01f00ec06002d015007c03a011dc06c01f00f006e02f01680a8053780b003e010007c0320160070023880f4066032018a0bc05c0266f812c04001f40d603b01800b6aa044009e04901800b40400119701b809e03e01b80bc052011aa811802c00dc04001900500238808003c81d00ce03e014805a5e08003e81e80d803001680aa2004f02480c003e019008cb00d8030016809003a0118800bc05a020008802c0112e03f819c06e03001780aa3805c01d808003e01d00647007602000e805002200b8f82000fa05b01d808003b1c03e813405a02000e80523c06102780f803e016008c600b0037010007c032014f106682ec15a0a4048eaf07001fc0be05400fec032416e0a004c821f811abc0c205f02a007e3006102a80dc03e0199401a006e02f01680a7fc1e20ec074038419f6e0a90500274132087bc01fc0fa07902480dff41ca0cd06482a6e9027012001c0085d204c0240030010ba409e04c0078031f20e505802a414d0007e839419a09de06023e201d8070030017809804001f00b003bd00f807803b01800bc05402600d003bd00f807603001680a804001d00d0033a0110078038019009002800c0040016000fa07a03a01840b805802800f00410007903a01a00c205e02c01400700208003e81e80c205502800f0040019bc05802780f803e01900b00440110007d03c819c06e0300148092000fa07402d80f807602a00edf810007f03e81d80dc03e01dcb807c03b01800bc04c011005dfc10007903b018406e01f00cc001f40e805b01d808003a0149701b806e03001780a403e00e,0x17d21762170b16cc164c15cf154f14d2145613e3137012fd128c121b11ac113d10ce106a10060fa00f3c0ed60e720e0e0db70d600d090cb20c5b0c040bad0b560aff0aa80a5f0a1309ca097e093408ea08a10858080e07d207930754071506d9069c06840606058a050e049204150398032802b9025601f3018f012b00c700640000)) else (if page < 14 then (0x1ac42c00f804001840bc05a0280083c41ca0b805802a4111c0c0e406a0330192000ff07e83d01d80db05e4001fc0f907a03a01cc0b805b71007e01f8003fc1f40ee06f02de3c05e01b80bc04001f00c803bab1c0caa812e037019007c03701800bc01c004e202fc15fac0cba1c5072fe83c41d80e8070832415f55022203e01e00dc05e02d0150044015c406f027c1340960474400c2049018006402200ef507883941a00cf05802bfb51abc0de06402780bf880bf04ff101fe0bfeac703037819009e02fd6211e02b015009e03e010007c03a00e8003e41ca0d706282e3fc1f80fa07c03d81c00de067830017d1e01d80bc04001f00b002ee80240021740130018ba009e00f5d004e0073f81f80f90600047781ae0be05d828013e08e0425d02d3808b7819e0bb050027c1360990425d22d3827804401ebb04f826c10c084d906a82f01700b20527403201700b005682a41300900425d004e02600420118003e81e40ae037010006402910027813406002000e804401d7009a03b01780b405202000e80523007903080800320160044400c204d01800b40400110075800c205c02b813c0320118f018409e03e010007c03400efa04f02680c005a02000e804401dfe0f907883b81bc0d705f7283241600a9048c001e20e506803141611802c012405202000c80532f87141cbd58e5a17c07f83ec17608003e817009b7804001f40f206802c00e3c41d80e8068033c1600af8e017004001d00d0033700f807803701780b40540290067102000ff07d038419e0aff007003001680a804001900b004400bc408003fc1f40ee06f5540e2047805e02b010007c0091803c815406e02000f8067e01c00d906402635881fc0de064017cb807c03b01800bc05a0260076b102f815009e01f,0x143d13ca1381134212eb12871264121a11b6111c10f910c710710ff10fa70f500efa0eae0e8b0e680e1c0d9c0d520cd50c7e0c590c340c0f0bea0bae0b4b0b260ac30a840a4809ff098f095008ed0889081a07c3075f070806a4063505df05a30559050204dd045d040603b0036602f702a0022501db0175011e00e200a3003f0000) else (0x35783800f205a02c80675418a0bb050027c13bfa0db050027c13a0948e01f409a01d00c80463806102d80ec03a019e205fc05e02d0148046f007d03c81840ae037fd06d827c13a0998083e41e2011eac7032aa04b80dc06401f00ec06002f0070012fc08003f81f40dc06402f015007c037011004be81e80e806c01c00c806002d012008403bd58e0655409701b80c803e01780a40220048f017806e02000f806801de20be05782a814c08e9401e40920300148090023dac3880fe07e00838803f017e340e204b81e20ae03700f806000ec680ae05402400638d015c0a80188046fc02b0150090018db01fc0f206e03081780760370137902f013c09203e01b807c032011f106782f81600af05302125c06e02780f805e02a013007ef012804001e40ce03701800a7880f105682a78817808c02000f2068030808003374013c0900308087e41e20e106f0340140099dc05d82dc1520a004e8264109ac438807c03c01c32412208a044f101dc0b00578238109f20f1070835019e0c90506282a412208a044cf824411e084cf04f823c109ca0cd06482e015209d04557e2aa804b3c15e08f042450218109ac42fc08003f81b80c805e02a00f806fb00a004c8258111ac4ba009e042013c01e0049701b807c02f01500a401d4e06701b80bc04f026811801dc408f01840b601f00cde010007903a01840ae03700cdfa2e882b01500258003e81d00c205b01f00ec04001f00b6af07001a80cc0640304b80dc03e01780a804c011bf01fc0f4079030817807c037ba409e04e0260120021de05b828013e09a0474700c205b01d808003a00c8c01e4092037010007c032008fa079030817809e04d0168082000fe07a03c81d00bc05801f00df5881e40d4069024eb106b03500f2059024f101b60be050027412808b,0x1492144613fd13b4136a132012d6128c12501220118610ee10650fd80f810f380ee10ea20e7f0e0c0dcd0d8e0d4f0cdf0c700c1a0bb60b520b220ab10a720a1c09b9097a094b090108ab086f0840081107bb07960767074506c50689063005d90575052b04c70488040b03bf0368030402b8026f021801b4015200e200a300570000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0x38803dfd07503981780b005682abe01800bc054026010007c034016008f101fa0cd05e02b413a099d6211e02a013c076037010007c01db40d906482678181f40f606603200ef8812e03700c005e02d0137f835019e0b7050027c109fe0de05d827c1340960477402c0152097043fe83b01ca0ba05802b815b7401a80cf05f028010801e00e7141ca0bc05c02c015a0a9ba009e04c00dc02f9783880c004f0270120021e203f818009e01fe5e0600278130090010f283141780b80590253b01ca0bc05d02c015c0adcba1c50728156c006102f01700a004901000675887100fc07c03876b0e203c40f8078b603b01b807c03801b80c806002f013003bb51d04d5f55023c05e01d80dc04001f007001358955023c08402a013c07c037010007c00955022206e02f00f806002f010007c032004aa8110042014009e04501800b4040019008ee02f00dc06002f014808003e0190076b106a01f40f206102a013c09a02d0106e02800f806e02f01480800320110076e02800f807602f016808003a01100746417606e01d80c005e02000f805801dfc0fd07d03e01e80e0066830013b55023e06e01f00f005e02d0150047e81e80f206102e014009203c0105e02e00f807602000f807401c00cd6216004001f40c205e0280124041e40ce04f02480f806e030017803a000c205e027812406002f00c8046000ff077036c1a00cf05f023809d0007903a01840b805701b808003fe40a004901b80c003e019008803a5011801800a404c02000c80580235502c205e01f00ec03e01d008d540e204780b601f00c804400955038812e09400bc0520110037d03c81840bc04f02680b4033ac4aa81c40bf81fc0c201f00cff035813c09a03b0168090019f40b603e01d80a804001d00cff03e81d809e030017809803f7804001e40ec0740308066aa07102fa05800f80640232c03e813406002d01200462006102680c003a0110077603701780b405200e0044b00fa04d01800b405200c9701fc09e03701780a4023c409701ac05e02900f80478807601780a403e019008f1023c02000f806401c00b,0x17e617d0177a16ff16a81635160615ba1563150d14b7147b142513bf1368132912d01293124711fe11a81176111210d31094100a0fe50f720ee50e580dcb0d4f0ccf0c530bd70b590ae90a760a070998092508b6084607d5076506f60685061f05b9055304f1048b042903c70365030e02b5025e020701b3015c010500ae00570000) else (if page < 17 then (0x7703501a00cf05f028013e084ff07883841b00cd0504001fe0f607083581a80be05df101fe0fd078c001fe0f1074034019a0b0e2030013e099048c001f80e106f03681a80d006603275019e0be050027c132084e203c415e0ad8003f41f40f40788398177c407c83c4180011d605c028013e09b04c825810c084e2027c13a099c005f02dc14009f04cdd007f837c1a801ee2038413a099e203f41f20f1ba01c400f007002174038809d00f0042000e106682ec13a091e106e835819bc20dd06b02778809f04e8247880ec07302c015a08ce203fc1f20f1f906d03641330007c83841b80d006782835781c80d406603200880140060025d02d81670007083781a80d0064828013bbe0d405c028013609904a7f83841be0d48003fc1f20ee06f03501760afd406782f814009f04e8213841be0d404ff0837c1a80cfec074034019a0c90620264118088eae072ff06f835019ffe0df06a027ff41c20dd06b7c83841b40d9df06a033c13fb40d606a7101f00c005701e007ffe0f907a03a01b00b7e00600278130090010f10067da0e7ffa0fa07a03b01c20bced610007a03a01700590248067a81b40ce0658237880ff067828013e084e201e40c2055012007c0331e030815c07c03700f8074035c404001fc0b602a010007e3c05b02780f807602000f8047880ee06782c015e084ba057e2aa046013c098048016006e00af107282e01600a90534001fe0fa070835c17c0b7d621c403d81c00cc064c6c5d10e203c405c02ce203c415e0a9,0x114f10ec10a3103f100f0fb80f7b0f0a0eb40e840e2d0df00d800d500d070cc80c980c680c290bea0ba00b710b420b120ac80a980a690a12099f097d091908c30894083007da07ab077c070c06f406c5069606670638060905e7059d0554050b04f504dd0494042e03f203a8035102ed0296023201e80168011f00c8007c00300000) else (0xba011004f027012004f02680c004155022005002480c005202000f80440091801c0080032014007801fb01780bb05802b414808bcc065827012008d0426a033c18e09f04e826c1092807602d014807402200e005eb103f81bc0c804fa701b80bc04f025012408a00e004f141f40be05d82c813e09dd6207d03081740ac045e200b40260119401e40ce03701800a4049d0438807c03c01c80e10007f03c41ca0c505802bb5783f81f807c037819005fac43880ff03e01835885f81a808003f81e40c805e02a00f805fe20e8070835c1920c604465d0e283800a204f008dd00e204b823c030017809804001f0088012f008003c81a00c205501c5540e204b825002f014804401f980a104d824011a08a042554022805c014009ba0555003e7027812008f042f6b0e205e01f00f104001f80de06701c7100fe07903581840bc03001680900190007c83d81d00e505c71027407f03580b4035b00c905c026412c094043f0235787102f811e04001f40c202000f805801db80bb04e826813208cdc06682f017609d04a022f5881fc0be054027f0236183800be04f00fc4006002f010007c02200c0044001e20ee072834018ba009a03c01c00c005a02a014809b2e87142fc0e507002000fe07903700fa000fd07283801a80cc06282f0139ac40c205f02a007f5884b80c804f01f00bc05402600fff83e81ec0f106f02fae807101c209901780b4023ac4ba05558f00f805e02000f804c0237e8ba21c407880b0051ac438811802a808003e019e204e80fa06b01f00680177e04001fc0e606101f007f5895f825006f035019006002900880280097804001e40ec06102a80e35887102f817803e81e40c2054c204901c00c0032014008803b781a80be050027c13a08e0426f836c1780a004e8253c41ca0d006703141600aeaa804f00f803c009c4037017006002f00f807402200cfd07883981c20cd05ddd00e202400c2021ba409e04e02400c2021,0x163415c1154114ea1494144b13f51393135412e3128c1240121011b9116d111610bd107e0ff10f9b0f4f0ec20e6b0e050daf0d700d4b0d0f0c8f0c110bc70b7d0b270a8d0a4409ee09af096308ff08b5084607c60755071606a3065a060105dc0585053904e00489043203a5034e02e80286022301da0184014500d4008b004c0000))) else (if page < 20 then (if page < 19 then (0x3e01c00d406402dc14009904a02235887102f00e006b81e40ec05ac6c5d109702b81580a802780f80760370187883b015a0a404e8247589974aa80cc064021010007903081780a804f01f00dc04001f0026b10b003e010007d03081780a0020eac7032fd155025c0ac054019009e03e01800bc009ac4cba160066032010007903081780a804f010007f5885f01c008003e81e40ac05401e006ee815540e7ac42380e002b015007601d00cf101c20cf04f8247b587101ca0e103f01f2000ff07c839418a0b7ff06a033c1760a004f8212fc07141fe0ee05f02c015e08e01600a35783800be054027807fb01800b404802000e806401797438a0f1068833c0c1e20e106482c01520a004cf5638198d0aa812e05b02b80dc06401f00c001c0048003e41ca0d706282df2815409f04e823811808ba9050027c132094043f030be03f010007903601980c803c01df030be03f010007903901b00cc06401dd7e01b807c02e00a0027102c207402e01600aa038002dd00e203840aa015e202000f20490148080033d80bb05802b4122086e106d02dc14009904b0253701a007c03001780a404c00e0046802c015a0a004c824411dc20d505b82801320969781f40dc06b027813407602a8003fc1e20e806802c015bca0c505802a4132091de05b828013e09d047022ee8871018007001f80b00218d03880f101700b3fc1e20ec074034019a0b0e205f00fa07903080a403bc408003fc1dc0de0568267880e506a82b41339e0c906002f81760b705782b014c09904802131b17441f20e5057022006e027ec06002d015008003e01d002f100c202100fdd00e20244038018ba01c407082400437e01500980480027841b40d9064c001fa0fa07a039815b97438a0cc06401a80cd0007e83d01d80e104ec001e20ee07603401800ae05602431b155015c09e027803c0090007883b01a00c905802bf579740aaa0e00306b12e804b813c06e03200dc06002f0070013b59d58e821c40408187fc1ec0f107083581a80be05deb10e205e010007903801a00b0038,0x176a16fa1694160715be14e3147013c9132212a2127d121711da118e114410ee106e10220fc10f750f1f0e780e2e0dd80d8f0d0f0c8f0c430bdf0ba00b490b000aaa0a3b09e5099c093808e10898084207e907aa075406fd06a6066905d2056c050b04db049c045d041e03ef03a50359030f029e024501ee01af012200d600730000) else (0x1e20cf06282ec15e0a904f8116f008003c81d80c2049014f6b0e203c40f0020d5e1c40bf05e023c0e004001fc0f206002480e004001faa812c09404401e20be05780f007603801b80c005a0290100046500cf064830017c0bb05b82bc15809904800e00600290088016c008003c81840aa04d0100047d81bc0d7067832416e099ed46af2e804401c004901800b404001f008f6a357974038812c09404781dc0e0057815007003001680a404001f008f6a357974038811e08c038004001f00c80465807d02680c005a02a008fe83601aa0bc05c02c81580a804e82675885801f008003f81840bc05002680832e83c41a20cf02601235019e0be04f8274132084cba5d00e284781c009e02780f80440200070034013a80cf05f02ec13e09d04b02122004d01800bc05202000c804401dda8d5e5540e205f027412808c02000fa06403080f80700300148080032011e203d01ca0bc0548253811a20cba1c40b003fc1dc0e5068033c19a09d04c823810007d03081680ac020008f101e80a404e82675885e02500b704001e40d403701800a7581a1c2f80f1077037819e0be05d827c13a08003e81e80f204e01e44009a04901800a404001100655408f0178076037010007c0220048003fc1fa0e506282ef8a10007e83941c00bb04e4780ae04f01f00dc04001f008f02357847823807d02780f804001f00e806801d974aa8110066032009e030010007402200ed6265d2e807141ca080030817809e0300100074023ac4cba5d00e284781ca09e03f80f804001d008dd204f00bc044012008803c0097e038a0ff06782bc13e03101600a32e955038a12e072813c07c03b01800bf5883f81f00f107282e016c0b005481840bc04f01d80dffc19e0b704f82681320848003c41c20de0668280133c508003f41ca0e005e02738a10007f83f41dc0de05b82bfe41e20e106f034013e099b002000fa06102c014004001dd6212e033019009e03e01d80c005e011fd078838419e09f04ceb10e203e40c0020ea06482dc1520a605202667406b02d80f807803b016806bfc19e0be05782a814c084e2035019e09f04d0264109740aaa005c6c1c407880b8058028bf01c407880b005155023c11c01f00ec06e02000f807402200aba0555005ed03501920b704c8250111ac438817807001e40ec05a02b4001fe0e1068033418a0a004cc001fe0e1068032418a0a004cf6b0e204041e20e10107101fe0ee06a034019e0c90470213880ff07703501a00cf0668238109c407703781a80d0067833411c084,0x1cc11c5e1c071bc81b141a46197a191618c01833174b16be166715ea156a151e14c8142113be134d1258120e10ff10c210420f670f030e900e460def0d8b0cf10c640bbd0b230abd0a4a09ca091608c00869081207ae075806f40674062b05ec0596053204dc04850460041403d50348032302cd02670203019f015300e200710000)) else (if page < 21 then (0x702357871023c06102a007c01d740388179070826406002d008f102f207903080c0052019008ed035019e09f04e826410c084d621c408f01840a801f00d005b7014007c02f016808002200bae03400ec06e02f01680a401d7c04001f40f206b02680ef880ff078838419e0a404ef101e20d106282a4122084e506282e016c0b005702a7c41c20b70548264122037d406782ec15e0a004f8266300790248080032014008f101700a90500274132085e203fc1e20e1067831811dfe0cf057828013e084018fe833c13e09d04c82181090007f83b81bc0d405d82de000fd070837819e0cd04cfe83c419e0cd04e8230117dc0bb05b82c015e08e0426b032e828013a0990260122000e106a033c1920a004ef102c208003c8154040019e201fc0c205b01500740331c02e013407601f00e8046fc07f03d01e40c203700ffe83841ae0d006783241411c02e013407601d00c8046fc07f03c81b80c203700fc780fe04f01d807c03a011dc05e02900f806402200c8003c81240600290100066000fa07a02a808003a00ce203fc1e20e106a02bff41e20e507082ec13be20cf05b82bc15a09ff1077039419a0c905876033c19a0c4048822ffc1fa0f106782dc13fe20ea05b82a4122085c681c4078824006202fe203c41c20ad04e82465803b01680a402200bbe01f40f206102d80eef807d03d01e40c201de201b80d002f01680a6dc1600a9052024410fabc1c007d02e815803bc408f007c03a011003c700c204d01680740337803f81e40c205501beb832416e0a004c8253e41ae0a004f826412955038802f01680a4023f20e1060027c13bac438808103c8187341920a004e8266aa04400a004d01800a40400110077c83c419e0c505802a4023fa0f105802b414808ccba5540e2844011404f02600c005a020008802afc15502200f106282f015e0a9028013c08a03001600a0040011,0x1577151114ab144713e4137e131c12b91262120b11b4115e110810b2105b10040fad0f570f010eaa0e530dfd0da70d4e0cf70ca00c490bf20b9b0b450aee0a970a4009ec0996094008f608ad0864081b07d20789074006f406aa0660061605cc0582053904ed04a30459040f03c6037d033102f502b6027a020701b1016800ce0000) else (0x7e835419a0c904cf602f015e0ad0520233880fa07b02f81700af04e826410955038812e09400f806002f01500a4023ca0e1066832415a09d8003fc1a80cf05d82dc15fca0d505e02e01640a404ef101e80ee07282f81780b0057825011dc407f833c1600af0427e83d01d80db05d8277b81bc0d0067832815c09e048022809dfe0fd07c83b0177c507e835019e0be05d82bc1580ab04f8274120084d406782dc15e09f04e826410955022005002781140600200088023880ee06783341920af04e8267841a80bb05b8274133fe0cf06282ec14009f04ef141fc0e106002b813e09d04cdd00e2027403c018e203f419a0ad04ec001f20f1067831415e0a9aa811e02f013c076037010007c009d58e0655409704400dc06402280f805e02d010004401d74038a110066032018004f018008003a0110074001fe0f107082f81760b7050027c12203b01bdd008c03781a80be050027c11c08401c0080011ac4cba160066032010007f03081500a002000ceb10e205f02f013a04001e40e807002c015007197438a17e066032010007f03e81b809e03ef106a03301900bc05c02c015c0ad054dd02aa046013809801b80a404000a0026b10bf035010007f03c81900a804f01f6b10bf035010007f03c81900a802f00fdd00e2027813002d0148088040011002ee03001780a805202000f806802c011d6217e06a02000fe07d032015009e03ed406603201600ad054827c13a099ff07e83e41e20ee06f031417c045d6217e04001fc0fa06402a013c07d2c08e00c005a024010007402800be106e835c1a00cf066032414009c8083f81f40f807a03801b80c005dec028013407802d014808002200eaa81c4094046006002901000640150007f83b81ae0d006782f811c04ed6207d03c81840a804f02480a4041d00dda5540e204b825802f0168046e014009a03b01800bc03e01d008fa03700f807603001780b404c01ada06a033c14c09f04e8264110084aa8110030812406002d00f80479f87101fc0fc06001e0040011e203b81a80d0067827c13a084d621c408f81f40f20700308156000fa079030813409202900fd540e204780fe06100f8044009c40bc01fc0f2061010007c033bc0ad04f82741340990470213fc1e20d405d82dc13e09701bc001e20e1067831413a099027f101fe0f1067832413e0960426d033c18a0bc05d827c13a0998003f41e20e605d82b412203b,0x1b5b1b1f1ad61a6519e5199c194518ef1871182717de176117251680161d15aa154614fd14a71443140413c7137012fd124911af1117107d0fe30f490ebc0e3f0dbf0d3f0cbf0c3f0bc40b440ad40a6409f109800910089f083007bd074c06d9066605f70588051804b2044c03e80382031f02b9025501f2018f012b00c700640000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x7101fc0fd07c03c41c00ce060027c12208003f81e40c203101780b004001d00871023c11c060027813809004001fc0c20310178080021c407f03f0180061018804758871023e0fe07e830010007903080f8041ac43880f804001fc0f2061026807c023ac4aa81c408e03e01c008003f818406201f00e8047880cf060027c13a0610160084023ac438816107c02000fe07903080bf0017c0b704f8270120061010f1019c0c00570138062011e2030015009e04e00bc05a028008e5e0e2030013c09c01780b4023c406782b414009f04ef101fc0f8078838018008003000c0058016d5e1c407002000fe07d03c818006002f016f101fc0fd07c03c41c00c004e82000c004d01800b003d55038811f07882bc06002d0148080023c4060027403c01800855402680b401a006aa81c40bf04b023c07f03c818406002d00f80471a07101e202e0147020e205f82f00fe06002f010007f03c818405202000fd540e205fc1e20af01c00c005a02901000478107102fc17807f03f41800bc04001fc0f2061010007efc174038812e096030015203e01800bc05a0120088026e807102f209d03c818406002f01480800234007603001780b4048020008802f811abcba01c40bc03f81f009d04001fc0f206101800bc052011e205e02300fe07703801800af054027410007e03c818406002d008f101fc0ee06002bc13a09903f01840a2011aa81c408c83c415e03801800b4052020008f40376955038817d01780b4023c407f03c418009d04001f80f206101800b2aa04400c204d01780a4040011cbc1c40600270042011d621c408e83f81fa0c004001e40c2020d621c408e03800fe079030808003a019006702357871010007f03701840b4054010006402955007603001780b404001f00e803eaa071025811c01800b404001d007801b5897443880fe078830010007903080c0058020d625540e203e010007f038018406002f01680775887102fc11e08e02000fe061010007c03bac4ba01c407f030013c08003c818405a02000eeb10e203f81f00f1070030013c08001800b004001dd621c404001fc0fa07901800bc05bc409700f806002f016804400fac43880c004001f00f2076038018407c02000e806402dac438817e0bc04a010007f03c81c00c806101800a75887102520fe07e830010007903080835887102220fe07e830010007903080835887102f207f03c818405602000ed5400e804401a006d621c409783f81fa0c004001e40c2020cbc1c407f03f01f00f1070030013c09c048020007c03001680838812d07f03f01f00e0060020007c03001480800237403880fe07c03c41c00c0040013c07c03001780b4052026010006402800acbc1c408f033c1800af04f027012008f01f00b405374038811f07882bc06002d014808003a011ba01c4094847807c030016808003e01d008802b2f07101fc0f8078838018009e04e024010003e01800bf57974038811f07f03e010003e01800bc05201f00880138803e01800bc052026010007402200e0060023d01ca0bc05c02c813a085,0x22bb21bb210920b220251fa51efe1e8d1e1a1db71d601cef1c891c3f1bb41b271a7519f519ab196c18d2189317df1752169e15ea155d14ee1420134712bc122f11c9113e10d8108c100c0f7f0ee50e720df20d580cbe0c310b970af00a7d0a19096508be083e07be074b070c068c05be05190424037d02f0025601a200ee00560000) else (0x7101fe0f106a028013e09aba05540e204b41c209d01f00e0060011bf01c406002a407c03001780b404e02000f8064022004aa808003e818409a02d014808003e011e046af2e815503880f105f02bc0fa06101680a403e01d008f102f20f1077030017c0af04802000fa07903080c005202000f80475885801f0080030816809e02000f804758858010007d03c818409202000f80475807102f00f1077030015e09004001f40f206101800a404001f008c001f40e806102680c005a024008df808c02a013009003c818406e02000ff102f812c08f047023011007883b819e0c005782000fa06101800a004001f008e890e205e01dc0cf06002bc15009e04001f40f206102a00b4050020008f102f011e07e03b81800af04c82000f807903080b405201f008803ae815503880f105f02bc07003001680a404001f00e8044015ac438812807f83c41800af04f82000fa07903080a4040011d621c407883381800af04802000fa07903080a0023ac438817c0b004d823c0f806002b813a09904001f40c205401f00b803e011d621c40bc01f40f207603080f804001f00765f2e807101fe0f1067827c10007903b018406202f0140080023ac438808003e81e40ec06101f009804001f00b6b10e205f023c08003e818407c02000f805801dac438817803e81e40ec06102d6b104001f40f2076030814009e0380100066aa07102fa08003c818406002d00c8046aa071010007903a018406002d0138080032011aa808003c81d80e806101d80c005a02000c8058023c404001f40e806102680c005e02d008eb10e202000fa079038018406002f010007c023ac438808003e81e80f207603081680adac438808003e81e40e006101800bc04001f00b003b58955038808003e81e40c202f010006402200fba05540e204b80e805801c00c005e02000c804802200e002eb12aa071010007d03c818405e0270100074022004d0e5d02aa071019c08003e81e40e006101800bc05202000f8047811abcba05540e204b80fc07d03c018406002f014808003e011cbc5540e203fc1e20cf06002000fa07903080c005e029010007c023c403a00c0052026010004401c008002f6a357955038808003e81e40c203001780a404001f008f6a357955038812e04001e40c203001780a404001f008dd02aa07101e20ce06002000f006101800bc05a02000f8046e807101f80ce06002000f806101800bc05a01f008dd02aa87101e20c004001f40c2030017808003e012008f0235787102f812d04001f40c2030017808003e00eed46af2e8155038808003e81e40c203001780b404001f008d540e201d007003001780b404001f0088017811abc38812d04001e40c2030017808003e011cbc1c4078830013809804001f40c203001780a404001100271010007d03a01700a002f014808002200e00465e0e203f01e20c00570260120080030813c023ac438812f03e81e40e0061aa81c402800c005e029013008003a0110070026aa014007c03701800bc054029013008003a0110076b12aa071010007d03c818406002f01480740237e038807d02e014009e03001780a404c02000e80440110007903b018409203001480900238d0ba011e05b027813007f030813c0237402000fd07c83c418a0a004f8240038018bf01c50b083f81f00f1070030016209c04001840bc020008803ac00fd07c83d01e20c005882b812008003f81840a004f01000475887101fc0fc07c02000c202f010f101fa0f1060027813a09104001fc0f206101600800210006102c013409203c016808003a014d625d00e204701c00c004f824410007f03e01e40e0061016808003a010,0x29572900288027cc274c268b25b2253224b223d7236722e721e720ff20261f651ea41dfd1d081c7b1bad1b131a791a1319861906186c17c5174716ad162d158614ec142b138412b611e8110d108f0fdb0f270e660dbf0d0b0c640ba30b160a7c09bb092308890830079606ef065505a1053104b104240356028a0217016500e80000)) else (if page < 25 then (0x18009e0480078021980c00480130021900c00480120021c00c00480180021f00c004801e0021f80c004801f0021800a804800a0021fc0c004801f8021800980480060021800900398043301900c002601230015809001600430015809801600630015809e016007b001580a801600a3801800ae03000bb0015c09e017007b0015c0ac01700b30015c0a801700a358997838a0e006002e816c0ac054027812003e0107f03f41f40f8070035418a0c005e4001fa0e106f03641a0099d620f804001840bc04d01800b40400110076b10e203f81f008003e81e409e03e00c805ba013c07c03c01d80e006402f01680a404c014d621c407f02000fa07901c00bc05a01f00b5fa07882c412202c0146b10e203f810007d03c809003e01d8003f41c20d00678264123c08cba1c4070826412207902a00c005e02d01500a404c01f00d003b5897e8ba21c407882c412208003f81e405fc40be03c418007d03c81840ac05401700778187102f008003e81e40c20550148067880c00488078038018d5e1c404001f40f206102a808003e01de202000fa079030808003a019ba01c40600078030010d621c40bc83fc1e209f04d02000fa07903080bc052019d621c40bf047823008003f81e404001f00ceb10e202000fe07a035019007002f013005b8807a03700f805e02a014806801d0007c83a01c20d505c7102000f90740384140099eac6b10e202000fe07d01800bc05a02100ff6b0e205e01fc08003e81e40d8031014808403fac438812f03e81e40a803e015009803fac438808003f81e405e02d014f5635887102f008003e81e40e006101f00b405402000ceb10e205e00fa079030815007c02a00feb10e204b810007d03c818406002f016808003e00ec681c407880c4052011e203c41c20c005781e00aa030014807c023ac4aa81c409483e00f807001800b405202000e80471a07102f00f1070830015e09e04802000f80790148080023ac438808003f81e406002f014dd02aa071025e0e104e80f8070030008e5e2aa07102f00f1060027813809004001f00f202f01480800235503880c004f027013209001780a805202000f8074023c40be05e01f80f8070030013a08003e818006002f01500a404c01f008eaf0e205f025e0f107002000f206001f00c00540290130080032008d506682f015a09d04d6af2aa07101c008003e81e40cc06002b00c005e02a0148074023c40bc04d810007903a015c07c0380137403769740aa81c4070827407c03801800bc05a011,0x1c811c451c091bcd1b911b551b191add1aa11a651a3619fa19be19821946190a18ce18921856181a1773170316ac161f159214fc146f142313b01359127e11f1116610e6109c101c0fb80f6c0eb80e2b0d9e0d2d0ce30c8c0bff0b650ae50a7f09cb094b08a4085807cd0726066505ff057f04b103fd0317023c01f3012500a70000) else (0x1720b701400638014209f03000700318009e011807b001500730147003001500600147c03000f0023e00600180047900c0024008f8018007303060027013001c00c60027813801e00e60027813001e00c6002a013c02800f60027803c013c8060027809001efc07003000f8060fe07e03000fc07cfe07003000fc060fc07c03000f8078f807003000f0060c00540260050018f806002b00f002ce006002b00c002cce06002b009c02ccc06002b009802cc806002b009002cfe06002a00fc028fc06002a00f8028fc06001f00e7f00c003c01cf0013c07300f7c030013007800c70030013006000c67030013004e00c7e032018007c0247c03201800780247003201800600246002b013802c00e67030015c04e01767030013c04e00f7c033818007802770033818006002767032018004e0247e030013807c00e7c030013807800e70030013806000e67030013804e00e66030013804c00e64030013804800e7c033018007802667033009c04ccc060027809801ef806002b80f002ef806002780f001efc06002780f801ee006002780c001efe07c03000fc078cc06002a0098028ce06002a009c028c0054027005001cf806002a00f0028c004e0240038010ce060024009c010c0057024005c010,0xe710e420df90dca0d9b0d5f0d300d010cd20ca30c670c2b0bef0bb30b840b480b0c0ad00a940a580a1c09e009a40968092c08f008b40878083c080d07de07af0773073706fb06bf06830647060b05cf05930557051b04df04a30467042b03ef03b30377033b030c02d002940258021c01e001a40168012c00f000b40078003c0000))) else (if page < 28 then (if page < 27 then (0x2aa04b025003b01b80c005a02900880135887142000fd07883801800ba05b02bc1580a804f024010807902c00f8060020c204901b80bc05a02900e8067b583f81f0081030eb12aa04d81a80b604f826412e08403f815007c03701480132e974038a0cc064027013007d03c8187f41e20e106a033c1920a004cf5638181f40f206c02780f806e03001780b40540290136b132e974038a0e004f026010007d03c80dc05e020d62160066032018008003e81840bc0500106b12e8071422009c04c0140060020008eb12aa035010007f03e81900a804f01f008003e01d0027141e20e106a028010007f03e81e4076037bf01c507082ec16e09f04e026813008401c00c0022008ba03d01b807c03b01800bc05401a0077e83c415e0ad0520232000fd07083781b80d004ce5e06002e816c03f00feb12fc03501580a804e01500a004f01f008003e0110025e010007f03c81d00ce038014d54088013c09a0200088038010006d621c507883841a80a003f81f40f206402a01240780300148090023ac423c05402780ec06e02000f8047e01c00d606a03201700a805002641280900426f02f815209f04e826411c084ba017c08e03fc1c00d4067830017c0a104f826410808003e81e40e00610280114040011cba5d00e285841c009e01f00c005e020008f5638182000fa07903200ec06e02d014804758974038a0ff070030017c0a104f824010808003e81e40e006102600a0040011d626340e2844015c0a80480134040011d625f808802b015005002780800237401bc0d406782f814209f04c82100c204d018004401d74038a0ff057827c038018d406482dc15a0a004e8264109da8aaa0c0d6265e0e284b81fa0f906603201800a404a019007c030017804401c004ed41c406002b8120031e203f81f80f806001e0041fc0d506002780c205fe1067030009c01e00c5550600240021c00c806002b80a202e008f141ca0c0002eb0066030015807d036e5e0e2030013801ccbc0c00480042aa83f018007caaa0c005400a31a8710160073030555066030009955418009c00e555060027803d55418009800c6603201800ba01d7141980c806002b805dc506603201800a80147141c00cc06403000c1c507e03301900c003e71419d8dc181978c6a0c0cb80c0e2813b2f030017403a,0x1a3219b218b0184e180f174e16ce166b15b7151014831403134f12c412101193114a10f310a70ff30f8f0f1c0e410dce0d370cd40bb80b2b0a9e099c091c08a907f5079c07390714062c05e00589054004f704c5046f043f03f303b403820350031e02df02ad027b0249021701db0191014700fd00b3009d00850060004800320000) else (0x6102f014009a04901e008003a0190065540e203c415e05e01800b405202000f8044009fc0fc0700300120081eac70331b174415007d03c813c07c03701780b405400ecbc1c4060027813809001780b6000e106f03541a00a0aa8079027812406002d0148080022008c005602a013c09804801e40920370180080021ac4ba01c404f0270130011ba41c404f027013007903a012406002d0148090040019e203001580a804f027013009003a0178070010bf01c4070833818009d02700c005e02d0100064022004fa04f02680c005a02a010004401ddac3880fe07e03841b80d006782075887101800a804f027013007f03c813405a028e2030015c09e04e026012002eaa8110026812406002f01000440199783880f106002bc13809804800a40239783880fe07c03c41c20c004c024005c02d0104001e20e106f03701aa0c98003c41c20dc06a83241417443880f907883841a80d1060028013c09d04c02400fe07d03d013c05201f00cf102000f907083701a80d006602bc1580a004e8242e902601200490148027c41c20c905b82a414009901beb10e203f81f00c004f02400f2070027812406002f014f6b07f03f01f0081ce03b01b80d006702f014009e049013003b8187101f007c03801a009203e014809003e007fe06703000de064017f101e20c0054827813809904802175887100fe079026808003e01d00c8032aa07100ec03801800bc05202000f80678802f00f80740320110045d02aa07101e20e1057827813a09801f00c005a0290100046e815503880fe07c030013c09c04c824005e0290106892e887101fa0f1070830012007f03b013c05e02000f80771a07101fc0f10600278138099048013c05e02000e80474484701fa0e106e80ec03e01d008e340e204b815c0ac014803b8807f03b013c06002f015008003fdac38a0fe07883841bc0c00480204042011ed60fe07e0300102011ba05540e203c415e090030813c06002d014807c0235503880fe07c03801ae0c005782a013a09003000c005a029010807c02374038811e07003000fe079030013c070030016809004001f008d540e2014009a03001680a404001f0088013b51a2038811e077038019e0c005782b0132090030817809a03001680a403f5541f80f80700300103fa0f105d82b4122086aa81c40978178060029013008003e011aa80b705802a4122084016809400ddac3880fc07882040c20209401e409203701780a4023d00dda5540e2018409a03001780b40400110076b10e203f81c00810386340e202b81580a80278137ab1c0caa806402f014009e03e01b80bc05a02000f80440090007883b81a00c0057024007603701800bc05a0290076b107f03f01c0081fe07e03e01c00c0040eb107e03e01c0081aa805002780ec06e03001680a40400110026b12aa04700c205002780ec07003000e806402200e,0x208320071f6d1f241e701e0a1dc01d401ca91c501b9c1b041a5019e1196e18d4187017fd177d16e3168c16351533148e144213df132b12ec126211c8117f110e108e100e0fb70ef60e4f0d8e0cda0c670c0e0b9d0b100ac40a1d0935086707da06e50699065005d0055d050404ad041303c7036e02ad01fb01bc0173013400a70000)) else (if page < 29 then (0x5540e204701fa0e506782b413e0990100074023c4078830013e09003e0043880f1060027c12002dd621c407c02000fa06401800b4053ac43880f104001f40c803001680a4041ac438808003e81e40c204f02680b4041da8d10128067830017c0bb05b82bc13209004001e40e406403080f007603701680a404001d008eb00e203f41e20c005f02bc13209004001fc0f206101680a404001d008d54094038019e0c005f02ec16e0af04c82400fe079032018007803b01b80b405201d008f1023008003c81840600290100064022008ba01c408c83c415e03001680a40400110046b10e204a010007f03c81c00c806101800a4040019008eb10e204a01e20ec060026012008003f81e40c203e01700b40520200087883b01d00cf06482c015fac43880e003e01c006002f014e892aa071025c0ff078839415209f04c8138098030017804400d55038812e07f83c41ca0cf05e02a413e09901800bc022006e203941aa0bc054826758871010007d03c818405e02d0100074023c407f83c41bc0d404f826f880ff078830013e09804800a0042011d621c407e83c41c00c004c02000f802f0168080023c408083f81f80f1070030015c0900087101e20e1060027c121c408083c41c20c004800b0051c408003c418009f0487101f80f107003381800af03f01f0060020008f101f80f8070030015c06401800b805a029d6216007c02000c205c027808003a011d621c407e03e01c007d03c819006002d014c001fe0f107703941c20de05f02ec16e0b205680ec06fc4060027c13809004001f40f206100c80435807101fe0f1060027c13206002780bc052011d621c407f83c41c00ce060027005e029008f5638184b80c804f01f00dc05e029008f56381955025c07d032018409e03e01d80c005e02000e80474484001fe0f106002b81580900270133ab1c0c25c06402780dc06002f0150046000ff078833c19a0c005702b0121ac438807d03c81840a802f016808003bac43880ff078838018009f04e826005e0290108047880e0060027013009001080472f07101f80f1070030013009003e81e409e02f0148080023ac0aa81c407f83c41800a004f827013009003a017005e02901000475887101f80f8070030013809803f01c005e029010004758871010007d03c81840600290100064023e20ed06002000fa074030816007802c010004744974038812e07f827c10007d03c81900c203001780800320119603b01a00cd06202040fa05d01800b4055c4094817006002d012008003a00cd625d00e203f81fa0f8070030013e09c03800c005a020d621c409403e01e20e0060024010007f03c80f806002d014808003b8d8ba20f107282dc05c028f106002dc12002e01400435887101fa0e506002a812008003f81e405e029d621c403f813c09a04901680a4023c403f81f40f206e02480a78810007e83c41ca0e106402a74487101fc0f807883941a80cc06402a4093e20e40607f03d01b80ae04f02480f806e019cbc5540e2030013c098048017806002f014c700fa04d01d807c03a011aa81c401780b4052026010007c032016,0x234722ad2256220c2199211920991f631e7b1d5f1cd41c471b931aab1a5519ef1921186018161789173216b4160d158f154514e1149713ff137412f4126711b5112a109010030f830ec20e420dc20d510cd10c2a0bc60b050a2a097608e90852078406f9068805d404f904a0044a03b0033d02e6028201f501d3016400d700800000) else (0x1c08d5e6872aa07101fc0fd07c03d01e20e5070030013e09804801fc0f80780308080023c4078830013e09003e01e4041ac43880f1060027c12007c,0x1d900bd00590000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1859 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9832 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x40000000000000000000080000000008000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000006112002100000001000000008101000091000002000000000000000100020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9833 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9833 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9833 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9833 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9833 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9833 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9833 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9833 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9833 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9833 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9833 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9833 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9833 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9833 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9833 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9833 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9833 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9833 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9833 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9833 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9833 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9833 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9833 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9833 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9833 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9833 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9833 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9833 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9833 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 3, refAt (1856+i.val)<9833 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1859) : refAt i<9833 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9833, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1859) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9833, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1859
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x995007fc0efc01ff0d07007fc0f1401ff03c9007fc2e6c01ff0d09007fc0f0401ff089f007fc0ca401ff03cf007fc0c4c01ff06dd007fc1ffc01ff0431007fc0f5401ff03d1007fc0a8c01ff0e09007fc0b2401ff0c39007fc03e401ff0e21007fc1b2401ff0e23007fc0acc01ff035d007fc03fc023b0c63008ec0d04023b0449008ec0634023b0c8d008ec15dc023b011d0107c050c041f015f0107c293c158d00ff81ae803fe04d600ff819f803fe069e00ff8404803fe08ca00ff8579803fe03ce00ff815d803fe10c600ff823c803fe05b200ff8140803fe0c2200ff830a803fe105200ff807f8153202bb064700aec0ca402bb03cf00aec0c4c02bb0e5100aec393402bb02db00aec011c02bb086b00aec123c02bb0e7b00aec0b7c02bb06dd00aec10c402bb03d500aec0f4402bb02a300aec382402bb037700aec341402bb03c300aec0f1c02bb05ab00aec334c02bb03c900aec15e402bb074900aec0d6c02bb03c500aec318402bb0cf700aec341c02bb075d00aec01ac02bb0a2b00aec0efc02bb03bb00aec242402bb015d0107c0a7c041f03510107c2194041f019f0107c249c041f0e3f0107c33f4041f08630107c3964041f03eb0107c165c041f09b30107c0654041f028d0107c13ac041f01eb0107c0a0c041f01fd0107c0ab4041f066b0107c0274041f00b70107c04fc041f074b0107c300c1809015d8728805761a0a015d81e180576078e015d82d5805760792015d81e2805761a0e015d81df805760776015d84848057607aa015d8704805761cf6015d8669805760af2015d8630805761456015d83a48057619ee015d81e78057600d6015d83ae8057606b6015d8138805760682015d8726805760c8e015d816d80576008e015d843580576091e015d813c8057605be015d8366805761232015d871580576128a015d81f580576196e015d81148057604d2015d80ae8083e041e05338242814ce07220533854a814ce051a053380c5814ce088e05338156814ce0cd6053380ac83022041f020f0299c08340a67073304c2405761ca2015d82d5805760792015d81e2805761a0e015d81df805760776015d8366805761a0a015d81e180576078e015d8484805761cf6015d8669805760e92015d867b8057607aa015d8704805760af2015d8630805760c8e015d8194805761c9a015d816d80576008e015d843580576091e015d816f80576079e015d8249805761a4e015d87148057605f6015d835a82872008f06470023c0b6c008f0e7b0023c3944008f0e4d0023c0b7c008f06dd0023c0f54008f03d10023c0f3c008f02a30023c3824008f02d10023c3424008f03c10023c1b3c008f0d250023c31a4008f0c790023c200c008f089f0023c0f14008f03410023c09c4008f05790023c0c3c008f03c90023c394c008f084f0023c31dc008f015d0023c0a94008f0b6f0023c06d4008f0b5d0023c2ffc008f00470299c30d40a6703910299c1df40a6709010299c0b2c0909015d8323805761c9a015d87288057605b6015d81ea805761c12015d873d8057618d2015d82bc805761ca6015d84278057618ee015d81948057604f2015d869280576078a015d81e48057606b6015d8138805760682015d8168805760d9e015d8498805761a12015d81e080576113e015d84018057618f2015d816f805760dba015d81e9805760546015d81de8057602ba05338159814ce088a05338156814ce03f2053380fb814ce00e605338313814ce16ba05338493814ce0c5205338418814ce125605338305814ce08f2053380b0814ce05aa0bd28039c109400e703cf0039c0c3c00e702d10039c03e400e70c350039c240400e70c3f0039c01cc0a6708930299c053c0cd1015d8168805761ca2015d863c805760c8e015d869280576078a015d81e4805761c9a015d816d8057607aa015d8704805761cf6015d8634805760af2015d872980576109e015d863b805761736015d8684805760782015d836780576113e015d81e7805761006015d8035805761262015d816f8057607a6015d81e8805760546015d81de8057602ba05338313814ce16ba053380cf814ce124e05338314814ce106205338495814ce1cb2053383f6814ce02aa053380b0814ce052e053384e8814ce010a04b480aec393402bb0e5100aec191c02bb02db00aec0f5402bb0e0900aec39ec02bb0c6900aec15e402bb0e5300aec213c02bb0c7700aec349402bb03c500aec0f2402bb042500aec0b4402bb06cf00aec24c402bb0d0900aec0f0402bb089f00aec200c02bb0c7900aec34bc02bb02df00aec1ffc02bb03d300aec0f3c02bb02c900aec390402bb01b500aec30d402bb0c3f00aec1dcc02bb05f900aec224c02bb056500aec174402bb014f00aec055402bb015d0299c14cc154d0647873d8191e1ca2064787268191e05be064781518191e1a0a064781e18191e1cfa064784358191e1d02064781e48191e078a064786838191e077e064784978191e0776064782a28191e14560647832382396110608e5859d8239619c208e5856b8239610f208e585b080f820c8f03d50323c39ec0c8f0e810323c0f240c8f03c50323c341c0c8f03bf0323c15140c8f035b0323c38240c8f03410323c24bc0c8f0a2b0323c26540c8f03cf0323c01ac0c8f075d0323c39f40c8f086b0323c39440c8f04310323c0f4c0c8f03d10323c0b240c8f02d10323c34140c8f03c30323c0f1c0c8f040d0323c163c0c8f081f0323c3a0c0c8f0cd90323c0f640c8f07d10323c33140c8f08e50323c0e3c0c8f08790323c34ec0c8f0c8f0323c17640c8f0e850323c0d440c8f08670323c0d340c8f0d270323c0a6c0c8f0e870323c191c1cff0e7f0744c16a41d1303eb0744c00b41d1300e902f443a1e0eba0e87815883a1e00f20e87804c83a1e11a6075a8742c39f41d0b086b0742c3a0c1d0b0d050742c0f0c1d0b03c70742c10341d0b058f0742c207c1d0b03d90742c21e41d0b0c8f0742c1f441d0b0d3b0742c15a41d0b0e090742c0e3c1d0b0e510742c3a1419b1) (ReplayFast.packedGroup 3 0x2782e28009e084a002783ae8009e05ba002784358009e07a6002787048009e05920027871c8009e0a92002781308009e004e011d808e807b618c601ed8493807b61cb201ed84cd807b6051a01ed8208807b6177a0606808ec0f54023b03d3008ec2c5c023b0667008ec0b24023b075d008ec0f24023b0425008ec1714023b0e39008ec1524023b03d1008ec067c023b0e61008ec397c023b00ef008ec0d2c023b01ed008ec26a4023b09b3008ec0b04023b017d02304009e084a002782b48009e05a2002785cd8009e0b8a002783ae8009e079e002781898009e07aa002781e98009e05d200278013804760832011d8377804760176011d8042804761446011d82e88047602c208c8807fc0b4401ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe09008ec0b24023b0d09008ec0f04023b0539008ec09ac023b033f008ec2024023b06fd008ec13f4023b02a9008ec05f4023b0183008ec1af4023b054b008ec26cc023b00f1008ec1ed4023b0cd1008ec02ec023b06d9038a4009e1a12002781e08009e113e002784ca8009e077e002786838009e078a002781e48009e1146002781688009e1736) (ReplayFast.packedGroup 0 0x23b03c5008ec0f24023b05c5008ec1094023b))))
def a0 : List (Nat × Nat) := [(19,0x3880ff078830017009f04c82000fa07903080c005e02c014008003a011), (35,0x3880f1060027c120010), (57,0x1ac43880ff078827c13408003e81e40c203101780a4040019), (127,0xe203fc1e20ee060027c10007d03c818405e02c0140080032011), (142,0x32f84b81fe0f106002ec1700b705802b013e09903e81e40c205c01f00f007602f01600a0040011), (174,0xe203c418009f04801e40c0020), (803,0x3880f1060027c12007c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff841a803fe068200ff8138803fe0af200ff85b3803fe000e00ff8242803fe18c200ff81f5803fe059600ff83ae803fe014a00ff8035803fe005a00ff836c824fa004f0e510013c3934004f06470013c0b6c004f00470013c21ac004f048f0013c39ec004f03d50013c0f44004f03cf0013c0a8c004f0e090013c0ddc004f0d050013c0f0c004f0027007fc336401ff09fb007fc335401ff0569007fc34ec01ff0579007fc1d2401ff0425007fc325c01ff0d37007fc321c01ff03c9007fc01ac01ff03c5007fc341c01ff03bf007fc0eec01ff00ff00a7c219c029f092700a7c329c029f086300a7c3964029f010700a7c165c029f029700a7c053c02bb03eb00aec03a402bb0b9905c94053e07a2014f81ea8053e0546014f81e48053e078a014f86838053e077e014f81dd8053e10c6014f82cb8053e052e014f84338053e194e014f80cf8053e06a2014f864b8053e079e014f86438053e00d6014f84138053e06b6014f836e8053e0862014f86828053e0786014f84cd8053e032a014f82758053e03d6014f81418053e03fa014f81568053e172e014f80778053e01e2014f81f08053e0b4a0cb8807fc009c01ff09fb007fc15a401ff0425007fc0f2401ff03c5007fc341c01ff03bf007fc0eec01ff03cf007fc011c01ff086b007fc39ec01ff0cd5007fc1d2401ff0c87007fc0c3c01ff03d5007fc382401ff0579007fc34dc01ff0827007fc325c01ff0271007fc0d0401ff0d3b007fc394401ff0cd9007fc393401ff0647007fc0b6c01ff048f007fc0b7c01ff02c9007fc341401ff03c3007fc0f1c01ff06cd007fc2e7401ff03eb007fc03fc029f014f00aec025c02bb009d00aec031402bb015904ec4053e07aa014f80da8053e079e014f80358053e06b6014f836e8053e07a6014f81e88053e0c0e014f808e8053e167a014f81f08053e180e014f80c68053e1512014f84ee8053e088e014f81468053e055a066a808ec0124023b00750553403fe1a0a00ff81e1803fe004e00ff84fd803fe0ad200ff8212803fe079200ff81e2803fe07aa00ff8704803fe008e00ff8435803fe1cf600ff866a803fe0af200ff8728803fe19b200ff8726803fe05be00ff8323803fe05b600ff85ce803fe07d600ff83a4803fe190e00ff869b803fe192e00ff8247803fe092600ff85d0803fe051a08168013c3934004f0e510013c191c004f02db0013c011c004f086b0013c123c004f02790013c39ec004f02df0013c0f54004f03d10013c0a8c004f0e090013c3424004f015d0013c009c01ff092f007fc265c01ff0803007fc341c01ff03c5007fc0f2401ff00ff008ec1b34023b0ad9008ec067c023b06c9008ec24ac023b0107008ec0534023b0155008ec057c023b0161008ec2f84023b0e47008ec13d4023b0c5d008ec32cc023b054b008ec09c4023b0927008ec0984023b0229008ec2a14023b0269008ec3964023b0597008ec1194023b05a5008ec0a5c023b02b3008ec1e340a8d00ff81e2803fe079200ff8194803fe079e00ff8189803fe0ffe00ff8704803fe059200ff8168803fe01f200ff84a2803fe1c4a00ff8711803fe0a9600ff8159803fe04d200ff8232803fe146600ff815d803fe045200ff82a3803fe0a9200ff833b803fe17a200ff809582012004f015d0013c3934004f0e510013c191c004f02db0013c011c004f086b0013c123c004f02790013c39ec004f02df0013c0f54004f03d30013c0f44004f03cf0013c0a8c004f0e090013c1d74004f0027007fc029401ff00ff008ec0f24023b03c5008ec341c023b03bf008ec0eec023b0545008ec0d04023b0271008ec0d6c023b011d00a7c219c029f092700a7c349c029f086300a7c3964029f092b00a7c041c029f059700a7c0544029f015900a7c0a5c029f042900a7c0ab4029f00b900a7c111c029f0295034a404761c9a011d8728804761cf6011d832380476008e011d80ae8047601fe011d81e480476078a011d868380476077e011d81dd8047605be011d816d8047610d6011d82478047604f2011d801380476014a011d8155804760652011d836e804760ffe011d81ea804761a0a011d81e1804760d9a011d8715804761232011d861c8047614f6011d81f5804761cda011d8693804760f26011d813080476029e011d816a80476139e011d816c811e201ff02df007fc0b6c01ff086b007fc123c01ff0279007fc009c01ff00a5007fc0aac01ff075d007fc0ac401ff0329007fc1b7401ff0431007fc0f5401ff03d1007fc0f3c01ff0e09007fc0ddc01ff02d1007fc2e6c01ff0e25007fc03fc023b0351008ec219c023b019f008ec38f4023b0261008ec047402fb035b00bec249c02fb0e5900bec266c02fb04d500bec0cac02fb029700bec13ac02fb042900bec07ac02fb02ad00bec0a0c03f9011d8052804761a12011d81e08047607e2011d865a8047611460b94807fc029401ff03d3007fc1d7401ff03cf007fc01ac01ff0607007fc382401ff02c9007fc109401ff05c5007fc38ec01ff02dd007fc21ac01ff02db007fc1b7401ff03d5007fc0f4401ff02d1007fc1b3401ff0e27007fc345c01ff0c67007fc32f401ff03bb007fc0d7401ff05a9007fc0d0401ff0271007fc0efc01ff0d07007fc0f1401ff00ff008ec2a24023b09dd008ec0a34023b018b008ec19ac023b02ad0223403fe068200ff81ea803fe06ba00ff80da803fe0dba00ff8218803fe07a200ff81e7803fe180e00ff8579803fe0a8e00ff80ef803fe020600ff8077803fe09aa00ff814b82e7a004f075d0013c21ac004f06dd0013c1ffc004f03d50013c0f4c004f03d10013c0a8c004f0e090013c0b44004f0d090013c0f04004f09950013c227c004f03bf0013c341c004f03c50013c0f24004f0b9b0013c03fc004f06cd0013c2b64004f0cff0013c1b24004f01070013c009c023b02b3008ec047402fb034100bec09c402fb035b00bec249c02fb044900bec111402fb086300bec0a5402fb01f900bec199c02fb047900bec391c02fb02d500bec2f640a91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4783648011e03b20047817d8011e159e004782a28011e00aa0047804a8011e063a004780098011e0aea004782548011e019a004781618011e09460d008013c3824004f0d090013c0f44004f03d50013c1b74004f0e4d0013c0b7c004f0e510013c39ec004f06470013c0b6c004f00470013c21ac004f048f0013c009c01ff02a5007fc219401ff0e2d007fc395c01ff01b5007fc2ffc01ff0391007fc1df401ff00ff00a7c220c029f006900a7c2dcc029f080300a7c32f4029f02b100a7c38bc029f0b9d00a7c0f24078900ff81e8803fe0dba00ff8432803fe07aa00ff81e7803fe1c1200ff8164803fe1a0a00ff81e1803fe078e00ff8206803fe0b5600ff81f6803fe19de00ff8669803fe197e) (ReplayFast.packedGroup 2 0x11e0562004787048011e0592004786828011e0dd6004786818011e084a004782b48011e1a16004781718011e070a004781bf8011e0c62004781e68011e11e2004786958011e0d3a004786838011e077e004781dd8011e1146004782c08011e0b8a004781c48011e0756004781d48011e0512004784888011e11c6))))
def a1 : List (Nat × Nat) := [(19,0x1c4078830013e090), (35,0x7141fa0f107083001520300178080032011), (142,0x2aa0710222030014808003200a)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0b00aec033402bb01c500aec0ce402bb0951052e403361a0a00cd837580336084a00cd82b480336079a00cd83eb803361a0600cd82f280336058e00cd8695803360d3a00cd868380336077e00cd81dd80336114600cd82c08033605c200cd817180336042600cd81c580336075600cd81d480336059200cd836480336137e00cd85678033605be00cd86bc80336012a00cd845680336138e00cd81a5803361a2a00cd8066834e2029f0e0900a7c0b24029f002700a7c340c029f0d0500a7c1bac029f05c500a7c1094029f06d900a7c0ac4029f07d700a7c011c029f05e500a7c1a74029f0d2500a7c03a4029f0d0700a7c0efc029f03bb00a7c228c029f056900a7c0b84029f02e300a7c084c029f0d0b00a7c20ac029f021500a7c0e24029f038b00a7c0dfc029f038500a7c34ac029f03ab00a7c0ea4029f06cd00a7c053c02bb027300aec057402fb03cb00bec05f4032b019500d5c1514035701d900d5c0d84035707d900d5c080c035708f900d5c2774035707eb039540656084a019582b480656079601958704806560592019582e2806560db20195807480656058e019582c0806560f8a0195804a806560226019582ba806561ada0195815b8065605be019586c2806560d4a019581ab8065608e6045680bec1b3402fb0d0300bec03a402fb02c700bec342c02fb049300bec1b2402fb0d6b00bec258c02fb010700bec015402fb011300bec345402fb06ab04b5405760562015d81df805761c12015d810a80576050a015d8517805760a06015d84e4805760a7e015d80ec805761a2a015d82a2805760636015d8063805760b5e015d83e28057614ea06e680a7c0b24029f05c500a7c1094029f06d900a7c1794029f00e900a7c15a4029f021500a7c084c029f0d0500a7c0f34029f014f00aec1eb402bb0ac900aec31ac02bb011300aec047c0b41014f81638053e0712014f81bf8053e05be014f86bc8053e06ae014f822b8053e0daa04728023c3824008f00270023c1a74008f0d250023c34ac008f0d030023c3414008f06eb0023c341c008f03bf0023c0eec008f08a30023c1604008f04250023c15a4008f02e30023c0dfc008f03850023c0eac008f03a90023c342c008f05ab0023c256c008f004700a7c344c029f041500a7c0e9c029f069700a7c1514029f076f00a7c0a24029f02b300a7c075c029f03d700a7c0f2c029f0d1100a7c03fc029f0c6b00a7c002c1be500ff818f803fe01c600ff809382aa2008f0e090023c0b24008f0d050023c009c008f06eb0023c340c008f04250023c15a4008f0d0b0023c0b8c008f03850023c0dfc008f06310023c0f34008f08f10023c1a74008f0d250023c34ac008f0d070023c0efc008f03bb0023c228c008f05810023c1714008f02e10023c0854008f02130023c0eac008f03a90023c0ac4008f0047007fc344401ff0759007fc03fc029f01c900a7c2b6c029f087100a7c1b24029f02b700a7c2b3c029f009503b3403fe056200ff8704803fe004e00ff834e803fe1a0e00ff8023803fe0eb200ff81d4803fe075600ff8688803fe1a0a00ff8375803fe084a00ff82b4803fe1a1600ff8171803fe070a00ff81bf803fe0c6200ff81e6803fe1a4a00ff8695803fe1a0600ff81df803fe077600ff8451803fe0b0200ff8170803fe042a00ff8399803fe042600ff8415803fe0fae00ff8164803fe0d9a00ff80a7803fe079600ff8363803fe1b5600ff81eb803fe147a00ff807f8057618d6015d8364805761a8a015d80e380576111e015d80b180576056e0ab680a7c009c029f0e0900a7c0ea4029f03ab00a7c011c029f0d1100a7c1a74029f0d0700a7c0efc029f03bb00a7c1b34029f031500a7c2464029f02b100a7c1d64029f02c900a7c3414029f06eb00a7c340c029f042500a7c15a4029f0d0b00a7c0b8c029f038500a7c0dfc029f063100a7c0f34029f08f100a7c3494029f0d2b00a7c228c029f058100a7c0b84029f021500a7c1ccc029f05c500a7c084c029f082b00a7c0e24029f038b00a7c0de4029f037700a7c0a24029f091100a7c238c029f06c900a7c11fc029f0acf00a7c2454029f036300a7c10b4029f009500a7c20bc029f024900a7c1e1c029f058700a7c138c029f053f00a7c0adc029f06c500a7c3594029f01bb00a7c07d4029f08d102234011e0562004787048011e0592004786828011e004e004783758011e1a06004782128011e0ad2004786858011e05c6004781c28011e06fe004783188011e079a004784788011e0d3a004786928011e1a56004786838011e077e004781dd8011e1146004782c08011e05c20047810a8011e0e66004782e28011e0426004784158011e0716004783eb8011e0756004781d48011e008e014f84d28053e0392014f81aa8053e15b6014f81e58053e1b56014f84388053e0d92014f815b8053e1562014f80b18053e02de014f84e08053e15a2014f81598053e0a8a014f85358053e09fa014f85618053e0e1e014f80d58053e0e56014f81a58053e037a09408023c0ac4008f0e090023c009c008f069d0023c341c008f03bf0023c0eec008f0d0b0023c0b84008f02e30023c0854008f07330023c3494008f02130023c20ac008f038b0023c0dfc008f03850023c0eac008f03a90023c1b34008f004700a7c0acc029f00a300a7c1514029f06b900a7c0d1c029f07d900a7c1124029f08f900a7c1cac029f041d00a7c1fac029f01c700a7c06d40895004787048011e1a0a004783758011e084a004782b48011e1a16004781718011e070a004781bf8011e0c62004781e68011e1a56004786818011e0d3a004786838011e077e004781dd8011e1146004782c08011e05c20047810a8011e0e66004781098011e1056004783eb8011e0756004781d48011e0592004780238053e0796014f83638053e1b56014f81eb8053e01fe014f83648053e038e014f84478053e056e014f85588053e02c6014f82c98053e0bce0c6a807fc340c01ff02fb007fc2b3c01ff0055007fc012401ff0779007fc299418d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x19586c28065602260195822b806560582039c80bec0efc02fb03bb00bec382402fb028500bec28bc02fb050300bec272402fb053f00bec076402fb0d1500bec151402fb00c700bec1ef402fb0a7500bec1b2402fb041700bec0a3c14b9015d8158805761a0a015d8704805760fae015d8681805760dd6015d82f28057601d2015d8163805761a56015d834e805761a0e015d81df805760776015d8451805760b02015d8212805760ad2015d86858057605c2015d817180576042a015d8399805760426015d8415805760592015d81e68057602ba017d81e5805f60d8e017d86d5805f6091e017d84ba805f611c6017d80ba805f61716017d8558805f6056e0d4e80aec0b8402bb02e300aec085402bb) (ReplayFast.packedGroup 2 0x1958682806560dd601958212806560ad2019581e5806560fae01958681806560bca0195807480656058e01958695806560d3a0195868380656077e019581dd806561146019582c08065605c6019581c48065606fe019581d58065607520195808380656137e019585678065605be))))
def a2 : List (Nat × Nat) := [(35,0x1e20c004f82400c0020), (102,0x7141fc0fd072830013806101800bc040011), (127,0x3e813c09a02d014808002200e), (167,0xf106002a413e09804800c005e020), (174,0xe283f81e20c0054827c13206101800bc040011), (190,0x6342aa03fc1fa0f106783301900c506002a413e09904201b80a002f010004401c004), (202,0x38a0fc0728300170061018008003a011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ab822b806ae0dee01ab82a2806ae144e01ab8426806ae040a01ab80cf806ae07be01ab80de811aa02fb002700bec382402fb03a900bec0eac02fb004700bec053c02fb015d00bec344c02fb0d0500bec1bac02fb042500bec15a402fb03cd00bec0aac02fb0d0300bec1a7402fb0d2500bec03a402fb0d0700bec0efc02fb03bb00bec228c02fb02e100bec0b8c02fb021500bec084c02fb038900bec0e1402fb07d700bec342c02fb037900bec246402fb06cd00bec2b8c02fb031500bec015402fb007500bec044c02fb0ac900bec0b7c02fb0dab00bec140c02fb01d500bec151402fb030500bec130c02fb02a900bec05f40357036500d5c122c0357047500d5c0934035704e300d5c080403570ae70217405f61a06017d8074805f6058e017d8695805f61a0a017d8375805f60d3a017d8683805f6077e017d81dd805f61146017d82c0805f60756017d81d4805f60d92017d84e3805f61b020d1480aec341402bb07d700aec340c02bb06eb00aec179402bb069d00aec349402bb00e900aec341c02bb03bf00aec0eec02bb08a300aec109402bb056900aec0eac02bb03a900aec0b8c02bb02e100aec057402fb017d00d5c0f2c035706c700d5c36ac03570d6d00d5c0f5c0357011300d5c2a8c03570b3d0635405f60592017d8682805f60dd6017d8681805f6084a017d82b4805f6079a017d8478805f61a56017d834e805f61a0e017d81df805f60776017d8451805f60b02017d8685805f605c2017d8171805f6042a017d8399805f60426017d83eb805f607ca017d8415805f60756017d81d4805f6019a017d852e805f60ee2017d81b2805f6038a017d84f0805f6051e017d80ce805f60a82017d8541805f60896017d815b805f6082e017d868a805f60542017d8041805f602960d6280aec109402bb056900aec0f3402bb02ab00aec03a402bb02c700aec0efc02bb03bb00aec228c02bb021300aec0e2402bb037f00aec246402bb06cd00aec2b8c02bb009500aec044c02bb078700aec2b2402bb053f00aec0b7c02bb0d7900aec255402bb035300aec11cc08ad014f86828053e1c12014f80138053e0fae014f86818053e0dd6014f80238053e0bca014f834e8053e1a4a014f80748053e058e014f86838053e077e014f81dd8053e084a014f82b48053e05c2014f81718053e042a014f81d58053e0752014f86858053e05a2014f86888053e029e015d815980576140e015d82818057607ae015d816f8057602ba017d8689805f60872017d84ff805f60a7e017d868a805f602fa01ab8104806ae14be01ab8142806ae137201ab81e5806ae0e120d4680bec179402fb042500bec15a402fb02c900bec0f3402fb09b500bec23c402fb00c900bec1ca402fb035500bec05d402fb0ac9036640576004e015d86858057605c6015d870480576029e015d8159805760a06015d816f805761a0a015d837580576084a015d82b4805760752015d81d5805761a22015d834e805761a4a015d85038057607ae015d83eb805761a06015d8023805760bca015d807480576058e015d868380576077e015d81dd8057605c2015d810a805760426015d8168805760562015d8051805760a8a015d80ae805f6050a017d81e5805f61ada017d808b805f602be017d80be806ae06aa01ab8535806ae040e01ab86a681fba02fb002700bec340c02fb0e0900bec1a7402fb0d2500bec011c02fb00e900bec341402fb06eb00bec1f5c02fb05e500bec0eac02fb0d0b00bec0b8c02fb014f00bec0acc02fb050300bec0b7c02fb03a900bec109402fb056900bec0b1c02fb0d1100bec0ac402fb0d0700bec0efc02fb00a300bec151402fb015d00bec0a1402fb03cb00bec35b402fb015f00bec050c02fb0a0700bec0f5c02fb032900bec0eec02fb02e700bec171402fb02e100bec085402fb037f00bec0e1402fb037700bec0b4402fb06cd00bec35d402fb06b900bec0c6402fb00f900bec1e4c02fb036100bec0d1402fb034f00bec184c02fb032300bec1f6402fb053f00bec0fa402fb020300bec2b7402fb071d00bec23b402fb0d4700bec23ac0d35015d8013805761a16015d8171805761c12015d8281805760d3a015d869280576140e015d8170805760426015d841580576042a015d81c4805760716015d81bf80576070a015d81d5805760752015d81bb80576091e015d83f48057606c6015d85028057611f2015d83f2805760e56015d820e8057606aa015d81a7805760fd6015d8576805760d0e015d8277805761052015d810d8126a029f002700a7c3824029f03a900a7c0eac029f0d1100a7c3414029f07d700a7c340c029f06eb00a7c011c029f05e500a7c0b1c029f069d00a7c3494029f0d2b00a7c341c029f03bf00a7c0eec029f08a300a7c1604029f042500a7c15a4029f0d0b00a7c0b84029f02e300a7c0854029f073300a7c084c029f02a300a7c0b44029f014f00aec344c02bb027700aec10e402bb01d700aec27fc02bb053f00aec10ac02bb0a0700aec345402bb02df00aec0f5c02bb09bf00aec1b2402bb015d00bec082402fb028500bec1f9c02fb096100bec0f2c02fb0c5306a34057605be015d80eb805761c12015d821c805760bca015d807480576058e015d81dd805761146015d8212805760ad2015d810a805760592015d81e680576091e015d84da8057611e2015d8064805760e52015d81b28057606aa015d80b1805761402015d83e281b32029f002700a7c340c029f0e0900a7c1a74029f0d2500a7c011c029f00e900a7c34ac029f0d0500a7c1bac029f0d0700a7c0efc029f03bb00a7c228c029f058100a7c342c029f02e100a7c0b8c029f021500a7c1ccc029f05c500a7c1094029f021300a7c20ac029f038b00a7c0dfc029f03ab00a7c0ea4029f02c900a7c0ddc029f02b100a7c1b64029f014f00aec0d5402bb015d00bec05f40357019500d5c1b24035701c500d5c0ce403570d4f00d5c1fbc0357095100d5c0adc0357053f00d5c1394035703b700d5c121c0357006f00d5c0a440bd1) (ReplayFast.packedGroup 4 0x15d80a7805761a0a015d870480576004e015d83eb805761a06015d837580576008e015d82f2805760d3a015d86928057601d2015d868380576077e015d81dd805761146015d8212805760ad2015d81708057605c6015d810a805761a56015d81d5805760752015d816480576079a015d84788057602ba017d8689805f602fa01ab80d5806ee079601bb8363806ee1b5601bb86b6806ee07ae01bb8089806ee023e01bb8551806ee0b420c6a80d5c340c035700e900d5c0b1c03570e0900d5c3414035706eb00d5c1a7403570d0700d5c0efc035703bb00d5c228c03570d0b00d5c0b84035702e300d5c08540357073300d5c084c0357082b00d5c0e240357038b00d5c0e1403570d2b00d5c0eac035703a900d5c0de4035701ab00ddc0d94037701c500ddc0ce403770ae500ddc29740377077100ddc2a0c0377053f00ddc06740377082900ddc138c03770d1500ddc112c03770a1300ddc14a403770d8300ddc070403770afd02a2406ae1a0a01ab8704806ae0fae01ab8681806ae0dd601ab82f2806ae058e01ab8695806ae0d3a01ab8683806ae077e01ab81dd806ae114601ab82c0806ae084a01ab82b4806ae1a1601ab8170806ae05c601ab810a806ae0e6601ab8109806ae105601ab81c4806ae06fe01ab81d5806ae075201ab81bb806ae0d9201ab84df806ae159e01ab816f806ae1af201ab8045806ae0a0601ab84e3806ae06b201ab80ea806ae1a2a))
def a3 : List (Nat × Nat) := [(167,0x1e20c004f8240050020), (174,0x3f81e20c004f8240060020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2700aec1a7402bb0d2500aec011c02bb006700aec01a402bb02a500aec341c02bb03bf00aec0eec02bb0d0500aec1bac02bb042500aec15a402bb02e300aec0b7c02bb0dab00aec2e341af1014f80eb8053e06aa014f8503826d2029702c900a5c3414029706eb00a5c340c0297042500a5c15a4029703cd00a5c23c4029702b700a5c34ac0297069d00a5c341c029703bf00a5c0eec029708a300a5c160402970d0b00a5c0b84029702e300a5c08540297073300a5c084c029707d700a5c0f94029705c300a5c17040297082b00a5c0eac029703a900a5c031c0297016f00a5c053c0297028f00a5c06740297041700a5c112c029702a100a5c1b04029701b700a5c34540297054100a5c020c0297014b06b14053e079a014f83998053e0e56014f852e8053e1266014f81e58053e1b56014f83b5814fa01e700470079c0a9401e70e090079c341401e700270079c1bac01e704250079c15a401e7069d0079c349401e70d070079c0b8401e702e30079c084c01e70d0b0079c20ac01e702150079c0dfc01e703850079c0eac01e703a90079c16ac01e7095b0079c18c401e70dad0079c0f3401e700f300a7c344c029f027700a7c0e9c029f057d00a7c21fc029f028900a7c0f5c029f020500a7c0804029f03cb00a7c14fc029f0d67068a403ce1c1200f38164803ce1a0a00f38375803ce1a0600f38212803ce0ad200f38685803ce05c600f381c2803ce06fe00f38318803ce079a00f38478803ce054a00f38695803ce0d3a00f38683803ce077e00f381dd803ce114600f382c0803ce05c200f38109803ce105600f3810a803ce0fae00f380798053e0d6e014f84d58053e10e2014f81eb8053e056e014f80638053e02de0abe8079c0b2401e70d050079c1bac01e70d030079c23c401e704250079c15a401e702e10079c0b8c01e702150079c084c01e707d70079c342c01e70a0f0079c20f401e703d70079c0adc01e700c70079c05bc157d00c980eb81a5a018f02b70063c3414018f06eb0063c1a74018f0d070063c0efc018f03bb0063c228c018f05c50063c1094018f0d2b0063c340c018f02c90063c0ac4018f09b70063c255c018f01ff06804011e1c12004780138011e0d3a004786928011e1a56004786818011e1a0a004783758011e1a0e004781df8011e0776004784518011e0b02004782128011e0ad2004781708011e05c60047810a8011e0fae004781d58011e0752004786858011e06ee004780238031e058e00c780748031e0bca00c780a78031e055600c7806380326056600c983ab80326001a00c983aa803260a0600c9851a8032605be00c983b7803260a7e00c981eb80326019200f38104803ce050a00f383a7803ce079600f38274803ce1ada00f38551803ce051e00f38089803ce1aae0c6a8064c382401930d050064c1bac019304250064c15a40193076f0064c0f5c019303a90064c0eac019305790064c3454019302df0064c34ac01930d030064c1a7401930d070064c0efc019303bb0064c228c019305810064c0b8c0193038b0064c0b24019303cd0064c123c019308f10064c032401e708af0079c358401e701630079c0a54097d00c780a78031e1a0a00c787048031e004e00c783eb8031e1a0600c783758031e008e00c782f28031e0d3a00c786928031e1a5600c786838031e077e00c781dd8031e114600c782c08031e05c200c781718031e042600c786858031e105600c7810a8031e075600c781d48031e02ba00c781398031e01e600c7814f8031e018e017d8689805f60412017d869f805f610e2017d84df805f6159e017d80be806561a820195816f8065600ea019580998065615660195864e8065618d60195822880656062e0195807e806560246019583b08065605aa0195818681302018f00f30063c0574018f014f0063c0aac018f00270063c340c018f0e090063c1a74018f0d250063c011c018f00e90063c34ac018f0d050063c1bac018f0d070063c0efc018f03bb0063c228c018f05810063c1714018f04250063c0b84018f02e30063c0854018f02130063c0eac018f03a90063c342c018f02c90063c0ac4018f06d90063c031c032b017d00cac1b24032b01c500cac2784032b07ef00cac0adc032b067b00cac1d9c032b05e900cac0254032b000b00cac2cf418d5017d8682805f60fae017d8681805f60dd6017d82f2805f6058e017d834e805f61a0e017d81df805f60776017d84df805f6032a017d81ac83612018f0e090063c0b24018f00270063c340c018f0d050063c1bac018f05c50063c1094018f06d90063c0ac4018f00f30063c0574018f014f0063c0aac018f069d0063c3494018f00470063c03a4018f02c70063c34ac018f0d070063c0efc018f03bb0063c228c018f05810063c0b84018f02e30063c0854018f02130063c0e24018f03850063c0eac018f03a90063c342c018f03770063c0a14018f0a2f0063c140c018f09c90063c14fc018f067b0063c13b4018f047f0063c3454018f03630063c031c02fb09af00bec1be402fb05e900bec0a44153500f38013803ce1a1600f380ae803ce04e600f380a7803ce055600f38681803ce1c1200f3834e803ce1a4a00f38023803ce01d200f38163803ce1a0a00f38375803ce1a0e00f381df803ce077600f38451803ce084a00f382b4803ce05c200f38171803ce042a00f38399803ce0b8a00f38109803ce105600f381c4803ce06fe00f383eb803ce1a5600f381d5803ce075200f38164803ce123200f38366803ce15c600f3818a803ce009200f3803a803ce012a00f380be803ce1a2600f38104803ce159600f38249803ce037e00f3826a803ce053a00f3824a803ce0d5e00f38079806ae07ae01ab8352814ea02fb03bf00bec0eec02fb06cd00bec0c5402fb02ab00bec246402fb02c700bec160402fb056900bec1ccc02fb082b00bec0ac402fb06d900bec161c02fb02b700bec2b2c02fb049300bec06fc02fb04d500bec0a7402fb07a500bec125402fb06af00bec19ec02fb02c100bec209407ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdb81518036e0d3a00db86838036e077e00db81dd8036e1a4a00db80798036e00ce00db83f38036e056e00db83648036e00d200db83668036e1a0a00db83eb8036e1a0600db83758036e0bca00db86958036e114600db82c08036e084a00db82b48036e0e6600db81f28036e105600db81c58036e070a00db81d58036e075200db81648036e079a00db84788036e029600db86898036e14ce00db85728036e1a2a00db829f8036e029e00db86888036e02ba00db83948036e02d600db80b68036e02e200db86bf8036e1aee00db82a28036e089600db80ea8036e06c200db81508036e036600db80db8036e15fa00db82228036e07be00db82a08036e052a00db81568036e01b6050a80aec382402bb) (ReplayFast.packedGroup 2 0x29f033900a7c1ccc029f038b00a7c0dfc029f037900a7c0ddc029f035500a7c2544029f0a6b00a7c1cac029f0a7900a7c1394029f01d900a7c087c029f048700a7c139c029f029100a7c254c029f0295025e4036e004e00db81708036e1c1200db81718036e042a00db81098036e008e00db81528036e1a16))))
def a4 : List (Nat × Nat) := [(35,0xf1060027c120020), (99,0x38a12e072830017e09f03700c005e00e), (100,0x3c41d80e8068033c15e0a9), (109,0x1fc0f1060027c120030), (121,0x1e20c004f82400c0030), (165,0x1c507f03941800bf050027c13a09902f00c005e011), (167,0x4401e20e506a033c18a0ba05b02b81520a004f827413208402800c002200e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf81e2802be079200af8212802be0ad200af84c3802be07aa00af81e9802be07a200af8034802be0ebe00af8139802be04ba00af8346802be09ba00af852d802be03de0e5c8034c091400d303d10034c0d4400d302690034c08cc00d304310034c0f5400d3026d0034c0e3c00d3035f0034c128c00d302510034c20bc00d30d730034c085c00d308db0034c10ec00d301ad03ed4019e0076006786928019e078a006781e48019e084a006787048019e0d3a006781ea8019e07a6006781e78019e004e0067863f8019e0dea006786368019e106a006783678019e0592006786848019e0782006786378019e007a006780238019e1906006780198019e0db2006783dd8019e113a006783408019e0fee006783e18019e01360067844f8019e00fa04b28023c08cc008f0e090023c1a74008f03c50023c0f24008f04250023c15a4008f09870023c0f54008f03d10023c009c008f00470033c1d7c00cf02730033c097400cf0a5b0033c08f40aad004781198011e004e004787048011e06ee004781368011e071e004784428011e1222004782518011e08a600478556820ba00770d25001dc0f14007703c9001dc109400770569001dc38240077069d001dc27ec007707ff001dc0f4c007703cf001dc009c00770c7f001dc1bd400770c6d001dc20d4007702c9001dc0b4400770d09001dc0f04007703bd001dc152c0077003b0023c2184008f06290023c012c008f00470033c320c00cf00330033c1b6400cf07af0033c201400cf05d10033c021400cf04b30033c0314075d004780238019e004e0067863f8019e1c12006786928019e0d3a006781e98019e1a12006781e08019e077a0067801d8019e10c2006783148019e0096006781588019e078a006781e48019e084a006782b48019e130e0067837a8019e0d9e0067826f8019e04e60067812e8019e1252006783468019e07e20067871b8019e05b20067803e8019e003606188023c009c008f0c7f0023c3824008f0d250023c1a74008f03d30023c3424008f03c10023c0ef4008f003b0023c2184008f06290023c012c008f03d10023c0d44008f02b10023c0f14008f03c90023c1094008f05690023c27ec008f09870023c10c4008f03d50023c0f3c008f06f50023c1b3c008f02c90023c0de4008f03770023c31c4008f075f0023c04a4008f06850023c09b4008f038f0023c2214008f0e0d0023c0d7c008f086d0023c36dc008f04a30023c16cc008f065f0023c0b64008f01f90023c320c008f02510023c2a74008f022b0023c20e4008f0c690023c0d04008f07fd0023c178c008f04470023c1214008f08f70023c1074008f027b0023c0cd40449003b8692800ee0a96003b81e2800ee0792003b8212800ee0ad2003b8704800ee0d3a003b84fd800ee07aa003b81e9800ee079e003b8013800ee18fe003b837a800ee18da003b841a800ee0592003b8637800ee007a003b801d8011e008e006786418019e00660067836c8019e0f5e006783dd8019e0ba20067844e8019e010a006783fb8019e013604b28023c3824008f0d250023c1a74008f06db0023c0f14008f03c90023c1094008f05690023c27ec008f09870023c10c4008f03d50023c0f4c008f03d10023c0f3c008f00270023c08ac008f02730023c0974008f04510023c113c008f0e430023c296c008f05570023c0784008f01ef0023c37c4008f033f035d400ee1c12003b8692800ee0d3a003b81e7800ee078a003b81e4800ee084a003b82b4800ee13f6003b8189800ee130e003b8013800ee18fe003b8697800ee18e2003b83af800ee0252003b8706800ee1b7e0c728013c3824004f02c90013c0ddc004f0d050013c009c007702e1001dc0b8c00770d03001dc342c0077069d001dc0ea4007703ab001dc1bac007707d7001dc0e140077037f001dc0e2c00770389001dc084c00770215001dc20ac00770d07001dc349400770425001dc0efc00770569001dc0eec00770047001dc0a940077003b0033c0acc00cf05030033c1dbc00cf03d70033c02bc00cf02c70033c01a400cf0067006dc179401b706cd006dc1b2401b70339006dc036c01e70d130079c297c01e70a670079c2b9401e706970079c0f3401e7048f0079c345401e7053f0079c211c01e704ef0079c088401e708f10079c1dec01e703650079c297401e707530079c20a401e7034d0079c067401e702a90079c126c01e701af054d4036e056600db81df8036e056200db80518036e0eb200db855a81512015f003b0057c0acc015f00470057c0a94015f0e090057c009c015f069d0057c341c015f03bf0057c0eec015f0d0b0057c0b84015f02e30057c0854015f07330057c3494015f02130057c20ac015f038b0057c0dfc015f03850057c3414015f06eb0057c0eac015f03a90057c16ac015f095b0057c1a5c015f0d130057c1d64015f00a30057c1514015f00af006dc0d5401b70a6b006dc13f401b70ac3006dc067c01b704fb006dc1c3c01b7023b0434402be054a00af835b802be0d7200af81b0802be069200af83ec802be0a9e00af847c802be036a00af8414802be0e5600af80d38112a00770047001dc0a9400770e09001dc009c0077069d001dc349400770d2b001dc340c00770d05001dc1bac00770d07001dc0efc007703bb001dc228c00770581001dc342c007702e1001dc0b8c00770215001dc1ccc007705c5001dc109400770213001dc20ac00770389001dc0e2c007707d7001dc0eac007703a9001dc0a8c007702c9001dc0ddc007700f3001dc01a40077003b0057c019c015f06cd0057c1b24015f07e70057c0ce4015f02b70057c036c015f02090057c1fbc015f09630057c344c015f053f0057c211c015f0d150057c1b64015f00c70057c0c2c015f00950057c0274015f009f0057c02dc015f014f0057c3444015f067b0057c13b4015f030f0057c35fc015f07cf0057c02bc02bb054500aec0b5402bb029d00aec0c8402bb036100aec2a2c02bb053b00aec0d3402bb01b700aec23d402bb049b00aec06bc1535) (ReplayFast.packedGroup 3 0xb5b0033c16e400cf0e1d0033c1474082d003b8692800ee078a003b81e4800ee0b56003b8212800ee1c12003b834e800ee07a6003b81e7800ee004e003b863f800ee0dea003b8636800ee106a003b8367800ee0592003b8684800ee0782003b81de800ee0562003b801d8019e00ce00db84308036e0c5200db80578036e190600db80198036e0db200db806d8057611be015d80a7805760c02015d82598057600fa089e80a7c0264029f009b00a7c146c0fed00f381bc803ce067e09a0806dc349401b703c5006dc0f2401b70425006dc15a401b70e09006dc1a7401b709fb006dc0f3c01b70027006dc31fc01b706cf006dc31c401b7075f006dc04a41b6d00af8704802be04d200af8119802be0d3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3c90033c109400cf05690033c27ec00cf02af0033c0aac00cf0df10033c218400cf06290033c048c00cf03050033c0c4c00cf09870033c0f5400cf03d30033c31fc00cf06f50033c34bc00cf03770033c0b4400cf0c710033c1d7c00cf05bb0033c09b400cf038f0033c221400cf086d0033c371c00cf04a30033c31f400cf02d90033c0b0c00cf) (ReplayFast.packedGroup 1 0x33c342400cf03c10033c0ef400cf0e090033c349400cf069d0033c0f3c00cf00270033c0f1400cf))))
def a5 : List (Nat × Nat) := [(19,0x78830013e090), (29,0x78830012006001800bc040010), (35,0x65f078838419e0c90600260120020), (51,0x7f03e01e20e1060024009203001680a4040010), (52,0x1c408003f41e20e5070833c192099), (87,0x197c1e20e106783241800ae04c8240060020), (121,0x1ca0c905b82a414c099), (167,0xd6212f03e813c076037010007c03a00e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b0033c0a9400cf0d250033c0f1400cf03c90033c16ac00cf0e090033c1a7400cf03d10033c009c00cf03770033c342400cf03c10033c0ef400cf017d0033c08cc00cf02690033c019c035b028700d6c067c035b019d00d6c1c44035b024500d6c2624035b063900d6c117c035b043b00d6c096c0725019d8143806760466019d80ce806b61082084480cec094c1bad006787048019e1a4a0067834e8019e07a2006781e28019e0792006782d58019e02fa006780d58019e18ee006781348019e0466006781588019e0076006781528019e084a006782b48019e079e006781bc8019e06ee006786388019e00ce019d86e78067618e6019d86098067605be019d86e58067609ba019d80348123200cf0e090033c349400cf069d0033c0f4400cf03c50033c0f2400cf05ab0033c05f400cf01ab0033c00ec00cf03d50033c0f3c00cf00270033c31fc00cf06f50033c342400cf03c10033c0ef400cf0c6f0033c1c4400cf006700cec00f4033b0a3700cec0674190501ab8145806ae06a601ab812181662033b0c7500cec3494033b03c500cec0f24033b042500cec15a4033b0c7700cec372c18a1006787048019e1a4a0067834e8019e07a6006786388019e078a006781e48019e0b56006781ea8019e1a12006781e08019e077a006780138019e0076006783888019e146e0067863a8019e028e006781e78019e18de006781888019e18fe0067801e8019e02fa006781198019e054a006786368019e106a006783678019e00ce019d8528806760e72019d816f8067618ee019d86148067618260e4e80bec00ec02fb02a500bec349402fb03c500bec0f2402fb05ab00bec109402fb0e0900bec1a7402fb07ff00bec0f4c02fb03cf00bec009c02fb0c7f00bec1bd402fb0c6d00bec20d402fb02c900bec0b4402fb0d0900bec0f0402fb03bd00bec152c02fb017d00cec2184033b062900cec012c033b01a700cec31dc033b019d00d5c067c03570c8300d5c00cc035706d900d5c1ebc0357080500d5c17440357008500d5c12cc035700c501d74067e050e019f81ea8067e07a2019f81158067e04e6019f812e8067e1bea0a5a80cec3824033b0d2500cec1a74033b03c500cec0f24033b05ab00cec00ec033b02a500cec152c033b017d00cec069c033b03d300cec0f3c033b002700cec31fc033b06f500cec0b24033b0c7100cec1a14033b019d00cfc058c033f019f06414069e04ce01a78145830aa033f0d2500cfc152c033f03c500cfc0f24033f0e0900cfc1a74033f002700cfc0b44033f02db00cfc0a24033f085f00cfc3834033f073f00cfc373418e5019d80ce8067e1c12019f86928067e0d3a019f81e98067e079e019f80138067e18fe019f837a8067e0456019f841c8067e0e86019f80b18067e0512019f862a81542033b0e0900cec3494033b069d00cec0f44033b035100cec0f54033b03d300cec0f3c033b002700cec31fc033b06f500cec0e44033b093b00cec08fc033b01e900cec1554033b016300cec09b4033b028900cec09440945017d8158805f60076017d8152805f61a4a017d81e2805f60792017d82d5805f6084a017d8704805f60d3a017d83ff805f607aa017d81e9805f6079e017d8013805f618fe017d837a805f618da017d841a805f60592017d8168805f61a12017d81e0805f6077a017d8388805f6146e017d81ae805f618ea017d80be80676109e019d863b80676032a019d8641806760066019d836c806760f5e019d8402806760ba2019d8042806760966019d8062806761272019d81d78067618fa019d8150806760abe019d843e8067604aa019d84208067606e2049c80cac0a1c032b0e0900cac08ac032b0a6f00cac09cc032b038100cac0cfc09b9017d8692805f6078a017d81e4805f60b56017d8704805f60d3a017d81ea805f61a12017d81e0805f6077a017d8013805f60076017d8388805f6146e017d863a805f6079e017d8637805f60622017d863f805f6007a017d8158805f6054a017d81e9805f607a2017d837a805f60d9e017d8164805f618e2017d8342805f6028e017d80b1805f604ce017d81c6805f60516017d81a9805f608ae017d8616805f6118a017d8416805f60472017d816a805f60496017d80b8805f61906017d83ca805f60222017d8703805f61246017d81cd805f60a76017d8148805f602ca03b080b8c0a2c02e3022b04254058e18e20163863a8058e1a4a016381e28058e0792016382128058e0ad20163863b8058e1b96016380948058e0c5a016380bb8182200cf03d50033c0d7400cf02b10033c109400cf05690033c1ffc00cf03d30033c0f4400cf03cf0033c0b2400cf03910033c094c00cf033d0033c379400cf049d0033c275c00cf02a10033c16cc00cf06730618400ee1a4a003b81e2800ee0792003b82d5800ee084a003b82b4800ee1c12003b834e800ee07a6003b81e8800ee004e003b863f800ee0d9e003b8684800ee130e003b801d8019e1c2a006784018019e1902006780338058e18f6016381198058e04d2016381d38058e0706016381368058e04de016381c28058e18ea016383af8058e18fa0163851c8058e02ba016381b48058e047a016386428058e10aa0163819e8127a00cf0d090033c1b3c00cf0e090033c349400cf069d0033c00ec00cf08030033c0abc00cf03d10033c385400cf02ab0033c320400cf03c50033c0f2400cf09a30033c109400cf05690033c27ec00cf05ab0033c0f4c00cf03cf0033c009c00cf0c7f0033c0f0400cf03bd0033c37c400cf08610033c18a400cf006700b1c28e402c708df00b1c0e4402c7033b00b1c08fc02c7015d00b1c31f402c7021100b1c093c093d015d8084805760036015d832480576011a0788806dc28e401b70391006dc0dac01b70369006dc1bb401b703d5006dc0f4c01b703d1006dc0f3c01b70379006dc0ddc01b704df006dc08ac01b70277006dc22cc01b70691006dc097401b70451006dc127c01b701f9006dc079c01b7067f006dc215c01b70763006dc0cdc0805) (ReplayFast.packedGroup 3 0x16b0473406d6024601b5806b8143203670d2500d9c0f14036703c900d9c05f418e901af8115806be04da01af8144806be071e01af8251806be04a201af8417806be107201af811d81542035b0c7100d6c3424035b06cf00d6c3824035b0d2500d6c1a74035b006700d6c200c035b02af00d6c3204035b03d100d6c3854035b003b00d6c0a94035b03c500d6c0f24035b05ab00d6c0f54035b03d300d6c009c035b0c7f00d6c0b24035b03c100d6c0ef4035b0c6f00d6c1c44035b0a3700d6c31d4035b014700d6c05f4035b026700d6c0a2c035b035300d6c2314035b0c2d00d6c09f4035b085500d6c05c4035b0c8300d6c3754035b03a700d6c09bc1ba5017d8212805f60ad2017d86e5839e200cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d500b5c0f4c02d703cf00b5c009c02d70c7f00b5c1bd402d702c900b5c0ddc02d703c100b5c0ef402d70c7100b5c06b402d7086100b5c069c02d7062900b5c31dc02d7012900b5c06cc02d7028900b5c0e3c02d7088500b5c21b402d701af00b5c31f402d702d900b5c320c02d7001b00b5c1e6402d708f100b5c044402d705d100b5c0e6c02d7) (ReplayFast.packedGroup 1 0xb5c382402d70d2500b5c1a7402d703d100b5c019c02d70e1500b5c342402d706cf00b5c200c02d7030500b5c00ec02d702a500b5c0f1402d703c900b5c16ac02d7))))
def a6 : List (Nat × Nat) := [(29,0x3c418009003000c0040010), (51,0x3c418009003000c005e010), (109,0x7102000ff07883941c20d8067832015e094), (174,0x7d02680ec06002d014808003e01d), (177,0x3f81f80f806002400dc04901f00ec06e010), (181,0x3f81e20c00480180060010), (184,0x1f20f1070837019e0a0), (190,0xd621c407f03f01f007d03200c005a029), (202,0x3880ff078838419e0c00570274120030), (206,0x1fe0f1070832414009d), (207,0x3880ff078838419e0a0), (211,0x7101f20f10728384140099), (213,0x1f20f107283841920b7), (215,0x7e83c41ca0e106782ec140099), (218,0x17f03c81d80dc0670278124052026)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b781ea806de1c1201b781bb806de110a01b7864c806de1a3201b781e7806de0a9601b78706806de1bbe01b78673806de00ea0d94805dc109401770569005dc00ec0177086b005dc0f5c017703d5005dc0f3401770027005dc382401770d09005dc0f04017703bd005dc02ec036f091b00dbc1c44036f0a3700dbc0f2c036f0dcb00dbc2c94036f0c13044f402ee1c1200bb8164802ee084a00bb82b4802ee079a00bb8342802ee056200bb801d802ee10d600bb81eb802ee004e00bb83ef802ee07aa00bb81e9802ee06f200bb81bb802ee1a1200bb84c3802ee0ebe00bb8136802ee071e00bb8442802ee146e00bb8251802ee08a600bb86f7802ee058600bb8417802ee077600bb81df802ee1a0e00bb81e2802ee0a8e00bb805d806de005201b780b5806de046601b78134806de148e01b782468119a02d702b100b5c0f3c02d703c100b5c152c02d70e0d00b5c0fbc02d705b300b5c048c02d7000b049f402ee007600bb8013802ee1a1200bb81e0802ee077a00bb868c802ee19d600bb8312802ee148a00bb800a802ee00aa00bb82c9802ee1bbe00bb8658802ee008e0ce2801dc009c00770e09001dc0b24007702d1001dc3424007703c1001dc0ef4007706cf001dc34bc00770c6d001dc349400770c7f001dc20d4007703c5001dc1a74007703c9001dc10940077043f001dc15a40077003b005dc0b1c01770905005dc247c017709fb005dc0b5c0177016b005dc0b7401770879005dc1f4c017701b7005dc06cc01770627005dc06f401770c7b005dc06fc01770e45005dc31a401770927005dc02ec038b029700e2c00cc038b043300e2c320c038b028d00e2c09cc038b022904c2402ee173600bb848f802ee07aa00bb81e9802ee07a200bb81e7802ee0dea00bb85e1802ee085200bb8021802ee015a00bb805d8071617b601c585e28071602c20a2480e0c0a5c0383043300e0c0a34130901bf8684806fe078201bf8367806fe1a5e01bf8013806fe18fe01bf8704806fe1a4a01bf834e806fe078a01bf81e4806fe007601bf8636806fe106a01bf8212806fe0ad201bf821f806fe120a01bf8168806fe02d601bf816e806fe0fa601bf80db806fe037a01bf863d806fe07aa01bf8682806fe078601bf81e3806fe123e01bf84fd806fe037601bf8642806fe06ba01bf81de806fe036601bf8313806fe067201bf85cd806fe0db601bf81e8806fe079e01bf844f806fe18e601bf860e806fe1cba01bf80c1806fe01e601bf8019806fe131e01bf80f3806fe190601bf812f806fe050208a680dec0b44037b042500dec15a4037b091f00dec27ec037b0b9b00dec0f3c037b031300dec1bd4037b01bd00dfc227c037f012300dfc13d4037f013900dfc04ec037f051d00dfc10cc037f068b0214406f601ee01bd8194806f6079e01bd8189806f6123e01bd8410806f60ffe01bd81e9806f600fa01bd860e806f6086601bd8184806f6087a01bd8382806f60d3201bd809e806f607f601bd8177813120377032900ddc247c037703d300ddc0f3c037706f500ddc041c03770c3b00ddc1ea40377056500ddc19140377060b00ddc180c037702ff0345406de05a201b78704806de1a4a01b7834e806de078a01b781e4806de02d601b7816e806de0fa601b7843c806de084a01b782b4806de004e01b7863f806de007601b7848f806de13f601b7816b806de058e01b781e8806de0d9e01b78164806de1a1201b7870a806de1c8a080280d9c0f3c036707ff00d9c20840367091f00d9c0ca4036703d300d9c1bd40367003d00d9c1c64036701ad00d9c10cc178501ad807c806b6065201ad8189806b605fa01ad831f806b60d6a01ad81fb806b60aca01ad8179806b60202050880b5c349402d703c500b5c0f2402d7042500b5c15a402d70e0900b5c1a7402d7002700b5c31fc02d7003b00b5c247c02d709fb00b5c0b5c02d70c6d00b5c20d402d7043f00b5c241402d702c700b5c1ffc02d703d500b5c0f4c02d703d100b5c0f3c02d706f500b5c1b3c02d702c900b5c0b4402d70d0900b5c0f0402d703bd00b5c31c402d7075f00b5c2c7402d70b2f00b5c043c02d7012900b5c09b402d7038f00b5c2de402d7006700b5c189c02d7016b00d6c3854035b0e1900d6c0c14035b0c8500d6c239c035b0aed00d6c2014035b05d100d6c1c4c035b008100d6c05b4035b017700d6c2044035b043700d6c285c035b09fd00d6c1504035b0c7d00d6c31ec035b0aff01f2405ae1a12016b81e0805ae077a016b8013805ae18fe016b8704805ae1a4a016b834e805ae078a016b81e4805ae0076016b8636805ae106a016b8212805ae0ad2016b821f805ae120a016b848f805ae13f6016b8638805ae0dea016b83af805ae16f2016b8033805ae0c4e016b81c7805ae0d9e016b8597805ae05ae016b8697805ae05a2016b8596805ae1846016b8642805ae18e6016b819f8274a00cf03cf0033c04a400cf091f0033c181400cf0a8d0033c04d41865003b8704800ee1a4a003b834e800ee1042003b81e8800ee079e003b81e2800ee0792003b8367800ee1a12003b81e0800ee077a003b82d5800ee0076006781528019e00ce016b870a805ae1006016b8640805ae061e016b8182805ae0dda016b80b5806b6109e01ad8143806b6147201ad846f806b604ea01ad863b806b6065201ad80d6806ce10c201b3849d806ce047e01b38314806ce03d201b3843e806ce08ee01b3863e806ce05b201b3809381da2035b0e0900d6c3494035b069d00d6c05ac035b084f00d6c31dc035b03c500d6c0f24035b08df00d6c0ca4035b006700d6c3204035b027500d6c16ac035b0a3900d6c0a1c035b06ed00d6c0f44035b0e1500d6c3424035b06cf00d6c200c035b030500d6c0f3c035b030f00d6c00ec035b02a500d6c0f54035b03d300d6c009c035b03c100d6c0ef4035b0c6f00d6c1c44035b035d00d6c0674035b025300d6c0cf4035b054b00d6c1274035b0dd100d6c03ec035b012300d6c07ec035b05fb00d6c11dc035b013b00d6c0b540981) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b78430806de056201b78435806de07ae01b783ef806de07aa01b781e9806de1c1201b78684806de130e01b783af806de04da01b781c7806de06be01b78252806de094601b780fc806de058601b780de806de036e01bf80df807161a0e01c585b4807161a4e01c581df807160a8a01c5844380716068201c5814a8111a037f002900dfc0e3c037f03d500dfc09b4037f04a300dfc0b0c037f037700dfc2214037f03d300dfc0f14037f054b00dfc05ac037f054700dfc03b4037f0a9f0364406de07aa01b78704806de06ee01b78442806de19d601b7864c806de002a01b680dec09b4037b037900dec0ddc037b023300dec09a4037b006900dec123408cd01b78365806de077601b781df806de1a0e) (ReplayFast.packedGroup 2 0x6fe1c1201bf8164806fe084a01bf82b4806fe079a01bf8342806fe10d601bf81eb806fe1a1201bf81e0806fe0a9601bf80df80716079601c586e580716164a01c587078227a037f029f00dfc0f54037f0e0900dfc3424037f028900dfc06bc037f016b00dfc00b41a61))))
def a7 : List (Nat × Nat) := [(29,0xf10600240060010), (51,0x6b10e2047810007f03c818403e019), (93,0xd621c407f03c41c20c004c024006002f), (181,0x65f31b174438810007e83c41ca0e106401e40dc03e01800bc02200e), (214,0x6b104001f40f206102d00f006e032010007c032005), (217,0x358955038808003e81e40e006101800bc03e019), (219,0x76b0e203f81e20e1060027813206e01800bc040011), (221,0x1ac4d5e5540e202000fa07903080bc03e01d), (222,0x38810007f03f41e20e5070832415c099), (223,0x358997cba21c407f03c41c20c8060028013203e01800bc03c011), (224,0x15503880ff07703501a00cf06480bc03e00f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18780e18061e030e01b7844f806de07e201b7832c806de15ee01b7804a806de0a8e01b784ed806de01c601b7868b81612030f002d00c3c1714030f042500c3c01f4030f0df900c3c055c030f034f00c3c151c030f026f00c3c1cc4030f020b00c3c061c0905016f801d805be0776016f81df805be1a0e016f81e2805be008e016f82a4805be005a016f83ae805be07a6016f81e7805be004e016f8684805be0782016f8229805be028a016f82a3805be01c6016f80ab805be113e016f8035805be0f7e016f82f4805be1a2e016f85cc833b202af002d00abc01f41bcd0145811980516050e0145843e80516047a0145848b8051610820145812381262019303bb0064c0efc01930d070064c0f140193075d0064c0ac4019304250064c15a40193003b0064c21ac019303d70064c0f4c019303cf0064c3824019302c90064c3424019303c10064c0324028b019500a2c1524028b002d00a2c039c028b07af00a2c269c028b009500a2c179c028b056b00a2c17fc028b04ad00a2c15b4028b0d1700a2c227c028b000f020b40326077600c981df803261a0e00c981e2803260eba00c98212803260ad200c9801d8032610d600c981eb8032607a600c981e780326004e00c9870480326059200c9868480326078200c9822980326033e00c982a480326005a00c98073803260f5e00c984d380326012a00c982f3803260bfe00c982568032619da00c980098227a002b0425000ac15a4002b05ab000ac00ec002b0027000ac3824002b02c9000ac3414002b03cd000ac0054019302e10064c0b8c01930d030064c342c0193069d0064c0ea4019303ab0064c34ac019307d70064c256c019303850064c0dfc019302130064c085401930d070064c0efc019303bb0064c228c019307250064c05bc01930d130064c1054019302770064c0324028b03a700a2c1514028b057d00a2c3444028b02df00a2c0a24028b030500a2c0f5c028b031700a2c0f2c028b032900a2c0c7c028b01b700a2c0a94028b0d5500a2c31ac028b012700a2c1e3c028b013d00a2c055c028b0d5900a2c133c028b01450489406de01fe01b78635806de00160df280b7c009c02df001500b7c0b8402df0e0900b7c0b8c02df021500b7c340c02df0d2b00b7c1a7402df0d0700b7c0efc02df03bb00b7c1c9402df06cb00b7c228c02df042500b7c15a402df03cd00b7c341402df07d700b7c22e402df021300b7c342c02df083900b7c0b2402df08f100b7c171402df003b00b7c0ac402df00d300b7c06dc02df02a500b7c1f7402df0dad00b7c019402df074300b7c1b2402df03d700b7c237402df016f00dfc255c037f09b700dfc2b7c1a0101b78212806de0ad201b781e6806de01a601b78158806de1c1201b7834e806de1a0e01b781df806de077601b78451806de1a0601b78682806de0fae01b7845c806de059201b78478806de05c201b78171806de042601b78695806de075601b781d4806de0b8a01b7805d806de0d9a01b780db806fe079601bf86d5806fe158a01bf86b4806fe02de01bf8364806fe12ae01bf84db806fe15be0d0080dbc3824036f069d00dbc341c036f03bf00dbc0eec036f02e100dbc0b8c036f021300dbc342c036f083900dbc3414036f07d700dbc0eac036f03a900dbc340c036f028900dbc357c036f0a8700dbc20bc036f06c900dbc0afc036f0acf00dbc017c0dad00bb83e3802ee0ca200bb82c9831aa002b0425000ac15a4002b03cd000ac00ec002b0027000ac3824002b02c9000ac3424002b03d1000ac21ac002b00bb000ac06dc002b0861000ac0054037f02a500dfc246c037f07e100dfc0eec037f080300dfc385c037f03f300dfc06fc038f017d01e5406fe078a01bf81ea806fe06ee01bf8136806fe110a01bf80d7806fe0a8e01bf82a4806fe1c2201bf82a5806fe04d206e8800ac2184002b07df000ac1094002b0569000ac0f34002b0e09000ac261c002b075f000ac16ec002b026d000ac0054037f023300dfc09a4037f03a700de400561c12001581c780056084a001582b480056130e001581ea8005604da00158251800560586001581e980056094a001580f98005605b2001581bb80056110a001581e78005610d6001581eb80056062600158684800561c1a001580df80056038a00158451800560d920015800a8071e1a0e01c784978071e0a7a01c785ab8071e0b720be2800ac0f4c002b03c5000ac152c002b0547000ac36cc002b00ed000ac0054038f005500e3c2734038f05a704cb4071607a201c58704807161a1201c581dd80716100601c5870b80716077e01c58182807161a0e01c581e2807160a9601c582a380716002e016a80dfc1094037f056900dfc21ac037f03d700dfc0b44037f0d0900dfc1b2c037f0d1900dfc33ac037f0ce300dfc339c037f080300dfc305c037f030503b0406de017601b7801d806de10d601b781ea806de07a201b78212806de0ad201b78013806de1c1201b78164806de1a1201b781e0806de077a01b780db806fe123601bf8388806fe100601bf870b806fe146e01bf80be80f2a036f00bb00dbc1094036f056900dbc00ec036f086b00dbc0f5c036f03d500dbc0f44036f002700dbc3824036f037700dbc3424036f03c100dbc1d7c036f026d00dbc2214036f0a3700dbc3784036f0def00dbc21bc036f080100dbc200c036f0e1700dbc1c6c036f0ddb00dbc0f14036f054700dbc005c036f016b00dbc152c036f02690374405ae139a016b803a81d8201770425005dc15a40177003b005dc21ac017703d7005dc009c017707df005dc0f3401770e09005dc0b2401770d09005dc0f0401770685005dc02ec02d7086100b5c06dc02d702a500b5c246c02d707e100b5c071402d7054b00b5c06fc02d7002900b5c05ac038f03cb00e3c372c038f0b2500e3c383c113d016b8144805aa038b02b100e2c1094038b056900e2c21ac038b03d700e2c0f44038b03cf00e2c0f34038b0e0900e2c3424038b03c100e2c373c038b03ef00e2c304c038b02df00e2c06f41b55) (ReplayFast.packedGroup 3 0x3cf00c3c1714030f042500c3c1b64030f09a700c3c01c40995016f8014805be079e016f82b4805be10d6016f81eb805be0626016f83ae805be1822016f8158805be1c12016f8164805be0192016f8683805be077e016f83ad805be0db2016f8655805be01f6016f8004805be177e016f8385805be1bd2016f8030805be00ee016f84ca805be0d160af88064c0f140193054b0064c1524019300e703d34011e0eba004782128011e0ad20047801d8011e10d6004781eb8011e07a6004781e88011e079e004782e28011e1c12004781648011e1a12004781e08011e0776004781df8011e1a0e004781e28011e0192004782a58011e046600478023805be0a92016f8016805be0db2016f80b78061e033a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4782e08011e004e004787048011e059200478023805be1146016f8365805be1bde016f8366805be1822016f8014805be17fa016f80ca805be02de01b78119806de04d201b780c3806de0a9201b781e2806de1a0e01b781df806de0eb601b78167806de08ce01b78280806de04de01b782a2806de0b5e01b784f48326a030f075d00c3c0f4c030f) (ReplayFast.packedGroup 1 0x11e0eba004781588011e079e004782128011e0ad20047801d8011e10d6004781eb8011e0626004781948011e07a6004781438011e0b8a))))
def a8 : List (Nat × Nat) := [(10,0x1ac41fc0f106002400c0030), (35,0x35887101fe0f1070830013009003e80c005e020), (93,0x15501980c806001b80bc04f01f00c005e02000f8064022004), (100,0xcbe0ce06401e406e03000f806402200e), (162,0x1fe0f107083341920a0), (171,0x7d027813407603001780b4040011), (181,0x790268124060029012008002200c), (195,0x6b10e204b80c804f01800bc02200e), (226,0x17443880f1066032018007901800b8040011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25d006dc2c3401b704030112403260d9600c9837a80326114600c986dd837ba015f04250057c15a4015f003b0057c21ac015f03d70057c011c015f000b0057c10c4015f03d50057c0f4c015f03d10057c0a1c015f0e090057c0ddc015f00c90057c0d44015f00db0057c08cc015f02690057c0914015f00af00d8c28e4036303a700d8c0da40363039100d8c08340363033b00d8c0e1c0363046300d8c10ec0363034d00d8c05ec036301ef00d8c1a44072500af8122802be1c1200af8134802be046600af8430802be0d9200af81e8802be06a200af81e2802be004e00af8365802be0db600af8218802be07a600af8143802be007600af8684802be07e600af8057806c60a9201b18015806c6036201b984cb806e60a8a01b98155806e6124e01b98420806e6092e01b980db806e60a8e01b98105806e610ae01b9821d806e604fe01b980d1806e60b9601ea80dbc1b24036f06cb00dbc23fc036f00550701406c61c1201b18134806c6007601b18157806c60d4e01b182a3806c604de01b18105806c6125a01b18231806c60306047e806dc109401b70569006dc00ec01b7086b006dc0f5c01b70047006dc002c01b700c9006dc218401b706c9006dc0f1401b70027006dc1b2c01b708a3006dc0f5401b703d3006dc0f4401b703cf006dc0a1c01b70e09006dc152c01b701b9006dc152401b701b7006dc067c01b70af5006dc06c401b7033b006d406e60b3e01b9802a806e600be01b9828d8354a036f06db00dbc10c4036f03d500dbc0f4c036f03d100dbc0f3c036f028700dbc00ec036f0e0900dbc1524036f01b700dcc09cc0373025d00dcc03b403730e0300dcc390c0373005500dcc169c18b900c981e280326004e00c9836580326084a00c982b480326007600c984358032607ae00c9836d80326086200c981ea80326079e00c98143803261c1200c981bc803261bde00c983668032606ba00c980bf803260a9200c9801580326019201b98119806e6033a01b980e1806e6038e01b982ab806e61bb201b9848b806e6147201b980dc80746050201d180e28074608f601d180fe8074615ee01d180e880eca038f01c300e3c2104038f026300e3c0e44038f033d00e3c0834093d01c581ea8071606ba01c5836d80716086201c582ab80716122e01c580dc80716050201c5823d807160a3e01fc80bfc0a1c02ff022b00bfc29bc02ff027300bfc0e1c02ff038102334002e0652000b836d8002e07aa000b81e88002e079e000b801d8002e1c12000b81bb8002e1a12000b81e08002e0776000b84018002e1c2e000b81df8002e07e6000b81578002e0556000b81828002e1a0e000b851c8002e078a000b81b48002e038e000b8005805fe0676017f811f805fe0392017f80e2805fe0a8e017f8119805fe04d2017f8106805fe0f1e017f821d805fe08c6017f8048805fe0522017f80bd805fe02fe01d982db80766072601d98154824920393039100e4c08440393024f024f4071e1c1201c786848071e077601c781f98071e147201c781c88071e04a601c7819e8071e02de01c780e28071e047a01c781068127a02df0a3900b7c0cf402df025300b7c0f5402df035d00b7c0dac02df027500b7c0a1c02df037900b7c09bc02df023100b7c084402df048100b7c22ec02df046700b7c101402df038105374002e06d2000b81e28002e0076000b80138002e1c12000b81bb8002e08a6000b80cf8002e0a92000b8005805be0a96016f8119805be04d2016f811e805be041a016f821d805be08c6016f819980e4a001703050005c3424001703c10005c0ef40017000b00b7c37b402df0d1706f94011e0076004780138011e1c12004781648011e056200478023805be10c2016f80b78071e114601c783658071e114a01c783648071e037e01c780418071e077e01c786838071e078a01c780e380726015e05488041c00ec010700290041c1d74010703d50041c0f4c010703cf0041c009c01070e090041c2654010705450041c01ac01070c0d0041c0d04010702710041c0d6c010702ad0041c020c0393044700e4c16a40393029505814071e056201c781e98071e007601c781e28071e0a9601c780ca806da037f002900dfc0f4c037f03cf00dfc053c030d01b7836d806de086201b781ea806de07a601b781e8806de079e01b78143806de1c1201b782a4806de1c6e01b78139806de04ba0e4280cac03b4032b0109054f405be07a2016f8023805be06a2016f8430805be0eba016f8158805be084a016f82b4805be0076016f8435805be07ae016f836d805be0862016f81e9805be079e016f8143805be1c12016f8164805be1a12016f81e0805be0776016f81df805be1a0e016f81e2805be02de019581198065604d20195812280656015e019582a480656005a019580c380656012a019580ca806de113e01b781f8806de055601b78493806de108201b7824b806de01c601b782a3806de041601b7842b806de087601b7813f806de034601b782e5807aa01c700e300dbc1acc036f0d1b050440656005a019582e280656084a0195803e806561bf2019580ab806560306019582a3806560416046280b7c0eec02df03bf00b7c341c02df03c500b7c218402df003b00b7c382402df02c900b7c342402df03c100b7c152c02df016f00cac0654036f054900dbc061c036f009500dbc17fc036f050f00dbc227c036f001300dbc346c0cb5019584308065605620195836d806560862019581ea8065607a6019581e880656079e0195814380656007601958013806561c1201958684806560782019581158065604e60195812e8065614b601958721806560de6019581c8806560676019581f88065603de019584eb806561b160b6a80b7c0ac402df06db00b7c10c402df03d500b7c0f4c02df03d100b7c0f3c02df028700b7c009c02df0e0900b7c0de402df037700b7c0a5c02df002d00b7c00a402df0cb100b7c08ac02df027300b7c097402df0a6100b7c1eac02df0aa500b7c390c02df022500b7c0ed402df0e3300b7c0cb40805) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4781e98011e07a2004781e78011e0b8a004781648011e0eba004780168011e0db2004780c38011e0f5e0047804e8011e0ba2004786ca8011e010a0047849c8011e07de004782a38011e067e004781a78011e04620047812a8011e15e6041e8005c0f3c001704250005c15a40017003b0005c21ac001703d70005c0c4c001706db0005c0f4c001700270005c3824001703790005c3414001703c30005c011c0017000b0057c228c015f06cb0057c1bd4015f00af0064c341c0193092f0064c14f401930b570064c28e4019302750064c2d7c0193036b0064c0af401930d530064c032401b70861006dc0cec01b7023f006dc1b2401b701c9006dc057401b70be3006dc14dc01b705ad006dc0a4c01b7) (ReplayFast.packedGroup 2 0x23c0a94008f019f0023c0f14008f05490023c246c008f03bb0023c1094008f05690023c0f5c008f03d10023c0a1c008f03c10023c0ef4008f07110023c0674008f054b0023c011c015f08030057c385c015f03f30057c0c14015f016f0057c1d84015f05470057c02440f1d004781ea8011e06ba004782128011e0ad2004781eb8011e0862))))
def a9 : List (Nat × Nat) := [(5,0xd621c407f83c41c20c004801f4060020), (35,0x358997cc6c1c407f83e01e20e5070827813009003e80c0042011), (65,0xbf05540e203c418009c04c824006002f016008003e01d), (113,0x2200c004e013c09a030014808002200e), (183,0xe203fc1e20e5070833415e09d), (191,0x7101fe0f1072838419e09d), (202,0x7d0268124076030017807c03a011), (219,0x174013c09c04801f409e04d01d80c0040011), (223,0x1ac438807d032013c06002f010007c03a011), (226,0x7102000ff07083781b80d0064830015c0ac04f0274130090), (227,0x3fc1ca0e106f832414209d), (228,0x1ca0e106c035419a094)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd230061c1f34018708e70061c2f8c018704270061c0084018700d90479400b61c12002d8682800b60dd6002d81e4800b6078a002d8683800b6000e002d85ab800b60a7a002d8497800b6002a002d843c800b6077e002d81dd800b61236002d8013800b60d96002d837a800b60076002d81e1800b61bba002d86dd800b602fe002d80b7800b61a46002d81f5800b607c2002d8015803fa000f0e090003c3414000f06eb0003c0054000f08790003c0a1c000f03c90003c0f14000f0d070003c0efc000f03bb0003c246c000f00270003c1b2c000f06f50003c0f4c000f03cf0003c00ec000f03c30003c0f1c000f00290003c001c005b08610016c2294005b06c90016c1514005b09950016c020c005b004b0016c249c005b006b0016c25b4005b09990016c2644005b08cd0016c348c005b08410016c24a4005b02cf0016c09cc005b04cb0016c0fac005b00990016c026c005b051b0016c270c005b08a10016c1584005b09c50016c187c07fd000787048001e1a0a000783758001e002a0007836d8001e050e000780138001e0792000781e28001e1a0e000781df8001e0776000783658001e07aa000781e98001e07a2000781e78001e0076000783668001e000e002d81ae800b6005a00c382a28030e132a00c381a08030e04e200c383c18030e147e00c3816a8030e052a00c382238030e03f200c380fb8030e100e00c382908030e067a09028016c00ec005b0e090016c3414005b06eb0016c0f24005b03c50016c341c005b00270016c0efc005b03bb0016c1b2c005b06f50016c0054005b02dd0016c21e4005b00290016c0f3c005b06cd0016c0c44005b00070016c0f0c005b017f0016c0fac005b002d0061c0ac4018702870061c246c018703d30061c0abc0187007d0061c055c018703e10061c09bc018702310061c09540187090f0061c0b3c018704b30061c026c018700950061c1bc4018705e70061c0b14018701c501ed400b60562002d81df800b60776002d8704800b60592002d8682800b60786002d81e3800b612ce002d8691800b60dbe002d860881d6a002b0e09000ac3414002b06eb000ac0f24002b03c5000ac341c002b03bf000ac0eec002b091b000ac009c002b06cb000ac1bd4002b03d3000ac0f3c002b003b000ac0b24002b03c3000ac0f1c002b040d000ac163c002b00150016c2184005b06c90016c00b40187092f0061c14f401870b570061c1bb40187030f0061c0c1401870b0b0061c011c018700c30064c0b6c0193075f0064c2a5c019307cd0064c34ec019308e70064c109c01930be30064c16740193014902e34030e007600c387048030e1a0a00c383758030e079200c381e28030e1a0e00c381df8030e077600c380138030e0d9600c3848d8030e002a00c384308030e0d9200c380168030e125e00c385ab8030e0a7a00c385858030e008e00c381828030e07a600c380258030e078600c381e38030e081a00c382c78030e019200c381ed8030e04d200c380618036e152e00db813681ba201870e090061c3414018703c90061c00ec018706eb0061c009c018703c50061c341c018703bf0061c0eec018706cb0061c246c018703d30061c0054018708610061c1b240187004b0061c00b40187053d0061c2d5c0187092f0061c0c1401870b0b0061c011c018700c90061c0f6c018702690061c08cc01870a7d0061c0f3c018702c90061c0f0c018703c70061c3054018708e70061c0b7c018703a70061c0b340187026d0061c193c018703cb0061c337c018700c3006dc230c0af500c981e780326061e00c9837a8032610d600c981e8803261a0a00c981e180326078e00c983b0803260a2600c983e880326183200c9864780326015200c982b4803260b4603a28023c1bd4008f03d30023c0244008f0a270584400b60792002d81e2800b61a0e002d81df800b60776002d8704800b61a0a002d8375800b6002a002d8430800b60d92002d848d800b6004e002d8365800b607a6002d801d800b60786002d8158800b6114a002d86da800b60a8a002d8041800b607d6002d8493800b61a76002d8115800b61072002d84c3800b60ebe002d852c800b61abe002d80de800b607c2002d8161800b607b6002d807682a7a002b0e09000ac3414002b06eb000ac0f24002b03c5000ac341c002b03bf000ac0eec002b091b000ac00ec002b086b000ac1b34002b00150016c376c125d00158704800561a0a0015837580056079e00158188800560792001581e2800561a0e001581df8005607760015848d80056004e00158365800560dea001581ea80056007600158164800560786001581e380056081a001582c780056000e0015851b800560ebe0015854b800560f9a0015869d8005618020015860880056132a001583c2800560f0600158095815ea000f00270003c0f24000f03c50003c341c000f03bf0003c0eec000f06cb0003c3824000f0d050003c1bac000f06c90003c37dc000f0dbd0003c001c1329000b87048002e1a0a000b82d58002e002a000b81438002e0016002d8171800b61a16002d84ad800b604e608b28005c0054001704250005c15a4001705ab0005c00ec001700270005c382400170d090005c0f04001703d10005c21ac001708df0005c0f5c0017000b0016c0a94005b091b0016c067c005b03bb0016c0efc005b0d070016c0f14005b00470016c02bc005b054b0016c00b4019308030064c385c019303f30064c0c1401930a390064c1d840193033b0064c08fc019300910064c07240193078f02a3402be050e00af81bb802be046600af8134802be048a00af831c802be131200af822f802be087600af812d80e4a005b02c90016c067c005b05490016c00b4015f01870057c0564015f009f0057c0274015f05c50057c1094015f06d90057c1d74015f03290057c1ffc015f03d30057c0f3c015f02870057c0b44015f07af0057c3654015f08050057c1744015f089f0057c0214015f09390057c0494015f065d0057c151c015f04cd0057c09bc015f02310057c262c1c3d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6890016c18ec1bf9001581e78005610d60015866c800560626001581dd800561a0a001581e180056078e00158484800560dea001583ff8005607a600158014800561b7e0015830e8005619ee001584ca8005617f60015803e81a3a000f00270003c0f24000f03c50003c341c000f03bf0003c0eec000f06cb0003c00ec000f0e090003c3414000f06eb0003c21ac000f03d30003c0f3c000f02c90003c0f0c000f03c70003c1034000f091b0003c0054000f02dd0003c1b6c000f08790003c001c005b092f0016c14f4005b0b570016c28e4005b030f0016c0c14005b002d0061c21840187033b0061c08fc018706c90061c072401870b0b0061c0f84018700470061c0574018709670061c336c0187) (ReplayFast.packedGroup 2 0x16c3824005b0d050016c002c005b06eb0016c0f3c005b003b0016c21ac005b00070016c3364005b01290016c0c4c005b03c90016c0f14005b0d070016c0efc005b03bb0016c0f0c005b03c70016c2424005b0cf30016c009c005b06cb0016c208c005b0cbf0016c1f8c005b00150016c3184005b092f0016c2d5c005b0b430016c2aec005b))))
def a10 : List (Nat × Nat) := [(3,0xd600f10708300120030), (5,0xd620f106002400c0030), (10,0xbf01c4078838018007603000c005e02000f806402c011), (22,0x3c418009804801fc0c0030), (35,0x174038812908f00c005a029010007c03a011), (87,0xff07883941c20ce06482dc140099)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cb002ec027400bb00c5002ec04fc00bb0159002ec302c00bb00b5002ec0a7400bb00ad002ec01740193094b0064c226c019300c9006dc04840e2d00c9823880326098200c981488032605820460805ac0f3c016b006b005ac00a4016b0313005ac0f4c016b06d1005ac1874016b05a9005ac04bc08e10089800182ed2010700270041c00ec01070e090041c34140107000b0041c1bac010703c90041c0f14010700070041c00b4010700150041c003c01070d070041c0efc010703bb0041c0f0c010703c70041c2424010706cb0041c020c1949000f86838003e077e000f81dd8003e0d96000f80148003e10d6000f866c8003e10f2000f86708003e0652000f836d8003e079e000f81898003e1a0a000f81e18003e078e000f84848003e0dea000f81ea8003e07a6000f81e88003e1c12000f85b48003e1422000f85d28003e0672000f81ae8003e19ee000f872e8003e13ae000f81c18003e001e0089865b8022603060089807980226131e008981548022603ce00898140802260d0600898453802260136008981628272a001f0e090007c0efc001f03bb0007c3414001f03c30007c0f1c001f09090007c2844001f0cf70007c09ac001f03cf0007c21ac001f0cd90007c0c4c001f08790007c3384001f03290007c2e94001f00290007c0ac4001f0cf30007c1b0c001f03b90007c33bc001f08350007c1034001f03ed0007c1bd4001f03d50007c0f44001f02c90007c003c011302df0044c0224016b0467005ac296c016b02bb005ac0b14016b0833005ac36341959008981df80226077600898682802260786008981e3802261212008981678022604e6008983ad80226195a0089804a8196a001f03cf0007c0c4c001f03290007c2e94001f03d30007c01f4001f00290007c1034001f03ed0007c1bd4001f07ff0007c0f44001f000f0044c030c011300bd0044c017c0113009b0044c02d4011301530044c143c011305bf0044c0224129d00c381898030e015a00c380548030e0a2200c3809f81a0a017b03d3005ec01f4017b0029005ec1bd4017b07ff005ec0f54017b03cf005ec1b44017b04b7005ec1b9c017b0417005ec160c017b00bd0061c22d401870b230061c02240ca5000f81e98003e00fa000f80148003e0652000f81e78003e0626000f83ff8003e087a000f83388003e0e2e000f80078030e025600c380388030e1296061c800ac3824002b0d05000ac002c002b06eb000ac0f3c002b003b000ac21ac002b0007000ac3364002b0313000ac0f24002b03c5000ac341c002b03bf000ac0eec002b03c3000ac0f1c002b0909000ac33cc002b0027000ac1b2c002b0823000ac32fc002b07e3000ac005401870c610061c24bc01870b570061c2aec01870b430061c2d7c0187052f0061c1e840efd00158704800561a0a00158005800560dd6001581e7800560792001581e2800561a0e001581df80056077600158013800560fc60015800380056197e0015841180056005a0015843c8005619c200158679800560d86001581dc800560786001581e38005612120015801d8005610d60015866c80056081a001581f6800560d960015837a800560ffe001581e98005607a2001581648005600520015800a8030e015600c380958030e0e2e00c383f98030e010a00c3825a8030e0c3600c3804b8030e009e00c380288030e0efe080a8016c002c005b00070016c33bc005b08350016c0f24005b03c50016c341c005b03bf0016c0eec005b0d050016c0f0c005b03c70016c2424005b003b0016c3824005b06eb0016c21ac005b0cd90016c1034005b03ed0016c009c005b06cb0016c0f4c005b03cf0016c0b24005b03770016c3374005b002d0061c030c01930c610064c24bc01930b570064c2004019300c9006dc0a9401b707e1006dc369c01b70401006dc036401b70ce1006dc361c1a9100d981ea8036606ba00d983768036607a200d981a880366086200d981e98036604da00d981c78036615da00d9858080366105200d9857d8036603f604f08064c002c019303c90064c0f1401930d070064c382401930d050064c1bac019300c30064c24bc01930b570064c0c14019300070064c3184019308010064c21bc019303d10064c33740193002d0064c0d44019303cf0064c00ec0193086b0064c3364019303130064c0f0c019303c70064c1034019303ed0064c15a4019303bf0064c0eec019309090064c009c019306cb0064c10c4019303d50064c0b240193075f0064c2d7c0193026d0064c0e3c0193035f0064c3694019303eb0064c032401b30ca5006cc0ce401b30aed006cc274c01b307db006cc0e0401b300d9006dc32dc01b707f5006dc08a401b709e7006dc10ec01b7021704144036616be00d981e780366062600d985a980366060a00d983b08036600ea00d9809d803660b4e00d984fc80366057600d9816f80e9a019306ed0064c3414019303c30064c0f1c019309090064c1ffc019303d50064c0f4c019303d10064c0f3c0193004707374030e1c1200c386828030e001600c383758030e07a200c380038030e19ba00c380168030e06a200c3801d8030e10d600c3866c8030e004e00c381e48030e078a00c386838030e077e00c381dd8030e0d9600c3837a8030e086200c381ea8030e07a600c381e78030e019200c381528030e0fc200c3819c8030e06ba00c380618036619a600d981a080366069a00d9816980366071e00d98670803661b0e00d980a38036616ca00d9814e8036600b600d9821a80366058207068061c337401870cd90061c3414018703c30061c0f1c018700c3006cc338401b30d8705b1403261a0a00c981e180326078e00c982068032607da00c982b4803261a0e00c981df80326077600c984848032610d600c98013803261c1200c983af80326071e00c980618032619a600c984ca80326068200c984e9836e2018703d50061c0d7c0187038f0061c341c018703bf0061c0eec01870d050061c0f0c018703c70061c242401870b690061c2844018703390061c275c19ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x470007c01fc001f08e70007c1fcc0cc90001800a800061c12000186828000600160001837580006005a0001843c800060792000181e2800061a0e000181df800060776000181e180006078e0001800380006121200018013800060d960001801d8000610d6000181e78000605920001801480006001e000184ca8000600d6000180418000600ba0001803d800060136000183c2800060c02000183cf800060e2e0001819280006000200c980208141200bb0cd9002ec338400bb0329002ec0f3c00bb006b002ec00a400bb0089002ec0ce400bb03d1002ec0d4400bb0cf3002ec1b0c00bb03b9002ec0c4c00bb0d05002ec0f0c00bb03c7002ec242400bb06f5002ec0f4c00bb068b002ec235c00bb) (ReplayFast.packedGroup 2 0x5d83758017607aa005d81ae80176060a005d813a801760862005d81e8801760792005d81e1801760056005d82218017607d6005d8001801760022005d857a8017615e6005d81c3801760702005d8233801760576005d811480176094e005d81ed8017600ea07608007c2d7c001f03050007c0f3c001f03130007c1bd4001f03d30007c2f8c001f))))
def a11 : List (Nat × Nat) := [(0,0x3c418009003000c005e020), (7,0x7032e815503880f105f02bc0fa07903200c005a029010007c03a011), (10,0x1e20c004c02400c0030), (22,0x1fc0f106002400c0030), (46,0xd6065d2aa04001fe0f107282e015e09d03c80c005a029010007c02200f), (68,0x1c403a00c0052026010004401c005), (90,0x5540e204a023c08103c80c005e029010007c02c011), (94,0x155038811e04001f409203001780b404a02000f8058022004), (97,0xb704001e40e804901f00ec06e03001780b402e00e), (108,0x3880fd07b03c41ca0d6057828013a099)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x398182800e6100200398163800e6000600398008800e60072007f816f801fe00fe0081804080236168a008d85a380236026604a68040c2d540103013d05ac401fe060a007f81e7801fe061e007f82b4801fe079a007f8087801fe16b2007f8521801fe1132007f8463801fe0122007f833e81bea0073026d001cc0f24007303c3001cc1884007303a7001cc0f8400730229001cc05ac07b5003585af800d6060a003581e7800d6061e00358376800d607a600358025800d617c600358023800d6102600358175800d60baa0035803f800d611ce00358547800d6011a00358332800d6079a003582098174a005b08010016c0eec005b03cf0016c2fac005b091907354005e0792001781e28005e1a0e001781df8005e0776001783658005e0fbe001781ea8005e07a6001781e78005e05920017803e8005e16d2001780148005e06ba0017800b800b6002a002d82a1800b61422002d8214800b60eea002d869d800b612da002d809f800b607ae002d86bc800b6079a002d841a800b616a2002d8094800b6021e0674800bc00a4002f03d3000bc01f4002f02c7000bc3414002f03c3000bc0f1c002f040d000bc163c002f075f000bc2a5c002f0d87000bc34ec002f0ba7000bc337c002f08e1000bc043c0bb50015819f8005607aa001581e480056078a001585b48005606ba0015868380056077e001581dd800560d96001580148005607a60015803e800560ffe001581e7800561a0a001581e180056071e001584eb8005613a60015814d800560d9a001583f180056062200158347800561122001585fd8005607b600158341800560c560015804a800560d5a03e08005c1f7c0017086b0005c0f4c001703cf0005c0b1c00170e090005c0b24001702d10005c3424001703c10005c0ef4001704250005c3644001705690005c0f5c001703cd0005c1d7c00170b1b0005c04a400170b1d0005c2c5400170b790005c00540017000b000bc0c14002f08e7000bc2014002f05d1000bc0204002f00170016c043c005b0a490016c2044005b08c70016c05d4005b01770016c2634005b06ff0016c010c005b0039025d4005e079e001784358005e084a001782b48005e07ae001781898005e0ffe001781e98005e1c12001781648005e05a20017868c8005e18be001783768005e16a6001784fb8005e027a0b1e8005c3424001703c10005c0ef4001702d10005c3824001702c90005c1f7c001702c70005c3644001704250005c15a4001703cd0005c0f3c0017086b0005c0f5c001701290005c1d7c00170b150005c0054001703d10005c2c7400170b790005c002c002f0351000bc0f54002f035f000bc0e3c002f026d000bc2c6c002f0431000bc2d5c002f0e17000bc341c002f08a3000bc1b2c002f0b29000bc1b24002f03c5000bc2a64002f0b77000bc0ce4002f0aed000bc274c002f0b01000bc152c002f0547000bc1f6c002f07f5000bc0e04002f0259000bc08bc002f08bb000bc118c002f017b0395400560b8600158474800560ffe001581e980056079e0015803e800560d0a0015832580056096600158402800561376001582688005602da05148005c16ec001703cf0005c21ac001704250005c15a4001703d70005c04a4001703130005c0f44001702c70005c3824001702c90005c0b4400170d090005c3954001700070005c0eec00170e170005c0fcc00170e690005c0c1400170ce90005c345c001708e70005c043c00170b530005c20140731000783658001e00ce06cc8000c00ec000300270000c3824000302c90000c3414000303c30000c0f1c0003040d0000c002c000303c90000c1bac000303c50000c0f3c000303d10000c0f4c000303d50000c21ac00030d070000c0efc000303bb0000c1b2c000300070000c0fb400030cef0000c3364000309090000c20d40003002d0000c1b6c000308790000c3384000300150000c0d4400030001000bc0a94002f07e1000bc00d4002f0339000bc0d74002f000f000bc33dc002f0083000bc334c002f0a11000bc3524002f0e49000bc0b7c002f0275000bc036c002f02bb000bc005c01db0a5b0076c223401db08430076c124401db049d0076c063c08d9001786828005e0dd6001781ea8005e06ba0017819c8005e07a2001781a88005e0ffe001782188005e0792001781c88005e1602001780768005e0572001781208005e1416001785298005e08aa001786948005e002e012581488163201db03d50076c0d7401db03390076c0f4401db03510076c0f6c01db05ef0076c162c01db036f0076c0a540bd500db806d803b613a600ed81c1803b606fa0466806dc0e1c01b70381023340326002200c98001803260ffe00c982c5803260b1a00c980938294a010706db0041c21e40107000f0041c0f540107035d0041c0ce4010704310041c0f4c010703d10041c0d04010702710041c249c010705890041c01ec0107018b0041c111c010701f70248401ee0672007b81a8801ee1a7a007b8395801ee1aa2007b84bf801ee0342007b813f801ee066201ea8007c0f54001f035d0007c0ce4001f03d10007c0d44001f0e5d0007c298c001f062f0007c1d04001f072b0007c15cc001f07010007c063c08d900018704800061a0a00018005800060dd6000181e880006002a000181a88000600760001843580006000e0001866c80006005a0001843c8000619c200018194800060db60001867780006106a000181e480006078a0001868380006077e000181dd800060786000181e3800061212000182068000607da00018013800060d96000182188000607aa000181e980006079e00018164800060002000f86308003e125e000f85ab8003e04ea000f86a48003e05be000f8007801ee194a007b81ae801ee00ba007b803d8020e1bfa008381628020e14b6008382288020e0de60083815e8020e0722008380f38020e03f2008384af8020e1602008384ce80faa00f70305003dc0f4c00f703cf003dc022400f70003003dc004400f7006d003dc12bc00f70717003dc022c0be9) (ReplayFast.packedGroup 4 0x3581ea800d606be00358704800d6071e00358136800d6004e0035801d800d6000200358005800d60792003581e2800d61a0e00358435800d6002e003585ab800d6060a003581e7800d6061e0035829e800d6100200358376800d6077e003581dd800d60d9600358474800d6055e00358218800d607a200358682800d60786003581e3800d6005a003581a8800d6006a0039869d800e60e5e003986bc800e6079a003981dc800e6025200398738800e60d86003985c8800e61a4e00398181800e60c3e00398678800e615da0039819c800e61022003981f3800e60fea003984f3800e6131e003981f1800e605220039850b800e602760594801ac0f44006b003b001ac0004006b0027001ac002c006b03c9001ac0f14006b0d07001ac0efc006b03bb001ac1b2c006b0e09001ac21ac006b0017001ac14f4006b0b57001ac00b4006b0351001ac0f54006b035f001ac0e3c006b07df001ac10c4006b02c9001ac3414006b03c3001ac0f1c006b0da9001ac2d7c006b03eb001ac09dc006b0035001cc349c00730b01001cc1cb400730039003fc37f400ff0a8f003fc0b1400ff0d33003fc2d1400ff0da3003fc0f8400ff022704c0400e61c12003981c7800e60792003981e2800e61a0a003981e1800e6078e00398164800e61a0e003981df800e607760039801a800e61a4e003984e9800e607020039813b800e616be003981e7800e6061e003985a9800e61686003981ea800e606be))
def a12 : List (Nat × Nat) := [(0,0xf106002400c0030), (3,0xd625d00e2047813c09804001fc0f2061), (5,0x1ac43880fe078830013c06101800b4040011), (7,0x1c407e03941c00be054828013a099), (10,0xd601c407e83941800a904f018407c03001780b4040011), (11,0x6b00e203f81f00e506002780c203001780b4040011), (22,0xbf01c407882bc13009003c818406002d014808003e011), (26,0x3880fe07e83c418009003c80c005a020), (61,0x3fc1f00e006a02f816e0b205682a014009d04c8240114084), (65,0x7101fe0f807883941c00ad0500274132090), (100,0x1d58e066b032e871014009d04c81f40a002d014804401c005), (109,0xe204001e20ee072834013a099)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbad001cc15a4007307cd001cc09cc00730ba3001cc364c00730aa1001cc0f8400730095001cc089c007309ef001cc32ec00730183001cc166c00730731001cc20dc0073033504c1400d6077600358365800d60052003581e9800d600fa003582a1800d6079e00358189800d60dea00358474800d60ffe00358704800d6059200358168800d60d9a003583f1800d60d1e003585fd800d60d06003583fd800d60c3a0035804b800d6012a0035809f800d600a200358193800d6025a00358095800d60c6a00358371800d60e8e003581fe80e5a0047003b0011c009c004700170011c0f24004703c50011c341c004703bf0011c0eec004706cb0011c00a4004703d30011c01f4004702b10011c1bd40047000b0011c21e4004702af0011c21ac004707ff0011c0f3c004700010011c0b1c00470e090011c0b2400470d050011c0f0c004703c70011c1034004702e50011c0b7c00470d9f0011c365c004705690011c1f3400470d930011c0f8400470e330011c0fac004708b70011c03a4004706df0011c29d4004707b70011c1b9c0047056b05694005e00160017843c8005e05ba0017801d8005e10d6001781e88005e0002001781638005e004e001787048005e0592001781688005e1a12001782128005e0fa6001786c28005e0ad20017873c8005e07ae0017800b8008e178e0023870b8008e00460035801a800e601020039801c8023604ea008d85ef80236011a00ed809b803b6026a00ed8099803b6027a00ed80b082fa2011b08010046c0b44011b086b0046c1094011b05690046c0f5c011b00810046c3824011b02c90046c3424011b03d10046c39e4011b0bc70046c385c011b00230046c004c011b06c90046c2d5c011b0d070046c0f14011b08a30046c1bd4011b03290046c0f3c011b03130046c1ffc011b0bdb0046c2f9c011b08d50046c02b4011b012b0046c04c4011b0bd50046c2014011b014d0046c19dc011b0a990046c151c011b0ae102a5402060272008180a98020615260892801cc3824007302c9001cc21ac007302d1001cc0b74007307d3001cc0b1c00730879001cc361400730425001cc15a4007303d7001cc2f1c00730d09001cc0f4400730e79001cc385c00730013001cc1b24007300390040c0f540103035d0040c316c01030e5d0040c2d5c01030d070040c0f14010308a30040c1bd4010306db0040c0f4c010303cf0040c1574010307cb0040c0b140103010b0040c0434010308ab0040c1524010301010040c03d40103007f0040c2f6c01030bc50040c04cc010302d90040c2a64010308a70040c152c010301e70079401fe05a2007f816e801fe0fa6007f8435801fe084a007f82b4801fe07ae007f8194801fe058e007f843c801fe1b0a007f836d801fe0ffe007f81ea801fe07a2007f81e7801fe1c12007f8164801fe05aa007f8095801fe0da6007f8402801fe0502007f830a801fe1052007f84f8834b2007306f5001cc109400730569001cc0f5c00730329001cc0f3c00730313001cc2084007307ff001cc0f4c00730309001cc10f4007305d1001cc04ac00730bdb001cc04e400730143001cc050400730161001cc0fec0073030105ee400d61c1200358164800d605a20035816e800d60fa600358163800d610f200358435800d61b0a00358212800d60ad2003581eb800d61a12003581e8800d61cf20035800b800d6178e0035870b800d60046003581ea800d6002600358364800d606ba003585ab800d61a0e003581e2800d6114600358194800d6052e00358015800d60886003582a4800d6051a00358184800d604e6003585f6800d60a8e00358113800d613060035815e800d61cba0035862d800d617ce0035809b800d6026a0035809c800d602660035809e800d602c20be88011c228c004703290011c0f4c004703cf0011c1b34004707e30011c2f3c00470bcb0011c17c40047012b02e84004e0652001381e98004e079e001386828004e0786001381e38004e020e001380098008e1876002383248008e0f52002380a883102002f02d1000bc0b74002f07d3000bc21ac002f0425000bc15a4002f03d7000bc0ca4002f0b9b000bc0f3c002f0313000bc3824002f02c9000bc0b1c002f0879000bc3614002f0e79000bc1714002f05c3000bc10c4002f03d5000bc0f4c002f03d1000bc3424002f03c1000bc0ef4002f06cb000bc1afc002f0d19000bc339c002f03bb000bc385c002f033f000bc0d3c002f03bf000bc1d74002f007d000bc396c002f0bc9000bc2c8c002f0e35000bc341c002f0421000bc3264002f0cb1000bc0d74002f0af3000bc089c002f0273000bc005c00470ce90011c008c006b0683001ac0aa4006b0071001ac02ac006b00f3001ac1744006b054b001ac17cc006b016102884008e052e00238011800d608220982800bc1d74002f0329000bc0f4c002f0bc1000bc2f340d05000b801d8002e10d6000b81e78002e0002000b81638002e004e000b87048002e1a0a000b81e18002e078e000b82068002e0b1e000b83ef8002e0016001781e48005e078a001786838005e077e001781dd8005e0d960017800b800d60a7a003585ab800d60dda00358400800d6061e0035801a800e60ebe0039854b800e61b0e00398588800e61a7600398589800e61686003985a9800e61b52003985af800e607d6003985ac800e604ee0039866f800e617ea0b46801ac0f3c006b0027001ac00ec006b0001001ac002c006b03c9001ac0f14006b0d07001ac3824006b086b001ac005c006b0b57001ac0c3c006b053d001ac1bb4006b03bf001ac0eec006b06cb001ac0abc006b03d5001ac0f4c006b03d1001ac0b1c006b0d05001ac0f0c006b02db001ac0e3c006b035f001ac00d4007307d1001cc33d400730c8f001cc34ec0073010f001cc36a400730b5f001cc272c007303eb001cc0a34007302e9001cc0bac00730abb001cc09dc0073072d001cc2f8c00730da1001cc329c007303e1001cc0ce4007307b9001cc0964007308bb001cc07e4007303dd001cc073c0ec5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xba5005ec09ac017b0029005ec0f4c017b007d005ec1bd4017b03c9005ec1ffc017b03d1005ec272c017b010d005ec0fac017b0273005ec089c017b008d005ec0f6c017b0a99005ec03c4017b00c3005ec02f401db0b4b037340236067e008d84e9802360706008d81e880236069e008d82188023607aa008d81ae802360672008d83ed8023615e6008d80c1802360b36008d839880236106e008d819a8260a00730e09001cc0cfc007309d3001cc0e0c007303d1001cc0d3c00730431001cc0f540073035d001cc0ce4007307db001cc2bcc0073026b001cc00a4007303c9001cc0f1400730d07001cc0efc007303bb001cc21e4007302c7001cc3414007303c3001cc0f1c0073040d001cc0f2c0073) (ReplayFast.packedGroup 2 0x398704800e6067e003984e9800e605a6003981e7800e606260039837a800e60792003981e2800e61a0e003981df800e6077600398474800e61a0a003985d2800e60072008f805e8023e00be008f8047803b6013600ed85a7803b6164600ed83268105a017b03c3005ec0cfc017b09d3005ec0b4c017b0bc9005ec0f84017b03cf005ec0c4c017b))))
def a13 : List (Nat × Nat) := [(5,0xe203f81e20c004800c005a020), (9,0x1c4078830010007d03c818405c02d010007c03a011), (11,0x35887101e20c004800c005a020), (17,0x1c4078830012008101800bc05a020), (26,0x17e03880f1060027813008003c818406002f01680a0040011), (28,0xd605540e203fc1e20c0054827413208003c818406002f016808003e011), (63,0x6b10e203fc1e20de06a033c1800ae04c81dc0c205c02c00b8040011), (64,0x1ac438811f03e81e40e0061), (70,0xe203fc1dc0e8072834019e0cd06482a413a099)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3819c8000e0fb60003836d8000e125e000386838000e078a000381e98000e079e000381648000e052e000380128000e0886000381468000e000600398183800e60c1a003982e8800e60072005d82a380176044e005d84c1801760722005d84938017604ae005d824f8017618ba005d81208017617ea005d827a8152a007300ef001cc164400730a71001cc0534094d00358194800d60b8a00358212800d6087e003582b4800d6120a003581e9800d6079e00358083800d612560035861d800d61436003583d4800d602a20035858b800d60e1a05648016c002c005b02d10016c00ec005b00010016c009c005b00170016c0084005b086b0016c1094005b05690016c0f5c005b00230016c24bc005b0d070016c0f14005b0d090016c200c005b08a30016c1714005b043f0016c2414005b03cf0016c0c3c005b06f50016c10c4005b03d50016c0f4c005b03d10016c0b1c005b0e090016c0de4005b07d30016c0f2c005b02dd0016c043c005b0b770016c09b4005b038f0016c0d7c005b0b790016c2c74005b0b270016c272c005b05470016c001c005b06c90016c0a34005b00030016c0c1c005b05f70016c1fe4005b07b90016c0964005b03510016c0ce4005b0aed0016c17ec005b02a90016c3334005b0c5d0016c07cc005b01fb0016c22f4005b07db0016c2494005b022f0016c20640901002382e28008e084a0023821f8008e0ad2002384828008e058e002385e38398a004306f50010c21ac004303d10010c0f3c00430e090010c0b24004302d10010c3424004309970010c2654004300290010c0efc00430d070010c0f14004303c90010c1094004305c50010c10fc004305690010c0f5c004309050010c2f1c004307d30010c0f2c004302dd0010c043c004306850010c2de400430b150010c12ec004300a902654005e10d6001781e98005e079e001781638005e1c12001781648005e05a2001786848005e0782001781de8005e0d960017868c8005e1986001786728005e19f60017864a8005e0776001784018005e113e0017841a8005e0d7e001781df8005e0eba001780358005e0772001786838005e078a001781e48005e084a001785068005e1cc6001785cd8005e0652001783038005e002e002182148008601120021837780086010a0021844b800860ba20021809d817e2002f0329000bc0f3c002f0313000bc2084002f07ff000bc26ec002f08d3000bc0c1c002f013b000bc0554002f03f9000bc0c041125000b801d8002e10d6000b81e78002e0002000b81638002e004e000b86828002e0786000b81e38002e081a000b82c78002e103e000b80058005e0db60017843c8005e002e002181e480086078a0021868380086077e002181dd800860d96002180108008e13f6002381ec8008e0ad20023869d8008e0046002d8187800b60072002d829e800b604ea002d86d4800b617ee002d85a1800b616be002d81f5800b6194e002d84f5800b60d9a002d8016800d605be003585fc800d607c200358570800d607b60035854c800d601e20035803a800d6011600358089800d60ab609ec8016c3414005b03c30016c0004005b0d3b0016c009c005b03c90016c0f14005b0d070016c0efc005b03bb0016c1b2c005b003b0016c36a4005b03eb0016c09d4005b05690016c0abc005b03d50016c0f44005b02c70016c3824005b03c70016c2bd4005b00db0016c0af4005b02270016c18dc005b0da101f04008e0042002384fd8008e1a76002386828008e0786002381e38008e0f9a002382b48008e0076002384358008e00160023843c8008e081a002382c78008e103e002381ec8008e004e0023800b8008e0792002381e28008e1a0e002381df8008e0776002383658008e0002002381638008e1c12002386438008e16ae002381358008e0052002385b48008e0046002d85a0800b61b26002d85d7800b61752002d81f0800b604e6002d8550800b6044e002d804b800b60136002d804a800b613d6002d84f7800b60d9a002d804680f6a004300270010c005c004303c90010c0f1400430d070010c0efc004303bb0010c1b2c0043000b0010c21e4004306db0010c0b74004303d10010c0004004302c70010c00ec00430e090010c0b24004300350010c00e40043053d0010c09d40043002d0010c0d4400430021002ec0174011f0d230047c392c011f0b5f0008401760076005d8000801760016005d800b80176004e005d81e480176078a005d868380176077e005d81dd801760d96005d801a801760072005d829e8017607a2005d80168017606a2005d80108017604ea005d836d8017617ea0bee8008c0f24002303d30008c0f3c002303cb0008c331c0023005d0008c32a4002300110047c110c011f0be50047c04ec011f013d06bf40046060a001181e7800460626001181578004607aa001181e8800460006001180088023e011e00bd803a802f60ec200bd84fa832ea011f03cb0047c0f24011f03c50047c341c011f03bf0047c0eec011f02c70047c3414011f03c30047c0f1c011f09ef0047c129c011f0cbb0047c03bc011f0ae101f040176078a005d868380176077e005d81dd801760ffe005d81ea8017607a6005d81e880176079e005d8023839ca004303cf0010c0c4c004303c90010c0f1400430d070010c0efc004303bb0010c21e4004306db0010c0b740043086b0010c0f54004303d10010c0b1c00430e090010c3414004303c30010c0f1c004302df0010c367c00430d970010c05e400430b5f0010c15a400430e4b0010c2bd4004302bd0010c29fc00430021002ec0174011f0be30364400e6004e0039800b800e60792003981e2800e61a0e003981df800e6077600398365800e600160039843c800e6007600398474800e6000200398011800e61422003985d58348a006b0027001ac005c006b03c9001ac0f14006b0d07001ac0efc006b03bb001ac1b2c006b000b001ac21e4006b003b001ac23a4006b0001001ac2d5c006b0543001ac2da4006b0023001ac00d4007300390047c2eac1a45) (ReplayFast.packedGroup 3 0x3985ed800e617ae003985e2800e60286003984a5800e605b2003985f8800e613e600398149800e6114e003984f1800e60a8e00398575800e604fe0039810e820a2004b05c50012c1094004b043f0012c15a4004b09050012c1bd4004b03d10012c0f3c004b00ab0012c02a4004b0bdb0012c058417a9000382128000e0ad2000380168000e05b6000383af8000e04e6000381e88000e1a12000380058000e05a20003801d8000e0002000380138000e002e000380108000e10d6000381eb8000e0046000384018000e0b8a0003821f8000e120a000387128000e0d9a000381a88000e0862000387048000e07aa000386828000e0786000381e38000e1146000380408000e006a000383648000e06ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x398012800e60112003984e5800e611560039807a800e6020200398085800e60dea003982ae800e605b6003983af800e604e60039826f800e60db6003982e2800e6087e00398482800e61c4a00398366800e6125e00398683800e6078a003982e1800e60d86003981dc800e607a200398704800e61a0a0039862e800e6124e00398419800e600fe) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x398000800e6004e00398005800e6002e003981e9800e6079e00398684800e605a200398010800e6004600398401800e6114600398016800e6010200398194800e60006) (ReplayFast.packedGroup 0 0xe6007600398435800e6084a003982b4800e607ae))))))
def a14 : List (Nat × Nat) := [(1,0x6b10e203c419e0c004800c004000f), (5,0x7101e20c004800c005a020), (8,0x1ac0aa81c408f03f01dc0cf06002f815e09904802000f8079032018406002d014808003e011), (11,0x3880f106002780c2030016008003c011), (16,0x3880f1060018406002c014008003e011), (17,0x1ac4388079038018406002f014808003e011), (18,0xd621c408f01f40f2061013808003e00e), (22,0x35887101e20c004801f0060020), (26,0x6b1357955038811e03e81e40c2029010007c03a011), (28,0x6b10e203c419e0c00570240060020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1780418005e001e001781f88005e1c8a03ee8005c21ac00170c950005c0eec001703bf0005c341c001703c50005c0f2400170a0d0005c0ce4001703d50005c0d7400170d190005c0f44001703cf0005c3824001703770005c0b4400170d090005c0f0400170c930005c1f4c0017038f0005c21e4001701290005c274c001709d70005c0a9c001703410005c0fbc00170b910005c0fc400170a110005c338c00170c5f0005c285400170401006c4000e0076000384358000e07a6000381e78000e0002000380138000e1c12000386828000e0786000381e38000e081a000382c78000e103e000380058000e002e0003837a8000e0042000381878000e0006002581e480096078a0025868380096077e00258497800960776002582a2800960562002580148009600d6002581a08009604e20025802e8009613f60025867a800960ad20025869d800960d860025833c8009607720025836680096004a0039801c801d6152e007581ec801d605ba007585dc801d601360075804a801d6013a0075808d801d602b2007586cd801d60cda007582ae801d614fe0075859e801d60bee0075845f801d6021600758086801d6194e00758080801d607c2007584a5801d607d6007584e9801d60ace00758113801d6031a00758149801d604e6007581be801d60712007581ed801d613aa0075841b801d6065e0488801cc009400730003001cc0f24007303c5001cc341c007303bf001cc0eec00730027001cc00ec00730001001cc002c00730017001cc3414007303c3001cc0f1c00730021001cc0174007309fb001cc34ec0073092f001cc15a400730679001cc1b3400730e09001cc151400730341001cc1bd40073086b001cc0b1c0073038f001cc21e4007309d3058340096001600258001800960792002581e2800961a0e002581df800960a8a00258704800960776002580138009600760025800080096002e00258682800960786002581e38009600420025802e8009613f60025869d80096125e002582b4800960cf20025836680096124e002581a080096079e002580358009610d6002581638009605ca0025816f80096004a0039801c801d6005a0075816e801d61772007581f5801d6116e0d9a802ec00ec00bb0001002ec002c00bb0027002ec005c00bb0021002ec0f3c00bb0003002ec0f2400bb03c5002ec341c00bb092f002ec01ac00bb0029002ec0efc00bb03bb002ec1bd400bb03d3002ec382400bb02c9002ec341400bb03c3002ec0f1c00bb005d003ac01d400ff0329003fc022400ff007f0045c25b4011709910045c233401170bab0045c0bdc011702ed0045c0be4011706550045c2ae4011700850424401fe05b6007f8683801fe077e007f81dd801fe05a2007f8682801fe0786007f81e3801fe1766007f85dd801fe176e075e803ac017400eb0e09003ac002c00eb0003003ac0f2400eb03c5003ac341c00eb03bf003ac151400eb0341003ac00ec00eb0027003ac000400eb0017003ac24bc00eb0029003ac0eec00eb0021003ac1bd400eb086b003ac0f3c00eb02c7003ac341400eb03c3003ac0f1c00eb0075003fc266400ff0d23003fc0e3c00ff0879003fc2c1c00ff0b3f003fc2c1400ff09d3003fc043c00ff06f10366401d600ba007581ea801d6001600758001801d60792007581e2801d61a0e007581df801d60a8a007581ad801d61c1200758138801d606820075801d801d6000200758013801d6002e00758010801d6079e00758497801d600d600758014801d6061e00758435801d607a600758163801d61a0a007581e1801d6078e0075803a801fe0db6007f843c801fe0796007f82b4801fe1762007f804d801fe012a007f809f801fe1b36007f853f801fe167a007f8607801fe112a007f8162801fe021a007f81f0801fe05aa007f81f5801fe031a007f8369801fe03f20446803ac017400eb0e09003ac002c00eb0003003ac0f2400eb03c5003ac341c00eb03bf003ac151400eb0341003ac0eec00eb092f003ac00ec00eb0001003ac009c00eb0017003ac008400eb06f5003ac21ac00eb02c7003ac341400eb03c3003ac0f1c00eb0b07003ac2cfc00eb0b4d003ac2d2400eb010f003ac15a400eb0e05003ac0f2c00eb038f04e9401760076005d8435801760002005d81638017602f2005d801c801761a76005d86cf8017610f20d78801cc0b7c00730e09001cc002c00730003001cc0f24007303c5001cc341c007303bf001cc151400730341001cc00ec00730001001cc009c00730017001cc0084007303cf001cc24bc0073006b001cc00a4007303bb001cc21ac007302c7001cc0b2400730d05001cc0f0c007303c7001cc0b9400730025001cc21e4007303cb001cc15a400730679001cc1b3400730927001cc00b4007303eb001cc22dc007306df001cc366c0c01002d8139800b6106609288012c0b1c004b0d050012c0f0c004b03c70012c35e4004b0dfb0012c15a4004b038f0012c19e4004b06cd0012c274c1b71000381e78000e0076000380008000e0016000380138000e002e000380108000e061e000384358000e07a6000381688000e1a12000382128000e0b8a0003821f8000e0ad2000381eb8000e120a000380118000e1006000384978000e1146000386838000e078a000380168000e0652000380408000e0006002582a48009601d200258086800961aa6002584ba800961396002580808009601ea09488001c1094000705690001c00b4000702db0001c1d7c000706db0001c34240007000b0001c0b440007003b0001c0004000700270001c005c000700210001c21ac000703d70001c008c000708030001c17140007043f0001c241400070e250001c1b34000700810001c0ca40007092f0001c341c000708a30001c1bd4000703d50001c0f4c000703d10001c0f3c000702c70001c09cc000700030012c009400730089001cc272c007308ab001cc00e400bb02c5002ec0af400bb0bf5002ec2f6c00bb04f5002ec0b5400bb054b002ec1b4c00bb09f1002ec0a041051) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x213000bc0b1c002f003b000bc2364002f03ab000bc0ea4002f02c9000bc0b5c002f00fd000bc3614002f0d79000bc09cc002f0833000bc2724002f0d15000bc002c002f0d13000bc075c002f01d5000bc26b4002f0d5d06be4002e0db2000b80658002e0eda000b804d8002e012a000b83548002e0c82000b82588002e009e08ce8001c0004000702c70001c00ec000700270001c3824000702c90001c3424000703c10001c0ef4000703d10001c21ac000700030005c0a940017091f0005c1d14001708810005c208c00170c950005c0eec001703bf0005c341c001703c50005c0f2400170a0d0005c002c002f02db000bc005c00430b870010c200c00430e45070b4005e05b6001781648005e0db6) (ReplayFast.packedGroup 2 0xbc000c002f02e3000bc342c002f0e09000bc0b7c002f0503000bc3414002f06eb000bc009c002f0d2b000bc0b84002f0215000bc340c002f069d000bc341c002f03bf000bc0eec002f0725000bc228c002f0001000bc1d14002f06cb000bc1094002f0569000bc1714002f))))
def a15 : List (Nat × Nat) := [(1,0x1c40788300120030), (5,0x3ab1c0caa8064030814009e04501d80c005e02000f804401c004), (11,0x1e20c004802040f2030), (22,0xe204001fe0f106a033c15a099)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5690001c261c000709a30001c31dc000700270001c31fc000706f50001c1b3c000707ff0001c0f54000703d30001c0f3c000700010001c3824000702c90001c3424000703c10001c0ef4000700290001c31c40007075f0001c000c00730129001cc1a140073026d001cc0e3c00730a37001cc0d7c00730475001cc18a4007302d9001cc07e40073004b001cc384c00730409001cc021c113d0029863c800a61a4a002981e2800a6079200298212800a60ad2002984c3800a613460029863b800a6004e0029863f800a60dea00298636800a6106a002981ea800a607a6002981e7800a6000200298159800a61c1200298164800a61a12002981e0800a6077a0029846f800a6002e00298641800a600660029836c800a6005200398035800e6014200398634800e6068200398138800e606b600398222800e6055a00398391800e6012e003980a7800e6184a00398642800e6113a003984308189a00530e090014c0b2400530c6d0014c20d400530d250014c0f14005303c90014c1094005306d90014c009c00530c7f0014c00cc005306f50014c1b3c005303d30014c0f44005303cf0014c0004005302b30014c3424005303c10014c0ef40053089f0014c31cc0053007d0014c0d3c005308090014c0aa40053074d0014c025c0053014f0014c309400530c850014c22740053086103134005e0456001781398005e08b2001781bd8116a00070d250001c0f14000703c90001c1094000705690001c261c00070c770001c009c00070c7f0001c1b3c000703d50001c0f4c000703cf0001c0004000702b30001c3824000703790001c0ddc00070d090001c0f04000703bd0001c31c400070dcb0001c04a40007026d0001c0e3c00070a370001c0d7c000704750001c18a4000701f90001c36dc000707fd0001c320c000703f10001c08ac000700a10001c11740007026b063940006004e00018704800061a0a0001801d800060002000381638000e0006001781718005e1a06001786858005e0d3a001781d48005e0756001783758005e0fae0017846c8005e070a001781c48005e0bca001786838005e084a001781df8005e0ad2001781dd8005e0e8a0017800b800a6137e00298364800a60052003981eb800e60ede00398281800e60072004f86898013e15aa004f80ea8013e1a86004f80898013e0742004f86b68013e0586004f81e58013e06ca048a801cc00ec00730e09001cc341400730003001cc1bac00730425001cc15a400730027001cc00040073069d001cc341c007303bf001cc0eec00730745001cc005c00730029001cc0f5c0073076f001cc34ac007302e1001cc0b8c00730215001cc340c00730725001cc228c007306cb001cc1714007307d7001cc179400730385001cc0b1c007308d9001cc0eac007303a9001cc0b240073000b001cc3404007300390027c2594009f0ae90027c14fc009f0d0d0027c0344009f0d4b06b6400e6056200398001800e605c600398685800e61c120039801d800e61a0a00398375800e6084a003982b4800e6004e00398000800e60d3a00398683800e6077e003981dd800e60e8a0039800b800e60052003981eb800e60ede00398281800e60d96003981c4800e6058e00398681800e611b2003981e6800e60d8e00398069800e61a960b888014c382400530d050014c1bac00530d2b0014c0b84005302e30014c085400530d030014c1a7400530d070014c0efc005303bb0014c1c94005308a30014c1b2c005304250014c15a4005305c50014c170c005307d70014c1794005302c70014c2364005303ab0014c0ea400530d0b0014c0b24005309710014c0464005301130014c047c005304b10014c12b4005302950014c277c005300250014c0b3c005308f10014c1b64005303cd0014c344c00530029001cc3434007300390027c2824009f08fd0635400e61a1600398170800e61c1200398171800e6042a00398396800e6056e00398682800e60dd60039834e800e61a0e003981df800e6077600398451800e6042600398163800e61a060039846c800e60fae003981d5800e6075200398688800e60872003980eb800e609ee003986ae800e612c2003980e9800e60f82003982b78280a0053038b0014c0a1400530d610014c140c005301d706a1400960b4200258635800960b060025817a823ba002f0001000bc009c002f0e09000bc000c002f069d000bc341c002f03bf000bc0eec002f0745000bc1b2c002f0d05000bc1bac002f0425000bc15a4002f02e1000bc0b8c002f0213000bc0dfc002f0385000bc0b1c002f003b000bc340c002f08d9000bc1f5c002f0d2b000bc0eac002f03a9000bc342c002f02df000bc140c002f00170012c0f5c004b00210012c344c004b02770012c0e9c004b01d70012c0754004b02230012c00940053083f0014c259400530d5d062c40096077e002586a18009602260025802f8009605be002581dd800960d9600258212800960ad2002582f2800960712002581bf80096070a00258163800961b12002581e680096004a002981ac800a608ae00298160800a6073a00298161800a6091600298251800a606ca0029868a800a6019e0d5a8012c0efc004b03bb0012c0e24004b037f0012c0b1c004b0b8f0012c0d4c004b09550012c11cc08ad0021816f800861a0a00218375800861a56002181708008605c60021810a800861a060021834e800861a0e002181df8008607760021839280086114600218365800860b8a0021821280086058e0021846c800860fae00218164800860db200218005800861a02002180108009612ca0025829f8009601a2002583e480096013609068010c0b2400430d030010c3414004306eb0010c1714004304250010c1b64004302df0010c1a7400430d070010c0efc004303bb0010c228c004305690010c1f5c004305e50010c0b84004302e30010c084c004303890010c34ac004303ab0010c0ea4004302c70010c3624004303cd0010c0334004300d30010c14c4004300bb0010c20a4004306cd0010c0d640da9) (ReplayFast.packedGroup 3 0x581e280016079200058212800160ad2000584c380016004e0005863f800160dea000586978001607aa000581e98001607a20005800080016056600058704800160592000581bb800161a12000581e080016077a00058638800160ebe0005813680016071e0005844280016146e000581af8001608ea000582518001618fa000583148001605b20005816180016105e0005800d800160096000582dc800161b8200058324800160c4e0005803c8001601660005805f800160476000580d1800161186000582e88001600da00058090800160bae000582638001600820005814880016082e0005839380016000a00298132800a612160c7a8001c31e400070d250001c0f14000703c90001c10940007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd250014c0f14005303c90014c31fc005302bd0014c1a04005303910014c1bd400530d2f0014c2084005307ff0014c0f4c00530d090014c0f04005303bd0014c18a400530deb0014c0cec0053023f0014c07240053049f0014c31f4005302c30014c006c005306490014c1ecc005303f50014c0bfc11110005818280016079e00058189800161a4a) (ReplayFast.packedGroup 0 0x53))))
def a16 : List (Nat × Nat) := [(0,0x788300120030), (1,0xe203c418009003000bc040010), (2,0xe203f81e20e106002bc12007901680a4040010), (11,0x4001fe0f1072838419e0b0), (16,0x7141f20e5060027810206101800bc040011), (18,0xaa814e08803301900c004201b80bc04f02280c00400110070034012004), (20,0x3880e507083541880c005602a013c09c04801d009e0380168090040010)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5581608183a009f03cf0027c0ddc009f02710027c2144009f02950027c0124009f054b0027c08cc009f0269022e400ee004e003b8684800ee1c12003b8000800ee0006003b8002800ee0052003b8365800ee0566003b82d5800ee084a003b82b4800ee130e003b8004800ee002e003b800e800ee125e003b8683800ee078a003b82a4800ee0056003b84cb800ee001a003b84fd800ee11be003b8194800ee07a6003b81e7800ee1bde003b8364800ee0076004f862e8013e1472004f815e8013e0676004f811f8013e0fee004f80e48013e00c6004f87018151a00770425001dc15a400770987001dc005c007703c5001dc1524007706db001dc0f3c007709fb001dc0c4c007703d5001dc0f4c007703d1001dc0ddc00770341001dc09c40077035b001dc214400770445001dc249c00770295001dc07e400770841001dc201c007708a7001dc0b540077003b0027c152c009f02330027c09a408b9003b8091800ee01ce003b8381800ee0982003b8099812fa003b0e09000ec0004003b02b3000ec16ac003b0425000ec15a4003b0987000ec0024003b0017000ec27ec003b0027000ec3424003b0003000ec0014003b0029000ec1b2c003b06f5000ec0f3c003b001d001dc029c00770b57001dc341c007703c5001dc15240077003b0027c2184009f06cd0027c013c00ab0c5b002ac09d400ab0a39002ac10ac00ab02bd002ac0e4400ab0253002ac0cf400ab0681002ac127c00ab0751002ac08f40a95004f81ea8013e06ba004f800b8013e078a004f82a48013e10f2004f836d8013e0862004f81e88013e079e004f81358013e067e004f81a78013e1012004f837e8013e15e6004f80f38013e0522004f84208013e1206004f81b68013e0092004f82a58013e0466004f843b821ca0093002b0024c1c2c009300e70024c0124097d003b8013800ee1a12003b8704800ee0002003b8001800ee000a003b8014800ee0d96003b8159800ee0b56003b8212800ee0ad2003b84c3800ee0012003b800b800ee014e003b85ab800ee1a0e003b81e2800ee0a92003b8015800ee003a003b8451800ee0dea003b81e9800ee1bde003b8364800ee0076004f862d8013e04ea004f851c8013e0856004f815e8013e0722004f819d8013e047e004f824f8013e0d02004f816181eca007703d1001dc0d4400770d09001dc382400770001001dc000c00770005001dc00a4007706c9001dc009c007706cb001dc00ac007706f5001dc0f4c007703cf001dc0acc0077033f001dc370c007704f9001dc1bf40077072b001dc0a4400770183001dc0a4c0077054b001dc039c007704bf001dc01540077005f04c9400a607a200298401800a6055e00288004c1094001305690004c16ac001309870004c0014001300030004c0f54001303d30004c0f44001300010004c0acc001300270004c3824001303790004c0ddc00130d090004c0f340013075f0004c09b40013038f0004c221400130a370004c0d7c001304750004c128c001301f90004c0b0c001307fd0004c002400770029001dc37bc007706c9001dc00ec009f0c1b0027c029c009f0d070027c3174009f0ccf0027c0f14009f0a4b0027c018c009f0a410027c1524009f022b0292400ee07aa003b8704800ee146e003b8684800ee07a2003b81af800ee0566003b81bc800ee06ee003b81e9800ee04da003b81c7800ee08ea003b80fc800ee0ffa003b8014800ee0d92003b8251800ee0586003b84cb800ee16ae003b800e800ee1a0e003b8324800ee078a003b8031800ee1482003b82a4800ee0456003b8034800ee0a4a003b87068316a005303c10014c0fc4005300a7070b40026000200098013800261c1200098684800260d960009863280026014e0e168002c000c000b00010002c0acc000b00270002c3824000b02c90002c3424000b03c10002c0ac4000b0a2b0002c028c000b00a50002c00dc000b0d370002c341c000b0d1f0002c227c000b09fb0002c0f14000b08350002c1b2c000b03c90002c1094000b05ab0002c393c000b00050004c237c001300170004c0ca400130b6d0004c1b64001300290004c2184001306cd0004c00240077054b001dc08cc00770269001dc067400770937001dc070c007701c700e2400261146000981e7800260626000983ae800261042000983ff8002607aa000981e9800260012003b83a8800ee0e16003b8073800ee0d02003b8024800ee00c2003b804b800ee128e003b825f800ee0a46003b83c0800ee07ee003b805c800ee05e2003b83a6800ee00de04168014c0acc005300170014c0f14005303c90014c028c005300a50014c227c005306cb0014c00dc005303d30014c0b24005302d10014c37bc005306c90014c012c005300390014c00a40077054b001dc08cc00770269001dc0914007706a1001dc24dc00770463001dc060c0a71003983ae800e60ffe003981e9800e607a2003981e7800e600e200398049800e6015200398402800e6075e0039806080e92005300e70014c0f3c005303d30014c053c0053075d0014c1c54005300850014c1744005307050014c04ac005300d70014c3724005305070014c146c0d010005844f8001607aa000581e98001606f2000581bb800160ebe0005813680016071e0005851b8001606be0005823a800161bde000580fc80016037a000583fe800161c1a05388001c0f54000703d10001c0f3c000700010001c0acc000700270001c382400070d090001c0f04000703bd0001c1b3c00070d250001c31fc00070c790001c0f14000706f50001c0f24000704250001c268c000705690001c31dc000709870001c0c4c000700030002c3854000b0c810002c200c000b02ab0002c1bb4000b086f0002c0c14000b00050014c09d4005308df0014c005c00530a390014c10ac005303290014c320c005303690014c0af4005303910014c1a0400530029001cc21840073035d001cc21540073033d001cc31bc00730af1001cc127c0073003d001cc0b040073023d001cc31ec00730dd1001cc0a5c0cc1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x58342800161486000581c78001616f20005859c8001606be000583cd8001616fa00058313800160672000584e98001613ae000581a08001618e600058050831a2000700010001c000c000b00050004c0024003b03c9000ec0f14003b0d07000ec306c16ad00098013800261a12000987048002600020009800180026000a00098014800260d960009837a80026079e0009815980026084a000982d5800260ad2000984c38002613f60009800480076002e001d800e800ee125e003b84cb800ee1a0e003b8006800ee078a003b82a4800ee0076004f84308013e0d9a004f83f18013e009e0055862e8015604ea0055851c8015608560055815e8015607220055812980156067a0055824f801560d02) (ReplayFast.packedGroup 2 0x1304250004c15a40013043f0004c2414001306f50004c0f3c001300f90004c00f400130c210004c04d409290005863680016106a0005869280016078a000581e480016084a000582b480016087e000584828001618fe0005837a800161a5e000581ea80016079e00058164800161a12000581e080016077a00058638800160ebe))))
def a17 : List (Nat × Nat) := [(1,0x3880f106002400c0020), (2,0xe203f81ca0c004f02400f206101880bc040010), (4,0x75635887100fa079038018405a02a010007c032008), (20,0x31b17443880f107280c405c011), (28,0x1ac4388070032013c06202f013808003e01a), (36,0xf204f02480dc04001f00c8044018008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1380008004e006e001380148004e00ba001386838004e078a001381e48004e084a001382b48004e13f6001381688004e00aa0013816e8004e0fa6001380408004e0082001381a88004e079e001381898004e0b8a0013821f8004e120a001383658004e07a6001381598004e132e001380098017e0d92005f80288017e00be006182a58018604d2006180308018e18b60063873282f7a00c30183037e4017e01ee005f85f88017e0286005f80af8017e0d32005f82f981c12008305c50020c1094008305690020c10fc008309050020c228c008306cb0020c1bd4008308210020c1ffc008303cf0020c1b3400830041002fc1c7c00bf01ad02214017618360b56802ac0f5400ab0001002ac001400ab0003002ac2dec00ab035f002ac382400ab038f002ac0b6c00ab0027002ac342400ab0037002ac00a400ab06cb002ac1bd400ab086b002ac0b1c00ab03d3002ac0f3c00ab02b3002ac0b4400ab08a3002ac364400ab07d3002ac1cfc00ab0129002ac043c00ab0313002ac2de400ab0b39002ac272c00ab0007002ac2dd400ab028d002ac1b2400ab0339002ac274c00ab09d7002ac0d0400ab0755002ac0efc00ab03f3002ac341c00ab003b002ac0f1400ab0549002ac03a400ab055306a9400de000a00378435800de0006003781e9800de000200378159800de004e00378704800de059200378168800de1a0a003781e1800de078e00378684800de078200378158800de0eba00378515800de014600378052800de006e0055869b801561a0e0055844f8015613f6005581e2801560d96005581e48015611460055850680156003a0055816e801560fa600558040801560376005582ae801560d9200558020801560086005585f8801560a96005581348015600a2005585f9801560a920055813980156045204648028c0e0c00a3038704e94010e141a004381e88010e079e004380a18010e02be004385ed8010e015a0bd48020c2834008308a30020c1b2c008303cf0020c1b34008307e30020c03e40083079105ea40076141a001d82e280076084a001d83ae80076058e001d81e980076079e001d81e6800760ebe001d809480076021e001d85bc800760cea001d82fe800760aba001d80bb800760086098c8002c000c000b03d30002c0f44000b03cf0002c0004000b02b30002c009c000b0e090002c0b24000b02d10002c3424000b03c10002c0ef4000b0d050002c0f0c000b03c70002c1b3c000b0d2f0002c31b4000b0d250002c31fc000b08350002c0f14000b03c90002c1094000b043f0002c15a4000b09050002c27ec000b03130002c0014003b0e15000ec3204003b0803000ec0074008302dd0020c21e4008302750020c1f4c008303290020c0204008300410028c321400a3004f0028c189c00a30051002ac320c00ab010d002ac2b4c00ab0e75002ac0a3400ab0c7d002ac1cec00ab0a33002ac0a5c00ab0c7b002ac1fdc00ab00f7002ac039400ab07b1002ac0404129100518168801461a4a005181e28014607920051816e801460fa60051863680146106a00518212801460ad20051821f80146120a005180138014618fe00518000801460566005187048014615de005181a18014613a6005181c18014606fa00518370801461cca005181138014618f600518548831f2009f03290027c0c14009f08350027c1094009f05690027c10fc009f09050027c1bd4009f03d30027c0f3c009f003d0027c1c7c009f08150027c1954009f05650027c1104009f094d0027c05840ee50041837a8010607a6004181e78010600960041861d8010612560041853b8010602a2004180b0801060082004f82d88307a003b03d1000ec0014003b0e15000ec3424003b06cf000ec200c003b0305000ec3204003b086f000ec0aac003b03cf000ec3494003b03c5000ec0f24003b0425000ec15a4003b09fb000ec0c4c003b0c6d000ec20d4003b0003000ec10fc003b0905000ec009c003b0c7f000ec1bd4003b0d2f000ec0b1c003b07ff000ec10c4003b03d5000ec0f4c003b0001000ec0acc003b0e09000ec0b24003b0c71000ec1d7c003b0129000ec09b4003b038f000ec2de4003b0b1d000ec2ce4003b035f000ec399c003b0351000ec0074009f0c850027c2bb4009f03390027c2c04009f003b0027c320c009f08f10027c290c009f01730027c05dc009f09fd0027c31ec009f07f50027c279c009f08290027c263c009f097d0027c0a44009f00510027c1564009f099f0027c02a4009f05d10027c0484098d003b813b82032003b066f0595400161a4a000581e280016079200058212800160ad2000584fd8001618da0005841a8001600060005821f80016120a000580138001618fe0005837a800161a5e000581ea80016079e0005800080016056600058704800160592000581bb8001605a200058682800160786000581e380016000a001d816e800760fa6001d85cd800760376001d86428007606ba001d800e800ee00d6003b8050800ee18d2003b81a0800ee04e2003b8428800ee088a003b80c6800ee055a003b863e800ee1152003b8548800ee1906003b863d800ee04e6003b8134800ee04520464800ec0f54003b0d05000ec0f0c003b03c7000ec34bc003b0027000ec31fc003b0d25000ec0f14003b03c9000ec000c003b0425000ec15a4003b09fb000ec31b4003b0835000ec10fc003b0905000ec0b44003b0e09000ec0004003b0005000ec0b74003b07d3000ec06ec003b0c85000ec0d74003b0b9b000ec21e4003b06db000ec0b5c003b06f5000ec1b3c003b02c7000ec1ffc003b0431000ec0f4c003b03d1000ec0f3c003b02b3000ec0b24003b0d09000ec0f04003b03bd000ec227c003b0c73000ec01f4003b026b000ec0cfc003b034f000ec2024003b06fd000ec2bcc003b02a9000ec079c003b0291000ec22a4003b0c83000ec09cc003b0833000ec1b4c003b02d9000ec0024003b0627000ec274c003b0183000ec0e0c003b0c7b000ec1194003b02bb000ec089c003b07b5000ec040c18f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2dd0009c2414002709fb0009c1f4c002700810009c0104002700130015c029c005700350015c1b24005700510015c017c00570c5d0015c01840057054b0015c09a400570e650015c15240057002b0021c203c0087004305f94018617e2006180a1813d200bf0339002fc014400bf03d5002fc0d7400bf03d1002fc0d4400bf0329002fc0f1400bf03c9002fc171400bf0425002fc15a400bf043f002fc241400bf07ff002fc0f3c00bf02c9002fc0ddc00bf0341002fc214400bf08f9002fc063400bf018b002fc1cac00bf0547002fc068400bf0a91002fc152c00bf08c1002fc0b0400bf0577002fc19dc00bf0143002fc17e41009001381e88004e004e001380018004e000a001386848004e1c12) (ReplayFast.packedGroup 2 0x1c0f4c000700010001c0acc000700270001c3824000702d10001c3414000703c30001c0f1c00070d090001c000c000b00050009c21ac002700370009c00a4002706cb0009c1bd40027005d0009c341c002703c50009c0f24002704250009c1714002708a30009c01540027043f0009c15a40027))))
def a18 : List (Nat × Nat) := [(1,0x1c40788300120020), (14,0x3b59ac43880fe06001e40c8061017808003e00e), (29,0x3880f106782c015e084), (32,0x1ac4ba01c408f027813007d03c8184040011), (39,0x6b10e204781f807d03c81c80c806101680a403e019), (40,0x1c4076839413a099)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa30009c1d64002705450009c004c005303cd0014c0a1c005302850014c343c00530d0d0014c25c4005300290019c0d5400670ac30019c0d6c006703610019c3454006706c90019c032c0f45002981df800a60776002986b7800a60d72002981a7814fa002706eb0009c0efc002703bb0009c228c002706cb0009c0b84002702e30009c0854002702130009c1f5c00270d030009c0b24002700d30009c2af4002701690009c26f4002707c90009c1b240027053f0009c0d840027034f03f24000e0002000387048000e1a12000380018004e002600298014800ce11060033848d800ce0b56003381e4800ce078a00338683800ce14560033860d82d5a005303c10014c00a4006700a30019c0294113d001380018004e054a001381ea8004e07a6001381e88004e079e001380008004e0566001380138004e1c12001381648004e05a2001386848004e0782001381de8004e1a4a0013863f8004e078a0013837a8004e123e001381e48004e18f2001382128004e0ad200138009800ce1c2a00338640800ce055600338187800ce006e00338638800ce00660043839f8010e07ae004380a38010e04ce004381c68010e0516004380d58010e06a6004380d38010e18f6004384628010e08ae004386378010e0e220043840d8010e1ba20043816a8010e04fa004384168010e008a0043842a8010e0a9e004380b88010e0536004386418010e09a6004380888010e11e2004380b280e6a006f06ed001bc0a94006f03d1001bc0f3c006f0a39001bc067c006f0275001bc00dc008707110021c0d440087033b0021c08fc0087093b0021c02bc008705ef0021c0794008708cb01d6400de1472003781c8800de04ea003780cf800de10de00378376800de07aa003781ae800de02de00378129800de067a003782f6800de11960af08019c0b5c006703d10019c004c00670e150019c3424006706cf0019c200c006703050019c3494006703c50019c0f24006704250019c15a4006700030019c009c00670c7f0019c247c00670c790019c1bd400670c6d0019c20d4006703d30019c0f3c006700010019c3824006702c90019c31c4006701290019c00cc006f0c75001bc372c006f0329001bc3124006f0c85001bc2184006f0c6f001bc0114006f0655001bc1744006f0441001bc17cc006f01610613400ce1a1200338367800ce002600338401800ce000600338013800ce18fe0033848f800ce18f200338692800ce078a003381e4800ce0dea00338152800ce0ffe003381ea800ce07a200338704800ce0592003381bb800ce0782003381de800ce04da00338144800ce071e00338442800ce146e00338293800ce06be00338245800ce10da0033863e800ce0e2200338314800ce058600338417800ce05b20033800d800ce035e003380d1800ce1906003384a0800ce022200338478800ce0536003381cd800ce02ce05168009c3494002703c50009c0f24002704250009c15a4002700030009c009c00270c7f0009c247c00270c790009c1bd4002706cf0009c0a94002703d30009c0f44002703cf0009c0004002702b30009c3824002702c90009c0b4400270d090009c0f04002703bd0009c0ac4002700130019c1cfc006703d70019c099c0067084f0019c0a2c006703530019c069c00670c710019c231400670c6f0019c1c44006706850019c051c006702d50019c09f4006701e70019c0114006703110019c2154006706230019c05c4006705b30019c320c0067011102e74004e1a4a001381e28004e0792001382128004e0006001380138004e18fe0013848f8004e18f20013837a8004e18da0013841a8004e054a001384108004e0ffe001381ea8004e07a6001381e88004e079e001380008004e0566001387048004e0592001381688004e1a12001381e08004e077a001381898004e002600338035800ce014200338634800ce068200338138800ce06b600338222800ce055a003380f8800ce03f20033801a800ce18ea0033801b800ce050e003380cf800ce100e00338641800ce00660043836c8010e11520043805b8010e01ba004386128010e057a004384208010e12060043816a8010e0162004380228010e00b20043802d8010e0c4e004386178010e015e004384d88010e100a0043863d8010e18fa0043806b81c82006f0313001bc0b5c006f0d25001bc0f14006f03c9001bc1094006f0569001bc0b24006f0c71001bc00ac006f0129001bc1a14006f0147001bc102c006f00590204400d606ee00358144800d6071e09148015c0b7c00570dcb0015c0e3c0949001381e78004e0626001386928004e078a001381e48004e084a001380018004e004e0013863f8004e123e0013863c8004e0dea001386368004e106a001383678004e054a001384108004e0ffe001381e98004e07a2001380008004e0566001387048004e0592001386848004e07820013844f8004e18e60013803e8004e069e001384048004e0552001380f18004e03ce00138009800ae11be002b80cf800ae1906002b836c800ae1152002b805b800ae018a002b8612800ae057a002b8420800ae114e002b816c800ae075e002b802c800ae00a6002b8058800ae190a002b8095800ae0abe002b82e8800ae12720c7c8009c0f3c002703d10009c0004002702b30009c382400270c730009c0d3c002708090009c079400270d090009c0f04002706cf0009c227c002702d70009c0ac400270d250009c0f14002703c90009c1094002705690009c000c002700270009c31fc0027091f0009c31e4002706f50009c0a94002703d50009c0f4c002702c90009c0ddc00270c710009c1a14002700050009c004c005709590015c24ec00570c7b0015c058c0057088507054004e079e001381898004e0006001380138004e18fe0013848f8004e18f2001386928004e078a001381e48004e07aa001387048004e1a12001381e08004e077a001386378004e0e22001380228004e146e00138626831d2000b02df0002c372c000b08e30002c09b4000b038f0002c103c1c19) (ReplayFast.packedGroup 3 0x6810019c25c4006701750019c00a4006703cd0019c0a1400670d0d0019c057c006701430019c0464006704ff0019c228c00670d2b0019c1c9400670d110019c10e40067053f0019c25dc006707650019c1dcc006702b70019c25bc0067031f04b0400a61a0e00298478800a614860029855f800a60a7e00298067800a614aa0d008009c382400270d050009c000c002706eb0009c1f5c00270d030009c009c0027069d0009c341c002703bf0009c0eec002706cb0009c1a04002708a30009c3494002700010009c0acc002702e30009c342c002705030009c1dbc002704250009c15a4002703d70009c0b7c002702e10009c0854002702130009c0dfc00270d2b0009c0eac002703a90009c0ac40027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b30019c0b8c00670d0b0019c140c00670d050019c1bac006704250019c15a4006702c90019c340c0067069d0019c1f5c006702e10019c084c006702150019c0b7c00670d250019c1dbc006703d70019c009c00670d070019c0efc006703bb0019c1b2c006700130019c344c006702770019c1cb40067037f0019c0e14006706970019c256c0067) (ReplayFast.packedGroup 0 0x19c3824006700030019c0ea4006703ab0019c00040067))))
def a19 : List (Nat × Nat) := [(1,0xe203c4180090), (2,0x1dac3880fe07c03c41ca0e105802b8152081), (9,0xf1060024005e020), (20,0xd6265e0bf03b81a80c005802bc11c08404001fc0f2064030815009e01f), (21,0x3b583f81f40f80760394176081), (25,0xf10600240050020), (26,0x1fa0fa07883941c20ad)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc37000cc0bec0033075d000cc0ac4003305df000cc0f4c003303cf000cc382400330d05000cc0f0c003303c7000cc0acc003301dd000cc076c0033019b000cc16d400330543000cc1514003305af000cc0c140033095d000cc0064007f0027001fc2424007f0d3b001fc35e4007f0d7b001fc1d7c007f0b0f001fc0f6c007f026d001fc0e3c007f03eb001fc09a4007f0033001fc0f84007f020b001fc1214007f0a31001fc0d0c007f072b001fc1cf4007f0219023e400ce020a06b08013c0f4c004f03050013c2574004f02fb0013c0f3c004f05c90013c130c004f078b0013c01e4004f00770013c0244004f08fb05984006607a6001980008006605320019861b8006610ba0019815980066060a001984ae80066053e001983658006610b6001983ae800660ffe001981e7800661c12001981648006612d2001986e280066001a001983f8800660d26001983af80066012e0019800c8009e1a760ac08009c0ac4002707ff0009c10c4002703d50009c0f44002700010009c0a6400270e090009c0b24002703770009c0b44002704250009c15a4002703cd0009c1d7c002706850009c09b40027038f0009c0d7c002700130013c009c00670033001fc16ac007f0d91001fc2ce4007f0037001fc339c007f0c23001fc3194007f0b85001fc0d04007f063d001fc2144007f0ceb001fc3264007f0295001fc2cdc007f057f001fc33a4007f029b001fc0d440699003781ea800de06be003781c7800de04da003781e8800de06f200378135800de067e00378516800de13ae003781a7800de0d4600378242800de0dfa00378211800de14da0037839b800de06e600378445800de126a003781b3800de030a0037852b800a2006706cb0019c38240067026d0019c0f54006703d30019c0004006703770019c3424006703c10019c0a24006702370019c2a040067045d0019c0fc4006702cb0019c09ac00670a2106734009e0026002787048009e084a002782b48009e0ebe002781368009e079e002781e68009e0252002782dd8009e0626002783ae8009e0562002780008009e0bbe002781e98009e0532002781bc8009e06ee002781688009e10a60027843a8009e0036002782d58009e1b22002785b88009e167200278013800ce005200338019800de006e003f861b800fe10ba003f83bb800fe1642003f85bf800fe166e003f801f8010e045a004380c98010e052a004384c68010e12d6004382348010e026a0043814881782006f02d1001bc3644006f05ab001bc0004006f0875001bc1b74006f0853001bc0f54006f0425001bc15a4006f075f001bc0d7c006f0e09001bc0e3c006f026d001bc0f34006f05df001bc0f4c006f03d1001bc0ddc006f0d09001bc0f04006f03bb001bc0fc4006f03bf001bc0d04006f04f3001bc18f4006f0a81001bc2144006f0d9d001bc341c006f01f9001bc07dc006f0191001bc0694006f03c5001bc2aac006f041b001bc1134006f0547001bc0b0c006f02c5001bc0dd4006f0197001bc2794006f00eb001bc0384006f04c9001bc11bc006f054b001bc1524006f02c1001bc315c006f0269001bc08640875003382d5800ce000200338429800ce0b760033814c800ce05a200338684800ce078200338050800ce07de003385c083222005303d50014c0d7c0053038f0014c09b4005303d10014c0de40053026b0014c0cfc00530a2d0014c275c005304850014c0dcc09c1002781688009e1c12002781bb8009e06f2002780008009e0562002782128009e0ad2002783af8009e04da002780098009e0036002786c88009e0b560027858a8009e1672002781e78009e079a002780948009e0592002783428009e0b76002783ae8009e07a6002781e88009e053200278013800a6165e0029861b800a610ba002983bb800a6164200298054800a6007e002981cf800a61632098c8013c0b44004f04250013c15a4004f03cd0013c16ec004f0e090013c0ddc004f03790013c0004004f02b10013c1d7c004f026d0013c006c004f0e630013c214c004f02c90013c1a14004f05df0013c0f44004f0d090013c0f04004f0e1b0013c1fc4004f03ef0013c0aa4004f034f04044006e0512001b811b8006e12d2001b82468116a00270e090009c0b24002704250009c15a4002703cd0009c1a14002705bb0009c1d7c002700010009c177c002702990009c0b4400270d090009c0f04002702b30009c07740027000d0009c364400270e630009c310c00270c4b0009c339c0027085b070d400360002000d80ed8003603ba000d81ea8003606be000d870480036071e000d8136800360eba000d83ff8003607a6000d81e880036079e000d81bb800360512000d844280036146e000d840e800360946000d80f98003603f6000d812880036105e000d80018003619ce000d8632800361932000d86758003600fa000d800d81a4a000701cb0001c20ec000701a901ca400061c120001868280006004e000180008000e0566000380018003605c2000d8171800361a16000d834e800360752000d81d580036070a000d81bf800360426000d8683800361a4a000d81df800360776000d836580036001a001383ee8004e0e8a001380328004e12b6001383648004e0d2e001386898004e0eb2001380518004e06aa001382a28004e06c20ac28006c3824001b0d050006c000c001b06eb0006c1f5c001b0d030006c009c001b069d0006c341c001b03bf0006c0eec001b06cb0006c1a04001b0d2b0006c0b84001b02e30006c0854001b07250006c3494001b00010006c0acc001b0d0b0006c140c001b076f0006c1094001b05690006c0f5c001b02df0006c084c001b038b0006c0dfc001b03850006c0eac001b03a90006c0b24001b00130006c344c001b02770006c1cb4001b06970006c0aec001b095b0006c25c4001b01750006c044c001b015f0006c00a4001b03cd0006c0a14001b0d0d0006c0ca4001b00330006c0aac001b000d001bc2a8c006f0755001bc12fc006f0c6b001bc0a54006f0563001bc0ad40891) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3c50021c341c008703bf0021c0eec008703cf0021c0c4c0087075d0021c0ac4008700010021c177c008703d30021c382400870d050021c0f0c008703c70021c010c008b00450029c16d400a705430029c0c1400a700a10029c009c00a7095d0029c242400a70d3b0029c35e400a70d7b0029c00cc00a7075f0029c2c3c00a703db0029c0f8400a7026d0029c0e3c00a703eb0029c08d400a702690029c082c00a704850029c28c400a703430029c1cac00a7073d0029c086408f90045817d80116079200458000801160bbe004583ff8011607a200458704801161a0a004581e180116078e004582068011604d6004581a7801160d460045801b80116007e0045837e8011607b6004586c3801160ebe004582478011603320045807d801160ad20045822e8011607da0045813780116170603e08021c0abc008702fb0021c0f24008703c50021c341c008703bf0021c0f3c008703130021c1d74008702b10021c2084008707ff0021c0f54008703d30021c000400870e090021c0ddc00870d050021c0f0c008701cb0021c25a4008703eb0021c00fc008705b50021c150c00870d8f0021c313c008700a10021c009c008703e10021c0ca400870d3b0021c22140795003f836e800fe07aa003f81e8800fe079e003f81bc800fe067e003f8516800fe069e003f850f800fe0e6a003f8404800fe0d7a003f80f28113200330001000cc0a64003303c9000cc0f1400330d07000cc0efc003303bb000cc21740033) (ReplayFast.packedGroup 0 0x8702fb0021c0f240087))))
def a20 : List (Nat × Nat) := [(0,0x3c4180090), (1,0x70835c1a80be05b827c134091), (6,0x1c407e83c41c20c005881b805e01e), (9,0x6b10e203f81e20c003c80bc04001e), (12,0xd601c407f03c41800b101c00bc04001e), (13,0xe203f81fa0f107603a81cc0e105802b813e091), (19,0x155038803801800bc05a029013008003a019), (20,0xe203f41e20e50548270130091), (25,0x6102680ec05e02d014808003a014), (27,0xe203f41e20e505802b8152091), (31,0xe203c41ca0b0054828013e091), (33,0x6b00e203f81e20c0058027c0f202f016808003a019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd228029c000400a708530029c00c400a700450029c004c00a708790029c1b6c00a703cf0029c0c4c00a702b10029c0f5400a703d10029c0a6400a70e090029c0de400a70d050029c0f0c00a70053002dc0f2400b703c5002dc341c00b70d27002dc0efc00b703bb002dc150c00b70c37002dc09ac00b7033f002dc28b400b7034f002dc1a8c00b7003f002dc0bec00b70a1f002dc1cd400b70809002dc1bf400b703db002dc1af400b701e5002dc0a4400b70199002dc03ec00b707ed002dc135400b704ab002dc20c400b7088b002dc015c00b70391002dc121400b7026f002dc0f8400b70a19002dc190c19c1005380008014e10ea005384298014e0062005380228014e00260053843c8014e0db60053816e8014e0562005382ef8014e07aa005381e88014e079e005387048014e06f2005381688014e0fa6005386c28014e0b56005380298016e04d6005b819f8016e145a005b81a78016e007e005b850f8016e0e6a005b84048016e0dfa005b835e8016e03ca005b80cc8016e0fda005b826a8016e058a005b84188016e1116005b815e8016e0722005b87188016e090a005b861e8016e1a4e005b86518016e04de005b81e28016e0f3a05468018c0114006300130018c21e4006306db0018c0f3c006303130018c1d74006307ff0018c0f54006303d30018c0f44006300010018c3824006302c90018c0ddc00630d090018c0f04006302870018c08dc006300430018c005c006306cb0018c330c00630c930018c32c4006303bb0018c20d4006303290018c0efc00630d070018c0f14006303c90018c1094006306d90018c00c400b70c65002dc227c00b70341002dc09c400b70a29002dc18f400b70851002dc0d6c00b70445002dc24dc00b70ceb002dc326400b70295002dc0ab400b701f9002dc0b2c00b70269002dc042400b70807002dc338c00b70059002dc33a400b701cd002dc249c00b7093d002dc21ec00b70703002dc0a5c00b702d5002dc1c8c00b7013f02604016605f60059807d8016609520059802b81a7a00630e090018c0b24006300130018c1b6c006302870018c0f44006303d50018c0f4c006303cf0018c0004006300430018c330c006308350018c0114006300170018c32c4006306cb0018c0eec006303bf0018c341c006303c50018c0f24006304250018c1b64006308790018c324c00630031002cc339c00b30a21002cc173400b301210220400c607a60031803e800c61c1200318164800c600260031836d800c6050e003181e8800c607aa003181e7800c6000200318021800c619860031841a800c6008a0031800b800c6196200318365800c60776003181df800c61a0e003181e2800c6079200318212800c60db20031843c800c6192600318194800c61a320031811b800c60626003183ae800c6056200318410800c60ffe003181bc800c61a12003181e0800c6077a00318135800c6067e00318534800c6145a003181a7800c60d460031843b800c6143e00318312800c610120031837e800c619c60031864c800c60e5600318154800c605220031807d800c605260031832b800c6012e0031825c800c6006200598486801661b32005985ad8016605fa0059806a8185a008b00130022c21e4008b00010022c177c008b0e090022c0b24008b02b30022c0774008b01db0022c011400b30059002dc1b2c00b70c93002dc339c00b70c65002dc0eec00b70e45002dc0efc00b703c9002dc0f141a0d00598022801660002005980ed8016603ba005981598016600260059843c8016605ba005981e780166062600598158801660bbe0059814c801661a0a005981e180166078e005984298016600aa005981e480166078a00598683801661a4e005981df801660b6a005981dd801660a86005982a280166186e00598013801661212005986cf8016618720d22802ac000400ab0875002ac214c00ab05df002ac382400ab02c9002ac0b4400ab07d3002ac361400ab05ab002ac014c00ab0e45002ac319c00ab0c39065a4014e19120053861c8335a008b00130022c1b6c008b03d50022c0f4c008b03d10022c0f3c008b00010022c0a1c008b00430022c1b2c008b03bb0022c0efc008b0d070022c0f14008b03c90022c0f4c008b00010022c076c008b00130022c1b6c008b02870022c0f44008b03d50022c0f3c008b00430022c3194008b007d0022c0774008b02b10022c3424008b06cb0022c16cc008b0ce70022c0acc008b02dd0022c1d74008b0e090022c0b44008b03c10022c0ef4008b04250022c170c008b05c50022c1f4c008b06bf0022c011400a704210029c216400a7017f0029c326400a70cb10029c049c1ae1004581688011600260045816e801160fa6004582e280116084a004581e9801160002004580ed801160db6004581438011607a2004581ea80116079e004580218011618ca0045803e8011603ba00458158801161a1200458365801160b6600458673801161a3200458159801160626004583ae80116004e0045867480116039a004580cf801161962004584bd801161bf20045804c80116013e0045801882cc2008701cb05664004e079e001381898004e0002001382ef8004e0ffe001381ea8004e07a6001381e88004e0532001387048004e06ee001386828004e0786001380098010e0792004381e28010e1a0e004381df8010e07760043861b8010e10ba004383658010e05f60043836e8010e003200438021801160a8a004581a08011604e20045831e8011610a2004581ad80116088a004584a18011607c20045814a8011603f2004580fb801160322004580d2801160dca0045825080116058a004580228014e01f2005380828014e0afe0053808b8014e09920053816f8014e15020d868022c0004008b05df0022c1ffc008b03d50022c0f4c008b03cf0022c3824008b02c90022c3414008b03c30022c0f1c008b040d0022c0fb4008b0cef0022c3374008b05690022c20d4008b01290022c1d7c008b002b0022c0e3c008b052b0022c19d4008b02c30022c059c0951) (ReplayFast.packedGroup 3 0x5b81bb8016e05a2005b84958016e1872005b80a88016e02b6005b80b08016e18ce005b86018016e0bf2005b81388016e10a2005b84028016e052a005b851d8016e0e1a0564802ac000400ab05df002ac0a6400ab02d1002ac342400ab03c1002ac227c00ab0995002ac30dc00ab085d002ac0efc00ab0d07002ac0f1400ab03c9002ac1f4c00ab0d85002ac30e40b55005380008014e10a6005380188014e00260053843c8014e05ba005381e78014e0626005382ef8014e0532005386828014e0786005381e38014e055e00538029801560556005580358015601420055802a8016e0792005b81e28016e1a0e005b86938016e077e005b81dd8016e186e005b80138016e1212005b86cf8016e1872))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x377002dc0b4400b707d3002dc361400b705ab002dc2e6c00b7005b002ec30f400bb0cb5002ec349c00bb0945002ec0d0400bb0271002ec214400bb035b002ec111400bb0943002ec0f1400bb0c9f002ec062400bb02ad002ec07dc00bb01a5002ec01cc00bb0a85002ec14640a91005b81948016e079e005b81898016e07a6005b87048016e0592) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2dd002dc21e400b70031002dc014c00b70055002dc01ac00b70001002dc21d400b70853002dc011400b7075d002dc177c00b703d5002dc0f4c00b703d1002dc382400b7) (ReplayFast.packedGroup 0 0xb703cf002dc004c00b7))))))
def a21 : List (Nat × Nat) := [(9,0xe203f81e20c003c80bc04001e), (24,0xe203c41c20c003c80bc04001e), (33,0x4001fe0f107082f81760b704f8244076037), (34,0xe203c41800b103c80bc04001e), (41,0x1c4078830013e07901780b404001e), (42,0x7101f80f107003000fc07901600a004001e), (44,0x7902e0124078029010007403200c), (45,0x6b10e203c418009f03c80bc04001e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd090017c0f04005f03ef0017c0acc005f03d30017c01f4005f02af0017c004c005f075d0017c0f3c005f0e090017c0b24005f05dd0017c2ccc005f09210017c1b34005f01cd0017c067c005f0c8b0017c053c12e50019815980066079e0019818980066002600198000800661a0a001981e180066078e0019800c800be00d6002f8017800f60ebe003d82b4800f60ae2003d869d800f6084a003d81e4800f6078a003d8683800f6077e003d81dd800f60d86003d81dc800f60086003d848e800f6007a0e008021c0efc008703bb0021c0c14008703cf0021c01ac008703d30021c01f4008702af0021c1d74008702b10021c17740087004b0021c2ccc008709210021c1b3400870db10021c16f400870c450021c02640087009f0021c252c008709470557400be079e002f8035800be0002002f80cd800be0566002f81e9800be00fa002f8009800be0562002f83ff800be07aa002f8704800be06ee002f8136800be071e002f81af800be0512002f8442800be103a002f851b800be05b2002f800f800be059e002f8233800be0596002f8539800be0c66002f8458800be005e0043803c8010e01220043868e8010e16620ca0800fc0f3c003f006b000fc0f4c003f007d000fc1d74003f07ff000fc1a4c003f0663000fc101c003f001f0021c012c194100198000800660336001980ee800660566001981e98006600fa00198009800660546001981ea80066079e001987048006606ee00198665800660a86001982dd800660252001986d780066077e00198664800661916001986838006605120019844280066146e0019862380066078a00198646800661bc603c88009c1d74002700010009c177c002707ff0009c0f54002703d30009c0f44002703cf0009c3824002703770009c3414002703c30009c0f1c0027040d0009c163c0027081f0009c0b9400270013000cc27ec00330c95000cc15a400330853000cc21d400330425000cc329c00330cc1000cc0bec00330043000cc3364003300190026c21e4009b03d90026c013400a70cd50029c0d0400a702710029c18f400a701db0029c214400a7035b0029c111400a709430029c0f8400a702950029c0ab400a701f70029c064400a701a50029c15fc00a707970029c1fb400a700570029c20c400a704d90296401360002004d82ef801360026004d864a8013610a6004d8653801360086004d866c801361a0a004d81e180136078e004d8206801360b1e004d840f801360032004d843c8013607b2004d80838013613f6004d82b480136084a004d81e480136078a004d86838013610ea004d8660801360dba004d869d801360eba004d81ea8013607a6004d81e880136079e004d87048013606f2004d803e801360f2e004d80268014e067e005380ee8014e145a005381a78014e0d460053850f8014e0e6a005384048014e0dfa005381ed8014e0d7a005380f28014e0522005383f68014e09aa0053829a8014e058a005386578014e022a0053807281f52009b02b10026c0f3c009b0c870026c16d4008900198000800660bbe001980098006600860019866c8006613f6001982b480066084a001981e480066078a0019868380066079e0019864a8006610ea001986608006606220019842980066194e0019817d800661a7600198682800660786001981e3800660f9a001981588006607aa001981e98006607a200198704800660592001981bb80066081a0019869a80066191e0019800c8013604da004d81c78013606be004d8014801360bb2004d8643801360b6a004d80228013619aa004d81a0801360c7a004d8222801361286004d854080136055a004d80fc8013603ee004d80c880136034a004d816f801361556004d8526801360dca004d859a8013606ea004d815e811ba008b03cf0022c0c44008b00a100134010e079e004380098010e0002004382ef8010e192a0043843a8010e1982004381888010e13f6004382b48010e084a0043836e8010e0562004381ea8010e07a6004381e88010e1c12004381bc8010e06ee004380188010e1a6a0043800c8010e04da001a8018c0a1c0085001383ae8004e07aa001381e98004e079e001380008004e1c12001381bb8004e062600138009800c605ba0031843c800c6008a003180188013600a6004d86618013619f6004d8649801361922004d81948013602f2004d802d8013618ca004d802a801360682004d8138801360c7a004d84288013606b6004d8222801361286004d80358013612f2004d864c80136052a004d815680136051e004d8675801360212004d8495801360c16004d80a88013602b6004d80b08013609ae004d834a801361806004d80268136a00b70053002dc1b2c00b703bb002dc0efc00b70d07002dc0f1400b703c9002dc004c00b70879002dc324c00b70031002dc324400b70179002dc011400b7075d002dc0f4c00b70e09002dc0b2400b7007d002dc016c00bb0ce7002ec02841ced005b83658016e0776005b81df8016e1a0e005b81e28016e0792005b80bc8016e1986005b841a8016e1a32005b81e88016e079e005b80008016e1c12005b81bc8016e05a2005b86848016e0782005b81de8016e067e005b85168016e069e005b83518016e143e005b837e8016e19c6005b83958016e0522005b80c08016e01ee005b81498016e0c4a005b832b8016e026a0c208029c00c400a700450029c004c00a708790029c1b6c00a702dd0029c0ac400a707ff0029c0f5400a703d30029c0f4400a700010029c0a6400a70e090029c0ddc00a70d050029c0f0c00a708530029c014c00b70055002dc016c00bb03c9002ec0f1400bb0d07002ec349c00bb03bf002ec0eec00bb0545002ec30dc00bb0341002ec09c400bb063d002ec214400bb035b002ec111400bb0943002ec0f8400bb0295002ec07dc00bb0191002ec069400bb044d002ec1fb400bb04d5002ec065c00bb02c5002ec20c400bb088b002ec0fac00bb0391002ec121400bb0269002ec0f6c00bb00df002ec016400bb0dff002ec042419c1) (ReplayFast.packedGroup 1 0x17c150c005f03bf0017c341c005f03c50017c0f24005f04250017c33e4005f08350017c21e4005f0cc90017c3484005f))
def a22 : List (Nat × Nat) := [(9,0x3880f106000bc04001e), (12,0x3880fe07883841800b103c80bc05a020), (15,0x7101980c004e01e80dc03001780b405201f), (23,0x1c407f83c41c20c005882a012202f01680a004001d), (24,0x1fe0f107082f81760b704f8244076037), (34,0x5540e200bc05a029013008003a019)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1861 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1861 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1861 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1861 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1861 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1861 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1861 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1861 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1861 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1861 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1861 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1861 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1861 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1861 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1861 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1861 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1861 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1861 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1861 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1861 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1861 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1861 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1861 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1861 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1861 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1861 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1861 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1861 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1861 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1861 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1861 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1861 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1861 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1861 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1861 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1861 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1861 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1861 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1861 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1861 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1861 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1861 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1861 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1861 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1861 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1861 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1861 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1861 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1861 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1861 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1861 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1861 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1861 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1861 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1861 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1861 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1861 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1861 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1861 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1861 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1861 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1861 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1861 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1861 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1861 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1861 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1861 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1861 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1861 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1861 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1861 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1861 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1861 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1861 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1861 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1861 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1861 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1861 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1861 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1861 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1861 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1861 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1861 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1861 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1861 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1861 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1861 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1861 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1861 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1861 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1861 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1861 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1861 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1861 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1861 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1861 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1861 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1861 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1861 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1861 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1861 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1861 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1861 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1861 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1861 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1861 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1861 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1861 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1861 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1861 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1861 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1861 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1861 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1861 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1861 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1861 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1861 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1861 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1861 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1861 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1861 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1861 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1861 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1861 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1861 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1861 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1861 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1861 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1861 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1861 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1861 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1861 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1861 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1861 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1861 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1861 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1861 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1861 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1861 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1861 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1861 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1861 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1861 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1861 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1861 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1861 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1861 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1861 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1861 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1861 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 23, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1861 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9623) : outRef i%2≠0 → outRef i/2<1861 ∧ newAt (outRef i/2)=i := by
  by_cases he0_75 : i<4800
  · by_cases he0_37 : i<2368
    · by_cases he0_18 : i<1152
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
        · by_cases he9_13 : i<832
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
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
          · by_cases he13_15 : i<960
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
      · by_cases he18_27 : i<1728
        · by_cases he18_22 : i<1408
          · by_cases he18_20 : i<1280
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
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
        · by_cases he27_32 : i<2048
          · by_cases he27_29 : i<1856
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
    · by_cases he37_56 : i<3584
      · by_cases he37_46 : i<2944
        · by_cases he37_41 : i<2624
          · by_cases he37_39 : i<2496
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
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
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
        · by_cases he46_51 : i<3264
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
      · by_cases he56_65 : i<4160
        · by_cases he56_60 : i<3840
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
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
          · by_cases he60_62 : i<3968
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · by_cases he63_64 : i<4096
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
        · by_cases he65_70 : i<4480
          · by_cases he65_67 : i<4288
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · by_cases he68_69 : i<4416
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
          · by_cases he70_72 : i<4608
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
  · by_cases he75_113 : i<7232
    · by_cases he75_94 : i<6016
      · by_cases he75_84 : i<5376
        · by_cases he75_79 : i<5056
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
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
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
        · by_cases he84_89 : i<5696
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
      · by_cases he94_103 : i<6592
        · by_cases he94_98 : i<6272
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
    · by_cases he113_132 : i<8448
      · by_cases he113_122 : i<7808
        · by_cases he113_117 : i<7488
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
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
          · by_cases he117_119 : i<7616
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
          · by_cases he127_129 : i<8256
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
      · by_cases he132_141 : i<9024
        · by_cases he132_136 : i<8704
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
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
          · by_cases he136_138 : i<8832
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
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
        · by_cases he141_146 : i<9344
          · by_cases he141_143 : i<9152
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9623 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9623 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9623 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9623 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9623 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9623 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9623 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9623 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9623 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9623 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9623 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9623 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9623 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9623 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9623 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9623 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9623 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9623 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9623 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9623 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9623 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9623 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9623 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9623 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9623 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9623 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9623 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9623 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<9623 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 5, newAt (1856+i.val)<9623 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1861) : newAt i<9623 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
