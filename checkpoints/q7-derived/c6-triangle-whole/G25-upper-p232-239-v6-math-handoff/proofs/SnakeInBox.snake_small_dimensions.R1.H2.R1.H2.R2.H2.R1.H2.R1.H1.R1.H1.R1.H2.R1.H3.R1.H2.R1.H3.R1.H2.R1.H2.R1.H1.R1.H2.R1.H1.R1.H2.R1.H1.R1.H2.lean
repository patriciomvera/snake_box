import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x7599d5b752dd7875b5d657568f000c3cefb75b1d647565d4937a01cd377c5fc197069f1754626758dd5875204c321e04bf29c84c2751ca7029cc2fb29c42f929b9d4620481bd21b84ba0e3838d13144bc12dc4b606782cd0e443930e4811a04642c20af82950a3828a0a241150644190 else (if page < 2 then 0x7645d8975fdd74757dd5240e9051413104e3ee132551b0eca3b24eda4b912e051a8ed57641d737578d173460d193240c8c3238b982e813b72e78a1e28b4a1d4b74a26289c7701d7d2d81d887644cf12d74a792ed75f12797635d7029e8f0529d9d8c75bc88037ac87d4559d8375e5d6e else 0x72913357231cc75e09c9659d5c84720da6248691796e618a46bdd8956ce1ad86279ae66cc97cc5df9884656d9da64bd76b640588258e97535c8943e50fd445534d4405351d94762dd8275ddd6276c1dad7679d937629d8175d9d6a7585d544fd1205484d2174f89494459117245d9dab)) else (if page < 4 then 0x141050213ec4fa13d44f113c04ef13b84e713984e513904e113784d4134c4d254c950a54214ef53ad4da52b94a5525548c51d944f501d3f84fbd3e54e612e643350553eecede34ccba228c488820887750e9c3180a6c15f71c9c747051d0b6d19cd77361a00661598472bd981729dcc1 else (if page < 5 then 0x22ec8ba22e48b722d88b422c08af22b889e227489b22488911ebc7a91e9479c1e6c7931e4857f15d056e15a4565159054f153854d153054b15285491514544150c54114fc53814dc53614d453414cc53014b852b14a4524148c51e147451c14645181458515144850f143850c1418505 else 0x2f20bc72f18bc52f10bc22eecbba2ee4bb82edcbb62ed4bb32ec0bac2ea0ba72e98ace2b34acc2b28ac92b00abf2af4abb2ae8ab52accab22ac4ab02abcaa92aa0aa32a4ca922a44a8e2a1ca852a108f123c08ef23b48ec23a48e623908e223808d923608d623548d123308ca23148c4))) else (if page < 9 then (if page < 7 then 0x47411b77b1ddc4008ff33fc0fec3f94fdd3f6cfda3f64fd83d00f3f3cf8f3c3cc4f2f3cb8f183c50e55391ce3e38f4e3938e0e353874e1c386ce1a3860e173858e053810e033804e0037fcd4e303cc063014c032ffcbfc2fdcbf62fc0bef2fb4bd62f54bd42f4cbd22f44bd02f3cbc9 else (if page < 8 then 0x7745dce5464a5420b483c044cbfe300483033d4fef3fc8dc52eb48ac46490a371a1d2673c58e873b9cfe73b5bfe6ec58cb6a4164a59258da58e16334eed4704ee946f53a14e04a90daf29fc81f20793b44ed8a0444c8a0f3aec82136c0818369c150369814f3694d45205813a04e4811 else 0x41140860e75ba4466c47a5159ddf2c24937229801c2cddc5221e504648bd1522160a3c292cf5d5e5948d7774a20418d2e91e1000d34f400b201c804200c801401cf50396543a4cd8b0824d94664c414974b4950453ed5056ff51dc6ebd12f54a551e778dddb7769dd9775ddd67751dd2)) else (if page < 10 then 0x62c112367cd9e0ad56f346657b83b1c37b56c9ceb465814c4254cee2e1cd9109c123948c047833cccfd33c4d71363825746410b342950a7101846e122c3260cfc34707b5ce308d57935e39d1c58d182a5ef9bed4fc1c4b09813d872f437f5bb967e5ea80812c84fb37799171365d167 else (if page < 11 then 0x9d1c7e1d3564f6f914811df817735adde45d8d4540208dcb4e643c235a47be538dde71c706f951406d04e793db6510cd920ec83e28ad20909ac5da3d44e5a40212d34cdd3113d494392294e0b38302470bc939d4f0d3a56a1434c1229c3c05512282c88db936e823d284c13704b5188 else 0x10d4354330826e3a9477a2dcd1f70b94b5411087f11288f5c11603e91fc0ec004d4f9e285917407e98b32529259360045a412084f0bc14cd41f8dca51544850de0d7e2130a7809e1de0364920752089d31f6021b1014d072c38ded161c8ad0d2826927fd43809d5b405960c8841ed05f)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x364c5c639d47d005c87120768b462c80e9f091035903ed1783b8823f0b5cb271c5123735ec2d839d10a42d1d16a461d2011bf11862e6531f63256c532109b53b84dbd39b56c345654c4142451f13d08bf2300a9c229cbbe401100552fce5865ed9fc35b5219128077845f44771284db6 else (if page < 14 then 0xaa8ced36a92360bb4bcb162088e3058f4d301ce4b2a6c9384e70c1b2c28d433510ba52e90dcd58f8f5354885c53a60203100ce720978c77488918e46443b70f01a5004a00e5266c80d123c47247c8eb6517d044414013d26aca5c1240b333b98b3408207d102b86020d98121295467d else 0x304cc0d2bf0bbd50800b45d24d1140c416e554074227bc7545c381fb28ecd2c5704088395ce20305403d3d388a924a4ffb3c64ff53d0973e5a1078e54dcb943b5c9bd205c83d50286fd5e48fae18b916634accff5ee8384504922c693823c20d4d701f1d4cf5d95a515144c73545041e)) else (if page < 16 then 0x285116f53305e020a58d51369dde13444a3125ce9b0aac3bb0f5040e1a2c68e1758724099c6bf2cd4c1d3730f583b7d46533bc17509b04ab3a8817b40602430bcc3c7290cc4628c095356d8c4b07d42871c8c6a5176013c36f02db138ca2a25459420b68ea3458862a3da150367ed4ba else (if page < 17 then 0x65f4033019817962b13ad54840741615bc83481461626cd1d71ecd04651d45361a17a264fcd095efd8bd6d154dc7359cdf73a197e438ddea25589a228a4cc36501885269cd665404c1f51652413841aeb63b18d4113440b74f1845660d20d405cdc812f94641501d0300948821bec51b else 0x34b84940a709303d2c5772c054d83afc0a0137493402cc5ae5e4545256314e45e6059152c4d0c1b943814be491c000009d137c87e462d19312ecc8b076422c42b8ea43c1026845a0d681a4058627053c8320cc6a1b71c7d50c444b393d48e773053950c8e073441dcb3c682f736a41af))) else (if page < 21 then (if page < 19 then 0x64b850833859770fb179d3418cba1c9d9303a9c4500f85130185c0a3020007f3414d0325a14cb047c9351104c1a13cc57d2e582a600202a50c69175538901c4b711854028156532488b40591df00f88204b782062a88b7139ed968509423e13f0ebe26d92fc0524c3b3d8d92c41888a3 else (if page < 20 then 0x3d88336252470f00e0ea0511c7314eb00950ccc9fb007459229346a41b346fe18c872e02985c43428b81116cd12182d06011f0db30b7c47f35fd64e165459c3b70ecf6eedbbd4ae57384998c4e27ac638480022d024c284317d94331d520314b0dfa3064b9c06a470361ed8a560f46e4 else 0x1c64c263b40c32115c68c047812319e844a04c03820a003cd199499f1b485ed173c6a718bc6255b1029e1abc9ad267469c1b502de1cc84c43e3080e4eac61e06c81762c545c040559923ee53336798772596d43d17a16651d28b0719f05e91ca807826c404e12684a442505b0456c5e3)) else (if page < 22 then 0x20e13dc26b8a5a2dc8f943e414633e3cf963d94f5b39cd04a3dbcc3f2c5c98f255c6dd55341242cc89b02c4043c0ab86443a145eb16846331dd829810d8990083d6594c5cd010f4071554b95c4223d9eb67b4c92691196f6b9da481a884044c60e760178b2631049cb313cc351d1c745 else (if page < 23 then 0x7155a831844a3d0ecc67f20e882e188002e213861f655592927b05e4210c6ec209821d25b4e8408505dd0cc45a211b4b2c032c0ca3aa8042736c32f3b581660f483bc4cc83e84230eb8678c73916957371cf09aa26bd212412c5cc26b0a4f26c96723c7107454c07461d41507118d4d2 else 0x77b4d1340c8d15345142323cd5e93f34ff134a55c6)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x170dd7c4860bfb75f0f3325e5c6f31c1d7c75f1d7c75f1d7c75f059b75f1d7c75f1d7c75f1d7c222409019b4c71390cb7875f087a3cc4c0d25e1d7c26b850575f0001266468d307cc0e1c88b4f33a84f1140059a6dfcce8147c69530950151b406a61484528309052216599a6040101a else (if page < 2 then 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c1091d7c75f1d7c75f098175f1d7c75f1b6575f1d7c1815d7c75f18d157a1d7c75f1d7c75f076575f173375f18e42fb9d7c75f073575f1d7c330dd7c75f065575f1d7c75f057313c1d7c037c5bc else 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f157875f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c)) else (if page < 4 then 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c33a5d7c75f1d7c19a5d7c else (if page < 5 then 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c1855d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c else 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c))) else (if page < 9 then (if page < 7 then 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c1a71d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c else (if page < 8 then 0x75f1d7c75f1d7c75f1d7c75f1d7c33c5d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c33b1d7c75f1d7c75f1d7c75f059775f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c else 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f0e7075f1d7c75f1d7c75f1d7c75f060475f1d7c75f1d7c75f1d7c75f1d7c75f1d7c1261d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c)) else (if page < 10 then 0x1a4dd7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f19a475f1d7c75f1d7c75f1d7c33add7c75f1d7c75f050475f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f0e9375f1d7c75f1d7c75f1d7c75f0cde75f1d7c75f1d7c75f1d7c75f1d7c14f1d7c75f1d7c else (if page < 11 then 0x75f1d7c75f1d7c75f1d7c1265d7c75f1d7c55e5d7c75f1d7c75f070675f1d7c75f1d7c75f0c0f75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c10add7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c else 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c18a9d7c75f1d7c75f1d7c)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c else (if page < 14 then 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c else 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c)) else (if page < 16 then 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c else (if page < 17 then 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c else 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c))) else (if page < 21 then (if page < 19 then 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c else (if page < 20 then 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c else 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c)) else (if page < 22 then 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c else (if page < 23 then 0x75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c else 0x1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c75f1d7c)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x4bc23b2f08ccbc2232d094cb423f2d08ecb4233ac07602f015f602f015802fb01780b40572908fca423b2908cca42239c06e02f013ee02f013801f701780a404f84042019008e101080740238404201f008c201f00c8046100f80740231f08ec7c2331f088df00f806c01f7c04201f00bc201f00b803ef808403e01b8403e01b007c742237404201d00ddb01d807c037d807c03600bb603b00e806fb00e806c017d807c03a01b8c8446c8084032015dc03e017003ee01f00c805e8808402200fa201100780361008803c01b3c05e01f007cf017804401f3c03e011007de01f008803ef008803c00f7804401e00b8403a011006cd00e804401b6807402200db402200d002f402200d002da01d006802ed008803401724052019004c9014804401324032011004d201900880269008802400b48044012007c8044012007,0x9e309cd09b709a1098b0975095f0949091b08ee08c108ab0895087f0869083b080e07e107b307850757072a06fd06e706d106bb068d065f0632060405d705c1059305650538050a04dd04b0049a046c043f041203e403b60389035b032d02ff02d202a50278024b021d01f001c30197016a013d010f00e100b300860059002c0000) else (if page < 2 then (0x5c425f71096dc42537108fdc423371088f1037813c05ffc0e206f017f1037819c05fc40de06b017fd03881b405bf40e206d026fd03881b40cbe40d2049014f10348124053e40e2069014f903881a4093c40d2065024f903881a40cbe40d2067014d8425f6108fd84233840b2051010e102e8144043840ba059010ff030817c03f840be05700fe102f816c03ff40ba05500efd030817403bf40c205d02ae102e816c03be40b204900cf90308164033840b204900cf90308164093e40b205500ce102c815c033c40c2051008f10288124023c40c2051024f10288134023c40a204f008f1030814409fc40a204f024ef028813c08fbc0a204f025d24253640a2049022cec25f3b08fdd81ec07601bbb03d80ec0577603b015806e6e12f9b847edc0ee03700bdb81dc06e027b701b809c02f6e07701f80de5e12d9784a65e11f,0x9ef09d909c309ad09970981096b093d090f08e108b308850857082907fb07cd079f07710743071506e706d106bb06a506770649061b05ed05bf059105630535050704d904ab047d044f042103f303c503970369033b030d02df02b1028302550227021101e301cd01b701880159012a011400fe00cf00a000710042002c00160000) else (0x1a20cf0668327b81bc0d0067832818c04eed06e833418bda0dd06883373c19a0cb045eb833c1920c7cd064831410bca0cd06483175419a0c9062c041820b1050dd82ac13603bf705b825c06f010788304163e20c10588247c41820b1054e082c4152091f106082c415b820b105682a7041620af048e082c415e0a9c105882bc15b620ad0528236ec15a0ab045f08304142091e10608284133c20c105082770414209d04cdd827413608bd705b826412f820b10508246b413a08d042e6827411a08bc90548264113020790388186040fa071030c081f40f20618103e81e40e30207f0388186040fe079038dfc25f7f096dfc2537f08fdfc2337d0b8df42c37d09ddf425f7d096df42537d08fdf423b7d08cdf4223f40f606d02efd03d816c077f40f606b01dff03e81ec077e40ee06902cc081e40ee069f207702b80dfc81dc0ce037fe07903b80dee2161,0xa510a2209cc099d096e093f091008e108b208830853082407f507c5079607670738070906da06ab067c064d061e05ef05c0059105620533050404d504a604770448041903ea03bb038c035d032e02ff02e902d302bd02a70291027b0265024f02390223020d01f701e101cb01b501870159012b00fd00cf00a00072004400160000))) else (if page < 4 then (0x7c027012007800e0043c013809003800700215809c04800b0038010a804e024005001c0084f027012001e00e0043f813009003f0060021f809804801f0030010f804c02400f00180084c02400e601800857026012002e00c0042b013009001600600215009804800a003001098048008c0300109e04c024003c0180084e026012001c00c0042b012002c0098042a012002800980427812001e009804202081fb03dfc81e7dc0efea075f1038f781bfb40dbd2069e7033f28197840c3be05fdd02eed816f640b3a2051c9024d880c6bc05f5a02da9014d080867403b320199700bca8056440231a00d8b005c480261400b0107c83841830107f8384183fe0fb06d82ee020f907a8367b41d60cd056ff837c1ae0cfff070837c19fc20dd0668277e41b20c904cf08364192099f90708364193b20d50648267841a20cf064f0834419e0cd,0xa1709ce0985093c08f308aa0861081807cf0793074a070106b8067c063305ea05ae057205360520050b04f604e104cc04b704a2048d04780463044e04390424040f03fa03e503d003bb03a60391037c03670352033d0328031302fe02e902d402bf02aa029502650235020601d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x3f813c09803f0078031f809e04c01f003c018f804f02600f001e00c78027813007000f00638013c09803000780319009e04c012003c018ae04f026005c01e00c56027813002c00f0062a013c0980140078031f809c04c01f0038018f804e02600f001c00c78027013007000e0062b013809801600700315009c04c00a0038018e00560180058013ac05400b0050013f804f01e003c013ac04e00b0038013a804e00a0038013ac04c00b0030013a804c00a0030013f804801e00e6010f807002400f00600087c03381200780270043e019809003c0130021f80c804801f0090010f806402400f00480087f02b812007e0170043f015c09003e00b8021f00ae04801e005c010ae04801cc05c010f005702400e002e0087002b812006001700433815c09002700b8021fc0ac04801f8058010fc05602400f802c0087c02b01200780160043c015809003800b0021c00ac0480180058010fe05402400fc0280087e02a012007c0140043e015009003c00a00215009003980a0021e00a804801c0050010e005402400c00280086402a01200480140042b815009001700a0021580a804800b0050010fe04801f8046010ac04800b0046010a804800a0046010fe04f02400fc01e0087e027812007c00f0043e013c09003c0078021e009e04801c003c010e004f02400c001e00866027812004c00f00432013c09002400780215c09e04800b803c010ac04f024005801e00854027812002800f00427812002300f0043f813809003f0070021f809c04801f0038010,0x118a114110f810af1066101d0fd40f8b0f420ef90eb00e670e1e0dd50d8c0d500d140cd80c9c0c600c240be80bac0b630b1a0ad10a880a3f09f609ad0964092808df0896084d080407bb0772072906e00697064e060505c90580053704ee04a5045c042003e403a8035f031602cd0284023b01f201a90160011700ce009200490000) else (0x1f80ac04f01f005801ef805602780f002c00f5602780e602c00f7802b013c070016007b8015809e03000b003d900ac04f012005801efe05402780fc02800f7e02a013c07c014007be015009e03c00a003d5009e03980a003de00a804f01c005001ee005402780c002800f6702a013c04e014007b2015009e02400a003d5c0a804f00b805001ef804f01e004601eae04f00b804601eac04f00b004601ea804f00a004601efe05702700fc02e00e7e02b813807c0170073e015c09c03c00b8039e00ae04e01c005c01ce005702700c002e00e7e02b013807c0160073e015809c03c00b0039e00ac04e01c005801ce005602700c002c00e6702b013804e0160072b815809c01700b0039fc0a804e01f805001cfc05402700f802800e7c02a01380780140072a01380730140073c015009c03800a00395c0a804e00b805001cac054027005802800e54027005002300e7f027813807e00f0073f013c09c03e0078039f009e04e01e003c01cf004f02700e001e00e57027813802e00f0072b013c09c01600780395009e04e00a003c01cfe05702600fc02e00c7e02b813007c0170063e015c09803c00b8031e00ae04c01c005c018e005702600c002e00c6402b81300480170063f815809803f00b0031f00ac04c01e0058018f005602600e002c00c7002b01300600160063f815009803f00a0031f80a804c01f0050018f805402600f002800c5402600e602800c6702a013004e0140062b815009801700a0031580a804c00b0050018ac04c00b0046018a804c00a0046018,0x11b11168111f10e3109a105110080fbf0f760f2d0ef10ea80e5f0e160dcd0d840d480d0c0cd00c940c4b0c020bb90b700b270ade0a950a4c0a0309ba0971092808df0896085a081107c8077f074306fa06b10668061f05d6058d054404fb04b20469042003d7038e034502fc02b3026a022101d8018f0153010a00c10078003c0000)))) else (if page < 9 then (if page < 7 then (0x450068016a00d002f6a3abec2357ff03e015c07e03c00bbf01c00ae03e018005df00e005701e00c002ef007002b80e00600177c033815c07802700bbc01980ae038013005dfc0c805701f809002efc06402b80f80480177c032015c07802400bbc01900ae038012005dfc0e005601f80c002cfc07002b00f80600167c038015807803000b3c01c00ac0380180059c00cc056018009802cfc06402b00f80480167c032015807802400b3f815c0ac03f00b8059c00ae056018005c02cfe07c02a00fc0780147c038015007803000a3f01980a803e0130051f00cc05401e0098028fc06402a00f80480147c032015007802400a3801900a80300120051fc0ae05401f805c028fc05702a00f802e0147c02b815007801700a2b815007301700a3c015c0a803800b8051c00ae054018005c028ce05702a009c02e0147f02b015007e01600a3f01580a803e00b0051f00ac05401e0058028ac05401cc058028f005602a00e002c0147002b015006001600a3f015807c016008ff813c07e039807bf81c009e03f018003df80e004f01f00c001ef807002780f006000f78038013c070030007be019c09e03c013803df80cc04f01f009801ef806602780f004c00f7e032013c07c024007be019009e03c012003dc00c804f018009001efe05702780fc02e00f7e02b813c07c017007be015c09e03c00b803d5c09e03980b803de00ae04f01c005c01ee005702780c002e00f6602b813c04c017007b2015c09e02400b803dfc0ac04f01f805801e,0x114b112a110b10f310db1092104910000fb70f6e0f250edc0e930e4a0e010db80d6f0d260cdd0c940c4b0c020bb90b700b270ade0a950a4c0a0309ba0971092808df0896085a081107c8077f073606ed06a40668061f05d6059a055e051504cc0483043a03f103a8035f031602cd0284023b01f201a9016d012400db009200490000) else (if page < 8 then (0x17e0ba3698affda41fc0fc03f01f27407a01f00f007602a00d47809e03e010007c0340168f01780b603e01d808003e016c1008803c01200580830413c078038018003d0106082780fc078030007a3c05e01f008003e01a00b58010006102f01700a002080830415c07c03c018005d0106082b80fc07c03000ba5c06e01f00c005e02a0136082c413c07001600a003d820b104f026005802800f0062f007903b01d00e205801c5c010007103601a00a0030e106f03701b00d0060fc83d41cbea0dd06aec835412bba0d906aed835f5c1ab820bd05de082e416fe80bc05c02c8148094e505682967412a0859904a8216741320958b042c38217e81d40abf40ea065f207502af903a8197e81e40ebec0e7bc0ce047da065012df02d806ee815402b640aa015ba05902adb02af202900cf901c80df901b8067901b80a7a8057a8096500ae50168096d0128017280a404b4809400b680a404b2808ea807402bd00a80172015002f4032015,0xb410b290b110ad20a7b0a2409c00984092d08d6087f082807d1077a072306cd066a061305bc05730551052f050d04eb04d604c1049f047d0434041203f003ce03ac0397038203610340031f02fe02dd02c902a80287026602450224020301ef01cf01ae018e016e015a01460133011200f200d100b10091007e005d003e001f0000) else (0x74037681c40de064017d54017807c01e004f8056027812007800f007401bc4059de010007d03c81d80d00389700f806e03001780a805200ee806ed03501980c9c08d6369813801cb4c09800c5a804e0260038018aa800a00300123806102a80ec03e01de2030417fc80d406603201680a8037011007c02fd58e06071037819005f7c04001f40e806c02e00f2fc08003f81e80e206701f00de6c06f03380f8070037019005b8813608f015c070026010007c035e80d803e01d80c005a02a012006a5807103280ec05e02dc104e826813208ceac70307201e40e206a034eec357de00fa07903881240330007d03d01d00e206e03601a0078030a501a80b404e026012f901a80cc06402d01580a80220097203501980c8022009002800c004a581c80d4066032008b901680ac05401100480140060024ec0e803c01c00c80480149681d007803801900900292903a00f007003201200523a07401e00e006402400a6362fc82b805d7e8ba20ac0165fa2e882a0051c08dda0e00306b0343833809d6a0afe09c00e5a82bf8260031c58dda0e40326b03438330099d00e2e0ea03568832e8320091da41fc0f803f01e3b483f01f007c03c76b07c01e3880bae200eb880b6e200dbb583f80fddac1f807ce286edd60689d5c687d1065fd0c65dcbc637c6c5fbbf45d3,0xf2b0edf0ea00e3d0e270dd00d6c0d2d0d150cf00ccb0c8c0c5a0c100bed0b710b250ace0a6a0a060995092608dc08a00847082f07e50768071e06af064005f60587053004d90482042b03f903c703950363033102ff02cd029b02690237020501c601870162014c01360120010a00e500c000a80090007800600048003000180000))) else (if page < 10 then (0x94811804c016007002000f29022009002800c00400165a07403601a00ca0440124a40e806c03401940880248f812805401a0070030017b00c1050026412c088bc02000f207303400e39419a0bc05682a81197803e81e40c2049014cb007602f01680a4019a809c04c0254109f80f807a83901a97804001e40ec07103280e23807d030811404001d002dc010007103601a009e030b002000c205c02b81400417c04001f40e805b01d80765807103600ec05e02d0125200d00500248118088008be02000fa07a03a01b00797c04001f40f407402e00f25c06e01f00c005e02600758010006102f01600a0020b002000c205e02e01600416004001840b805802800825006801c00c00520260124b00d803c01800b40540249400e006002901300900117804001e40e806802c00e2e008003881b80d80680185c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c03e01800bc0540260074b80dc03e01800bc05400e88014006002000880380191c01e008003a01a00a00323805c01e008003a0140064400a003001000440180088003841bc0dc06c034230058010006402c008dc05e028013a0940465e028013a09a04a0232020fe07e03e01e00e0c40520250118088042f802c415c0ac0540243701a00cd0650310119f20f607a03a01b00b8be02000fa07a0360173fc1f40f6077037817d2803400c00520260045e010007903b01a00b1f80e006e83681a80cc9601b006002d0150033601700a004c8250111900a804c0240112086ec05e02b41540a404655400f804401e0048003e81e80aa03b010007c03bd58e0607d036819805bd00e077804001e40e807103380de000fa07403580ec06002d0125e0100079038819c0b0037,0x140813b1135a130312ac1255120c11c21179112f10e510a9106d10160fbf0f680f110eba0e630e0c0db50d5e0d070cb00c590c020bab0b540afd0aa60a4f09f809a1094a08f3089c084507ee0797074006f606ac0663061a05d00587053e04f504ac0462041903cf0385033c02f202a90260021701d801750129011100ba00570000) else (if page < 11 then (0x55400c8044014009f907383601a00cf0648312e008003e81c40dc04d0180047341920a404e826410b0007c83941b00c905c76a35781f40e206d03372030017c0b405602a013803c012aa804d008803400dd00dda023e7c6edbb056828013a094045f6a35781a80cc064aa802f008803c009c404001fc0fa06b02f00c005e026d5e0e003001680ac05488013c092030010006402200eed46af011f02357804f811abc0e7da8e0728033812406e03001480465006802480c0052026008f6a35781c80d406603258010006102f015c092020008eb102d01580a9c08d5e07903081680b3c407f83c418209d04cd8010007d03081540a00490104001f40c205b02800f807602000f805a3c06102d80f807602000f805b811abc0f205a02c8066f808003f81f40d805c01dca00e206501c00c0052008e204780b602f00f806402374c15802cba60a80145fb05700bb2f8320091a2419c04ed120cc0265f805600b36d83800c15fc13809800e0062e882b015002c0145fa05602a0058028e046af08c01840b40370100064011c401800bc05202000f8064017c08d5e05a02b0153811b0c1aa05a02b702357835c0b4054e203641aa0c105247007802000e806803200c9701fc0d603e01800bc05400eff07d03d81dc0e106082fa5006802480e0060029002df010007d03601840aa03c8e01f40aa03b010007c03b280340194070030014809a5007103280e00600290134600b0037010007c032008bc01fc0f207102480dc0332c01e00c005a02a00880163803c0100074034011002de010007903b01d0092038,0x121b11dc1186112210d9108f10430fd40f950f700f580f0f0ed00e910e200dd40d700d4b0d260d010ce90c920c3b0bef0b8b0b590b0d0ac30a5f09e2097e093208db0884082d080807e307be07990774074f072a070506c60687064805d50571053204f304b40477042003bc0366030f02b80261020a01b3015c010500ae00570000) else (0x7a01f00f007603001780a804c01a0077a01f00ec06002d015008003a01a0064001f40f407403081700b005001e0082f012804001e40ec06801800a40117809402dc10007903280dc060029fc079039017c0b405902700640250007d03a016c07c03b0150076fc08003f81f40ec06e01f00ee5c03e01d80c005e026008802ec007d03881840b005001000763c05e01f00ec04001f00e803a000fa07402d80ec04001d00a4b80e206b01f00ec06002f0074001e40e206e03280ec05e02d9701b806e03001780a403e00e88013c092030014808002200e8e01840b603b01000740297804001f40f206701b80a65003801800a404c011002df010007d03a01ac07602dbc02000fa07902b80dc0337804001fc0f207403400df7014007c03001780980400110070023880f9048d540e200c005e02d00f8074033c08d5e1c40bf02000fe06e02f015007dc404001fc0e206701780a4049c404001fc0dc05e01800bc05401f00774037681fc0de064017f100fe06701c00c005e02a00b47007602d010007403200bd620f00385c0100071037019c0c20490184b80e206b01f00ec06002f0136b103501980c92e03881b807c03701780a401db80d803e01800bc05a02a0130032000e206e03601a006e02f01480938808003f81e80e206701f00a402dc404001f40ca030016806eaa00a403200a004f57358cb00fa07101d80bc05a024eac7030be02000fa0710330170077d58e0607d03881b40cd0007d03601840aa05001e00800330006102f015c0a0037010006402955022005001800bc04001d0088023e01800bc054026010007c0340160077100fe07d0107100fa05501c009004001f00ee362e882b8150037013d7e0480043801820a8050818005001e00c7401e00e006403001680a80480140064001fc0f407103380f806e03001480238808003f81e80dc05701300675883800c15500520110050027e41ca0cd06482b7341920ad04c8217811abc0fe05f02a007ee008003e81c40ca05002480c3f81f40e20650280124076030,0x173b16bf164315c6155514e41475141213ae134a12e61282121f11bb115810f4109010390fe20f8b0f340edd0e860e0a0de70d810d010c9d0c1f0bd30b6f0b180af30a8f0a2b09f90995092608b6084507ee07af0797074006cd0681061105a1052e04b30483041f03d303ae034b02cf025201ee01c9018a014e011200c600620000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x1c404001fc0e206b01780b40495500fa07102680c003a019008f4037687100fa07101780b40530006102b814006e01f00c8052aa04a006002901300640140069701b809e03e01b80bc052011aa811802c00dc0400190050022f811c04001f40b603b0100076000fa06c02a80ec04001f00edd81fc0f207101d80dc05e029e205f40d003001480800320089780c005a02a010007403400ce406a03301900580280128013a01b00b7054828013208801bcbc10007d03d01b006002d0154bc0b0030014809804001900447007801f00e805002200be204780fe057010007c03b28038812406e02f0148046f807f03e81d00e206b01e4a00d003701800bc0520248e00ec04001d00a0044017c403e81e40e202f01680a6e007d03881b80d005001847c10007d02d80ec04001dbc02000fe07903a016006f7803c81d00e206102480e2f808003e81b00c205b01dc001c40dc04901480980237803e81e40e205802480e2f808003e81b00aa01dbe01f40f407103081378419a0c10568274129b00c905b8280132087e046af030817c0a801f8c01840aa03700f80665807d03280c005a02a9401e40ca030014809a5006801b80bc05a029b7054828013a099043de00fe07d03c812406fcfc1fc0f003f01c2e9027012001c0085d204f024003c010ba4098048006002155413c09800f0062e9027813001e00c5d204f027003c01cba409c04c007003169c15009e014007aaa83f015c07c01755507f02b80fc02ee7e0fc07801f00e15541fc0a803f00a3880f90708304133c4080038418209de0602380030417609101ddd82000fa07403881b80d806801f00ec06002f0075e010007903a01a00c005a02a012007001800975638185f02f007d03c81d80e203b01c4001c40dc06c02800f806002f013003a000fa07403881ac07c03b01800bc01d0007d03d01c40ca03c01c00c0052026,0x15651501149b143513d2136c130812a2123e11db1178111410b0104e0feb0f870f230ecc0e750e1e0dc70d700d190cc20c6b0c140bbd0b660b0f0ab90a620a1809ce0985093c08f008a6085c081207c8077f073506f606b70678063905fa05bb057c053d04fe04bf04800441040203c5038803700333028f01f7017700fa007d0000) else (if page < 14 then (0x2aa044407c03c01b80bc05a02a008802ac008003081780aa0500105c01000710328140060025eac7030be02000fa07a03a01c40cc03c8f00ec05e02000f805801755415809e016007ae802400217481820a100f00700315541fc09e03f007aaa83f015807c01655507002780c001eaaa0e0054018005155413c09c00f0072e80260031da8b4e05a02b0152e8027803d74013801cba05a70115d22d4808ad4827804401eba45a704f008803d7e02500a804c02400f2071018009bc01620ae052824010b0007d03d019407603001780b75887101fc0f807801f6aa071025e03001680740320119701fc0d603b01b80c005e029bc03e01c008003e01900b005001c008bc05c01f00ec04001f00e805001d2c03e81ac05e02d014fd03881b80d005001800a404c008e046af02f815009e01fbe02000fa06502e01140797804001f40f206802b80e2f008003e81e40d005801c4400e2050014807c0320110074400e205001480800320110077101fe0e10608283c01c00c005a02a010006402c011002d540e2047805e02b010007c0091803c815406e02000f8066dc10007903280f006e03201800a4029c40ca04f01f00ec05e02d0074b807c03b01800bc05a0260077403811abc2fc08003f81b80c805e02a00f8077da8d5e17004001f40e206e02800c0053da8d5e07f03881bc0c9abc1fc071037819005fc541fc0fc03e01c40de02fe806c03401940780380190080032016002f02357955038806101800bc05201f00cdb82000fe06b01e00ec06e030017806a000fa071037014007c03b01780b401dc08d5e5540e204a40c202f00f8076000fe071033817806e03001780ab811abcaa81c4097818405e01f00ed001b80c005e01f00c8050022008e046af08c01840b403700f806402955025c03e01b80bc0540290088013811abc23006102d00dc052019008d8417608003e818407602000e8033801800a404c02000e804401c0058003e81e80e806c01f00ec05401a88013c092030014808003e011,0x16e21662160b15b4153414dd149e1479142d13ee13af1370133112f212cd128e12691244121f11fa11c81189111610cd106a101e0fb80f540ed80e690e1f0db00d640d0d0cb60c5f0bfb0b970b5a0adf0a790a2209a5094308df084507c50779072d06d4064b05cb054e04d1045e03ee037b030c0299022601b3014200d400640000) else (0x1d041f009e03c007aaa83c013c07000f55507802700e001caaa0a804f00a003dabc1c0073030756381955025c06e03200f805e02900880130417609d04c8230117dac3880fe07e00838803f017dd0016809402400a0037403601a00cf06482a4114084b802000e206c034018405e011e205e023008003c81a00c202000cdc010007103601a00c2030008f4036019e0cd06483101114007c03701780a805202000880380116104001f40f4061010007403574013c0980480087701760b7054828013a0990427802b812007000f803c0095541f80a803e00a2aa82b815002e01455507e02780f801eafc03700c805c014004aaa0fe05601f80597401820a100e0062e915541e009803800631b15541e00ae03800baaa82b815802e01655507002b80c002eaaa0e00560180059ca0cd06482e015209d0456682b411a086afc5550094502181096004001840bc0580280077a01bb40e206a03480a78811e030816c03e019ba409e04e026003c0158003e81d00c205b01f00ec04001f00b6af07001a80cc0640304b80dc03e01780a804c011db05e028013a09404676a35781c80e206d03300b7811abcaa811e08e018407c03b00f80740237803e81e40ec06102c00dee9027813809804800875887100fa0780300083f01e00e406e034019a0c40560232000fa07403881ac0760300168033801980ac03e81c40da060be02000fa0710328170079c407f03f01f00e006082823007902480dc04001f00c8023811abc23c06102a00f807601f00e805a000e206e034014007003001480980493c09203e01b808003e01a00c80538183c00e1c406d82f814009d04a022f880f106082838181c80d406603271007e01fe7e10107083040fc07c8f017806e02f010007c03200e,0x140d13ce138f1350131112df1252120911ca11a7115b10f8109410230fbf0f690eed0e890e4a0de70d910d520d130cd40c880c490c0a0bbe0b720b330af40ab50a5f0a300a0b09e90992094608fc08b0083307e70790074706ee0661060a05be057205020492043c03e5038e032a02aa022d01be01990142011200d300b000640000))) else (if page < 16 then (0x2f008003f81e40aa03700ceb10bc03e010007403881a80c8037ed46af07801c3819740aaa1c403e81e40c203e00f80640230006102f01540a0038010006402dca0c505e02e0164094ba409c04c024002a010ed4741357da82aa8240024010ed46af04001fc0e206402f0140076030017803bab1c0c25c07103200ec06e030017803b8817e09702000fe06e02f00c005e029aa811801800a404c02000c805802800adc05001f00dc05e029010006402200edc05001f00ec05e02d010007402200e8c82ec0dc03b01800bc04001f00b003aaa07102c205001800bc04001f008f1025c11e03b80c005e02000f80465011801b80c005202600f806402355023e06e01f00f005e02d0150047b51abc25007103500e005e02900455408802100a004901780b4040011e046af2aa07102fe061017807c03bc40bf04780fe07102f009c04001fe2047c10007f037017806002f013740376871010007f03e80c005e02d8003c81c40ca05001e00c005a02ad621c40be05e00fa0790388192c007903881840b60580280082aa04b00d803b01800b4018006b082000f205802480c0052008aa81c409702140dc030017803b8808003f81c40d605e01780a6aa047007601d00d0064022006e205f825c08003f819c06002fe204740d00300148080032008e201b806002f010007c03200bd006102480c0052019008803b8808003f813c05e02000f806b8813603c815c07002600fde010007903b01d00c2019e201f40f205500f8074033c406a830413a09a04c82125c07102780dc05e02900ff1003e01d00c804401c008aa81c408f007c032011004dc00f20710360184052011e204b80d602f014807c023c403b00bc05201f00c80470014809804001900b0016000f207603280c0052026e2047803e019008802f841820a100f0060021abc1c007902d01640331c02e00ec03e01d00cf101b80d806082741331c01d8074032011005f1025c07103580bc0537803e81e40c205701bf1005e02d00f8074023c403f81f40e202f016f3f07f03e00fc078e203e41c20c104ef3f07c03c00f0070,0x17ce1777170416d2164515d5158c1540151b14dc144213c2134412c4124811cc114e10db106a0ff90f860f130ea00e2d0dbc0d4b0cd80c680c020b9e0b380ad40a6e0a0a09a4094008dc0878081607b2075b070406ad065605ff05a8054f04f804a1044a03f603a00356030d02c10277022d01e30199014f010500bb007c003f0000) else (if page < 17 then (0x3880ff0708304133ac4afc12803781a80c80300148044014004afc1c408f00bc05602000f8038009550388110038818404001d008803800dc40788304123ac438817c0bc01f40f206102a7102000f906081f7a01bb4aa812e037019007c03b01800bc01c004d625d22aa82400210007f83901a80cf06082dee80710120061010df907f02b80e206f0327101820ad048dd204f0270120061010f101fe0f9060f6b0e204041820780107101c209d04cf032e815540d40660326b03341760a004e8247701ac0bb0500274119c407c833418209d04cf101fc0f903e8083b01cc0dc067833419208cf906d035016e0a004c8253b41cc0cd056f570397f837c1a80cfff077839019fb40d606a7102000e1060826788033ed073fd621c404001f40f201f00e806757871023e0e004001f40f206c030008003e019ed45a703081680b20198003e81d00d806102f01700b003c0107101ea0d50608274133c40608284123c403c81840aa02400f8067880ff06082bc047dac3880c103f01e38808003f816c05402000feb10e201ec0e006603271007b7e8ba20c105880b0051c406082bc153b00c104e826412df20e505e02e01640ad04a6b108f015009e03b01b808003e00e8f00f807602000f807402c00ed621c407f03f01f00f0e20274132091da06c8324133c0c0fa07b0330190077d00dda1c409701e40ee06e03200c005fc409701b806002f016809ae8155038811802c00e005e02000c805801fac438812f03e81e40e2064e203c015807803800b00210007c83d81d00d8ba411804f027013003801b808804001e005002000974013c09801b805e5007103280e0052026008f101f809e03e01e003c010,0x13461309127c12091189115910f310b6101c0fdd0f860f470efb0ecb0e7f0e4f0e030dd30d870d3e0cf50cab0c6e0c180bc20b930b7b0b4c0b1d0afb0abe0aa80a900a2a0990094408c7087d084d07f607b9077a072306d706c106750645060905b3054004dc04900460043103e50365030e0281022801d1019400ed00ae00570000) else (0x5d00e20384120021dda17e09703f81f80bb05b82000f807101f00ec06e030017803afc02a0130090004dd22bf83e013007800c5fa2aa83e01580780165d22aa83801200600085d22aa83e013807800e76b07e03e0102071bc02000fe07903280dc05355022005002480c005202000f80440097481b80c1048023003801800876a3579748aaa09800c76a357974025c06f033019007c03701780a4022004ba011804e026007002900b0047f01c00d406603041780a004e8250119abcba057e2aa81a80cc064d806402dc1500a004c8250120084eac6af039fc83501780b7050027413208ce200b4026011e061c406081e00e4070ed61c4070830413a020e046ed2e807100420119601b007603001780b4019fe0ce060826009c04ce203fc1f80ce060826009c018e2030416174038812e08f00c005e026010007c022004ba40c105082400380180087102f012804001e40e202900bde010007903401840aa038bc02000f207302c00e2aa071025c12801780a402200fe046af070017c0a801fba0555003c6006e02000f8064028008b801c40d806803081740b2030d5e17809403f01f008003e01a80c803701800a6e882b815806b01d80afb51abc38812e09401c405e02900476b0bc0404182079034016006f550047c409483040ee02f010007c023da8aaa0900087102f011804001e40c20250100067811abc0fa06102e815ac008003081700b005000fdf40fa06b030816c07c03b00ff101820a00380180040011e205e4183bb43880f106082a40c1c409704780f6030017808003e00eba21c406082440e0028d6207903881a80d3ac4ba0555bf01c406080a0021ac438810107803040c17443880c104880b0051dac3881010708304041da8d5e5d02aae362e8830416202e01671027407d03580f803400bc6c5d106082c415002e012ca00d003701800a4022007,0x154b150c143e13ff13b31367131b12cf1290123911b91153110710600ffa0f7d0f240eb40e8f0e2c0dfc0db00d640d180cc10c780c140bf10b640b0b0aa70a500a0609a00954092f08d8087407da078e071b06b5069d063906070596054a04f3048f0438041503c90358030c02cd02a80269021d01d101850153010700b000570000)))) else (if page < 21 then (if page < 19 then (0x19a0c9050027413355413809000e0043e81e80e206102f013404100070833c19a0c104cd54088014009a030014808002200ed506682f013a09a04676b0e203c40f0020d621c40be05e02740fc078838419e08001c00825807d02680c005a02a008f101e80a404e82675885e02500b704001e40d403701800a7811abc38817c0bc047810007d03c818407002000f803b811abc388178097047810007903080e006002f010007c02200ed5e17807f03e010007903a01a80c805801c00dee915fc25c09e04e00f806002f00e0046aa04780bc03b01b808003e0110026af2e903c015c09e04801c00240110078012e9027805e022009004401e004ed61c407081e0041cfc3880fe07e03840fc0780106b10e205e01fe08003000f004001d00cf4135783c00e1e00c004001d00d006402200e002eb12e91554130018e046af08f015009e03e01d808003e01d00776a3579748aaa09e00f55504c0240030010ba455507802400e0010d5e5540e205f02f00fc03c81a80cc064030815003b55022007102480c005e02000e8044015abc2f017009402dc10007903901c40c203801b80c0052011005001800955023c11c01f00ec06e02000f807402200aba0555005f6b0bc03f81f008003a01a006f740aaa073bf02000fe079038816c07c03b01b80bef008003c81d80e2057024de01000790388154092038d6217809702dc10007903881840b405601f00ec07003701800be5807d03880ec05e02d002eaf2e815541e0070ba41c404f024403c01c00c740376871025c07903b81b40c8030017f030be03f010007903601980c803c01dd7e01b807c02e00a0025d00e203840aa015dda0f807803800e0059024ee03400f806002f014809801c008e203040e006101080738817c03e81e40c202900ec001f40e806b01d80c005a029e203941aa0ad04cf4107c03800f0060e204a40aa0380120080032008bf41c4060827005801c0086b10bc02000f207103401840b4037014f0235784600c205f01b807c033b68d0e0dd06d035813a0560267603001680a804001f00e801788061010807f5887102020c103c81c40a002f016f101b60d805c028013a0998003e81d00e206c03401700a003c0185d00e20244038018,0x1955191918da1885183b17c8177f174016a6164f1612159214de1410137612f6128311f61190115110eb106b10390fcb0f8c0eff0eb30e740e280d810d010c190b8c0b670b010adc0a5e0a0709b008e2088b084c07f3077306f306a70668060f05a0055604ff049c045f042003bc036302e3027d021701b60186011300bc003f0000) else (if page < 20 then (0x1d58e0617004001c40cc06402800bc05b55038812e094044005e0290100044019c08d5e1c403e81e40ac02a00f807403355025c12803280ec06e03001780a4023550230029010007c0320140050013ab1c0c25007903881bc06e02f014f403811abc38817c0bc01f40f2061e806ed2aa071025c12c01780b4023c08d5e1c40be05e00fa0790308152aa04780b603b01b807c03201100255408801c40c2029010007c02200cbc04a00f207103080c005202600cd7e0e2047804001f00c803800c004bc03e01b80a403e01a00c8050023e80dc03e01d80c005e02d013006b400f806e02f01500a404801f008fd03a01c40c205802680f00400118003881b009e03e01800bc04c0118003e81d00d804d01d807c03a0118003e81c409e03e01d80bc05a011aa81c408f01fc0c201f0088012aa071025e0300148074032011ed61c4066830413a0990460082f807d03c81c40c203c0168077811abc38811e030815003e00ee045fa0e203040c002c0140086c008003e81c40c205500c8047e81d00e20680308134078030ca03b01b80c005e02d014803be81e40ca03001680a8052026dc05001f00bc05a020008802eb80d003b01b80bc05a0290074a00f207101b80bc052024e202e01520a004e826410b1801b80a403e01900a0046aa07102fe01f00e80500237804001f40f207603880a6f007903b01d00e2061014c001fe0ee06f03501760b78003fc1dc0e406f02ec16fac0cba0a004e8264098048e203741aa0c104e8264115c40bf01fc0f207103580fa7407d02d80f807602a00ff102c208003c8154040019ba05540e2026003e01d008df010007d03c817c0b603b8c00dc04001f00c805001155038801f00e8064022004aa81c400f8074032011004f101c0080038818005e01fe203e41b20c104e82675783800be054027807ef807d03c81840b603bbf41c406080b0050010c6c1c406080b8058028ba01c407f830413a01ed5e0e003e81740ac01de2047803e01d008801eaa071005e02d01480470417c0bb05482801230006082f81780b8048dd82dc13a099048dd00e20384042011,0x17f9177916f9167915f91586151314a0142d13ba134712d4126311f01181111210a310340fc40f540ee40e7e0e180db20d4e0ce80c820c1e0bbc0b5a0af80a960a3309dc0985092e08d5087e082707d00779072006c90672061b05c4056b051404bd0464040b03b4036a031e02d40288023c01f001a4015a010e00c5007b003f0000) else (0x1d58e065540e205f41c807901780a40237e02300a804c02400f206101b808003fac438812907202000fa07903080a75887102f008003e81e40ec061028008003fac438817803e81e40ec06101f008003e00ed621c404001f40f207003080c005e02000f8047e01d808003e01d00b004401c005fa06102800c004001d008803800bc08d5e5d02aa071025c07e03e81e00c203001780a404001f008f0235787102f812d04001f40c2030017808003e00eaa81c403a00e006002f016808003e011002f1010007d03a01b00b803001780b401955038805001800bc052026010007402200e004d5402800f806e03001780a8052026010007402200ed625540e202000fa07903080c005e02900e8047811abc38808003f81840b4050010007c0336004001e40c205e024808002355038807f038814006002f0168080032011e806ed2aa07100bc02f016808003e019008f1010007f038818405e02d00f8047811abcaa816103080f807601f00e8047811abc2c00e004001840a0049010007c03a011c905b828013a099043d540e2014007c03001780b40400190088030015c08d5e1c404001fc0e206102a00bc03e011e046af0e205e0100079038818405201f00cf403811abc38817804001f40f206101f008003e019e046af0b00380100079030813404001f008f023578580100079030817809a020008d001d80c005e02d012008002200be806ed2aa07102fa02f0168046aa00ec06002f016808003e01d007f6a35785c010007903901c40dc05001800b788079038819405e02d00a70235787102fc08003f81b80c2054e046af2aa07102f008003c81c40c203e01800bc04001f00e80478812e01f00c005e02d008801eaa007402200d003702357955038806101f00c005e02d010007c03bc401800bc05a02900e806402397c2e00c804001f40e206101800bffc1bc0db067833417609d04d7030e205f02f00fc072838410007e03c81c405bc407703901bc0d0067833419208e02772838419a0c905682775819741ca0e105682740e2051008ed03501920b704c82175787102f817807e03e01e0070030ca02300b703b80dc06002901000640239a0c9054827410b7004001e40e206c02480c0023da8ba455504e0072aa04a02200710280124070030014808003e011aa81c40940460220071028013c06002901000640232e038813c06e03001780a8023da8d5e55404001fc0dc06402f01500760300178038009d58d621c40bc03e00fa079038819007002f00f8066bf155038805001c00c003a01900a004401c004bf04b81760b704001fc0dc03b01b80c005e00eed46af04001fc0e206402f0140076030017803bab1c0c2e00e403e81e40e206a033013c0615500e803c01d80e006e02400e8068032011e046af0bc02000f207403081680a8037e046af2aa071023c118030807c032011,0x205d1fdd1f5d1eea1e5d1dd01d361cc81c591b8b1ae41a5719d9193f189817fe1771170d168015f3158215021468141f138512f8126b11c4113710b710480fe20f6f0ee20e8b0e180d4a0ce60ca70c0d0ba90b360ad30a3909bb097208ff08b6084307c50789072506e6064c05a50541048d03e6034c02b4021a018d010000800000))) else (if page < 22 then (0x6b10e2047823806100f807402dac41f006102d01678806b030816c05401f00cf100fe07903881ac05a01ae202000fe079038816c05e02a00ef1023e08003e81c40ca030016eb134487102e00ff04001e40e206503000c005bac438812d03e81e40e2064d621c40b803fc19e08003c81c40ca06001800b758871023208003e81c40cc030016f030e205c410007d038819005e02deac70304001f40e206f02e00ec05e02de201e40e206e01780b4053ac438817104001fc0e2064017c001fc0ec07103701ac0d003e01d80c005b5503880ae03a01a007002f01680a805202600feb135787100fa07903080bc05a02000f8076aa071005e02d014808003e019aa81c401c00c005e02d014809804001d00ceb12e8071023c09e04c01f40f20610100047fc1f00e006a02f816e0b205682a014009d04c8240114084e201d0060029013008002200e002eb1357955038808003e81e40c202f00f807758955038808003e81e40e006101800bc03e019fa04d01d80c005a029010007c03bac425e07d02780ec06e02000f807401d55038811101800a40400190056b10e202000fa07903080bc05a02000e80475887101f80f807001f40f206401800b4053ac438808003e81e40c20300148080032011aa81c409701d005e02a01480500231c03e813407601f00e804758974038809e04e026002374813009002480a4013c403f81b80d602f014806801d55038807601c00c005e029010007c033c4017807c03a0190088023880f4056826410babc1c007d03001740ac04ded61c407e03c41020610105540e2022810806801800bc05202000e804401d2803c812406e02f01480475883f01f00e0040ea032416e0ad0500274132084cbc57f05080880380188003841820be05c0277e41c20c105f02ec13bc00cd05f02e015c09c030007e000c105f02f016e0a08003841820be05d8267841820bb05782a6000c105f02f01700a0d003e01c00c005e029011807c023d007c03c01d80e006402400f807403201600770235787102f808003e81b00ac04de806ed0e202000fe07d01780b4053abcaa81c407002000fa07903601800bc02000f806401c004d5e1c404001f40f206102a808003e01dd621c409781f40f205401f00a804c01feac6b10e205e010007d03c81c00c203e01680a8040019d621c40bc01f40f206102a00f805401fe046af0e205f823c08003f815004001fba05540e205fc1c209d01f00e0060011ba05540e204bc1c209d01f00e0060011,0x1c431bdd1b9e1b471af01a7f1a1b19811928188e181b17a8172816d1166b15e1154714ba145413c7133a127c120b117e10e410750ff50f8f0f020e750de80d750d1e0cc50c790c150b950b3e0b010aa80a4f09b5095e091f08bc0870082607dd077a073006e606aa066005f1055b04e8047503b4033402b402000180010000800000) else (if page < 23 then (0x604001ca0e106f03541a00bc05c02c815a0a4b703b80f806e03001780a804001f00d00478807902c815c04c02000f806b88160092037018008003e019008803b8813407603001780b404001f008f6907e03e017608003881b80c205e02c012407c03b01800b404001f00b4001840bc05802800f804001f00d005ae807100e204d01800bc04001f00e804757871025c07203881980c803e01800bc05400e0050013c81c40ce03e01b80c806002f015005b5787101c005002680c005e02000f8074023aa0c90548280133c406482a414009d04cf1025208003c81a00b002000cf100fa07903080c00520240100064023c403c819c07c030014809002dc404001f40f20710360184052024008f0235782000fa07103081780a804d01f00f0076038010007c032016e200bc05a02900f8044011c403e81e40c202000e8067a01bb438808003e81e40c803001680a6aa04a016e068028013406e03001480800320110045540e204a40a003000f806402355038808003e81e40e807101800a404c02000f807402200caa80b704001e40e806801f00dc060029013008003e01d00d0054023d00dda12e032013c07c03001780a404c00ee046af2aa071010007d03c818406002f014809803e01de046af2aa071025e07d03c80e005e026010007c032004e806ed2aa07100f206e03200c005e029013008003e01900275638181f40f207103701980c803c01d80c00535500dc06801f00c005e029013007c03200a0027102000ff072038419f55038804f01800a404001d00c8044019abc1f007103501a405355038805001800a404001d00c80440140080035540880140060029010007402200ee201c409e02f01480800320110077101fe0e406f034019e0c905e023c11604ee205002480dc05e029010004401dd58e0617007202000fa079038814009e030d621c407801fc0fa06e02800c0053ca0cd05e02b415409deac7030b882ec10007d038813c07603701800bc023ac438808003e81c40c205601f007c032016008fc832416e0a004e8264115ac438808003e81e40e206101800bc023550388079038818406002f014807c033ac4aa81c404001f40f207103080f806002f00f8066f808003e81e40e206b01deb10e205f410007f038819005fac438808003e81e403a019008eb10e203f010007d03c81c40c8030014807c033ac438817d0b802000f207101f00c005201ad621c404001f40f207103200f805e01f00cf101f20d50568217ab1c0cbf45d10e203e41c80d806a82b414009904001fc0fa07101f00c00597004001f40f20710268124061ac43880f0040dd02aa07102fa0e104e80f8070030008eb10e2039010007d03c81c409e030008eb12e8071013c09c04c02000fa079ba01c408f027813809801f008001dac438817104001f40f2071,0x1fe71fdf1f541eca1e661dea1d7b1c931c161b961ae21a6619d9199d195318ef1871180d178f16b4165d1606158614df147913b812dd1250119c10e810270f8d0ef30ea90e290ddd0d430cd00c5f0bd40b650ad80a650a1c097508db08850805078506de0687062105bb05210494040703ca02d50271023f01bf013f00cc00590000) else (0xe7e6362fd174838810107f03f01c20c1056827813a09004001e00e204901f00bc043abcc6c1c407e039015a09e03c81c40c004901780877687101f80e407002b413c08003c81c40c0049017eaf31b07101f80e4056827813804901780875798d83880fc07082b413c09c03c01c409202f010f101fe0ad05002780f0060d5e6360e203f01c80e0056827813808003c81c40c002f00c6b135787101f80e406402b413c084bc05c01900ae05402400f207403881b00c20380176b10e203fc1c80ad04f02700fa07903000bb5887101900ad04f02100fa021e203e41900ad0500274132084,0x7180609056204bb042e03870330026f01fc015700ca00640000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1484 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7661 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000000000000000000040000000000000040000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000025000000200000002000020006001000101020000000002004000800200000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7662 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7662 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7662 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7662 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7662 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7662 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7662 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7662 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7662 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7662 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7662 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7662 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7662 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7662 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7662 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7662 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7662 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7662 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7662 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7662 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7662 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7662 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7662 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 12, refAt (1472+i.val)<7662 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1484) : refAt i<7662 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
        · have h := seedPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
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
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7662, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1484) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7662, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1484
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41101c2c107c070b055901c2c121c070b086301c2c1a7c070b03fb01c2c04d4070b056101c2c1d5c070b02f101c2c0b04070b07df052a4004e16fe001380568004e0ede001382018004e0802001384658004e02ba001380d98004e08320013820a8004e0276001382ce8004e105e001382ac8004e0abe001382ae8004e090e0013800980e16104e0385844480e16070a049985bf8126610c6085481c2c0714070b02ef01c2c0afc070b0a57052a4004e015a001385988004e0cb6001380058004e0042001384ae8004e00d2001383108004e071a001381c28004e002604998272813f2090f0b7f0243c100c090f04010243c157c090f06db0243c1564090f055d0243c1fc4090f076f0243c219c090f08cb0243c0574090f01570243c06cc090f044f0243c06dc090f04190243c1054090f06f30243c264c090f06290243c1fbc090f09130243c1664090f039b0243c038c090f06910243c1a54090f050d0243c144c090f047f0243c11f410e103f785bf80fde015a03f783b780fde119603f780db80fde113a03f7820c80fde082e03f7820a80fde073e03f7806f80fde016e03f7832580fde027a03f7824080fde0c8a03f7824c80fde076e03f781da80fde082203f7808380fde011603f782ac80fde0ad203f7829080fde0b7a03f7806b81f1a014b0b7f0052c102c014b044f0052c0fdc014b00a50243c10c4090f0487048bc1564122f091704a2c1044128b086104394029616fe00a5820680296081200a5820280296080600a5820080296081600a58227802960ada00a5842080296119600a580db80296082a00a584ad802960ab200a582af802960aba00a5836d80296014a094584ac8251601e2094582ce82516083e094583098251601ee094580578251611e209458598825160cb60945801082516003a09458032825160c42094583a98251211e30b7f0478c232c11e3015d0478c06cc11e308270478c1d5c11e302f10478c269405810561802f8191a01ef0b7f007bc219c01ef08cb007bc057401ef022f007bc038c0c5d00a585bf8029612b600a5820680296081200a5820280296080600a5820080296119600a580ae80296036600a5820580296089e00a582b680296108200a580db8029610c600a580cc8029610fe00a5820f80296167e00a582178029601e600a58052803de01ee056183288158601c6056184138158613260561817781586057e056184448269201ef0b7f007bc219c01ef08cb007bc057401ef01b7007bc105401ef00f702b0c03d40ac300fb02b0c00340ac3002502b0c158411e3065b01464003603e2000d810a80036045a000d83f980036001a09a081fbc103407ef040901fbc101407ef040301fbc102c07ef044f01fbc075c07ef086b01fbc0fdc11e304310478c2e4c11e308f102ac421ae16fe086b820a821ae073e086b8465821ae02ba086b80d9821ae089e086b82b6821ae1082086b80db821ae113a086b820d821ae0832086b83b8821ae0ab2086b83ae821ae07f6086b8099821ae0cda086b8081821ae126a086b84c9821ae05e2086b8273821ae0b0a086b8057821ae00420a0883aec2dfc0ebb07f103aec15640ebb00df03aec10540ebb039f03aec113c0ebb08cb03aec06dc0ebb089d03aec20a40ebb041903aec105c0ebb013703aec11dc0ebb03b303aec24d40ebb06bd03aec04140ebb008b03aec14840ebb057503aec04440ebb044b03aec13640ebb047f03aec049c0ebb060103aec286c132503f785bf80fde01be03f783b780fde081a03f7820480fde080a03f7820180fde080203f7846580fde02ba03f780d980fde081603f7820a80fde033203f7843f80fde167e03f7821780fde01e603f7805280fde07ee075d820881d760ab2075d82af81d760aba075d836d81d760c5e075d801281d761662075d841381d760eae075d817881d76134a02c08317c2dfc0c5f076f0317c100c0c5f04010317c219c0c5f08cb0317c05740c5f01570317c06dc0c5f04150317c1bcc0c5f02170317c08bc0c5f07ef0317c189c0c5f05990317c148c0c5f002f0317c1e74168103f785bf80fde014a03f7806f80fde082a03f781cf80fde119603f780db80fde113a03f7820c80fde082e03f7809b80fde08ee03f7822680fde0ca203f7804680fde0c3e03f7831180fde01f203f7801b80fda07df0b7f01f7c2e2407df040d01f7c102407df040501f7c219c07df08cb01f7c057407df015f01f7c055c07df01b301f7c113c07df041b01f7c0f3407df041701f7c0f2c07df089d01f7c119407df041501f7c06bc07df0a9901f7c076c07df03ef0317c221c0c5f09910317c1b840c5f06f30317c23fc0c5f086b0317c1d740c5f039b0317c01540c5f08d30317c0dd40c5f03710317c1b7c0c5f04870317c038c0c5f0b810317c0f040c5f09170317c237c0c5f01bd035d40fbe16fe03ef820d80fbe079a03ef823280fbe082e03ef81e580fbe035e03ef854c80fbe171203ef820680fbe081203ef820280fbe080603ef820080fbe119603ef80af80fbe089e03ef82b680fbe113a03ef820a80fbe172203ef81f7818be0646062f8386818be0c2e062f8218818be0332062f80cd818be0c5a062f831781e0207df0b7f01f7c06bc07df086701f7c232c07df015d01f7c119407df047901f7c106c07df041701f7c071407df090901f7c18a407df005d01f7c188c07df0b8101f7c0f0407df071701f7c237c07df056b01f7c2b5c07df03cf01f7c146c07df03d301f7c055410b1032385bf80c8e17220323820d80c8e079a0323823280c8e082e032381e580c8e035e0323854c80c8e03b60323843380c8e1196032380ae80c8e02ae0323822780c8e0ada032380db80c8e082a032385ca80c8e171a032385cb80c8e13360323810880c8e07de0323837080c8e06460b99817482e6600160b99805782e6601e20b9982cc82e6601c606c285cbc2dfc172f076f05cbc106c172f03cd05cbc1194172f041705cbc0f2c172f01af05cbc2a64172f01db05cbc100c172f040105cbc219c172d) (ReplayFast.packedGroup 3 0x4e58272813f6104e04fd8175813f6057604fd84978269209cb0b7f0272c009409cb08cb0272c06dc09cb04150272c2ab409cb006502f040e1616fe0385820580e161196038580af80e160ff6038582ce80e16105e0385838680e16081a0385820480e16080a0385820180e1608020385843380e1602ba038580d980e16089e0385844e80e1608320385820a80e1604520385810980e1612260385827780e16006e0385821880e1611160385843f80e16167e0385831380e160fe603858387810ba014b0b7f0052c1034014b04090052c1014014b08cb0052c0574014b040b0052c113c014b056d0052c2104014b040f0052c06dc014b04150052c0294070b01c501c2c02b4070b03f701c2c004c070b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7fb01c2c1c34070b061701c2c1dc4070b059d01c2c1264070b082f01c2c0e1409cb04e5027ec10c409fb0923027ec288409fb04ef027ec1c9409fb011b027ec048409fb07dd01754139616fe04e5820581396119604e580af813960ff604e5820681396081204e5820281396080604e580ae81396036604e584458139610fe04e5859f81396085e) (ReplayFast.packedGroup 1 0x14b0b7f0052c1dbc014b08cb0052c0574014b015f0052c102c014b044f0052c15b4014b01b70052c2274014b04150052c0294070b))))
def a0 : List (Nat × Nat) := [(6,0x5d208c03e015009e04e026012007802480dc040010), (9,0x6af31b071015a09e04e01f40f0071030812405e020), (82,0x1ac0d0e1c407e039015a09e04e012405e020), (123,0x18d8b501c407e02b413c09803e01c40dc0490178080024010), (401,0x35798d83880fc07202b413c071030012405e021), (503,0xd5e1c407e03901900ad04f0210092021), (507,0x6af0e203f00f2071030812405e020), (579,0x3b51abcc6c1c40568278138071030812405e010), (588,0xe203e40fa020), (688,0x4001c40dc04901b80bc052011), (791,0xc6c5a80e203f015a09e04c01f00dc0680178080024010), (942,0xed46af2fd07100fa079038812405e02c), (1077,0x35797e83880fe07e02b413c079038812405e020), (1144,0xbf41c407e02b413c09c04c01f0050011), (1483,0xe7e6360e203f81f80e1056827813a078038812405e021)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x827026fc18f409bf00e1026fc1cec09bf06bd026fc24f409bf01a1026fc156409bf055f026fc15d409bf055d026fc1b6c09bf04c5026fc141c09bf094d026fc188409bf058b026fc126c09bf011d026fc137c0a27064302904141e16fe050780708141e07660507820a8141e073e050783b78141e1196050780db8141e10520507820d8141e0832050780108141e0c16050784348141e0c02050781c78141e012a09e08262c2dfc098b01d70262c0ecc098b04150262c2274098b00e10262c24f4098b039f0262c1af4098b04190262c106c098b066d0262c219c098b08cb0262c055c098b01b70262c210c098b08290262c105c098b05970262c18a4098b07ef0262c080c098b03fd0262c130c098b08690262c1804098b06ad0262c0444098b038703714130e16fe04c383b78130e119604c380db8130e083604c3820c8130e082a04c382da8130e0c1604c381c6811f207df0b7f01f7c106c07df03cd01f7c119407df041701f7c0f2c07df01af01f7c2a6407df01db01f7c105407df089d01f7c0ecc07df048501f7c219c07df08cb01f7c057407df015f01f7c06dc07df047101f7c16b407df088f01f7c2c0407df05a701f7c242407df0b2301f7c081c07df00e101f7c29ec07df09f502624029616fe00a5843380296119600a580af8029602ae00a580d980296080e00a5820580296089e00a582b680296113a00a585c480296081a00a5820480296084600a582028029607de00a580528130e110e04c384c88130e0dc204c383798130e07a604c383fd8130e0e9204c3830b8130e0ee204c382ce8130e105e04c382778130e06e204c3846a8130e10fe04c384d281b7a07a70b7f01e9c103407a7040901e9c101407a701b301e9c232c07a7088701e9c1b8407a7070501e9c219c07a706f301e9c264407a7015701e9c102c07a7044f01e9c15b407a7084101e9c106407a7041501e9c02bc07a703d30261c10440987061b0261c1564098703e70261c107c098708630261c0fec098704c30283c1b7c0a0f07830283c15440a0f04310283c1b940a0f08050283c04d40a0f00cb0283c02e40a0f0a610283c00fc16e104c385bf8130e015e04c383828130e089e04c3820c8130e134a04c383098130e086204c3852b8130e026a0a5481f3c2dfc07cf055901f3c002c07cf041501f3c0e6c07cf044f01f3c232c07cf01b701f3c227407cf04c301f3c1b7c07cf03e70283c10c40a0f00b70283c04f40a0f07c30283c24d40a0f08bd052f40f9e16fe03e7844e80f9e082a03e780e280f9e10be03e7830880f9e07ce0507828381b92098705590261c02bc098700e30261c1c140987000b0261c113c098704190261c2694098704c30289c10c40a27013d0289c295c14a904c385bf8130e119604c380db8130e113a04c3820a8130e038a04c384228130e07ce04c380ed8130e020604c384778130e0bf204c383518130e01f604c281e9c2dfc07a7086701e9c103407a7040901e9c101407a701b301e9c232c07a7088701e9c1bcc07a700af01e9c264407a700e301e9c105407a7039b01e9c055c07a7040b01e9c113c07a701b701e9c167407a7049901e9c0e1407a7082f01e9c0ddc07a7055901e9c222407a7055501e9c1b7c07a704e501e9c10c407a7015501e9c0a8407a707b501e9c2d4407a7051302464055616fe015582728055610ce015584658055602ba015582328055608f20155820d80556082e015580a58055607820155846f805560ad60155856b80556079e0155828d8055607a6015580aa821620aab0b7f02aac02bc0aab070502aac113c0aab041902aac26940aab087f02aac10c40aab013b02aac295c14a9038585bf80e16015e0385807180e1608160385846580e16036e0385844e80e1608320385820b80e16082a0385809b80e16089a0385827780e16136e038582ee80e160dca0385804580e160aaa0385803280e1601f60385808e80e160d02038581ee80e16161a038582c180e16163a0385821780e160aea0385821380e160e5e03858445825e2014b0b7f0052c102c014b03ef0052c2e24014b040d0052c1024014b04050052c100c014b08cb0052c0574014b015f0052c06cc014b044f0052c15b4014b01b70052c2274014b04150052c0294070b038502f0c1fec0bc3070d02f0c185c0bc308d502f0c16740bc3049902f0c10c40bc3092302f0c20bc0bc30a2102f0c13bc0bc3072502f0c046c0bc3012102f0c0bac0bc307dd04c940e1616fe038581f780e1617120385820680e1608120385820280e1608060385820080e161196038580ae80e16089e038582b680e1610820385820780e16036e0385820a80e16070a05e18208817860ab205e182af817860aba05e1836d817860a9205e1820f817860f0605e1843181786086205e1834f8178607f605e1809a817860aa205e1807b817860ac205e1817881786051e05e180108178601720b7682a8c2dfc0aa3014b05c041526089e054984358152607ee05498272810c2070b0b7f01c2c0fbc070b0b8901c2c1034070b040901c2c1014070b040301c2c232c070b015d01c2c06cc070b044f01c2c15b4070b01b701c2c1674070b049901c2c0e140a93082f02a4c1e140a93055902a4c157c0a9307f102a4c13940a93043102a4c02b40a93013b02a4c13f40a93050d02a4c209c0a9302ef02a4c22240a9307df02a4c15240aa308bd02a8c15440bc308a501f54143616fe050d846581436036e050d820a814360cb6050d82b08143601f6050d82c1811fa09fb0b7f027ec113c09fb04e5027ec10c409fb0405027ec100c09fb0401027ec1b6c09fb055d027ec06b409fb0867027ec232c09fb015d027ec06cc09fb01b7027ec119409fb0479027ec106c09fb0417027ec165c09fb0993027ec18a409fb07ef027ec1a6c09fb08f9027ec2a9c09fb03c1027ec237c09fb056b027ec2b5c09fb03cf027ec146c09fb03d3027ec055410b104e585bf81396029a06b481c2c2dfc070b01b301c2c113c070b03f701c2c04dc070b075d01c2c23541725) (ReplayFast.packedGroup 4 0xa370b7f028dc100c0a370513028dc10040a37041b028dc0f340a370465028dc105c0a3703cb028dc06bc0a370a99028dc076c0a370415028dc22740a3703b3028dc12140a37039f028dc075c0a370867028dc232c0a37015d028dc055c0a3701b3028dc113c0a3701b7028dc210c0a370829028dc23fc0a3704e5028dc217c0a3703ff028dc16640a370827028dc03840a3709b7028dc1aec0a37093d028dc1fc40a370575028dc141c0a370623028dc001c0a370033028dc126c0a3706ad028dc020c0a37047f04094144e16fe051382008144e0836051381e68144e08ca0513820b8144e0796051380d78144e1532051380ed8144e082a0513844e8144e0766051382428144e073e051380eb8144e10ce051380d98144e089e051384658144e036e051384218144e1052051383148144e1326051384848144e1336051380708144e09ca0513842f8144e0d760513849e8144e0c4e051380198144e0fe2051382ba8144e1152051383568144e08fe04c2826fc2dfc09bf03ef026fc103409bf0409026fc101409bf0403026fc100409bf041b026fc0f3409bf0465026fc105c09bf03cb026fc06bc09bf0a99026fc076c09bf0415026fc227409bf03b3026fc121409bf039f026fc075c09bf0867026fc232c09bf015d026fc055c09bf01b3026fc06dc09bf0419026fc1c8c09bf0865026fc06ac09bf0b8b026fc23fc09bf087f026fc062409bf03ff026fc166409bf))
def a1 : List (Nat × Nat) := [(82,0x32e87101f80e406402b413c084), (170,0xe203fc1f00c80568274132084), (450,0x3581a1cba01c403e81e40e2049014808003e011), (489,0x3581a1c3880fc06402b413c084038812405c020), (499,0x1da8d5e5d02aa071015c07c03c81c409202e014808003e011), (503,0xd621c407202b413c07d03c81c405e021), (609,0x2aa071010007d03a01c40dc06c03400bc05201f), (610,0xbf25d22d407101fc0ad04f027010007d03c81c40d802f0148098024010), (623,0xd5e1c407e03901920ad04f027010807d03c81c405e021), (626,0xe203fc1c209d), (638,0x1c08d5e65e0e203fc1f00c8056827813a08403c00bc044010), (643,0xbf21c407f02b810007d03c81c40d802f014809803e011), (646,0x1d00dda1c404001f40e205002480bc052011), (649,0x35797e83880ad04f02740fa07903880bc042010), (653,0x35798d83880e1056827813a07d03c81c405e021), (676,0x70235797e83880fc056827813a079038812405e020), (680,0x7101f20c80568274132084)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b701ddc22740777041901ddc1054077701c501ddc1ad4077709cd01ddc18b4077705dd01ddc040c077708ef01ddc11cc077705c701ddc1b2c0777013102f8403c616fe00f1820d803c6079a00f18232803c6082e00f181e5803c6035e00f1854c803c6014a00f180d9803c6080e00f18205803c6089e00f182b6803c6108200f1807880eee082203bb82ac80eee075603bb80cd80eee04ee041e81d5c2dfc0757041101d5c15640757047101d5c10340757040901d5c10140757040301d5c1004075701af01d5c219c0757041b01d5c105c0757055501d5c10c40757021701d5c21940757005d01d5c188c07570a5301d5c0f040757056b039d409de16fe02778238809de081a02778204809de080a02778201809de0836027781e6809de08ca0277820b809de0796027780d7809de15320277820c809de082a027780e2809de0e06027783368273201e30b7f0078c06bc01e300a50078c219c01e308cb0078c057401e304070078c102c01e3041b0078c105c01e303ef0078c117401e305550078c03c404ef0539013bc0ba404ef02ef013bc081c04ef0865013bc017404ef0623013bc0f0404ef056b0592403c616fe00f1822e803c60aaa00f180d7803c610ce00f18465803c602be00f18227803c6083600f1820b803c6031600f18206803c6081200f18202803c6080600f18200803c60c5200f18020803c601e2027782ac809de08620277802e809de0c4602778529809de0782027782b581cea01e30b7f0078c232c01e3015f0078c062c01e3040d0078c102401e304050078c100c01e304010078c010401e3045d0078c155401e308670078c18a401e301af0078c106c01e304170078c20bc01e3041d0078c03c404ef005d013bc188c04ef03c1013bc15ac164900f185bf803c6119600f180db803c6083600f181e6803c608ca00f1820b803c6079600f1854c803c603b600f1820a803c600be00f181cd803c6105200f1820c803c6021a00f18300803c601e202778433809de080202778314809de0dc2027783b7809de089e02778218809de0eee02778426809de09ae0277813b80eae000e03ab82c780eae0b2203ab838380eae0f7e03ab834c80eae0b7a03ab81d580eee024203bb82b180eee07760658826bc2dfc09af041b026bc0f3409af0465026bc105c09af03cb026bc2a6409af01db026bc06cc09af08cb026bc06dc09af0aa9026bc2664161d018b85bf8062e082a018b802f8062e0736018b820d8062e079a018b82328062e082e018b81e58062e035e018b854c8062e03b6018b84658062e036e018b84148062e0832018b82388062e0b5a018b84478062e0ab2018b84178062e01e2018b80868062e165a018b83008062e019e018b858d8062e0b52018b826b8062e072e05ca8020c2dfc008304150020c017c0083039b0020c1174008305550020c1dbc0083041b0020c0f34008304650020c105c008303cb0020c06bc00830a990020c076c008308670020c113c008308cb0020c06dc008308290020c1064008307230020c2194008306210020c2e34008303210020c10c4008307770020c0c940083018b0020c21340083010d0020c12a4008306010020c1cbc008306990020c16f400830041026fc04840b51045d85bf811760ede045d820d81176079a045d823281176082e045d81e581176035e045d854c8117603b6045d8433811761196045d80ae8117602be045d80ab811760366045d8227811760ada045d842081176036e045d8414811760832045d820a81176038a045d847f811760336045d835a81176111e045d820e811760842045d82068117606f6045d82ac811760fe2045d807881176021a045d82048117611ba045d82ae81176080a045d8201811760b32045d820081176104e045d81cd811760c02045d826f8117610be045d802481176042a045d831181176000e045d82c7811760b22045d82ba8117608e6045d84ee811760f7e045d834c811760b7a045d81d5811760242045d82b981176077606588024c2dfc009300f10024c1dbc0093041b0024c0f34009304650024c105c009303cb0024c06bc00930a990024c076c009308cb0024c06dc009304150024c144c009304730024c1174009305b30024c04c40093004902f14144e16fe0513820d8144e079a051382328144e082e051381e58144e035e0513854c8144e03b6051384658144e036e051384148144e08320513820a8144e0f7e0513802381a6209bf0b7f026fc232c09bf01b7026fc106c09bf03cd026fc119409bf0417026fc0f2c09bf01af026fc2a6409bf01db026fc106409bf010d026fc105409bf039b026fc20a409bf0601026fc1fc409bf076f026fc113c09bf0723026fc062409bf04a9026fc15d409bf0473026fc1efc09bf0699026fc16f409bf0047026fc048409bf0621026fc01040a8104a985bf812a6083604a981e6812a608ca04a9820b812a6079604a9854c812a603b604a98465812a6036e04a9820a812a60b2204a982d9812a6033e04a980d4813d207df0b7f01f7c106c07df03cd01f7c119407df041701f7c0f2c07df01af01f7c2a6407df00a501f7c06e407df08cb01f7c057c07df01b301f7c101c07df040b01f7c075c07df03ef0254c1034095304090254c1014095304030254c137c095305130254c146c095304a902f0c15540bc3098f02f0c209c0bc30b7f02f0c15540bc3040d02f0c10240bc3040502f0c100c0bc3040102f0c0ecc0bc3041b02f0c0f340bc3046502f0c105c0bc303cb02f0c06bc0bc30a9902f0c076c0bc3040702f0c102c0bc308cb02f0c06dc0bc3082902f0c03840bc303a502f0c01740bc309c902f0c26bc0c4503a585bf80e96113a03a5820a80e96073e03a5807080e9609e603a5842680e960d7603a5835e80e96076603a5824280e96089e03a5841480e96083203a5821880e960dd603a5853f80e960df203a582d480e96022203a581d28158a0aab0b7f02aac106c0aab03cd02aac11940aab041702aac0f2c0aab01af02aac2a640aab01db02aac24241335) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d784338135e119604d780af8135e036604d780e28135e11fe04d784478135e110e04d782068135e081204048078c2dfc01e3041b0078c0f3401e304650078c105c01e303cb0078c06bc01e30a990078c219c01e308cb0078c057c01e304070078c102c01e3044f0078c15b401e300f1026bc170409af0955026bc1c3409af0617026bc103409af0409026bc101409af0403026bc100409af03ef026bc10c409af019b026bc0eec0f0103ef85bf80fbe123e03ef80d68219207770b7f01ddc232c0777015f01ddc17040777040d01ddc10240777040501ddc100c0777070d01ddc1dbc0777041b01ddc0f340777046501ddc105c077703cb01ddc06bc07770a9901ddc076c077701b301ddc15b40777) (ReplayFast.packedGroup 2 0x26fc2dfc09bf04d7026fc06bc09bf0867026fc232c09bf0157026fc106c09bf0417026fc08fc09bf0307026fc015c09bf0055026fc0a7409bf02d1026fc294c09bf03c1026fc15ac0e7504d785bf8135e083604d781e68135e08ca04d7820b8135e079604d780d78135e1532))))
def a2 : List (Nat × Nat) := [(32,0x6af2e907101920ad04f02700fa07803880bc052021), (36,0x1d00dda1c403f81e80e206401780a404201f), (120,0x65d0e203f01c80ad04f021005e021), (197,0x6b10e203c00fa07803880bc052021), (315,0xe7e7020e203840f807903880bc058021), (466,0xd5e1c4072038013c08003e81e40e206001780a403c011), (469,0x37687101f80e006482b413c08403e01c405e021), (477,0xe806ed0e2038415a07d03c81c005e021), (503,0x174838809e04801c00c2021), (558,0x1abc3880e106482b413c07d03c01c405e021), (596,0x3880d805002640fe07a038819c07c029), (619,0x1c407082b405c021), (623,0xe2032415a09e042018005c021), (682,0x3880e003880bc04201f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40302a0c01ec0a8302ef02a0c08b40a8302bf02a0c209c0a83088904d2401ee16fe007b8200801ee0932007b8433801ee0366007b803d81506042a0541831181506004a0b34803dc2dfc00f70401003dc167400f7082f003dc156400f70499003dc1dbc00f708cb003dc06dc00f70419003dc105400f70027003dc1ea400f7007f003dc01f400f70081003dc01ec0a83008302a0c146c0a8308f302a0c244c0a83026b02a0c02a41429051b82878253a043f0b7f010fc1264043f059d010fc1dbc043f0867010fc232c043f015d010fc057c043f01b3010fc102c043f01b7010fc2274043f0829010fc106c043f0419010fc105c043f0415010fc0e7c043f0137010fc0ecc043f0485010fc087c0a3704e5028dc217c0a3708d5028dc206c0a370559028dc157c0a370575028dc10340a370409028dc10140a370403028dc10040a3706db028dc146c0a8302f302a0c209c0a83061502a0c08c40a830b0902a0c2c740a8304d902a0c15a40a83009502a0c025c0a830b7b02734146e16fe051b81d98146e026e051b820a8146e073e051b82ce8146e10ce051b84658146e036e051b844e8146e1052051b820c8146e01c2051b835d8146e0a360541810c8150604fe05418003815060a860541833581506022204d8828dc2dfc0a370137028dc22740a3709b7028dc10540a37005f028dc219c0a3708cb028dc05740a370157028dc06dc0a37051b02a0c22ac0a830507036a4146e16fe051b844e8146e082a051b81cf8146e026e051b80708146e0d76051b802f8146e0aba051b81d98146e10ce051b84658146e02ae051b80db8146e1052051b820c8146e0de6051b83f78146e0c4e051b81ff8146e0986051b82a18146e10d2051b808881802043f0b7f010fc04dc043f0415010fc2274043f03b3010fc1214043f039f010fc1674043f01c5010fc06e4043f08cb010fc0574043f0157010fc06cc043f040b010fc06dc043f0419010fc105c043f0513010fc1b84043f01d9010fc11c4043f055d010fc1034043f0409010fc1014043f0403010fc1664043f0401010fc209c043f021f028dc18840a3700e1028dc1aec0a3701bd028dc14540a3701ab028dc21fc0a37014f028dc1dc40a3706ef028dc18f40a370575028dc1cec0a3701a1028dc162c0a37049b028dc01a40a37011d028dc190c0a37067103044145608e2051582068145608120515820281456080605158200814560c42051581d9814560c4605158399814560bd2054280ecc2dfc03b3013700ecc219c03b308cb00ecc057403b301b700ecc106c03b3041900ecc105403b3055900ecc1dc403b3088b00ecc2cfc03b301d9028ac0bb40a2b0207028ac0b9c0a2b084d028ac02a40a2b0b2905974076616fe01d9809b80766082a01d981cf80766119601d980db80766113a01d9823280766105201d9802f8076601c201d984db8076608c201d980ea807660c0201d9807380766071e01d980ec814560b6a051580e7814520a270b7f0289c04dc0a2704150289c22740a2703b30289c12140a2704990289c07140a27076f0289c232c0a27015f0289c06cc0a27040b0289c06dc0a2704190289c13140a2700f90289c100c0a2704050289c10240a27040d0289c11c40a2705ad0289c223c0a270b010289c1b3c0a270b3f0289c14cc0a2700270289c180c140d00f985bf803e6076600f9809b803e60ede00f98205803e6119600f980db803e6113a00f9820c803e6082a00f98413803e6132600f9836f803e6004200f98301803e601f2051382ae8144e0a26051b83728146e1606051b82eb8146e0f5a051b8327814820a270b7f0289c04dc0a2704150289c22740a2703b30289c12140a27039f0289c07140a2704190289c105c0a2701ab0289c21fc0a2707710289c15d40a2705690289c19bc0a2700db0289c139c0a2706090289c02340a27064f040e403e616fe00f9836f803e6026e00f9820a803e6113a00f981d9803e6090a00f981cf803e6081600f98465803e6036e00f98421803e6105200f9820c803e60c1e00f982ac803e60dba00f983b8803e6111600f981fe803e610fe00f9859f803e6100a00f98372803e6160a00f984d2803e6160600f98217803e6152a00f98470803e601f20513805481bea098b0b7f0262c04dc098b04150262c2274098b03b30262c1214098b039f0262c1264098b01c50262c232c098b015f0262c06dc098b00e10262c13cc098b084d0262c1114098b04030262c1014098b04090262c1034098b04710262c223c098b0b010262c1b3c098b05a70262c2cfc098b04e302994111616fe0445820b81116082a0445809b81116113a044584db81116011a044581cf8111601c2044582798111600be044581d981116090a044583b78111610ce0445846581116036e0445820c81116080204458289811160aba0445810f8111600420445854b811161156044583018111615aa0445844081116100604458222813160bde04c5804081bda043f0b7f010fc1574043f0401010fc2274043f0415010fc0e7c043f0137010fc0384043f06bb010fc0ecc043f0867010fc06cc043f0419010fc244c043f021f0262c21fc098b07f30262c189c098b05e902a14087e16fe021f84338087e0de6021f81ff8087e082a021f802f8087e026e021f844e8087e0766021f82428087e0b3a021f83b88087e043e04c582ba813160db604c48289c2dfc0a2701370289c22740a2709b70289c232c0a2701b70289c210c0a2708290289c105c0a2704150289c15640a2707710289c21fc0a2704610289c17dc0a2706ad0289c22ac0fe5046185bf81186113a0461820a81186073e0461809b8118601c20461827981186109a046181d981186090a0461846581186036e046184148118608320461823082d0a01e30b7f0078c029401e308670078c232c01e301570078c106c01e304170078c06bc01e300f10289c14dc0a2704010289c137c0a2709090289c21940a27020b0289c0b7c0a2706d70289c01740a27046d0289c294c0a2703c10289c15ac0e75) (ReplayFast.packedGroup 4 0x3270b7f00c9c232c0327015d00c9c219c032700a900c9c08bc032702f100c9c00840327041100c9c15640327047100c9c10340327040900c9c10140327040300c9c06cc0327082700c9c10540327039f00c9c102c032707f100c9c1dbc0327044f00c9c15b40327084100c9c06dc0327089d00c9c20a40327041900c9c105c032708f100c9c0b040327087f00c9c06240327014f00c9c211403270b6f00c9c00dc032703fb00c9c18f4032701db00c9c0d34032707b300c9c1a640327010300c9c1cfc0327042f00c9c139c0327042900c9c15a40327042500c9c07240327048500c9c064c0a83085302a0c0e640a8303b702a0c07040a8305850363402a616fe00a98205802a6082200a982af802a60ab200a98238802a6081a00a98204802a6080a00a98201802a6080200a9836d802a60aba00a983b7802a6089e00a982b6802a6108200a98465802a6036e00a9820d802a6083200a9820a802a600be00a98336802a601c200a981fd802a60e0600a9843f802a609ca00a9859f802a6085e00a98079802a60c5e00a98012802a601520541859a815061242054181368150611d20a66810fc2dfc043f01c5010fc219c043f08cb010fc0574043f01b3010fc102c043f044f010fc15b4043f059d010fc1264043f021f02a0c20bc0a83072102a0c25640a83040d02a0c06640a83087f02a0c13940a83040902a0c2cfc0a83040502a0c10bc0a83))
def a3 : List (Nat × Nat) := [(61,0xd5e5fa0e202b413c09c04c01f40f007102780bc052020), (84,0x6870e203f01c80e105682780f807903880bc052020), (120,0x32e87101f80e40568278108021), (124,0x6872fd07101f80e4070827813807d03c81c409002f01600a004001f), (201,0xd0e1c407e03901c20c9056827813807c03c81c405e020), (236,0x7030e203f01c80e105682780fa07903880bc04001e), (271,0x6870e203f01c80e106482b413c08403e81c405e020), (546,0x1abcbf41c407e038415a09e04e01f40f207101780a404001f), (560,0x38187100fa079038819005e029), (610,0x1abc3880fc072038415a09e04e01f40f207101780a404001f), (649,0x1a1c3880fc072038415a09e04e01f40f207102400bc04001f), (650,0x3811abc13c09c04c02000fa07902c80ec04001e), (653,0x3811abc23c11c03e813c07c03b010007c03a00e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ff84cd813fe036604ff8205813fe119604ff80db813fe085204ff8058813fe164604ff8010813fe081a04ff8204813fe080a04ff8201813fe104e04ff836f813fe16de04ff8546813fe018604ff85ab813fe084e04ff8372813fe01ae04ff81f5813fe0c7604ff82ac813fe0ee204f985bf813e6081604f98061813e607d604f984cb813e6085e04f980e1813e6119604f9820d813e6082e04f9827c813fe02da04ff8424826c201af0b7f006bc106401af0037006bc232c01af01b7006bc035401af00d7027fc22640ebd04f985bf813e6018604f98205813e6083604f981e6813e6082e04f982f6813e607d604f980de813e6038604f984cb813e60c7a04f98217813e60e7604f98424813e602fe04f98599828a208530b7f0214c232c0853015d0214c14e4085308670214c06cc085301f90214c264c085301df0214c086c085304030214c1b6c085304050214c1fbc085304090214c2b4c0819021f85bf8087e0766021f809b8087e082a021f81cf8087e0816021f84658087e036e021f844e8087e1052021f80708087e0d76021f80518087e03fa021f80d68087e041e021f81d28087e1646021f84e48087e0176021f82068087e084e021f82048087e080a021f82018087e0802021f83118087e0de2097e8107c2dfc041f089d0107c1054041f039f0107c04dc041f06bb0107c0ecc041f08cb0107c06dc041f08290107c0844041f09c90107c02ec041f020f010fc0794043f014b04bf407f616fe01fd844e807f6082a01fd81cf807f6026e01fd8070807f609e601fd802f807f60ede01fd8465807f6036e01fd820c807f6082e01fd80c9807f6074a01fd8591807f6081a01fd8204807f6080a01fd8201807f6080201fd8310807f6123a01fd8093807f6023a01fd8090807f60bb601fd8440807f60bde094280c9c2dfc0327041500c9c017c0327013700c9c2274032703b300c9c1214032708cb00c9c06dc0327062900c9c0844032701f700c9c10040327091d00c9c100c0327011d00c9c04840327040500c9c18d40327078d00c9c1024032705bb02064028e16fe00a3844e8028e082a00a381cf8028e026e00a380708028e09e600a384268028e082e00a384db8028e011a00a3835d8028e076600a382428028e0ede00a384658028e036e00a384148028e083200a384cd8028e0e6200a382a68028e08c200a382d38028e0bee00a381c78028e09f200a3807d8028e023a00a3845b81afa004f0b7f0013c219c004f08cb0013c0574004f015f0013c06cc004f040b0013c113c004f056d0013c064c004f05c10013c1fec004f06170013c1034004f07710013c222c004f08d50013c256c004f04090013c21fc004f0b3f0013c1014004f042f0013c100c004f00250013c0bac004f02290013c0aec004f08270013c24bc1349002585bf800961196002580af800960b820025820680096081200258202800960806002582008009607660025820a80096073e002582278009612aa002582b7800960ede002580db8009608320025802f80096004e002580128028e15aa00a380fe8028e0efa00a381568028e0c4600a383998028e0dae00a384ea8028e167a00a380038028e07fa00a3833a8028e169600a382f78028e146a00a385068028e0c6a00a383a88028e014604fe80fec2dfc03fb03b300fec105403fb005f00fec232c03fb01b700fec009403fb0ad500fec0e7c03fb070d00fec255403fb076f00fec113c03fb01fd010fc001c043f079f010fc2adc043f08ab010fc1dec043f0635010fc2d1c169501fd85bf807f6082a01fd802f807f60b8201fd8206807f6081201fd8202807f6080601fd8200807f60e1a01fd84aa807f60ede01fd8227807f6119601fd80db807f6083201fd8134807f60e9601fd80fe8087e08ea021f85a58087e0d62021f8035818d203fb007f00fec02040a35002785bf8009e1196002780af8009e0b82002782068009e0812002782028009e0806002782008009e082a002781cf8009e0e1a002783b78009e10ce002780db8009e0426002784a48009e03fa002783f98009e0c4e002780138087e0a46021f80178087e0f5a021f82d78087e0d8206c880c9c2dfc0327086700c9c232c0327015d00c9c102c0327044f00c9c15b40327084100c9c11940327041b00c9c087c0327041100c9c15640327047100c9c10340327040900c9c10140327040300c9c064c0853041f0214c061c0853019b0214c2a8c085306130214c1094085308f101174109616fe04258227810960ada042584208109610c6042581fd81096081e0425834f810960822042582af810960ab20425823881096081a0425820481096080a042582018109608020425836d810960aba042583b7810961196042580db8109608360425820c81096082a0425802f81096039204258212810a60ea604298158810a60c46042984ea810a6000e042982dc810a60e5a04298458810a6003e04298049810a600d207bc8212c2dfc084b04150212c017c084b04110212c1564084b04710212c1034084b04090212c1014084b04030212c1004084b07f10212c1dbc084b044f0212c232c084b01b70212c1064084b00210212c16e4084b007f0212c01f4084b00810212c020c084b07db0212c09b4084b08e90212c00dc084b09410212c2aec084b01a10212c1cdc155d01c985bf80726082a01c981cd80726082201c982ac8072608e201c9820680726081201c9820280726080601c982008072610ce01c9846580726036e01c9810b807260fde01c98313807260c5e01c9855c80726039601c980ea8202203270b7f00c9c10440327055900c9c11c40327040d00c9c10240327040500c9c100c0327076f00c9c219c032708cb00c9c0574032701b300c9c102c0327044f00c9c15b40327084100c9c103c032701b700c9c106c0327041900c9c105c0327041500c9c0e7c032700a900c9c1d5c032702f100c9c08bc0327082700c9c00840327019300e4c13940393061100e4c2a0c03930a8100e4c1a7c039303fb00e4c076c1415) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x89d0228c106408a3099b0228c1e2c08a304ff0228c150408a300b10228c2c8c08a300210228c103408a306030228c102408a304050228c100c08a308270228c15ac08a306e50228c201408a300bb0228c1cc408a308c10228c1aec08a3084d0228c11440ae708a502b9c280c0ae709a70267415ae16fe056b820d815ae082e056b80a5815ae0782056b8529815ae0ad6073a82a0c2dfc0a8301ad02a0c232c0a83015d02a0c14e40a83013702a0c1dbc0a83086702a0c06cc0a8301b702a0c106c0a83041702a0c264c0a8301df02a0c086c0a83040302a0c1b6c0a83040502a0c1fbc0a83040902a0c10340a830b1f02a0c07a40a8308c702a0c0f040a830a5302a0c15ac0e7504ff85bf813fe026e) (ReplayFast.packedGroup 2 0x45185bf81146004e04518433811461196045180ae811460366045180db81146026e0451810f8114608a204ff8370813fe05d204ff8103813fe104e04ff8591813fe080604ff8206813fe081204048228c2dfc08a308670228c009c08a3021f0228c0ecc08a301370228c105408a3039f0228c1dbc08a301b30228c102c08a308cb0228c06dc08a3))))
def a4 : List (Nat × Nat) := [(18,0x6af0e202b413c09c04c01f40f207002780bc052020), (19,0x1a1c3880fc07203841920ad04f021005e020), (81,0xd5e1c407001f40f207101780a404001f), (107,0x38816104001f40c202f010007c03a00e), (201,0xe2038013c09c04801f40f207101780a403c010), (228,0x2d407102000fc07c836015a09e04c01f00dc02f0148080024010), (254,0x6af0e203901c009e04e02400fa07903880bc05201e), (263,0xe2038019209e04e82400fa07903881a003c010), (271,0x6870e203901c00c904f02400fa07903880bc052020), (530,0x35787102000fc07c836015a09e04e026010807c03880bc052020), (532,0x357871015a09c04001f40f206101780a003e010), (552,0x6870e203f01c80c9056827810807d03c81c405e020), (636,0x3581a1c38816007f83901c00cd064826410808003e81c40c2054028008003e01d), (672,0x1c406482b413a08403e81e40e206101780a003e010), (693,0x3880c90568274132084)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x471011ec2c04047b05a7011ec138c047b023d01d6c01c4075b023f01d6c1cc41221007185bf801c603320b3e8013c2dfc004f08670013c232c004f015d0013c057c004f040b0013c113c004f056d0013c06dc004f089d0013c1054004f00270038c0eb400e307fb0038c1c3400e306170038c10c400e3059d0038c126400e30a210038c20bc00e3011b0038c048400e3039f0038c04e400e3004d0038c0bac00e302290038c008412cd004d85bf801361196004d80af801360e1a004d844e80136082a004d83fd801360b3a004d8417801360f16004d8452801360272004d8091801360242004d808e8013612aa004d83b78013610ce004d822780136036e004d8414801360832004d802f801360bba004d831a8013608e6004d80878013600e2004d81fc8013608ea004d8026811460efa0451845f8084a009b01390026c0494009b08a10026c013408a3054d026840eb616fe03ad801380eb610ce03ad846580eb602ba03ad820580eb6089e03ad82b680eb6108203ad80db80eb608a203ad820880eb60ab203ad821880eb60b2203ad820f80eb610c603ad81fd80eb6026a03ad809680eb60eae03ad817880eb6045e03ad806580eb6016203ad852780eb60fbe06fc8096c2dfc025b044f0096c15b4025b08410096c1644025b041f0096c218c025b03fb0096c04d4025b040f0096c1a7c025b04110096c1564025b04710096c1034025b04090096c1014025b04030096c1004025b055f0096c1dbc025b08670096c232c025b01b70096c1054025b039b0096c017c025b03ad0096c1d4c025b02170096c1b5c025b00b10096c162c025b02b10096c15ac025b046d0096c001c025b07e50096c0074025b001f0096c159c025b06770096c0e34025b012d02d9c2454147503ad85bf80eb6082a03ad802f80eb6073603ad822780eb60ada03ad842080eb60b2203ad820f80eb610c603ad81fd80eb6026a03ad820780eb60d3e03ad820880eb60fe203ad83b780eb6119603ad80db80eb6083203ad806580eb60f7e03ad839b80eb60b6603ad805880eb6004203ad830280eb6141203ad81d681c420b670b7f02d9c032c0b67041102d9c157c0b67055902d9c11c40b67040d02d9c10240b67040502d9c100c0b67040102d9c1b6c0b67055d02d9c219c0b6708cb02d9c06dc0b6708a902d9c18bc0b67056b02d9c08040b67069102d9c1f4c0fd1059185bf816460822059182ac8164608e20591820681646081205918202816460806059183b78164610ce059184658164602ba059180d981646036e0591844e81646082a059181cf81646027a059182c8816ce0eae05b38178816ce045e05b38413816ce147205b38058816ce004205b38160816ce0fbe05b382b5816ce0dca05b3805d816ce09a605b38487816ce00a205b3803e8259a0b230b7f02c8c04f40b23041102c8c15640b23047102c8c10340b23040902c8c10140b23040302c8c10040b23055f02c8c219c0b2308cb02c8c06dc0b23089d02c8c10540b23005f02c8c03840b23059102d9c1d4c0b67021702d9c1b5c0b6700b102d9c162c0b6702b102d9c15ac0b67046d02d9c02ec0b670b6304f44164616fe0591809e816460a160591820a81646073e0591844e8164601c205918461816460822059182ac8164610ce0591852681646139e059180108164603e6059182b5813e20a170b7f0285c10540a17005f0285c075c0a1708cb0285c06dc0a17089d0285c01ac0a1700810285c18d40a17078d045a413e616fe04f9820a813e600be04f9809e813e603ae04f98208813e60ab204f98465813e6036e04f9844e813e6040204f98454813e60d2a04f98348813e60c6a04f983c6822d208a30b7f0228c009c08a3076f0228c219c08a308cb0228c057408a301b30228c102c08a3044f0228c15b408a301b70228c106408a304150228c167408a304990228c114409f3082f027cc1e1409f30559027cc11c409f30431027cc103409f3013b027cc102409f30405027cc100c09f3006f027cc0bbc09f3022d027cc209c09f300b1027cc222409f307df027cc13e40a1702bf0285c15ac0a1706e50285c20140a1709cb0285c151c0a1708bd0285c14840a1700b30269413e609f209a48037c2dfc00df059d0037c20bc00df05590037c11c400df040d0037c102400df04050037c100c00df04010037c04ec00df055f0037c126400df076f0037c219c00df08cb0037c06dc00df04190037c105400df050b0037c085400df094d0037c1b5c00df00b10037c162c00df02af0037c15ac00df046d0037c001c00df043b0037c1adc00df07610037c01bc1595043b85bf810ee082a043b802f810ee0736043b83f8810ee089e043b8465810ee036e043b8421810ee1052043b800e810ee003e043b82b3810ee0cee043b81c6810ee0706043b807d810ee087605918352816460772047e82c5c2dfc0b17041502c5c017c0b17039b02c5c1dbc0b1708cb02c5c06dc0b17041902c5c15cc0b170a6502c5c299c0b170b3702c5c01c40b17006503eb415ce003a057382b3815ce0b16057382ed815ce00ca05a08285c2dfc0a1705590285c219c0a1708cb0285c06dc0a1704ff0285c22a40a1704cd0285c1a6c0a17056b00f8413fe16fe04ff820a813fe00be04ff81cd813fe027604ff83f8813fe089e04ff8465813fe036e04ff8058813fe004204ff804a813fe01fe04ff8041813fe0d4a04ff8285811fa012b0b7f004ac1054012b005f004ac0e6c012b076f004ac232c012b01b7004ac20a4012b041b004ac1064012b05e3004ac11d4012b047f004ac02540c0104f985bf813e6004204f98058813e6027604f98205813e6119604f980db813e6083204f985b4813e601ae04f98213813e609f204ff8233813fe091604ff8029813fe00fe08988266c2dfc099b04150266c017c099b039b0266c1fc4099b05590266c1dbc099b044f0266c232c099b01b70266c07fc099b08a90266c1a54099b06910266c142c099b078d0266c11fc099b0b3b0266c16e4099b04cd027fc0e3408f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x45182ba81146169a04518337811460bd2060881d6c2394075b0067036a4090e16fe0243844e8090e082a024381cd8090e026e024380708090e09e6024384268090e082e024384db8090e0116024382ee8090e038a024384658090e036e024384148090e0832024382ac8090e0b4e024383b88090e11aa024380388090e170a024382178090e09c60243807d8090e024e0243831a824a2047b0b7f011ec1c14047b0499011ec1674047b0867011ec232c047b0157011ec06cc047b01b7011ec2274047b0419011ec105c047b0415011ec1bcc047b0245011ec0924047b0243011ec221c047b0137011ec0ecc047b00e1011ec2134047b0405011ec26dc047b05dd011ec1024047b008d011ec1034047b) (ReplayFast.packedGroup 2 0x45185bf81146082e0451820a81146113a0451809b81146136e04518046811460116045182ee8114601c2045181d981146038a04518382811460736045182ce8114610ce045184658114602ba045180ab81146036e0451820c811460dbe0451801b81146075a045180d58114610fe045183b8811460c32))))
def a5 : List (Nat × Nat) := [(19,0xd0e1c407e03901920ad04f021005e020), (38,0x1abc38817d05682780fa07003080bc052020), (55,0x6af0e2032415a09e04201f40f007103080bc052020), (56,0x1c407f83901c20cf), (74,0x1d00dda1c409702000fa07101780a403e00e), (150,0x6af0e203f01920ad04f02100f807103080bc052020), (286,0x3880e405681f40e202e014808003e010), (289,0xe066870e203f01c80e105682780fa07903880b8052020), (470,0xbf05d0054027013009003c81c4070030014809802c011), (541,0x76a357955038808003e81c40a002f014806402200f), (552,0xd5e5f82e807101f80e105682700fa079038812005c029010007c024011), (614,0x76a35787101f009c04801e00e206101780a403e010), (636,0x6af0e203f013809003e01e40e206101780a403e010), (639,0xed46af0e201f40e206101780a403e011), (645,0xd5e1c408f83f010007c03c81c405e029), (697,0x15500a003801800bc052026010007402200f), (709,0x1da8d5e5540e201c40a002f014808003a011), (712,0x6af0e203f01920ad04f02100f8079038818405e020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf180af803c6038a00f18447803c6081a00f18204803c6080a00f1835a803c6089e00f182b6803c6172e0b8e8052c2dfc014b089d0052c1054014b03b30052c24f40eb9002785bf8009e10ce002784658009e02ba002780af8009e02ae002782038009e0816002782278009e0ada0027844e8009e08320027820a8009e014a002780788009e004e010b8085813460b8204d183fd813460e1a04d1830b81346048204d1818481346081a04d183b8813460b3a04d1824c813460e0a04d1820481346105e04d1820281346086e04d183a481346025604d1821881346144204d1808c81346022e04d1808d8134614fa04d18393813460ad602d28095c2dfc025708cb0095c055c0257015f0095c17040257040d0095c1024025704050095c1d24025701b30095c221c025708670095c0904025708d50095c21fc025709a501694042e16fe010b80138042e10ce010b84658042e02ba010b80ab8042e0366010b82058042e089e010b82b68042e1082010b80db8042e0832010b820a8042e0216012b81a0804ae0822012b830d804ae061e012b8123804ae0736012b82ac804ae0fe2012b8382804ae08e2012b8206804ae0812012b8202804ae110e012b821b804ae0616012b81ba804ae0162012b81f4804ae083e012b8431804ae07f6012b809a804ae0196012b805f804ae05ae012b82b5804ae0546012b847d804ae100a012b8530804ae16a2012b83fb804ae0a7e012b839a804ae0d46012b809581a9a017f0b7f005fc032c017f0705005fc232c017f01b7005fc20a4017f0419005fc00dc017f0a57005fc0fac017f06fd005fc02fc09a305210268c197409a300530268c013c09a305030268c1234166d03e985bf80fa6119603e980ab80fa610ce03e9812380fa602ba03e981a080fa6036603e9820880fa60ab203e9823880fa6081a03e9820480fa6080a03e9844380fa6061603e981ba80fa6016203e9838280fa6082a03e981cd80fa60c3603e9844e80fa6083203e9809e80fa601c203e9852680fa6118603e9815180fa6117a03e982b580fa605ae03e9852b80fa60e7203e981f580fa6017e054c8185c2dfc061701c50185c0cdc061701db0185c0c2c07d1033785bf80cde0c360337820b80cde07960337823280cde08360337855280cde153a033784d280b5a06170b7f0185c1c14061704110185c1564061704150185c0e6c0617061b0185c113c0617056d0185c2104061708cb0185c06dc0617089d0185c090c061702d70185c13940617085f0185c2a0c061703fb0185c0a8c061708ef0185c1ffc061706a30185c16140b99024385bf8090e01c2024383828090e0822024382ac8090e089e024382b68090e10820243844e8090e082a024384d28090e10fe024381fd8090e11de024382ea8090e0d46024381cc8090e076e024384dc8090e0b0a05cc8085c2dfc021700270085c219c021708cb0085c0574021701570085c06cc021701b70085c2274021708290085c1064021704150085c1674021704990085c090c021709910085c0b8c021702230085c0cfc0217033d0085c0d0c021704050085c1c14021701370085c0ecc0217084d0085c1024021704850085c1034021704710085c2c0402170b070085c169c021703370085c01c40217058d0085c1e2c021700b10085c1d9402170a790085c22540217010b0185c2c740617010f0185c2284061705fb0185c03040a9d024385bf8090e0932024380138090e10ce024384658090e02ae024380d98090e113a0243820a8090e09a2024383708090e0416024381858090e061a024384438090e109a0243809b8090e080a024382ee8090e0812024382068090e08e2024385808090e0b4e024381218138e0f4603068268c2dfc09a304990268c167409a300270268c06e409a308670268c232c09a3015d0268c055c09a301b30268c102c09a301b70268c106409a304150268c1c1409a3023d0268c008c09a303f50268c20bc09a303730268c156409a3013b0268c02c409a304710268c103409a304090268c101409a308870268c10dc09a308890268c114409a302d50268c15ac09a302a10268c23ec09a308050268c151c09a306890268c00d409a300d30268c1adc09a304b30268c272c09a3048d0268c0df409a3067902904114616fe0451838281146082a045181cd811461196045180db811460832045180618114614ae045181f5811460c76045182cd8114608ce045181c68114600860451824682cda07eb0b7f01fac1c1407eb041501fac0e6c07eb040b01fac227407eb082901fac106407eb041701fac04dc07eb03b301fac038407eb09b701fac177407eb04f301fac1aec07eb008d01fac213407eb03f50228c1cc408a3054d0228c169c08a30b5d0228c1e8c08a3038f0228c049c125103f585bf80fd6113a03f5820a80fd6073603f5809b80fd601c203f5827980fd6109a03f5820b80fd6136e03f5804680fd60d7603f582ee80fd6076603f5838280fd610ce03f5846580fd602ba03f580ab80fd6081603f5822780fd6036e03f5820c80fd60b1a03f5821880fd6081a03f582d380fd6081203f5820280fd6086e03f581b780fd60ad603f5814e80fd611f603f583ca80fd6107a03f5833580fd6134603f481b7c2dfc06df058d01b7c105c06df03cb01b7c119406df041901b7c0b4406df0aa101b7c276c084d002385bf8008e047a0023824c8008e0b3a002384658008e02ae002382058008e089e002382b68008e08a2002384ac8008e10fe002382728008e00e2002381508008e05aa002381b78008e000e0023801181e9a08a30b7f0228c08f408a304150228c0e6c08a3059d0228c219c08a308cb0228c057408a301570228c06cc08a3040b0228c06dc08a3089d0228c106408a304170228c04dc08a300e10228c26dc08a306bb0228c022c08a3008d0228c090c08a304710228c157408a3040d0228c102408a304050228c221c08a304370228c114409a304e50268c217c09a302a50268c186409a306d50268c1e7409a305430268c01ac13d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb78211802de080a00b78201802de0b3200b78200802de104e00b78314802de01c600b78057802de0c8e00b78286802de01da00b78077802de10d200b783f8802de0e5e00b78431802de083a00b7805b822ba01e30b7f0078c106c01e303cd0078c119401e304170078c0f2c01e301af0078c2a6401e301db0078c219c01e308cb0078c057c01e301b30078c101c01e3040b0078c113c01e3056d0078c210401e304190078c105401e301c50078c23fc01e306b50078c066c01e3088f0078c103401e304090078c108c01e304050078c100c01e308270078c038c01e300f10085c19b4021700a501fd403c616fe00f1820d803c6079a00f18232803c6082e00f181e5803c6035e00f1854c803c61196) (ReplayFast.packedGroup 2 0x2de16fe00b782aa802de0dc200b781ff802de083600b781e6802de08ca00b7820b802de079600b780d7802de153200b780ed802de10ce00b78465802de02ba00b780ab802de036600b78203802de081600b78227802de113a00b7820a802de170600b78206802de0812))))
def a6 : List (Nat × Nat) := [(17,0xd0e1c407e03901c20ad04f01f40e204801700a404001f), (19,0x19743880fc07202b413c084), (82,0x6af2fd07101fc0f804001f40f2071034012405e02c), (91,0x32e87101c00c8056827810807d038819005e021), (95,0x702357955038808003f81840a0029010007c03a011), (120,0xcba1c407e03841900ad04f01c405e021), (149,0x76b0e203fc1c20ad03800b804001f), (289,0xd5e5d02aa07101f80e104001f00f2071014807c03a011), (389,0x35797403880fc07082b80f807101700a403e011), (411,0xba01c408003f01c20ae03e00b803e011), (439,0x6870e2038015c09c04001f40e806c03000b803e011), (500,0x35787101f80c905682100f807903880b804001f), (506,0x1a1c3880fc070032415a08403e81e40e202e014808003e011), (552,0x702357955038808003e81840a0029010007c03a011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d8203800760816001d8227800760ada001d80db80076082a001d82ce800760932001d800e802e6021600b981a7802e6068e00b98177802e6105e00b98116802e60f0a00b98010802e60ab200b98238802e6081a00b98204802e6080a00b98009802e602aa00b98146802e601720b768085c2dfc021708cb0085c0574021704070085c102c021701370085c042c044b0225012bc0fdc04af099b01744089616fe0225809b808961196022580db808960846022581a2808961646040c8085c2dfc021708670085c232c0217015d0085c0894021703f701134007616fe001d805b800760932001d82ce800760012001d801380076038e001d8203800760816001d8227800760ada001d820a80076001a001d8417800760f0a001d82ac800760abe001d83f88007608e2001d82188007608fe001d8206800760276001d8204800760846001d8202800760ac2001d827e8004a001b04070006c102c001b044f0006c1184001b04710006c10c4001b040d0006c0fdc0845000985bf80026016e0009801380026038e00098433800261196000980ae80026080e0009820580026089e000982b68002610820009823280026083600098004800360822000d82ac8003608e2000d8206800360812000d821180036080a000d820180036001a001d811780076003a010b820f8042e1546010b8309823c2003b0b7f000ec232c003b015d000ec219c003b022f000ec1044003b0559000ec11c4003b040d000ec1024003b0405000ec100c003b086b000ec1524003b087f04784003616fe000d822780036038e000d8208800360fe2000d823f800360ada000d8420800360836000d81e680036082e000d81e58003608ca000d823c80036001a001d820f800760336001d8551800760c26001d841080076084a001d81ea813aa001b0b7f0006c038c001b04150006c017c001b04110006c157c001b05590006c11c4001b040d0006c1024001b04050006c100c001b04010006c1b6c001b055d0006c1dbc001b08670006c232c001b01b70006c21ac001b05490006c21fc001b00f70006c2af4001b00af0006c2484001b00210006c0074001b001f0006c1d4c001b06210006c2ce404f9000985bf8002610ce000984658002602ba0009820380026081600098227800260ada000982ce80026093200098006800260216000984ac80026068e0009817780026045a0009843f8002609ca0009814680026057e0009800482ada02170b7f0085c00340217059d0085c232c0217015d0085c06cc0217089d0085c03bc0217010b012bc0b9404af02f3012bc113404af087f01f04042e16fe010b809b8042e082a010b844e8042e0766010b82428042e073e010b83b78042e080e010b82058042e1196010b80db8042e0832010b820b8042e0042010b83018042e0b76010b82b48042e081a010b83b88042e11aa010b82118042e10fe010b806f8042e126a010b82268042e0a02010b81458042e04ca010b81408042e04ae010b835e8042e088e010b80468042e0c9e081c8077c2dfc01df08670077c232c01df015d0077c227401df02250077c08c401df044d0077c21fc03d1000d85bf800360932000d82ce80036038a000d8433800361196000d80ae80036080e000d820580036089e000d82b680036036e000d820a8003600be000d80778003612b6000d84ac800360e42000d83f88003610fe000d827280036081a000d823f800360812000d821180036080a000d8071800360806000d820080036157a000d824d800360d86000d803380036015e000c8077c2dfc01df04150077c0e6c01df04070077c102c01df089d0077c106401df01370077c038401df04610077c1aec01df04710077c103401df04090077c108c01df04050077c100c01df086b0077c152401df087f0077c11140a2900b785bf802de004e00b780e3802de10ce00b78465802de02ba00b78203802de081600b78227802de016e00ef8076803be0aaa00ef81d5803be01de010b829c8042e05d2010b81038042e0c3a010b802e8042e10ca010b82b5811b201df0b7f0077c155401df041b0077c0f3401df04650077c105c01df03cb0077c06bc01df0a990077c076c01df01c70077c219c01df08cb0077c057c01df040b0077c113c01df01b70077c106401df04150077c017c01df00ef0085c062c0217040d0085c1024021704050085c100c021704010085c18a4021700410085c15ac021706230085c017402170b8d0085c0c84021703250085c1a84021705890085c0434021704270085c163c021700e90085c2acc0217057b0085c049c093d00ef85bf803be082a00ef81cd803be0aaa00ef820d803be079a00ef8232803be082e00ef81e5803be035e00ef854c803be03b600ef8433803be113a00ef8070803be08c200ef835d803be08e200ef8218803be017600ef8206803be081200ef8202803be080600ef8200803be10ca00ef82b58188a01db0b7f0076c106c01db03cd0076c119401db04170076c0f2c01db01af0076c2a6401db08670076c232c01db015f0076c06cc01db044f0076c15b401db08410076c106401db04150076c071401db08ff0076c066c01db088f0076c103401db04090076c101401db04030076c209c01db00ed0077c1c0c01df066d020f403b616fe00ed8433803b611fe00ed80d9803b6119600ed820d803b6079a00ed8232803b6082e00ed81e5803b6035e00ed854c803b602be00ed80e2803b6111e00ed8206803b6081200ed8202803b6080600ed8413803b60d6a00ed8350803b603b600ed80db803b6113a00ed8414803b6083200ed820a803b608ba00ed8070803b60cda00ed81d9803b60bba00ed8209803b60aea00ed82b4803b6021e044a805bc2dfc016f041b005bc0f34016f0465005bc105c016f03cb005bc06bc016f0a99005bc076c016f0027005bc071c016f0867005bc232c016f015d005bc101c016f040b005bc113c016f0415005bc03c4016f0555005bc02dc01db04110076c0c5c01db02170076c0bc401db07f10076c11fc0ac1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6a1000ec15d4003b0569000ec043c0895000985bf80026016e0009801380026038e000984658002602ba0009820380026081600098227800260ada0009842080026036e0009820c80026082a0009800480076003a00ad8208802b60ab200ad83f8802b608e200ad8218802b608fe00ad8206802b6084600ad81fb802b6015a00b9820f802e610c600b981fd802e6026a00b9805c808960ac2022581788089600420225806581fb201730411005cc157c01730559005cc11c40173040d005cc102401730405005cc100c01730401005cc1b6c0173044f005cc15b401730841005cc0fdc0173041f005cc1574017300f7005cc1544090d001d85bf800760012001d805b8007610ce001d84658007602ba) (ReplayFast.packedGroup 2 0x7616fe001d820a800760736001d844e800760832001d809b8007601c2001d81d98007608c2001d82ee800760d76001d823880076081a001d820480076080a001d820180076003a00ad843f802b609ca00ad822281452003b0b7f000ec232c003b01b7000ec20a4003b0419000ec1dc4003b))))
def a7 : List (Nat × Nat) := [(4,0x65d0e203f01900ad04f02100e202f), (6,0x32e87101f80e006401f40f207103200bc052020), (14,0x6af0e203f01c20ad04f01f40f207103200bc052020), (91,0x65d0e203f015a09e04201c405e021), (118,0x1abc3880fc070832415a09e038819005e021), (119,0x3880e106402b40fc07d03c81c4050010), (133,0x65d0e203f01c00c805682780fa07903880bc050020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4030172c209c05cb08890172c0b94062f02bf018bc15ac062f028d018bc2014062f07b7018bc151c062f07e1018bc15fc0a4902e585bf80b96004202e583b780b96089e02e5846580b96036e02e5820c80b9614e202e58348821c2015b0b7f0056c01bc015b076f0056c06cc015b08cb0056c06dc015b089d0056c1064015b04150056c0e7c015b01370056c0ecc015b04850056c02b405cb028b0172c266c05cb00210172c0a0405cb0b230172c1e2c05cb00b10172c180c05cb056b0172c103405cb04090172c101405cb04030172c209c05cb06e50172c201405cb00bb0172c1cc405cb08c10172c1c1c05cb08a50172c280c05cb09a7026740a2e16fe028b809b80a2e1196028b80ae80a2e0366028b80db80a2e0dc2028b817480a2e104e028b859180a2e0806028b820680a2e081204048140c2dfc050301370140c10540503089d0140c0ecc050304850140c1dbc050308cb0140c06dc050304190140c266c050300210140c2c8c050300b10140c180c0503040d0140c1024050304050140c100c050308270140c1b7c05030a8d0140c030c050300d70140c0fac0503063b0140c2174050309470140c046c050301150140c262c10f100ad85bf802b6026e00ad8433802b6119600ad80ae802b6040e00ad8113802b60a8204288037c2dfc00df059d0037c113c00df00ad0037c01bc0503082f0140c1564086100ad85bf802b6082a00ad81cd802b6089e00ad844e802b6083200ad809b802b6076600ad8230802b6014600ad8070802b608e200ad8218802b6118600ad835d802b6081a00ad84f7802b6140600ad805d802b6081200ad808c802b6023a00ad8202802b6137e00ad8201802b6072a00ad8200802b60bbe00ad8311802b60ad606208002c2dfc000b076f0002c071c000b08670002c232c000b015d0002c06cc000b040b0002c113c000b056d0002c2104000b01b70002c105c000b03cb0002c106c000b04190002c1054000b00ad0002c1044000b05590002c1fc4000b04710002c11fc000b040d0002c1024000b04050002c100c000b001f0002c107c000b039f0002c0014050307570140c0bc40503022f0140c209c050300210140c0684050303fb0140c04cc050302810145c2a0405170a83047e40a0616fe0281820880a060ab20281823880a06081a0281820480a06080a0281820180a0603660281846580a06104e028180ae80a0610ce0281811780a0605e2028180db80a060836028181e680a06082e0281816080a0611e2028185b780a060312028180a780a060c7a028181a680a060e760281839f80a0602a604f080d0c2dfc034308cb00d0c05740343086700d0c08bc0343041100d0c15640343047100d0c10340343040900d0c10140343040300d0c21fc034304e504784007e16fe001f80c38007e033605768002c2dfc000b04150002c017c000b04110002c157c000b05590002c11c4000b040d0002c1024000b04050002c100c000b04010002c1b6c000b055d0002c1dbc000b044f0002c15b4000b08410002c232c000b01b70002c20a4000b041b0002c1064000b00e10002c19b4000b03fb0002c21fc000b04e50002c18bc000b01a10002c0084000b001f0002c2574000b07530002c09f4000b06210002c28d4000b00050140c1ee4050309d50140c14640503009303964068616fe01a1820a8068600be01a18208806860ab201a1823880686081a01a1820480686080a01a1820180686080201a183b780686119601a180db80686124201a1800380686000a01a180018068604da01a184748068608d201a180d082aba015b0b7f0056c0714015b01c70056c219c015b08cb0056c0574015b01b30056c102c015b044f0056c15b4015b059d0056c1264015b00ad0140c08940503095b0140c2564050307210140c0bbc0503022d0140c21fc050304e50140c1034050300210140c0a34050302bf0140c1024050307a70140c10140503099d0140c100c0503082704444089616fe022584658089602ba0225829c808960b3a022580d980896113a0225820a80896073e0225809b8089607660225824280896044a0281812b80a060dc20281817980a06104e0281843f80a0609ca0281820180a0604de0281831080a06080a0281858c80a06081a0408812bc2dfc04af076f012bc232c04af01b7012bc210c04af0829012bc106404af0415012bc008404af0603012bc16ec04af0569012bc103404af0771012bc235404af0409012bc21fc04af0405012bc100c04af0827012bc1b7c04af06e5012bc201404af09a5012bc29cc04af0a95012bc24ec0ccd022585bf80896026e022584658089602ba0225829c808960ede0225843380896036602258103808961326022581188089608060225843f80896080a022583138089608120225858981032015b0b7f0056c1264015b059d0056c0714015b076f0056c0f1c015b01c70056c219c015b040b0056c113c015b056d0056c232c015b01b70056c106c015b03cd0056c105c015b03cb0056c20a4015b04790056c1064015b04150056c017c015b001d0056c256c015b09590056c1c84015b05590056c1fc4015b01990056c21fc015b04e50056c1034015b047f0056c1024015b04050056c100c015b04010056c01ec015b042f0056c063c015b01830056c2df4015b04eb0056c0f24015b01d30056c02b4044b00b90112c1884044b027b0112c1ccc044b094d0112c001c044b09d50112c162c044b072d0112c1354044b08b10112c024c044b002b0112c01a4096d00b985bf802e6082a00b9802f802e6073600b9824c802e60ede00b98465802e6036e00b9820c802e6004200b982f1802e615aa00b9803f802e600fa00b98040802e6010600b98048802e6013600b983ed802e611f200b9830f802e610f600b9801b802e60a1e00b984d4802e608b205208056c2dfc015b04150056c017c015b076f0056c232c015b01b70056c1064015b02150056c22a4015b06270056c1fcc015b05230056c00bc015b079d0056c27dc015b047d0056c01f410e1) (ReplayFast.packedGroup 3 0x3bb0004c2a640013019b03c04001616fe0005801380016038e00058433800161196000580ae80016080e0005820580016089e000582b6800161082000580db8001608320005805b80016001200058002801be00de00ad8208802b60ab200ad8218802b60b2200ad8096802b6083e00ad8178802b6045e00ad8431802b6004200ad8058802b607f600ad809a802b6019607ec8037c2dfc00df076f0037c219c00df08cb0037c057400df01b30037c113c00df01b70037c106c00df04190037c105400df059d0037c126400df006f0056c02b405cb034f0172c20bc05cb02ef0172c08b405cb013b0172c02c405cb05590172c1fc405cb00210172c11c405cb047f0172c103405cb04090172c101405cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe50056c1054015b005f0056c126c015b00830056c01ac015b00670056c1dbc015b00210056c1c54015b0ad50056c12f4015b042b043d401be0b82006f8206801be0812006f8202801be0806006f8200801be0426006f838a8189a00130b7f0004c232c0013015f0004c15b40013041b0004c0f34001304170004c0f2c001304650004c06bc0013) (ReplayFast.packedGroup 0 0x56c2dfc015b08cb0056c06dc015b))))
def a8 : List (Nat × Nat) := [(2,0x32e87101f80ad04f02100e202f), (4,0x74037687101c20ad03e81c005e021), (15,0xf907283841920b8), (55,0x8c03c013c09804801e40e004901b8080020008), (86,0x2d4071013007903a012405e029010007c022008), (92,0x1c08d5e5d20e2027013007d03c01d00dc02f014808003e011), (208,0xe203fc1f80e105682780f8028), (274,0x6af0e203f01c20ad04f01f40f207103200bc050020), (299,0xd5e1c407e038413c08003e81d00e206603200e005e02c014008003e011), (320,0x1abc3880fc07002700fa079038819005e02c014008003e011), (325,0x7101c00ad04f01f40f207101780a003c011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42280f6c2dfc03db03b300f6c105403db089d00f6c04dc03db048500f6c219c03db08cb00f6c057403db015700f6c11c403db0b0100f6c163403db05a705c34060e16fe018384658060e02ae018380d78060e12120183802b8060e00aa0183838b8060e09be0183814e8060e02aa02d080a9c2dfc02a7086700a9c232c02a7015700a9c06cc02a7089d00a9c106402a7041700a9c105402a7020b00a9c1bcc02a7023f00a9c1c1402a7090900a9c221c02a7013b00a9c126402a7040500a9c091402a7040900a9c0ecc02a700e100a9c26dc02a7040d00a9c023402a707310488402de16fe00b78002802de10ce00b78465802de02ba00b780ab802de036600b78203802de081600b7805b8054e0682015382088054e061e015381238054e0616015382ac8054e110e015382388054e080a0153820681022016f0b7f005bc0014016f04d7005bc232c016f0157005bc14dc016f0867005bc0574016f01b3005bc101c016f040b005bc1674016f00bd005bc02dc02a702e300a9c088c02a7075500a9c0d0c02a7082700a9c21fc02a704e500a9c26940dbd00bd85bf802f609ae00bd824c802f60b3a00bd80e2802f610ce00bd8465802f602ae00bd80d9802f6048a00bd8186802f612b600bd8390802f606ee00bd8206802f610fe00bd8272802f6081200bd816a802f6080a00bd8443802f6111209a4805bc2dfc016f0005005bc135c016f059d005bc232c016f0157005bc14dc016f0401005bc009c016f01c7005bc06cc016f0137005bc02b4016f00b7005ec1b84017b02df005ec0c44017b06d7005ec221c017b087f005ec1394017b046f005ec11b4017b0405005ec2c64017b040d0204402de16fe00b78013802de038e00b78002802de015a00b78070802de09ae00b7824c802de0b3a00b78465802de02be00b780ab802de080e00b780db802de082e00b7820a802de016e00bd805e8054e025a015382728054e144e0153840d8054e0c32015381528054e084e015385128054e000e015385a882d4a025b0b7f0096c105c025b04150096c2274025b01370096c26dc025b008d0096c022c025b039b0096c232c025b01570096c14dc025b04010096c219c025b015d0096c06cc025b01b70096c0394025b040d0096c1024025b04050096c221c025b043701d64039616fe00e5820a80396082e00e5844e80396026e00e584db80396010e00e5846580396036e00e5820c80396160200e583e480396162e00e5858a80396006e061e805ec2dfc017b089d005ec1054017b039b005ec04dc017b00e1005ec1aec017b01bd005ec105c017b09b7005ec022c017b03b3005ec135c017b0499005ec1674017b08cb005ec057c017b0157005ec06dc017b041b005ec0f34017b085f005ec21fc017b014f005ec18f4017b02d9005ec206c017b0619005ec1cec017b0b4f005ec054c017b01a3005ec0064017b04f10213402de16fe00b78013802de038e00b78002802de015a00b7826b802de119600b780ab802de080e00b7805b802f610fe00bd805e80396081a00e581e98108a017b0b7f005ec2274017b0415005ec0e6c017b0137005ec0384017b04f3005ec2134017b03b3005ec1214017b08cb005ec06dc017b0471005ec2c04017b0b17005ec169c017b0a1b014d402de16fe00b7824c802de0b3a00b78465802de02be00b780ab802de103600b781e980daa015b0b7f0056c04dc015b04d70056c1674015b08670056c232c015b01570056c06cc015b01b70056c082c015b06f30056c0924015b08870056c21fc015b04050056c07b4015b04090056c2c5c0819000585bf80016004e00058433800161196000580ae8001602be0005820380016081600058227800160ada000580db80016113a0005820a80016000a00ad82e0802b60ff600ad8386802b60c2e00ad8206802b6081200ad8202802b6080600ad8200802b6012200ad8218802b607de00ad82ce802b6093200ad8417802b6144200ad81cf802b6027200ad808d802b6024200ad8026802b605d600ad8114802b6004209668048c2dfc012308cb0048c057c012305c10048c1034012304090048c1014012304030048c101c0123040b0048c113c0123056d0048c185c012309550048c1fec012308670048c0574012301b30048c0024012307710048c23540123087f0048c0244015b02eb0056c08a4015b08270056c0aec015b092f04d24024616fe00918203802460816009184658024602be009183fd80246089e009184aa802460012009184ad8024607660091820a80246073e0091843f8024611aa00918445802460ade009182e080246081a0091820480246080a009182018024608020091836d802460e1a009182ae802460ede009181e380246038e009184338024602ae009180db802460836009181e680246082e009181e58024610520091823c8024608320091802f80246004a0091821780246031e00918037802460846009180c18024616fa009184d980246039e0091805680246012200b783be802de0c4200b7813c802de0e6600b784ea802de158600b7826a802de012600b784af802de071a0a048048c2dfc012304150048c017c012303b30048c0e7c012305c10048c1034012304090048c1014012304030048c10040123070d0048c1dbc012308cb0048c06dc012304190048c0084012305e30048c2b540123007f0048c01f4012300810048c020c01230091005bc026c016f07db005bc1ec4016f0269005bc1d2c016f050f005bc1ac4016f09a90290402b616fe00ad820a802b600be00ad8465802b602be00ad82e0802b6081a00ad8204802b6080a00ad8201802b6080200ad8433802b6036e00ad8109802b6129200ad8313802b6005e00ad83ce82d1200df0b7f0037c105400df005f0037c232c00df015f0037c170400df040d0037c102400df04050037c100c00df04010037c1dbc00df08670037c06dc00df04190037c039400df0abd0037c126c00df00670037c020c00df006f0056c17bc015b00ad005bc1df4016f0279005bc02f40ce5) (ReplayFast.packedGroup 3 0x249833c81482048b0b7f0122c232c048b01570122c0f4c06cd018385bf8060e1196018380ab8060e035e018384848060e00ae0183802a8060e03060245826f80916053a024585c080b42047f0b7f011fc0014047f00b7011fc054c047f0415011fc0e6c047f08cb011fc055c047f01b3011fc06dc047f089d011fc04dc047f03b3011fc0384047f0485011fc13cc047f084d011fc08fc048b06e10122c0c1c048b08870122c02c4048b04050122c1024048b040d0122c11c4048b0b010122c169c07b9023f85bf808fe113a023f820a808fe0736023f809b808fe01c2023f8279808fe109a023f80eb808fe000a023f805b808fe02a6023f8203808fe0306023f81fa808fe03da023f8206808fe07a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2458382809160306024582ce809160932024584178091606e6024582ac809160276024580588091608e2024582068091608120245820280916110e0245821b809161112024582288091605aa02458122809260ad60249815080926100a0249847d809260a8e0249834480926006a02498069809260d7202498259809261396024982468092606fa) (ReplayFast.packedGroup 1 0x91616fe024580a98091610ce024584658091602ba024580ab8091603660245820580916036e0245820c80916082a))))
def a9 : List (Nat × Nat) := [(2,0x19743880fc056827810802f), (55,0x2d4071015a09e04c01e40e807002480bc052020), (72,0x65d0e203f01ca0e105682780e002f), (86,0xe203f01c20ad04f01f40f207103200b8052010), (91,0x32e87101f80e10568278108071), (94,0x35787101c20ad04f01f40f002e), (114,0x35897483880fc04e02600fa079038819005201f), (150,0x1c407e02b413809803e81e40e206401700a403e011), (169,0x1c407002b413c07d03880b8052010), (193,0x3880fc07002b413c084017008403e011), (246,0x1d58d621c4070032015a07d03c81c407002e), (287,0xcba1c407e02b413c08403e81e40e2029), (290,0x6870e203f01c00ad04f02100fa07803880b805201f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x225005bc139c016f008b005bc039c016f007b005bc2774016f01c7005bc0574016f087f005bc1394016f0071005bc144c016f044d0144401ee16fe007b8205801ee004e007b8112801ee038e007b82ce801ee10ce007b8465801ee02ba007b8118801ee01de007b8272801ee037205128013c2dfc004f01c50013c219c004f08cb0013c057c004f01b30013c106c004f03cd0013c105c004f03cb0013c1194004f01af0013c23fc004f0a990013c209c004f088f0013c100c004f040d0013c10240809001d85bf80076038a001d800280076033a001d8203800760816001d8227800760ada001d846580076036e001d8013800760172001d805b800760b3a001d824c80076003a007b812f801ee05c2007b8390801ee0efe007b8417801ee12b2007b8206801ee10fe007b8272801ee0812007b813d801ee055e007b8202801ee0806007b8200801ee00f600ed84ae803b6129a00ed8217803b613aa00ed8038803b60f8200ed80e3811fa003b0b7f000ec1054003b005f000ec0e6c003b08cb000ec06dc003b089d000ec210c003b0829000ec1064003b0417000ec04dc003b00e1000ec007401db06bb0076c1af401db01c70076c180401db06ad0076c076401db01110076c0e9c0a4100b785bf802de082a00b7802f802de073600b78203802de081600b78465802de036e00b7844e802de108600b78414802de083600b7820c802de082e00b780d7802de01e200b7805b803b60d6a00ed807680466026e011983368046601c201198209804660c0201198356804660d760119835e804660ab20119808880466074e0520805cc2dfc01730027005cc10540173005f005cc0e6c017301c5005cc00140173019d005cc101c0173040b005cc113c0173056d005cc232c017301b7005cc20a401730021005cc04640173059d005cc126401730183005cc1c840173082f005cc25640173040d005cc1564017307f1005cc21fc017304e5005cc102401730405005cc100c01730401005cc01ec0173042f005cc01c4017301c7005cc11fc017300b900d3c178c034f039900d3c0e5c034f007f00d3c01f4034f008300d3c1324034f09bb00d3c000c034f08e900d3c09ac034f065f02344060e16fe018384658060e036e0183844e8060e082e0183820a8060e026e018384db8060e003a01838455817da02330b7f008cc009c02330415008cc017c02330867008cc232c02330157008cc101c0233040b008cc06bc023308ff008cc03c4023300b7008cc1ad4023303ff008cc03b402330137008cc039c0a0d002785bf8009e038a002784338009e1196002780af8009e0836002781e68009e082e002781e58009e113a002782328009e105200278013804660c520119820080466080601198202804660812011982068046616160119844780466153e011985528046610e6011980d7804660f2e011980fb8046612ae06ce8013c2dfc004f08670013c165c004f03fd0013c1dbc004f00050013c0674004f04070013c102c004f044f0013c15b4004f08cb0013c06dc004f04190013c1054004f0027008cc02dc0233059d008cc12640233095b008cc2564023308a9008cc21fc023304e5008cc11f4023301f1008cc07fc02330523008cc00bc0233081d008cc0e040233005104fb402de080e00b78205802de08ba00f08013c2dfc004f04150013c017c004f039b0013c101c004f040b0013c232c004f01b70013c2274004f08430013c20a4004f04190013c105c004f01370013c0384004f06bb0013c1af4004f0027005bc0074016f01c7005bc1804016f06ad005bc1314016f0111005bc0e9c016f08d503714009e16fe0027844e8009e026e0027820a8009e0736002780708009e0d7a0027835d8009e08320027820d8009e0cda0027802f8009e080e002782058009e1196002780db8009e1086002784148009e082e002780d78009e01e20027835a8009e01da002782098009e0c02002783568009e0222002781d381b8a000b0b7f0002c219c000b08cb0002c0574000b015f0002c055c000b01b30002c101c000b040b0002c113c000b056d0002c2274000b04190002c0014004f0027005bc1704016f07fb005bc2554016f070d005bc185c016f0241005bc0c24016f033b005bc1034016f0705005bc1024016f0405005bc221c016f0749005bc234c016f059d005bc1264016f0771005bc20bc016f012b005bc0dc4016f0a21005bc04e4016f04ef005bc292c016f0119005bc046c016f0365005bc0a7c016f0727005bc15ac05a5002785bf8009e000a00278013802de078e00b78433802de119600b780ae802de02ae00b78203802de081600b78227802de0ada00b78420802de083600b781e6802de082e00b781e5802de08f200b7820c802de082a00b7805b8060e047e018381a08060e08220183830d8060e061e018381238060e06ea018382ac8060e0e0a018380c18069e016201a781228069e083e01a784318069e07b201a784108069e07f601a780d380926026a0249806580926017e0249816b8092612da024981518092614c20249801f82792048b0b7f0122c06cc048b08cb0122c1044048b05590122c11c4048b040d0122c1024048b04050122c221c048b01570122c219c048b02470122c186c048b015d0122c0d04048b03e90122c0f9c06d1023f85bf808fe016e023f8465808fe02ae023f8002808fe0a6e023f8013808fe038e023f8433808fe02ba023f80d9808fe113a023f820b808fe082a023f811f809161322024581718091604460245819e8091606720245841380916080a024580c180916109a0245809d809160162024582048091609320245820680916067e024583e48091614f2024581cf8091602320245808d80916011a024580f68091615fe0245856c809160ad602b8811fc2dfc047f00b7011fc232c047f0157011fc0014047f0537011fc1004047f0027011fc0f1c047f0867011fc101c047f0153011fc08fc048b02450124c0c34049303070124c1264049303d90124c21940493005d0124c25b404e5) (ReplayFast.packedGroup 3 0x89d003dc105c00f70415003dc0e7c00f70137003dc089400f701c7003dc039c00f704e7003dc022c00f7007b0052c081c014b02f30052c2774014b00710173401ee16fe007b844e801ee026e007b820a801ee073e007b8205801ee004e007b8112801ee01b6007b835e801ee01ce007b80e3801ee0932007b82ce801ee0ede007b8465801ee02ba007b80af801ee0366007b80db801ee00f600a5805b80296103600a583b8802960c2a00a58206802960ab200a5820480296080a00a5820180296104e00a58052802e60a2600b981e2802e6161200b9831f802e615260426805bc2dfc016f076f005bc232c016f01b7005bc1054016f0417005bc04dc016f039f005bc2274016f040b005bc009c016f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d8203800760816001d800e8009e004e007b82ce801ee0932007b803d80296045a00a581a88029605de00a5839080296105e00a5843f8029609ca00a5820680296051a00a5815f80296081200a584cf80296080a00a584448029608060826803dc2dfc00f70027003dc167400f7076f003dc219c00f708cb003dc057400f7040b003dc06dc00f7) (ReplayFast.packedGroup 0 0x1d85bf80076038a001d800280076033a001d8433800761196001d80ae800760366))))
def a10 : List (Nat × Nat) := [(2,0xcba1c407e02b413c084), (14,0x65d0e203f01c20ad04f01f40e202f), (193,0xd5e1c407e038415a09e03e81e40e202f014808003e011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f0006c00340107082f0041c15640107055f0041c11c40107055d0041c10c40107040d0041c04ec010704090041c1014010704030041c1004010700830054c08540153094d0054c02c40153095d0054c162c01530b310054c0abc015303150054c0f14015303c90054c074c015306030054c2cec015309c90054c0c64015305870054c09ec015300070054c1adc01530065024d4020e16fe008382ac8020e08e2008382068020e0812008382028020e0806008382008020e089e008382188020e1196008380af8020e10ce008380ab8020e0da6008381df8020e036e0083820d8020e079a0083820b8020e07960083823c8020e08320083827f8020e099a008384548020e035a008381e28020e02860083834d8020e0792008384758020e0c4e008384638020e135a008382298020e11c6008382748020e02d60b2a8006c2dfc001b04150006c017c001b039b0006c101c001b00050006c0074001b00410006c232c001b015f0006c219c001b01570006c1b4c001b040b0006c113c001b01b70006c106c001b03cd0006c105c001b03cb0006c2274001b04790006c1064001b01370006c0384001b06bb0006c06f4001b000d0041c0f14010701430041c0f24010700a50041c020c015301c70054c1fd4015304610054c129c015304310054c15340153019f0054c26540153011d024d4020e16fe0083844e8020e082a008381cd8020e026e008380708020e0d76008382058020e014600838041802a6074a00a9810f802a6017600a981fb809d2014b0b7f0052c105c014b03cb0052c208c014b014b0052c2414014b08370052c051c108d000d85bf80036113a000d820a800360736000d809b8003601c2000d835d80036080e000d820580036000a000d800e800360082000d80518003610ce000d8227800360832000d820b8003603fa000d80e380036001a00a5823080296086200a582a6802960a2a00a580df8029612320a228020c2dfc008308cb0020c057c008308670020c055c008306d30020c0574008301b30020c106c008303cd0020c105c008303cb0020c11e4008301af0020c1554008300410052c14e4014b02e90052c081c014b08650052c0174014b028b0052c0f14014b01430052c0f84014b02ef0052c0f24014b0837046d4010616fe0041820d80106079a0041823280106082e004181e580106035e0041854c8010603b6004182aa801060ede004184658010602be004184338010602ae0041836980106077a004180ae801060816004180db8010608f20041820c80106082a0041802f80106014a004180c580106081a0041820480106080a004182018010608020041831480106008200a981e2802a6028600a98256802a6079200a98255802a60e5600a981eb802a602d600a9824b802a6091e00a98595802a6039a00a98427802a602f600a980bc802a609d200a984ee802a6094e00a9846d802a6032a00a98217802a60afa04908020c2dfc008308cb0020c057c008300a50020c062c0083040d0020c1024008304050020c100c008304010020c1554008308670020c0104015307230054c2194015303130054c2ad4015303210054c0f64064500a585bf80296035e00a584658029602be00a584338029602ae00a5836980296083600a581e680296082e00a581e58029608f200a5820c8029603ae00a58052802a6078a00a980a1802a6095a00a981e4802a6095600a98395802a607ae00a980b5802a6092e00a98595813a2014b05550052c113c014b01fd0052c071c014b04610052c11c4014b04310052c1034014b08650052c1024014b04010052c10140805008385bf8020e01c20083844e8020e0422008380c98020e09de0083810780832003b0b7f000ec1dbc003b0005000ec0674003b0867000ec232c003b015d000ec06cc003b0407000ec102c003b044f000ec15b4003b0841000ec103c003b01b7000ec1194003b041b000ec1064003b0415000ec0074010704110041c1564010704710041c1034010704090041c1014010704030041c009c010700030041c1d5c010702f10041c08bc010701a10041c12340107069f0041c0fec010707c10041c0204010701310041c2584010705850041c01ec0107041f0041c2a8c010706130478401ee16fe007b844e801ee082a007b81cf801ee0266007b8081801ee1356007b81db801ee09ce007b8242815a200070b7f0001c102c0007044f0001c15b4000701b30001c009c000704110001c157c000705590001c11c40007040d0001c1024000704050001c100c000704010001c1b6c0007055d0001c1dbc000708410001c103c000708cb0001c06dc000704650001c106c000704150001c017c00070003003dc107c00f70863003dc2a8c00f70613003dc1a7c00f70959003dc01ec0107095d0041c16e40107007f0041c01f4010700810041c020c014b00a50054c1d4c0153027d0054c2754056100a585bf80296082200a582ac8029608e200a5820680296081200a5820280296080600a5820080296119600a580db80296105200a5820c80296082a00a583ed8029604da00a58474802960bd600a584a0802960b0a00a581c38197a00f70b7f003dc184c00f7019b003dc104400f70559003dc11c400f7040d003dc102400f70405003dc219c00f700f7003dc093400f7018700e44000e16fe0003820a8000e00be000382058000e089e000382b68000e0366000380138000e0822000382af8000e0ab2000382388000e081a000382048000e080a000382018000e08020003836d8000e0aba000383f88000e0ede000384208000e1196000380db8000e08360003820c8000e0152000383368000e01c2000380e38000e07f60003823f8000e10fe000382728000e0c5e000384ae8000e0b72000384908000e00fe000380418000e000e00038001801ee137e007b8136801ee11d2007b8234801ee072a06548013c2dfc004f04110013c1564004f08410013c106c004f03cd0013c105c004f03cb0013c1194004f01af0013c09dc004f0a990013c066c083d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4050054c1fbc015304090054c1034015304710054c2c7c015305590054c189c015308c70054c274c0153083704714020e16fe0083844e8020e082a0083809b8020e1336008383c58020e0766008381cf8020e1196008380ae8020e0366008382058020e036e008384148020e0852008380588020e0502008385918020e01b6008380738020e0d76008384e48020e12060083805d8020e084e008384c68020e0b0e02648006c2dfc001b04070006c0014001b001d0006c0104001b04990006c1674001b076f0006c232c001b015f0006c219c001b01570006c1b4c001b019d0006c102c001b044f0006c06dc001b041b0006c0f34001b04170006c0f2c001b08290006c11e4001b04190006c1054001b) (ReplayFast.packedGroup 2 0xb785bf802de08f200b7820d802de079a00b7820b802de079600b781e2802de079200b780a5802de106e00b782bc8238a01530b7f0054c06b4015301370054c266c015308cb0054c0574015305390054c1dbc015308670054c06cc015301b70054c106c015303cd0054c264c015301df0054c086c015304030054c1b6c0153))))
def a11 : List (Nat × Nat) := [(1,0x1a1c3880fc07082b413c07c03880bc052004), (6,0x65d0e203f015a09e03e81c405e029), (14,0x32e87101f80e105682780e202f), (19,0x73f0e203f01c207c03880bc058021), (32,0x1a1c3880fc07002b413c08503e81c405e021), (61,0x76a35787102fc07f03c81c40aa03e), (65,0x1a1c3880fc070032415a09c04281f40f207101780a004001f), (82,0x1c407a836013a099), (84,0xe203f01ea0e0056827412808c03e81e40e202f014008003e010), (91,0x1c407e03801920a404e8264118085)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9820480026080a00098201800260802000980048004e0862001381f78004e0b3a0013824c8004e105e001385108004e073e0013809c8004e0236001380908004e009a001381758004e0452001383ac8259a00130b7f0004c232c0013015f0004c0034001305c10004c1034001304090004c1014001304030004c101c0013040b0004c113c0013056d0004c185c001309550004c1fec001308670004c0574001301b30004c0244001300090009c1dc4002708d50009c256c0027087f0009c01c40027042f0009c0094002702eb0009c08a4002708270009c0aec0027092f04d24003616fe000d800280036033a000d8433800361196000d80ae80036080e000d820580036089e000d82b6800361082000d820780036036e000d800e80036001a001382088004e0ab2001382188004e0026004183ab8010605e20041811780106091a00418020802e6083e00b98431802e60d3e00b981fd802e60f8200b980408275a00830b7f0020c232c008301b70020c0574008307570020c219c0083022f0020c113c008304110020c1564008304310020c02c4008305550020c1f7c0083076f0020c057c008301570020c1b4c0083041b0020c0f34008304170020c0f2c0083089d0020c11e4008304150020c04f400830a390020c0fdc00830a490020c0b04008303490020c0d34008303c50020c050c008300b70020c05cc008303c90020c0a3c008304a70020c074c008300bb0020c067c008307c70020c133c0083068f0020c0ea41405001385bf8004e001a001382088004e0ab2001382388004e081a001382048004e080a001382018004e0802001382038004e0816001382278004e003a001382188004e0aba001382af8004e0ede001380028004e033a001384338004e0ada001384208004e081e001384658004e036e0013820a8004e00be0013800980106083e004184318010616220041834f8010607f600418020802e6017200ed80a1803b601da00ef8077803c60c4600f1810b803c6000e00f18058803c612ba05d28077c2dfc01df01350077c105401df005f0077c104401df055f0077c156401df04710077c103401df04090077c101401df04030077c100401df06db0077c157401df07f10077c1dbc01df044f0077c232c01df01b70077c032c01df07bf0077c1f3c01df07370077c18bc01df00210077c02c401df09d70077c1f9411d100ed85bf803b6083600ed81e6803b6082e00ed80a58236a01730135005cc10540173005f005cc104401730083005cc085c01730753005cc0ac4017300b102c54020e16fe008382088020e0ab2008382388020e081a008382048020e080a008382018020e0802008383b78020e1196008380db8020e0832008380658020e0f9e00838041802e6004200b984eb802e60bd60a188041c1044010702010041c22a40107047d02f54010616fe00418588801060822004182ac8010608e20041820680106081200418202801060806004182008010610ce0041820d80106079a0041820b80106035e004182aa8010610ca0041810b8010602860041802e8010611b6027c8009c2dfc002704150009c0e6c0027000d0009c1044002705590009c11c40027040d0009c101c0027040b0009c113c0027001d0009c10c40027076f0009c232c0027015f0009c219c002701570009c0014002706d30009c106c002703cd0009c105c002703cb0009c2274002704790009c1064002701d70009c04f4002700e10009c142c002708c30009c004c008303f70020c108c008300410041c0f14010701430041c0f24010700b70041c074c010709b50041c131c01070a030041c0234010700bb0041c151404f9004182088010600820083810b8020e0ea6008381588020e0162058a8020c2dfc008304150020c0e6c0083089d0020c04f4008300e10020c230c0083050b0020c1044008305590020c13e40083002104e74004e16fe001382088004e0ab2001382388004e081a001382048004e080a001382018004e0802001384658004e02be001384338004e02ae001383698004e0836001381e68004e082e001381e58004e08f2001382aa8004e10ca0013810b8004e078a001380a18004e00ba001381e48004e0152027c8006c2dfc001b001d0006c1dbc001b08cb0006c057c001b08670006c055c001b00050006c1b4c001b015d0006c06cc001b04070006c102c001b01b70006c106c001b03cd0006c105c001b03cb0006c11e4001b04190006c1054001b00410006c1674001b04990006c0034002700830009c0d3c002702ef0009c20bc0027022d0009c04ec002705590009c02c4002704710009c1034002704090009c1014002704030009c209c002708890009c1f7c00270013005cc0f1401730143005cc0f24017301d3005cc02a40173028d005cc2014017309cb005cc1cc4017308bd005cc1484017300b30269402a616fe00a9820d802a6079a00a9820c802a6029600a9841b802a608a600a98471802a609d200a980b582caa00270b7f0009c16740027082f0009c06cc002708cb0009c1564002704710009c1034002704090009c1014002704030009c209c002708890009c0574002704990009c219c0027022d0009c0bbc002701b70009c0afc002700130054c269401530b6f0054c0d1c0153058701a54020e16fe008384658020e02ba008380068020e0a72008382038020e000a0083800e8020e0082008384338020e021600838041802a6051606288041c2dfc010704150041c2274010701370041c0ecc010704850041c0e7c010700410041c1dbc010708cb0041c057c010708670041c055c010706d30041c0674010701b30041c102c010701b70041c106c010703cd0041c105c010703cb0041c11e4010704190041c266c010700830054c0f14015301430054c0f24015300a9005cc008401730b23005cc180c0173040d005cc102401730405005cc100c01730827005cc02dc01730805005cc1b9401730731005cc02ec017308c1005cc1aec017300db005cc1c1c01730667005cc20cc1405) (ReplayFast.packedGroup 3 0x13826b8004e0b3a001384658004e02ae00138009804b2003b0b7f000ec102c003b00bd000ec0034003b0137000ec135c003b08cb000ec06dc003b089d000ec105c003b0415000ec071c003b00e7000ec17dc003b0023000ec03ec1435001385bf8004e033a001384658004e036e0013820b8004e07960013820c8004e10fe001380a78004e07860013830c8004e05b2001382498004e091a0013840e8004e033e001380358126a001b04d70006c02b4001b01c7011e4002616fe0009800280026033a00098433800261196000980ae8002602be000980ab80026080e0009820580026089e000982b680026036e0009844e80026082a00098006800260b82000983fd800260e1a0009830b80026081a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1370006c0ecc001b04850006c135c001b059d0006c232c001b01570006c06dc001b04190006c00340027001d0009c004c004704e50011c217c004708d50011c0a94004705690011c001c0047066b058e4004e16fe0013844e8004e082a001381cf8004e026e001380708004e0d76001380de8004e082e001384db8004e011a001380438004e0116) (ReplayFast.packedGroup 0 0x1b0b7f0006c102c001b00bd0006c0384001b04150006c2274001b))))
def a12 : List (Nat × Nat) := [(4,0xcba1c407e02b413c02f), (6,0x34387101f80e1056827810a07d03880b805201f), (65,0x3880fc04e024010007f03e01b80c202f013008003e004), (84,0x3880fc07c03d41c00ad04e826412808c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd834180036021e000d82a980036147a000d806d80036124a000d835e8148200130b7f0004c0744001301b50004c113c0013056d0004c2104001308cb0004c06dc001308290004c106c001304190004c1054001301b10004c0e6c0013005f0004c1294001301510004c1834001305d10004c1ad4001301db0004c0024001b041d0006c1084001b07f10006c2a44001b059d0006c0434001b02fd0006c18040091000985bf8002608360009820c8002603a2000980da800261196000980d880026094a000983068002603b60009820a8002600be000981cd80026036e0009844e8002610860009841480026082e00098329800260766000983368002601c2000982ee800260a5e000983a780026082600098180800260d760009835e800260aea000982ac80026098600098434800260d5a0009830080026074e0009808881482000b0b7f0002c101c000b040b0002c113c000b056d0002c2274000b08cb0002c1054000b01b30002c055c000b015f0002c0574000b08670002c0014001300090006c0034002705c10009c1fec0027070d0009c185c002702410009c0c240027033b0009c1034002704090009c1014002708870009c10dc002708d30009c1674002704990009c1dc40027082f0009c04ac002703710009c2884002701390009c13bc002701170009c0494002703650009c29f400270a490009c161c06d9000d85bf800360012000d800280036033a000d8433800361196000d80ae8003602ae000d80d980036080e000d820580036089e000d82b6800361082000d80db80036001a001381a08004e08220013830d8004e061e001381238004e0ab2001382468004e08e2001382068004e0812001382028004e110e001384698004e0616001381ba8004e01620013800980076083e001d84318007607f6001d809a8007613ae001d805f80076009e001d816b800760d72001d84768007612ee001d8151800760e9a09ae8009c2dfc002708cb0009c055c0027040b0009c0574002703410009c219c002702470009c06cc002704110009c1564002704710009c1034002704090009c1014002708870009c0c2c002703750009c113c002708d30009c06740027061b0009c1234002704150009c0e6c0027089d0009c04f4002700e10009c2934002703e70009c230c002702a30009c0da4002709cf0009c22f4002705870009c035400270a4702134003616fe000d800480036000a000d80ce8003610ce000d84658003602ba000d80ab800360366000d820380036113a000d8414800360832000d820b80036082a000d80068004e0026001d84c88007605c6001d8111800760eaa001d819e800760672001d8202800760e0a001d824680076109a001d809d800761212001d8204800760932001d820680076067e001d853b80076073e001d81d9800760f16001d80468007603da001d8593800760e62001d81438007615fa001d82c38007613be05308009c2dfc002704070009c0014002700090009c0034002708cb0009c055c002705370009c1004002708670009c102c0027041b0009c0f34002704170009c054c0027001d0009c004c004703070011c0c34004708730011c126400470b110011c05b4004708650011c0174004703c50011c050c004702730011c1cac10a1001385bf8004e02a6001384658004e02be001384338004e02ae001383698004e033a001380d98004e0836001381e68004e082e001381e58004e08f20013820c8004e082a001383828004e0026002382ce8008e0932002384178008e06e6002382ac8008e0276002380588008e08e2002382068008e0812002382028008e110e002384448008e091a002382288008e0dbe002381e28008e0286002381e48008e03a6002380548008e0542002384028008e0d6e002383988008e006a06888009c2dfc002700130011c015c004700550011c01640047029d0011c0b440047099901b94007616fe001d800480076080e001d800280076001a001d80a980076082a001d81cd800761196001d80ab80076036e001d844e800761052001d809b800760766001d8070800760d76001d800e8008e0046002581838009609de002584e48009601760025818180096060a002582c3809ca00470b7f0011c2274004704150011c0e6c004701370011c0384004704f30011c2134004706bb0011c1774004703b30011c075c004708cb0011c057c004708670011c055c004706d30011c06740047015d0011c101c0047040b0011c113c004701b70011c106c004703cd0011c105c004703cb0011c11e4004704190011c00940047058d0011c10c4004707450011c008c0083040d0020c169c0083048d0020c0f14008301430020c1024008303c90020c1014008300a90020c10dc0083029d0020c23ec008307950020c2a3c0083066b04d14009616fe0025844e80096082a002581cd80096026e002580708009609e60025842680096082e002584db80096011a00258043800960d76002582ee800960766002580eb800961196002580ae80096080e0025820580096036e0025841480096083200258277800961392002583988009615fa002582a680096081a00258213800960b4e00258204800960846002582c3800960176002585ae80096080a0025844181b920047040b0011c113c004704310011c169c06dd001d85bf80076037a001d84658007602ae001d829b800760802001d80af8007610ce001d836980076113a001d800980076060e001d8277800760176001d8432800760606001d813980076028600b68009c015c002700550009c01640027029d0009c0b44002700a504b64003616fe000d84658003602ae000d829b8003610ce000d80ae800360366000d82058003609ae000d805e800360b3a000d809b800360026000d8006800760446001d83aa80076104e001d81a18007610fe001d827280076134a02b88009c2dfc002708cb0009c1b840027020b0009c0c44002708870009c21fc002704e50009c1014002702730009c0aac002704090009c2c640819) (ReplayFast.packedGroup 3 0xd83c3800360826000d8009800361196000d80068007602c202028009c2dfc0027037b0009c2374002705590009c03ac002704190009c01b4002704150009c2274002701370009c0ecc002704850009c0e7c0027076f0009c00dc002705f30009c1a0c0027010f0009c154c00270a3d0009c036c002703870009c1af40a41000d85bf800360d6a000d83c3800360826000d81bd8003611ba000d82ac8003601d6000d820c8003600da000d80e28003603a2000d820d80036079a000d823280036082e000d81e5800361532000d844780036081a000d820480036080a000d820180036082a000d844e80036026e000d81d980036090a000d81cf800360ede000d8219800360586000d801b800360be6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x76f000ec06d4003b08cb000ec06dc003b089d000ec1064003b0417000ec1aec003b0477000ec00cc003b0543000ec022c003b0a3d000ec0444003b003f000ec21a413c5000d85bf80036038a000d80e8800360836000d81e68003608ca000d820b800360796000d854c80036111e000d8206800360812000d8202800360806000d84c9800360d6a) (ReplayFast.packedGroup 0 0xec2dfc003b0787000ec104c003b0559000ec04dc003b0415000ec0e7c003b))))
def a13 : List (Nat × Nat) := [(2,0x65d0e203f015a09e), (4,0x6af0e2038415809e03e81c405e029), (6,0x35787101c20a004e01f40f207101780a003e010), (9,0xed46af0e201f40f207101780b403e01d), (14,0x6af2fc87101fc07d03c81c40d002f016808403e019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d821a8007602c2001d83c38007601d6001d831480076064e001d8377800760826001d82ac800760fe2001d8521800760bb2001d826c800760aa6001d80888007601b6001d851e800760d76001d835e80076074e05208006c2dfc001b04150006c2274001b01370006c0ecc001b04850006c0e7c001b01d70006c101c001b040b0006c0014001b00090006c0744001b076f0006c232c001b01b70006c1064001b04170006c0074001b059d0006c0034004700210011c180c004700230024c1394009308d50024c206c009305590024c15d4009305690024c1034009300db0024c139c009304090024c1aec009304050024c100c009300410024c01b4009305b105bd4010616fe0041842f8010609ca004181d980106082a004181cf801061196004180db8010610520041820c801060e9e0041814c80106086a004182a1801061612004180888136200470b7f0011c04dc004704190011c1dbc004708cb0011c06dc004703b30011c0034004700210011c180c004704070011c102c004700050011c00240047001d0011c10540047089d0011c1214004701d70011c008c0083087f0020c0104009307890024c01b4009309d90024c03ac00930b750024c233c009300710024c071c009307fd0024c1034009304090024c1014009304030024c10040093061f0024c021c009308150024c01240123066304b14021e16fe0087820c8021e00da008784658021e036e0087820a8021e073e008780178021e1052008783598021e01d6008780108021e113a0087809b8021e0766008782428021e0ede0087820d8021e0ab60087804380246012e0091801e802460cc60b6c8043c2dfc010f03b30043c04dc010f04150043c0e7c010f076f0043c232c010f01b70043c2274010f04190043c105c010f0b7b0043c1a0c010f03df0043c04440a85004985bf80126083200498036801261196004980db80126082a004981cf80126005e00498414801260d66004980e38012601d600498010801260b3a0049844e80126026e004981d980126090a004983b780126102a00498515801260cc60049808d80126146e09e68020c2dfc008304070020c102c008300050020c00240083001d0020c0034008300230020c21fc008300210020c10540083089d0020c04dc008303b30020c12140083039f0020c1dbc008308cb0020c06dc0083041b0020c1064008302570020c071c008300db0020c039c008300710020c182c008300f30020c10bc008308cd0020c2c64058d002385bf8008e026e0023820c8008e0ede002384658008e036e002381d98008e0042002383018008e082a0023844e8008e090a002381cf8008e03ae002380e88008e08160023820b8008e1036002383b88008e081a002382b48008e0812002380e38008e09ce002382028008e0806002380118010600da004182d882dea0047040b0011c1d7401f1000d85bf80036080e000d820580036000a000d800480036003a000d82ce80036082a000d844e80036026e000d81d980036090a000d81cf8003603ae000d80e8800360ede000d846580036036e000d8421800361052000d801180036001a004182728010611aa0041840d801060aea0041820680106081200418202801060806004184c9801060082004980b08012603ea0049845480126005e00498009801260ad20049806d801260b620049857a801260d3a0049823e812fa00830b7f0020c10540083089d0020c04dc008303b30020c1214008305750020c16740083039f0020c1dbc008308cb0020c06dc008308430020c20a4008304330020c1854008302910020c2014008300130020c15a4008300db0020c16c400830af50020c1a740083047d025f4004e16fe001381d98004e026e001383b78004e1196001380db8004e0832001383018004e0906001381c8811f2001b0b7f0006c008c001b001d0006c1674001b01c50006c0034002708350009c0104002707710009c08ec0027001301014010616fe0041809b80106082a004181cf8010603ae0041846580106036e0041844e80106004a00418020801260092008782008021e0806008782028021e0812008782068021e0b5a008785808021e15e60a0e8024c2dfc0093089d0024c1054009301370024c175c009300eb0024c10640093006d0024c0ecc009304850024c1dbc0093062b0024c1fcc009300370024c27ec00930a3d0024c20540d05004185bf80106082a0041844e80106026e004181d980106090a004183b7801061196004180db801060832004183138010603c6004184a5801060802004185208010608060041830180106080a0041820480106081a004185808010615e605ba8012c2dfc004b06f30012c2274004b08290012c10d4004b01fb0012c07ac004b04030012c255c004b04050012c10340811002385bf8008e10be002380a780032003b0b7f000ec1054003b089d000ec04dc003b03b3000ec1214003b039f000ec0714003b01d1000ec1dbc003b08cb000ec06dc003b041b000ec0f34003b0417000ec0f2c003b0465000ec1064003b01af000ec2a64003b06b5000ec223c003b040d000ec1024003b0405000ec100c003b001d0011c0084004709810011c180c004704350011c01b4004707870011c104c004705690011c1154004704e70011c02140047008b025e4007616fe001d80e8800760836001d81e68007608ca001d820b800760796001d80d7800761532001d844780076081a001d820480076080a001d820180076082a001d844e80076026e001d81d980076090a001d81cf800761196001d80db800761052001d820c800761326001d84488007600da001d83c38007601d6001d82098007606f6001d82ac8007611ba001d82ae800760046001d82a9800760726001d851e8007601b6001d822a800760da2001d83e5800760d76001d800e8009609f60025808880096013a002581d38182200470b7f0011c03ac004704190011c01b4004703b30011c04dc0047076f0011c232c004701b70011c043c004706030011c01140d05) (ReplayFast.packedGroup 3 0x5f30043c28f4010f0a690043c2344010f00c50043c047c010f092902904012616fe0049837080126113a0049841480126086a00498138801260552004982018012612ae0049820280126081a04088011c2dfc0047014d0011c20d4004701af0011c07140047089d0011c20a4004706290011c07dc004707970011c0864004704010011c255c004704030011c10340047040902024007616fe001d837080076082a001d844e80076026e001d81d980076090a001d81cf800760012001d80e28007603a2001d8227800760836001d81e680076082e001d81e5800761196001d8232800761052001d820c800761532001d835a80076111e001d8206800760812001d8202800760806001d8200800760866))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91820280246081200918206802460a6600918238802460b5a009185808024615de009184068024615e2009183f58024613fe0091801581252010f0b7f0043c03ac010f04190043c01b4010f04150043c2274010f01370043c0ecc010f04850043c1dbc010f08cb0043c06dc010f08290043c188c010f06210043c1ccc010f05d70043c005c010f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8781d98021e090a008783b78021e000a008782038021e0816008784658021e036e0087820c8021e0092008780368021e01d6008784ec8021e010e00918200802460806) (ReplayFast.packedGroup 0 0x8785bf8021e082a0087844e8021e026e))))))
def a14 : List (Nat × Nat) := [(6,0xcba1c407e038413c07d03c81c405e01f), (9,0x5540e201f40f207103580bc05a01f), (14,0x1abc3880e1056028013c07d03c81c405e01e), (17,0xe2038414209e04001f803c010), (18,0x7101fe0ac04e026012008003000b0040010), (32,0x3811abcbf41c407082b013a08003f01f40f206c02c80f8058011), (36,0x7101fe0ac04f027013008003000b004001e), (67,0x19743880ff07e027813809803e81e40e2060017808003c011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf81cf802be0ede00af8465802be036e00af8414802be083200af820b802be150e00af81d1802be0a2200af8090824ca01230b7f0048c00a4012300eb0048c10640123006d0048c10540123089d0048c04dc012303b30048c12140123039f0048c1dbc012308cb0048c06dc012304170048c2404012308050048c02ec012307af0048c1cc4012308c10048c1aec0123008b0048c036c012300330048c280c012307070048c20540123066302de400ce10520033820a800ce0c720033808b8144200270b7f0009c10640027006d0009c04dc002704150009c0e7c0027076f0009c2274002708cb0009c00cc002701610009c18ac0027097d0009c1004002700130048c100c012304050048c10240123040d0048c2a1c012308950461400ce16fe0033836f800ce083200338036800ce026e0033820a800ce073e003383b7800ce113a0033829c800ce04b60033815a800ce08660033836d800ce080600338216800ce080a0033839e800ce081200338009800ce081a0033844a800ce11860a868014c2dfc005300eb0014c10640053006d0014c10540053089d0014c04dc005303b30014c12140053076f0014c20a4005300370014c2a34005305f30014c2744005306830014c280c0053011f0014c11541029001b85bf8006e026e001b80e88006e0ede001b80da8006e1196001b80db8006e0a76001b84c98006e0806001b82028006e0812001b829a8006e081a001b800d800a6035a00298014800ce094a00338437800ce163e00338313800ce118e0b648014c2dfc005301370014c1dbc005308cb0014c06dc0053088d0014c224c00530b1f04804006e16fe001b84c98006e0806001b82028006e0812001b82068006e0a76001b800d800a60c560029843782b4a00370b7f000dc232c00370465000dc106c00370145000dc261c0037088d000dc0adc0037089305694003616fe000d820a80036113a000d809b800360766000d824280036073e000d80e880036036a000d8203800360816000d846580036035e000d82aa80036001a001b80d28006e094a001b80488006e01d6001b804e8006e081a001b82048006e080a001b82018006e0802001b800d800a6015a00298311800a600ba00298014800ce0e5e0033806d800ce147a0033801981aea00530b7f0014c0ecc005301370014c1dbc005308cb0014c06dc005304190014c1c74005300290301402b616fe00ad81d9802b6026e00ad8465802b6036e00ad820b802b6079600ad8414802b6083600ad85b2802b6137a00ad8211802b60eb600ad806f802b6015e00ad80e08240a013b0b7f004ec04dc013b08cb004ec06dc013b0b2302c64006e16fe001b80758006e034a001b82aa8006e0766001b809b8006e082a001b81cf8006e089e001b84658006e036e001b844e8006e0832001b83108006e10ca001b800d802760862009d83bb8027611a2009d853480276109a009d808f80276131a009d80838181a01230b7f0048c0694012301af0048c10540123039f0048c22740123053b0048c0bdc0123064b0048c0174012308650048c0bd401230b6501384003616fe000d820d80036079a000d823280036082e000d81e580036035e000d854c800360aaa000d81d980036026e000d83b7800361196000d80db80036113a000d8414800360832000d820a80036001a009180368024601d60091832980246010e0091820180246080a0091820480246081a00918238802460b5a009182c680246120e0091806880246019e009183928024608be009185748024601160091809080f92010f0b7f0043c1b84010f04010043c10cc010f016103144003616fe000d837080036082a000d844e80036026e000d81d980036090a000d81cf800361196000d80db800361052000d817b8003605f6000d810480036086a000d842680036111a000d82018003601c2000d8202800360d76000d820480036019a000d806880036081a000d8481800360b4e04708004c2dfc001300050004c101c0013040b0004c113c0013056d0004c2104001308cb0004c06dc001308290004c1064001304150004c0714001300090006c0034010f001d0043c1674010f04990043c256c010f07210043c2564010f07f10043c1034010f06b50043c0664010f087f0043c1394010f04090043c20d4010f04050043c100c010f04010043c021c0123094d0048c09ec012302af0048c1ccc012306290048c0bf4012306cd0048c11ec0123067d0048c01b401230a130048c27c4012303190048c0c74012300750048c01cc0123018f0048c0604012305c30048c12d40123057f0048c19cc012301c10048c06f40961008785bf8021e0816008784ad8021e0abe008780e28021e0e42008782068021e0812008782028021e0806008782008021e0db60087835a8021e106a008782728021e10fe008783f88021e0932008783b78021e089e0087820c8021e010e00918010802460122009d83c48027608d6009d850c80276013a00ad80e3802b60d5600ad8038810ba013b0b7f004ec232c013b01b7004ec1054013b039d004ec1064013b006d004ec20a4013b002f004ec1acc013b0021004ec1dbc013b041b004ec11fc013b07d9004ec21c4013b07e1004ec1e94013b0085004ec22e4013b039502d540246059a0091821a8024611ee09a48043c2dfc010f08cb0043c06dc010f062b0043c189c010f08a90043c173c046d001d85bf80076038a001d80e8800760836001d81e680076082e001d81e58007608ca001d80d7800761532001d835a800760336001d8447800760842001d820e80076081a001d83c3800760ab2001d820480076139a001d82028100a001b0b7f0006c0714001b00050006c101c001b040b0006c232c001b01b70006c2274001b04190006c1054001b01d70006c0e7c001b01370006c0ecc001b000d000ec0074010f01af0043c053c010f014d0043c1674010f00230043c021c012307710048c09fc012302b30048c0c04012305590048c0e04012300170048c145401230a3d0048c1c7412c9) (ReplayFast.packedGroup 3 0x76f0009c06d4002704070009c102c002708cb0009c06dc002704190009c105c0027099b0009c028c002703f70009c006c0027006d0009c03ac002700290009c004c012300af0048c1034012304090048c108c012304050048c100c012304010048c0244017b04a5005ec02e4017b0627005ec00bc017b00bb005ec1ebc017b0033005ec1cc4017b08c1005ec1aec017b008b005ec280c017b00db005ec1c1c017b0815005ec198c0b7900b985bf802e602960b648048c2dfc012304190048c01b4012300eb0048c02bc0123040d0048c1024012304050048c100c012308cb0048c11940123041b0048c0514012309870048c2064012304330048402be16fe00af844e802be082a00af83c5802be026e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b844e8006e0832001b829d8006e05ee001b81048006e086a001b84468006e0806001b80708006e080a001b835d8006e1186001b82048006e0176001b82068006e125a001b84888006e1602001b843a8006e00760b148009c2dfc002700050009c00240027000d0009c10540027089d0009c04dc002703b30009c12140027039f0009c07440027) (ReplayFast.packedGroup 0 0x6e16fe001b83708006e026e001b820a8006e073e001b84658006e036e))))
def a15 : List (Nat × Nat) := [(4,0x32e87101f80e104f01f40e202f), (6,0xcba1c407002b013c07d03c81c405e021), (9,0xcba1c407e02780fa07903880bc03e010), (13,0x7101c00ac04f01f40f207101f00b003c010), (14,0x7690e203840fa07803880bc050021), (25,0xe202000fa06c030815403e019), (67,0xbf40b104f00a003c010), (78,0x35887101c007d03c81c405e011), (86,0x34419743880a9050027413207d03c81c40d8011), (92,0x1c406482a413a099)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x499000dc20bc0037035f000dc15640037013b000dc02c400370471000dc103400370409000dc101400370403000dc23dc003707df000dc006c00a70053004ac039c012b03b9004ac0254015f002f0057c00cc015f07310057c22f4015f05210057c02cc09a5009585bf8025607720095807380256059a0095820480256080a0095820180256086a0095846580256036e0095820b802560796009584148025608360095814b802560e9a009584de802560172009583ad802560846009580e08025601ba09028029c2dfc00a700b10029c04ec00a704070029c102c00a707f10029c156400a700210029c1dbc00a7044f0029c232c00a701b70029c106400a7047f0029c014c012b0575004ac15a4012b04c1004ac03fc0bcd005385bf8014e059a005382388014e081a005382048014e080a005382018014e086a0053847b8014e0042005380e88014e036a005384658014e034a005382528014e0ede005382038014e0816005380db8014e082a005380318014e09aa0053803e8014e01020053807f8014e1402005382df8014e052e005383a68014e16ca0422800dc2dfc003708cb000dc06dc00370419000dc030c00370691000dc0fac0037063b000dc119c0037048b000dc014c11310013829d8004e0026001b817e8006e0ba206288009c2dfc0027044f0009c232c002701b70009c11940027041b0009c1054002705550009c1674002704990009c20bc0027035f0009c08dc002705590009c1fc40027013b0009c0514002709870009c11c4002703310009c1034002704090009c1014002704030009c23dc002704350009c1a6c002709010009c1a44002706950009c1e34002700950009c2cec0027047d0009c0e340cad000d85bf800360012000d80e880036036a000d800280036080e000d8205800361196000d80db80036113a000d8414800360832000d820a80036073e000d809b800360766000d824280036001a001380098006e034a001b804e8006e094a001b82068006e0812001b82028006e0806001b82008006e003600af8370802be086a00af8036802be01d600af8015802be016200af81fb802be0f9600af8211802be012200af8310802be017200af8311802be017600af82d2802be118200af8426802be012e00af8575827fa012f0b7f004bc2274012f0415004bc1e2c012f03b3004bc20a4012f0419004bc2294012f0a03004bc04440bf5009185bf802461196009180db8024601860091800b829a200570b7f0015c10540057089d0015c04dc005703b30015c12140057039f0015c232c005701b70015c10640057002b0048c036c01230a3d0048c1b44012306bb0048c1af4012303a70048c04440ac5002b85bf800ae0eee002b8426800ae089e002b8218800ae0ede002b8465800ae036e002b820c800ae0e5e002b8575800ae0e3a002b8301800ae005609fe800dc2dfc00370009000dc004c0037009d000dc103400370409000dc101400370403000dc1004003701d1000dc06d400370005000dc232c003701a5000dc12940037000d000dc10540037089d000dc04dc003703b3000dc12140037076f000dc101c0037040b000dc06dc0037041b000dc0f3400370829000dc10640037099b000dc0084003700b1000dc0fdc00370603000dc108c0037001b0048c01b4012300eb0048c1e2401230b750048c2764012306970048c1f2c012304270048c10bc012301cf0048c1a840123017f0048c0244012f01cb004bc02bc012f00cd004bc187c012f0a1d004bc025c019f01bd0067c1dac019f01490067c0504019f01770067c033c01a309750068c211c01a3084b05164033e02ea00cf80c8805f2012f0b7f004bc0ecc012f076f004bc232c012f01b7004bc2274012f0829004bc106c012f0419004bc105c012f0415004bc1c94012f00bd004bc2dec012f00c1004bc025c0bf500cd805d80336006600bc8057c2dfc015f08cb0057c106c015f04170057c04fc015f00af0066c05b4019b00c50066c1d8c019b01850066c212c136500c585bf8031602de00c580b8821b2017b0b7f005ec0ecc017b0415005ec0e7c017b089d005ec1064017b0417005ec2304017b0725005ec1c1c017b008d005ec1cc4140500af85bf802be027e00af844e802be08ca00af820d802be082e00af820a802be16ce00af8332802be109600af80de802be102e00af8392802be032e00af80ea8127201230b7f0048c10540123089d0048c04dc012303b30048c12140123039f0048c13cc012308c30048c1da4012307070048c049c13dd001b85bf8006e0012001b80098006e013a001b82068006e080e001b82058006e000a001b80068006e026e001b84cd8006e07ee001b82118006e0766001b820c8006e0ede001b84658006e036e001b80108006e0c06001b844e8006e082a001b83c58006e0162001b82048006e080a001b82018006e03a2001b80da8006e034a001b82528006e0362001b82428006e073e001b821a8006e00360091836f80246017200918402802460dca0091839880246017600918460802460d760091806d802460e0e00918452802461406009184d38133a00370137000dc266c00370829000dc06b4003700c3000dc0a0400370719000dc036c003700e7000dc049c0ed1001385bf8004e000a001380048004e001a0013809b8004e03a2001383b78004e036a001384658004e036e001380098006e00360091832980246010e0091820180246080a0091820480246081a009182c6802461602009185178024600520091801d80246012200af8252802be03ee00af805c8079201230b7f0048c232c012304650048c106c012301450048c261c012305390496400ee16fe003b820a800ee113a003b809b800ee0766003b8242800ee1196003b80db800ee15da003b820c800ee0ece003b8453800ee090608948014c2dfc0053089d0014c10540053078b0014c10640053006d0014c0ecc005301370014c0e7c0053076f0014c232c005301b70014c20a4005304170014c2744005305f30014c04841265) (ReplayFast.packedGroup 3 0x559000dc11c40037040d000dc102400370405000dc100c003708cb000dc11940037041b000dc2224003708a9000dc10cc0037014504c34004e16fe001380e88004e036a001382038004e0816001384658004e036e0013820c8004e0a76001380098006e034a001b82528006e0036005383708014e05fa0053817b8014e086a005384398014e0932005384318014e0276005380588014e00ba005382018014e02da005384328014e0602005381388014e080a005385b28014e08120053817a8014e145e005382068014e0b020ae4800dc2dfc003701d1000dc06d4003708cb000dc0694003704a5000dc1dbc00370407000dc102c003701b7000dc106400370415000dc155400370021000dc16740037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f83f8800fe0cf6003f8075800fe0832003f8036800fe03a2003f83b7800fe036a003f8465800fe036e003f8414800fe0836003f820a800fe094a003f815f800fe0866003f80a2800fe1202003f81ce800fe005e003f8019800fe117a003f85ad800fe084e003f842d800fe0a3a003f8398800fe0222003f801f8014e072e0456800dc2dfc0037) (ReplayFast.packedGroup 1 0xfe16fe003f82aa800fe0932003f83c3800fe105e003f82ac800fe08e2003f8206800fe0812003f8202800fe0806003f8205800fe089e003f8218800fe0276))))
def a16 : List (Nat × Nat) := [(6,0x32e87101f809e03e81e40e202f), (9,0xcba1c407002b013c07d03c01c405e02c), (13,0xed46af2aa8710050010), (20,0x6b10e201f40f207103080bc05a01d), (21,0xd5e1c407001f40f207103000bc05a011), (29,0x6b10e201f40f207103080b4040019), (31,0x34387101c00ac05401f40f007101780b403e01c), (72,0x38808003e81d00d806101780b403a011), (75,0x1c08d5e1c404001f40f206102c01500a0020), (94,0xd5e1c404001f40f206a03301900c205802a00f804001f), (98,0x4001fe0cf066832418a0b7), (102,0xd5e1c404001f40f206c03501980c806101f008003e019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x318381800c6005e003183ff800c6105a003182c2800c60a86003182e4800c60b9a003180948203a002b0411000ac1564002b0471000ac102c002b07f1000ac113c002b040f000ac03cc002b069f000ac11fc002b042f000ac071c00e1001185bf80046083200118036800461196001180db8004612160011801b800460ede0011820a8004615ce0011800d8004614820011825d8004601020011833480046103a0011800880056006204688009c2dfc002704190009c01b4002704110009c1dbc0027044f0009c15b40027040f0009c232c002701b70009c106c002703cd0009c105c002703cb0009c1194002701af0009c2a64002706b50009c1c0c0027069f0009c179400270013000ac15a4002b09ab000ac2be4002b0131000ac01140a2d001385bf8004e0ede001384658004e036e001384218004e082a001385b58004e009606928006c2dfc001b04150006c0e7c001b00090006c1044001b05590006c11c4001b040d0006c1024001b04050006c100c001b04070006c102c001b055f0006c0744001b076f0006c06d4001b00050006c113c001b08cb0006c06dc001b089d0006c0bfc001b06ed0006c10d4001b06dd0006c0034002704310009c1554002703f70009c04f4002703590009c004c002b01a5000ac02c4002b0021000ac28e4002b04a5000ac1f7c002b02cf000ac02e4002b046d000ac02ec002b04d3000ac243c002b0051000ac01f412cd001385bf8004e089e001382088004e0ab2001380068004e08620013809e8004e08e2001382068004e0812001382028004e08060013821a8004e0dda0013820a8004e073e001383b78004e1196001380db8004e113a0013820c8004e0472001384c98004e01c2001385908004e0a16001384618004e1202001383898004e0d2a08c48006c2dfc001b04110006c157c001b05590006c11c4001b040d0006c1024001b04050006c100c001b04350006c1b74001b06ed0006c113c001b056d0006c105c001b03cb0006c1194001b041b0006c003400270013000ac076c002b0aa5000ac2a74002b09a502374004e16fe001382278004e0ada001380068004e0042001380138004e0822001382ac8004e08e2001382068004e0812001382028004e08060013821a8004e0dda0013820a8004e073e001383b78004e1082001382078004e1196001380db8004e08360013820c8004e082e0013800980056059e0015827280056150600158540800560d3e0015850580fea00270b7f0009c10540027039f0009c1044002705590009c1dbc0027044f0009c15b4002708410009c232c002701b70009c2274002708290009c1064002704170009c00dc002709a50009c21fc002703fb0009c040c002706990009c139c002705690009c1204002704850009c018c00270b790009c0e64002703b70009c1484002709b9049c4003616fe000d8208800360ab2000d823880036081a000d820480036080a000d8201800360836000d820c80036082a000d811c800361326000d8306800360cda07028004c2dfc001301d10004c1dbc001301b50004c0014001304070004c102c0013044f0004c232c001301b70004c20a4001304190004c0024001b000d0009c004c002b0787000ac03ac002b082f000ac1564002b055f000ac1fc4002b0471000ac1574002b0431000ac1034002b013b000ac1024002b0405000ac100c002b0401000ac00fc002b01a5000ac02c4002b04a5000ac014c002b094d000ac290c002b0511000ac1924002b0521000ac1474002b0095000ac1264002b00a7000ac0abc002b00af000ac11fc002b0393000ac1154002b0a45000ac03f4002b0085000ac160c002b0a37000ac0c54002b0469000ac02e4002b00150059c294404f500af85bf802be01d600af83b7802be119600af80db802be083200af834b802be098200af84ae802be01fa09308053c1264014f041b0053c1064014f047b0053c030c014f068702704025616fe009580d280256082e009581e58025608ca0095820d80256035e009584328025600ba0095831180256137a009583188025607820095839d802560e16009580a4802560f5608468029c2dfc00a7044f0029c10c400a700b10029c04ec00a7076f0029c232c00a701b70029c106400a705550029c008400a706970029c11fc00a704550029c047c14d9003f85bf800fe001a003f8002800fe0012003f8009800fe0f0e003f8417800fe0ab2003f8238800fe081a003f8204800fe080a003f8201800fe0802003f8203800fe0816003f8227800fe0862003f809d800fe0fe2003f833d800fe01d6003f83b7800fe1196003f80db800fe082a003f8043800fe0aaa003f824c800fe0036003f8519800fe007e0053802980256005e0095801980256117a0095803980256012a00a782d88029e15ea03ec8039c105400e7002f0039c1dbc00e704190039c0e6400e703970039c137400e700730053c01dc014f054503464025616fe00958227802560f0e00958417802560fe20095823f802560932009584658025602c200958414802560276009580758025600660095820a80256005e0095820c802560ab2009581ce802560ede009585ad80256049e009582cb8025607fa009580db802560cf60095800d802561466009580ff802560ada009583c28025610820095820d80256082e009583988025610760095828e8025616e60095841c802560496009580e080256012a00a780d18029e10b200a780b68029e014e00af8260802be020204d28053c2dfc014f01d10053c0f2c014f01bb0053c029c015f02510057c0314015f071f0057c128c015f017703a04025616fe00958227802560fe20095823f8025601d60095820c8025600da009583b7802561196009580db80256082a0095838e802560b6e00958031815a200a70b7f0029c232c00a701610029c07fc00a704170029c0f2c00a704650029c106c00a701f10029c231c00a709bd0029c18c400a703c10029c1d6c00a7073b0029c1c2c00a707730029c052400a701410029c1eac092d) (ReplayFast.packedGroup 3 0x3181e5800c608ca00318018800fe03b6003f854f800fe130a003f8552800fe035e003f80088080200630b7f0018c104400630ae70018c006c006304190018c01b4006304150018c0e7c006305590018c07440063044f0018c15b4006308410018c232c006301b70018c2274006300130018c1794006300110018c00c4007f0161001fc0804007f04e5001fc217c007f03fb001fc07cc007f082d001fc00bc007f0543001fc1714007f064d001fc15a4007f0397033f400c616fe0031820a800c6073e00318238800c6081a00318204800c6080a00318201800c60ede003180da800c6089e003182b6800c61196003180db800c6113a0031820d800c6083200318252800c6086600318306800c61202))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa330008c0044007f001b001fc11fc007f005f001fc0384007f050b001fc1e6c007f08c3001fc02340e25003185bf800c6001a00318004800c60822003182ac800c608e200318206800c6081200318202800c6080600318002800c6080e00318205800c611960031800a800c615ce00318043800c616fe00318208800c60836003181e6800c6082e) (ReplayFast.packedGroup 1 0x230b7f0008c04f4002304150008c0e7c002304110008c1fc4002305590008c1dbc0023044f0008c232c002301b70008c2274002304190008c105c0023))))
def a17 : List (Nat × Nat) := [(4,0x19743880fc04f01f40e202f), (6,0x32e87101f809e03c81c405e02c), (8,0x6af0e203f00f8079038818405e02d010007c03a010), (9,0x35787101f80e104001f00f207101780b404201f), (10,0x34387101f80e103e01c40de02f), (24,0x65d0e203f01c209e03c81c405e010), (57,0x3811abc38807503881b00c202f016808003e019), (74,0x5d20e2035815209e030808403c011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d30009c0044002704310009c04d4002700cb0009c293c002700b10009c1f7c0df9001185bf8004608ca0011820d8004615460011830980046134a046e8006c2dfc001b00090006c1044001b05590006c11c4001b040d0006c1024001b04050006c100c001b04010006c101c001b040b0006c1574001b037b0006c2374001b07f10006c157c001b076f0006c113c001b08cb0006c06dc001b08290006c1064001b000d0008c01b4002300130008c10c40023013d0008c0044005b00b10016c1f2c005b047f0016c28fc005b00fd0016c03fc005b05050016c25740975001185bf800460026001182038004608160011822780046001200118208800460fe200118006800460096001182ac8004608e2001182068004608120011820280046080600118002800461196001180088021a00270b7f0009c0034002704150009c0e7c002700090009c1044002705590009c11c40027040d0009c1024002704050009c100c002704010009c101c0027040b0009c15740027055f0009c105c002703cb0009c11940027041b0009c0054002700310009c004c005b07530016c00b4014f00a70057c076c015f0aa50057c2a74015f02b10057c022404f900a785bf8029e005a00a780048029e080e00a782058029e001a00a7800a8029e006200a780098029e0ea600a7820c8029e00da00a782088029e0ab200a782388029e081a00a782048029e080a00a782018029e080200a782ae8029e0abe00a783b78029e089e00a782b68029e108200a784658029e036e00a7844e8029e082a00a782f28029e014e00af8158802be09ca00af842f802be07f600af813e802be0ffe00af852e802be037600af8055802be063600af80c6802be015e00b384ae802ce142200b3825d802ce038600b38098802ce07b600b384d5802ce037a00b38240815a2015f0b7f0057c1064015f006d0057c232c015f01b70057c20a4015f03910057c1414015f067f0057c04bc015f00850057c1eec0ad100a785bf8029e001a00a782038029e001200a7800a8029e083200a782f28029e005a00a782058029e006200a780098029e0ea600a780e88029e036a00a780028029e119600a780d28029e094a00a780368029e082a00a781cf8029e082200a782ac8029e08e200a782068029e081200a782028029e080600a782008029e0aba00a782af8029e089e00a782b68029e108200a7844e8029e011200a7813e8029e10fe00a780a78029e07f600a780818029e15ee00a78053802be084600af849a802be126e05208044c2dfc011304190044c01b40113076f0044c232c011301b70044c20a4011304170044c1054011306cd0044c2044011304bb0044c0224015f06b304ae400b616fe002d8203800b60816002d8004800b6001a002d800a800b60062002d8009800b603a2002d80da800b6000a002d8465800b6034a002d8252800b60832002d8036800b60822002d82ac800b60ede002d8227800b60ada002d80db800b60836002d81e6800b6082e002d81e5800b6113a002d8232800b6082a002d80d7800b61532002d80ed800b60e06002d82f2800b6015e002d8158800b610be002d813e800b6005a00b3825d802ce026200b3849c802ce135600b382a1802ce090205688016c2dfc005b041b0016c0f34005b04650016c105c005b03cb0016c06bc005b0a990016c076c005b04190016c01b4005b05590016c11c4005b040d0016c1024005b04050016c100c005b04010016c1574005b037b0016c2374005b055f0016c232c005b01b70016c20a4005b095d0016c00b4016705050059c03f4147d00af85bf802be082a00af8081802be083200af820d802be079a00af8232802be082e00af81e5802be035e00af854c802be03b600af82f2802be00da00af81cf802be0ab200af8238802be081a00af8204802be080a00af8201802be080200af8203802be081600af844e802be035a00af857b802be0e4600af8053802be084600af849a802be126e05208053c2dfc014f041b0053c0f34014f04650053c105c014f03cb0053c2a64014f01db0053c1064014f006d0053c1dbc014f08cb0053c06dc014f04150053c0624014f013f0053c1994014f04f50053c072c014f01a90053c2b8c014f05c502b44004e16fe0013820c8004e00da001382088004e0ab2001383b78004e089e001382b68004e1082001384658004e036e001380108004e0f120013825d8004e00fa001380408004e0262001380098029e014e00af81fd802be026600af803d82a12014f0b7f0053c1044014f05590053c11c4014f040d0053c1024014f04050053c100c014f04010053c232c014f01b70053c1054014f04e50053c014c014f0a190053c1edc014f053d0053c1e94014f05430339401e60ab20079803d82a1200a70b7f0029c21fc00a704e501364004e16fe0013820d8004e079a0013820b8004e0796001382328004e035e001380098014e03b60a988025c1064009704150025c038400970ae70025c18cc0097047f0025c01e408a9001185bf80046080e0011820580046089e00118208800460ab20011821880046027a0011820a80046073e0011823880046081a001183b780046113a0011820c80046082e001182aa8004607ee00118211800460022004b806d8012e09ce004b81da8012e08aa004b84618012e011a004b803b8012e0a8a0a028008c2dfc002300110025c1044009705590025c11c40097040d0025c1024009704050025c100c009707f10025c0744009701b50025c113c009708cb0025c11fc00970ae70025c00fc009700450025c1294009702010025c02e403e5004585bf80116119600458232801160836004580a280116130e0045821982402007f0b7f001fc113c007f07f1001fc11fc007f013d001fc1064007f006d001fc1054007f039f001fc0dec007f08dd001fc1564007f076f001fc232c007f01b7001fc2274007f0843001fc00bc007f00bb001fc2dac007f0729001fc15a4007f0073001fc2bec007f03df001fc280c007f0813001fc01f40c71) (ReplayFast.packedGroup 3 0x7f10018c1dbc0063044f0018c232c006301b70018c1054006300210018c1e24006304bb0018c28640063026d0018c01f4006300810018c296c006307a50018c1424006305850018c0e9c1171002d85bf800b6089e002d82b6800b61082002d820f800b60c26002d8232800b60836002d8551800b60ba2002d8208800b61196002d80db800b61002002d800d800b60402002d82e7807ca00270b7f0009c0024002704070009c102c0027044f0009c15b4002708410009c00340027041f0009c218c002703fb0009c1744002704110009c1564002704710009c1034002704090009c1014002704030009c157c002700050009c232c002701b70009c0bfc002706ed0009c10d4002702390009c1b740027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8238800b6081a002d8204800b6080a002d8201800b60802002d82ae800b60abe002d8232800b60836002d820a800b61546002d8309800b60e46002d8016800c6006200a783a98029e056200a7813e8029e073a00888018c2dfc006304190018c01b4006304110018c1564006304710018c1034006304090018c1014006304030018c10040063) (ReplayFast.packedGroup 1 0x2d85bf800b6089e002d82b6800b61082002d820f800b610c6002d81fd800b60ba2002d8208800b60ab2))))
def a18 : List (Nat × Nat) := [(6,0x19743880fc04f01e40e202f), (8,0x2e81698aa81c407c838403e011), (9,0x19743880fc04f01c405e02c), (22,0x1abc3880fc07082780f807803700bc05a028), (31,0x3b51abc38807903881900c202f016808003e019), (34,0xbf41c404880a0038018), (37,0x3a01bb438807903880bc05a029), (41,0x7101fe0fc07081f0038018), (60,0x3b51abc38817e08f02000fe07903880f804001f), (68,0xba45540e202780dc03801780b404402000e8064024011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7330023c0aa4008f04090023c001c008f09d50023c1034008f05ef0023c2b0c008f04710023c22cc008f00930023c2814008f038f0023c0e34008f07750023c21f4008f006704034000616fe000180e2800060a7600018227800061196000180db80006082a0001801880006113e000180a780006029a000180008011e008e005d844d8017600ba0095815b802560c3e0095802f80256000e009583cf802560212009584558126a00bb0021002ec0ecc00bb0415002ec0e7c00bb076f002ec210c00bb0829002ec106400bb005d004ac00bc012b0ab7004ac2a54012b0007004ac2674012b0389004ac14a4012b0261004ac1cf4012b06dd01fe4017616fe005d8010801760766005d829d801760ede005d846580176036e005d820c80176082a005d812c80176050a005d8372801760506005d802f8017615aa005d821a801760db6005d8201801760856005d8202801760e7a005d820480176081a005d802e802560f4200958345802560bde009582f1802560d6200958035802560c6a087c802ec1dbc00bb0419002ec01fc00bb0081002ec143c00bb06b105454011e0b820047814a8011e0596004782068011e156e004782048011e133a004782028011e125e00478201810d200030b7f0000c0714000300310000c227c0003014d0000c053c0003053b0000c113c000308cb0000c06dc000304170000c1054000300470000c226c00030001002ec0adc00bb061f002ec1e7c00bb08ab002ec287c00bb0051002ec01f40fb9000185bf800060042000181d980006082a000181cf800060ede0001846580006036e0001844e800061086000184148000608320001801b8000600ba00018017800060bae0001855b800060702000183d68000612a60001854a80006000e000184ce800060002009582f4802560712009582948025604c20095819780256127e0440802ec2dfc00bb0021002ec0ecc00bb0415002ec0e7c00bb053b002ec1dbc00bb08cb002ec06dc00bb089d002ec105c00bb0259002ec0a1400bb06e5002ec0a0c00bb005f002ec2b5400bb0435002ec1b6c00bb0403002ec10ac00bb0405002ec1cf400bb0409002ec103400bb005d004ac1e84012b068b004ac25ac012b006b03584017616fe005d820680176113a005d820c80176082a005d804d801760242005d85668017612e205328023c2dfc008f03b30023c2274008f04190023c1054008f070d0023c0a54008f02cb0023c175c008f03810023c1eb4008f05e90290400c616fe003180d7800c600ae0031802a800c60e120031814a800c610be02ca8006c2dfc001b00090006c0014001b04070006c102c001b041b0006c0f34001b04170006c0f2c001b04650006c0094001b000d0018c00c4008f01db0023c04e4008f09850119400c616fe0031829d800c61196003180db800c600620047810e8011e03c20047811a8011e0de6004781198011e0db6004783848011e086a004783f78011e0806004782028011e0812004782068011e15a2004785698231a00630b7f0018c00b40063076f0018c232c006301b70018c2274006304650018c106c006304170018c1054006301450018c0594006309870018c1704006309550018c1c340063035d0018c0cb40063040d0018c292c0063005f0018c1024006302950018c1014006309830018c100c006309130018c10d40063092f05a4400b616fe002d80d7800b61212002d838480d72004b0b7f0012c14ec004b02f90012c21dc0c51000d85bf80036038a000d820a80036073e000d829d80036089e000d846580036036e000d820d80036079a000d820b800360796000d823280036001a002582ce80096004a002d80ed800b6130a002d8552800b6153a002d810e800b603c2002d811a800b60de6002d83f9800b60c4e002d836d800b61136002d8294800b60a46002d8017800b60fde002d802f800b60b5e002d855c800b60fce002d8084800b600ce049a8012c2dfc004b01c50012c004c004b07fb0012c21dc004b07090012c08ec004b014f0012c05340049001385bf8004e038a0013820d8004e079a0013820b8004e0796001382328004e11160013846a8004e0ee2001384c28004e153a00248006c2dfc001b044f0006c15b4001b08cb0006c06dc001b041b0006c0f34001b04170006c0f2c001b089d0006c1194001b08290006c1064001b04150006c06bc001b0a990006c1c24001b06b50006c076c001b09550006c08d4001b062d0006c261c001b032d0006c017c001b05dd0006c23bc001b04730006c1a64001b004702b24002616fe000983b780026036a0009800280026080e0009820580026089e000982b680026108200098207800261196000980db80026082e000981e58002610520009820c80026082a000980e8800260012000d8208800360ab2000d82af8003608e2000d82ae80036081a000d820480036080a000d8201800360802000d80068004e083e001382e88004e10c6001382528004e0d3e001381fd8004e036200138009800b600da002d8016800c608620031809a800c60062005d852c801760162005d83a98017600ba0095852e8025613860095813e802560dfe0095804a8029e056200a783788029e137a00a7805c8029e0faa0422804ac2dfc012b0419004ac01b4012b0829004ac1054012b076f004ac270c012b06ff004ac232c012b01b7004ac1f8c012b05a1004ac0fcc12b9005d82e8801760822005d82ac8017608e2005d8206801760812005d8202801760806005d820080176082e005d80d78017600ba0095804a8029e10ca00a7813e8029e079e00a781e88029e078208508018c2dfc0063044f0018c15b4006308410018c107c006308630018c0fec006304110018c15640063040f0018c1a7c0063002d0018c10c4006301350018c10640063006d0018c0dec006308dd0018c232c006301b70018c1054006308010018c006c006305550018c032c006305c90018c1a4c0063047d0018c1ca4006303910018c1374006300770018c04bc006300850018c1f441021) (ReplayFast.packedGroup 3 0x8c8800cc2dfc003301ad000cc06d400330417000cc0f2c00330465000cc106400330743000cc2a840033032b000cc0d6c00330ac1000cc006400870043002ec01a400bb007f04fe4011e16fe004780168011e113a004784aa8011e0e1a004781ae8011e13e60047809c8011e151a0047808d8273a00030b7f0000c0034000303b30000c10540003039f0000c00140003053b0000c00240003076f0000c06d4000304070000c102c000308cb0000c06dc000308290000c106c000304190000c0004008f06e10023c0be4008f03e30023c1bd4008f02dd0023c0bec008f06d70023c10d4008f07090023c017c008f084d0023c0ff4008f04030023c06bc008f014f0023c0534008f04050023c09c4008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b70021c2274008709550021c1c340087035d0021c27cc008701390021c046c0087012104b34006616fe00198016800660042001981d9800661196001980db80066082a001980238006602c60019800c8010e02720043853a8010e081a004382048010e080a004382018010e086a004382938010e00be0043856a8010e123a0043808d8010e0242) (ReplayFast.packedGroup 0 0x870b7f0021c00b4008700210021c10540087039f0021c232c0087))))
def a19 : List (Nat × Nat) := [(0,0x65d0e203f01c209e03e81e405e02c), (4,0xcba1c407e02780e202f), (6,0x65d0e203f013c07d03c80bc058010), (9,0x76b0e203f01c20ac04000b0040010), (12,0x35787101c00ac03e81e40e002f016007c03a011), (18,0x71015809e03800b003c010), (22,0x7101c00ac03800b004201f), (24,0xe20384158070016008403e011), (33,0x35787101e00e005601f40f207001780b003e011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76f0034c113c00d308cb0034c06dc00d308430034c20a400d304150034c1fec00d309550034c1df400d300430034c06bc00d3014f0034c053400d3095b0034c09e400d302ad0034c0e7c00d303b30034c1b3400d300170034c0e0400d30a370034c27c400d305930034c01d400d303910034c1e3c08d1005d85bf80176008e005d846580176036e005d820a8017600ba0069843b801a60e12006980b1801a60b2e006980ee801a6040a006980d7801a60f2e00698103801a60db2006981d0801a600be006983f7801a6029a0069856d810b200bb0b7f002ec011c00bb044f002ec255400bb0213002ec05440085004785bf8011e1196004780238017611b2005d83c48017600ba00698384801a602c6006980b3801a6035e006980a7801a6029a00698439801a600c20069803f801a6056a0069829c801a60db60069815f801a6085a0069839e801a200ff000705ac401a616fe00698465801a6036e0069820a801a6073e0069820c801a600da00698414801a6005e00698359801a60f120069836f801a60b3a00698010801a611b200698456801a615ba0069815e801a60a7200698219801a6109a0069836d801a6080600698216801a6080a00698204801a6081a00698238801a600d2007f803e801fe0102007f8357801fe0f4a007f8380801fe0a7a007f83cc801fe103e007f82fa819ca00d30b7f0034c008400d3076f0034c232c00d301b70034c106400d304150034c28dc00d306a90034c279c00d304690034c018c00d300770034c003c00d3048903e24018611b2006182958018604ca0061839e8262200bb0b7f002ec011c00bb0789002ec008400bb044f002ec232c00bb01b7002ec105400bb05c1002ec1fec00bb0955002ec1c3400bb040d002ec15bc00bb0043002ec102400bb01af002ec053c00bb014d002ec101400bb095b002ec1dec00bb0269002ec100c00bb039f002ec0ecc00bb0a6b002ec100400bb06db002ec10b400bb0051002ec020400bb0b47002ec018413cd005185bf801460042005183b7801461196005180db80146146e005184f88014600ee09e68023c2dfc008f08cb0023c011c00a308770028c1c2400a301630028c059c00a301af0028c053c00a3014d0028c017400a308730028c014400d3041d0034c08b400d301f10034c22a415b9005d82cb8017603f2005d84be8017615ba052a8028c2dfc00a304190028c01b400a3076f0028c232c00a301b70028c014400bb05cf002ec017400d303890034c0e2c00d301df0034c14e400d306db03f74017616fe005d81c0801760832005d801b801760766005d820a80176073e005d846580176036e005d8421801761052005d821c80176087e005d821e801760f26005d81fc80176022604ca8028c2dfc00a304190028c00dc00a303b30028c105400a3039f0028c01b400a3076f0028c06d400a308cb0028c06dc00a308290028c252c00a301e90028c079c00a301ef0028c290400a3005f0028c0e2c00a30ae10028c271c00a305ff0028c167c00a3059b0028c036400a3010f0028c044408c5004785bf8011e089e004784658011e036e004782e08011e12aa004782068011e0812004782028011e0806004782008011e00860047841a8011e029e004780a68011e1292004783138011e0b9e062a8021c2dfc0087056d0021c232c008701b70021c106c008703cd0021c105c008703cb0021c119400870a990021c1ad4008701db0021c1f340c59000185bf800060012000183b780006000a0001820380006081600018227800060ada0001846580006036e000184218000608320001820a8000600020043830b8010e08220043817f8010e0652004383768010e10ee004383848010e02c6004382ac8010e0472004380d78010e0666004382388010e0042004381cd8010e00be004382068010e0812004382028010e08060043821a8010e0dba004381fe8010e0032004381b08010e0d36004383a68010e0d0a004383488010e0d2a004384648010e0bde004382f18010e011e004384938010e08b6004384fc8239a00330b7f000cc104400330559000cc11c40033040d000cc102400330405000cc100c00330435000cc1bb40033014f000cc0534003309a501674000616fe0001800480006000a0001820380006081600018227800060ada000184658000600020019800c8010e00860047817c8011e05fa004780b3821ca00870b7f0021c00340087044f0021c15b4008708cb0021c06dc0087002d0021c1674008704990021c20bc008707810021c0d7c008705590021c1c24008701630021c11c4008703310021c1034008704090021c1014008704030021c23dc008704350021c1a6c00870a6f0021c1a440e99001985bf80066038a0019800c8010e07e20043843980bf200330b7f000cc07140033000d000cc232c00330031000cc12640033089f000cc1e040033014f000cc053400330163000cc0a5c003302cd000cc0cc400330007055b4003616fe000d8465800361016000d843b8003602ce000d8439808da00030b7f0000c00140003053b0000c0024000304070000c102c000308cb0000c06dc0003000d0000c069400030001000cc0064008706e10021c0be4008703e30021c0bdc008706f50021c10d4008707090021c0fbc008701390021c100c008704050021c10240087040d0021c298c00870ac503784006616fe001981d9800661196001980db80066113a0019820a80066004200198016800660b3a0019800c8010e0086004783848011e02c6004780238014602720051853a80146081a0051820480146080a0051820180146086a00518293801460e9a0051802f8014615aa005185b08014601760051800380146114e005183308014600a208c88023c2dfc008f08cb0023c058c008f00210023c06dc008f04170023c1054008f058d0023c0d8c008f032b0023c0b24008f040d0023c017c008f0ad50023c152c008f04090023c0a4c008f04050023c1e7c008f04030023c22ac008f0a1f0023c10d4008f00510023c01f41191) (ReplayFast.packedGroup 3 0x6a9002ec132c00bb039103ac4011e16fe004784658011e008e005d802e801a600d200758384801d602c6007580b3801d6035e007580a7801d6029a00758439801d600ea008f801c8023e054e008f83738262200730b7f001cc10540073039d001cc2364007306e1001cc10640073006d001cc1dbc007308cb001cc06dc00730843001cc20a400730017001cc28c400730381001cc14e400730433001cc0bbc00730779001cc0b6c00730403001cc0ecc007306cd001cc101400730593001cc28dc00730409001cc0e4400730393001cc10340073095d001cc11a4007306a9001cc00e4011f00630047c20ac0bf900758137801d60c4a09888034c2dfc00d3005d0034c011c00d304190034c01b400d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x417002ec105400bb05c1002ec1fec00bb0955002ec1c3400bb040d002ec10c400bb0409002ec242400bb0405002ec167400bb0499002ec100c00bb082f002ec288400bb03b3002ec04e400bb0a4b002ec047c00bb0121002ec048c00bb0637002ec26a400bb0b55002ec153400bb0a03002ec1c9400bb0a8d002ec022c00bb092b002ec011400bb) (ReplayFast.packedGroup 1 0xbb0b7f002ec106400bb006d002ec1dbc00bb01b5002ec113c00bb08cb002ec06dc00bb089d002ec20a400bb))))
def a20 : List (Nat × Nat) := [(0,0xcba1c407e027805e02c), (6,0x71015807d03c01c0058010), (12,0x1c407e03841580a103e00b003e011), (28,0x1c407c02a013c07d03800bc05a02000f0074032011), (33,0xe806ed0e203c01c20a003e81c005e02d), (35,0x35787101c209e03e81c005e02d), (40,0x74037695f8aa81c409700bc05a02000f8064022004), (46,0xd5e1c407e03c01c007d03800bc05a01f), (48,0x1c4054027013002f0168070030011), (63,0x71005e02d014807c032011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8cb0000c06dc000308290000c1064000304150000c0024000300010007c01b4001f000f000bc185c002f0411000bc21dc002f0709000bc058c002f0559000bc157c002f07f1000bc06bc002f0471000bc1034002f0409000bc1014002f0403000bc00f4002f0039000bc10c4002f00170023c1e24008f00210023c0e74008f002f0023c01fc008f06b30023c1d5c008f04330023c296c008f06dd0023c243c008f03fd0023c01f400a1001785bf8005e089e001782088005e0ab20017801c8005e0862001780d78005e0ede001784658005e036e001784548005e002e004785198011e02960200801cc2dfc007301af001cc053c0073014d001c400f6042e003d83a9800f6131202f0801cc104400730559001cc11c40073040d001cc102400730405001cc100c00730401001cc005c00730789001cc0b0400730a1904c44005e0822001784548005e045e0017856e807ca001f0b7f0007c102c001f08cb0007c011c001f000f000bc00f4002f004f000bc1c24002f0163000bc059c002f01af000bc21cc002f0017001cc25cc007302ef001cc156400730989001cc11c40073094d001cc103400730401001cc10240073040502014005e16fe001784658005e02ce001784398005e0e12001780d78005e02c6001783708005e0832001780368005e0ede0017844e8005e00ea0017800b800e60de20039801c8016e05d2005b81768016e0866005b809c8016e109a005b82018016e1512005b82028016e081a0408801cc2dfc007308cb001cc06dc0073038b001cc262400730b6103754005e16fe001780d78005e0dc20017801c8005e002e005b82ca8016e0866005b809c8016e1592005b82018016e081a005b820481012002f0017002dc106400b70989002dc13b400b706eb002dc047c1239004f85bf8013e007a004f80238013e089e004f844e8013e12aa004f818f8013e0efa004f85218013e1442004f824c8013e00b6091e801ec2dfc007b0047001ec232c007b003d0027c21dc009f01670027c18a4009f08730027c01d40429003d85bf800f60dc2003d820c800f600da003d8227800f60ada003d8465800f6036e003d820d800f6082a003d84aa800f60426003d8306800f60ba2003d844b800f603b6003d83c0800f600be003d84e282d52001f0b7f0007c1064001f006d0007c102c001f044f0007c232c001f01b70007c20a4001f04150007c0174001f07090007c058c001f01af0007c01a4001f07890007c003c007b0973001ec1564007b055f001ec1fc4007b0471001ec10c4007b040d001ec1024007b0405001ec100c007b0021001ec0e74007b002f001ec01fc007b06b3001ec10cc007b0889001ec1b74007b0a5b001ec0ff4007b090f001ec01f400a1002185bf80086080a002182018008611b2002183a680086154e00218219800860e7a09888007c2dfc001f08d90007c232c001f005d0007c059c001f08730007c1c24001f01af0007c058c001f076f0007c2274001f04190007c1054001f03b30007c023c001f040d0007c1024001f04050007c100c001f00850007c00bc001f007f0007c10cc001f000f0010c24fc004308bb0010c1ba4004307f90010c1db4004301390010c1cc40043083305014003e16fe000f84658003e036e000f820a8003e073e000f820c8003e00da000f84148003e005e000f83598003e0042000f83b78003e115a000f836e8003e07fa000f80408003e146e000f83548003e0976000f82348003e13ce000f80318003e001e003d801e8013e009e0077803b8024e01320093827b8024e0972009381fc8024e12de0093831b8024e1352009384428024e0142009382248024e076204428040c10540103002f0040c01f4010300810049c1e940127053d0049c1e54095d008585bf802160f12008583a680216010a04328047c2dfc011f08cb0047c06dc011f0aab0047c29d40b19008585bf80216082a008581cf802160f12008580108021611b2008580d780216083200858036802160ede008580da802161196008580db80216113a008584c4802161382008584e38021608ea0085839e8021601b200858563802160102008580428023e0242008f82068023e0d8a008f82048023e0e5e008f85538023e0272008f8307825a200d30b7f0034c102c00d3005d0034c1c2400d301af0034c167400d308cb0034c059c00d308730034c058c00d308770034c113c00d3056d0034c01a4011f008f0049c08b4012709730049c1e14012701ff0049c22a40127054b0049c2b7403e1008f85bf8023e00ba008f843b8023e0de6008f83848023e035e008f84658023e02c6008f820c8023e00da008f83b78023e113a008f803a8023e118e008f80478024e0456009381138024e0866009384268024e0272009382018024e1512009382028024e081a04088047c2dfc011f04150047c00bc011f00750047c0ecc011f07090047c06bc011f08770047c1064011f006d0047c1dbc011f08cb0047c06dc011f005f0047c0e2c011f0add0047c2714011f0b5f0047c22a4011f08f50047c2ac4011f00bb0047c20cc011f091b005e401d616fe00758465801d602ce00758439801d602c60075820c801d600da007580db801d6082a00758200801d60a7200758201801d600be00758202801d6138a00758204801d6158e040c8034c2dfc00d308cb0034c102c00d3005d0034c059c00d308730034c1c2400d301af0034c058c00d308770034c1dbc00d301b70034c01a400eb0255003ac25cc00eb08d7003ac094c00eb08a90519401a60de600698205801a600d200758113801d608660075856f801d6080600758206801d6081204048034c2dfc00d303b30034c105400d3039f0034c106400d300370034c06b400d3006d0034c1dbc00d301b50034c102c00d308cb0034c06dc00d304170034c0f2c00d3089d0034c119400d308290034c017c00d3038b0034c2b3c00d309c50034c166c00d30ac70034c109c00d30aa10034c247400d301390034c048c00d305f30034c177400d303f90034c20541405) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x39f000bc0ecc002f0409000bc0cd4002f0485000bc1014002f00e1000bc26dc002f0575000bc100c002f0887000bc1aec002f06bd000bc022c002f0041000bc1b7c002f0037000bc19bc002f0b4d000bc17a40a41001385bf8004e038a0013820d8004e079a0013820b8004e0796001384658004e08ca001380d78004e13020013854c8004e110e001384478004e080a0013820681022001f0b7f0007c0714001f052f0007c106c001f03cd0007c232c001f04650007c105c001f00090007c1014001f04090007c1034001f04710007c2c2c001f088f0007c1564001f0a9f0007c06bc0025000985bf80026110e0009821b8002602b606f28000c2dfc000304070000c102c0003044f0000c15b40003) (ReplayFast.packedGroup 2 0xbc2dfc002f01d1000bc004c002f0499000bc1674002f01c5000bc1c14002f044f000bc15b4002f0841000bc232c002f01b7000bc106c002f03cd000bc105c002f03cb000bc2274002f0465000bc1064002f0415000bc2a64002f06b5000bc076c002f088b000bc223c002f0355000bc1084002f074f000bc1564002f040d000bc2a6c002f))))
def a21 : List (Nat × Nat) := [(0,0x65d0e203f013c02f), (4,0xc6c5f905880b8058010), (7,0xe203f01e00e105600b8058010), (9,0x7101e00e101700b0042011), (11,0x1abc3880e105602800fa07101700b003e011), (16,0xcbc1c4054028405e02d0110070030011), (58,0x5d30e203f01e20e003e81e405e02d), (64,0x1abcaa81c409783800f202f010007c032011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb801c8002e0e0a000b820d8002e079a000b820b8002e0796000b844e8002e08ca000b84148002e0832000b820a8002e1532000b80ed8002e0016003584c8800d6080a00358204800d6081a00358238800d60b5a003582c6800d60ab200358058800d610c20035853c800d60766003583c5800d6020a00358046800d60e62003582d3800d60a9e0035857e800d6018200358288800d6024a08a28005c2dfc0017041b0005c0f34001704650005c105c001703cb0005c2a64001701db0005c101c001700050005c0004001700170005c0104001704990005c1674001700390005c1c140017040b0005c232c001704190005c10540017003d0005c02c40017002f0005c1034001704090005c1014001704030005c221c001700470005c20bc001708f70005c1564001704510005c1b7c0017000b001ac1b94006b0805001ac151c006b0689001ac00d400ab00d3002ac1adc00ab09cb002ac123400ab08bd002ac148400ab038302d14002e16fe000b82ce8002e105e000b82ac8002e0932000b80178002e081a000b82048002e080a000b82018002e11ee000b82038002e0816000b81bc8002e0836000b81e68002e0832000b81e08002e001600558071801561676005581ab80156135e005580878015612fe005584bd801560c82005580638015601920055808a801560a3e005584f580156034608e28005c2dfc0017002f0005c02c40017041b0005c0f34001704650005c105c001703cb0005c2a64001701db0005c101c0017040b0005c232c001701b70005c10540017004f0005c1d94001706510005c03a4001705750005c26bc001703af0005c002c00ab0557002ac019400ab009f002ac27ac00ab08ed002ac0dfc09b5004f85bf8013e0162004f820a8013e0736004f84658013e036e004f807a8013e01f6004f84f58013e1102004f850b8013e0ae209ae8023c2dfc008f002f0023c1034008f04150023c0e6c008f041b0023c0f34008f04650023c105c008f03cb0023c2a64008f01db0023c1c14008f04070023c102c008f08cb0023c06dc008f089d0023c20a4008f04190023c0ecc008f04ef0023c0384008f09b70023c1774008f04230023c13cc008f06bb0023c230c008f09c90023c0234008f084d0023c02ec008f04270023c1cc4008f06e50023c25fc008f0a030023c1b7c008f05a70023c030c1205003d85bf800f6082a003d81cd800f60836003d81e6800f608ca003d820b800f60796003d854c800f603b6003d8020800f60932003d801c800f60816003d8227800f61196003d80db800f6113a003d820c800f60b1a003d8218800f60eee003d8296800f60e86003d8131800f606be003d8206800f6109a003d8070800f6136e003d82ee800f60812003d835d800f60116003d8046800f60b4e003d8202800f6110e003d81c2800f6006e003d8164800f6007a004781498011e107a004783ca8011e0f3a09ec801bc2dfc006f03b3001bc1054006f039b001bc1c14006f08cb001bc06dc006f089d001bc1064006f0417001bc00dc008f09a50023c19bc008f0b4d0023c06ac008f05e903044010616fe0041801c801060e0a0041820580106089e0041846580106036e0041820d80106079a0041820b801060796004182328010608320041820a80106035e0041802c8010600ae0041802a801061532004181a9801060862004183bb801060a5a00418149801060592004180ed80106104a004182ac80106109a0041819580106007a0041841780106083a004180868010613320041842b80106095200418411801060f22004180528010606b60041838d8010602d2004180e080106094200418055801060b52004180e580106024e03dc801ec2dfc007b0415001ec0e6c007b041b001ec0f34007b0465001ec105c007b03cb001ec2a64007b01db001ec232c007b01b7001ec2274007b0829001ec0ecc007b00e1001ec1774007b06bb001ec1af4007b05a7001ec06f4007b0823001ec2414007b0791001ec051c007b01c1001ec2434007b00ab0481400e616fe00398297800e6119600398004800e6080a00398204800e6081a003982c6800e6005e003984c9800e60a6e00398412800e602b602208017c2dfc005f04710017c1564005f09090017c1674005f082f0017c0ecc005f01d10017c2c2c005f07050017c2274005f04190017c105c005f04150017c0384005f09b70017c2444005f008d03984005e16fe001780e88005e0002001780028005e080e001782058005e1196001780078005e002e002f80a7800be029a002f8017800e602b2003983a3800e60a6e00398162800e6086a09a48017c2dfc005f04070017c102c005f00050017c0004005f01d10017c003c005f00170017c0534005f014f0017c004c005f01a50017c0714005f08cb0017c1294005f002f001cc264400730529001cc101400730abf001cc10340811002f85bf800be0b3a002f829d800be005e003983a7800e610620039836d800e6007a0039801c80106085a0041812e81cf2007b0499001ec1c84007b08f7001ec1034007b0403001ec10240809003985bf800e6082a003981cd800e61196003980db800e6113a0039820b800e6026e00398070800e6136e00398045800e6011a00398003800e6110e00398202800e6081200398206800e6107e09508003c1b94000f08e50003c001c00730067024d400be16fe002f820a800be0736002f824c800be0a76002f8465800be036e002f844e800be0832002f820b800be0072002f836f800be04ce002f8166800be110e002f8017800f6000e003d809b800f601c2003d84db800f6080a003d82eb800f60d76003d8045800f60812003d805a800f60f3a003d824d800f6081a003d8035800f613da054e801cc2dfc007301d1001cc1c14007308cb001cc06dc0073089d001cc210c00730829001cc106400730417001cc105400730037001cc269400730887001cc101400730409001cc103400730b0b001cc1c84007300e5001cc0ecc007300e1001cc26dc007306ad001cc022c1699) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x58d001ac10c4006b0777001ac1d0c006b0263001ac0d7c006b040d001ac2134006b0137001ac0384006b09b7001ac1774006b0409001ac1aec006b008b001ac0234006b05a7001ac1014006b0887001ac0e14006b0037001ac1d34006b0795001ac1e74006b083d04f64002e16fe000b82038002e000a000b80008002e002e000b80208002e0932) (ReplayFast.packedGroup 0 0x6b01b7001ac2274006b0419001ac105c006b))))
def a22 : List (Nat × Nat) := [(3,0xba009c04c01a0070030014809802c011), (5,0x65d0e203f014009e03e81c405801f), (11,0x65d0e203f01c209e03e81c405801f), (23,0x1ac438807d038818405201f), (26,0x6ed3579a1c3880f807003041620ac05081f40e206001c00dc05c02c014808003e011), (28,0x1c407002b00fa07101700b003e010), (32,0xd0e1c407002b00fa07101700b004201f), (39,0x1ac0cba5540e205c414009d04c81c40d0061014808003e011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1485 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1485 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1485 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1485 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1485 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1485 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1485 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1485 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1485 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1485 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1485 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1485 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1485 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1485 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1485 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1485 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1485 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1485 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1485 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1485 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1485 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1485 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1485 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1485 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1485 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1485 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1485 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1485 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1485 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1485 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1485 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1485 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1485 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1485 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1485 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1485 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1485 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1485 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1485 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1485 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1485 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1485 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1485 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1485 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1485 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1485 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1485 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1485 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1485 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1485 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1485 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1485 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1485 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1485 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1485 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1485 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1485 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1485 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1485 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1485 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1485 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1485 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1485 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1485 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1485 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1485 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1485 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1485 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1485 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1485 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1485 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1485 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1485 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1485 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1485 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1485 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1485 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1485 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1485 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1485 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1485 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1485 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1485 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1485 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1485 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1485 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1485 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1485 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1485 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1485 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1485 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1485 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1485 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1485 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1485 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1485 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1485 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1485 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1485 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1485 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1485 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1485 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1485 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1485 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1485 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1485 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1485 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1485 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1485 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1485 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1485 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1485 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1485 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1485 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1485 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1485 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1485 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 60, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1485 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<7548) : outRef i%2≠0 → outRef i/2<1485 ∧ newAt (outRef i/2)=i := by
  by_cases he0_59 : i<3776
  · by_cases he0_29 : i<1856
    · by_cases he0_14 : i<896
      · by_cases he0_7 : i<448
        · by_cases he0_3 : i<192
          · by_cases he0_1 : i<64
            · have h := routePg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · by_cases he1_2 : i<128
              · have h := routePg1 ⟨i-64,by omega⟩
                rw [show 64+(i-64)=i by omega] at h
                exact h
              · have h := routePg2 ⟨i-128,by omega⟩
                rw [show 128+(i-128)=i by omega] at h
                exact h
          · by_cases he3_5 : i<320
            · by_cases he3_4 : i<256
              · have h := routePg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · have h := routePg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
            · by_cases he5_6 : i<384
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
              · have h := routePg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
        · by_cases he7_10 : i<640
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
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
      · by_cases he14_21 : i<1344
        · by_cases he14_17 : i<1088
          · by_cases he14_15 : i<960
            · have h := routePg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · by_cases he15_16 : i<1024
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
          · by_cases he17_19 : i<1216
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
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
        · by_cases he21_25 : i<1600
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
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
    · by_cases he29_44 : i<2816
      · by_cases he29_36 : i<2304
        · by_cases he29_32 : i<2048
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
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
        · by_cases he36_40 : i<2560
          · by_cases he36_38 : i<2432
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
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
          · by_cases he40_42 : i<2688
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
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
      · by_cases he44_51 : i<3264
        · by_cases he44_47 : i<3008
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
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
        · by_cases he51_55 : i<3520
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
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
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
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
  · by_cases he59_88 : i<5632
    · by_cases he59_73 : i<4672
      · by_cases he59_66 : i<4224
        · by_cases he59_62 : i<3968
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
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
        · by_cases he66_69 : i<4416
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
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
      · by_cases he73_80 : i<5120
        · by_cases he73_76 : i<4864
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
        · by_cases he80_84 : i<5376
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
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
    · by_cases he88_103 : i<6592
      · by_cases he88_95 : i<6080
        · by_cases he88_91 : i<5824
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
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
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
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
      · by_cases he103_110 : i<7040
        · by_cases he103_106 : i<6784
          · by_cases he103_104 : i<6656
            · have h := routePg103 ⟨i-6592,by omega⟩
              rw [show 6592+(i-6592)=i by omega] at h
              exact h
            · by_cases he104_105 : i<6720
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
          · by_cases he106_108 : i<6912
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
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
        · by_cases he110_114 : i<7296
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
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<7548 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<7548 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<7548 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<7548 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<7548 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<7548 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<7548 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<7548 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<7548 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<7548 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<7548 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<7548 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<7548 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<7548 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<7548 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<7548 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<7548 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<7548 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<7548 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<7548 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<7548 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<7548 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<7548 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 13, newAt (1472+i.val)<7548 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1485) : newAt i<7548 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
        · have h := newPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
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
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
