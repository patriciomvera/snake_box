import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x88c024d38e818038c017f1808976169c5a617445d024b092b160cbec17889461644ad71710919892222f2010449891e22e0d7c9fa0ad82b50ad09f427cc2b388b480c203417520007fc05c822908b0443111443e10f428f0d883580d4c3520a242820a0424508e023208c41490518145 else 0x2fe4c0542e8bfa480cbfe42c0bfb489cc0042cd31430110b9480a2a189be2342734f4f2764a063dd8a004bf22a089ba23348a47c71f20e131f7c819390081238f864c18a06384014f00185ceff3c2861f3c246323fc0eeb8a1623289b225f892a2313db42c93db82c70b18f6789ae249) else (if page < 3 then 0x198553819906635651532199866557f065e54d9535563e2be88e160110c443711c447011a155c53dc46e58095fb55603700db94d40b4c2d20b3e236094c25253382515328250530d4c206214f253c6216535810a533d4cd8ace2ac8a8a2978a22270898e24e88d4c4c4a14bfc30050b4 else (if page < 4 then 0x8abe2a68a7228c89d6267894a23a434d62743490e958910e65dfd01a4065026569d01d568174d40955a63cccf3d551d74a3ce95455d922e68b5a2bf89d226689462393064c27305961130a561330a8c185854c265840c282c68b265674b1d2c955995b289a126b953f26a09aa54f8669 else 0x51f172851d947d5ca54815cb17b8520972d5ee54875cbd7bb5f9a30d8c3230a8c022ea8b0e2b98aca2a98a7e28f89e226a895623d4f4230b8c262ff8b0a29e89de23c5b7132e4ce80015b3d33e5b497828c222fe8b0627689a225388ed6bd48fd23648f92415aad76a8bf62e78b022b6))) else (if page < 7 then (if page < 6 then 0x6fa5e917a41bf27ce9e9c6f45e9b6f89efb7a19f497cede536939a4b7b65eac6795e4e7959962657de4b6eedcd16dfdd4e6e49ca8729db6b7639b9e7301cbf6dc5d406e29c9a7631d4f745dc3c68e9d1568e59d770e9c696529c6665259406c59a28630dab66871a1b67a59de51d1475 else 0x73ddc10847a0e9704e13770320ec83adc0f84561356c4d5d357515d76b360bf82f59ed82e19eb82da0b582c20af659d43e51614a452ad4b252894aa52be06f7669da97d0dd9c7ecdda37cf5daf7d21d9d7eedda47cfa0127d09fb2742934371651e64769246491d24a7aadbd46fa9f06) else (if page < 8 then 0x55253d445c10ef40a4f7d3d00e4a37e0d1930b4b27282c9b1207c7a519c04730dd02d4096418d827609e828a09f828e1b582961b987c20a082920a686ea1f1829e1f288021a18096032875e1d87d69f578531f597d8614d7c75f1c7b05ec976f5dc184f9dc476f214084f5d6a75a5d02 else (if page < 9 then 0x3e7ced63b50ed23b2ce9f398cda5368cd892f40bce2f30bc52ef4ba72e50b5f2d34b2f2b04ab82a1ca41288490224008df232c89122048411c947231c6c5641588554146c4fd13b84cb12d849f51760ac5305805600d7fd5fa97c65ef179f5e357775dad7315bd96e15b4d6c259895a8 else 0x4e1879e4a4079d37c5283460117f3794d69353c0ef1e580ed1e400ec1e386f01ac06a20ae02930a2c2880a14280061417905dc15b05280d0031014d034634e8d2233f5f7d7b15eb97ab5c5d7105c29588561541850254014fb53e54b411c846ad19c463d09241210393f98fdd3f1cfb5)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x78c1ff77895c396905a1d6869950653993064b593362ed8ae5a417505f34f7c3decf7a558177e5df0e455d95763537cdf53670d9b5d3ca0a2824a0820754db53687165b4471502d0b12403cb084df4b1040392fd2c3900a4bec99a3c889874a209993c851fe2644f1f47f07a337dc799 else 0x54b52e14b8143879d5da04c2e0964dac1b547612dd648a06d0fec9d16c0e134318d22c48ba0ea70bccbd44accba4eb11304c8608e648df9d87d61f487ce1e2874e1d0871e0c3859219a860217a85ae1676295d637c45d548131d627c4200e7565f0b8035cea7fe9ce97ad1ce27ab5fae) else (if page < 13 then 0x30b1d7e4a31fec83f9a0d68086840038d3b003069b1a307771de07761db876c1db51ed4254fea3b6d4594bb972659b4ac624157625d156c7562d7785dec04c5f817e551713ee802d2f27eb11f360057fa8d3633e8cf633c8cea3398ce23378cda3358cd23328cc4034484539c725928e else (if page < 14 then 0x75fcbd581b1d84482a11250405585d000753989622306e09c8441c07824d7894e1de678219c864a45d3979d9cf2824608a582df692f613837bd8c8379c1e6e87e0ffe61cdd3881c16f943793680018d1d698cd6830252e91f5d0ec69d9a85346c67e3f007b570c0076761e06a61d91df else 0x60260e279dde72601def2851a06080a19996a558fa01b530948f4dcd2541f5200d81630118959371125150b570414380744d31a3f339615f273d3cb8d0828e62b0be72b149077a89a246c2e0656c05ff5598c031241173272a4c228269ef784ce1f9811cb222b99a7c3ca1e3b466d432))) else (if page < 17 then (if page < 16 then 0x4e9d3a90f043c80f7040244dd13244cc3c0100441706f01980b781d40741ad51d3c2fd068a08d6c31f4c66ca0317f85ae67cbe14e075db3f69b61b166b59a9683db4b7fd9fe95b561a58119c928381c8e0829d34843daff7e11f7c761833c66f999477b5f817dfd808663a06b6b89af3 else 0x278827204dc13d176ccb0301c75d7c7dbd66578d5c722dc5b6c191e074c544c5135b6004b601d821deb88255f51646d91c647988f36996471ebcc4b320891016fc96c1cb527b4d5c81a1d1501b513d3aa08792795b9d3b14dcd579102404232eccc132e4daf371832a080c33249d527d) else (if page < 18 then 0x320156e03902bb0abdfe725142355d612ec26c215d0f84ac7241958d3fb0edd57d16855b2145b4bc11ef425d53039956c307d05b12fa49c0784d36c80d0c9a2771267061c2cd510407b63f54b47c48c3b5fa13623fe17e738013234cdc2064ce19fd03a4dac038d26c3d6c7f509f89ee else (if page < 19 then 0x4e4dff117385cb177464a173022254495132f906491ca067b25bc60b07fc67c8d1c1cf73e40520fe50bf4c1006864d422401c02f11bbc08400cc6cf6c3c600016c33101b838a03982a205a00de059e34a4e5deca15e86255cccca145e1f0018756670b7436c0fad60606841e91f047b9 else 0x15fc20e1cd0faa47715ef52d8c4025b562c25d096561b93ba58151e15cf41b258d61f6445562d7d51b5e01bc03a15340817658f2a3be1c163dc0e0f3c3493c2ba492303d09253c1cbde2490aff2bea343657026106a1e876b80cc52c853243908f7715957977a8cf923e41b44088d122))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x1104ef02c406601607aa3be476619fc7a609689cc09c02f2441ce030e242e5317cc412780a0137141cb01a43df109cc810860f1116e1213747cdbf4c3c1bd4c410b11790c8748909520f8c75c109011b0e80c8e0f1932650bcf0e039c2a5373900c4901ca3167c10716003a82608085 else 0x4c7c29d0a7857244c493530206154bd945347e523b27081b74cec739300d32a4cb123417186103fe501226fdb8b4bad1e77235cc81629e7c3d1545626e1eee526922d3484d223490d20349cd26348cd255fc17b250284b76e3452e128085e7361e3784adf6a36ac08c028c3e600e11f6) else (if page < 23 then 0xe34ede242cbf131cc9570794ae53fc8e0207049bc26f430e0c4831126f8cb31771b980ef088b42f01ac184822f3ff12f417cc5ef188462032207ba1d1127718b4f4c163171e6bdc61310fd48669f89a203c0e047828d1f00b4d1e1ced104078859876847cb2b559347294614160831c else (if page < 24 then 0x3bdcfef071461847a85bc2f8820f0cfd7f637e89b60e0c3c40a84ee70bb125307c840d1cbc3af06b8e0107584130df47b3080840015d4f420b640bb31bc9560ccc9b406ac1ca071cf02081428c0c989280bf0b0104a063642752100cd8c8909781a30c2c2ae06d89b3053cf260558bd4 else 0x45cc3391d78c5c0e9d1104444ca4440db0840a9e9d319921e43682e7328917a30f4c9b3265be132710c069213a3392c42130dd3643b8cf1e020cc3a6bb94a5525859424fc93e0e2cbf775dd4624df063c3c402101eac95d06b57360de03840e503c53d045e5372492730f85f22b841c4))) else (if page < 27 then (if page < 26 then 0x2445e80196c5a151c837c0dfdb4a44255fe0c65bf65a55be70bad2642f2da6a250c21243890e30ffc41042e0f7e67c1fb1430c3fe103877c3c547622bb042b4be892d10a98cb8145a3818b811572e8c156a903ce0e2067d407095e02843a90e7c40f30fc07831b55d07a0de7a529841d else 0x2c4c41f175d128391127210a09323becdc124c45ad18590ae01709266bf81fb25397f50b90c36785c2e22529add4c6503c10782ea5a5c3d05d596030f89bc2199cbf50ed50a5044c91c4a843214b6ccaa6e913c6329d03832f87934f120e54d58c693234c7f49d9ea47db59af38559b0) else (if page < 28 then 0x3bb53d3442dc283c64cb40f547dc0f48c350e983760e6c3907581d5f0e586cd0b8037705a417c0ac096e263099347d473a260c2097230eea015c05642f405a18705bb7255f660bcc98a262c3241d5caf00ee83232b5117436ec60c4b8cdc736e83463b9817e49cd46e67e8efa19a1129 else (if page < 29 then 0x48c509c76c114981e9ce058d1fb90eac37e499926e40582aa03cda202891ff27f2d10020f9b09159cb2b2420bda2b24d3f3500b2e7d59242384547b61058743c51e816d6d2544b05bb274f9dcb4b606313fd47465ea8f0844b90fe109437a2779c3210b83991b69b6d6a1c0390761c99 else 0x40043fc3ba12cd566959b245da9316049d7085091b257021507f018f164c1db0e6830d81743ad163dc293ba40507d281e487281cc03882e9717007f6b9c3a4164915e2ec0cee690926369b17fe7aee01831f57d762800a075746750a28568544403e17811f820f05de01951f74264cb5)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x6be9cb916407db16341500591dca2f9403b17c61bf0a34129173416536b92f72ffd0a831f06805810c585ed80a66d541fe1679b3e049573578d43a50c3dd1360dde9e7a2c5a461dc043485d0ad6b614193bf8c0d3dfc3cd277492926489c850909362638bf018203d366c5a9c49b462a else 0x26607506ff4acd26ac74e37e442d2f8cbb21cdc91812155e75d785df178523c5ad0c756d3cc5048a1e627dd1e684559f0f7c205d58261825573a09760552b57f35bfe6d943fa022004e3fa007c01f80f217b45c2713dd0d72f41af06e12216a353b748710f919605fe50c052f6bc5c25) else (if page < 33 then 0x32751353cb15ea741945e7d9c7e0123a08f31a92f131b2085626525c0eb058b0b68ae40e1459d256d43a0e78c451d21ed5243093d8009c021cac940617c19b0e3c1b43231eb606c1e3e0e48acf3008055482c9410f3e03b7ca18a82c0dd9f7a16162496cc4a32dd7de3821e162c349b2 else (if page < 34 then 0x5c7d71d777d7205c6d8656269f446f9571c6138bbf6f90ab12114a25217e1b887b94e62f10ab7502170834a18528580bd2613d90a614dfb5643185161146a011d585560300a260fc96a731e0f4385989e4d6983c60d61196849bf833d5106845d5cc49bd46379050af578d85457484ce else 0x5d113cc7799fed60ed86261e9819608d81b6dc1868327d38d7764f9361b4986626d1cc3bf605c5dcdfb42f6da7461bdd85607580f6c65b6a6e41b6673ed7a973c5fb819d12ed2898805133d1cb72c1cc97289888700e06361f17b3818a082816404a6205ba362b590961992d1611d1f2))) else (if page < 38 then (if page < 36 then 0x29e81a44b881c850f14170edd0275f8587f72812066a1163061913921485d7572b143d5c8d30575841ce757942814a543b4bfc6866d61833429082b5ee89e14b7d943583d7095bf4f18586daf95c69cbe0b0841c3cb8f03276d817444c61e4805230715d301382521986c91ff4c71469 else (if page < 37 then 0x16a4fe916d058e4fdd3b8183543159685c31815958691408243340971ec09623468f173c9c406081c98f72a9db24e11492447d952606987b2c119117660eec0709b61027934e61020506b51619298120c621452c13fc3e0108187e620d4276161f4b02b5cc5639c3b458b960c4c31444 else 0x7995f137cdcf506f8d34d51490084c492007a7cc705265bcd6621e696249e7e4e2919d304d22f7a311fa4839d304e3d20d7c398fe056a1fa5125f47324c7265ed131a1d80b0c5ada1b357d561c314425f3c4c9850e190373b69f467a642924994f3f245856d6bac57e0a7c5b616b05b5)) else (if page < 39 then 0x2253ef01514517f3ccd37e285e847410c621183b601453f100f006a4e7575b5a6011d74b97e333454b72fcc72787dda544fc90cc6e8962851fd1717329e840fa9c404d652f50fc543576cc3917a09fbd815965959cd1c157dde7931b961447652090259d9b1f987e538603f46894c1a else (if page < 40 then 0x51c14712334c111eb002b3b65b0752017e47568f3e2b10bd614c809b769d2557bbd7f4202da4651cd4ae37b0ded65985bd0cf9da20ac51ce0fcc3de7cb595d4351483179c5ec29ec16618e43b2195d0d52f5d485181925a0fc80df0971722764d7f83cb52f351403b37ac43b858c4053 else 0x8d3cbbb51bca1d2c58b15))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x8b39eec8b38bc60aec04f06dc572165838016d038e24108e40a10bde058492201043860e143c08b3a2ce8b380968b3a2ce8b383e58b380445f64314274d5f28b383ca016578415711b58b3a01d68c02e010aa2ce0b3018c57c49f94ad40005e14bd45e6515656755d610b9d3e4f1179a else 0x8b3a2ce8b3a2ce8b3a2ce8b38bbc412c8ef3a8e2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b383810b791be30b8fea30462ce19909b88b392d68b38fb37e6c8e88b385b90b94567303c19e17a4c0510062ce0fc061230380508b3a2ce7b362ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce52262ce) else (if page < 3 then 0x7a454060e762ce3054ac18b3a2ce8b3a2ce07fcc6750b22ce8b3a2ce8b3a2ce8b3a2ce8b393498b3a2ce8b3a2ce4ac62ce8b3a2ce7ed80df24ba2ce18922ce8b3a2ce8b3a2ce42d62ce8b3a2ce0e0e2ce370e2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce2f4505e else (if page < 4 then 0xbae2ce016a2ce8b3a2ce8b3a2ce8b391c18b3841618804194d022ce17ea2ce5e7cef901f49468b395404fe22ce42d1b598b3a2ce8b3842d8b3a2ce8b386158b3a2ce24485d12f3d5b62b3d2af8b3a2ce8b3871b8b398ec8b382598b383198b393458b3a2ce26012460cad451020e2ce else 0x24840378b3940a8b3a2ce8b3a2ce4b211e742e62ce8b3a2ce8b3a2ce8b3a2ce02b22ce8b3a2ce8b3a2ce5aac0638b380521e2a2ce4794eb48b3a2ce8b3a2ce8b3a2ce8b38745198e2ce8b3a2ce1e162ce8b3a2ce8b3825326902688b3a2ce07f51218b3a2ce8b3a2ce8b3a2ce8b3a2ce))) else (if page < 7 then (if page < 6 then 0x6611e19783191c8b39e0831922ce5ff62ce650e0b46a462ce8b3a2ce8b3a2ce8b39b128b392c58b3890269ba2ce6b922ce6ca8abe8b397b68b39aed71522ce629187c63597b88b39cfa3af00621804c698b3a2ce8b3a2ce8b3a2ce8b398db6c719c5197db608b3a2ce8b3a2ce3b8cc20 else 0x8b39b288b39a350221d745ffd57702797d88b383d78b3a2ce41504158b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce0faa2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce4611be931c41f07ce57dc78962ce8b3a2ce8b3a2ce8b3a2ce8b39449476c0423a7a2ce8b3839b00e49038b397fc5dd22ce) else (if page < 8 then 0x8b3a2ce84fa2ce8b3a2ce8b3a2ce8b383e48b396c28b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b39791196d3377e1a09760f22ce8b3a2ce75b5efb805df3d7d4dbcb6ef5f9d8b3a2ce8b39e2b6e1e2ce6e262ce3fee2ce8b3a2ce8b39c5856522ce8b3a0665621eb48b3937d else (if page < 9 then 0x7361b9c47162ce8b3913144ca2ce8b394d08b380be2e6cb8e261513444c22ce8b38b1e8b3a2ce294d13744da2ce60c113344d48658b392938b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce7ad62ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce4ce22ce8b3a2ce30422ce5ad62ce else 0x495c7728b3a2ce8b383058b3a2ce8b3912f8b3855b0c70feb4dd5c498b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3985e8b3a2ce8b393338b3a2ce087a2ce8b3a2ce6c6a2ce8b3a2ce4cd97498b3a2ce8b3a2ce8b39d224c0d29d7165b778b3a2ce8b38b948b3a2ce2a3e2ce8b3a2ce4ed96b0)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x8b3977c8b3a2ce7abe2ce806110b8b3a2ce5d222ce64018c832f19468b3a2ce2fed3856fb62ce8b3a2ce8b3a2ce8b39cf08b3a2ce49de2ce6bf22ce8b39c318b3a2ce54fe2ce8b3873f8b385b742b41aa164a2ce0e103074aa62ce8b3a2ce8b3a2ce8b3a2ce24762ce8b3a2ce8b3a2ce else 0x8b391eb3eb62ce16a62ce8b3a2ce3eba2ce8b39d328b3a2ce8b39d2e8b3a2ce8b385c88b3a2ce8b3a2ce8b39ea8741a2ce26356b18b3a2ce8b3a2ce8b3a2ce8b39dcc8b39d0774522ce8b39a888b39c1d8b39ced6de142973be2ce8b392a26bcd28650ea1728b3a2ce8b397ee80962ce) else (if page < 13 then 0x6d722ce8b398f08b3a2ce8b3a2ce8b3a2ce8b38af38b39e2d783dc4417e05710a5a2ce8b3a2ce8b3890a8b3a2ce8b385f98b3a2ce4b691f33b2a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b38ce38b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3846b8b3a2ce8b3a2ce8b3a2ce else (if page < 14 then 0x8b3a2ce6eea2ce8b3a2ce740a2ce508c0718b3a2ce8b3a2ce8b3a2ce73e5ae84a562ce8b3a2ce8b39b98505a2ce8b397928b3a2ce8b394153f509058b3a2ce8b39b947695b358b3a2ce1035f516b5db336d462ce8b398b31ede2ce8b3a2ce8b39a7c8b3908e6769a9758022ce4dae2ce else 0x8b3a2ce8b3a2ce8b3a2ce8b3a2ce5c022ce8b3a2ce8b3a0757ab9b937975da48b399c98269fbf47762ce8b385816be40988b3a2ce56a9a1e8b39bb732302858b3a2ce8b399fd8b386588b38c2923da2ce8b3a2ce8b3a2ce8b38bce3f2511c8b3a2ce4f49c3f05922ce3aae2ce73322ce))) else (if page < 17 then (if page < 16 then 0xba2ce44ba2ce8b3a2ce1c759d88b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3957363e51878b3a2ce8b3a2ce8b38c9f8b3907d50742978b391bf8b3a2ce8b3a2ce8b39369372e2ce8b3a2ce6c022ce8b3a2ce8b39e138b3a2ce8b3a2ce8b3a2ce8b3a2ce49ae2ce8b3a2ce8b384848b3a2ce else 0x8b38a898b3a2ce8b3a2ce8b3a2ce8b3906d8b3a2ce8b3a2ce8b3a2ce06985f68b382288b392d18b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce181e2ce0a9c79b8b3a2ce8b387258b3a2ce48b22ce8b386118b385c78b3857971fda868b3a2ce8b385f7683e2ce03acdc48b3a2ce76622ce) else (if page < 18 then 0x418a2ce60682b30e450923b422ce8b3a2ce18fe2ce2a7c46911a22ce8b3a2ce8b38ae78b3980f8b3a2ce8b3a2ce8b39093381522780122ce8b3a2ce1d041bb8b38bc18b3a2ce8b3a2ce6bc62ce8b3a2ce61862ce5120e9f8b3a2ce8b3a2ce8b39b7250262ce0cce2ce8b39d6c255c3ac else (if page < 19 then 0x5822ce8b385828b3a2ce8b3a2ce8b3a2ce2eda2ce8b385cc301a2ce8b39a2f8b3a2ce8b3815f26be2ce23edc83789a2ce8b3a2ce1b522ce47a22ce479a2ce7050ebe8b3a2ce4b6c0ee8b3a2ce8b3a2ce71354b48b3a2ce0aa0d8b8b3a2ce35fe2ce8b3a2ce8b39a178b381e2167c5f0 else 0x4c5c2071c5d5c08b391298b385666c2e2ce25ec96f3b990c28b3a2ce8b3a2ce8b3a2ce536c95c8b391858b38b832ae0ad803b492b261c7303ca0dd23b248f82624ee5263da063b08bab4844ad42ed45777a35c988b39b8f78fa2ce80422ce8b3a2ce801dfdf60162ce8b3982c8b3a2ce))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x71098a0528ee00545a840dfe2ce2388bbd24b01de2adcfa53728994265830a0c2099532062ce8b3a2ce8b3a2ce8b3a2ce167a2ce8b3a2ce72c0bbf508a2ce4f822ce6dd22ce4b101558b382898b3a2ce8b3a2ce8b3a2ce1595819067e2ce8b3a2ce8b3979717122ce161809c6c7cfdc else 0x8b3a2ce41ba2ce8b389b6258095f47ea2ce0c7c7370b662ce8b3a2ce8b3a2ce8b38dd8486a2ce4b1e2ce8b39fe610722ce8b390748b382dd7dd9fe57f701f48b3a2ce663982874f5c4a1e2d82e7b2d6c30cb22ce262c1c0070c1c10a4e2ce8b3a2ce0c748fa8b38ad6048d0560cc02a6) else (if page < 23 then 0x3aa0a394f592ac8b399f5201d1c647391bb8b394105b997d75fe9d6660b47868b390e36061af21694c84330ddf58b385bc8b3807c052e2ce8b381d515d820d07da2ce71c5fe07cf81248b39c8c48662ce04802e267549370ef820e70ee2ce8b3a2ce8b3a2ce3b0cea70dbc95835fa2ce else (if page < 24 then 0x31d83fd0824d86103c8f3241cc092450ecb8b39575082a2ce01fd1ab3034d8d2f0cc3c23e45d62ad81bd6a60eb33e881be17f11a31674baf8b382068b3833736f03770a64ea40b912aa07bc3fe1c443a106a0dc907422ce100e2ce0dda2ce8b3879207e83f18b395f08b38ca016ad8e6 else 0x8b3922310403908b3a2ce8b383718b3896319845758b385bf31845698b3905f06a42e30fbc63d42eceb68b38c6a8b3866531a1355331ced93ea22ce2b19d58482e2ce473d0718b389452af528d3b3de0a258431e0efc930069e2ce244c3a00de03880ed4ef80cf8c5a31310b8106c2db))) else (if page < 27 then (if page < 26 then 0x13c4ea260500a88b3890b15cdc573af62ce8b391e48b3980e5f0d7bb563c9312ae4ae130e492301443d341a62ce55c441e01ed30d1c612242ea1eee10385c211ec3ff7d0d2228b38968026e2ce790c0a15e245c31044392486e2ce23fe2ce0dc980931e22ce24c93c68b3a2ce1840ed2 else 0x26e440c26d62ce3d2837a0e7905530ec585316472a1f0521226d11bd37685a401e18321ef457a5eb9059153dea760d22ce0c10ea68b383c58b3a2ce3128c8b8b383c20e981c88b38967448d3008b387be78e534f716cc3e0bb11f447003bd8b38c38095c95a8b383795f4cee12b662ce) else (if page < 28 then 0x8b3a2ce8b3a2ce8b3a2ce8b397d130900608b3a2ce00e22ce17343a54b297ba31b805625022ce310cfb58b380858b3a2ce8b3a2ce8b3896457643a80f440548b3804d8b3a2ce0b4cc6b02740760fb493a8b383e34cf515715f093843353018b39c288b391b98b3934419aceb58b3a2ce else (if page < 29 then 0x8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce else 0x8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce else 0x8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce) else (if page < 33 then 0x8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce else (if page < 34 then 0x8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce else 0x8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce))) else (if page < 38 then (if page < 36 then 0x8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce else (if page < 37 then 0x8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce else 0x8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce)) else (if page < 39 then 0x8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce else (if page < 40 then 0x8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce8b3a2ce else 0x22ce8b3a2ce8b3a2ce8b3a2ce))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x948447480a404e009ce037017809f7014809c00f9c05e029013de029013801f08104042011c20410108067080840320118202100c80470808403a0118202100e80470808403a0198202100e8066100e80640238408202100fc1010807c0230404201f00cc201f00c80470808403e01d8403e01d008c201f00e80663e1198f8446f807c036017f806c02e00f8e84663a111ba01d00d8036d80ec03e01bec03e01b005db00e806c017d807403600bb601f00e806fb00f8074037f00e806c01719088fe03700f805eb80dc03e017dc03e017003d701b806402fb807c032017f806402e007a201100680268804401e009c405e011007cf017804401f3c03e011007de01f008803fe011007802e680b403a00d9a02d00880366807402200db403a011006cd01680340176804401a00be804401a00b9202900c8026480a4022009920190088026900c804401324032009003c9008802400f48044012007,0xad40abe0a900a620a350a0709da09ac097e0950092208f408c60898086a083d080f07e107b307860758072b06fe06e806d206a406780662064c061e05f005c305950568053a050d04e104cb049e04700443041503e803bc038e03600333030502d702aa027e0250022201f401c70199016c0140011200e400b60089005b002d0000) else (0x3f01b80bc03ffc07e03b00fff01f80ec05ff80ec05e01ffe03f01d80dff01d80dc03ff80ec06e02f8203f017807ff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07601f8203f01d80be080fc0760379d84be7611f9d8446740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b019006aec0f603b00ddd81ec07602bbb01d80ac0377607b01e80ee6e12f9b847e6e111fe07701f80de6c07601f00e006e032013005a6c0b601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037019005adc0ee03700bdb81dc06e027b701b809c02fdc07e037013f102080c402304062029008f101880b4023c4082031016f101880b4053880b40520118203101680a7880c405e029c405e029008c101880bc053880bc05a0118203101780b7101780b40532f094cbc2232d08fcb423b2d08ccb4223f80ec05e02bd603b015802f580ec05e02bec05e02b005eb01680ac017d80bc05a02b94847e52119,0xba60b790b4b0b1d0af00ac20a950a680a3a0a0c09de09b009820954092608f808e208cc08b6085207ee078a075b072c06fd06ce06b806a2068c065e05fa0596053204ce049f04700441041303e503b70389035b032d030002d202a402770249021c01ee01c101ab0195017f01690153013d011000e200b400870059002c00160000)) else (if page < 3 then (0xe20510248047881840a2049e205102680470814409a011e206102881370814409a049e205102780470814409e011e2061028813e8813c092011e205102781270814409e049c205102781369e141a78447881bc0a204fa701b80bc050027812808c00ea703380dc05e028013c08c00ecf037813c01f9e05f027803f3c09e047007e781bc09e04bcf027812c08f9e051027803f3c0de051027e7817c0a204fcf028813c097b409a045006d1026811401bb40a204d022eb027812c0176c09e04b005cf026812c01749088e9024811401364092045004e902c812408b44092045004d9028812408b2408e045004d9024811c08b44092047022cf024811c00f9c09e049023d7027812408f45086e2815409a045c5024811400b8a0650248117140aa049022d042774109bd0425f41096d042534108fd0423b4108cd0422340040010407c03c01c00c00418204101f80e7f80fc05e01ffe03f01b807ff80fc06e02f,0xaf80aca0a9c0a6e0a400a1209e409b60988095a092c08fe08d008a2088c0876084807e407800751072206f306c4069506660637060805d905ab057d054f052104f304c504af04810453042503f703c9039b036d033f031102e302b5029f02700241021201e301cd01b701a1018b0175015f01490133011d00b9008a005c002e0000) else (if page < 4 then (0xb884dee212fb884b6e2129b8847ee211db88466e2111fe06f02780bff81bc0d604fe206f02780bff81c40de02fe206f033813f881bc0d602ffe07103781afe81b409a02de206d02680b7e81c40da02dfa0710368137881b40ca02de206d0328137e81c40da065fa06d03580b7e81b40d604de206902480a7c81c40d2029f20710348127c81c40d2065f206903380a7c81a40ce049f2071034819ec214fb08526c2141b0847ec211db08466c2111fe05f027807ff817c0ae01fbe057027807ff817c0ae04ffe05f02d807ff817c0b604ffe06102f807f0817c09e01ffe06102f813f0817c0ae01fc205f02b813f0817c0b601ffa05d0268077e81840ba01dfa06102e8137081740aa01dfa05d02d8077e81740b604dfa06102e816fc8164092019f206102c8067c81840b2049f205902a8067c81640ae019f205902b8127881840a2011,0xa180a0209ec09d609c009aa0994097e0968093a090c08de08b008820854082607f807ca079c076e0740071206e406b60688065a062c05fe05d005a2057405460530051a050404ee04d804c204ac047e0450042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0x4081e40e20418103c81c40c30207d0308106040fa071020c081f40e20618103e81e40830207d03c8186040fa079038c081fc0f20418103f81e40c30207f03c81c6040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe17dbf85e6fe171bf8586fe14fbf8506fe13bbf84defe12fbf84b6fe129bf847efe11dbf8466fe111fe07b03b80fefa179be85c6fa161be8506fa12dbe847efa111fa07b0368177f81ec0b603bfe07b03580efe81ec0b603bfa07b035816ff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc8506f211fbc8476f2119bc8447c81dc0d2059fe07703380dfc81dc0ae037f207703380dff81e40ee037fe07903b815ff81e40ee067b88586e214fb88506e213b,0x8770848081907ea07bb078c075d072e06ff06d006a106720643061405e505b605a0058a0574055e05480532051c050604f004da04c404ae04980482046c043e0428041203fc03e603d003ba03a403760348031a02ec02be029002620234021e020801f201dc01c601b0019a016c013e011000e200b4008600580042002c00160000)))) else (if page < 7 then (if page < 6 then (0xc105882b4123e20b105682a7041620ad054f882c415e091f106082c415fe20b105782a6c415e0a9048e082c415e0a9b105782b4123820b105782b6c415e0ad054ff83bc17e0aff107782c415fde0af055829eec15e0ab045d782b415608bbb05782b4157e20e905882a7a41520a7044f482c41520a7bf05b82bc14f6e0af053821ebc1520a7043db82bc1520a7e10608284123c20c1050826784142099048f0830414209de10508274123c20a104e82670414209d04cd08274132091e1060828413fc20a104f82478414209f04ce0828413e099a104f8264123820a104f82768413e09d048d0827c13a099c105f828413fc20dd05082777414209d04dd08274136095bb04e826c1177609f04e826e7c13a09b045ec826412a089d9050826412bb20a104c825edc132097043db827c1320979f04c825c10f9e0af047821f3c13e091047d7824411e08bcd04e823410b9a0ad04882373413a08d045d6827411a08be906482a4113920a904c8226040e2061020c081e40c2041,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x708364192099e10688334123e20e10688337c41a20cd064f8834419e091f1070834419fa20cf0648247c41a20cf064f0834419e0c9d10678334123e20d10678337841be0d1067f703781a00cf065031811dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c18c08e02776833418a08ded06e833418bda0d10668317a41920c5044f483641920c5d10648314113d20d10648317641a20c9062f4832418e0c5d9064831c18b9e0c9063821f0417c0bc05c02c014004080030417c0bc05c02c00810106082840830106082c40830106082fc083820bf05081070417e0b1020e082fc17a0418083fc1820bfbf05b82bc13ffe0bf05d827ffc17e0bb057df82ec15e09fff05f82ec16f7e0bb05b827efc1760b7057ff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb057e082fc1760b7fa05f02f01760b2055026aec15609b01dfb02f81700b7059029812dec0be05c02dc1640a601b7b02f81700b7059025806d6e0a704b80dee416e09701bdc82dc14e037f106082c4153820b10548247c41620ad048f883041620ad,0xd4b0d1c0ced0cbe0c8f0c600c310c020bd30ba40b750b460b170ac10a6b0a1509bf099009610932090308d408a508760847081807e907ba0764070d06dd06ad067d064e061f05f005c0059105620533050404d504a604770448041903ea03bb038c035d032e02ff02d0027a024b01f5019f0149011a00eb00bc008d005e002f0000)) else (if page < 8 then (0xc9024df80fec40635e02fad016d580aea40534e027a5012d080867c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b1600b89004c3801e020f10708306020f90708306020f90788306020fd0708306020fd0788306020fd0788386020fd07c8306020fd07c8386020fd07c83c6020ff0708306020ff0788306020ff07c8306020ff07c8386020ff07c83c6020ff07e8306020ff07e83c6020ff07e83e6020fd0768377fc1f60db05dff83f41f60bb8083c41da0e98083c41de0e9ff077833c15fde0e706782bffc1de0eb067f883bc19e0afff07883bc15ffe0f1077833ff41da0cd056f883b419a0adf10748324153f20f107482a7fc1be0cf04fff837c1ae09fff06f836c19ffe0e106f827f841be0cf04fff83841be0cfe106f836c19ffa0dd0668277841ba0cd04efc83841b2099,0x9980983096e09590944092f091a090508f008db08c608b1089c08870872085d08480833081e080907f407df07ca079a076a073a070a06da06aa067a064a061a05ea05ba058a055a052a04fa04ca049a046a043b040c03dc03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 9 then (0x3cc16c0ac01b00b3f81e60a803f00a3f01e60a803e00a3e01e60a803c00a3cc1e00a803800a3cc1800a802000a3cc1580a801600a3f81e607e011fc03cc0f0023fe06401f8090023fe07982780fc01efc07982780f801ef807982780f001ef307802780e001ef307002780c001ef3066027809801ef3060027808001ef3056027805801ef3054027805001ea804f00a004601efe07982700fc01cf307802700e001cf3060027008001cf3054027005001cf304f027003c01cfe07982600fc018fc07982600f8018f30660260098018f30600260080018f30560260058018f30540260050018f304e0260038018fe07981f8027f00f303c004fcc1c0060009ff03cc12007e0087c03cc1200780087983801200600087982e812003a0087982b012002c0087982a012002800879827812001e00879827012001c00879826012001800867831418204f02281078a0c4e2811202081ff03ffe81f7e40f3e6073f1038f781bfb40dbd2069e7033f081877c0bfba05ddb02dec8167440a39a04d,0xbea0bae0b720b360afa0abe0a820a460a1709e809ac0970093408f808bc08800844080807cc07900754071806dc06a00664062805ec05b00574053804fc04c004840455042603f703bb037f0343030702cb028f0253021701db0192017c01660150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0xea03df402bd4073c80579012fa039e4067d80dc067680a404b9808eb011d500a8016a807402bd00a8016a806402b900a8017a01900ae6013d804ee013ac03600bd803c0172c01a00bac01a00bd8034017e00d005c7013801e3805c00f3805c00f3803c00f3802400f14012005d0048016c00f6005ed4757e2c703d846affe07c03cc0fc078fe07983c00fc070fc07983c00f8070f807983c00f0070fe07983800fc060f807983800f0060f307803800e0060fe07983300fc04cf807983300f004cfe07983000fc040f307803000e0040f307003000c0040f3067030009c040f30660300098040fe07982e80fc03afe07982d80fc036f306602d8098036f306002d8080036f305d02d8074036fe07982b80fc02ef305d02b807402ef305b02b806c02efe07982b00fc02cf307802b00e002cf306602b009802cf306002b008002c,0xa0409f009dd09c909b609a30990097d095d093d092a091708f608d508b6089508760857084408320820080007e107c007a00781076307420721070106e106c106a006820671066006480630061805dc05a00564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x5e8296f41735a0a9052ce826412b9609b045d582341173608d045e3825c10f4e097043d3822410f2e089043c5821e2c10b0e085f207502af903a8197e81e40ebec0d602bde06b015ed03580af681ac097ec0da06bde06d035e7023809fb81a40cfbc0d2067da065022e903280975808f3808f98197d816c0377c0b601bba05b00ddf02b805ee815408b640aa045b6013e605bae013a201900a804c0240114009f407a01dfa03d016fa02d00efd02080f6080f403b0407a02dfa03d01dfa03b00efa03b016c101e80efc80e4033e4072029e4052019f204101cc101c8066080e4053e4072037e406e019e406e0298203901bf500af5012ca015,0x7c707b2079d077b07590737071506f306d106af068d066b06560641062c060b05ea05c905a80587056605450524050304e204c104a0047f045e044a04360422040103e003bf039e037d035c03480334032002c902a80287026702460225020401e301c301a3018201610140012000ff00de00bd009c007c005c003b002700130000) else (0xf30640123cc17c0bb04f8274075e60be05e02ec13c09c01d4001820ad0548280081e60f00748320151fe0f306782bc13f7e04001fc0fa06e02f00f80770007c83cc1b00c1be01fc0fa07a03c81700791003881840520200088038011e60b805b82bc12c036f305e02ec15e09a01d7303581900c70434001fe0f307702fa5c06e01f00bc04600e9d01e807c03c01d80a8035dc0be05802bc14c08efe07803bc1d40e606750018008002080f8060020c105b810406f9e0c105b813c06fc50668327d01820bb05b82901296004001840bc05c0280082e007d03a81c40dc05d02800c2c007903881840bc0580280082fc08003f81e80ec05e01f5c010007103601a00a0030c105d8104077c20de06e03601a00c1e606b033818e086f3059fd83cfdc1e7ea0f3f3075f9839fac1cfe60e5d906a8317741b20d5f306df9835f6c1afe60d5db06af203501980c80628213f417a09dfd05e82b6f415a09dfd06082f70417a09dc105e82b7f417a0bbbd05d8276f41760adc105e82efe4172099f906082e704172099c105c82a6e416e099b905b82a7041720b7,0xcac0c8a0c410beb0ba10b650b290ac50a880a3109cd0984093b08ff08c20878082107d8078f0738070906cd06aa0661060a05a6054204eb04940465041c03e003cb03b603a1038c03770362034d0338031602f402df02ca02b502a0028b0242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 13 then (0x70236183cc0c205f00fff83e41e60e006082f813df00f304c0104073f20f30788360171d40da0670330197d40da066032c115b40ba04f026c115c80d406603201680ac054011004b901a80cc06401100480140060025b40e406a0330190045c80b405602a008802400a0030012da07202d01580a80128b81c80b405602a004af207401e00e006402400a5f40e803c01c00c8048014b881d007803801900900291f03a00f007003201200523207401e00e006402400a4740e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63506001032f18d417403ae046ed07001836d1abc1ac0d402b0152d415fc13801cb5057f04c0063961c5c1cc066e2c6ed0720193811b641b405ad6068706601339683c01d407003575639683a80d55501140840050013b483f81f007e03c76b07c01e38a0ce02071409c040e202eb8803ae202db88036ed60fe03f76b07e01f3b41d07581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d41606d315feaa02181080060025f810007f03e81b80bc03b01bdf810007f03d01d809e03edc0608274134099f807982d8082039,0xd7f0d330cdd0ca10c650c290bed0bb10b420ad30a890a1a09d00986092f08d80881082a07d3077c074a071806e606b406820650061e05d205a0056e053c050a04d804a60467043503f603b70392036f034c03360320030a02f402cf02aa0292027a0262024a0232021a020201ea01d201ba01a2018a0172013300cf0078003c0000) else (if page < 14 then (0x3cc1dc0ce05f027bcc19c09e00f7f83cc1dc0e105f7f03cc19c09efe07d03c813c09a03b01bfe03cc1e00ed0664001e60e106002e013207802079838417009904801e00e0010e060f303f81c40de064ba40f3048021009e01f0078012fc03cc1820b804a00b0051c0c1e607f037819009fc08d860f302f813c03ffe0f30770378183f80f30700374199e60c1048fc83cc1d00d8060f9833015807d03881b7f01e60ac04e00f78a0f306082f816e0ae0547f83e41e60c9060f141fe0f306082dc13c098f807982d8130039fc079837419809cf807983a41900a8f90798384182099f907983841b00c1fd079838419a0c1d5e0f303f817c0a804ff107603a01c20d006082c2e803cc13c01ef305d02b008203df307803b41980ac8003c81d80e806102f01700b00380104001f20f307803041510007c83cc1e00b805470235783cee008003881b809e04d01800b7cc1a20cf0628244109e60e006e8330139c406082ffcc1c006a03301900c1d58e06071037819005f7c04001f40e806c02e00f2700b8044012008003c0140060027e03901bc0d4066032013805c022dc05e02741320910464b80dc03e01800bc0477e04001fc0fa06e02f00ec03fe60be05e02ec15403ae204d80fe06701f00e005e016eac71707503980e206f017e082741340990466a83341780a004e8233c01c80d406903301900900280117f03c81c80e206e03401900bc05402800f8076030011004ad807003681a80c804c0164001fc0f407602f00f804001f00d005bcc1780b80520252aa021009e01f0078013f81e60e006f827bfc1e60f106f02fbcc13809804a8213cc17c0b805b8278130036,0x12ea12ae127f1243121411bf1183111f10bc1070100a0fb10f650f190edd0ea10e7f0e430dfa0dbe0d670d2b0cd40c980c5c0c200be40ba80b6c0b200aca0a980a5c0a2009a30959090f08ea0886083d080107de0795074906f20683061405cb0581051d04d40470041703db039203230266020f01920156010a00ce009200560000) else (0x6402a01200890430213e01e00e90730390191f00f007483981c80a8f807483981c80c80545402601200890430213f01da0ea0720330159fe0f3078838419f0007f83cc19e0befd07983c41b80bbd80608274132088ec06082b415208ce2832410b55003e0110078012fc08003f81d80c205b01f00eef008003c81d00e206701bc001f40e806b01d80c005a024fe079030814006e01f00cf101fa0f106082be50072035019006e03001680a402400a00400123c03e01b808003e01a008801f901a80c8037014809c02400a0025e02300f805b82000f205801c00dc04a02000ccb009a03c01800b4054024e282dc06f820be05c02c013e09d0207142000fe07e83e41e20e106482d81200780380182d8120036008554017807c01e004e282ec077dc0be05802bc13608bc004f026012006102000876c1abc1ac0d49d02e807c03b01c80a8035c402080ff811ac78811e01f008003e019007002fc41c80d4068833c18a084b002000c2058027812404001fba00f304e0072d30260031e20ed05b82bc153760b705802bc14c08e045f702f81600af055023bfc1e60ee06f02fbb817c0af055029811d0007c83cc1d00b8f307001800b405602a55400500180097401e609800c7983c00e006a0330193cc1780b70520274133abc1e607f02f815003ffa0f30760370183f80f30768330159fc0e006f83681ac0ced620f3fd07983b01c20bcd5e0f303e81740ac01d8e01840aa03b00f8077701780a004e8268119e60e106002dc0e206902000a73c17c0b005782a814de60c005f02bc15204001b79833813c040,0x122311da1191114810ff10b6106d10310ff40fb80f7c0f400f1d0ede0e7a0e230dc00d6b0d2e0c960c320bc30b2b0ad40ab10a5b09b609870948092508dc0886085407fd07da07c2075e070806a40672064d061105bb0572053604ed04b004670435040303ba0371032502e902ad0264024c021001c4017a013100ce0085002f0000)))) else (if page < 17 then (if page < 16 then (0x2fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017804001f00d005801d1e02f00f804001f00b003a3c05e01f008003e01a0074b80dc03001780a804c00eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d805001847807c02000f806802c00e9700f806002f015009801d2e03700f806002f015003a20050018008002200e004440060020008803801800888014006002000880380191802c00e004001900a002230038010006402c0140046783241600a004c824411d1c02e00f004001d00d00523805c01e008003a0140064400a00300100044018008ff07983c41bc0cf060f703041760af056823a000ff079833c1820aff106482e015a0a90444001fa0fa07a03b01770007c83d81e80c905c7082f813e09a04b023bc01de0ea073033815d0007083781b80d80684600b002000c8058011c00c00508270130090bc05002741340940464041fc0fc07c03c01c1d00b805802a414c088e805c02c01520a40446502a813408e046022fc01800b105602a01210007c83d81e80e805c7c83d81e80e806c02e2f808003e81e80d805c8003fc1f40f6077037a000fd07d03d01b80bcf807003641ac0d404c7c03801b20d606a0323801b20d606a03201312803400c00520260047003741b40d40660273f01c00dd06d03501997c0b005782a814c08e8003c41dc0ec07402c3c41dc0ec0740340161fc0e006f83681ac09e9601b006002d0150033a01b00d00648318111b00b8050026412c0888003841bc0d80680282000f107703b01a00b08003c41dc0e806802c3201300900448218109b00b805002641280888003fc1f40f606f02faf814009f04d025811dbc0be050027c13408e,0x1376131f12c81271121a11c3116c111510be106710100fb90f620f0b0eb40e5d0e060daf0d590d020cab0c540c0b0bc20b780b2f0ae50a9b0a520a0909bf0975092c08e308990850080707be0775072b06e20698064e060405bb0572052904df0496044d040403ba0371032802de0295024c020201b8016e012500dc009200490000) else (0x11103d01780b805b025006a2204a015006801c00c005c4408c02600b0038010007a0811804c016007002000f6003f81f40c204f00e8046c007f03881840b004f0105f80fe07d038813c07601f8e01f40b603b01000740290007883b81d00d0056c001e20ee06482a4123d00b805802a41480879601b0078030016808e000f90798380170098e283cc1820b7053025bb817c0af05502a411de60be05b827c1320368003f41e60e005d8273841820bb05782a40810006082ec15e0a902070832417009904b02462c05601b006002e0068003f41e60cd05dc001f20f30648307e41e60f106082a7fc1f20f306c0307fc1e60f106082bf9815c0a8053821b9816c0a8053821b9816c0ae053821b901580a80528212aa0210047c4067813f0010007903b016008203e01e00800320168003f81e80dc05e02080f80780380180082000f207603a01840bc05802800e00411e02f00f806e02000f80680331e03f813c07c02000f80680236004001840bc04f02480800331802480e004001900b0052f008003c81d80e206501c5f010007d03d015408a03cbc02000f207402b80e002f18030815c06e02000c8052f807d03d01d00e2061016f0830417c0b805782b40817e03f81e80ec07102f00fa9006802c01400920460045e010007903b01d00b0038bf02000fe07a03b01b80bd7e04001fc0f407603700faf808003e81e80e806c01e5b00f807003681a80c804c9701b807c030017809801d0c02600b003800d0050012c008003081780b005001058010006102f01700b0020b002000c205c02c01400412803400e006002901300925806c01e00c005a02a0124b007803001680a804800c9401a007003001480900112c03600f006002d0120032f008003c81d00d005801c5e010007903b01d00d0038,0x146d141613bf1368131112ba1263120c11b5116b112110d8108e10440ffa0fb10f680f1e0ed50e8b0e420df80dbb0d7e0d420d060cca0c8e0c520c160bda0bb50b920b080a7e0a01099d093908d5087e082707d00779072206cb0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)) else (if page < 18 then (0x8003c81d80c205e02a8140070020d5c0e1068813809980050024810407c03c01c00c004001d0088016b00dc04f01f00f007603001780b404001d005f1023c03e017808003e019005fe83e41ec0e106c02e38811e03f816c04001f00cdf807883601a00c90630064022009d5c1c5032e5c079830415e0ad01d6d807981e40b2019dd80da06b03535784781e605e02a00f806e01f00e806c01d60413801cb0209800c6ae0660132fc02b00597e0150028d5c0ce0276c206a01536d83680b5970180040cb80ba01d63405b00db1a02b805da18190048bf40ac05400b0051b641c00da030016b811abc3880f804001fc0f206102c015807002000c80238812808c016008202900c80478817e08f02000fe057010007e3c06102b80f806e02000f806bf01e00ea07202f01600ad0550292f808003e81e80f205c01e7f03f41f40f807a03801b80c005e70235785801a808003e81840bc054028012408a020e284e80f403e01e00ec06e01abc02000f207602a81140713605b01d807c03801b80c800f3a05d01fc0d603e01e00ec06400b80030417c0b00500102aa047807c03700f806803201100271419a085e203040830007883b81a00cd06082b68007d038810407c0290107983c41800be04081f40f37c04001f40d806102a80f38812e038819c07c02f016f9833c1800be04081f40f3280388194070030014809af808003e81b00b604d01ddf010007d03c81b00d603b9400dc06002d01480980117c04001f40e807103580efcc17c0bc05b82a413208a9600f006002d015004400b2802480e006002901300923803c0100074034011002de010007903b01d00920389d81e80dc06c03581280557903b01780b0057023005afe04a015006801c00c005df40f405e02e016c09401a,0x143c13cc138d12f6125f11fb11b2115b10e810c31077103810060f790f540f2f0f0a0ee50ec00e9b0e760e510e2c0e070de20dbd0d980d590d1a0c660c020b9e0b3a0aca0a730a03095c08f808a1083d07cc0782070f06ec06c90672061b05c5056e051704c1046a041303bc0365030e02b80261020a01b3015c010500ae00570000) else (if page < 19 then (0xe0617e07f039010007f03e81900bc05702780fbe41e60e807082e2000fa071037013406002000e8046aa01f40d806102800f006002d012008003a011aa8110028012406002d010007c0237004001fc0e206c02780c002355022004f02480c004001d008d5400c8044014009d6065d0e28130091ab838a04c0247102fc11e04001fc0b603e010007ee008003e81c40dc04d0180046aa004efc0fe04001fc0fa06e03001680a804e01f00ec06e01e00958010006102a814009a02000ccb00d804d01e00c005a024008ca0070030014808c011c80c005f02d01580a804e00f004b9f1bb6300380100064026008f907983c4192099eac7032aa04b80dc06401f00bc0520110070013811abc22208003701840bc054028013c09a045010003afc08003f81f40dc05e01d80bfab1c0c2fc0fe04001fc0fa06402f013c07c03beac7032aa04b815c06e03200f80760300178038009c4070827c13a08e043d540248044014009aa804f008803c00955022005002781140600200088033b5071026c07f035019007c038017804eaa044009e04d02280c00520200088012aa044009e04d02280c004001100300126c0b601f00e006e026009f101e20cf05782b411d6004001f40c2058026808002355029c06e02f015c0a004f024807c0360170070013ab1c0c10007d03d01a80cc03c01800b404800caa802f008803c00910027812406002000c804401d10027811406002d010004400b10028013c06002d0100044017100278124060020008801e20050018008002200e002c400a004f01800a4040011003f6a381f030bf03f81c808003f81f40cc06402f013c07d0007c83cc1e20a98f017809e03e010007c02c01194019c09203701800a4023c0c1c807203501980c9c08d5e65d0b0035019008003e81840bc05402801140413a05d01fc0ba05b01f00f0076032f1074033c19a0af056d5409704a015c06501f00ec07003701800bc052011e040f302d01580a90006102f01700a0030010004401c00cbe02000fa074026811407800d8f016c09e03e01d808003e00ee046af030817c0a804f88013c0600200088030011c408e82a00d003001480800320088f01840b603e01d808003e0168f017807c03b010007c03a016,0x197418da189e182e1794172116bd1657161815d915a7153614d214ba13fb1397133312e9127a1262121811dc1142108e102a0f900ee90e9f0e600e210dae0d2e0cae0c2e0bd70b8d0b290a8209e809a9094508e1087d082607cf076b075306b9067c061805c1057504c1045004070360032102a4024001dc0190013900c800640000) else (0x27812408a03801800b405202000e8064023e007d038814009204101800b40520089802c013c082037010007c03401900a7e02e815804101e80b31a03d817c0b8059025806dfe0ee07303781b60d6068033c19a0c80277141f20f3020e002000e206e027813408203801800b4041c082c00f304001fc0c205e02a014009a02000cf5638b83a81cc071037813f5785801e608003e81840bc05001000670010006102f013c09204101f00f00400198003cc1e20d006783341900c505782a0122084f307002e816c06002080ff8103cc0c205f02a013ffc1e60b704f826406dc0c1f80f303881b40cc064dc05001f00c005e026010004401c008ff079833c17c08f027f160e283cf8b85c01fc0f304001c40d004f02480c38b83f81e6071037813ffc1f20f3070833c15fc20cd05e0274128091f3057013c02200f00255405701b80d003e01c00c005e02d0148038010004ce06402400e20610288042aa0440120084028012406002f0100074022004e203f41b60be055027ee00f004001c40dc0610248104053d58e0655409604a00e206a03300f007003001680a7880f9048f4037687102fc07f032017807c02f015f1023e08003f81b80bc03e01800bc04dc404001fc0e206b02f00f805e029e201fc0b603c015008003e019eac6b12aa071013808003f81c40c806102a007c03bc08d5e5540e2046013806101800b405202000e80665011c01e00e0060029013008003a01a002f02357955038811c08c02700c203c014808003a019e205f825c08003f81b80bc03e01800bc053c40bf04780fe07102f00f804e02000feec2aa071023811804e01840ac03c014808003a0198003e81e80d804d01e00c005a02400efd03d01d00d803c01c00c806002d012008403bd5cd63c407b02f81700a904f821eaa046013003801800a404c02000c805802800aa0038018008003201600a004401c008e203f01e00b805782b41537c0b705782a81520910477100fe07d01068706601f40ba05a02b0076f808003e81c40b604d01de362e882b8150037013e3405702b007602bafc0f30480043ab1c5c1e607f03881bf8810007903c417c0af054e3406082c405c02cc681c407e03c015202e0167101e40e104f82741215500520110050027ab1c5c2e00ea07302000fa071034014009e030,0x1a3219a9192c18af1866180d1783175316c9162f15d6155614cc143413de1392134912f01274122b12061186113a10f110a8105f0fb80f620ec80e7e0e0d0d660d430cc30c450bd40b700ac90a22099708f0086507e7074006c3062d061505be052404a8045103fb03cb0372031b02cf0290025e021201bb017c012300d9009a0000)))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then (0x4b80e406402780f806e03001780a804401200700280097106802b014009104701a007803801800b405402900855406702100f2071037015c0a004f024810405e004eac7032aa04b80e206e03200f807603001780380092e05701c80dc06401f00dc06002f016804801c004bf04781fc0bb03f81c40dc06101f00ec03e01900b5c41a00ac050024411c06c03400f007003001680a7c010007d03c81c40d804f01e00c80600290120052fc0fe04001fc0fa06e03201780a803e01b80880253b06802c013809104700f007002000e80680320168e01f40e4037011008003e01d00d005c02400c0057301e80ec06e034019c0bc05c02d812808c02600d4501d00b805802a812808802a00d005001c00c005d041e00cc04001c40d805c02781340600200088033f018008003f81f40f406e02f017008203e0186002a010007903b01a008203e01e00c0052026c004801600a004902080f806002000c804401d740ae03d01b807c03b01800bc05a02a0070033f81e00c003f81c40d605e028010407c0300106b107003500fa079030815009e04d01e00b4041b408003f81d80bc05c02d813c09a03e01d806af812c05d82000fa07101d80c005a01be206e03601a00a003c01800b4054024aa8110042014009e0450180080022008aa812e037019c07c03b01800bc01c004f403e01e00ec06002f015009803400e8003f81c40ce05e02800f806002f0074001e40e806803081780b005001c0082f012804001e40ec06801800a40117809402dc10007903280dc06002996047006002d015008003a01a008ff03e81e80f205c02780f8078037e203fc1e40df06a02f81700a604dc001f40f206701b80c0052024bf02000fe07603681ac07c03b8801c40c2030010004401c008bf02000fe07603701ac07c03bbf02000fe07d03380ec06e02fe204b80d603e01780a403e011fe07d03881840bc04d01d8082fc07f03c81c40dc05e01f00defe08003c81d80c203700f80663c05e01f00ec04001f00e803a000fa07402d80ec04001d00a4b80e206b01f00ec06002f007720350198052025009002800d100278124060029010004401df40e8071030817809a03c0104780bc03b010007c02c00ebe02000fe07d03a0134077f20e106082f817609d02071025c07103580f805e0299400e0060029013004400b2c01d80c005a024008802e5807d03580ec06002d0125f010007d03a01ac07602dbc02000fe07903a01a006fc407983701700a004e8266aa0440120084028013c08a03001680800320119601b008a03c01800b400b00071036012408a03801800b404001d00c8047380dc06902f014009e04902280c00400110074a00e204901c00c005a02900cd540a7044019c06e028013c0920450180080022004,0x1f4b1e991de71d401c991bf41b4f1aaa1a06196118bc1817177316cf162a159314fc146513ce1337129d12061188110c108c100c0f900f130e960e250db40d430cd40c630c000b9c0b380ad40a700a0c09aa094608e2087e081b07b7075506f1068f063805e1058b053404dd0486042f03d80381032a0290023901a2010b00a70000) else (0x17e03f81f40dc05e02080ee3803b0100074028011005c7007602000e806402200b8e01f409a02000e80500237003e81c40dc06802800c23809c030816c07601d00cdf80fe076038816c07601fe205fc07c02f01680a40237c03f81f40c205501e00efe41e20c105f02f015e040bc01fc0fa07902c00e006f7804001fc0f207402c00de3c07f02b80dc04001f00d4400a002d010004401c008be02000fe07d03a01b00771802c00dc04001f00c8052fc08003f81e80ae03700fdf010007d03601840b603bbe02000fa074030816c0777807c01f40f206102b80df8803001780b403e01d008c001c40dc0490148098023c403f81f40e203e01780b6e007d03881a00a0041016c780fe04f017808003e01ae202f815e09f04e8247cc17c0bb05782b4075e60be05b82bc152036f907983c41c00c104c7101e60e1067827c1331c03e813403a019008e7830416e0af05502a65807d03280c005a02aff07e830416e0b00204700fa0550100074035fa0f306e03301760acf306082dc13e099020de00fe07d03c812406f2705900e806c0330114fc16403a01b00cc0455105900e806c03301145c16403a01b00cc0457b05900e806c03301157416403a01b00cc0454505900e806c03301156416403a01b00cc045cfc1fc0fc03f01f39f83f81e007e03874107803000e0040ba409c0480070021c4079027c13a091cbc0c0048010002174813009000c0042e9027813001e00c78832415a0a904cf4030415a0a90537e83cc1e20e1066f101c20c1058703011df825c0fe06782b810007f039019009e03701800bc05a0260110048009d58e065540bf04781fc0e404202000fe06402b813c07c02000f8013f017608003e81e80c205e02800f8076030017809804001d007554066827412008d0420140076030016809002200e0040012f0136078832416c0b0054826410007903b00f8070037,0x1579152214cb1474141d13c6136f131812c1126a121411bd1166110f10b81061100a0fb30f5c0f050eae0e570e010daa0d530cfc0cb20c690c200bd70b8d0b430afa0ab00a670a1d09d4098b094108f708ad0863081907cf0785073b06f106b20673063405f505b80579053a04fb04bf04830447041703ff0319023e017300b20000)) else (if page < 23 then (0xa80340184092030014806402200ef3078833418a0c105782b41520289c027813408203700f8074034019fe07d03b01b809e030017809803f0007903a01840bc05c02b80dc0415008003c812406002901200800334104c01a00b00300148080032008fe05b81fc0fa06101d80dc03e01df006781fc0fa07102780ec05e02dbf82000f207603880e00600290135e02c00f804001f00c805801c008ae03f813c06002f015008003e01ae202000fe04f01d80bc04001f00d7803901800b405402000e80680191f05600c005a02a010007403400c9c03a80c005a02a010007403400c8003f81d809e03e017808003e01ae003f81e80ec071030817009e02088013c092030014808003e0118003c81c20d006682ec13a091e202780c205700f806402800ef205602600d406603200b00317e04001fc0fa06102780ec05fc401f007c03a019008803801155038803e01800bc05a029008d540e2047807c01f00c80440137c09602000fa06b01d80c005b7c04001fc0fa06502280f007755022004f02480c005a020008d54088014009e02d01480800232e03f813c07c03701780a40232e037013c07c03701780a4023fc0fa06102f01540a003b0104780fe06101d808003e01d00b46013005f02b80dc04001900a7101f807f03e81e40d805801c5c010007903881b00c2029008cb80e206701f00dc06002f0157100ec02f014808003e019008fc83841bc0cd0628304132060f206d833c1820be04f827411dc40b082b806002f01680a402355022004f02280c0040011007fe83341820bc05682740f8041e203f41d80dc05e02b413608cf907983c01700a8030812403350030014809804001900b0017e010007903b01940600290137903bc1ce0b805802ac1520a4b203501980c803a01b00cc0456403a01b00cc04400a0030012c80b405602a00e806c0330114600c204901c00dc03e01900a7d03a01c40dc06102680f00612f02c00c0052026010006401110027812406001f00c8047fc1c20c105e02e016009f9b02d808203b01b809802dc408f01fc0ae02000f80773c1920af054825811c087e203701b00c10500274133c40a080f805e02d01480463807d026808003a019008c700b803b010007c03a00c,0x195c18ec187c180c179d172d16bd164c15dc156c14fb148c141c13ab133d12cc125c11ec117c111810b410500fed0f890f250ebf0e590df50d910d2b0cc50c610bfd0b9b0b370ad30a6f0a0b09a7094308e0087d081907b3075006ec0689062605c3056004fd049a043703d30371030d02b60260020901b2015c010500ae00570000) else (if page < 24 then (0x1d58e061c405702000fe07d01780b4053d00dda1c407f02000fe07d01800bc05be00ec07002d00f80740320160088022aa05040d003c01d80e006e02d0148046000f907503a01ce0e405f02dc15203696047015804101e00b405401d00d0047e010007903a01840b805701b808003fe008003e81c40dc06801c00b40520089d04b017407a02080f007602f0168032000fd07903c41c80e1066830415a07cac03e81e40ca03801800b40540290136002ec10007d02a810407602000e806aa00d005001800a404802000c804401db80bc03e01800bc04c02000f805801d5c06e02800f806002f016808002200bfe06802780ec07003701800bc05a029c0048014008203e01e00a40320110067f03e81e40ec05e02c010407c03b01c4001e40d006102f014007002000c8022b80d003b01c00dc06002f01680a401d0007903b01d00b0038010006402c014d804d01f00ec06002f016809802200e9001c00b4052026010007402200e0045e025008003c81d80e203801800a404d3007d03c81c4092038010006402c008ae05401fc0f207101f00dc05e02900779028012406e030010007c0320110074601f20f607402e00f0075010006402df008003c81d80e80680148098048008ae03400f807603801780b40520260074a023009801800a404c02000c80580230007903881b00ca05001e00c005a02a9203c01800b4054024010004401c00ce805c02c015408802400a0030010005fe07d03701840bc05c02800ec06e020d625540e205fc13c07f030807c033fc0d604f02680f007602d01200338817009a03c01680a404001d00d6102780f806001f00b004401c008e206c02680f005a0290100044011f40a004d018008003a0190088022aa02000e206502800f007002d014ff03b019c09e04901b80a4048008a003c018007c03a0140088038017f40e206102f014009a02000e8033e816c07c03c01d80a804001d00cc001f40f405501e008003a0140064001f40f405501e00e006402400ed5408e00ec04001d00d0064022006be04b010007d030813406002d008f102fc12e04001fc0ce03e01800be000fe07d03a01b80d805e01d80df400f006e03001780b40540290064001f40e806102f016c0a003b01055409400e0060029013009002200afa07103400e006002d01480300110006102d814007801f00e8068019c403700f806002f010007c03200be204f01f00bc0540200088038011bb0388141030816807c01f00e806a600b0050010007c032011006001f8817805401e40e205802080f80538004101f00c004001d00c803c00fc407f83f41e40a004f827411c01e,0x1dd51d551cd51c5a1bda1b5c1ade1a6119e4196618e8186b17ee177116f5167815fc157f150314861409138c1310129312151198111b109f10210fa40f270ea90e2c0db00d340cb80c450bd60b670af80a890a1a09a7093808c9085a07eb077b070b0698062705b6054604d7046703f40385031502a4023501c2015200e100710000) else (0x26c0b6037819c07c03801b80ca5807d02680f006002d0148032c208003e81d00c204d02280f004001d00a4001f40e206e030813408203e0180083a01820b805682a40dc05001f00c005e020008803ae008003881940a00450185c0100071037019408a030b002000c205e02a81140410007d03d01c40dc06502280f0061dc0c105f02dc15e0a904774037698d02e00bb04001c40dc064028013406002ee283d817c0bb05c02dc15e0a9bf82000e206e03081780920450180083a01c08d5e17e04001fc0f607703881900bc05401f00dfc019c07f03801bc0c802faa8110028011406002f010004401e00cb002000c205502801140418d02740ba05702b00fe07d01f00f0076032ba04001fc0fa04101d80dc06002a0106ec0b002000fa06102f01500a00490228083811abc2c00d404001f40c2054028013c0920450107603341780bb05802bc15a091d6216004001fc0fa06102a014009204501074035785f810007f03e81900c205401f00bf341780bb05802b414808be806af0bf02000fe07d03701900c205401f63405b02b8150027ed46af04001fc0e206e03201780a003e01d80c005e00ef004001c40dc061024810407c03c01480835887142f808003f81f40e206a03301580792c03e81c407803001680a8053d0426c0f207802d815c07001f00e006e029aa8110028012406002f0148080022004fa071037014009204101f00a4041b60c105f02dc13e0990476d830417c0bc05d82c8154041db06082f81780bb05902b4116041b603b01b807c03801b80c005e02600f80640234105b01d80b003e01c00dc04001f00ccd82300b603b016007c03801b808003e0198801c4092030010006402200e8003f81d80e204f02680f805e02d00fc001fc0e106c035418a0a004f5f010007d03a01c40b804d020fe02b013807c02080f6e012e03e81c40dc06702780f806002f008d0416c07f038819c07c03801b80c0053da8d5e12803881a807003001780a40114103401240700300148080032016a804c02000d0058024810407c03c01800a40400198003881600a004101f00c00400190088038011c0c1d40e607201a80cc06488030413a09a04c825806002000c004401d2006e02800f806e02f01480800320110074801b80a003e01d80bc05a02000e804401d1905d82780dc03b01800bc04001f00b003be010007903b01c40ca03c01c00c005a02ac005b82780bc04101e00dc05e02a00f8047f010007f03e81d00e203b01780b4049fc0c205b01f00f007602a01000740337408003d010407603701800bc05a020aa811004802100a004901780b4040011e046af2aa07102fe06101f00bc03e01da004f01c00dc06001f00c8050022008,0x1eaa1e461de21d571cda1c361bdf1b881b311ac11a6b19c4196018e2182e17d817581701167415f7156a14c3146013d3134612f012631224117010e610590ff50f680ee80e790e230dc00d500cb90c3b0bb00b4c0acf0a6b0a0709be093308b5083507c407200689063005a5051b04910406037c02f2027501f9017c00fc007c0000)))) else (if page < 27 then (if page < 26 then (0x13c09804001840bc04902280f806e01f00d0066000f106483141820b805b02c015c0ad054d801000790308178092041008c001840bc04f02480c005e02000c8046f808003e81e40d805c020f102f014009e03e01b80a404001f00c804401d50071034014009e03801b80a403e019008803bc01820bf05882b0150090fe07603881b80d8061028013c07c030d6065d0e281840a204f8e017004001d00d0033fc1dc0eb070833c19a0c6057824758197438a0558003f41d80e106682f01600ad048c400a004101800a40320110066b10a082000fa07902e0160082038e820f807902780f001efd06682f015a0a904882323007902a80dc04001f00ce002000d004101f00ec06e02f01480238a83f81e00ce05701bc0c802fe7e0fe078033815c06f03200bf57071416c0ae05401b809803e01800bc05202400765e2e882e816c0ae05601a007003001780a401d0007f03e81e40dc06802f0160076038017e5c05d02b815802beb06082c015c0ad052024411808ad6210007f83b81c80de05f02ec16f978bf20f4060829012804101f80bf881b80d004101b80c005e029012003ab80ca03c01d80dc06002f01680a401d6e08003c819407803701900c0052014e203001000790328104060029e203000fe0790328104040014f207403401840a004d024810407002000ef101800ae03f81e409e04101800bc01d800ac04e010007a03baa812c09401a007603801800b405202400e8066aa071025c08503700f806002f0075b828013e0990488216fc07101e60bde203e81780af04d022eaa047c0dc03e01e00c005e02d015004757071400bc407903841ba09d04ceb102f815009e01ff1072834019a0ca0648232c015c09e04101f008003e01d00c803b00120058027812408203e01800800320110075f81fc08003f81f40dc06402f015006e02200f804b5783f00e206d033019005ba00b005002481180600290100067811abcaa811e030815007c037017808003e004ce04001b80c205e027812408a030010004401d4104001840a004f026811406002000f804401dd00dda08003881900a004d01f00dc06002f014803a000e206e028013408203e01c00c005a020aa804f017803c009a2438a0ce06602000fa07103080c00410007f83b81bc0db068033c17c08e0277403981820b805b02b815a0a9ec06082b41540a9fa06082f81760b70550107ab1c0c25c071037019007c03b01b80c005e00e,0x1ba51b0e1a831a1f19a2194b18b5181e17c8174c170016b61646161415a3153f14cc1480142a13d3135612f0128a11e3114910bf108010100f9d0f2a0eae0e310db40d500cec0c630be50b9c0b020a8f0a460a1409ca094a092508db089c084607ca0733068e063505c6052c049503fd035602cc028d020d018f012c00f0009a0000) else (0x2f808003e81d00e204d02080771a02d815c0ac05401a007603801800bc01df40e204d02080f806002d00e80475707142e008003881b80d804f0185e010007d03c81c40ce038013de010007d03c81c40ce05701c4001ec0e206e035814007c030017803b5707142f811c04001f40f204101f00c003a019d5c1c50a082000fa07901e00e006002d014d0410007d03c812408a03801800a40490007d03c812408a04101f00c003a0198002080f006e02f01680a40320118003881b00d004d01e00c005a029008f1410007903a01c40ce03e01d80e006e02faa8111037017807c030017808003e01900700123006102480a404001d00cf883b817c0af054829811d3c07603701800bc05a02900f8022000f2074038812408203e01e00c003e019fd07903c41c80e1066830415a07cdc03e01d80c005e02d0148038019f40f2071026811408203e01c00a4041fa0eb05e02c015e0ad0525e02e00f807803b010007c03a00e0065b020008203e01e00e006e032018009803e0198003841bc0c906283041600a0048823a000fe07d03b01d00bc04d02080ef1a030417e03601775638184b80e206401f00ec06e030017803af014007603701800bc04001f00c8044019ab838a055dc05e01f00dc06002f013007c03a0190076b032e87140cbac0cba1c5038814409f0007f03e81b80bc03e01d80bc04001f00e803bf41e20bc05682a8148091d6065d0e2814409e0119701c409e03701800bc05201fe060e404001fc0e407103701900bc05002780f805e0110077563819ac0cba1c50b8039010007903881b80a0030017eb032e871400bac0cba1c502f00f807603700f8074033c506a82e809804801d4001840b8055028011407802000e8033e817c0bb0550268075ac42c008003c81c40c205e02a014009a020e106f03701b00cf04f82477c16c0ae02080ff58858010007d03081780a805002480838a0d505b02b806c02ee046b032e87142c008003e81840bc0500104b007803001680a803a01b00aef02e816c0ae02080fe000ff07e03ec1c20de06c035019e0cc064df010007d03d01e409a04501e6b104001e40e2064030815009e0490180082000fa07a03c81840b805002480f00410007d03c81d80c205e02e0124070020bc02000fa0790340160071ec0ee073833c1920af054f883b81ca0d006282c3b017e0bc05c02c015e0ad05482226c0b603f81e407c03b01c00dc04dd00b805802b4152088,0x1bb21b4e1ac11a5219df197b1917189a1800177316f516781608158b15001466140f13b9134a12c0125011e11165110f10930ffc0f7e0f0e0ecf0e420db90d940d0b0cd90c8d0bf60ba00b540af00a2f097b094908c9087f080207b9072c06d6069a061a05d0054304df0496040b03a7031a029d022001c90173012a00ba00490000)) else (if page < 28 then (0xdc04d02280f807603701780b40538d016c0ae03f80ff1a02d815008003f81e40e206e02f014007c030fd06d82f014009f04e8252e008003c81c40dc05001800a7811abc2c008003d81dc0c205e02a0140041b80c205e01f00dc06002f014807c03200eb603f81e40e206e02f00f8070037019005b7017807c03701800bc05202000f806401d0006102f013408a04101f00c005a0290104400c204d01800b40400110075a82bf84782200c102f00f8076030010007c0300110074400c204d018008003a0110075e02e013407c03c01d808003e01d008803a000ff07e83d01b60bc04ec001fa0f4078833417809d88014008202d010007402200e8f017807c02000f804fe01e008003e01d00d004c01c00c8f044018209d04c817807c030010007c0300110074a00d003001780a40220079701b807c03001780a403e0078f017807c03b017807c03200bdd816004001840bc05402801340400198003e81d00e206102f017009e02d00ceae0e282000fe07d03c813c07c03b01b8066000fe07d03d01e40b004f01f00e006f840bc05c02b814007002000f8064029e008003e81c40dc04901680a4033f40e206e03401400600290130023e01c20de06d83501a00cd06403041312802480dc06002f01680a6b80fe072037019009203701780b40520120070012b80e406e034019007c03701800bc05a02900900380090007f03e81e40dc05e02e00ec05f5c08003901c40dc064028013407c03701780b402400e0027d03c818409202d01480463807d03080b404001d00d00473418a0c104e8268133fe0f1076034019e0c10584001f40e206e02e014009a04a01800440190007d03c81840bc04f02680b40330007d03c81840bc05002680b40337f04001f40d804d01e008003a00c8003e81e409a041016808003a014be047010007d028813408a03c01000763c03e010007c02600ebe047010007d036013407802000e80335707142c008003e818409e02000f8076f013605b02000fa07903380f80700370196ae0e284a016c04c01800bc0520249601f409a03c01800b4048011ff06d82f81760aa04f80ea5807d03580f006002f01680925007903380e006002f0148092000fa07903601ac0b605002681040197d04001f40f207102080fc06002e01680a65007902480c0052024003de010007d03c81a00ae038be02000fa079036016c0839a0c105e02e813c09d04c8244115e00b0050024411c08003e81c40dc06801e00e006002d014eae0e2814409e011d5c1c50b802b010007d03881b809e030,0x1ce41c751c361b9c1b461ae21a5519cc194218b9182f17cb171716b3162a15d3157c151814ce146013bb13641300129c121c119f1112109510190fa90f3a0ebd0e660dc20d110ca10be30b8e0b2a0ae10a8b0a010991092108b0084007c2077806fa067a05ef057c051804c2045e03fa037d02f2029b024401ed017d00bf00800000) else (if page < 29 then (0x17804001fc0f2074030815406fac438817e09702dc10007f038819007c030017f1017e09ff006002b815009002000c7880ff05ff141fe0fd07c83901b60c005b02678a0f206782f81600af05502a0130091046021809f0007f83f41e40ee072037817c0b78003881b80ba0500268114060020008803aa00d005001800a404801f00c804401d7d04001f40f207103701b009204501c4001f40f207603881b80d004f02680e2f808003e81e40c204d016c7807602f010007c02c00b8c018409203801b807c032005e202bc1520a604882381177401aa0c506082ec13e01e00e4001fe0fd07d83e41e40ef07202e3fc1fa0fb07c83c81e20b7cb80ba05702b013c09c04801e808203b0185d006e030411801c00c4001fe0f207203781820be05782a411d740120010aaa0a804f00a004401eba009800c5d004f007ae80270039740b4e022ba45a90115d004f008803de40ef072033c15fc20bb05b82bc14e09f047021006f7e02500a804c02400f2071018009bf81f80f804081e00e2041de05f02ec16e0a004f8238109c507b03d01c80c105f02ec1700b705782b01280848003e81e80f207103701b0078030014fe03c01d40e406603041740b005702b4153b80bc056828013a094048c001fc0fa07903b01b80d003e01d80e38a0cc06402e80ca03af107083701b00c105002475418a0bc05d828013e09d8003e41e80f106c03441820be05e0283c81c80c105f02ec1600af05682380755c08003e81c409e03e01d80c005e02d008ff02000fe07d03c81d80d603b01780b6000fa07902b80dc04001900a73f07c03c81e007803873e0e203e010007f03c80c005e029b802000e206e03281400610007903b01c40dc06502800e0061da8d5e08003f81c40dc06402f0140076030017803a800f006002d00e806803201100771410007f03e81e40dc03b01b806bd01820b805902b4152094cb812e05d02b815806e01f00c001d10027813406002000e804401d3a05d00f807803b015004ff419a0bc04e82641230007e83b01b80bc05002741198d016c0ae03901b80c804101800bc05a02900900380100048c01e40c202000c8058011fa0db050027c13a099,0x18bd185917bf179c1746172316b2160d159c151214951417139a134312ec1288123111cb115a11041077102b0fad0f880f3c0f170ef20ecd0ea80e830e510e150da50d320cdc0c790bd40b570acd0a7709fa09b0095a090408860809077f0702069f065305e005890519047204030392033c02c90265020e01c5016100a000490000) else (0x3ab1c0cd6065d0e285c01c808003881b809e030016e3405702b00dc04d01d80c005e02d013009001d80080024810407c03801b80c005e02d014f5639682f81760af04d01fc0fa07b01d75638185f01c808003e81c80cc06402d8136f808003e81b00d605b026c700b803b010007c03a019f1066830415a0a9046580280124082030016808003a019008ce80fe06b01f00f007602f00d50410007902c01240700300148022000c205802080f8070037018007c03a019a804001e409203801800a4040019b082000f205802480e00600290047903b816408203e01e00c005202401000223203e018008003e01600880380160089b826006e030014809803e019008db00f807003701800a40460160044001840bc05c02680c004001d008803ae807c03b01800bc05a029010007403400cff07e83ec1f20f2072038419e0beba0554088037018208c04201c40a0049018008002200e8c015c09202000f8064023fe0fb06d82f01740a004e825358197438a06e01f00ec06e03001780b405355025c06e02080f806002f00d805c02200e00271017e0af9404600a204902280c005202000c802358197438a0e5d6065d2aa071422004f018008002200894046016e03701800a40400190088017701800bc05202000f806402200ce203d817c0af054825aaa071023c05b01f007c0320110027101bc09f04d025811d55022005002480c005a020008803a5011804c00dc060029013007c032011c681c407902a0082031f30780278120061028807b880c00308154082021e203f41b60be05e028013e09d045eb10a082000fa0790308154082038fd07882f015a0aa0488233b584001fe0fd07d03e41e40ee06f02b40fd0007f83f41f20f207703781ae0c5054ff83f41f40f907b83c81e20c505df903b01d00c205e02e016008203801076908003fc1e40f106782c015a09103e01e2000fd07c83c81e20d4068033c18a0b00425540e2050407c03c01800bc04001f0027f03f41f40f807a038019a0c005e0276020f907883000233a05d00f807803b01900340179e06102e016009e03801800a404001900a00472e87142000ff07e83e41e40f106782a4098048ac04801b00a00300170048012dc0bc04101b80bc04001f008de010007f03c81840aa03801bff03cc12a07e00e00638812e08f01dc07c030017808003e011eac7032aa030010006e032010407c03b01c00c005e00e0025e010007f03c81600aa03801be002ec16e08003f81b80bc04101f00ec06e030017d8010006102f01540a0020,0x1cca1c231b891aff1a7f19f2199b194418fb187f181b17aa172016b0163f15b6153814c7145713da135012e0122c11d5117210e5104b10280faa0f780ef80e7a0e0c0dc20d4f0d050c920c140bc80b720b280ab70a4409ee096108e3087307f7076a06df065f05e205a5054104aa041003ae034b02e7029e0220015f00fb00570000))))) else (if page < 35 then (if page < 32 then (if page < 31 then (0x7703041600af055027c11dc4070837013a099aa81c40be816004001f00c8046000f2074034819c0b003e01c00dc064016aa81c408881c40a0030014808003e019008c400e2061018008003a011006001f8811e01f008003e01d008801f880c10580282220c004001840b0049020808003f550220050018008002e0110040013581974aa81c5088013c0600290100047ec1ee0f20778392800ec06002000e806402200e005d540e204b825003001780a4022006aa811d036018409a030010007402310030813406002000e804400f0007103701a00a003801800a404c024be01f40e806c030816c07803bfe06002b808003f01b807fe01e40f106682b415209103c810406202fd6208003f81f40f206102a013c09203e01c0082c208003f81f40f207203701900bc05401f00e0044012d5e0fe07001840be054027f102800c002080f0060020e060f00386b12aa053819c08403701780a8050027813403e004e283c01c00d106702430010006802080c005a0290100022aa07102f012c08c02000f205801c00c005a02000c8047880c105c02c013c09c04c0242aa04b00d803c01d80c005a00c00370303901a80cc064c906282e01600ad054829a2005002680c005a020008803ae807c03c01d80c005a02a010007403400ccb05d0270137e20ee07603901b80d4068032818a0b00548230109e40f107582f81760b705782a7c81e20e405d82dc1600ad054eae2aa071422004f0180080032011e406a031418209d04d026412c084aa805e01f00e004001f00c805002200e005001357071428208003f81f40f407901e00de6c0b603f819c07c03801b80c805f9e0cd058027c13a09104762830417c0b0054828013e0990440102e007d03c81c409e03001680a78803f00fe34070830417c04001b00b8059780b803e01d808003e01d00c803b8a13a07703b01d60ca05d00f807803b01b806a3806102680f005a02000e80678a14105b01e40ae04101f00ec06e0199d02e807c03c01d808c035fe0e106082f815e0910206b032e871410007d03c81840bc05001e00740330007903b01d00c204101f00f0060019c004001b80c204f02080f806002f013007e5806c01e00b4054024008c780bc037017808003e0190077403041600ad0548222000fd07603ac1780b00568232000fa07903881b80ce05702781340710007903a01c40dc05802800e0052011,0x1b1f1ac91a8c1a26199c190f189e183a180a1799172616a6166a15fb1588151514b1143413d0137a12f0125611a4114b10f410cf10280fde0f6e0eba0e560de30da40d4e0cea0c600c310b8d0b2a0ac70a5409e4094a08ca085908030786072206ff0699062a0592052e04b004590403036902ec0262020b01a7015e00fa007d0000) else (0x17804001e40ec07403080e00331c03e818407802000e8068029c406082c0123c0c38817804001fc0f2072038815407c02d010007c03babc1c007903001680b20198e01840aa03c0100074034014bf45d105602a004bc40bf04b810007f038817807c02f00771023a08003f816c07c02000ffc027813007903081680b201eaa81c404c015c05a02000f8074032014e201f40f2055010007c03a019ba40c105f02e01600a104f810002a010e203fc1e60c102770307e03cc0fa071036819aaa07102c211e02800c005e02000f80478107102c20f304001e40ec07103081780b404e010007c02378079838010007903b01d00e206a03000df8103cc0f206102d01675783cc1c008003e81e40e206102f01400760380107101fe0f90790304121f40c205e02c014008203e01c00c00419781740b604f010407e037ee07302f816c0b005782a81510007f83e41e40f1072034019a0b0ee07683ac1cc0be05b02c015e0a8f005702a0120041018c001fe0fd07a03ac1780ade283fc1d60be05e02ec1640add003c01c00c005a02a014809803a0118003f41f20eb06e0307a01900b805802901300900448213981bc0d6068033c1940c80580280132091047013a000ff07e83d01d80db060ed033017c0ba05802b014009f04e024411c08704271419c0cc06402e809c03a8003fc1fa0f907903bc1c80cd06282f01710007f83e41e40f106682c0123c506e83341900b005402801300919700f806002f011803aaa04b025004901e00e006002f01680a4022004aa805e02e00f807802000f807403200e0060012000f207883901a00cd06082b411802caa805001e00e006002000f807403201100255408801c4092041010007c032011002460070037014808003e019002c001fc0dc06102f01640ae04f01f007c0231e03f813c07c03b010007c03a011f206002f816e0a004f826412dc407d02bc15a09af9079038417c0b7050027c1338007f02080f007002d00e804401c008c0030814008203e01d80e006002000880380117e03f81e80f206102f00f806ffa0cd05e02b41540a40467101fc0c0057010007f7e04001fc0f407902780f806f8007d03c81d80b004101f00f0070030bb03e81e40ec05802080f8076038008d800fa06102f0160092020008f101f20e10608274081f20f307083601200400086f02dc14009f04d023b7019a0bc0568274134094,0x1b1d1ab91a551a251971191818b4187517f71793173016b0164c15cc158f153614b613f5136a131e1277122d11b1115810f5108410140fcb0f740f100e940e4a0dda0d360cdf0c3b0be40b590af50a840a3a09a00906088807fb077b0717068d061c05b9057c0519049c040503a1034b0301029d022001a3013f00f5009f00560000)) else (if page < 33 then (0x35885801f20c104001f40c2054028012408a020cbe1c50b802000fe07d03881400617004001e40e206e0280104053dc0ea07383781ae0d0067833018c04e8003f41d80dc05e028013a09ac103c81d00e206e03081780a0049020c001f60f207883b01c80e106803041617809b02d810007903b01a007c03801b805b841820a104800780300108003f41f20f2070837c1a80c18003c81c40dc06102f01400920300104001fa0f107783ac17c0bc05d80eb2f871410007903881b80c205e02680c00410007e83e41e40ef0720324183e20ee067830417c0af05502132f87142e208003f81f40f207102480f00714f04001840bc0500268114060020008803ac2061028013c08a04101b00c005c02901000780320118003e81d00d605001e00c005a0200088038019c509d01ac07c03b01b807c03b5006802c014007003001480800320110074001e40d006102f014007002901000640235007f03c812408203801800a4040019c105f02e015e0ad050010357071413805e027813007c03b01800a404001f008803a000fa07103081780a004f02680c005e020bc046010007903a012408a0380100064029fe0fd07703ac19e0cd05540017008203e01e00c004001d00d0066000fe07902f013c06e02f010007c0330007f03f41f20dc06d03041750007c83841bc0c906082467813407c03b00f807403201600a6ae0e282700bc04f02080ec06e02000f80678a0e106682c015a0a80500260122084d805001800b405401100700300117809e04d01f00ec06002000f807402200e88014005e029010004401c0088003e81e80f206102f014009a04501e0083fc1f20f2078839019a0c1054c0014008203e01e00e006001d0088038011fc0f807803a81d00e706b033818c0b6057029b0817809a03e01d808003e01d008803a000fa07a03081780a003b010007c03b1f03381780b005702780dc03fd0023c07202f015007c037010007c03a012007001358197438a08003f81f40f206e02780ec06f4008c030010005802080dc04001f00cf0236184781b40d602f013c07c02000f807403200e8003f41f20eb07083341790007f83f41f20eb056c001fa0f907883b81d00d4068033c1900c50424b00d804d01e00c005a02900ef703841a00cf065031815e09ff9074039c1600af05682a76107141a94005f828410004101f00f0071d58e066b032e87140f2071027812408203e01e00e0060020b002000f2071030816c0b005001073f07f03e01e407e03c5c410007903b01a00600290137602f01760b005782b41490007d03d01e40ec06803080f007001de203b819e0c105802bc15a019,0x1de61d4c1cd91c751bf81b941b171a991a0e19b8195418d7186617d917751712168515fa154814b1144d13c3133912bc126611b21128109d10470fca0f4d0ee90e920e230d960d180ca90c200bbc0b320acf0a4509ae093208b5085107aa071d069f05f805a1055704bf045b03f803a2037d0319025801e7019b013700e100640000) else (if page < 34 then (0x7c83c81c20d4068033418209f0307f03e41c20cf062830413c0990304001fe0f907903841a80d00668282000f9079038419e0cd0500182000f9079038419a0c1058028013c09d04881833c19a0c105802a413a09104279039019e0c105f02c015e0ad0424001fe0f907903b81a80cf05d82bf880f105782b41230007c83c81c20de0668304122060e203b81600af0470213c81e009e03801a80cc06400f7101e40f005782b4123e40f004e01c00d40660320072e8030414201c00c5d0060828403c01cba00c10508078031c407f83e41e40e1e203fc1f20f2078f903841bc0d6067832418a0a004e826408b5541e40f004f01c003d5541e40f004e01c00395541e40f006001c00815541e40f007001c00c15541fc0c803f01200455e09f0478213fc1e40e106f8353c81bc0db066827c13a099047021003d3e0910478213b01760b0056823010d9e09f0478212000ff072035019e0be05be682b411a086cf048823c109dc0be05782b415208e04257e2aa804ac015541200120086782bc11e0848a043021358955023c08402f015009e03e01b808003e004ee06f02f81600af050027c11c084cbe16006282000fe06102f01500a004f0228080033fe0e706f03601ae0c604f8266000ff07e83e41ce0d8064de026c0b604001e40e805701f00e006e026ff07c83c41dc0e406a033c1920c50580212000fa07a03c81c40dc06c0280124079c80d4068033c19a0c806383141600a00488238109fe0ee075039c1bc0d0067832817e0ba056027c13408c0427f83f41e20ee074033c19bb60cd050027413208c045ff83f41e20ee067833415e0919e04c02400c2041010e002000f207103701a00c2050024810407c0308003f41f20f207083781b40cf066f7034019e0c9062824411c08d044813af017004001f40f2071036019c0a0038be02000fa074038818409a041e283d817c0b805b82c814dc509d01f40d603c01d80dc05f0007703841bc0db067832418a0a00276082c015a0a90478213c81e20ed07483901a00cf064831411c04edc060827812008c0308104042010,0x17bf174f16df166e160a1572150f149f142e13f11380133612d31289122611e711a81169112c10ef106510190fcd0f810f350ee90eba0e7e0e010dd20d890d5a0d030cd40ca50c4f0c2a0beb0bbc0b9a0b000a9009e90986092f08a4081a079d06f9063b05e5058f052c04e3044c03db035e02e0027c022501c1014300fa00700000) else (0x6b10e205f02f008003e81e40e2064cbe1c502080ff2f87141f20f1070834019e0a0f907b03d01e20d805c6d834019a0a004e826412208e04268033c19a0cb06282801320910427903901ae0d006783281920af04b8213781ac0d006602d814009f04e026012208e04402136c1940c705882a813e0910470224109b00d0066828013e0990488238110084f906b832414009f04c8247e41c80d806a034019e0c906303141520a004882132f858018a08003f81f40c205e02a014009e0450104001fc0f407103701ac0d005e028013407dfa0f2070835c1a80d00678324141e40e406782f81600af04702100740360167883b81a00be0578280122084bc02000fa07902480e0052019f2077039019e0be05802bc15a084be05b82c815209904b021c06d7c09602000fa074026811407803001680a6000ff07e83c81c80d406782fafc03b819e0c105f02dc15e07903881a78a0ff07c83c81c80de06a030417c0b7ba010007f83e41e40ee072035017c01ef207083581820a004e8250119fe0f2072030415e0a90488213fc1e40df06e83641a809ef206d035019e0a6050027c13a0990470220109e40da06a033c14009f04e826411c0860425b82bc152091047eb82ec16e0a004e8264123f20f207083581a80cf0500274123780bb05b8274134099048c001fa0f907903841a80cf0668266aa83e01e40f003c01c2000f907903841a00cd0608266000ff07e83e81e40f1072035017c0b7e203f81f20f207883000230007e03c41dc0ea074031417c0bb05802bc0757402000c105f02e016001e00e5d0060828413c03700e005ee902f01760b704f02680c204101080435017c0b7057828013e08e04380db880f207082ec17009d04cf101e40e104f8267880f206e03681820a90500274133bc0cf05f02ec16e0a004f8212000fd07083781920c1048c001fe0fd07903b81c80de06a02fb880d5060828013a09a04c82135783c01b40d606a01c2000ff07c83c81dc0e406f035017d0007e83e41d80e806a0324183fe0f907903901c20de06a033c17d740130037011005c014004de06782f81760a004f8264109f20f2070833418209f048f101e40ad0548290122086042f883341760b0056823010d920c105802bc15a09d0488213b817c0bc05d82c015e0ad0478210075e40e4067830417c0af0548238109fe0f907903901bc0d406082f816e036,0x1b0b1a981a661a0019b7194718d7185a17b6173916bc166615c2151b149114211397133412d0126011fd1172110e108e10100f900f2d0eca0e740ddd0d530d170cc10c510bfb0b8a0b3e0ada0a5c0a05096d090708ae082e07be0767072a06b9065605ff058e052a04de046d04090399034002dd0287022301cd016a00ed007d0000)))) else (if page < 38 then (if page < 36 then (0x65c079830413e03a00e7d03c81c407002d0148030011e60c105d827c13a03ab500f3070830415809f04e010007401c0088023e41e60e106082b4140040e060c1056828010207f03e8102fc83cc1820bf04f82000fe07103201780a004f008803b4383f41e60bc04e81c40da02ded60f30708324182078e283f01e60e0064830413e09d04c8213cc1c20c5060827c13a099d6065d0e282000fe07d03c817808203b01bf142000f807083501a00cd05e028013a08ce283f81e60f0037813fcc19e0c5058028013a0910426af0bf03f81e608003f81f40c805402780fbcc17009e04c02400fe03f0087e83cc1e20e104ef083241820a904e8266000c105e02e015e0a00206af07983800c1c0c2fc0fc07c03cc0fe06402f013c07c03b8003f41e60e105e0276aa02000fa07903881b80a004f02681140700290088023f41e60e106082f013b0007983c418a0c10500274132040cba1c508003f81f80f307883041700a004f02700f20400084001e20c105c02b41400408003f81f40f206e02f013407c03bcba1c507981fc0f207102780f80760300097c83cc1c20a004c8250123e60cf0660314140099048823010997438a17007982000f207102780c005fe60ba05c02b808203f0178070031dac1e60f006282f015808103c81c71a071416c0ae04001fc0fa06e02f00ec035e60c105f02ec13403ab8050027c13a099048821f1a05f817e0bb04f82000fe07102f015c09fd041e40f007001c00c1abc1c00730320183ab1c0cd6065d0e285c0100071032013c060029e283f81e40f007001bc0c004ffd07d83dc1cc0de06d835814009f0477e83e41e40e10500264122060e283f81fa0f907903241820a004f8267f81d80ce05702480f806002f0148098017c503e81b80d603e01e00ec06e030017803ae983c418008003f81f4082029eac7030e2030010007f03e810405a029e282000fe07d037017807c03c01d80dc0359e0cd05002441160880425c0100071037019c09e0490184b80dc06702780f806002f0148046fc08003f81f40dc06701f00ec06ff008003e81e40c205e02e015c0a0037ff06d82f81760a004f825afc08003f81c40bc05b02780f8077280388194082038014809afc08003f81c40bc05702780f806fc407f83f41f20f20705f810007f03c816c09e03e01d80df4485f02000f107083781b008003e81e40b604101deb10e2050410007d03c81c40a8041,0x1b6f1b231ac11a7819de19881922186e180817bc173e16e8165b15d0158615231496143313f713ae135713251298124e119a115110e0101f0fc80f580ecb0e750e050d850d150ca20c150bcc0b760ae90a9d0a5e09c4096008e308800802077906ee06880608057d052704c3045203e10364030e029d024601d5018b011a00730000) else (if page < 37 then (0x79830015003e01d808c032011aaa0f305600b3880f306002bc13a0840280100032011aa81c404502100a0030016808003e019008f983801800be05d82dc0be040f3070030017c0b702000feaa04b025003b01c00b4052026008f983801800b704f010358197438a0c00308146aa05840bc03e01d808003e01d008d54088821407603701800b4052024008f982f816e0a604c821f880fa05e02bc13a08baa81c507982dc13208403701840a004f01f00c005e01f00880138183cc0de06402780bf5795501e605400f806c0320170024001e40d006102f014004001900b4001e40e206c03081780a00300148080033e6021e0617007e03cc10007d03c81c40a004f01800a7cc1a00c606002641220710348100053e40ce04f02480f806e030017809801df40e2050027812406002f0148098011ac0cba1c503e81e40e206e030814007803000cf982b415209d04cff83cc1c20cf060827ff01e60ba02080f7f01f00f307802040837007e03cc1980ac04001c40dc04f02680c3e01e60e005c028013e09d04c821f4016e0a004e826412208e0440213880f306082b015009c04c0213c81c40c205e02c013c06002f0148077880fa05e028013e099048821bfc1e60e106702f815c09ffe06802780ec07003701780b4053f00ec06e02f01680a401c008e106782ec14009f04b0246aa071425a0ba03f81e807803b01b80c005202400c80138a0fe07982e81620a904881f808203e01e7101c20b0057828013e08e0425d10e203cc17be60cf06282c0140099048823b8a0f307001fc0be04fe283f81e60c005d027008203000e6b032e87140fe07d03c81b809e03b01bf101f40e1057827c13a084e283cc1e20c1050027c13209003f810002100079830414009f04801c008002e00863405d02b815806e01f00ec064030017806801d8d016c0ae05602a009204501f00ec06002f0077e03cc1c20de067833018a0a004e0264109fa0f3070833c18a0c1050027c132084f3062830417c0af0500274132040f807983801900c105402801320940480212000f1076034019e0c1057e342aa02d815c099044821005e0270027141e60c105b827c133e80c105d82dc14009f04e82178183cc10007f03881900bc05002780ec05e01100775638b83cc0fe06f027f0207981fc0be054027e5d0e283cc1c20cc06081fc0fa06e02f00f8077c507983c41c20c105f02dc140040,0x1b371ad41aa21a241997193418de186b182217d6176316e3169a16501582153614c3145313c913b4131a129d122111a5110b10cf1086104a10010f760f060e960e320db60d520cfc0c8d0c2c0bd60b220a970a330a01099e095408e30863080c07810703066905cf054504c8045803ce037702f702ad024a01a30157010b00710000) else (0xe283e01e60f1067833415e0ad0547e83cc1e20c1056f101fc0f307702c015f3a05d01fc0fa03e01d80c8055a00cf064831c18a0af05682478a0f30780380180079038017808203e01e7f83cc19e0c005b82bc08197438a0f3070030010007d03c817806e02df3060028412207f02000fc077c0c2fc0f304001fc0e206e032017807c03b01bf141e60be05b82bc1538008003f81e40dc05e02080f006e020f90798244083fc0f807983c41800be05802bc1580a9048f983c419e0cc05802bc1580a80488223f81fa0f307883341800b005782a3c419e0be05802bc14c084f3078833c1980b005782b0153abc38a14107982e816c07f03c813c08203ed5e1c50bf03cc1740b603f81e409e04101b6af079817c0a804f00feaf079838010007903a01840bc05a02a014006fc407982f81600ad054eaf0bc03cc10007f03c81840be03801beaf0a083cc10007d03c81840bc03b01bfe83cc1e20cc05d82b413997438a0fe07983c417007d030814009e03ed5e17c0bc03e01e608003e81840a803b01bfe83cc1e20e105e02b7cc10b2801c00dc060029012003c00fd001e79702000f105f02bc14a040ff07e83cc1e20be057f6b0e203c41820bc05c02c0080020d5e0f3009dd02aa83cc1e0070d5e17e07982000fe079032015009e04101deaf34387101f80f307002000f201d00a6af079838010007f03c81c40d005a02800dc03babc1e60e003c81680b3c407f83f41e60f0070f141f20f302770307981c40de064027e002000f206803081780a004902080e0060020aa812804280e006e030014809002200abc04a010007903380dc060029d5e0f306782a00f204902080c0052019a803c81400920300148080032011007634079830414c0360175a707982a0051fe0f3070833c17c0afe203c415a0a98e00f007602000e805001e00bbc01e40ec0710328104071fc0f807983c00fc069014fc03cc15009c040012407003000e0066300f8079838009203800c8050023c20cf06082f813e096047710180041010007c03a019008f1023c02000f806402200be203e01e60e006002a013e09d04b01fc082019008d801f00f3070033015008002e00a0032011e204a02300fc07c03cc1c00a803e0104032011,0x195c18eb18af18651801179e171316bd163015cd153314e9146c143d13b3133612c61270120d118010f310a7100d0fc30f430ec30e6d0de00d530d0a0cf50c910c790c200bd70b640b3f0b000a7309f30959090d08c30893084707b0073006cc064c05cf05830551050804d80474041d03c7034a02d90283021f01c8012300980000))) else (if page < 39 then (0x2aa05fc1e606e02f013c09a0450088013e01e60f1070833c1900c506082f015a04f02065d2aa07142e20f303701780a004f00880380098d01e60bb0570103e41e60e10648304171dac3880fe07e0083880f307883841820b1cba5f80e283cc18206e028013c07c037017807c0238d01e60be05c021c06dc401f80bee803cc1820be05d82dc15a01c00c55408f83cc0dc05001f00bc02200ebf011f07983040dc06402800f806e02f00f804401c004e203e01e60c005d81c40dc0610280102aa053819c06e02f014009e00e0068024009c0caa812e07981b80c803e01b80bc01c004cba1c50bf03f81e608003f81f409e03ecba1c507981a80cdc507981a80cc05a02b5d0016809402400a0037101fa0f307083041580a804e7101fc0fc07c03cc0f1dac3880f106082f015a020e205001e6041e204d80f205701f00e004c01fe040f3009eaf2e815541e7c407983b81bc0cf05f02f017608bb803cc1800bb03881b80d00500207983c00e006f032013c05fc507c03cc1c20be05d827c12397438a17007982000f2071037013fe01e60f005f02b8102071020f980c72418a0c105f82dc1600ad0548280133d80ea06082e815c0ad054dd008f030414209e02f00ec06e02000f803bcc1820a104f82572e87141e60e003e81e40d806102f013c09003ccba1c507f03f01e60f107002e016e079028013c07803bbf83cc1700b7037017807c03b01b00bc05401f0077141e60f1070830416e09f0207f83cc1e20cf060827ef017009a03e01d808003e01d008803bc41d40cd06082e81600ae05682a7fc1e60f1067830416ffe0f3078833c1820bed6065d0e281c40c2051e040f303f81840be054f3078030415e0a903800db811ab838a16007981fc0fa06102e81640a004fcd05e02c015a0aa054ff03e81b80c205e028013407603701065d0e285801fa0f3070030410005e027f9830416e0af04b00db5783cc10007f03e81b80c205e02a014009203b01bf982400fe07d038817809e03b00f8058009c507c83cc1c00c806082dc15e09fcba1c507e03cc1e20e006082600fe04f01e00ec02d97438a0fc07983800fe079030813c07803b00b7141e60f1077038018c0c105f02d815e0ab054023811404001d80dc04dc0823c0f302f015009e03e01d80dc03e00eee07302d81600af05682a011c08bd860fe079817c09e01f,0x1aba1a3a19a3190918ca1881184217f81751170516e2166f15fc154814ca143d13b0133012f112a7125b11f711ad1154112410c0109b10690ff80f870f310ecd0e5a0df70de20d650d0f0c820c460bac0af80a5309ef09a6092a08ba0871082807dc0790073a06a0065705db055b0512046b03e1037002c9022f014900bc004c0000) else (if page < 40 then (0x3cc17a0bb02d8107cc1e00bb02d8107cc1e00bc05d82a4082018f305d810403f8008003c815c08203e01e00dc04001900b7102f013608c03cc0f203e01c00b805001f00d806401400600255507982a0051c405d82bc15a0a90477982ec0f0041aaa0f807981e3f41e60ec06682ec13bf20f305c02640e2069014d5507982700395541e609e00f7982ec082010aa81c407982e015e01f00b8013880f305e02ec17009fe0617e0bc05c01e60f003f81e40ec06c01f00ec0710007e83cc1e00bb0567101e60bd05d82b00f97809d04a01e60f005b82000f206402a00f807803b01c00dc05a02900f805f880fa05e02ec15e09f045f101fe0f807982bc10207003001078a0f305d8106fc03e01e60c506082f815e09e04380b404b7e01f00f306783141820be057821c05a025e283cc1820be05b82bc10f11056010405a02a00e806802311079820008203e01680a8019c507982f81760b704fcb02380f301680a803a01a005fb02f816e0af04f821c06d1e07982f81780bb05b817807403600f803bcc10005e02080f807803800f806801de60bb0577141e60c105f02dc15c09f043f1707f83cc1820be037813c05ffc0f305682040f2041e285041e60ae02f013c07c02e00f8046aa05041e6061027811407c01f008f141e60f006002b813804101f00723c05e027810406e02000f804400f974aa81c508803cc09e02d008eae0e284401e604f02400b402200ee283e01e60ae05401e009e03e01b8047ab1c5c1e606f02780bed383cc13c01ee7e0fe07e02040f20419401e40920300148090023740aaa140079833c0f204101f00f0071740aaa14107980f805e01f0074401e6045008803800b55038a14107980f803e0190088038015740aaa0f30700183880f305682a413f5541f80f303e72c0e203cc10007902080a75785c02c013a07f83f41e60be05d82000f2071030817c0a003e01e00efcc1760ae0206af08803cc130050027812405a0110077101e60ee06f033c17c0bc05d82e0153974aa81c507c83cc18208003f81c40a004f008803b2e87142e00f303f81e40e204faa80f303f81f40dc06102f014009e04d022804401c004,0x188a184e181217bc178d17031637160515bb158c155a151114bb14891457142813c2137812d11287123d114a10f3108210520fc50f380ee10e7d0e190dcf0d6b0d150c8a0c0d0beb0b870b210ad80a5a09e709760905089f082c07ae0762073006e4068d060d05a7055d04dd049e0461042f03d602ee02bf023f01c1011a00b40000) else (0x1c40be04e81f80fa07983c417c0bc05d82dc1640af04202000fc07d03a016c07c03c01d80dc03c01cf305f02bc13c07e030007bcc1760ad040016c083f80f305d826c0f801e00e7982ec10005b0208077cc1760ac03e016c08201d,0x2d50194013e00f5009f00560000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2566 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9039 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x10000000000000000010000000000000000400000000000000140a000000000000588480000000001160100000080000005880000050000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9040 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9040 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9040 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9040 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9040 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9040 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9040 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9040 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9040 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9040 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9040 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9040 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9040 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9040 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9040 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9040 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9040 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9040 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9040 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9040 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9040 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9040 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9040 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9040 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9040 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9040 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9040 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9040 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9040 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9040 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9040 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9040 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9040 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9040 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9040 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9040 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9040 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9040 ∧ rawSeed (2368+i.val)=rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val)<9040 ∧ rawSeed (2432+i.val)=rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val)<9040 ∧ rawSeed (2496+i.val)=rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 6, refAt (2560+i.val)<9040 ∧ rawSeed (2560+i.val)=rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2566) : refAt i<9040 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_20 : i<1280
  · by_cases he0_10 : i<640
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
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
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
    · by_cases he10_15 : i<960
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
          · by_cases he13_14 : i<896
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := seedPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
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
          · by_cases he18_19 : i<1216
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := seedPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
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
          · by_cases he28_29 : i<1856
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_38 : i<2432
        · by_cases he35_36 : i<2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases he36_37 : i<2368
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
        · by_cases he38_39 : i<2496
          · have h := seedPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases he39_40 : i<2560
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9040, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2566) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9040, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2566
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18109c6411ee0b72047b82db811ee0b66047b82af811ee1126047b83b18306208d705ab0235c169c08d707410235c496c08d705ad0235c232408d712af0235c06040b99046982d5811a60b4e046983a0811a624b6046982d6811a60e520469837d811a6081604698464811a6255e046980c081732089706b70225c2494089705ab0225c169c089707410225c16b4089706850225c0e7c089712bd0225c102c089706fb0225c1894089712cf0464407b6070a01ed89fc807b627de01ed89f1807b627a201ed89a8807b604ae01ed810f807b6040601ed808a807b6022601ed8316807b60a3601ed8314807b60a0e01ed839e807b6115201ed89dd807b6267a01ed8962807b60e2201ed8310807b60c3a01ed830c807b60c2a01ed820c807b60b6601ed8225807b6041a01ed80f6811a60dfa04698361811a6216a04698307811a60c260469830b811a60c360469830f811a60d6e04698234811ae08b6046b8951811ae197e046b848d811ae146e046b851d811ae0ab6046b89ee811ae1276046b822e811ae1fe60f0a8234c4fe408d301ed0234c1b0c08d3060f0234c184c08d306170234c186c08d3061f0234c4f4408d3122d0234c4eec08d312c50234c1bf408d310b50234c18a408d313ef0234c112c08d3020d0234c0e1408d305ad0234c0c2408d308d70234c18b408d3051b0234c1cf408d308a90234c3b2c08d3062b0234c16f408d302d10234c3afc08d303e30234c11a408d713fb0235c0e841abd0469892d811a608c6083e80f6c496c03db13d100f6c112c03db099900f6c18ac03db01ed0234c160c08d313930234c4f6427bd01ed89e8807b60c5201ed89f7807b6089601ed8106807b624b601ed84cc807b6070a01ed82d6807b6061201ed846b807b626a201ed810f807b60c5a01ed828d807b60a0e01ed839e807b6115201ed8315807b60b5601ed82d3807b603da0469846e811a625360469823d811a60c26046982ca811a60c2e046989ef811a60c36046982c2811a60c3e04698398811a608c60469841f811a61d0a046980178192a08c705ab0231c169c08c701850231c061c0c9501ed8225807b608c601ed81c2807b6061201ed89fc807b627de01ed89f1807b627a201ed89a8807b6043e01ed8089807b6115201ed8315807b60c5201ed899e807b624b601ed82dc807b60b6e01ed82d9807b6254601ed89c7807b6197e01ed80f6811a60c760469860c811a609720469835b811a626ea0469830f811a60b2a0469830d811a627be0469830b811a60b0a04698309811a60c1e0e4e8231c4f4408c706290231c4fbc08c7020d0231c496c08c709990231c0e1408c713510231c095c08c7011b0231c18b408c7051b0231c1cf408c70a370231c08bc08c7055b0231c172c08c705e10231c102c08c703e70227c4eec089f12c50227c4334089f062b0227c18a4089f05bf0227c3e74089f0ebb0227c4f64089f030b09ef407b6115201ed899e807b6197e01ed8314807b626a201ed8089807b6043e01ed8951807b6041a01ed812b807b6021a01ed8283807b60e7a01ed8316807b624b601ed820c807b624fe01ed8462807b6000e01ed80c2807b6031601ed80c3807b612b201ed8338807b6146e01ed8117807b603da044f84ae8172a089703090225c4fe4089713ef0225c4f8c089713d10225c4d44089701130225c04340897062b0225c16b4089704710225c189c0897046b0225c2494089706b70225c19040897061f0225c186c089706170225c184c0897060f0225c32bc08970e490225c4f7c089705830225c16140897047d0225c1cc4089708eb046240e1627f2038589f780e160836038589e880e1626a20385808a80e160c5a0385828d80e1627760385876580e160c560385899e80e16258a038582d680e160b4e038582d580e1611d2038584ad80e160b7e038582dd80e1608420385813f80e1604ea0385814080e1604de038589e980e1615460385825880e16095603858a0480e16276a038583e680e1610aa0385891180e16090e0385820980e160e5e0385825280e1608ae0385880b811f2061313f90184c4fbc0613041b0184c4eec061313d10184c3b2c061312c50184c16fc061313fd0184c105c0613030901c2c09d4070b028101c2c09bc070b13d301c2c12ac070b140901c2c4ed4070b122301c2c500408ad030989fe80c2627f2030989f780c2627a2030989a880c2604ae0309839e80c2627760309876580c260c5a0309831480c26280603098a0580c2606120385823480e16089e0385895e80e1623ba0385823580e1608c60385810681d920613140b0184c501c061314030184c4ffc061313fd0184c4fbc0613041b0184c4f8c061313d10184c4d44061302570184c1cf4061313bb0184c3b2c0613062d0184c18ac061306290184c4b14061310cd0184c4f7c061305830184c16140613030b0184c0c24070b140d01c2c112c070b076f01c2c0b9c070b031501c2c3aec070b040b01c2c1f04070b07c901c2c0e14089907c1810681f06046205ca8173c1e7405cf02e7039340e160812038589e880e160c520385831580e1627be0385818580e160b0a038582c180e1627760385896280e16219a038589f780e160836038589f180e1607be038589a880e16037a0385808a80e160c5a0385828d80e1611520385876580e16267a038582e080e160b7e0385818b80e160f06038581fa80e160f82038581c284a06250a1281825284a0625061281824384a0609de07528225c4eec089712c50225c4334089713f90225c4fbc0897041b0225c4f8c089713d10225c4d44089701130225c043408970ecb0225c50140897044b0940c1f242501140d89a8850360226140d8086850361d96140d834285036257a140d81c6850362502044a8a05c500c281713ff0a05c4ff4281713f90a05c4fbc281713d10a05c4d442817023b0a05c046c2817062d0a05c146c2817073d0a05c4eec28170ecb0a05c18ac281706290a05c4b142817125b0a05c1704281705bf0a05c1074281709990a05c157c2815) (ReplayFast.packedGroup 3 0x700c2c0614030f018b00c3c061c03db08eb00f6c256403db08c900f6c19ac03db122300f6c2bec1c9501d580f680756070a01d581848075627de01d589f18075627a201d589a880756047601d5810f80756040601d580de80756277601d58765807560c5a01d5831480756267a01d5835b80756124a01d58225807561e9e01d5823480756082a01d582ad807560c4a01d5823d80756039201d580ea81fca0ab706b702adc4eec0ab713d102adc18a40ab7062d02adc3b2c0ab7135102adc4fbc0ab7030902adc0e140ab701ed02adc112c0ab70f4f02adc16ac0ab705a702adc1d040ab713e302adc080c0ab701bd02adc046c0ab7051b02adc1cf40ab705ad02adc4ab40ab708c902adc11ac0ab7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x62b00c2c18b4030b08a900c2c1cf4030b135100c2c141c030b010f00c2c0434030b011300c2c4f8c030b13ef00c2c4fe4030b030900c2c0754030b061f00c2c186c030b061700c2c184c030b060f00c2c32bc030b0e4d00c2c4f54030b13df00c2c42cc030b058300c2c1614030b03d500c2c2374030b0e4f00c2c49fc030b0ec300c2c2314030b) (ReplayFast.packedGroup 1 0xc2c4eec030b133d00c2c4b14030b125b00c2c16fc030b05ad00c2c1064030b13d100c2c18a4030b))))
def a0 : List (Nat × Nat) := [(194,0x3cc176041), (371,0x1e20be05782a814c08e), (551,0x7101e60de05d827c13407c), (561,0xdb46af07981e40b2019), (565,0x6af0b003cc1c007903881780b4011), (573,0x1c0c2f817807982000fa0790388190076037), (992,0x17e04001fc0f205e02d80f8076037)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58100d3c4f7c034f070100d3c112c034f084100d3c3f94034f061700d3c184c034f060f00d3c1b0c034f0f2100d3c42d4034f062900d3c1434034f031b00d3c069c03730a8d00dcc0d1c037310eb00dcc12ac037304a700dcc10840373041500dcc083403730a3707ee4032e258a00cb89dd8032e030a00cb846a8032e0e8e00cb82c78032e0c5600cb82c08032e27be00cb83808032e089600cb84208032e1fca00cb830b8032e0c2600cb83078032e0d8600cb87908032e216a00cb83148032e0a1a00cb83708032e1ca600cb818d8032e019601b980fa806e603e601b980fb806e604ba01b98103806e6044601b980f6806e6034e01b981a3806e621d601b98210806e6082a01b98234806e60c4e01b98258806e6124a030880d3c1d1c034f062900d3c13c4034f062b00d3c185c034f061300d3c0614034f08d500d3c4eec034f03f900d3c16ec034f02f100d3c2624034f05e100d3c2374034f04ef00d3c1474034f05d300d3c0f840cc100cb89628032e277600cb80c28032e11aa00cb83a38032e0b1e00cb83158032e0b0200cb89ef8032e0e0200cb82258032e108200cb87f28032e0c2e00cb83098032e0c1e00cb83618032e0c5200cb82788032e0a1a00cb83708032e1ca600cb81fc8032e0b7600cb80658069e043a01a7812f8069e044201a7823e8069e03da01a781788069e131201a782f08069e11ba01a782778069e0a3a01a782e98069e07c206648065c4b14019713bb0065c0614019708d50065c1d1c0197058f0065c18ac019705810065c4f7c019707010065c112c019708410065c3f94019706170065c184c0197060f0065c1b0c019706e10065c394c019700cb00d3c0924034f024700d3c096c034f01a700dcc189c037304b100dcc07540373092500dcc0c24037301a100dcc158c122101a7812d8069e0c5201a782868069e0dc201a787298069e267a01a7892d8069e041a01a781368069e1d1a01a780d3806e603720385849280e161e9e038589ba80e1603020385841880e160dde038582e880e160fde0385820480e160826071680dcc09b40373062900dcc083403730a2d00dcc393c037301a700dcc096c0373024b00dcc18ac0373058100dcc496c03730fdb00dcc24440373081100dcc2c2c0373040900dcc392c037310e305064032e258a00cb89dd8032e030a00cb846a8032e0e8e00cb82c78032e0c5600cb82c08032e27be00cb83808032e089600cb84208032e1fca00cb830b8032e0c2600cb83078032e0d8600cb87908032e0c5200cb82788032e0a1a00cb83708032e1ca600cb81fc8032e267a00cb82dd8032e0b7200cb820c8032e0b6e00cb82d38032e0b6600cb80dc8032e010600cb804b8032e01960385806f80e1603760385823e80e1605e2038584c480e160bc20385846e80e1609de0385828e80e16142a038582e980e1607c20385832f80e160ac2038582b180e1611b2038582ad80e1603aa0385810680e1604da038582e580e162546038589eb80e1601a60385811780e16018a0385844780e161832038589a681d5a03ab125b00eac189c03ab04b100eac249403ab018100eac3f6c0b9901b98962806e6277601b980c2806e611aa01b983a3806e60b1e01b98315806e60b0201b989ef806e60e0201b98225806e6108201b987f2806e60c2e01b98309806e60c1e01b98361806e60c5201b98370806e61ca601b9818d806e624b601b982d3806e6070a01b980dc807560ac601d5846c807560ab601d580ea819060c4e0641825881906124a0641813e8190612220641810883f7a03ab056300eac496c03ab026d00eac230c03ab01d50320c3d3c122101b98962806e6089601b98420806e61fca01b98790806e60c5201b98286806e60c5601b98307806e624b601b980dc81906041a06418136819061d1a064180d3819061186064183ff81906141e0641848881906082a064188a983d3a037301b700dcc06e40c8306270320c12c40c830925018441786258a05e182d98178605e205e1817682112070b12c501c2c4eec070b018501c2c2354070b074701c2c163c070b062b01c2c1604070b13df01c2c1c04070b044b01c2c2104070b0fe501c2c185c070b061301c2c183c070b06c301c2c18a4070b04f101c2c1434070b06e101c2c394c070b03f901c2c16ec070b05b301c2c11f4070b02f101c2c0bb4070b098901c2c2374070b084501c2c13bc070b051d01c2c174c070b03e101c2c07b4070b065d01c2c196c070901ed892d807b60ac601ed80f681786096205e187a78178604da05e184618244203db018100f64156e034e055b833f8156e0c4e0924823ec103408fb12c5023ec4eec08fb0185023ec235408fb058f023ec18ac08fb0581023ec4f7c08fb0701023ec112c08fb0841023ec3f9408fb0617023ec184c08fb060f023ec1b0c08fb0f21023ec42d408fb0629023ec1b8408fb0e53023ec0c6c08fb041b023ec4cf408fb125b023ec0d1c08fb10eb023ec108408fb07bd023ec105408fb0469023ec189c08fb04b1023ec249408fb0181023ec3f6c08fb07ef023ec203c08fb0413023ec10240e2d04698106811a6034e07fe8225c42d4089702f70225c0e8421d50385831480e160a1a0385892d80e16070a044b82588112e1e9e044b81368112e1d1a044b846182442070b0f2101c2c18a4070b050d01c2c1b84070b0e5301c2c496c070b041901c2c09f4070b018101c2c07b4070b076301c2c0c24070b0a8b01c2c2494070b062701c2c0834070b0e8d01c2c069c070b08c301c2c4f74070b083101c2c3774070b0a3b033840c2604fa0309831480c260a1a0309892d80c261fb60309840180c2610420309857480c26039a0309810880c2608fa0309848880c2605e20309866d80c260e160309887183dc203db125b00f6c169c03db056300f6c236403db01d500f6c189c03db092500f6c19fc03db0fdb02e6407560ac601d582b08075604fa01d58790807560c5201d5892d80756041a01d580d380756118601d583ff807560dde091080c3c473c26ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4ff0068c157c01a305630068c06e401a302f10068c0bb401a309890068c075401a3134f0068c034403db04ab00f6c061c154500d183a3803460c5200d1830b803460c2600d1830780346030a00d1846a803460b1e00d18315803460b0200d189ef803460d8600d1801980346258a00d189dd803460e0200d18225803461e4200d18370803461ca600d1899e8034624b600d1857380346036200d18068807b6135a01ed850f807b6111e01ed895b81d9a03ab125b00eac244403ab072300eac249403ab018709ba406e60c5601b982c0806e624b601b98546806e6068e01b98255806e60e4601b982108230a034f022300d3c4b14034f13bb00d3c0614034f08d500d3c1d1c034f058f00d3c18ac034f) (ReplayFast.packedGroup 2 0x1a300cb0068c1d1c01a301850068c235401a3058f0068c18ac01a305810068c4f7c01a307010068c210401a30fe50068c185c01a306130068c183c01a306c30068c3c8401a306290068c143401a313bb0068c0c6c01a303f90068c16b401a305a70068c16ac01a308e90068c256c01a301f70068c07ec01a301ff0068c069c01a3))))
def a1 : List (Nat × Nat) := [(101,0x19701e60bb03c81840b403b), (104,0x32e05f82e20f305d81e40b403b), (195,0xe203f41e60e106082f01580a8), (234,0x7101fc0f306082f01580a803001680ac054), (549,0x3880f1067830415e084), (564,0x17e04001fc0f206e03080f806e01f), (685,0xd860fe07981840be01f), (752,0xf306082c415e0a5)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd805e8033e017200cf81898033e200e00cf816a8033e1bee00cf88598033e082a13488065c01140197050d0065c4cf40197125b0065c0834019701ab0065c2bcc019702310065c09ac0197068d0065c02e416d900bb830b802ee0c2600bb8307802ee0e8e00bb80c2802ee11aa00bb82c7802ee0c5600bb82c0802ee27be00bb8361802ee004e00bb8022802ee258a00bb89dd802ee0e0200bb8225802ee108200bb87f2802ee1e4200bb8314802ee0a1a00bb8370802ee1ca600bb818d802ee267a00bb892d802ee0b5a00bb82d3802ee0b5600bb8474802ee0b7a00bb8258802ee1e9e00bb895b802ee133200bb8106802ee035600bb8118802ee095e00bb8014802ee0c9a00bb8136802ee1f2a00bb8346802ee049a00bb81f1802ee017200bb89f0802ee1d7e00bb850b823720053062b0014c1604005313bb0014c0c6c0053058f0014c06140053085d0014c209c030d002789628009e2776002780c28009e11aa002783a38009e0b1e002783158009e0b02002789ef8009e0e02002782258009e06360027892d8009e01960027805d8009e133200278013800a6094e00298257800a610ba002984138061a004f07470013c18a4004f00bb0013c0834004f00cf0013c097c004f024f0013c091c004f00cb0013c4eec004f12c50013c0614004f08d50013c163c004f062b0013c1604004f13df0013c1c04004f10b50013c185c004f06130013c183c004f06c30013c1434004f06e10013c394c004f031b0013c4cf4004f125b0013c16b4004f05a70013c16ac004f08e90013c09ac004f08310013c0344004f08c90013c1934004f13950013c1bbc004f00270014c2374005302f10014c0b44005313f10014c1cb4005308df0014c224400530e4f0014c23ac1e8d0027812f8009e0a1a002784188009e04ba002781268009e267a002780e68009e2546002786fb8009e148e002783f98009e0d5a002784c18009e004e00298014806e60aae01b982ac806e6008608828068c02ec01a3026b0068c1d1c01a306290068c083401a3125b0068c266401a300cf0068c097c01a3024f0068c093401a301850068c235401a3062b0068c160401a306e10068c185c01a306130068c183c01a30e530068c4eec01a3031b0068c163c01a3133d0068c217401a308270068c061c01a308dd0068c237c01a313910068c073401a304ef0068c285401a309830523402ee019e00bb812f802ee049e00bb8126802ee019600bb8962802ee277600bb80c2802ee11aa00bb83a3802ee0b1e00bb8315802ee0b0200bb89ef802ee0e0200bb8225802ee108200bb87f2802ee0c5200bb8286802ee0dc200bb830b802ee0c2600bb8307802ee1ca600bb818d802ee087e00bb8238802ee095600bb8258802ee1c9200bb842e802ee104e00bb8305802ee11ba00bb846f802ee034e00bb885c802ee039a00bb8939802ee0abe00bb8138802ee017608008067c032c019f12c50067c4eec019f01850067c2354019f07470067c163c019f062b0067c1604019f13df0067c1c04019f044b0067c2104019f0fe50067c185c019f06130067c183c019f06c30067c18a4019f04f10067c0c6c019f03f90067c4cf4019f05bb0067c1064019f05b30067c0344019f01b90067c033c03ab047100eac12ac03ab04b100eac217403ab082700eac237403ab084500eac237c03ab01a700eac073403ab05d300eac13bc03ab051d00eac09c403ab076100eac28f403ab01dd00eac0f8403ab07f300eac33040d4900cf80658033e258a00cf89dd8033e030a00cf846a8033e0e8e00cf82c78033e0c5600cf82c08033e27be00cf83808033e089600cf818d8033e24b600cf84cc8033e019e01d5825380756095e01d5842e80756104e01868067c1d1c019f06290067c0834019f01850067c2354019f06170067c184c019f060f0067c163c019f062b0067c1604019f13df0067c1b0c019f00cb0067c06e4019f0f210067c4eec019f12c50067c1c04019f10b50067c1b84019f0e530067c496c019f026b0067c0754019f01b10067c07fc019f0f710067c2a34019f10eb0067c4e54019f07230067c1054019f081d0067c28dc019f00cf010cc035404330fdd010cc086c043302190184c087406130cdb0184c1d64061310e30184c222c061304e70184c2bf40e4101ff8135807fe0e8e01ff8314807fe09e201ff8286807fe0c5601ff830b807fe0c2601ff80c2807fe11aa01ff89dd807fe07f201ff82dd807fe05e201ff84c4807fe0bc201ff846e807fe09de01ff828e807fe0ba601ff80e6807fe07c201ff83328283a03ab026b00eac1d1c03ab062900eac083403ab061700eac184c03ab060f00eac061403ab08d500eac163c03ab062b00eac160403ab13df00eac1b0c03ab0f2100eac4eec03ab12c500eac1c0403ab10b500eac13c403ab050d00eac0c6c03ab05bb00eac28bc03ab082500eac105403ab00cf00eac1f4c03ab10eb00eac31b403ab115300eac237c03ab05e100eac237403ab0a0f00eac13bc03ab05d300eac0f840cc901b98962806e6277601b983a3806e6030a01b982c7806e60c5601b982c0806e627be01b98380806e6089601b98420806e61fca01b98790806e60c5201b9818d806e60b5a01b982d3806e60b5601b98474806e60ac201b982b1806e6037201d5854680756068e01d58255807560c9a01d58253807560e4601d5821080756036201ec80dcc158c0373055f00dcc1584037312c500dcc4eec0373074700dcc06140373058f00dcc18ac0373058100dcc4f7c0373070100dcc112c0373084100dcc3f9403730f2100dcc18a4037305ad00dcc169c037305ab00dcc23a4037302f100dcc0bb4037301d500dcc069c037301b100dcc06e403ff018700ffc4f6c03ff064d00ffc129c03ff042100f6c1bbc25d901b982d9806e60b5a01b982d3806e60b5601b98474806e60ac201b98321806e60abe01b98257806e60c4a01b98517806e60972098c80d3c16b4034f05a700d3c16ac034f08e900d3c256c034f04ab00d3c061c1545) (ReplayFast.packedGroup 3 0xcf87278033e0f7600cf84dc8033e082200cf82558033e033a00cf80c08497a017b0747005ec0614017b08d5005ec163c017b062b005ec1604017b13df005ec1c04017b0841005ec3f94017b0687005ec02ec017b0027005ec185c017b0613005ec183c017b06c3005ec3c84017b0629005ec1b84017b0e53005ec4eec017b03f9005ec4cf4017b125b005ec1064017b00cb005ec11c4017b04ab005ec09f4017b0181005ec02f4019f09030067c020c019f01f70067c0874019f0a450067c2cdc019f0df70067c4a8c019f05530352402f6039a00bd80c2802f60b1e00bd8315802f60b0200bd89ef802f60e0200bd8314802f6277600bd818d802f6267a00bd8962802f60b8200bd82de802f607c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbd8380802f6108200bd87f2802f6277600bd8962802f6216a00bd830b802f60c2600bd8307802f60d8600bd8370802f61ca600bd818d802f624b600bd82de802f6017a00cf846e8033e05e200cf81688033e158200cf875f8033e27e200cf842d8033e0e5a00cf81fa8033e07c600cf846f8033e084200cf88598033e112200cf828e8033e0ad6) (ReplayFast.packedGroup 1 0x2f6017600bd8013802f60e8e00bd80c2802f611aa00bd82c7802f60c5600bd82c0802f627be))))
def a2 : List (Nat × Nat) := [(19,0xcb80f305d81e40b403b), (20,0x3880fd07983841820bb), (93,0xcb80f305d81e40e003b), (94,0xcb80f307002ec0f203b), (101,0x3cc16e07f03c81c40b603e01d80dc05201f), (211,0x3880fe07983041780ac05401f80f8060), (246,0x1c0c2fc0f304001fc0e206402f00f8076037)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1009fc2374027f02f1009fc0b44027f072d0448403460a3a00d1854580346267a00d1820c80346039a00d185d6803460dde06908067c1b84019f0e530067c169c019f05ad0067c009c019f05ab0067c02ec019f11190067c4f6c019f03cd0067c475c019f01810067c1adc019f09250067c0edc019f06270067c1084019f134b0067c4eec019f031b0067c12dc019f01850067c4cf4019f12c50067c496c019f062d0067c46dc019f04230067c1094019f06310067c48a4019f09d50067c41ac019f05ff0067c1754019f0ab90067c1e84019f04090067c0aac019f05d10067c4854019f01b50067c282c1c9d00bb89dd802ee0eba00bb897e802ee079600bb83a380342004f041b0013c0614004f13bb0013c4cf4004f12c50013c496c004f04190013c187c004f061b0013c185c004f08d50013c184c004f06e10013c163c004f031b0013c183c004f0e530013c009c0177062d005dc23b4017711b7005dc1a7401770425005dc18c401770633005dc32a4017708ef005dc350c01770d83005dc237c017703e7005dc0fd4017702e3005dc42cc017703d5005dc4f2c017713cd005dc23440177050d005dc02ec019f00cf009fc0674027f01b9009fc259c027f0721009fc251c027f0011009fc24b4027f087d009fc069c027f0091009fc085c027f013f00a1c050c03ab014100eac13fc03ab079500eac25b403ab081900eac222403ab02110334406e6256e01b989c8806e6079600d080cec033c033b00bb00cec4eec033b061f00cec186c033b002700cec18b4033b042500cec106c033b018500cec2354033b031b00cec185c033b061300cec23b4033b08df00cec18cc033b12c500cec163c033b069d00cec0b8c033b10b300cec4f34033b03d500cec0fd4033b06e100cec183c033b0e5300cec18c4033b0d8300cec32a4033b133d00cec14ac033b019d00dcc069c0373072100dcc4adc037302f700dcc0f4c037312df00dcc4e54037302d300dcc237403730db700dcc25b403730e6700dcc08e41b3101a7899e8069e24b601a780088069e125a01a7804882022033b041d00cec033c033b00bb00cec187c033b061b00cec185c033b13bb00cec009c033b062d00cec0614033b08d500cec0c6c033b12c500cec163c033b069d00cec0b8c033b10b300cec4f2c033b08d100cec1094033b041b00cec184c033b08ed00cec237c033b063300cec4f34033b03d500cec0fd4033b11b700cec0f9c033b06e100cec183c033b0e5300cec18c4033b0d8300cec23bc033b0ca900cec4cf4033b125b00cec216c033b08dd00cec28f4033b018700cec4adc033b071d00cec2d14033b072100cec251c033b014300cec004410f9018780c28061e27760187842d8061e0c5a018783198061e084a0187818d8061e258a018782dc8061e0b4e018782d98061e05ee018781d08061e0e6e018789088061e22620187838a8061e0baa06ce8067c02ec019f12c50067c4eec019f01850067c187c019f061b0067c2354019f058f0067c0c6c019f00270067c1a74019f02e30067c42cc019f03d50067c0fd4019f06170067c184c019f08ed0067c237c019f06e10067c183c019f0e530067c18b4019f06310067c360c019f0ca90067c18cc019f04250067c106c019f05b90067c169c019f05b30067c1084019f085b0067c1dc4019f08dd0067c0344019f00cf00c3c098c030f04b100c3c0bdc030f03a100c3c1cdc030f121100c3c44c4030f071500c3c17540d9d00d1896280346277600d182c780346063600d1834e8034605c600d1885980346030a00d18316803460c6600d1885a80346084a00d188db803460b7e00d182dd803460b7200d182d6803460b4e00d182d98034627b600d183d58034610aa00d1817b80346074200d1839b803460b4600d1833a80346115e00d181a580346055600d181b3803460bf600d181c58217a019f133d0067c4b14019f125b0067c169c019f05b30067c12bc019f13910067c1cdc019f12110067c2d14019f07210067c104c019f00910067c00440f2900bb80c2802ee0c3e00bb830d802ee004e00bb8316802ee0c6600bb89dd802ee11aa00bb8476802ee063600bb82d6802ee0b4e00bb82d5802ee11d200bb84ad802ee082e00bb805d8033e084200cf81388033e04d600cf83b88033e27b60aa2805dc187c0177061b005dc185c017713bb005dc009c0177062d005dc0614017708d5005dc0c6c017712c5005dc163c0177069d005dc0b8c017710b3005dc4f2c017708d1005dc10940177041b005dc184c017708ed005dc237c01770633005dc4f34017710b5005dc0fd4017711b7005dc0f9c017706e1005dc183c01770e53005dc18c401770d83005dc169c01771011005dc4cf40177125b005dc02ec019f08dd0067c161c019f02f10067c0b4c019f03490067c177c019f04150067c0e9c019f00bd0067c07d4019f01f70067c07ec019f0a430067c47fc019f10e10067c44b4019f13010067c00840ff500bd83f8802f60d6a00bd80e5825b201770417005dc1b840177061f005dc186c01770617005dc184c0177060f005dc394c0177062d005dc360c017709d9005dc4cf4017705b9005dc16dc017700bb005ec37dc017b0f23005ec1054017b11e5005ec27b4017b05e5005ec12e4017b03b70312402ee0c5a00bb8370802ee0c3e00bb830d802ee0c2e00bb8309802ee0c1e00bb8729802ee267a00bb892d802ee03ea00bb80f8802ee03f200bb80fd802ee273e00bb8521802ee275200bb88ff802ee004206c28013c185c004f06130013c183c004f13bb0013c0614004f08d50013c0c6c004f058f0013c4b14004f05bb0013c16cc004f07470013c18a4004f062b0013c1434004f04f10013c1604004f13df0013c1c04004f06c30013c2104004f0f210013c3f94004f0027005dc02ec017b00bd0067c1034019f085d0067c209c019f08dd0067c237c019f08450067c032c019f04ef0067c1474019f05d30067c069c019f03e10067c157c019f02710067c08b4019f01dd0067c198c1035) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5ab0067c02ec019f11190067c4eec019f031b0067c1654019f06b70067c2494019f01850067c4cf4019f12c50067c1c44019f05c10067c16fc019f02ed0067c2b2c019f02df0067c1d1c019f03170067c18a4019f062b0067c00a4019f050d0067c1604019f0abd0067c475c019f13df0067c189c019f12fb0067c09f4019f07010067c03dc019f04150067c1c14019f02d50067c42cc019f05730067c4314019f04130067c0e6c019f063f0067c05dc019f07ef0067c0974019f02230067c4b44145d00cb82d38032e0b5a00cb80138032e0b5600cb805d8032e223200cb89dd8032e063600cb83708032e0b2a00cb835b8032e124a00cb80c28032e0c1e00cb87298032e019e00cb81768032e159600cb83a38032e0c5200cb83158032e005200cb89698032e0b0200cb855e8032e23ae00cb846e8032e27be00cb83138032e04fa00cb80c08032e039a00cb83618032e01ee00cb83af8032e019600d1895884daa019f00270067c183c019f134b0067c1b84019f0e530067c169c019f05ad0067c16ac019f00bb0067c4464019f13bb0067c0c6c019f05950067c1adc019f09250067c4ae4019f04b50067c0614019f12c50067c496c019f08df0067c4f6c019f04210067c0f34019f03b70067c475c019f06270067c0604019f00cf0068c1d1c01a306290068c18ac01a3050d0068c083401a300f70068c160401a313df0068c1c0401a306c30068c42d401a3055b0068c1d7c01a308ff0068c393c01a3) (ReplayFast.packedGroup 0 0x67c032c019f06130067c185c019f061b0067c169c019f05ad0067c009c019f))))
def a3 : List (Nat × Nat) := [(19,0x35703cc176079), (93,0xfd07983c41820bb), (94,0x1ab838a17004001e40e206e028013c06002d), (101,0xbf00fd0798304176079), (103,0x1fa0f306082ec15a079), (195,0x10007e03e01e60f106082ec15803a), (211,0xf3028013c07802d015009002200b)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4df009fc0c54027f0cc1009fc0b9c027f0727009fc2a7c027f0415009fc0734027f01ed009fc09740fe5012f8009804be0c52012f8316804be030a012f8065804be019e012f8250804be01ee012f8106804be0a1a012f89dd804be1d96012f8315804be0b2a012f8013804be0836012f892d804be0b7e012f82dd804be0b5a012f82d5804be0b4e012f824e804be1176012f8938804be24ee012f8136804be0812012f89ef804be0b0a012f8223804be0316012f8408804be0d7a012f80db804be04b6012f8282804be0ac6012f8415804be0f82012f846b8192a019f00130067c18a4019f050d0067c4eec019f0ecb0067c18ac019f00cb0067c1654019f00270067c1adc019f041b0067c0614019f12c10067c496c019f12bd0067c4bcc019f0a9f0067c4ab4019f049b0067c1c04019f049d0067c49dc019f13df0067c05bc019f027d0067c160c019f05850067c4d94019f04750067c111c019f12a90067c0734019f018b0067c15841491001380138004e030a001383888004e0c420013830e8004e0196001383288004e0c26001383078004e26960013846a8004e0c36001382ca8004e0d6e001389dd8004e267a001389628004e25820013892d8004e0e8e001383188004e0c660013869f8004e1a5e001380678004e0666001383b88004e074e0013894c8004e0bea0013895e8004e0d3a001385658004e0842001383948004e093a001382fd8004e153e001381fa8004e05c6001382408004e0816001389378004e23e2001389548004e2682001388358004e0c72001380fd8004e12de0013800981e52019f01850067c032c019f08d50067c1c44019f0ce70067c34fc019f06310067c1d1c019f05950067c009c019f06b70067c4eec019f12c10067c1284019f06c70067c1ba4019f00cf0097c04bc027f0acb009fc4b1c027f03fd009fc0cac027f0a9f009fc1244027f1383009fc0974145d012f82ca804be019e012f8387804be0826012f8013804be0d6e012f80c2804be0c62012f8388804be0196012f846a804be1a7e012f8250804be0dd2012f8673804be0d8e012f8697804be0e8e012f8212804be0846012f8310804be0c3a012f8328804be0c26012f8307804be2696012f8492804be0836012f89dd804be267a012f8962804be2582012f892d804be0902012f80dc804be153e012f89ed804be0d7e012f869e804be2376012f89c1804be0762012f8200804be06be012f80f9804be04ba012f80f8804be03f6012f8102804be12de012f809f804be2756012f834e804be1532012f81fa804be05c6012f89a1804be0f2a012f831c804be0bf6012f8266804be09a6012f8351804be13a2012f80af804be088e012f81f0804be025e01c98098807260a3207e080dcc16540373070f00dcc104c037313bb00dcc1d1c037305e900dcc0f9c0373018500dcc18cc0373063100dcc1094037308d500dcc4cf4037312c500dcc496c0373071100dcc18840373061d00dcc169c037305b300dcc1dbc037303a100dcc2a3c037311dd00dcc0f240373040900dcc168c0373049900dcc114c0373001b00dcc14a403730ceb00dcc01240373009500dcc4eac0373101700dcc2a640373086d023a4033e004e00cf835b8033e030a00cf83188033e0e2200cf80658033e11aa00cf869f8033e094200cf83748033e19ce00cf83638033e0b2a00cf89dd8033e0e8e00cf82f48033e0c6600cf82128033e0c4200cf830e8033e0ca200cf83098033e0c1e00cf89a58033e083600cf89628033e258200cf892d8033e0b7e00cf82dd8033e0b4e00cf82d98033e093a00cf845d8033e24de00cf81368033e081200cf82e88033e04b600cf80da8033e040e00cf89a08033e153e00cf839b8033e074200cf809f8033e159600cf8067806e6090201b989d582a62027f0185009fc4eec027f03fd009fc0cac027f07ff009fc0834092100cf817c8033e258a00cf88af8033e25ca00cf81558033e25c206b08065c009c019706b70065c2494019701850065c16b4019705ab0065c169c019700bb0065c4464019700cb0067c184c019f06170067c033c027f13db009fc1084027f03cd009fc0edc027f0627009fc04fc0373062d00dcc18c40373122900dcc4e0c03730207098a404fe004e013f835b804fe124a013f805d804fe019e013f89ed804fe076e013f8313804fe079a013f88eb804fe0842013f82d3804fe0b5a013f82d5804fe2232013f89dd804fe0636013f8370804fe0b2a013f825a804fe030a013f8962804fe24b6013f8388804fe0c42013f830e804fe0c32013f830a804fe0c22013f82df804fe0e8e013f8314804fe0c56013f8286804fe041a013f807b804fe0b02013f89ef804fe0e02013f8343804fe027e01b98201806e61d6601b980be806e6030201b982ad806e60bfe01b98218806e60a3a01b980a1806e6082a01b98234806e6049601b98126806e604aa01b9812f806e6145a01b98418806e61d1a01b9854b806e6033a01b98859806e605c601b98933806e6158201b9854e806e6085e01b989eb82402033b02d509344050e1082014389dd8050e258a0143885a8050e2692014381b08050e069610b2809fc4eec027f12c5009fc0614027f0747009fc1654027f062b009fc1604027f13df009fc1c04027f10b5009fc02ec027f00cf009fc4f6c027f03b7009fc0f34027f0687009fc009c027f06b7009fc2494027f0627009fc18a4027f020d009fc1434027f11d7009fc1084027f05a7009fc16b4027f05ab009fc4464027f031b009fc4cf4027f00d1009fc1054027f06ef009fc31b4027f1349009fc20c4027f01c9009fc42cc027f0223009fc0b54027f05c9009fc49a4027f0413009fc0764027f01d7009fc4904027f13eb02414034601ee00d18106803460a1a00d1835b80346267a00d1892d803461c3200d18068804fe25a2013f8517804fe04b6013f812e804fe0ba2013f83f7804fe0812013f820981c5a01a3133d0068c106401a305b30068c097c01a302230068c28dc01a307f10068c070c1235) (ReplayFast.packedGroup 3 0xcf0029c128400a700f70029c083400a700270029c496c00a705ad0029c1f0400a705cb0029c235c00a700d50029c118c00a708390029c014c0393021d00e4c2b84039305050574406e6005a01b98278806e6048e01b98125806e604a601b987d2806e6107201b983fc806e6018a01b98021806e6098a01b983b381a9a027f0595009fc04bc027f070f009fc104c027f0013009fc18a4027f062d009fc0614027f00cb009fc033c027f04a1009fc03dc027f04f1009fc4eec027f0ecb009fc18ac027f0027009fc1adc027f133d009fc4b14027f12c1009fc16fc027f10cd009fc4f7c027f0e41009fc488c027f0583009fc1614027f030b009fc114c027f0475009fc111c027f07c9009fc147c027f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53835b8014e15160053895c8014e2776005381fc8014e24b6005382d68014e005a0053802980316048e00c581258031604a600c5812f80316037200c5841c803160ff200c5847980316018a00d5802180356098a00d5846b8035627ea00d582318035609c20ae08029c032c00a701850029c04fc00a7045f0029c004c00a706290029c18b400a7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5383148014e0c5a005380678014e09420053807b8014e041a005382788014e0a1a005380138014e0e22005383108014e0c3a005383288014e0c26005383078014e2696) (ReplayFast.packedGroup 0 0x14e0026005380c28014e027e005383808014e1082005380658014e08be))))))
def a4 : List (Nat × Nat) := [(9,0x1c507e83cc176079), (41,0x3f41e60bb04001e40bc019), (101,0xfd0798304176079), (103,0xff07e83cc176079), (104,0x6af07e83cc18208003f81e40e206e0308140076037), (151,0xfd0798380176079), (159,0x3f41e60bb04f82000f205e), (161,0x3880f307703781a00cf06482f81780bb), (206,0x1e60be05b82bc132087)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60f001fc4d2c007f0013001fc1adc007f0a8b001fc4ae4007f13bb001fc4b14007f125b001fc00fc0097045f0025c1a24009712d70025c012c00a703fd0029c0ccc00a7032b0029c128400a704910029c098c00a706e90029c327400a7002d0029c092c0ff1004b801f8012e07ca004b81f48012e0036004b83a38012e030a004b82fd8012e0afa004b80258014e0d0204908025c06140097001b0025c1d1c009713bb0025c2b2c009704810025c004c009706330025c2274009700270025c18c4009708d50025c1c4400970ce70025c00fc0097045f0025c4b5c009704df0025c14b40097125b0025c16b4009705ab0025c169c00970e210025c4bc40097070d0025c192c009712990025c235c009704a10025c089c009701030520400fe09be003f8009800fe0a5a003f80c2800fe11aa003f8388800fe0036003f8673800fe0c66003f8318800fe0e8e003f8013800fe0c42003f830e800fe0ca2003f8309800fe0c1e003f89a5800fe0836003f89dd800fe24b6003f82d6800fe0b56003f82d3800fe0662003f89e2800fe0bea003f8565800fe113a003f8248800fe0942003f8240800fe1c42003f8363800fe0e1a003f8325800fe25e2003f846b800fe2686003f8113800fe1532003f845e800fe046a13aa800dc0614003708d5000dc186c00370711000dc18840037061d000dc194400370613000dc004c0037041d000dc009c003706b7000dc2494003713bb000dc4b14003712c1000dc496c00370629000dc18ac00370ecb000dc4dd400370caf000dc4bcc0037049b000dc1c04003710cd000dc4f7c00370585000dc0c2c00370447000dc00fc00370453000dc006c009702710025c228c153d003f80c2800fe0c56003f8388800fe0c42003f830e800fe0ca2003f8309800fe195e003f89ef800fe0b0a003f8223800fe258a003f82df800fe2776003f89ea800fe2166003f8866800fe1d96003f8566800fe1296003f854c800fe093a003f80b8849ea0037062d000dc148400370629000dc13c40037050d000dc18ac0037055f000dc10740037041b000dc496c003705ad000dc137c003712b3000dc388400370a29000dc1f240037070d000dc235c003703e7000dc1f6c00370463000dc012c0037021b000dc1d540cb5001380138004e0d6e001384928004e030a001389dd8004e267a001389628004e25820013892d8004e0e22001383108004e0c3a001382df8004e0c4a001382ca8004e0196001383288004e0c26001383078004e2696001380098006e0c52001b83158006e0c5a001b87658006e025e001b800d800fe00a6003f8205800fe007e00b9805c8031608be00c588668031627aa00c589ef803161c8200c58911803161c7600c5822780316216600c582c1803160b0a00c5822980316057a00c5818a8031607aa00c5823a80316088e00c5854c8031605ce00c5800380316173e00c5854f80316039a0904805cc006c01730053005cc102c01730595005cc04bc0173070f005cc104c01730013005cc18a40173062d005cc0614017300cb005cc033c017304a1005cc03dc0173020d005cc13c40173050d005cc4eec01730ecb005cc18ac01730027005cc1adc017312c5005cc4b040173125b005cc16fc017305ad005cc1064017303eb005cc1c64017301ab005cc1c0401730563005cc235c017310b5005cc02e4018b04470062c0674018b10b30062c499c018b13490062c114c018b04150062c0e84018b051f0062c139c018b0a9f0062c031401a70ff90069c200401a704810069c1c1c01a713f1023a40316267a00c5820c803160b6600c5812f80316044600c5833280316146e00c583f9803160a9200c580e18246a01730563005cc14340173125b005cc00b4017304e3005cc118c17ad003f8013800fe0d6e003f8492800fe0c4a003f800d800fe00a6003f8205800fe0026003f8314800fe030a003f8065800fe019e003f8250800fe041a003f8286800fe2776003f8765800fe0c5a003f8315800fe0e22003f8310800fe0c3a003f8328800fe0c26003f8307800fe2696003f82ca800fe258a003f892d800fe0b7e003f82d6800fe07ce003f829f800fe089e003f8656800fe11ae003f822f800fe2166003f838c800fe0086003f8027800fe033a003f82b1800fe0c72003f8223800fe09c2003f823182f5a00370595000dc04bc0037070f000dc104c00370185000dc032c003700cf000dc128400370013000dc18b40037062b000dc009c00370711000dc18840037061d000dc194400370613000dc183c0037134b000dc4eec0037133d000dc4b14003712c1000dc496c003705bf000dc16ec00370421000dc09ac00370855000dc1eac003711d3000dc2a7c00370499000dc4b3400370409000dc114c0037072f000dc120400370cb7000dc11d400371017000dc006c007f0095001fc1f64007f0b01001fc33ac007f04e5001fc117c007f003f005cc4f540c71005380978014e0026005383148014e0c5a005380c28014e0196005380678014e09420053807b8014e041a005382868014e2776005387658014e0c56005380138014e0e22005383108014e0c3a005383288014e0c26005383078014e2696005382ca8014e0d6e0053820d8014e267a005389628014e2582005382df8014e0b560053820c8014e0b6e005382d98014e027e005383808014e08be0053885a8014e108200538029802e6088e00b982c2802e6033a00b98859802e605c600b98933802e6195a00b982bb802e608a600b981f3802e60a3e00b9805c803160ffe00c582e580316082a00c5806980316045e00c5843180316269200c583938031608ea00c581b48031607e200c581868031606c600c58590803160bce00c580f680316123600c5842c80316153e00c580e380316153200c5849d803161f8a0480805cc18b40173051f005cc4eec01730ecb005cc18ac01730629005cc06140173133d005cc496c017305bd005cc09240173024b005cc093401730901005cc0f8c017313e1005cc02e4018b0ebf0062c26cc08e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa8b0029c4ae400a712c50029c496c00a706890029c4b5c00a712f10029c4a6400a704a10029c040c00a706e90029c327400a7024b0029c239c0fed004b80c28012e11aa004b83888012e0036004b86978012e19ce004b869f8012e0c62004b80138012e0c42004b830e8012e0ca2004b83098012e0c1e004b89a58012e0026004b835b8012e1516004b895c8012e2776004b89628012e24b6004b81fe8012e0666004b81988012e0656004b82508012e08be004b82488012e04c6004b83748012e0d8e004b864e8012e0d12004b81258012e11ce07f6801fc0614007f08d5001fc1c44007f001b001fc34bc007f0ce7001fc34fc007f0631001fc009c007f0621001fc1874007f0651001fc184c007f) (ReplayFast.packedGroup 2 0xa701850029c006c00a707470029c4eec00a7004b0029c2b2c00a704810029c004c00a706330029c227400a708d50029c1c4400a70d2f0029c339c00a70d3f0029c18c400a700270029c188400a7061d0029c194400a706130029c183c00a7134b0029c1adc00a7))))
def a5 : List (Nat × Nat) := [(9,0x7982ec0f8079), (13,0x1c40798300176079), (31,0x1e60c005d81e403a019), (37,0x1e60c005f82ec0f201d), (41,0x3cc1800bb03c80dc03e01d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9781d381ca2009713bb0025c006c0097058f0025c0c6c009700830025c1d1c0097069d0025c0b8c009703f50025c46dc009703e70025c2b2c009701850025c009c009706b70025c2494009700130025c1074009700530025c1b840097055f0025c4b14009707110025c18840097061d0025c1864009706150025c012c012f0097005cc1b0c0173042d005cc4f940173045d005cc183c0173052b005cc184c01730617005cc339c01730d2f005cc4eac01730d37005cc251c01730639005cc069c01730011005cc3fcc0173087d005cc217401730141005cc4b5423ad009782868025e258a009789dd8025e0036009782c78025e0636009780418025e0e8e0097834e8025e05c6009788598025e236e009781f38025e030a009783198025e216a009785658025e084a009782118025e004e0097835b8025e124a009780098025e083a009780298025e0e22009783108025e0c3a0097830c8025e0c2a009783088025e1516009787238025e0b5a009782d58025e0b4e009782fe8025e0bea0097836d8025e0c4e009781068025e012e00b9842e802e6251600b981f1802e6052e00b982b8802e6017200c5846b80316018a00cb80678032e01a600cb82ff8032e023a00cb80658192a01a7038b0069c1adc01a709250069c17d401a706270069c107401a706db0069c143401a7055f0069c16e401a705ad0069c16ac01a705a70069c175401a7036f0069c1b4401a706750069c405401a705c50069c0e8401a704050069c446401a70aeb0069c1b7401a7024103544033e084600cf892d8033e0b5600cf82d38033e0a7200cf83258033e033600cf80658033e0bfe00cf82ea8033e089200cf826f838820197020d0065c2ad4019701830065c049c110900c5837080316085600c582208031608a200c58003847e20173041b005cc4cf401730711005cc02e4018b01930062c0644018b11ff0062c1104018b128f04b7402e6044e00b982f7802e604c200b98440802e602aa081e804bc496c012f11d7004bc025c017312af005cc089c0173018f005cc17bc0173023d005cc22040173014b02e84025e0abe0097892d8025e0e220097835e8025e1076009780cc8025e19da11fe8041c0614010700270041c1adc010709250041c004c0107041d0041c006c010700530041c163c0107062b0041c2104010705810041c4f7c0e010053892d8014e0c62005387f284dd20097001b0025c004c0097041d0025c009c009706b70025c2494009701850025c496c009703eb0025c1c040097004b0029c4dd400a7084107f24012e07d6004b89dd8012e0036004b818d8012e0b1e004b83708012e0026004b80138012e0836004b80c28012e267a004b89628012e24b6004b82118012e084a004b83a38012e0c62004b88db8012e1596004b834e8012e0bf6004b81f38012e054e004b81fa8012e2166004b80258014e0c2e005383098014e0c1e0053846f8014e279e005389a58014e1ca6005382958014e00420053801a8014e00a20053804b8014e125e005384048014e00220638801ac1fdc006b003503fd4012e0dc2004b89628012e24b6004b83888012e0c42004b830e8012e0c32004b830a8012e0c22004b86978012e0dda004b80258014e0fee0053801a81fea009707110025c34fc009706b70025c2494009705ad0025c16ac009705a70025c07dc0097024b0025c00fc0097084d0025c4464009712a909a0400fe0c4e003f808184d7a00370013000dc009c003706b7000dc2a2c003712b9000dc0614003713bb000dc4b140037125b000dc1c4400370621000dc187400370651000dc235400370613000dc183c0037134b000dc006c007f0747001fc18c4007f0d3f001fc339c007f0d2f001fc00fc009704530025c164c009705e90025c0f9c009702a50025c117c009706890025c4b5c0097004b0029c0ff400a703330029c0cac00a707f70029c128400a704910029c092c00a702630029c1ba41939004b80138012e030a004b800d8012e0c62004b846a8012e0e22004b86738012e007e004b82298012e0e8e004b89dd8012e0b26004b82f48012e054a004b822f8012e25ae004b83108012e0c3a004b83288012e0c26004b83078012e2696004b86978012e258a004b83448012e07ce004b869f8012e0c66004b80098012e0d6e004b85458012e2572004b892d8012e1596004b844e8012e0902004b80258014e25e20053894c8014e0942005380818014e0dd20053864e8014e049607f68025c004c009701850025c006c009707470025c4eec00970acb0025c12040097052b0025c00fc009704530025c164c0097069d0025c0fd4009706330025c2274009700270025c18c4009708d50025c1c4400970ce70025c17a4009702a50025c117c009712d70025c18840097061d0025c1944009706130025c183c0097134b0025c34bc009712c50025c1a24009702a70025c42cc0097133d0025c496c009707030025c1244009704750025c0674009713bf0025c13bc009704470025c025c00970b750025c1d4c12dd003f80c2800fe11aa003f8388800fe0036003f8697800fe19ce003f8319800fe0c62003f83a3800fe0846003f8013800fe0c42003f830e800fe0ca2003f8309800fe0c1e003f89a5800fe0026003f82af800fe2776003f899e800fe258a003f892d800fe0b82003f82df800fe0b7a003f8296800fe007e004b82238012e0096005385658014e113a005382408014e00a6008383818020e0922008384308020e08ea008382c28020e033a0083822f8020e09de008384fb8020e2166008383048020e0d120083896b8020e07c6008381718020e1a4e008381f38020e0ff600838041802e6012e00b9811b802e61b1a00b988ab825ba00a701850029c006c00a707470029c4eec00a7004b0029c2b2c00a704810029c004c00a706330029c227400a7003f0029c111c00a708d50029c1c4400a70ce70029c18c400a700270029c4b1400a70053005cc117c017305f5005cc1284017306c7005cc4bc40173038b005cc0aec221d) (ReplayFast.packedGroup 3 0x8d10062c1964018b052b0062c185c018b060f0062c4f34018b0d2f0062c34dc018b134b0062c069c0c7100b989dd802e6003600b9818d802e6010600b983a3802e6159600b98009802e6083a00b98013802e6083600b982d6802e60b5600b982d3802e6084200b98138802e6030e11188025c14340097001b0025c4eec0097031b0025c020c009707470025c46dc009703e70025c0614009706330025c1094009704230025c009c009706b70025c2494009700130025c1074009700530025c12d40097125b0025c1c440097004b005cc102c01730097005cc189c01731301005cc0834017306c7005cc339c017308b5005cc048c0173011d005cc086c017305ff005cc2aec017305d5005cc47fc08c1))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1850009c4eec002712c50009c1c44002706210009c1874002706190009c106c002700270009c1adc002709250009c004c0037041d000dc006c009706e10025c163c0097031b0025c014c009700830025c1094009707470025c18cc00970acb0025c1a74009703f50025c0b8c009710b30025c02e4009713cb0025c012c018b074b0062c11fc018b) (ReplayFast.packedGroup 0 0x27))))
def a6 : List (Nat × Nat) := [(9,0x3cc176079), (26,0x4780bc037010007c03400e), (31,0x1daccba1c50bf03f81e608003e813c06e01f), (41,0xed60fc079830409c040), (75,0x1fe0f306f033c17c0af)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10ef08734124627ca10d68245c115421a90483824f8434a090304a70868411fe15360984822cc11641ca1046d82368433a08fb12c50359411d609da0ab28239c13b415610461827682aba08bf04ed05564114609da0aaa8227c13b415510449827682a9a088f04ed0552411060bd213ba8215c061426f1040f80c28492a0807054308d740fee0b7e0f6881e5c0f3c1d3103c980c281b02076312c5034140e6e2776048a81c2c06142715038188be81cf2055b07c50156c0ab40f1d02f381fd80bce07fa02f3819e8176a05d305b70174c16e405d305bf0174c16f405d307ad0174c1f1c05d302e903c240b660b8202d982de80b660b1a02d984e080b660e2202d9837080b6625ce02d9846a80b6619ce02d9869f80b66083602d9837980b66077602d9825080b660c3602d9830f80b66084202d9831880b660d6e02d9849280b66070202d9847a80b660c4a02d9833c80b6623ca02d984be80b66082202d9899e80b66093e02d9869e80b660fe202d9812e80b6623c202d981fe80b66258a02d9831980b66217a02d9821280b66059602d9891580b660bee02d9816c80bce0c4202f3830e80bce0ca202f3817980e1621160dfc81bbc0fe41511036f820f82a1a06d3041d054240d8e01ee096481b0c0f7c1505034b84848254a06670c5f048c40cc60a3208c6818bc14341501031587d8829fa062703f7053e40c36013a09cc8185c0fa41361030981f4826aa05a3006704da40b1607d209b68155c02b4138502a981fc82532054f0509048940136009a09368152c31c41171025b80b5829ea049f03c903a6409360d560a788124c0fe414ed0247807e829d2048303f70539408c6082e0a708117c107c14dd022781f4829b2043b04d905354086e081e0a68810cc0f6414cd01ff82008299203af03df04e440756263e09ee80e4c0ddc13cd01b9828a826820357052b04d3406660a5a097880c8c06b412fd01878295824d20307093304aa40556083e092280a5c107c129d01418034823ea027f04f703aa404be083a0a628091c0fcc14c100d580368297a01a70085052e4033e082e0a5a8065c103414b100c580d48295a017303eb067f4020e058a10d8801fc16b42191002781fb83eaa001f041d0007c163c001f00130007c0614001f06b70007c2494001f06350007c014c001f058b0007c003c004f07470013c2104004f13df03804003e0b4e000f82d68003e0b56000f80c28003e2776000f82c78003e0636000f80098003e0d6e000f84928003e0c6a000f85768003e2232000f820e8003e00a6000f83708003e267a000f83168003e1596000f834e8003e0846000f81fa8003e05c6000f80078009e0c2e002783098009e0c1e0027846f8009e2696002787298009e02e600278013800fe0122003f8025800fe157e12a88013c4cf4004f12c50013c496c004f092f0013c24b40c71000f89dd8003e0b1e000f818d8003e0d3a000f81718003e07ea000f88db8003e07ce000f85658003e0c5a000f82d38003e0b5a000f82d58003e030a000f80098003e0d6e000f84928003e0c6a000f85768003e2232000f82c58003e0e22000f83108003e0c3a000f830c8003e0c2a000f83088003e1516000f87238003e0c1a000f820e8003e00a6000f895c8003e0dc2000f899e8003e258a000f869f8003e1a5e000f869e8003e2552000f80078009e1ca6002784c78009e216e002782188009e0c72002782958009e03ba0027800d8009e03ea002780fd8009e2786002786218009e1016002783248009e0ca6002781f78009e05e2002783458009e05520348800dc4cf4003705bd000dc16ec00370af7000dc1fbc00370411000dc10840f65000f835b8003e030a000f820e8003e124a000f80298003e0b4e000f82d68003e0b56000f89dd8003e0b1e000f818d8003e0026000f831a8003e15da000f888c8003e0e22000f83168003e1a7e000f89548003e1a7a000f834e8003e07ea000f85658003e0b16000f899e8003e0b7a000f82dd8003e001e001b893e8006e03ba001b800d8009e0f2a002780fd8009e15ee002783f78009e08220027821081eca003712b9000dc003c003710b9000dc182c003713bb000dc0c6c00370acb000dc49f4003706b7000dc06140037041d000dc249400370053000dc169c003705ad000dc16ac0037058f000dc004c00370635000dc2bb400371119000dc1c440037062d000dc34fc003712a9000dc339c00370423000dc006c004f133d0013c496c004f00190013c0054004f096f0013c4f9c004f0a1b0013c47ec004f11d70013c19f4004f13a30013c09dc004f0f530013c319c007d000f80098003e0d6e000f84928003e0c6a000f80c28003e083a000f80298003e0b4e000f82d68003e0b56000f89dd8003e0b1e000f818d8003e15da000f888c8003e0c5a000f83888003e1a7a000f869f8003e2552000f80258003e1a5e000f89628003e0d3a000f81718003e2166000f81ea8003e07ea000f82118003e1596000f82c58003e267a000f892d8003e0c42000f830e8003e0c32000f830a8003e0c72000f84a38003e004e000f832a8003e1ed6000f87628003e127e000f83f18003e08e6000f84b78003e001e008381788020e00120083887180d220097058b0025c1adc009709250025c4cf40097125b0025c16f4009705bb0025c06d4009701f10025c2bdc009704110025c1b7c0097097d0025c1ecc009704050025c475c009703bd0025c21d40c4d0027899e8009e03ba002789d58009e00220027804881e52003705a7000dc16b4003705ab000dc0614003713bb000dc163c0037031b000dc004c003706b7000dc249400370635000dc2bb400371119000dc162c0037041d000dc014c003706e1000dc4cf4003712c5000dc1c4400370621000dc187400370619000dc18a400370747000dc2b2c0037069d000dc0fd4003702e3000dc42cc003713cb000dc4dbc0037074b000dc11fc00370659000dc185c003701dd000dc183c00370d2f000dc4d2c00370639000dc4eac00370011000dc02440f29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x74282fec106c15b105fb89b68227a0bef00a1056b417be26da0ad28014c00a40c5d05e989ef818ba0bc3032d09e24176e26e60a8c82e6c167c258d05cb82d08474a0b37059b08e741716094e11b082c6c4374230d0585817d842120b0709c107eb415f60966100882bbc0ecc2035057381e383f0a0ae3133d075a415ae27da113882b1c22a41d610561817d83c1a0ab3073d07c84155e1d960ebe82a4c22a41f0d05438717818ba0a7f05a10704414e605620e008256c12b41c3d051b828d832da09ff0d2b0316413961a3a062a8271c34841a2d04e1865383df208cf0467066f41336056e0cb08262c149c184d04b7873d82b32095f052304fc412861cf609c6824ec2b2c2775049b8562844920933) (ReplayFast.packedGroup 2 0x1a0e030a09e4833fc450c13350679873d8268a0cd3019304cb419961d96098a8331c4a5c13390295814a82c220cc302c305834197e26da0b04832ec018c1605065b803182bea0ca303e9057a4192626da0af08321c148415dd0641828682baa0c7f136d050c41896212e))))
def a7 : List (Nat × Nat) := [(7,0x6af079830417607d), (13,0x17007c83cc17007d03881b80d8050), (19,0x10007903c41c80d0066830415a08c), (20,0x1c407e83cc1c20c1), (31,0xde06d833413e09d04c823810801e), (37,0xd5e11107c83cc18207d03881b80a004f), (38,0x2aa05380dc05e02b814009e04900f806c02e004), (65,0x1e40e106f035819e0c90628274132045), (92,0x26010006102f012408a03e01b807c034019), (98,0x36810007f03b01700b604f02680f807601a), (101,0x1ac41a807d03c81840a804f02680f005a020), (103,0x3f818007f03881ac0bc05002080f8060020), (105,0x2e815c07a03700f807603001780b401c00c), (106,0x300120058028012408203e018006402200e), (145,0x30010007903b01a008203e01e00c0052026), (151,0x30010007f03e81e80dc05e02e010407c030), (159,0x5e02300f805b82000f205801b8094040019), (160,0x3000a004902080f80780380180074022005), (165,0x1d58e0617e04001fc0fa06402f013c07c03b), (170,0x1c0c2fc0e404001fc0fa066032017809e03e), (193,0x1d58e0655409701b80c803e01780a4022004), (195,0x1d58e0608003e81e80d406601800b404800c), (200,0x1c0c2fc0fe07202000fe07d032015c09e03e), (204,0x15500fa06c030814006002d012008003a011), (213,0x1f40f407403600e0064030016809004201d), (220,0x155023009801800a404c02000c805802800a), (228,0x4001e60f106783341900c505782a0122084), (234,0x1c082c00f304001fc0c20540280134040019), (235,0x1550220084028012406002f0100074022004), (255,0xa083c0100071036017009e04d018008002200c), (268,0x3a01700b0055025011005401a00a003801800b), (269,0x3d01d80dc06803381780b805b025011804c01a), (270,0x8e01f40e4037011008003e01d00d005c01800a), (275,0x9d834016009104700f007002000e8068032016), (279,0xbf02000fe07d03701900bc05401f00dc044012), (280,0x4001f40f2071036013c07803201800a4048014), (288,0xb8834014009104701b00d003c01c00c005a029), (291,0xbf04781fc0bb03f81c40dc06101d807c032016), (292,0x9701c80dc06401f00dc06002f016804801c004), (294,0x3ab1c0caa812e038819007c03b01800bc01c004), (295,0xe283f81fa0f907883841920b604801e00e0060), (301,0x2aa033810807903881b80ae04f024810405e004), (330,0x19e0c905782a412c087), (338,0x3811abc2c00d404001f40c205e028012408a020), (339,0x2aa04b82500ae03280f807603701800bc052011), (340,0x3ab1c0caa812e037019007c03b01800bc01c004), (341,0x3ab1c0caa812c09401c40d406601e00e005a029), (342,0x2000e106f03601a009d), (354,0x3ab1ac4aa81c404001fc0e2064030815003e01d), (360,0x3811abcaa81c408c02700c203001680a403a019), (364,0x1f20f30708320132091), (372,0x2000ff07983c01bc0ce), (377,0x2800bf0588200082020), (388,0x376155038811c08c01840ac03c014808003a019), (389,0x3811abcaa81c408e04600c203c014808003a019), (390,0x2aa02b80dc06801f00e005e02d0148038010004), (393,0x171068028012208e03400f007003001680a8052010), (394,0x12e039019009e03e01b80c005e02a0090038014004), (395,0x17809b03c41920b605802a413208003c81d807c037), (408,0x70235787101f008003f81e40c205802b0080032008), (409,0x70235799742c00d406402000fa06102f014008a020), (421,0x702357844410006e03081500a004f026811404000e), (432,0xaa80cd04e823410805001d80c005a0240088038010004), (433,0x2fc0fe04001fc0fa06e03001680a804e01d80dc03c012), (436,0x2ec10007d03d01840bc05001f00ec06002f013008003a00e), (439,0x3ab1c0caa817e08f039010808003f81900ae04f01f008003e004), (443,0x17e09703f819e08003f81c80c804f01b80c005e02d0130088024004), (448,0x197c08203f), (450,0x3cc1760ae), (461,0x7982b807402e), (472,0x798270130095), (484,0x7982b008203d), (485,0x8083e41e2011), (509,0x7d83dc1de0e4), (513,0x35783800e6060), (519,0x7e03cc08203d), (533,0x31a03cc1760ae), (544,0xf305e02ec13403a), (547,0x15905900e806c033), (548,0x14505900e806c033), (551,0x15d05900e806c033), (552,0x17b05900e806c033), (556,0x555054027805001e), (559,0x11705900e806c033), (560,0x15105900e806c033), (563,0x74107c02780f001e), (566,0x55507f03200fc048), (569,0x13f05900e806c033), (570,0x12705900e806c033), (574,0xf3068833c18a091), (575,0x1c4079038413e09d), (576,0x55507803800e0060), (577,0x55507803000e0040), (581,0x55507802700e001c), (584,0x55507802780e001e), (588,0x1c407902bc15a091), (589,0x1c4070833c13e099), (590,0xf305f02ec15a03a), (592,0x1c407e836c15409f), (598,0x73f07c03c00f0070), (599,0xfc05d02b008203d), (603,0x1c4057827c13a091), (610,0xfc056027008203d), (614,0xb704f8264122085), (624,0x1c4079038413a099), (625,0xba05b02b808203f), (626,0xd505b02b806c02e), (639,0xd505d013009003a), (653,0xc0056027007a03b), (668,0xfd06d827c13a099), (671,0xfd0668274132091), (673,0xcc06402e80ca03a), (676,0x1c407c838418209d), (683,0x1c407b02bc152096), (684,0x1c407f030015c03f), (688,0xe806082b4152088), (689,0x1c40308154082021), (693,0x55507c03c00f0070), (696,0x6340e202a0082031), (697,0xfd07c83ac1b80c1), (699,0xff07e83e41d60ad), (702,0x73f07f03e00fc078), (705,0x1c407f83e41e40c1), (706,0xc105682a411e084), (710,0x1c407f83f41f20f2), (717,0xfd079838418209d), (738,0x74107803800e0060), (741,0x10007e83cc1c209d), (742,0xfd07983c41c20ad), (749,0x1c407983c41c20c1), (752,0x1c507982ec16e09f), (756,0x1c407982f017009f), (759,0x38807f03e81c405e02d), (763,0x38802f016807c03a011), (765,0x38812e038819c05e02d), (766,0x2f007d03c81840ae037), (786,0x18009e04c02400c2021), (799,0x38812e03881ac05e029), (800,0x2f007f03e81e40b0037), (801,0x2f807f03e81840aa03b), (804,0x38817f01780b4052011), (808,0x23806102d80ec03a019), (813,0x23803b00e806402200b), (814,0x23807d0268074032011), (815,0x38814101780b4052011), (816,0x3880dc06c030413a099), (817,0x3880fc05c02bc15a0a9), (818,0x38810007903c415e0a9), (820,0xd0e0cc03e81740ac01d), (828,0x3880f605c02a413e087), (831,0x17c0b705782a8152091), (833,0x1e60e005b018008203f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x100a85a7c01cc21010b4d82da83f32078b03c5084940ee607720fce82cac165420d10b49803583d8a168b0f21075e42d0e00d60f74859ec14241db90b3b81f283b7a16730517077542cde01520f488030c01841edd0b33873a818aa166305bf076b42cbe0bca0e708163c0b1c227d0101808083ca2165b00a507b242ca6078a113a8593c0a041d590b23828e83d0a164300a5076040eb6075a0ea4858fc16841d5d0063803183d9a163b0515077342c6e00aa0f1c858cc145c1dc90337819b844a2162f02c3089142c2e08360e1c8584c03cc1bfd0b07829483852160b041706e342c0e1b36062a857dc098c1b750af581318384a15e7027306d542bc604e60dac8577c43341c810aeb8296836a215d3027506d342b9e09b60dda856cc14341a050ad7813a8338215a7026906a540bae05d60d04805ac02d41af505238291835a2074703a3067440cbe065e0cc88566c179422390acb89b6832ca158b0381066342b06013a0d56855fc16fc1cb90abd82f28445a157710cb088942ae6013a0d5c8559c16641b0d059f82cf8339205ff02ff066541b260d920d5882c7c163c186d0ab1885a8440a155f040d087f42ab6081a10fc81ddc0eec21f50aab828a8307a155302ed087942a9e074e10f084ddc4db4137509c581f582ee20507028304e242a9607a210ec8551c1474176d0a9f829482ed2153b002105d942a6e03be0bb0854cc018c175d0213810982eaa152f001d05d442a3e02ee0ba684b5c3c8412d50a8d828f82e9209cf04e705d142a260a5a0ba08543c018c173d0a8589b682e6a1507009d05cb402b6015a0b90801ec00f4171d090581f9824121503136d05c6429fe00460b8a853ec3c8417110a7b81f282e1a14f303f305c2429de00ca0b82801fc0fac007d0a7581f582e0214e703f305bf429c607e60b7c8537c0fa416f50a6d80f782de214d703f305ba429a607ca0b728533c107c16e10a65820b82dba14c7051705b64298607f20b68852fc2d9c0c5904f5827a82d9214bb03f705b1428fe1cee0a3e852dc0fa416c10a59808282d7a14af040d05ae4291e07ee13c88522c0c8427710a3d879084d3a14770417099f428de265a05da8519c0dcc25ed0a2f807484bba05eb02f5096e428b60a1212c28514c147c25290a1b803284a22056f02b7091e42866219a122e815ac0ad424150a17828b847f2141b026908fa4280e258a11e284fcc4794235509ef82068469a13cf026908cf4279603ce119681bac0dd422f509d5828a8457213a3029b08ac4273608360fec80d7c06bc204d039181c8842aa139700f5082c427260a52101684e3c142c1f490279813c842321387051907ff427060a5a0ffc84dcc01541fd109b7817684002136b027f083d426ce09ce0ff484d8c0b24229903c781e38410a135703fd08074269e1e420fee84d1c16441f8d09a182d0841da133b03b907da4266e10a2103084cbc0f4420d9098f842984192131b077108aa4262e0dc2114a81cfc0e7c2131098581d08418a12ff006b07b0425e600b60f7a84b2c017c1d1d03af81d783b4212bb059f0782425561e420f7284a9c03ec1dd9094f829483c62129b03d1089b4252e0b720f34817ec0bf41e65093f828683a321277050d0742409b604da0e7e849bc3fec1e890935805683c8a125f052107ae424b60a160e62815dc0aec1f350923814c83e7a123700f906e9424660a560d948034c01a41bbd0913828b8364a121305a107034240e00d60db48480c14ac1b3108ff829084222065b032d071d423ee065a1120847bc01ac1bcd08f581fc8335a11e708a9065f423ae05020cfa8473c0fac1cbd08d9813c835fa11ab02c3088d4232607f20cd48059c02cc19c508c78138835da118b027106ba4230e078e1114827ec13f41a3108bb8454832f2117300f3091b422d6014e0d348451c15942215089f82c7830e205df02ef088342276015a0c428448c164418a9088f813c830a20b6305b106154222e0a560c7c8442c103421f1032b8195831a2060b0305087a4220e0a2a0a028232c119421d1037d81be82d62110303eb05ab41116088a0b54843ec115421c9086d813382d4a10bf0f2105a84217626da0b4e842cc3c8416990855829082d22107f010105a1420ee26da08f6841cc01641679083181f282cea1057041d059c4209604fa0b368410c4db41465081d802d82cca1037040d0598420660b5a0b2e8408c02ac1659059d82ce82ca20e730f21039c41bb6258a06ec8407c167c164d080b81f982c8a1013041b059041a6e26da069a8401c16dc163d04ed827682c720fff04ed058d41fee09da0b1883f9c142c162d07f189ea818ba0fb7031f09e541f66066e13c083e6c165c26a507c980f584d120f8f0513094941f1600b6128683dac0ff424e902bd815e848d2059702cb08e140ace056611b482b3c159c23310335819a8463a0f67050f08c541eae056e116a83d0c0bac2025078f87dc818b20f0b02cf083741dbe083a0fe282d7c16bc2291076581d9842a20ec7059f07e441d8607a2104080c5c062c1fed075f81d1841220ebb0591080240ede076e0fbc83acc0a2c2135075781ce842720eab03c5080e41d4e07020fd280e8c07441de9074d802d83b4a0e9702c108a040a4605220e608149c0a4c1e4d059382c9844f20e87040d07a941d060b3e0f92839ec16741f01073182cf83aaa0e5b10db089941ca611520f508393c01541de50719807683d6a0e2f0273073341c561f960e788387c0c9c1e25070d8893818ba0e1700a506eb41c1e013a0dc08381c164c1c5506fb82d0837e20de705a106f141bbe04fe0e3c836fc16841bc106dd82ce838ca0db7033506cb41b46059e0e2c8367c09d419ed06c1813a836220d7f01d9064d40e96074a0d0881bcc0de4194506bd8033835820d6b03cd088f41ace0b3e0d528358c0e2c1a4506a982df8396a0d4f0cf103da41a960dc2110c8146c0a3419b906a382cf834e20d3b10bf088440c6606320c828348c0c841875068d80f48318a0d170591062741a26063e0c6c8343c06041395) (ReplayFast.packedGroup 3 0xb9b81f982f32172f005b05e542e4608360bc885c7c106c178d0b8d81fc82f1209d303e505e14076603b20bc08234c13a4177901038081811a20f8300f703e04114e275e0452802fc017c27590b8b89a4818ba1713018509a342e1e05f6132685c2c22a425750b83802b849b2170302b1092240b060582124285bfc142424710b7d80c28489a058702c3090a4176e240205da85bdc0b0c23990b7981318471a16eb12c508e042dce030a11bc85b8c03dc232501a980d48463216df01ad08c442db601ee118485b4c09fc23010b678138845fa16cb02c108bb42d8e06da117485b0c16ac22c50b5f87218456a16bb04df081f42d6604ca107c85abc4334215d0b5582ea83eca16a700fd07d042d4604fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f905f142ec60a120be085d7c0f7c17bd0bad828982f721757051905ed42ea60a120bd885d3c146417ad0ba5805082f52174703df05e942e860a2e0bd085cfc0f94179d) (ReplayFast.packedGroup 0 0xbb9828e82fba079b03cd05f642ede07ee0bea82e3c171c17d10bb581f982f9a1767))))
def a8 : List (Nat × Nat) := [(30,0x4001840b605001e007c03a00c), (31,0x6f036c19a09f04e826411c084), (47,0x8f017809e04101b807c022007), (48,0x88830010006102c012408201f), (49,0x2800ec06001d00c804401c00b), (52,0x4400a0041016807402200e), (86,0x3e81c40d003801680a4018008), (89,0x4400a0041014806402200c), (90,0x3e81c409a04101f00b403a011), (128,0x9b02d80fe06701c00dc06402f), (129,0xbf02000fe079037018406e01f), (197,0xd5e0e003c81680b2019), (212,0xbf02000fe07102d813c07c03b), (215,0x47c0ce05802b813c06e01f), (232,0x2f808003e81ac0b604d), (236,0x8003c81c40ca05001e00c005a02a), (265,0x3f819c09e04901b80a4048008), (310,0x5e00fe07903a01840aa037), (316,0x5f00fa074038818409a041), (321,0xb803c00e206e0308124082029), (326,0x1fa0cd05e02b4152091), (328,0x3880af054829812208b), (329,0x19e0cd058027c13a091), (345,0x17009f04e8264122087), (346,0x3d01820bb05b827c13a085), (347,0x7101f40bc04f8264122086), (349,0x3e41e40e105f02dc13e099), (350,0x1c20cf05d827c12c091), (352,0x6802dc13a0990488238110084), (353,0x7983141820be0578274132040), (355,0x7c83c81c20d606a033c13a091), (357,0x1f20f30708264128091), (373,0x7602fc1780b805782b4152088), (375,0x3241820af0568274122084), (378,0x3cc1e20cf06602bc1580a9), (382,0x3c81e20e405d82dc15a0a9), (383,0x75830415c0ad052024411808a), (386,0x33c19a0c10548274122084), (396,0x1f40c105d82dc154041), (405,0x7141ec0bb05c02dc15e0a9), (406,0x3781760b7050027c11c084), (407,0x35884001fe0ee07203781760b7), (410,0x1fe0db05d828013e096), (411,0x6a02dc15e0a004f823810e036), (442,0x197c38a0f9078838419e0a0), (444,0x1e20e5066832819208c), (446,0x4001e40e106682ec13a091), (456,0x3fc1ce0d806b831813e099), (463,0x3fc1fa0f1067833415e091), (465,0x7f83ac1c20cf066831815e091), (466,0x1ec0e7067832415e0a9), (470,0x7f83f41f20f707903c418a0bb), (471,0x3fc1f60db05e028013a094), (475,0x1fe0fd07a03b01b60c1), (476,0x7f83e41e40f1072034019a0b0), (477,0x7f83e41e40e106a034019a0a0), (482,0x7e83e41e40e106f036819e0cd), (483,0x3f81fa0f906e03681820ba), (486,0xfd07903c41c80e1066830415a07c), (546,0x2b013006a0330190058018), (553,0xe283cc1e00c0057027007c01c), (562,0x3c013c07003501980c801e), (564,0x7402e01600aa0440120030010005), (627,0x4001f40f405501e008003a00c), (628,0x12808c00c0052026010006402c011), (630,0x2c80d406603200e806c033), (634,0x1c80c005a02a010007403400c), (638,0x4b006002d0150074036015), (657,0x40010406e02f01680a4032011), (691,0x19e0cd0500244116088), (711,0x6d830417c0bb05902b4116041), (713,0x1760b704e8268132091), (714,0x8003f41e20ef07582f817603a), (718,0x3f419a0c105682740f8041), (719,0x8003f41d80e106682c015a091), (727,0x1fe0f206f83741b209e), (728,0x4001fc0e106a831414009e), (739,0xbb04001f40aa04101d808003a01a), (749,0x7983c41c20c105f02dc140040), (835,0x19c0c804801c40c2051), (836,0x1dc0c105b82bc15208e), (837,0x19a0bb05802b414808b), (838,0x1e00ce03f81bc0c802f), (840,0x1b60c105b827c13208e), (845,0x71026c07f03380e005e016), (846,0x1e20cd05d82c015a086), (849,0x1fa0f105682a8148091), (850,0x1f20e1066830413e091), (851,0x1e00bf05882b0150090), (852,0x1fe0fd07d83e41e20b7), (856,0x1c20dc06c033c13e091), (857,0x1fa0eb05802bc15a0a4), (858,0x1fa0e106f0324182091), (862,0x23006102480a403a019), (863,0xd5e0fc03881b40cc02d), (864,0x2f807d03c81b00b6041), (868,0x7e83c41c80e1066830415a07c), (871,0x2f807d03c81b00b8041), (872,0x1e20e106e0360182091), (877,0x1fe0db05d82a813e03a), (878,0x1b80ad0500274128091), (879,0x2000fd07a03c419a09d), (886,0x17481e6090027807c01e004), (887,0x1fc0fc07c02040e2041), (889,0x2000ff07e83d01b609d), (893,0x1fa0db050027c13a094), (897,0x1aa0c505d828013e09d), (899,0x25004901b80bc05a029), (901,0x25006801780a4022007), (902,0x3880f207082e013a099), (903,0x1fe0e106082bc122040), (906,0x1e00c005702a0120031), (907,0x2f807d03c818409a02d), (908,0x1fc0c005700fc06e01f), (915,0x23805c01d807c03a019), (916,0x38814002080f0060020), (918,0x3880f907903c4180011), (920,0x1fa0f105682a812208c), (924,0x71023c02000f806401c00b), (926,0x1b80cd0568274134094), (928,0x1fa0cd05682a814808c), (929,0xd5e0fe030817c0a804f), (933,0x1ae0bb05b8274132091), (934,0x230057024807c032011), (937,0x1740b604f010407e037), (938,0x1fa0f9075838419a0bc), (939,0x1fe0fd07883a019e0cd), (940,0x1b60cd050027413208b), (942,0x1d80bb05802bc15a0a4), (943,0x1fe0fd075833c19a0aa), (944,0x1f20e106f0324182091), (945,0x2000ff07e83d01d60ad), (946,0x1fe0fd07c839c1b00c9), (951,0xe060f303e81c40da066), (962,0x1c20c10508078030010), (967,0x19c0cc06402e809c03a), (976,0x1f20e807382bc15a0a9), (981,0x1f20d7064827c132091), (985,0x2500710328104052026), (986,0x1e60e006002dc08003f), (992,0xbf02000fe07902f016c076037), (994,0x38811e00f806402200b), (995,0x2f007903b01c40ca041), (996,0x1e60f0037819009e02f), (998,0xed61c4078830415a020), (1004,0x1ec0b7057827c10e036), (1005,0x38a0f306082dc15e087), (1016,0x3880fa05e02bc13e08b), (1017,0x4600c204901b807c032014), (1021,0x2c80b405602a00e806c033), (1023,0x2c8074036019802800c004), (1025,0x3bc1ce0b805802ac1520a4), (1028,0x2000f207603280c0052026), (1029,0xc0052026010006402c005), (1031,0x7101fa0ec06e02b413608c), (1032,0x7102c20ae01780b4052011), (1036,0x36c19e0c105f027c13a08e), (1037,0x3e41c20de0668314182099), (1038,0x7100ec02f014807c032011), (1040,0x71025c06b01780a403e011), (1042,0x5c00f20710360184052011), (1045,0x7100fe07d03c81b00b0038), (1048,0x4600be05701b8080032014), (1052,0x4780fe06101d807c03a016), (1053,0x71023c02f010007c03200b), (1055,0x4b80fe04f01b80bc052011), (1066,0x5f010007f03e819408a03b), (1068,0x155038811e00f8064022009), (1070,0x155038803001780b4052011), (1071,0x71003e01d00c804401c008), (1078,0x5f80fe07d030813c07602f), (1086,0x3c013807003501980c801c), (1088,0x7100c205700f806402800e), (1089,0x4a00e204901800b4052019), (1090,0x4001f20f2070833c19a0a0), (1093,0x4b00fa04d01800b405200c), (1095,0x5f00fa074038817009a041), (1096,0x3b019a0bb05802bc15a091), (1102,0x4b00fa07101e00b4054029), (1103,0x36c1820be05d82c8154041), (1105,0x7101e40ad0548290122085), (1114,0x4b80e204f01b80bc05201f), (1116,0xec06e02f01680a401c008), (1117,0x7100fe0790328104040014), (1121,0x3f41f20ec07403501920c1), (1122,0x5e00fa079038819c0ae038), (1123,0x5e00fa079038819c070027), (1124,0x1cfc1fc0f006701bc0c802f), (1130,0x7101aa0c104e8268132084), (1132,0x5f00fa074038813408201d), (1139,0x17401aa0c506082ec13e01c), (1141,0x5800f206102f0124082011), (1145,0x7101000790328104060029), (1146,0x1c541fc0f006701bc0c802f), (1147,0x4400c204d018007402200e), (1149,0x37819e0bb05b828013e084), (1151,0x71427407d03580ec06e02f), (1152,0x4b00fa04d01800b4048011), (1153,0x4700fa0610168074034011), (1154,0xe204740d00300148080032008), (1156,0x4001fa0ec06e028013a08c), (1161,0x4a00f206701800bc052024), (1164,0x4b00fa06b01800bc05a024), (1165,0x4780bc03b017807c03200b), (1169,0x3c81800be05b828013e099), (1174,0x4600c204901b807c032005), (1175,0x5f00fa07403601840b603b), (1178,0x5c00fa079038813c05a029), (1179,0x7101820b80580278138098), (1181,0x5e010007f03c81600aa037), (1183,0x5e010007f03c81840aa037), (1189,0x3c41d60be05d82dc15e0a9), (1190,0x3e41e40e10680334182099), (1191,0x4700c204d016808003a019), (1193,0x4e80fe06b01e00ec05e01a), (1194,0x71023c02000f8074022007), (1198,0x4001fa0ec07582c015a08c), (1202,0x2dc0bc04101b80bc03e011), (1205,0xe205f823c08003f816c04001f), (1212,0x155038817d02c007c032011), (1215,0x4400c204d0180074022007), (1218,0x3c419e0c105f02bc154084), (1221,0x3fc1c80c105782a4122084), (1222,0x4001fe0fd072035019e0be), (1223,0x4001fa0f907783901920c1), (1227,0x3f41f20f2070837c1a80c1), (1229,0x3fc1f20f107203341820a9), (1230,0x3fc1f20f20788334160091), (1232,0x4001fa0ec06e028013a09a), (1233,0x7141fe0eb05f02ec1640ad), (1235,0x71023a08003f816c04001f), (1237,0x50017e0a10400104078038), (1240,0x3c81c20d6060827412808c), (1241,0x4700c205501e008003a01a), (1242,0x5c00f20710370140082029), (1243,0x7101dc0cf06082bc15a019), (1244,0x7100fa07902a807c03a019), (1245,0xe202000fe071035817805e029), (1248,0x4700fa0610100074034014), (1249,0x5e010007903b01d00c2019), (1250,0x358955038817f03f818403e019), (1251,0x46006e029010007c032005), (1252,0x4b00d804d01800b405201d), (1253,0x71427406b01d80dc03e01d), (1254,0x27813007903081680b201e), (1256,0x2f816e0b2054826410e036), (1258,0x5e010007d03c8124052019), (1266,0x5c0100071033813c092030), (1267,0x174c1e20c003f81f4082029), (1271,0x3f41f20f20708280132091), (1276,0x7141fc0f007001bc0c004f), (1281,0x3cc19e0c5058028013a091), (1286,0x1c0c1820ad05002040fe07d), (1291,0x1f40f207101680a4018008), (1292,0x7101c20b0057828013e084), (1293,0x71018004100f8074032011), (1300,0x47007602000e805001e00b), (1302,0x4a006e030014809001e007), (1303,0x3cc1800a104881fc07e03b), (1305,0x33c1920c706282bc15a091), (1307,0x3cc1e20e106082dc13e040), (1309,0x3e01e60be05702040e2041), (1310,0x71026c07902b80e004c01f), (1311,0xe203fc1e40df06a02e014c09b), (1314,0x7141e60c105b82b813e087), (1315,0x44408202d0150074034011), (1323,0x3f81e80ec071030817009e020), (1324,0x4001fc0ec04f017808003e01a), (1325,0x3a80c005a02a010007403400c), (1326,0x8f80c005a02a010007403400c), (1327,0xe202000fe04f017808003e01a), (1328,0x3f813c06002f015008003e01a), (1329,0xbf82000f207603880c0052026), (1330,0x6781fc0fa07102780ec05e02d), (1331,0x5b81fc0fa06101d80dc03e01d), (1332,0xa081a00b00300148080032008), (1333,0x4001e40920300148090040019), (1334,0x3f81f40ec04f01800bc04c01f), (1335,0x27813408203700f8074034019), (1336,0x7983c419a0c506082bc15a0a9), (1337,0x340184092030014806402200e), (1338,0xe203fc1fa0f2050027c13a08e), (1339,0x60010407c03000e806401e007), (1340,0xe205e00f207102c010407c029), (1341,0x2c014004001f00c8044018007), (1342,0x376071028206102d007c03a01a), (1343,0x38813c07c02f0150080022008), (1344,0xe201b806002f010007c03200b), (1345,0x3400f006e02f01680a805200c), (1346,0xe205f825c08003f819c06002f), (1347,0x2aa047007601d00d0064022006), (1348,0x4001f40f405501c00c804801d), (1350,0x3e816c07c03b015008003a019), (1351,0x3e81c40c205e026808003a00c), (1355,0x2800f006001f00e805002200b), (1356,0x3e814009a03000e8064022008), (1357,0x38813407802d0148080022008), (1358,0x30813c07c03000f8058022008), (1359,0x38817009a02d014808003a01a), (1361,0x3f81ac09e04d01d80b404800c), (1362,0x7c83c81c20de0668304122060), (1363,0x8003fc1f20f206a033c1760af), (1364,0x79039019e0c105f02bc15a084), (1365,0xa081a00920300148080032016), (1366,0x7f03e41c20cf062830413c099), (1367,0x7c83c81c20d4068033418209f), (1368,0x79039019e0c105f02bc152084), (1369,0x66830417409e04e826412208a), (1372,0x2780ec06e02f01680a403e008), (1373,0x7f83e41e40e4070835019e0be), (1374,0x8003fc1f20ee07203781a80be), (1375,0x8003fc1fa0fb07c83bc1c80b8), (1376,0x3700f807602f01680a401c00c), (1378,0x2fc83d01820a404a010407e02f), (1381,0x2aa071025c08503700c005e00e), (1382,0x8003fc1fa0ee07203781a80be), (1385,0x3f81f40ec07402f013408203b), (1387,0x35885040fa07902e0160082038), (1388,0x9b02d80fe07901f00ec06e026), (1395,0x1f00f004001f00e804c01c00c), (1396,0x3e81e409a041016808003a014), (1397,0xbf82000fa06c026808003a00c), (1399,0x7082ec16e0af053827c108037), (1400,0x3e81e40c205e027813405a019), (1401,0x3e81e40c205e028013405a019), (1402,0xe281fc0fa07903700ec06e01a), (1405,0x3f81f40f206e02f017007602f), (1409,0x35704a016c04c01800bc052024), (1410,0x4001f40e206e02480b4052019), (1411,0x2800c005a01d00d006402200e), (1412,0x37013408a03b01b80bc05a029), (1413,0x39f071010007f03c80c005e029), (1419,0xe203c81b80da06082a413a099), (1420,0xb082000f205802480c0052008), (1421,0x2f017007c03b00f807403200e), (1422,0x5402000f204901800a4040019), (1423,0xe203f41b60be050027c13a08b), (1424,0x1b80bc05202000f806402200c), (1425,0x2aa04b00d803b01800b4018006), (1427,0x35885040fa0790308154082038), (1428,0x7e83e41e40e106a033c19a099), (1430,0x2aa071025c12801780a4022006), (1431,0x8003fc1fa0ee072037817c0b7), (1432,0x7f83f41f60f9072038419e0be), (1433,0x7f83f41f20e406d830016c099), (1435,0x6002000d004101680a4040008), (1436,0xa082000f205802480c0052008), (1437,0x9b80dc060029013007c032011), (1438,0x5b00f806e030014808c02c008), (1441,0x8801c40c203000e8044018007), (1442,0x2aa071023c05b00f8064022004), (1444,0x2aa04740d806102680c003a011), (1446,0x7703b41d60be05b02c015e0a8), (1447,0x6e030413c0900460184082021), (1448,0xb001e40e206102d81600a0020), (1449,0x8f01fc09e03b010007c03a011), (1450,0xe2837419a0b00540280130091), (1451,0x77037817c0b0057828013e084), (1452,0x32f87142e007f03e81c40a0030), (1454,0x27813407c03b00f8074032016), (1455,0x79039019e0be05802bc15a084), (1456,0x7e83841ae0d4068033c1920a0), (1457,0x6783341960c50500264122084), (1458,0x6d834019a09d04c824411c084), (1459,0x35887102f817803e81e40e2064), (1460,0x358871028207d03c81c40a8041), (1462,0xbf02000fe07902d813c076037), (1463,0xbf02000fe07102b813c07c037), (1464,0xbf02000fe07d037019c076037), (1465,0x7982e015c04101f80bc038018), (1466,0x79833c1980c5050026412208c), (1468,0x3f81f40f206e02f013407c03b), (1469,0x8003cc1e20c50608274132040), (1470,0xe283f81e60c004e010406001c), (1471,0x3f81a009e03b01b80bc05a029), (1472,0x7c03cc1c00b804f8274132087), (1473,0x2aa05840bc03e01d807c03a011), (1474,0x3b587101e20c105e02e0160020), (1475,0x7883a819a0c105d02b815a0a9), (1476,0xb803cc1800bb03881b80d0050), (1477,0xe203cc1dc0de06782f817808b), (1478,0x6801f00ec07002f01680a404c00e), (1479,0x8003c81d80e80680148098048008), (1480,0x11807c83d81d00b803a8080032016), (1483,0x79028012406e03000f806402200e), (1485,0xae03f81e40e203e01b80bc05200e), (1487,0x7d03c81c4092038010006402c008), (1488,0x17809402000f207603880c0052026), (1489,0x3801680a404c02000e804401c008), (1490,0x6c02680f807602f016809802200e), (1491,0x8003c81d80e8058010006402c014), (1492,0xae03400ec06e03001780b405200e), (1493,0x8003c81a00c205e0280080032008), (1494,0x7f03e81e40ec05e02c010407c03b), (1495,0xc0028010407c03c014806402200c), (1496,0x7f034013c07603701800bc05a029), (1497,0x6e02800f806002f016808002200b), (1498,0x6802800c0052024010006402200e), (1499,0x7d03c819407003001680a8052026), (1500,0x13a09602e80f404101d80bc05a00c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34a8198c106c0661031381ef80c4a1b9f059709be43736128e137a8206c103426650dcb835b84c6a1b93040d09844371e081a12d48140c0a04254d0dc3820e849621b8313210928436ee07f2121c86dac01541f590daf82958416a1b5b0c5f083f40f0e0786101880e5c072c21290dab8652842c2014b00a507d7416d60b6a102c8490c24841d2502b181588451a1b53093307664016e00b60f2c86d3c0fe41df90d7189b6839f21ac70f1b03174353e0a2a0e94869dc098c1ead0cf5813983c4200e7007307cb4327e07f2121a8135c09ac1bf5074983a48358a00db006d064f433ce00420cf48668c04141a75050b82858353a196b03f906684325e0a2a0cb48649c0fcc19e50c81869f846b2186b027506b84306e00da0c1a8505c008419250a0781ef8282a140b00ff064b41aae0d560c8084d2c142c186903e981e8843da061b016d050240c2e07f2030c8033c019c06150309803380c22016300b1050340b4607d202d08162c2694058902a781fc80a9a009b053b0026423e607ee08f8812dc07ac04b5024f8127818aa048f041f0123408c604e2023080ffc105c03fd047b8138811ea1b4b002f09fb412fe097e136281f6c0fb4266d0da1807a84c12093f12f5024f407b601ee01ec86cfc061425b50d9d80c284b6204df026f095a4366e00b6127886ccc09f424b90d9782008491a1b2b018509184364e0572122086c8c4b1424310d8f83708484a1b1b026308f441a560d2a11e686c4c107c23c10d87899e847121aff11b90315406b6035a11b2803bc01dc23450d7d8079846821af700f708cd4078e03c6116486bbc42d422c1005d802e840f21aeb0515082b406c603620fa286b9c05e420bd0d6f813e8419a1adb0515082a435ae04e6103280bbc05dc2099037181b88420a0a4b05250817435a60a32104a86b3c143420e10d658132841821ac3026308114357e0a1a10a686aec0084206d0d5b802a83ea21ab3039d085240ece07660fb68299c14cc1ded0d57828683de21aab005b07bb405ee02f60e6e86a9c0ac422890d51899e83d621a9b041f07544352e07860e9e8181c0c0c1d410d47804e83b621a8b009d0767414760a3a0f3a8075c03ac1df500f1807883c3201db00ed0774402a601520dec86a0c03fc1be50d398740837d21a6b00ff06f7434b604c60dcc8695c14341b390d258286837c21a37017b06d740bee05f60e34828fc147c1bc90ccf81318333a1a23027d068841cee0e760d1a868ac03fc1a81027f813f8356a19fb00a906c7432ee01e60d468647c3a041a490c7b81fc835f218bb00f306b24316600b60d448629c396411a5017580ba832ea18a3052b06b740e2607120d148612c0bec19f901e780f3830921883050906204313618be0c588623c099c18a50c458133831321863026706284305e0a160c3084ffc0994188909f5829083172015f00af06474258e082e0c468296c14b418f5038f81c7827d203ab096300ea40726258a01c884f8c145413fd09af89b6826ba13d3007104f44101e015e09f080dcc0fe41c49019981f2806e200d7006b00cc40646083e019080a0c14940281013f820d804fa025f026900974035607be00d48069c0fe401a500cf820f8033a0197052b006540316080e00c4860ac0f94182d0c1381ef83052182303df06094303e07d60c108606c106c181d00b981f2802e20bb305d906064050e0286062e8694c144c27390d2780b684e221a471387031743486083e135e868fc0bec26750057802b84ca21a3b026f097440be605f212e2868cc143425a10d17813984b3a1a1f050909524343607e612a08684c0fcc253d00ab8055849aa1a0b06e1092b405ae02d612528681c029c247d0cff83708487a19f702b9090b433e607f2120e83b4c1da423d90cf7899e846fa0b5305a908d4433c6057211a48677c22a423390ce981398464219cb05ab08b94338e218e116e8670c431c22d9006580328411a19bf05b5083c4016600b2102a866ec146420a50cdb802c840a219b3052d08014335e04fa106a866ac017420410ccb81b9842421993136d07f8414a60a520fc48663c016c1f4d0cc581388428a198703e507f54330604e2108e865fc1794229d038781c38421a197b03d30839406ce03661044865cc06ec1fc1017d80be841d2196f02af07f3422ae1156103a8659c0c8c22a1001d800e83b82196301e70781432b601c60f168655c4db41d390ca782d583a9a19470229077c4328626da0e88864dc09c41cd50c8b800683b220b4305a1074d40ed6076a11348644c0ae41e490c83828b83c0218fb02710734431e600d60eda8638c0fcc1cd90c6d814083c3a18d303e5075b4318e0a260ea28630c01941ddd0c5b829483e620a4f052707c6431560a260f8a8627c098c1e550c438039844aa034301a106e4430fe083e0e22861dc14b41b4905a582d28370a187303cf0714430de04c60e308619c14341b950c2d84b1837421857005906cf430a6093a0e268613c09c41c6d0c23813b8373a1843052d06d04079603ca0d72860fc019419410c0b813a83642059f02cf06a64028601420caa8604c09cc1a1d0c07813983432032b019506944301602de0cee8601c22a4197100a38051833121803051f06a84077e03be0d6685ffc3a041a3d0bfd81fc8330a17f700eb066c42fe60a2e0d6c85fbc01ec24a9006f8037833e217eb00f5069642fce04ea0d6a85f8c145c1aa90bef8285830ca17db0509061142fae04f60c7882c8c164422090be981c78322217cf00a7061042f8e014a0c3e85f0c0c8c22010bdf81348316a17bb041d060540096004a0c6085edc041418590bd9813b8322a17af051f06044027e013e0c0685eac0f7c180909d7899e8275a13f7005d04fd42f4e1e420c0284dfc4db4137d09ad8790826b213d7125b04f542f460a160c0084fec02a413f90bcf819383952137b136d04de42f3607f20bfe84d4c14ac13510bcb820f82ff21793051f05fd42f1e0a3a0bf884a1c4db412850bc582da82fda178703f705fa42f0608360bf285dec105c17e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5d385768174e24b605d384cc8174e0c5205d383158174e0b1605d382f48174e0e0205d382eb8174e1fca05d385508174e03ba05d381fb8174e087e05d383078174e08e205d387248174e0c1605d3885c8174e083a05d380298174e124a05d389628174e216a05d383618174e0c5e05d383708174e1ca605d3899e8174e0b7605d382d98174e0d1205d384228174e11ba05d3835c8174e0ba60b8b827782e2e07a20b8b832682e2e0f2e0b8b80c082e2e17160df38035837ce1b360e8a8472c2394216d08e38471842da0c1b060d085b437c60726109e86f7c144c20190ded807283a1a1bcf03f90702434ce03d60d3286c2c105c1b090db981fc836e202cf016709c0403fe01fe136686f2c1d1c24650dbd80b9847ca1a63051708e8401c600e2105c8632c0084209d0c49813183d52013b009d06de40d8e1d8e0d308121c090c18c90361807d83122051f041f01b1409f6051e03608068c09f401a10de3807f84dc201f300f909974378602e6120886efc09d423050ddd8863845c206e7037308b44376e03461166802ac0154203d0dd986d1840921baf01a3085640db606da10a083eec1f741f7d0dd3813983f620acb056507dd43296194a0f4c8683c341c1e6d0dd1876383bfa01df00ef0741436fe1ce608408669c0fe41b7d01e980f48385a193b03e506ec4324606360e388635c107c19390c5781f98334a183b03e5060e428061c360c6a8053c029c1921016980b48315a07bf016d050040d2e02ce) (ReplayFast.packedGroup 0 0x5d382d58174e0b4e05d382d68174e11d205d384ad8174e115205d383578174e195e))))
def a9 : List (Nat × Nat) := [(14,0x11901f00c004001f00b0044016008), (18,0x554088014008a02f010004401e00c), (38,0x155029c06e02b814009e04900f806c02e004), (42,0x3811b0c23c0da06b017809e03e00f807403200e), (43,0x5e02e013407c03b00f807402200e), (44,0x6102f013407c03b00f807402200e), (45,0x15500bc03e01c007c0320140088038014004), (46,0xd5c1c504e017809e04101d80dc03e019), (50,0x8002e010407c03c0180074034019), (51,0x1c08d5e5540e2047023006101e00a403a019), (53,0xaa807d03601840a0030016809003a011), (54,0x300120058027812408203e018006402200e), (55,0x80030817809e04901800bc032011), (56,0x161030814009e04502080d806002e0148078032011), (57,0x3000c205002080f8076038018004401c008), (59,0xfe076033815c09203e01800bc05200b), (78,0xae03901b80d006401f00dc05e02d014804801c004), (79,0xba04001e808203b01b80bc05a020), (80,0x55408f81b807c03c01780b4054011), (81,0x7103701a008203701780a404800e), (82,0x155025812802480f007002f01680a4022004), (83,0x3a01bb4100071032014009a03e01b80bc05200e), (84,0x10006102f013408a04101f00b4052020), (85,0x554088821407603701680a4048011), (87,0x100071037014009a04101f00e005a020), (88,0x2000e206c024811407002d0100074032011), (92,0x10006102f012408a03e01b807c034019), (98,0x10007f03b01700b604f02680f807601a), (101,0xd620d403e81e40c2054027813405a020), (103,0x18007f03881ac0bc05002080f8060020), (104,0x35783f41e60c103f81e40e206e0308140076037), (105,0x17407a03700f807603001780b401c00c), (106,0x180058028012408203e018006402200e), (117,0x180080024810407003701800bc05a029), (118,0x10006102c0104070037018007c03a019), (119,0x6002ec16e08003f81b80bc04101d80dc06002f), (120,0x180080037018409e04101800bc04c01f), (124,0xbf83cc1700b7037017807603601780a803e00e), (127,0x5f808f83cc18206e032014006e02f00f804401c004), (151,0x18007f03e81e80dc05e02e010407c030), (159,0x2f011805b82000f205801b8094040019), (160,0x180050024810407c0380180074022005), (161,0x1c407983b81bc0d0067832417c0bc), (179,0x55407981fc0fa06e030817809e04d022804401c004), (180,0x3811abc2c00d404001f40c2054027812408a020), (181,0x7d038813c09203001780a404c008), (186,0xf2074034018409a04902080e004001d), (187,0x10007d03881840bc04f02680c005e020), (189,0x100071037017409a045018008002200e), (190,0xc103c81d00e206e0308178092041), (200,0xe0617e07202000fe07d032015c09e03e), (202,0x8003081540a004501e008003a00c), (204,0xaa811801800a404c02000c805802800a), (208,0x6102e015c0a0038010007c032014), (214,0xc6817e05f82ec13e08003f81c40ae04f), (216,0x10007f03701840b205702780f803e011), (217,0x8003f81e409e037017808003e019), (220,0x10007d038813c07c03b01800bc05a011), (228,0x2000f3078833c19a0c806282bc150091), (229,0x30010007903881b80c2050024810407c030), (234,0xe0416007982000fe0610280134040019), (239,0x8003881a009a03c01800b4052011), (241,0x10007f03d01c40d606802f014009a03e), (242,0x8003d81c40d605001f00c005e00e), (243,0x2e012e03e81c40ce04f01f00c005e011), (244,0x3b51abc10007f03881900bc05001d80c005e00e), (246,0xe0617e07982000fe0710320178076037), (255,0x504100071036017009e04d018008002200c), (280,0x1f40f2071036013c07803201800a4048014), (289,0x7403811abc2fc08003f81ec0ee07103201780a8037), (291,0x5f823c0bb03f81c40dc06101d807c032016), (295,0x3f81fa0f907883841920b604801e00e0060), (301,0x155019c08403c81c40ae04f024810405e004), (309,0x18d016c0a803f81e40e206e02f014007c030), (311,0xd5e17e07981fc0f206402a013c08203b), (318,0x554066827411a05001d80c005a0240088038010004), (319,0xf2074038812408203e01e00c003e019), (320,0x3000f206803081780a004902080e0060020), (327,0x17e04001fc0fa06e03001680a804e01d80dc03c012), (339,0x155025c12803280f807603701800bc052011), (344,0x3c81b40d4067829813e09d04c8238110084), (354,0x1ac4aa81c404001fc0e2064030815003e01d), (359,0x10007083781920c506082c012208e), (360,0x1c08d5e5540e204600c203001680a403a019), (380,0xf3078833c1980af05602a0122088), (381,0x1f80f007503901980c105d02b815a0a9), (385,0xed210007f83c81e20cf05682440f8078), (388,0x1bb0aa81c408e04600c205601e00a403a019), (389,0x15500dc06801f00e005e02d0148038010004), (390,0x3380dc06902f013c092045018008002200e), (393,0xb8834014009104701a007803801800b4054029), (408,0x3811abc38808003f81e40c205802b0080032008), (421,0x3811abc22208003701840a804f026811404000e), (432,0x76a35782000fe07103701900bc05001d80c005e00e), (433,0x7563819ac0cba1c50b802000f2071037014006002f), (438,0x72035019e0cd064031c18a0b0050024411c084), (440,0x1e40f107683a41c80cf064831411c04e), (441,0x7c83901b00d4067832418c0c50548280122084), (451,0x10007703841b60cf064831414004e), (452,0x2000ff07e03ec1c20d806a033c1980c9), (455,0x1fe0ee073036c1ac0d0067833419004e), (473,0x1fe0fd07c83c81de0e406683141780b8), (474,0xff07e83e81e40f1072035017c0b7), (481,0x3f41f20f107703a01a80d0067832018a084), (495,0x2aa05382200ce037013c0920450180080022004), (500,0x3e41e40e106683041600a004f0274122060), (502,0xba011e060828413c05e01d80dc03e00e), (515,0x18008003881b809e04d02080e005a020), (518,0x197438a0f303e81e40d806102f013c09003c), (573,0xe0617c0bc03cc0fa0790388190076037), (591,0x38a0f30780380180079038017807c03c), (607,0xaa814e06701b80bc050027803801a009), (645,0x2d810004101f00f006e032018009803e019), (654,0x17403e01d80c005a02a010007403400c), (655,0xbc05c02680f807602000f807402200e), (658,0x10005002080f807003000e804401c008), (659,0xc003e81e40ec05802080f8070030), (660,0x6801c00c005a02a014809803a011), (662,0x2c208003e81d00c204d022808003a014), (665,0xeac7030be039010007d03301900b604d), (690,0x6d033017c0ba05802b014009f04e024411c087), (712,0xee05f02ec1600af056823c10803a), (720,0xfe07e83e81f00f4070033418009d), (722,0xf807083781b60d00668320182098), (724,0xfd07d83dc1cc0de06d828013e08e), (730,0x3f81f00f0074039c1ac0ce06302d815c0a6), (745,0x5f80e203e41e60ee06082bc0fa02d), (748,0x16e09e02f010407803701780a803e011), (774,0x5a82aa8240024010), (842,0x38a10007c03841a00cd05e028013a08c), (853,0x1d58e0612e038819007c03b01b80c005e00e), (925,0xe0465d0e2858010007d03081780a0020), (932,0x155022206e02f00f806002f010007c032004), (948,0x1c507e03cc1c00c9060827c13a099), (1006,0x7303781ac0d006783281600a004c824411c04e), (1109,0x1c507083341600ad0540280130091), (1137,0xaaa0980480060024010), (1138,0xaaa09c0480070024010), (1148,0x1b809e03e01e00ec06002f016808003a00b), (1168,0x197438a10007f83f41f20f106782a4098048), (1185,0x76a0e204d80fe06a03200e005e013), (1201,0x100071037018409204101f00f0052020), (1234,0x2d80ec06e01f00dc06002f013007c032011), (1236,0x8003e81e80d804d01800b404801d), (1238,0x1c40bf04780fe07102f009c04001f), (1239,0x38817e09702000fe06e02f00c005e029), (1246,0x1c408f82000fe06e02f00c005e026), (1247,0x74037687102fc07f032017805e02b), (1259,0x7170b803f81e608003881a009e049), (1268,0x180080030817809e04902080f8078019), (1269,0x6af0b003cc10007d03081780a0019), (1272,0x9e04902280c005a0290100074032011), (1274,0xc6813a05d02b815807f03e80f8076032), (1277,0x9802c013c08203700f8068032014), (1278,0xf003e81c40a004902080b4052008), (1279,0xd621c50be01fc0fa07103501980ac03c), (1280,0x3a01bb4c6817005d82000e206e028013406002e), (1282,0x1c08d5e55408f01840a8037017808003e004), (1283,0x1550220084028013c08a0300168080032011), (1285,0x504100061028013c09a045018008003e011), (1502,0x8003e81c40dc06801c00b4052008), (1504,0x8003c81d00c205c02b80dc04001f), (1505,0x12c08e010407802d0150074034011), (1506,0x10007c83a01ce0e405f02dc152036), (1507,0x5540a081a007603801b80b4052011), (1508,0x3b01c00b403e01d00c8058022008), (1509,0x740376871010007f03e80c005e02d), (1510,0x756381871010007f03e80bc05a029), (1511,0x10007f83c81c80de06082bc15208e), (1512,0x5002780dc06001f00c8050022008), (1513,0x702357955038817f03080bc03e01d), (1514,0x55408802100a004901780b4040011), (1515,0x7f030816c07c03b015008003a019), (1516,0x6890e2833819807d0388184060020), (1517,0x8003f81d80e204f02680bc05a01f), (1518,0x8003f81f40e807101d80bc05a024), (1519,0xba03f81f408203b01b80c0054020), (1520,0xff07c83c81c80de06a030416e036), (1521,0x554088014009202f0148080022004), (1523,0x76a35784a00e206a01c00bc052008), (1524,0x10007f83b81b60d006782f811c04e), (1525,0x7d03881b80c204d02080f8060020), (1526,0x14105b01fc0e206701f00dc060029), (1527,0x14105b01d80b003e01b808003e019), (1528,0x7d03c81c409a04502080f8052020), (1529,0x7d03c812408a04101f00c003a019), (1530,0x6b032e87140bc03b01b807c03a019), (1531,0x79033813c09203e01b80c005e00e), (1532,0x14104001f40f204902280c0052024), (1533,0xc004001a008203b01b80bc052008), (1534,0x6501e00ec06e03001780b405200e), (1535,0x6b10b002000fa06102f0140092020), (1536,0x5e02e00f807602000f807401c00c), (1537,0x1c405701fc0f204f02080c005e00e), (1538,0x7f03b01c40dc06c030813c07c030), (1539,0x7d03c81d80c205e02e0124070020), (1540,0x7d03d01e40c205c0280124078020), (1541,0x7d03c81b00d605b028013408200c), (1542,0x10007903b01c40ca03c01c00c005a02a), (1543,0x2320bb03700ec06002f010007c02c00e), (1544,0xdc05001f00ec05e02d010007402200e), (1545,0xdc05001f00dc05e029010006402200e), (1546,0x2200c104e8268132096018008002200e), (1547,0x26c11805b01d80b003e01b808003e019), (1549,0x2000e2058028010407c03000c804401c008), (1550,0x5402000d0058024810407c03c01800a4040019), (1551,0x5802b813c08203e00f807403200e), (1552,0x17c08e02000fa06c026808003a00c), (1553,0x7d03a01c40c205e02e013c05a019), (1554,0x2000f106483141820b805b02b815a0a9), (1555,0x7d03d01e40e206e03600f0060029), (1556,0xe406082f81760b005782b411c03a), (1557,0x6ae0e2858010007d030813c03e01d), (1558,0x6ec0b002000c205e0280134040019), (1560,0xe806af0bf01fc0fa064030815007c02f), (1561,0x8003f81f40f407902c013c07c037), (1562,0x1ab838a17c08e01f40f204101f00c003a019), (1563,0x7f03e81e40ec06e03400f8076038), (1564,0xf907a03c41b00d106082f81780a0), (1565,0x17c08e02000fa051026811404001d), (1567,0x8003f81f40f207603580ec05e02d), (1568,0xe8213607903c016c0ae03800f806e029), (1569,0x5d205e02ec16e09e04d0184082021), (1570,0xe806af0bf01fc0fa06e03201840a803e), (1571,0xd6216003f81f40c2054028012408a020), (1572,0x16103f81f40f207203701900bc05401f00e0044012), (1574,0xdd816004001f40c205e028012408a020), (1575,0x6ae0e285040fe07d03d01e4078037), (1576,0xd5c1c50a082000fa07901c00c005a029), (1577,0xcb80ba05702b013c09c04801e8082030), (1578,0xbb03e81e40ec05802080f8076011), (1579,0x357071416c0ae037013007c03001780a404800e), (1580,0xbc05001d80dc06002f00f806402200c), (1581,0xc003f810407002d00e804401c008), (1582,0x38a08003c81d00e206701d80e006e02f), (1584,0x5802801240820300168074032011), (1585,0x7903b01d00c205e02e0160082020), (1586,0x6ae0e282700bc04f02600f8076030014808003e011), (1588,0x12808c00dc060029013007c032011), (1589,0xbf02000fe07d03701900bc05401b808803e012), (1590,0x7903b01d00c204101f00f0060019), (1592,0x6802800c005202400f806402200e), (1596,0x8003081780b804d018007402200e), (1597,0xc680b605602a00d003b01c00c005e00e), (1598,0x7d03c81d80e206e034013c09a038), (1600,0x1d58e066b032e87142e0080038813c060029), (1601,0x8003c81d00e206e02c0140052011), (1604,0xc506082f81600a904f8264110040), (1605,0x12808c014409204501800a4040019), (1607,0xd6216004001e40e206102f014009a020), (1608,0xe283d81e80e406082ec1700b705782b0128084), (1609,0x1c40d005002780e006e02900f806402200e), (1611,0x155025812803400ec06002d014809003a019), (1613,0x17d03e81e40e206e036012408a038), (1614,0x8f044018209d04c817807c030010007c02200e), (1615,0x18d016c0ac054012408a03e01d80c005e00e), (1616,0x1c409704780ee030017808003e011), (1617,0x75639682f81760af04d01fc0fa07b), (1618,0x358955029c0ce04201b80a8050027813403e004), (1619,0x10007f83f41f20ee06f035c18a0a9), (1621,0x5540e20504078030017808003e004), (1622,0x1c50a082d80f205702080ec06e019), (1624,0x8003e81e40e206702b813c09a038), (1625,0x1c507f83e41e40e406f03501820b7), (1626,0x1978ba20ba05b02b00d003801800bc05200e), (1627,0x5d206082e01600a104f810002a010), (1628,0x5540e205840a0030017808003e011), (1629,0xeac70309701c40c803b01b80c005e00e), (1630,0xfb07903c41d80e407083401820b0), (1631,0x5d008003fc1f20ee072035017c01e), (1632,0x1780b801f40f2071036019c0a0038), (1633,0x5540e2015c05a02000f8074032014), (1634,0x7d03d01e40e206e036014009203c), (1635,0x55408801c409204100f8064022004), (1636,0x1c40bf04b810007f038817805e00e), (1637,0xee067832418a091047023411204e), (1639,0xfe07d03c81b80d005e02c00ec07002f), (1640,0x2000fe07d037017807602f010007c03a00e), (1641,0x3f81c80dc06402480dc05e02d014804801c004), (1642,0x14008c030010005802080dc03e019), (1643,0x7903881b80c205e0280124060020), (1644,0x8003e81e80f2076034018407001d), (1645,0x8003e81e80c205e02800ec03e01d), (1646,0xa803f81e409204101800a4040019), (1647,0xee07383781ae0d0067833018c04e), (1648,0xd8068033414009f04c8244110084), (1649,0xdb065031c1620aa04f8244112084), (1650,0xe406b834019e0ca06482bc12e084), (1652,0xf803e81e40c205e02e015c0a0037), (1655,0x756381871010007f03e810405a029), (1656,0x1c507f03f41f20f2064830413e099), (1657,0x1c40bc05002780f806e029010007c032011), (1658,0x1ac0cba1c503e81e40c205e02800f003a019), (1659,0x65d0e285c01e608003c81c409e02f), (1660,0x6342aa02d813208904200bc04e004), (1661,0xfd079838419e0c5060827c132084), (1662,0x2fa08003e81e40e204101f80b805a029), (1663,0x100079830414009f038010005c010), (1665,0x7903881840bc05802780bc05201d), (1666,0xf3068031813209103881a4080029), (1667,0x7883b81d80dc06a03401940c505802a4118084), (1668,0x790280124060029010006402200e), (1670,0x6af079833c0f204902080c0052019), (1671,0x554094021406e030014809002200a), (1672,0xd6207903881900c20540278124060020), (1674,0xdc05e01b80c005e02600f807403200e), (1675,0x6af0a083cc0fa0790308178076037), (1676,0x6af0bc03cc10007f03c81840be037), (1677,0x10007d03881b80b804d02500c002200c), (1678,0xc003f81e40dc05e02080f006e020), (1679,0xc9062830417e0b705682a4140099), (1680,0x65d0e285f81e608003f81f409e03e), (1681,0x1c407983b81bc0cf05f02f01700a9), (1682,0x16c07f03c81c40dc05e01f00dc064016), (1683,0x6af08803cc13004f02480b402200e), (1684,0x5d02aa85001e60cf03c810407c03c), (1685,0x2f013605b02000fa07903380f806e032), (1686,0xd5c1c503f81f40f204f01f00ec06e019), (1688,0x55404001f40f2071037014009e04d02280a4022008), (1689,0xe060e404001fc0e407103201780a004f01f00bc02200e), (1690,0xdc05e01b80c005e029010007c03200e), (1692,0xe046af0b002000f607703081780a0020), (1693,0x1ac40fe07d03c81840a804f02480f8070020), (1696,0xdc06102f00dc06002f014807c03200e), (1698,0xd6065d0e281b807c03b01b80bc05a029), (1699,0x17403e01d80bc05a029010007403400c), (1701,0x1fa0f907903c41a80d00678314160084), (1702,0xed610007f83f41f40f907903b81bc0ad), (1703,0x33c0c205c02c013c0600290100064028011), (1704,0x1f00f106682b415209103c810406202f), (1705,0x1e40da06a033c13e09d04c823810c084), (1706,0xaa81c408881c40a0030014807c032011), (1707,0x10007903a01a40ce05801f00dc064016), (1708,0x1fe0f907883901a80cf0648314160084), (1709,0xaa805001e00e006001f00e8064022004), (1710,0xbc04f02680f8076030010007c03a011), (1711,0x2f013605b02000f207402b80f806e026), (1712,0xd6065d0e281fc0fa079037013c076037), (1713,0x4e81dc0ec075832817403e01e00ec06e01a), (1714,0xcbe1c50b881fc0fa0790388124078038), (1715,0x2f013605b02000f207603400f806e016), (1716,0x2f011804001e40e80490228080032014), (1717,0xfa07a03c81840bc0500268114078020), (1718,0x10007903401840bc0500148080032011), (1719,0xcbe1c503c81c40dc06102f0134060020), (1720,0x1ac438817e09702dc10007f038819006002f), (1721,0x29e080030817809a045018008002200e), (1722,0x15006802c0140060029010006402200e), (1723,0x1e40e406782f81600af04200e806c02c), (1725,0x38a08003f81f40dc05e01e00ec06e01a), (1726,0x38a07d03701ac07803b01b80c005e00e), (1727,0xc680b605702000fe07d037017807601a), (1730,0x1600a0048823810007d03881b80d003c01c00c005a029), (1731,0xcba1c507981fc0f207102780f8076012), (1732,0xd5e17e07982000fe07d032015009e03e), (1734,0xd6065d0e281fc0fa07902f0104076037), (1735,0x1f00f307003201820a80500264128084), (1736,0x1f80f3070837819e0cc0628280138099), (1737,0x38a0f3078830413e09904801fc080010), (1738,0x38a0fe07982c415209103f010407c03c), (1739,0x2e00fc07982b0100071037013c09a030), (1740,0xf207103601840bc05001800a4040019), (1741,0xaa81c404502100a0030016807c032011), (1742,0xd5e1c50bf03cc16c07f03c813c082036), (1743,0xd5e1c50a083cc16c07f03c813c08203e), (1744,0xe0411e07981780a804f01d80dc03e00e), (1746,0x18008003c815c08203e01e00dc040019), (1747,0x18d015806e02680ec06002f016809804800e), (1748,0x155025c06e02080f806002f00d805c022004), (1749,0x1ac4aa811e042015009e03e01b808003e004), (1750,0x1ac42c00f906082000fa061028012408a020), (1751,0x2000fa074035814006002d010004401c00c), (1754,0x15500bc05c01f00f003e01d00c8038018004), (1756,0x10007203881b80c805002680f806e02f016804801c004), (1757,0x18d01740ac03700f807603201800bc03400e), (1758,0x5f9079830417e09f04001fc0e206402f013c02200e), (1759,0x79033c17c0b005782a8150098048823010c04f), (1760,0x1ac0cba1c503e81e40e206e03080f0060019), (1761,0x1c0c2e00f304001f40f2071028013c060029), (1763,0x1abc1e608003c81d00c205e02d01500a0037), (1764,0x197438a0fc07981fc0f206102780f0076016), (1765,0x1c0838a16007981fc0fa06102e81640a004f), (1766,0x1974aa81c50b883cc0dc05e028013c022004), (1767,0x3e01e60f1070833c1900c506082b409e040), (1768,0x3ab1c0cd6065d0e285c0100071037013c06002d), (1769,0x35783cc1c007d03c81c40c205e02800ec070020), (1771,0x32f858018a08003f81840a80500278114040019), (1772,0x3a004780e405e02a00f806e02000f807401c004), (1773,0x32f858018a08003f81f40c2054028013c08a020), (1774,0x6f03581a00cc05b028013e09c04c0244110084), (1775,0x34485f02000f107083781b007d03c816c08203b), (1776,0x38183cc10007f03881900bc04f01d80bc02200e), (1777,0x32e97e038a0f306081b80a004f01b80bc03e011), (1778,0x5540e284b40fe07a01e00ec06e0300148090032004), (1779,0xc680b603901b80c804101800bc05a0290090038010004), (1782,0xeac7032aa030010006e032010407603801800bc01c004), (1783,0xeac703358197438a079038813c09204101f00f0060020), (1784,0x1fe0ee075039c1a00cf06502fc1740ac04f8268118084)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d82dd801f611be007d80e7801f600fa029f81de80a7e109e029f835d80a7e10ce029f82fc80a7e053e0e1080e7c162c039f05c100e7c16ec039f03d100e7c1b34039f11f700e7c0b24039f06bb00e7c0ec41c21007d830f801f60c36007d830b801f60c26007d846f801f6055e007d8132801f600a6007d80bf801f611a6007d8114801f62556007d820b801f623ca007d8370801f60c1e007d8729801f61b06007d8654801f611de007d8211801f60b16007d820d801f6267a007d892d801f60b82007d82de801f62452007d803e8073e07f201cf80e780a8603e602a1812e80a8603f202a1843980a860ffa02a1830380a860d8602a181fe80a8611a202a1894e80a8610c202a184fb80a86159202a181f880a860e3e02a181f180a8609d208dc80e7c187c039f061b00e7c185c039f061300e7c237c039f06e100e7c183c039f0e5300e7c106c039f005300e7c108c039f12ab00e7c23bc039f0ca900e7c360c039f017f00e7c234c039f041700e7c4794039f02af00e7c48a4039f007d00e7c0bb4039f026500e7c162c039f133d00e7c16f4039f05bb00e7c16ac039f05a700e7c25a4039f0af700e7c2384039f096d00e7c1044039f01cf0150c1754054307b10150c2374054306eb0150c1e94054302a10680401f604ca007d82d5801f60b4e007d82d6801f611d2007d899e801f624b6007d820c801f60b66007d8467801f6139e007d807d801f612a2007d8699801f61496007d8122801f604a2007d812e801f60c9a007d83f3801f60bc6007d840b801f6144e007d857b801f618ce007d803e81a4a055f061f0157c014c055f12ab0157c105c055f11e50157c186c055f017f0157c1b84055f06170157c184c055f060f0157c394c055f0d830157c32a4055f0d430157c1094055f05ab0157c169c055f05ad0157c23a4055f133d0157c496c055f05b90157c189c055f043f0157c11c4055f09250157c3924055f060b0157c42e4055f09470157c0abc06bb048d01aec0b7c06bb042101aec0f4406bb064d01aec278c06bb017701aec129406bb096d01aec0d7406bf133901afc237406bf0a2301afc073c06bf01f1057b40d760dc2035d830f80d760c36035d830b80d760c26035d830780d761ca6035d865480d76128e035d86c180d76084a035d899e80d76258a035d892d80d760826035d81af80d7606ba044d86bc8113603e20ed4816fc105c05bf058b016fc1b8405bf0e53016fc4cf405bf12c5016fc496c05bf05b9016fc169c05bf05b3016fc214c05bf0725016fc1aec05bf05ff016fc168c05bf0411016fc4ce405bf0af7016fc0d7c05bf035d016fc07c41da902af830f80abe00a602af895580abe082e02af88f280abe0b2e02af837080abe0c3602af830b80abe0c2602af830780abe1ca602af86c180abe13e602af82c580abe267a02af892d80abe0b8202af82dd80abe07f202af817680abe05be02af839280abe0be202af88ec80abe068e02af835d80abe082202af820280abe055e044d86a4811361c22044d857b811360d86044d81f081136053e044d80f98113615c2044c816fc0fe405bf061f016fc186c05bf0053016fc05fc05bf0497016fc4aac05bf06e1016fc185c05bf0613016fc183c05bf0e53016fc32a405bf043f016fc11c405bf0e49016fc182c05bf10b9016fc251c05bf0627016fc249405bf0d83016fc350c05bf058b016fc16ac05bf05a7016fc16b405bf08e9016fc4cf405bf12c5016fc496c05bf03d1016fc193405bf09e3016fc115c05bf02df0243c1254090f05eb0243c3524090f07db0243c4bac090f03e30243c1824090f08dd0243c287c090f005104934115e0b56045782d38115e0b5a045784748115e0c4e045784928115e07a2045783268115e0842045781768115e08e20457830f8115e00a6045789558115e082e045788f28115e13e6045782c58115e0dc20457830d8115e0c2e045783098115e0c1e045787298115e267a0457892d8115e0b82045782dd8115e1c8a045781928115e0e9e045788288115e08ae0487899a8121e21be048784bd8121e1c2204878592825b205bf061f016fc014c05bf0d43016fc4aac05bf05ab016fc169c05bf05ad016fc23a405bf03d1016fc193405bf09e3016fc108405bf06e1016fc186c05bf0617016fc184c05bf060f016fc394c05bf0ca9016fc251c05bf0d83016fc108c05bf133d016fc496c05bf0da1016fc014405bf01bb016fc3cc405bf0945016fc30ac05bf05d1016fc0f6c05bf0409072b405fe0c2e017f83a3805fe11da042a8029c162c00a7061b0029c185c00a706130029c107400a705ab0029c169c00a705ad0029c23a400a7095b0029c4cf400a712c50029c496c00a705bf0029c16e400a705b30029c18a400a7062b0029c18bc00a706af0029c22a400a70caf0029c266400a7042b0029c2bb400a705e90029c0fe400a707010029c175c00a710b50029c3f9400a70aa10029c05fc00a70053016fc121c05bf0987016fc262405bf07d3016fc0b7c0ba708dd02e9c1ae40ba7041502e9c22fc0ba7079d02e9c14240ba7042102e9c0fbc0ba703f102e9c0b540ba70f5f02e9c42cc0ba713e902e9c499c126d017f82c5805fe0dc2017f830d805fe0c2e017f8309805fe0c1e017f8729805fe0302017f80bf8174e095605d389bb8233200a7061b0029c185c00a706130029c18bc00a7042b0029c174c00a704150029c16ac00a705a70029c16b400a708e90029c256c00a708a90029c1abc00a70caf0029c2bb400a7125b0029c266400a706290029c18ac00a7058b0029c17a400a707010029c175c00a70fe50029c2a8400a701dd0029c10fc00a7060f0029c11c400a70e490029c182c00a710b90029c107400a700530316c24940c5b062d0450c1b0c114300f50450c1484114306e10450c394c1143133d0450c16f4114305bb0450c006c114301f70450c07c4114301fb0450c08fc114309770450c2334114307cb0450c4ddc114304210450c193411430a550450c2284118308c1056ec2b741221) (ReplayFast.packedGroup 3 0x835014fc1024053f0139014fc395c053f03db0483407ae0dc201eb8729807ae267a01eb892d807ae10a601eb82f8807ae0bfe01eb8202807ae168e01eb885c807ae09b201eb821f807ae10ea01eb821d807ae0d9a01eb838f807ae001207c2807fc0fdc01ff058b007fc1b8401ff0617007fc184c01ff060f007fc394c01ff133d007fc496c01ff06d7007fc0ef401ff05ff007fc1dc401ff0725007fc1f4401ff03fd007fc0c7401ff0329007fc0c8c01ff0411007fc233c01ff09cf007fc333401ff06c3007fc234401ff01eb007fc29fc01ff0a53007fc03fc053f0da3014fc2ecc053f000309ac401f6082e007d830f801f600a6007d84f9801f60b16007d830d801f60c2e007d8309801f60b82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xff807f807ae23ca01eb800d807ae03e601eb80f8807ae03f601eb8103807ae047e01eb8434807ae1c9201eb8305807ae03d6029f821080a7e07a2029f814f80a86275202a184b680a86128e02a185ce84e52053f06e1014fc394c053f133d014fc496c053f0b47014fc42e4053f1395014fc10fc053f01a3014fc1744053f0813014fc21dc053f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7d8307801f61ca6007d8029801f62556007d86c1801f613e6007d8319801f61952007d8477801f60846007d82c5801f6267a007d820b801f600fa00ff8295803fe03ba) (ReplayFast.packedGroup 0 0x1f60dc2007d830f801f60c36007d830b801f60c26))))))
def a10 : List (Nat × Nat) := [(41,0xd0c1c407c83cc18207d), (62,0xd5c0f907983040fa071), (191,0xcb81c507983041760ad), (231,0x3e41e60f0070830415a040), (367,0x1740aa810007c83cc18a0c105d02b815a07d03881b80a000e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d8029801f6083a007d82d5801f60b4e007d82d6801f611d2007d84ad801f6267a007d8962801f60b6e007d82d9801f60ef6007d83be801f607fe007d82ea801f6050e007d84b6801f60dea007d803e8059e0c66016782078059e030a016789248059e11a6016780c98059e02ce01a380d1806fe012201bf80f8806fe042e01bf811a806fe037e01c1846f8070603c201c185688070612c201c1844c80706095a01c187a78070609ee01c186c582442037f02f100dfc161c037f059700dfc1614037f0c8500dfc3cfc037f02eb00dfc0b94217501a383708068e0c3e01a3830d8068e0c2e01a383098068e0c1e01a387298068e1b0601a3899e8068e24b601a389d48068e0fc601a3846f8068e07b6076a80c9c187c0327061b00c9c0614032708d300c9c014c0327041d00c9c4924032706e100c9c185c0327061300c9c183c03270e5300c9c360c03270ca900c9c23bc03270d4300c9c4cf40327002100c9c251c032709cf00c9c1b0c032712b700c9c4fb40327032500c9c076c032705c900c9c144c032712eb00c9c088c0327023f00c9c362c032708d100c9c11ec032709950488401f607fe007d84b6801f60b0e007d8654801f6084a007d8211801f600a6007d8370801f60c3e007d830d801f60c2e007d8309801f60c1e007d8729801f6267a007d892d801f6084e007d803e8064e0042019380ad8064e128e019384e78064e0d860193895b8064e27da019381788064e064a019383a78064e04e2019384bd81cca00fb041d003ec175400fb06f5003ec0ffc00fb096d003ec161c00fb06e1003ec187c00fb061b003ec185c00fb0613003ec183c00fb0e53003ec360c00fb08ef003ec109400fb12c5003ec059c00fb02f1003ec01f4032710b500c9c47940327019300d1c237c0347059700d1c321403470f3f00d1c0bac034702e5085d4064e00a6019383708064e0c3e0193830d8064e0c2e019383098064e0c1e019387298064e0b56019382d38064e0b5a019384748064e12b60193899e8064e24b6019382958064e03c20193879e8064e0122019380f88064e042e019384b08064e15ee019382818064e095a0193898e8064e0962019381318283a00fb0167003ec1b8400fb0617003ec184c00fb060f003ec394c00fb133d003ec4b1400fb125b003ec01f40327033900c9c276c032703a700c9c218c032710bb00c9c0fd4032708df00c9c07840327001900c9c3cf40327009103ca4059e0dc20167830b8059e0c26016783078059e1ca60167899e8059e24b6016782dc8059e08560167899c8059e11be016786668059e03c20167800c8059e1e7a0167804881e5200fb06e1003ec185c00fb0613003ec183c00fb0e53003ec4cf400fb125b003ec16e400fb0771003ec1f4400fb03fd003ec0c7400fb08cf003ec4ce400fb07c9003ec237c00fb0e0f003ec02641e79005383708014e0c3e0053830d8014e0c2e005383098014e0c1e005387298014e267a005389628014e0b4e005382d98014e0b1600538029801f60846007d8212801f613e6007d86a1801f62556007d8808801f611de007d8654801f60c66007d86c1801f600fa016780b38064e0dae019381de8064e0bfe019382d18064e0ee2019383928064e0fa2019381fe8064e063a019381948064e0646019384678064e139e019384698064e0d86019384688064e032601a387a78068e256e01a383e48068e0dce01a389b483682032703bd00c9c0e540327036b00c9c0e74032708a7064f4059e00fa016783708059e0c3e0167830d8059e0c2e016783098059e0c1e016787298059e00a6016789558059e1b06016784f98059e0c66016786548059e11de016786a18059e0b160167899e8059e258a0167892d8059e02ce019384298064e0e4a019382f88064e0bfe019382088064e080a019380208064e0d9a0193838f8064e0262019387988064e1262019385888064e256e019384e78064e0d860193817b8064e07420193815f8064e07160193819282d5a026306e10098c183c02630e530098c1b340263071f0098c00240263133d0098c496c026300370098c04f4026307c30098c208c026304c90098c055c026301290098c049c026308510098c4adc026301cf0098c1c74026307210098c237c026300110098c021c026301d3081c4049e267a0127892d8049e1aea08dc8020c17c4008304050020c162c008307250020c1044008308530020c17fc008309f30020c18cc008312ab0020c1094008306e10020c183c00830e530020c4cf4008308670020c04c40083007f0020c04f4008301b50020c057c008304ab0020c4e54008304a70020c48a4008303950020c2dec008308dd0020c1ccc0083000b0020c1e8c008308230020c132c008305510020c054c008301270020c1c84008306ad0020c1c8c008302250020c010403270193043f404c60b1601318433804c60be201318202804c610a6013182ff804c60e4a01318955804c613e601318212804c60dc201318307804c61ca60131899e804c624b6013180988068e02be01a389ca8068e094e01a384b98068e16f6073280afc496c02bf0f8900afc068c02bf09e300afc189c124901318208804c613e601318319804c6255601318307804c6267a0131892d804c6037e013180e0804c60262015f81ca8057e11ba015f85118057e0016015f80ab8208a0263133d0098c496c0263092b0098c108c026312c50098c3d3c026312b70098c12c4026311e50098c4814026309470098c251402630a510098c1c840263013100afc134c02bd0167803e8059e0dc20167830f8059e0c360167830b8059e0c26016783078059e1ca6016780298059e2556016786c18059e1952016786a18059e08460167899e8059e24b6016782108059e079e016781e88059e1e9e0167895b8059e0962016788f28059e094e016789028059e128e016780b3807ae12da01eb807f807ae036a01eb8798807ae168e01eb84b9807ae144601eb838f807ae090a01eb822a807ae249e0476807fc496c01ff05d1007fc372c1025) (ReplayFast.packedGroup 3 0x1bf80c4812aa034706e100d1c394c0347133d00d1c496c0347093100d1c1f8c0347071f00d1c00540347076d03994064e0a56019383708064e0c3e0193830d8064e0c2e019383098064e0c1e019387298064e1b06019382128064e0846019380298064e267a0193892d8064e030a019382138064e11a60193837c8064e064a019389758064e11a2019383008064e01c6019380b38064e0212019380858064e043e019385728064e168e0193809c8064e1a1613ec80b3c107402cf05ab00b3c169c02cf05ad00b3c23a402cf095b00b3c4b0402cf062300b3c09a402cf13a1031b401f60822007d8370801f60c3e007d830d801f60c2e007d8309801f60c1e007d8729801f61b06007d86a1801f6084a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1bf892d806fe0b5601bf82d3806fe0b6601bf8426806fe032601bf8319806fe0e6e01bf885a806fe074201bf8908806fe0d1201bf8210806fe07a601bf8468806fe0f4e01bf80df8070615ca01c181eb8068a037f01b500dfc085c037f01bf00e0c18d4038304b300e0c12a40383092500e0c48a401fd01bf82af806fe0a1a01bf8507806fe1a16) (ReplayFast.packedGroup 1 0x6fe00fa01bf81cb806fe0bfe01bf8208806fe0dc201bf830f806fe0c3601bf830b806fe0c2601bf8307806fe1ca601bf86c1806fe084a01bf8029806fe258a))))
def a11 : List (Nat × Nat) := [(32,0xbf01c508003f81f20f307003040fa07003201500a0004), (41,0x6ae07c83cc18207d), (62,0x35707141e60f007483040fa04f), (127,0x1c0838a16007982000fe07d03081780a004f), (147,0x5f807982a00d0058028006402200e), (152,0x5f808883e41e60e106783040fa07003401900b00500278124080004), (175,0x2c00fe07981f40c205802a013c092011), (179,0x1fc0f807982040fa041), (201,0xd5c1c507f03cc1820af05481f40d004f024810405a00e), (209,0x17402200f306c0304110050027812405a00e), (223,0x35707141e60ec074830415e0a903e813c05a00e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x269832e809a611a2026982c0844ba032712c500c9c169c032705b300c9c0e5c03270a7102d1400260c3e0009830d8002600a600098370800260c2e00098309800260c1e000987298002619520009801680026128e000989f68002600260009846980026139e00098010800260d86000981928002600fa0009817b80026109a000986c180026267a000989628002624b6000980c9800260b0e000989758002611a2000982868002603f60009800a800260012026981eb809a605b6026983eb809a625be02698085809a6037e06328004c1b840013061f0004c186c001306170004c184c0013060f0004c394c0013007d0004c00b4001300210004c32a4001309cf0004c360c001300530004c251c001313ed0004c004c001308d30004c064c001305870004c07ec001300150004c1b0c001303250004c4bac001308d10004c1434001303970004c17fc001302f70004c2134001304110004c10940013133d0004c496c001300090134c1f5c04d3010b0134c04f404d301bf0134c18cc04d30c890134c055c04d3071f0134c0634104501fb8361807ee064a01fb817b807ee109a01fb8212807ee084601fb8962807ee0b5a01fb82d5807ee0e6601fb8870807ee225e01fb83a7807ee075201fb81e9807ee084e01fb838982d5a0013050d0004c187c0013061b0004c004c001308d30004c1094001304230004c014c001306e10004c185c001306130004c183c00130e530004c002403f7013900fdc1c7c03f70c8900fdc059c03f701bf00fdc087c1a15019382128064e00a6019383708064e0c3e0193830d8064e0c2e019383098064e0c1e019387298064e267a0193892d8064e0b6e019382d98064e0ef20193846e8064e07fe019381ab8064e06b2019382778064e12da019384808064e00320193804a8064e0122019383eb8064e000e01f28016c1b84005b061f0016c186c005b06170016c184c005b060f0016c394c005b0d830016c1094005b00530016c4cf4005b05b70016c16cc005b01930016c1de4005b08dd0016c0ffc005b03570016c0d64005b096d0016c07ac005b00910016c00b403f708df00fdc00641115002d830f800b60c36002d830b800b60c26002d8307800b60dc2002d8729800b61b06002d80c9800b611ba002d8212800b60b66002d82db800b600a6002d83bc800b606ae002d81ac800b607fe002d84b6800b603d6002d803f800b60092002d81a9800b6069e002d803e800b60822002d899e800b624b6002d80bf800b611a6002d80f9800b611e2002d828a800b6176a002d83d1800b60a02002d81f8800b6133e002d81f1800b6005a01fb84328312a005b06e10016c187c005b061b0016c185c005b06130016c183c005b0e530016c4cf4005b125b0016c1094005b05b30016c16dc005b00530016c064c005b07790016c0d5c005b03590016c0ffc005b096d0016c360c005b08dd0016c07ac005b00490016c05fc005b08d30016c07cc005b007d0016c0d3c005b03530016c23c4005b05150016c1044005b0bb50016c1404005b099f0016c01fc005b07a30016c0fc4005b095f0016c1974005b03010016c0144005b010b0016c1754005b0ca90016c169c005b10110016c350c005b03f90016c2134005b01db0016c0eac005b129d0016c00b403f701bf00fdc00cc03f710e10457407ce0dc201f38729807ce24b601f3838f807ce0b1201f383b6807ce0e6601f380cd807ce15f201f3800b807ce160201f381f0807ce21be078680f5c1b8403d70e5300f5c4cf403d7125b00f5c1f9c03d70e0d00f5c001c03d7073300f5c1db40e3d01db84268076e07f201db830f8076e0c3601db80bf8076e11a601db830b8076e0c2601db846e8076e00a601db83708076e0c1e01db87298076e267a01db89628076e24b601db82e08076e0b7a01db80858076e006e01db803f8076e03b601eb8468807ae253a01eb86a4807ae0b0201eb8187807ae0fb601eb81f8807ae07c601eb8859807ae09d201eb8170807ae0e3e01eb84c2807ae10c206f880edc213403b7030100edc4b1403b705b900edc16b403b705ab00edc16dc03b7075100edc142403b701bf00edc18cc03b710b500edc0e8403b7121100edc4c0c03b703d300edc076c03d7067500f5c0c9403d7079701b34076e0c6601db81d08076e258a01db885a8076e0ea201db84c28076e25be01db81f884c1a037f052100dfc4cf4037f125b00dfc059c037f00e300844064e00fa019382128064e0c3e0193830d8064e258a019382dc8064e0b4e019382d98064e072e019382d18064e032601bf81cc806fe02fe01bf853884ce2032712c500c9c1094032705a700c9c16cc0327007d00c9c0e5c032705a300c9c17fc032702dd00c9c161c0327041100c9c1b840327061f00c9c186c0327061700c9c184c0327060f00c9c394c03270d8300c9c32a4032708ef00c9c4044032709d900c9c350c0327005300c9c4cf4032708df00c9c14ac032701a300c9c01440327009100c9c0264032701db00c9c2134032701bf00c9c064c03d7041300f5c0eac03d7072f00f5c18cc03d7086900f5c216c03d708d100f5c234c03d7003300f5c261403d7034700f5c0fd403d7059900f5c1e5403d700150399400ce24b60033820c800ce07fa00338192800ce0d8600338980800ce1b460033850f800ce1216003383fb800ce006601eb8018807ae0086066a80edc185c03b7061300edc183c03b705bf00edc16f403b708cf00edc10ac03b708d300edc070403b7041500edc498c03b713a500edc07bc03b704b900edc189c03b703bf00edc4edc03b707ad00edc0ca403b7032300edc102c03b706c300edc368411a101c1830b80706085601c1846980706199a01c1846780706267a01c182e0807060b7a01c18707807060fea01c181fe8070601e601c181f880706062208d080d1c17fc034706e100d1c394c0347133d00d1c496c034705ab00d1c169c0347093100d1c2b94034707e300d1c0f5c034703db00d1c0054034701a300e0c395c0383073300e0c0e0c0f4d) (ReplayFast.packedGroup 4 0x4c1b840013061f0004c186c001306170004c184c0013060f0004c394c00130d830004c32a4001304250004c108c001300530004c16dc001305b30004c01f40013002d0004c0f74001300210004c251c001309cf0004c1b0c001313ed0004c2134001300130004c157c001308d30004c14840013000900edc237c03b7019300edc1de403b708dd00edc0ffc03b705d500edc0d3c03b7035300edc145c03b7096d00edc09a403b7016700edc076c03f7001700fdc243403f701fb0143c08ec050f05810143c06fc11a102698192809a605ee02698962809a60b72026982d6809a60c66026981d0809a6130a0269896f809a605c2026981f8809a621660269833a809a605aa0269880a809a6260e08d080edc16cc03b705b700edc014c03b7042500edc064c03b7077900edc0ffc03b7096d00edc0d6403b7035700edc187c03b7061b00edc185c03b7061300edc237403b7084d00edc183c03b706c300edc1b8403b70e5300edc076c04d300b30134c1c7c04d301f30134c483404d3010f0134c06fc11a101db82d98076e0b6e01db80298076e084a01db80c98076e0ef201db81ff8076e12da01db81ac8076e06a601db81ab8076e069e01db82ea8076e0c3e01db830d8076e0c2e01db83098076e0c1e01db83618076e064a01db817b8076e109a01db83708076e1ca601db80248076e021601db80ed809a603e6026980df809a60756))
def a12 : List (Nat × Nat) := [(4,0x1ab838a0f307483040fa04f), (25,0x1b0cba011e07f03cc1820bf057815009e03b01b808801c004), (201,0x7983c41d20c506082bc15a0a9), (209,0x17402200f807983341900c1028013c05a00e), (223,0x14007f03e01e607d02080ec070037), (224,0x32e04b81e60b805702b00dc00e), (245,0x17402200f306c0304110050027813405200e), (249,0xba011c079836018208803e8134076018)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d7855080b5e1bee02d780f880b5e144602d784a0825b2050f06e10143c394c050f09470143c4b14050f08430143c42d4050f02ed0143c4cf4050f125b0143c16dc050f03d90143c0b84050f13030143c1c84050f07050143c0e9c050f09270143c0144006501f58134807d605da01f582cb807d6083a01f58962807d60b7201f582d9807d603ea028782bd80a1e05a60287845f80a1e05c210b280fac0fc403eb12c500fac00b403eb10b500fac109403eb042300fac109c03eb055f00fac09a403eb02ed00fac187c03eb061b00fac05fc03eb08d300fac148403eb06e100fac185c03eb061300fac183c03eb0e5300fac360c03eb0ca900fac014c03eb041d00fac16ac03eb05a700fac16b403eb08e900fac256c03eb133d00fac16dc03eb08dd00fac0a1c03eb10b300fac0b5403eb056d00fac234403eb01fb00fac062403eb094700fac18e403eb02c900fac479403eb0aa100fac4a4403eb0df700fac320c03eb0ad500fac371403eb01f5016bc101405af096d016bc001c03e502c9827880b2624b602c982db80b26064e02c982fa80b26012e02c981d380b260d8602c9820580b261fa202c9807a80b26008602c981fa80b26006a02c9806f8036a0313055f00c4c187c0313061b00c4c185c0313061300c4c183c0313125b00c4c4adc031301cd00c4c076c0313032700c4c025c0313129900c4c102c0313139500c4c292403130a2100c4c062412d90287817680a1e0b2e028782b480a1e05c20287842480a1e0b020287816b80a1e104e028781a380a1e0e56028781d381ef2005b02690016c0bb4005b03f90016c187c005b061b0016c05fc005b08d30016c1484005b05970016c1b84005b06170016c184c005b060f0016c394c005b0d830016c350c005b041d0016c4cf4005b12c50016c496c005b05b90016c16cc005b06330016c144c005b02870016c0c9c005b029f0016c2344005b129d0016c1f6c005b12eb0016c0fc4005b10b30016c2374005b03d90016c0b84005b08bf0016c0fbc005b02af0016c044c005b01090016c039c005b06c30016c4334005902af899e80abe172602af840680abe039a12b6814fc144c053f055f014fc1484053f133d014fc496c053f0751014fc13c4053f00e3014fc0424053f0119014fc046c053f021f014fc08ec053f0d2b014fc0844053f029f0157c08b4055f00d70157c14f411790211810880abe105a00be814fc4d6c053f0911014fc224c1e9d0287831980a1e0a260287813480a1e0c3e0287830d80a1e02fe0287846980a1e0dc20287830b80a1e0c260287830780a1e1ca6028786c180a1e00a6028782d580a1e0b4e028782d680a1e11d2028784ad80a1e267a0287896280a1e0b72028782db80a1e23ca0287837c80a1e0bba0287886680a1e064a0287885d80a1e005a0287846e80a1e03f6028780df80a1e15420287894880a1e04060af68134c0bb404d3061f0134c186c04d3017f0134c234c04d305210134c002404d306e10134c185c04d306130134c183c04d30e530134c360c04d304230134c014c04d3041d0134c4cf404d3125b0134c213404d302690143c0a1c053f04f1014fc0a7c055f055f0157c1434055f01fb0157c076c055f02a10157c0abc059306330164c038c059301bf0164c042c0593011b0164c08ec059307e70164c1f8c0593090d0164c3a5c0593094904b640abe083a02af800480abe05da02af842680abe053e02af815080abe0c3e02af830d80abe02fe02af846980abe050e02af80fd80abe0c4e02af849280abe0abe02af837080abe0c2e02af830980abe0c1e02af872980abe1b0602af86a180abe084a02af896280abe24b602af82d380abe0b6602af839b80abe074202af848a80abe10de02af847080abe07a602af825580abe032e02af84f180abe16ee02af85ca82442054304250150c16ac054305a70150c16b4054308e90150c256c054312c50150c16cc054304210150c4e84054306330150c1cdc054303a103c540a7e050e029f813480a7e109a029f830f80a7e0c36029f80bf80a7e11a6029f800480a7e0dc2029f830b80a7e0c26029f830780a7e1ca6029f86c180a7e1952029f84ec80a7e1a86029f821280a7e00a6029f896280a7e0b4e029f82d980a7e0c6a029f825980a7e0972029f849280a7e01ee029f890380a7e240a029f814f80a8615fe02a182f980a860c6602a1821080a860e6e02a181d0821ba053f09d9014fc2134053f04b3014fc18d4053f04b9014fc481c053f13ed014fc1094053f0423014fc4cf4053f125b014fc0914053f0259014fc4dfc053f07e7014fc1f8c053f04a3014fc12fc053f0a71097f40a1e109a0287817680a1e07f20287830f80a1e0c36028780bf80a1e11a60287829080a1e0dc20287830b80a1e0c260287830780a1e1ca6028786c180a1e1a860287802980a1e267a0287896280a1e24b60287846880a1e1a92028783ed80a1e25d60287885980a1e11ba0287817080a1e130a0287831980a1e0df2028780b380a1e0a1e0287886680a1e1efe0287801680a1e082a0287831a80a1e09660287849280a1e04520287807480a1e240a083c8134c213404d3061f0134c186c04d3017f0134c234c04d306e10134c185c04d306130134c183c04d30e530134c360c04d30ca90134c014c04d312c50134c16f404d303dd0134c008404d309470134c1b0c04d313ed0134c0c9404d301db0134c098c04d301fb0134c234404d307d90134c00b404d310b30134c0b84130901fb8114807ee04c601fb837b807ee01ee01fb84b6807ee1f1e01fb812f82ad203b7043f00edc11c403b710b900edc39240c15007d81bd81b12005b03250016c1b84005b061f0016c186c005b06170016c184c005b060f0016c394c005b133d0016c4b14005b125b0016c16f4005b05b90016c16b4005b08d10016c1f64005b12eb0016c4834005b10b30016c2374005b071f0016c0b84005b0b1d0016c001c005b08cd0016c25b4005b05d50016c2a64005b06770016c1ccc005b02a30016c0a240f6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x63300fac1f440c6d002d8134800b600a6002d830f800b60c36002d830b800b6083a002d80c4800b6005a01f58210807d6249201f58138807d604c601f58319807d60fa204b080c4c0fe40313061300c4c14340313051700c4c234403130d4900c4c4bac11b9002d80168062604d2018981768062607f20189830f806260c36018980bf8062611a60189829080626001201898370806260c2e01898309806260c1e01898729806261b0601898654806260b4e01898808806261a8601898211806260b56018982d68062611d2018984ad80626267a018989628062624b6018980fa8062615220189894e8062611ba018983a88062603f6018980c480a1e128e0287814380b5e0c7202d7816480b5e23ca) (ReplayFast.packedGroup 2 0x287896280a1e216a0287817680a1e0c260287830780a1e064e028781d380a1e0e560287885d80a1e0bbe0287817080a1e21660287831c80a1e05aa028781648234203eb05ab00fac169c03eb05ad00fac23a403eb095b00fac12b403eb041d00fac4b0403eb062300fac108403eb124900fac099403eb))))
def a13 : List (Nat × Nat) := [(22,0x6ae0e283cc1820af05681f40f204f), (62,0x3c41d80e807083341820b0), (196,0x18d038a0f306082bc0f2039), (237,0x5d02aa83f81e607e), (250,0x1c507c03cc1e00c105782040fa078), (253,0x35707140fe07d03c813c076037), (264,0x5e026c0b604001e40e805701f00e006e032), (308,0x6ae0e283cc1e20c105782b40fa04f), (323,0x6342aa03fc1e60cf06082e815e0ad01e00ec01c004), (335,0x7141e60f005d02000fa07902a0104076037), (336,0x38a0fe07e03cc1e20e805802bc102079), (343,0x17402500f307801e4070029013009002200a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d81fb800b60dc2002d830f800b60c36002d830b800b60c26002d8307800b61ca6002d86c1800b611de002d84ec800b6084a002d899e800b624b6002d81fc800b60046002d801680336038200cd804c80336275200cd879e8033607fe00cd80d182382005b05b90016c16cc005b04150016c1f24005b13a50016c07bc005b03070016c12e4005b06270016c0efc005b078b0016c1e6c005b035b03ba40006001200018370800060c3e0001830d800060c2e00018309800060c1e00018729800061b06000186548000613b20001821280006083a00018962800060b72000182d3800060b660001846f8000602fe0001846980006005a0001846780006139e0001800080336018200cd82b080336170e00cd8164803360b4600cd820a80336274a00cd80f78033606aa00cd825c8033610de00cd81df8189a01830ca90060c1b840183061f0060c186c018306170060c184c0183060f0060c394c018309cf0060c233c018308ef0060c276401830d430060c16fc018305bd0060c2374018302d50060c026c018300510060c0264018300750060c1054018312630060c4e94018301ef0060c12e4018306270060c0efc018313b70060c1eb4018303230060c0ca40183040b0060c234401830da10361401d6267a0075820c801d60d42007583f4801d6232a0075840b801d6011200758045801d61e820075803a80306269a066e804dc32a4013706e1004dc187c0137061b004dc185c01370613004dc183c01370e53004dc273c013708cf004dc360c0137133d004dc496c013705ad004dc169c01371035004dc1f8c01370a23004dc0f5c01370007004dc0f6c013708cd004dc25b40137071f004dc175401370e0d004dc07ac01370e57004dc0dfc0f3d00018654800060dc20001830f800060c360001830b800060c2600018307800061ca60001801680006139e000184678000611be000180bf8000611a600018290800060012000186c18000611de0001899e8000624b60001820c800060f92000181348000605920001846e800060a2e0001816a8000605b600018468800061896000186be8000609e2000185a08000613ba0001804c800060136000180668000601c200018000803060fc600c1849e80306018202af874b80abe041e02af851280aba05b7061f016dc186c05b70617016dc184c05b708df016dc05fc05b708d3016dc00b405b706e1016dc183c05b70e53016dc360c05b70009016dc233c05b70ca9016dc273c05b708ef016dc1f2405b702c9016dc0b5405b708dd016dc09a405b705a7016dc404405b70423016dc4cf405b7125b016dc1b6405b70321016dc0c8c05b706c3016dc4c0405b702d7016dc2d6c05b7096d016dc250405b70b7900ed40b5e267a02d7892d80b5e083202d7802880b5e013202d786d180b5e0fee02d7835080b5e0fd202d788ca80b5e1baa02d7802180b5e0116066e816ac233c05ab03fd016ac03cc05ab06d9046840b26267a02c9892d80b260b0e02c9854880b260ac202c9863b80b2607e202c981eb80b26011e02c983f380b26013207f48134c23bc04d3061f0134c186c04d306170134c00b404d308cf0134c1f2404d30ca90134c1b8404d306130134c183c04d30e530134c273c04d308df0134c05fc04d308d30134c002404d30d830134c108c04d300530134c16ac04d305a70134c16b404d308e90134c256c04d3133d0134c4b1404d3125b0134c12b404d313ed0134c09a4059305870164c2a44059305610164c31dc059303f10164c0f5c0593008f0164c29440593009903fa409a600a60269831a809a6124a026989f6809a6195202698370809a60c3e0269830d809a60c2e02698309809a60c1e02698729809a6005a026984e7809a6119e0269846f809a602fe02698469809a61b06026986a1809a6267a0269892d809a611ba0269809d809a611a20269836c809a6064602698190809a607fa02698259809a60d86026989b4809a6240a02698439809a6261e02698567809a6008602698122809a613060f6c809dc03cc274d002d830f800b60c36002d830b800b60c26002d846f800b602fe002d8469800b60b2e002d8004800b613b2002d86a1800b600a6002d8370800b60c1e002d8729800b6083a002d82d5800b60b4e002d82d6800b611d2002d84ad800b6258a002d82de800b60b72002d82db800b607f2002d8176800b604d2002d8016804ee0c6a013b8256804ee27da013b825c804ee13da013b80fa804ee027602c9831980b26059202d5819380b5605ae02d5846e80b5605aa02db807380b6e01c602db836180b6e11a202db894e80b6e0fb202db82c080b6e13c202db81f880b6e0b8602db858780b6e0eee02db83d480b6e15aa02db87a580b6e0f2608cc816bc0bb405af0597016bc4b1405af05b9016bc16cc05af0a91016bc15ec05af0585016bc42ec05af02e5045f40b561b0602d5865480b56084602d5899e80b5624b602d5861e80b56114a02d584b680b56021609408164c014c059306350164c2494059305210164c187c0593061b0164c185c059306130164c4cf4059312c50164c496c059305b90164c16dc059306f90164c1774059304b30164c4334059303250164c42ec059302290164c03a4059312050164c23740593050f041e404ee00a6013b830f804ee0c36013b830b804ee0c26013b846f804ee04d2013b8016804ee03ea013b82dc804ee0b6e013b82d5804ee0b4e013b82d6804ee11d2013b84ad804ee095a013b84ec804ee0c6a013b825c804ee13da013b8370804ee0c1e013b8729804ee1952013b89f6804ee128e013b8492804ee087a013b8237804ee05da013b81fc804ee02fe013b8469804ee0a42013b86c1804ee11de013b86a1804ee084a013b8211804ee083a013b899e804ee24b6013b8213804ee050e013b8259804ee240a013b8164804ee01ee013b8117804ee048a013b812e804ee26fe013b83f3804ee1302013b809d825b2059306130164c237c059305970164c234405930d490164c3c7c059305810164c1ef4068d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x92500f5c481403d7063b00f5c089403d700c700f5c108403d7016700f5c099c03d712bf00f5c22bc03d704a900f5c1ee403d702cd07e04031e045e00c780638207a01ff061f007fc186c01ff0617007fc107401ff0053007fc002401ff0001007fc00b401ff08cf007fc213401ff00cd007fc0bc401ff06e1007fc184c01ff060f007fc394c01ff0d83007fc350c01ff0425007fc4b0401ff0623007fc4b1401ff05a7007fc16cc01ff0129007fc07ac01ff0635007fc18dc01ff0925007fc481401ff015d007fc1cdc01ff03a1007fc1e2c01ff0421007fc0f4c01ff00ff0254407ae109a01eb820e807ae0abe01eb80c4807ae054201eb810782222019b08cf0066c2344019b0d490564400b60b0e) (ReplayFast.packedGroup 2 0xf5c187c03d7061b00f5c185c03d7041d00f5c014c03d7000900f5c000403d7002d00f5c233c03d7084d00f5c033403d702f100f5c161c03d708ef00f5c350c03d706e100f5c4b0403d7062300f5c4b1403d705b900f5c11bc03d7063500f5c10f403d7063700f5c12e403d7))))
def a14 : List (Nat × Nat) := [(0,0x1ab838a0f306081f409e02c), (22,0x1ab838a0fc07c03cc1d00c1054813c05e02d), (58,0x9703cc0dc06402780f807602f014804401c004), (77,0x6ae0e284401f80f306082b809e029), (96,0xd5c1c507e03cc1e20c105702a009e03b), (99,0xbf02000fe07d03d01b80c805e02a00dc044012), (102,0xc680f306082a406c02e), (127,0x1ab838a1780b005381e60f106082a40fa06e033813c09200e), (157,0x7141f00f305702a00f004f01d80dc05e011), (245,0xe5a6ae0e285f81e60f1064030417c0a903e81e00dc04f), (362,0x31a07141e60c105702a007e03b), (363,0x2220f303701900bc04f01f00ec05e02900f804401c004)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8783098021e00120087846e8021e09de008786548021e00a6008783708021e0c1e008787298021e267a008784a38021e27da008780438025600fe0095804880256273e00958480825b2010f061f0043c186c010f00530043c1b84010f06170043c184c010f060f0043c394c010f0ca90043c251c010f13ed0043c004c010f08d30043c0004010f00090043c2374010f04ef0043c360c010f133d0043c496c010f0087004ac2334012b096d004ac0064012b0901004ac1f5c012b00950061c08e4018703d70061c001c018707170061c1c7c018701f30061c0dfc2729008780298021e0dc20087830f8021e0c360087830b8021e0c26008783078021e1ca6008786548021e128e008789f68021e0042008783618021e0002008780048021e11ba008782778021e084a0087899e8021e258a0087892d8021e0b4e008782d98021e07fe008789cf8021e0016008786db8021e0b46008780fc8021e120e008789ca8021e126a008781ed8021e002a0087815f8021e256e008783998021e07a6008781bd8021e0b3206948016c187c005b061b0016c185c005b06130016c0024005b08dd0016c0004005b06e10016c183c005b0e530016c4cf4005b125b0016c00b4010f0a2309d4400b607f2002d8000800b60c3e002d830d800b60c2e002d8309800b60012002d846e800b609de002d8295800b60dc2002d8307800b61ca6002d86c1800b61952002d84ec800b600a6002d899e800b6258a002d803f800b60122002d8480800b612da002d89cf800b60016002d831a800b627da002d825c800b6005a008784688021e253a008783ed8021e2626008781f88021e0c12008781f18021e0256087a8016c002c005b04ef0016c4cf4005b05b90016c16dc005b091d0016c2254005b06450016c01e4005b063b0016c1c84005b008700d340026000200098295800260012002d8370800b60c3e002d830d800b60c2e002d8309800b60c1e002d8729800b61b06002d8654800b60b4e002d8808800b61a86002d8029800b6083a002d8962800b60b0e002d80168030e119e00c381788030e019a00c383a88030e02c600c380f58030e080200c382ea8030e01fe00c384b68030e034600c3820a8030e00a200c380648030e1c9200c380fd8030e018600f58305803d60a0e00f58369803d60c6600f5885a807d20193061f0064c186c019306170064c184c0193060f0064c014c019306e10064c394c01930d830064c058c019300090064c0004019305870064c10740193002d0064c233c019302f10064c0334019301eb0064c1754019301a30064c0244019304010064c25b40193052b0064c27640193133d0064c16e4019305b70064c1514019305470064c11bc019308690064c1914019301dd0064c18f40193084d01334030e00a200c389628030e03f600c3806180326216a00c9886681bfa018706170061c184c0187060f0061c39240187060b0061c0324018700370061c0bc4018705870061c1b84018712c50061c496c018705df0061c218c018703f10061c0b4c018710b30061c0f64018702e30061c234c018704f10061c07d40187071f0061c1e24018711110061c1ee4018700c3007ac2c3401eb0833007ac15fc01eb00f50107c137c041f10e101a4407d610c601f58962807d605e201f582ef807d605a601f58859807d60aea01f583a2807d607b201f581fa807d607e201f58048807d6009201f58370807d60c2e01f58309807d60c1e01f58729807d6267a01f5892d807d603ea020f834b8083e1292020f83998083e2172020f826d8290a03f7061700fdc184c03f7060f00fdc0c9c03f7031b00fdc00cc11a501f581ec807d607ca01f58048807d6009201f58178807d60dc201f5830b807d60c2601f58307807d61ca601f5899e807d624b601f58431807d60e8a01f581fa807d60aea01f58171807d60d2e01f58469807d60e6601f5800a807d6148601f585df807d609b601f5801d807d626b201f58361807d621be01f58095807d60f0601f581f1821ea03d7052b00f5c32a403d7042500f5c187c03d7061b00f5c185c03d7061300f5c183c03d7133d00f5c4b1403d7125b00f5c169c03d705b300f5c168c03d708e100f5c078403d70f3d00f5c00dc03d7009100f5c240403d7086900f5c0fbc03d704f700f5c140403d7086b00f5c1ee403d710b300f5c0f5c03d7028500f5c0f6403d7071f00f5c44440fbd0163830f8058e0c360163830b8058e083a016380298058e0012016380008058e005a016380668058e119e016386548058e1a86016383708058e0c26016383078058e1ca6016380108058e128e016383618058e27da016380098058e11a6016380fd8058e03b6016384268058e0bea0163895b8058e0c660163813880a7a01ff0401007fc25b401ff05d5007fc187c01ff061b007fc185c01ff041d007fc014c01ff0009007fc000401ff002d007fc033401ff08cf007fc1b8401ff0613007fc183c01ff0e53007fc360c01ff01a3007fc07c401ff0217007fc08d401ff00ff00b1c058c03d7018900f5c2ad403d701eb00fac108403eb124900fac09c403eb063300fac1f44096101eb830f807ae0c3601eb8009807ae11a601eb82af807ae07ee01eb8477807ae267a01eb86c0807ae142201eb8444807ae041e071c80b1c000402c703f700b1c014c02c705ab00b1c169c02c705ad00b1c23a402c7095b00b1c4cf402c704ad00b1c07d41b0100ff830f803fe0c3600ff830b803fe0c2600ff8307803fe00a600ff8370803fe1ca600ff86c1803fe0baa00ff8000803fe034600ff810b803fe036a00ff80b1803fe048a00ff8028803fe080200ff84b6803fe083a00ff8004803fe005a00ff8066803fe119e00ff8178803fe195200ff82d3803fe202200ff84ec803fe1a8600ff82db803fe109a00ff807f807ae0c8a01eb8133807ae08de01eb80f5809a60636026980198234a04cf02350133c085c04cf041d0133c16e404cf00130133c157c04cf02a10133c2ad404cf08d30133c284404cf06270133c12e40c75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe30016c06fc005b01090016c10840fa1000980488002600fe0009830f800260c3600098000800260c62000980c28002611a60009820e80026081e000986548002611de00098029800260dc20009830b800260c2600098307800261ca60009899e80026083200098277800260a1e0009850a800261202000985098002612da000989cf8002600160009844680026087a000989f68002607e2000983ad80026014a129c8000c23bc0003061f0000c186c000306170000c184c0003041d0000c4cf4000300010004c0fdc001300090016c2374005b00870016c00b4012b08cf004ac10ac012b009b004ac234c012b0099004ac0b54012b00c1004ac1f241c1d008780008021e0c3e0087830d8021e0c2e) (ReplayFast.packedGroup 2 0x87820e8021e081e0087899e8021e24b6008782838021e037e008780848021e24920087813a8021e04f6008783b9812a2005b061f0016c186c005b00010016c18c4005b01850016c234c005b041d0016c103c005b08db0016c014c005b06170016c4cf4005b125b0016c233c005b00cd0016c141c005b))))
def a15 : List (Nat × Nat) := [(0,0xd5c1c507983040fa04f), (4,0x35707142220f306081f405a029), (22,0x35707142800f306082a40fa02e), (67,0x14007c03cc19e07d02080f8076037), (253,0x6c332e04781e60c105f82bc0a804f01b808801c004)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60f0017c4b04005f06230017c4cf4005f125b0017c1b0c005f10df0017c0c94005f05f50017c059c005f00190017c259c005f08430017c00b4005f06370017c2f7c005f02290017c0fd4005f08b70017c218c005f03e70017c1054005f07810017c102c1079002d8962800b6216a002d8071800b60a0e002d8278800b60ea2002d80c2800b6083a002d8207800b6267a002d820c800b60abe002d814f800b61a56002d8108800b60742002d84c2800b62176002d81fa800b611be002d806d800b601b2002d85a5800b60a820670800cc187c0033061b000cc185c00330613000cc183c003313ed000cc076c0033022906274005e258a001780008005e11b60017885a8005e00a6001783188005e0c3e0017830d8005e030a001784698005e01c6001780438005e083a001782078005e0c2e001783098005e0c1e0017800c8005e0e3e001780168005e0d860017886f8005e064a001782fa8005e02ce0017800b800be27da002f80ed800be04520c4e800bc0fcc002f0053000bc0004002f0631000bc236c002f061f000bc186c002f0185000bc234c002f00e3000bc021c002f0119000bc043c002f0751000bc0024002f0ca9000bc1094002f06e1000bc185c002f0613000bc183c002f0e53000bc16ac002f05b7000bc005c005f08e10017c1754005f002f0018c1ccc006300310024c23f40093038b0024c4a2c009307810024c0a5c00930f390024c179c06c9003182c4800c607e600318370800c6258a0031892d800c60b56003182d3800c61b1e003183d3800c607c20031857e800c60c7200318390800c60ad20031803c800c60efe00318586800c607c607908017c4b14005f11eb0017c15e41b1d001782128005e0846001783708005e1ca60017820e8005e258a001782d38005e0b66001782008005e0b460017800b800be0e66002f88f581da2002f023b000bc043c002f133d000bc496c002f00170017c30ec005f019b0017c1f5c005f07e30017c33ac005f04d504c1400b60c3e002d830d800b60c2e002d8309800b60c1e002d838f800b600a6002d8000800b60c62002d846d800b6030a002d8469800b601c6002d8043800b6037a002d8088800b6021e002d8004800b61952002d8212800b60dc2002d8729800b624b6002d82dc800b60b5a002d8016800be07ae002f8005800be119a002f84b6800be0baa002f80f9800be080a002f81a8800be069a002f81bf800be005e003184c1800c60ece003181ec800c600860031833a800c6006a0031820580d92005f125b0017c4fb4005f13950017c09d41271002d810f800b60236002d808c800b60226002d830f800b60c36002d80c2800b611a6002d8071800b60a0e002d8278800b60ea2002d820e800b6081e002d830b800b60c26002d8307800b6267a002d84af800b61c92002d8305800b6005a002f89f6800be2172002f813a800be1a56002f826d800be0a62002f829a800be1c16002f845b800be0aba135a8016c046c005b061f0016c186c005b08d30016c13c4005b0ca90016c108c005b133d0016c496c005b07670016c1f9c005b07e50016c051c005b0e970016c25b4005b07210016c04b4005b00790016c00c410f100198029800660002001983188006611b60019830f800660c36001980c28006611a60019807180066010e0019808980066022200198086800660a0e00198654800660dc20019830b800660c2600198307800661ca60019899e8006624b6001980038006612b2001984af800661c92001983058006621720019800c800b60d86002d8456800b60086002d83b384e5a0033125b000cc000400330631000cc141c00330053000cc236c0033061f000cc186c00330185000cc234c003300e3000cc021c0033010d000cc1b8400330617000cc184c0033060f000cc394c00330007000cc25640033133d000cc044c0033095f000cc39240033060b000cc42e4003312c5000cc42d40033023b000cc046400330009000cc32a400330d43000cc108c00330325000cc17d400330167000cc0064005b03e30016c00bc005b0f6d0016c4a2c005b0c8b0016c25b4005b01790016c0514005b089903914006602ce0019830f800660c36001980c28006611a600198071800660a0e00198278800660ea20019820e80066081e001982118006625820019831180066267a0019892d80066017e001983e1800660fbe00198280800660a0a00198403800661dc60019809b800660c6e0019850e825b20013061f0004c186c001300010004c18c4001301850004c234c001308db0004c014c0013010b0004c0024003300e300434002600fe0009801b8002602160009830f800260c3600098000800260c62000980c28002611a60009820e80026081e0009846d8002600a600098370800260c2e00098309800260c1e0009872980026267a0009892d800260b82000982de8002611a2000982c080026012a00098004800660212001981fe8006601ca00198073800660622001984fb80066019a001983618006607e2001981f18006605320019846e8006609d2071e8004c187c0013061b0004c185c001306130004c0024003308df000cc01440033010b000cc012400330001000cc18c400330185000cc234c00330ca9000cc350c00330053000cc1b840033060f000cc394c0033125b000cc13e400330107000cc144c0033067b000cc143c00330635000cc4fb400330479000cc493c0033120d000cc24940033002d000cc1ccc003306c3000cc24cc00330871000cc28ac0033003b000cc24440033053b03f64002601ba00098085800260c3e0009830d8002600020009831880026030a0009846980026083a000982078002611b6000982128002600a600098370800260c2e00098309800260c1e0009872980026267a0009892d8002600120019846e80066005a0019807280066010a001980438006611a20019804a800660212001989e3800660cf60019839f800660032009b800a8026e07ce009b84708026e1b660732804ac1074012b1249004ac4c9402cd) (ReplayFast.packedGroup 4 0x318004800c60c3e0031830d800c6000200318318800c6030a00318469800c6083a00318207800c611b600318654800c61a8600318029800c60dc20031830b800c60c2600318307800c61ca6003182d5800c60b4e003182d6800c611d2003184ad800c6267a0031892d800c60ece0031801880116064e0045842680116050e0045894c8011624920045814f8011611be0045825480116095a004580c0801161bd60045875c825b2006312c50018c210c006309670018c187c0063061b0018c185c006306130018c005c006308dd0018c0bc4006300530018c0004006306310018c236c006301850018c234c006300e30018c021c006302570018c08ec0063021f0018c046c006301190018c0454006305070018c13c4006307510018c10740063040f0018c23bc00630d430018c1094006305a70018c16cc006301670018c00c4008b055f0022c0a7c008b0d2b0022c0844008b002d0022c1cdc008b03a10022c0d04008b078d0022c104c008b06c10022c225c26b500318960800c60c460031831a800c60c6e00318492800c604520031856f800c6116e0031802282442005f061f0017c186c005f06170017c184c005f00170017c2374005f12c50017c0004005f08db0017c42d4005f00530017c18c4005f01850017c234c005f00e30017c021c005f023b0017c087c005f011b0017c0464005f01150017c141c005f041d0017c103c005f08ef0017c350c005f))
def a16 : List (Nat × Nat) := [(4,0xd5c1c508883cc18207d), (11,0x35707141e60c105781f406e029), (12,0x1ab8aaa1c50a083f81f00f303e80f0076037), (22,0x17e038a17c0bc04e826c12c079833c1820be05782a410007d03c81900a804101d80dc044012), (23,0x6ae0e283cc1820af03e80dc03c018), (24,0x6ae2aa07141e60c105781f406e01f), (74,0x7c03cc19e0c105b82040fa041)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b808b8026e01c2009b839f80422010f125b0043c368c010f133d0043c1064010f04bd0043c0224010f00430043c3994010f03e30043c14ec010f08650043c215c010f03f10043c199c010f022d0526400c60dc200318729800c6003e00318072800c6267a0031892d800c60e3e0031833d800c60062008780848021e0112008787328021e022e008783f58021e07c6008781f88219200f306e1003cc394c00f3001f003cc039400f3125b003cc1fdc00f30045003cc010c00f30031038f40126000200498318801260c3e0049830d80126030a004984698012601ca004981fc801260006004980298012611b60049830b80126002e0049846880126012a0049820e80126081e004983098012625820049831180126267a0049892d8012602220049806f80126046e004980848012609e60049827d801260a2600498287801260c6e0049846e8012625f2004984fa8012615c6004981fa8012608260c848022c1b84008b0e530022c4cf4008b125b0022c28ac008b0c9d0399400c6003e0031899e800c624b600318288800c60212003189cd84e5a005f00010017c18c4005f061f0017c186c005f01850017c234c005f00e50017c0fe4005f00530017c236c005f06170017c005c005f08d10017c0254005f05810017c1074005f040f0017c1b84005f06130017c183c005f0e530017c4cf4005f12c50017c496c005f05c10017c16f4005f06c30017c430c005f0a450017c0c84005f0ab70017c42cc005f09f70017c1c7c005f067b0017c0f8c005f01090017c043c005f010d0017c0454005f002f0018c1ccc006310e10018c0064006305990018c0a8c0063038b0018c00c4008b04010022c1b8c008b07090022c0f6c008b02890022c237c008b0ccd0022c07840f2900318470800c612da00318145800c6251a003181f081efa005f0ac30017c137c005f083304b6400660d86001983998006621c20019815183e0a000700530001c0004000706310001c236c0007061f0001c186c000706170001c005c000708d10001c0254000705810001c0614000708d30001c10740007040f0001c1b84000706130001c183c00070e530001c4cf4000712c50001c496c000705c10001c16f4000705a70001c16cc000703230001c4304000703110001c4dbc000709f70001c0d14000703f10001c42cc000703e30001c000c00330513000cc0064005f00e50017c0424005f010f0017c0444005f01170017c08ec005f002f0018c1b0c006310c30018c0e4c006309e10018c3e0c0063071f0018c0a8c00630c350399400be267a002f892d800be003e002f850f800be102e002f8205800be082a06e4800cc000400330631000cc000c00330513000cc4b140033061f000cc186c00330617000cc005c003308d1000cc160400330323000cc4dbc003310b3000cc236c003305b3000cc169c003310c1000cc0d0c00330053000cc025400330185000cc234c0033041d000cc103c00330613000cc183c0033133d000cc496c003308cf000cc0334003310b5000cc17d4003303a7000cc2374003306c3000cc1cac003300e7000cc0b8400330109000cc314411bd000389628000e0c3e0003830d8000e0c2e0003800b8000e11a2000382c08000e0646000389b78000e2166000381ec8000e00020003846d8000e0b66000382d38000e2182000381e08000e264a000380048000e0c62000386548000e00a6000383708000e0c26000383078000e1ca6000382d58000e0b5a000384748000e12b60003892d8000e0c6a000389f68000e095a000382548000e0972000383048000e00060019846780066019a001982fa8006611ba00198361800661306001983b3817b20007061f0001c186c000701850001c234c00070ca90001c27640007133d0001c496c000705b90001c16dc000700e50001c24cc000706990001c28e400070beb0001c000c12d90017830f8005e0c36001780008005e0c62001780c28005e11a60017846d8005e1952001784778005e13b2001786a18005e00a6001783708005e0c2e001783098005e0c1e001787298005e267a001782dc8005e0b6e001783a88005e09e2001782838005e01c6001780438005e022e0017808c8005e02360017810f8005e04760017800b80066119e0019847f800660032002f8016800be0c6a002f89f6800be0972002f8499800be0c76002f8322800be18fe0a4e8016c038c005b05070016c13c4005b07510016c0614005b05ab0016c169c005b05ad0016c23a4005b04190016c157c005b02750016c0a7c005b0d2b0016c0844005b07730016c3d04005b135b0016c2b6c0c990019808d800660c3e0019830d80066030a001984698006611fe0019812b8006604760019810f80066023200198071800660a0e00198278800660ea20019820e80066081e001984778006613b2001986a1800660846001989628006624b60019820c8006602ce0019800c800b612ce002d8421800b6005a002f82af800be053e002f8695800be0422002f820b800be0cda002f8338800be045a002f8360800be1a26002f804f81a3a005b12c10016c188c005b05b90016c16dc005b06350016c18dc005b04b90016c28d4005b063b03224005e00a6001780008005e0c620017846d8005e0c3e0017830d8005e030a001784698005e01c6001780438005e04760017810f8005e02360017808c8005e022a001783a88005e083a001782078005e1952001784778005e1a860017830b8005e0c26001783078005e2582001783118005e267a001789628005e24b60017885a8005e002e002d846e800b605e2002d8022800b612ce002d8421800b60062002d8361800b6005e002d8192800b60bea002d81f2800b602ce002d8016801260c6e004985ef801260452004981fa80126116e004983ce8012609ae004981f88012622220b0c8022c014c008b00010022c18c4008b08db0022c187c008b061b0022c0614008b08d30022c038c008b00870022c1074008b040f0022c350c008b13ed0022c0064008b02750022c2134053d) (ReplayFast.packedGroup 3 0x1f892d8007e0b82001f82de8007e0b6e001f82d38007e0b66001f81fc8007e01ca001f80178007e003e00318024800c61b460031803c800c60062004f81f28013e010e004f801d8013e0fda004f81f18013e009e009b84328026e13ee009b81fa8026e09d6009b84c88026e0676009b819e8026e067e009b87248026e0c16009b885c8026e0e42009b81ea8026e1096009b868f8026e263205a2801dc4b14007705a7001dc16cc007703e7001dc00ec01370733004dc166401370603004dc1a5c0137071b004dc3cbc01370db3004dc0a6c013705a3004dc1b8c013710b3004dc476c0137028904224013e01ca004f80c28013e267a004f892d8013e07c6004f80278026e10ca009b81f88026e0fd6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9846880026012a000982c0800260012001f80c28007e11a6001f820e8007e081e001f86548007e1a86001f82128007e0dc2001f83098007e0c1e001f87298007e258a) (ReplayFast.packedGroup 0 0x98029800260002000983188002611b60009830f800260c360009830b80026002e))))
def a17 : List (Nat × Nat) := [(1,0xd5c1c507f83cc18207d), (4,0xd5c1c507983040fa02f), (11,0xd5c1c507983040fa037), (12,0x5d007983781820b7047022c03c01c), (22,0x7142f817809b03fc1e60cf03e81e40d406402a0104076037), (29,0xba00fc07983141820b704c80ec03e01b), (34,0x174023c110079830413205e01f00ec03e00e), (60,0x5d00e284782200f306082000bc04101e00ec05e01f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2381fe8008e13ba0023826084992001300010004c12d40013041f0004c003c0013062f0004c18c4001313010004c1b8400130e530004c16f4001305bb0004c05b40013004f0004c17fc0013042103e54001e00020007825a8001e083e000780078001e0c5e000783188001e0c1e000783618001e2602000783708001e1ca6000780108001e0d6e000784928001e00060007831a8001e0ea2000782c08001e2696000782128001e267a0007892d8001e0b82000782de8001e002e000780188001e0e3e000781888001e0d9a0007800f8001e07e2000788eb8001e0072000784678001e019a000781618001e11ba000783998001e13060007843b8001e036a07e68001c00040007000f0001c18bc000707510001c1b840007060f0001c394c0007134b0001c18c4000704230001c1adc000709250001c12d40007133d0001c496c000700030003c189c000f02630003c0024000f06c30003c0084000f13010003c013c000f00170003c0124000f071f0003c4794000f00070011c007c004709830011c1304004700230029c237400a707210029c0f8c00a700cd0029c130c00a7010505f24013e0dc2004f87298013e0002004f80078013e0c5e004f83188013e0042004f89a58013e0c66004f82118013e24b6004f83888013e029e004f869b8013e11a6004f82908013e0452004f834f8013e01fa004f81258013e048a004f81308013e0ff2004f841b8013e2732004f80228013e105e004f893081c7a009300010024c12d40093060f0024c000c0093000f0024c18bc009306310024c0024009306c30024c4c04009306e10024c394c009300210024c1adc009309250024c189c009307510024c16040093134b0024c4cf4009312c50024c496c009305c10024c16f4009300170024c1c7c0093001f0024c008c009303e30024c0a6c009310b30024c00c4009303110024c0fc4009300490027c0414009f01ef05f2401260dc200498307801261ca60049831980126084a004989628012624b60049846780126019a004980c4801260586004984c28012611ba004983998012605c2004984c180126174608de801cc4cf40073125b001cc041417c900318010800c624b6003181fe800c61a920031848f800c603de13688011c1b8400470e530011c0084004700010011c003c0047062f0011c1d44004705810011c4d2c004704230011c4cf40047125b0011c1704004705bd0011c4c4c004708650011c27dc004708cf0011c0fc4004703fd0011c07bc00470a6d0011c2f94004709dd0011c082c004709490011c260c004704c107484007e0dc2001f87298007e0d86001f80108007e0c5e001f83a88007e0b02001f82128007e258a001f892d8007e0b5a001f82d38007e0b66001f825e8007e0976001f81ec8007e0c12001f83398007e0fb6001f89b78007e0536001f87978007e119e001f81fe8007e0e66001f80f78007e0072001f89b4820da002f0021000bc1d44002f0581000bc108c002f133d000bc496c002f03e5000bc1a04002f03fd000bc3524002f01ef000bc4da4002f07f9000bc20dc002f03e3000bc2194002f03f1000bc2774002f0817000bc25c4002f0099000bc133c128900098000800260d6e00098492800260006000983138002604c600098007800260c5e000983a8800260b0200098370800261ca6000989a5800260c62000989628002624b6000982e0800260b7a0009819080026241a000989b78002613ee0009838f800262166000981f18002607b2000984b880026000e0009851b8002623ae000989148002602e20009870180026036e09ea8003c1adc000f09250003c189c000f02630003c108c000f041d0003c4cf4000f12c50003c496c000f05ad0003c16ac000f05a70003c4464000f11e50003c05cc000f0a510003c07c4000f0c730003c25d4000f0af70003c070c13bd000380008000e001e000383178000e0ea2000382c08000e0dc2000387298000e2696000383188000e0c660003899e8000e258a0003892d8000e0b82000382de8000e0b5a000382d58000e0b4e000382d98000e264a000381918000e21820003888c8000e26de000384fb8000e13b6000382108000e0782000380b98000e2166000381f18000e07b2000380018001e0d86000782fa8001e0726000784f08001e119e0007800c8001e0e3e000780118001e09be000784b88001e0a32099e8001c475c000701730001c18bc000706b70001c1c44000700210001c0694000700030003c234c000f0d2f0003c34fc000f12a90003c37342681000388eb8000e0abe0003892d8000e143e000385ca8000e0376046a8000c10740003061f0000c186c000306170000c184c000300530000c00040007062b0001c18bc000708a90001c32bc000705810001c004c000705e90001c4d54000707010001c21041fc900018029800060dc20001830f800060c360001830b800060c2600018307800061ca60001820e800060b56000182d3800060b5a000184748000612b60001899e80006258a0001892d80006084a00018654800060002000383188000e11b6000382078000e030a000384698000e002e000384688000e012a000380018001e0012000784678001e019a0007894e8001e1a920007885a8001e0fb6000789898001e11ba000781f88001e2166000781f18001e0a1e0007800f8001e0d860007855b8001e0e3e000780178001e0212000780748001e0966000780ed8001e000e00318040800c601260031871f800c624e600318550800c611be0031817082612000f01db0003c1b84000f0e530003c001c006306c30018c0f640063133d0018c496c006301990018c380c006304df0018c12ac0063038b000c400be267a002f892d800be021a002f8089813a2003f0581000fc0614003f041d000fc103c003f06e1000fc394c003f133d000fc496c003f03eb000fc039c003f0681000fc0424003f003b000fc0444003f011b000fc1fb4003f0f15000fc1d9c003f0e49000fc076c003f060b000fc08a4003f10b9000fc137401ad) (ReplayFast.packedGroup 3 0x41f0003c0004000f06b70003c2494000f00030003c18d4000f05810003c1b84000f060f0003c394c000f134b0003c003c000f062f0003c18c4000f04250003c108c000f04b50003c1b0c000f13010003c0024000f00170003c1c7c000f00070011c4794004706e90011c255c0047011f02ff4001e00020007835b8001e124a000780018001e0c6a000783078001e001e000783178001e0c62000789a58001e0dc2000787298001e0d860007825a8001e083e000789808001e0b02000780048001e002e0007838f8001e0d9a000788eb8001e0042000783a88001e08460007899e8001e258a0007892d8001e0b82000782de8001e000e002381f18008e2626002384328008e13ee002384678008e07e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf0003c18bc000f07510003c1604000f06e10003c183c000f0e530003c4d2c000f06310003c108c000f133d0003c4b14000f125b0003c16b4000f05ab0003c169c000f041f0003c001c001303210004c48340013136f0004c1c7c001310b30004c0f64001309710004c0024002f1119000bc4794002f0173000bc012c14a10009851b82b1a000f) (ReplayFast.packedGroup 0 0x3c0004000f06b70003c2494000f00030003c18d4000f))))
def a18 : List (Nat × Nat) := [(0,0x35703cc18207d), (1,0x31a17e01e60c105b81f40f2040), (3,0x31a17e01e60c105b81fc0fa040), (15,0x6342e815501e60c105d02dc13c09903f814009e00b), (23,0x5041e6029013006402c011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3182d9800c6258a003182d3800c60c6200318001800c6002e0031800a800c60e6e0031835b800c6124a0031831a800c624b60031820c800c6082600318018800e61e82003980e9800e60aaa0039846f800e60602003986d8800e60d8a00398313800e623ae00398914800e610260039810a8207a006304130018c1044006301b50018c0914006300010018c003c0063062f0018c18cc006304250018c16cc006312c50018c169c006306310018c000c006300170018c0054006307370018c1adc006309250018c18d40063125b0018c071c0063054f0018c2374006303070018c36c4006306c50018c189c006311d70018c48a4006305d10018c08cc103d00158000800560d6e00158492800560c6a00158370800560c1e0015872980056001e001583178005608460015820e80056267a001582d6800560b56001582d3800562232001580b98005604e20015800a800c603e20031863a800c62552003183f7800c615ee003180e18277a002b06e1000ac183c002b0e53000ac16b4002b05a7000ac0004002b05ab000ac4464002b0173000ac1adc002b0925000ac18d4002b134b000ac003c002b062f000ac108c002b041d000ac4cf4002b12c5000ac496c002b0b2b000ac2514002b0a51000ac0f6c002b03d7000ac008c002b05ff000ac1754002b06f5000ac00c4002b08dd000ac1dac002b08df000ac005400730a07001cc1ccc00730e57001cc1c7c007311db0371400c6267a0031892d800c602e600318317800c6084600318595800c6125200318962800c614a2003184a2800c604e2003182af800c60e220031828b800c6039a003186e1800c61ed6003184a0800c61306003180fc800c6040200318111800c6047e00318469800c6092600318267800c609a200318400800c608f600318290800c609e20031806d800c6016e089a8011c1b840047060f0011c394c0047133d0011c496c004705b70011c16cc004703ff0011c288c00470b470011c1df4004708dd0011c158411bd001783708005e0c1e001787298005e0002001789a58005e001e001783178005e0c62001783198005e084a001782118005e0d6e0017899e8005e24b6001782d68005e0b56001782d38005e002e0023836b8008e077a002382ff8008e0fa2002380b68008e023e002380908008e128e00238011800c6223200318954800c600960031816f800c6168e08de8011c00040047000f0011c18bc004704250011c108c004700170011c1b5c004705ff0011c0474004706310011c183c004706330011c0ef4004707710011c0ca4004706c30011c4b5c004706e10011c394c0047134b0011c0484004709470011c213c004704050011c4cf40047125b0011c2144004707730011c2374004711d70011c288c004701b507c44005e0b16001780018005e0dc2001783078005e1ca6001780008005e2696001780078005e0c5e001783188005e0c66001782128005e08460017899e8005e258a0017892d8005e0b7a001782dd8005e002e0023820b8008e079e002384288008e22f2002384298008e0e4a0023846e8008e080a002382ff8008e0822002380b68008e023a0023808f8008e0242002380058008e00820023809882942002f0001000bc1adc002f0925000bc189c002f06e1000bc394c002f134b000bc003c002f062f000bc108c002f133d000bc496c002f05ad000bc16ac002f05a7000bc4464002f11e5000bc05cc002f0265000bc012c002f0b2b000bc2514002f0929000bc4e14002f0617000bc234c002f08d1000bc1484002f0229000bc31bc002f0007000bc475c002f1229000bc4c5c002f0b3f000bc4c44002f0607000bc35ec002f0bbb000bc14bc002f025d000bc0984002f04cf000bc011c002f05cf000bc0494002f0829040a4001e0b16000783708001e1ca60007899e8001e24b6000783668001e26ee0007838f8001e185e05fe8001c1b840007060f0001c394c000700010001c4d2c0007000f0001c18bc000706310001c1adc000709250001c1c44000706210001c1874000705ad0001c16ac000705a70001c000c000f06170003c193c000f0d2f0003c34dc000f05210003c251c000f0007000bc189c002f0009000bc18d4002f00170011c44640047026509c24005e00020017835b8005e124a001783078005e00060017830b8005e0e22001783108005e0c3a001780078005e0c9e001780048005e0c6a001782908005e000e001783178005e1a7e001783188005e0dc2001787298005e1a6e001786738005e1a5e001782c08005e2696001783198005e267a0017892d8005e0b7a001782dd8005e082e001781e78005e10a2001788bc8005e10a6001783928005e00820017846e8005e080a001782ff8005e08220017809883daa001306e10004c394c001300010004c003c0013062f0004c18c4001307110004c34fc001306b70004c2494001305210004c001c001306270004c1ba400130d370004c34bc0013134b0004c339c001306c70004c3734001309470004c160400130a8b0004c4ae40013041d0004c4cf40013125b0004c16b4001305ab0004c1064001305a70004c098c001313830004c4464001313310004c28dc001306c30004c03f40013069f0004c2de40013024b0004c0914001302590004c25bc001307f90004c20dc0013090b0004c24ac0013004d0004c010c0cd5000783888001e0002000780078001e0c5e0007869f8001e1a5e000783a88001e0b02000783708001e1ca6000789a58001e0c62000783198001e0d6e000784928001e267a000789628001e24b6000782e08001e0b7a000782d68001e0b56000782d38001e0b66000789928001e0646000788608001e2232000781888001e061e000782108001e077a000781e08001e2552000782b78001e0c6a000788eb8001e2682000783048001e0abe000780f88001e162a00078495825ba000700010001c003c0007062f0001c18cc000706b70001c2494000705a70001c16cc000700030003c18d4000f00070004c189c001303bd0004c0c8c2181) (ReplayFast.packedGroup 3 0x1184e1800460e3e00118142800461526001183dc800460f760011846f8004605ea001181f780046108e0011829580046100a001180088011e07aa0047850481c82008303070020c161c008305b90020c16dc008305b30020c0f4c008306c50020c1e2c008307750020c0e84190d0039811a800e6048a00398317800e60c6200398319800e60d6e00398492800e60e220039844b800e611a600398247800e619ce0039801c8010623ae004183b9801060c4e0041836380106044a004181068207a00730235001cc085c007305ad001cc16ac007305a7001cc17f40073064b001cc235c0073022b001cc063c0f5d00318208800c6036a00318122800c6000200318007800c60c5e00318319800c6084a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1182d3800460c620011800180046002e0011800a800460e6e0011835b80046124a0011831a800460abe00118370800460c1e001187298004626960011821180046083a0011899e800460b72001182db8004600620011801c800461832001180e380046038a001182a78004611ba001182ff800460b0e00118183800460baa001180208004623ae) (ReplayFast.packedGroup 1 0x11820880046042e0011804880046000200118007800460c5e0011831980046084a001182d980046258a))))
def a19 : List (Nat × Nat) := [(1,0xbf00f306082dc0fa040), (3,0x2e804401f20f307083040e200e), (4,0x65d2e803cc1820b703e81e408003b), (8,0x17e02220f306082000fa06e03481900a0040), (10,0x2fc03e01e60f006082d80fa04f), (11,0xbf00f907983040fa040), (17,0x17e0aa811007c03cc1e00c1044013c09200e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1785ad8005e1446001789f28005e139e001780ab8005e064a0017817b8005e1932001784578005e057206468005c0004001712b90005c42e40017000f0005c18bc001706310005c1c44001700030005c184c001706170005c34dc001706210005c1874001706190005c1854001706110005c1adc00170a8b0005c391c001709250005c4cf40017125b0005c16f4001705bb0005c00dc0017007f0005c06d4001700470005c18d40017058b0005c0f3c001708510005c45e4001700170005c214c001707250005c4fcc001704050005c475c001705ff0005c10440017000b0024c1424009308070024c1b34009305010024c1f840c8d004783888011e0002004780078011e0c5e004780018011e0c260047830b8011e1a7e004783108011e0c3a004783278011e0c62004783198011e0d6e004784928011e0072004783138011e0dd21224800ac0004002b000f000ac18bc002b0631000ac1c44002b0003000ac184c002b0617000ac34dc002b0621000ac1874002b0619000ac1964002b0d3f000ac193c002b0633000ac1adc002b0925000ac0054008f00dd0023c04f4008f01b50023c011c009306350024c00e4009306270024c1ba42449004780008011e001e004783178011e0c62004783888011e0006004783098011e0c2e0047869b8011e0c420047830e8011e0c9e004782788011e0a42004786978011e0c660047835b8011e124a004782de8011e0b76004782c58011e079e004788bc8011e10a6004783928011e080a004782ff8011e08220047800b8011e23ae004783b98011e0c4e004781148011e01ee0047897c8011e116e0047826b801060e42004184a48010602560822800bc0f3c002f0853000bc17fc002f058b000bc16ec002f05bd000bc45e4002f0405000bc0004002f000f000bc18bc002f0711000bc000c002f0613000bc185c002f0ce7000bc18c4002f0633000bc496c002f015f000bc3e24002f040b03ea40056000200158007800560c5e00158318800560e2200158001800560c260015830b800561a5e001584a3800561a6e00158211800560d6e00158492800560c420015830e800560c320015830a80056267a0015892d800561ed6001589d580056128a00158008800560c6a001582c580056079e001584288005610a600158329800561196001582ff800562392001584988005612e610e28008c1c44002306210008c1874002306190008c000c002306590008c00040023000f0008c18bc002306130008c185c00230ce70008c34bc0023064f0008c18c4002306330008c1adc002309250008c2a2c002312b90008c496c002304190008c157c002300310008c011c002306270008c1f54002307730008c102c002311d70008c2e541b8d000380008000e001e000383178000e0c62000383198000e08460003835b8000e124a000385458000e2572000383708000e267a000389628000e24b60003820c8000e0c1e000389a58000e1ca60003800180046002e0011831a80046002a00118018800460022004185958010627320041802080126128a004985288012607b6004981eb801260092004f830b8013e11a6004f84688013e008e004f83138013e109a004f89958013e2646004f83ea8013e0072004f84678013e0d86004f81fe8013e0816004f80dd8013e1e12004f802281c7a009306e10024c183c00930e530024c10940093133d0024c4b140093125b0024c1c44009305a70024c16cc00930f6b0024c4eac009308dd0024c237c009305870024c3bc4009307cf02d14011e0452004782908011e0abe004783178011e0846004782788011e0a1a004781068011e01ee004783028011e1866004785208011e04a60047812a8011e04be0047829b8011e122e004781088011e11660047874b819aa008306e10020c183c00830e530020c4cf4008300010020c003c0083062f0020c18c40083125b0020c4d2c008304230020c004400830b2b0020c4e64008306330020c1adc008309250020c005c008306350020c000c008300150020c00c4008304250020c16cc008312c50020c169c008307370020c157c008307110020c05c40083014f0020c053400830d370020c475c008306170020c234c008307730020c0f4c008308d10020c189c00830b990020c181c008300f70020c104c0083054b0020c0944008313610020c4844119d0011800080046001e00118317800460c660011835b80046124a0011800b800460c6a001183188004600060011800a80046006200118370800460c1e00118729800460e2200118122800460022004180b880106029e004180a6801061a6e004188eb801060c2e00418469801060ee600418468801060c0e06268008c08d4002301b50008c00040023000f0008c18bc002306330008c1adc002309250008c005c002306350008c18c4002300030008c0054002300310008c108c002307110008c00e4002306270008c004400830d3f0020c215411a500118000800460d6e0011849280046001e00118317800460c660011800b800460c6a001183188004600060011800a80046036a0011801c800460c4e0011811a80046042e0011812280046006200118212800460b6600118962800460b4e0011839b800460abe00118388800460832001182db8004600220041837480106141e0041846880106091e0041830b80106143a004181148010615c600418673801061a42004184b7801060826004183638010601f6004181ff80106103e00418244801060412004181d08010605ee004187a0801060f3200418508801060ef2004180c98237a00730001001cc00c40073125b001cc1f5400730773001cc102c007311d7001cc204c007305d1001cc063c255d0031835b800c6124a00318139800c604c6003188eb800c60ee606268008c08d4002300010008c003c0023062f0008c18c4002300030008c005c002300150008c1adc002309250008c18d4002304190008c0044006306e90018c1534006312630018c189c00630f410018c2134006305530018c225c0735) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa8b000ac391c002b060d000ac003c002b0003000ac184c002b064f000ac1964002b04f1000ac18bc002b0633000ac1094002b05b3000ac4b14002b05a7000ac1cdc002b0521000ac185c002b0d3f000ac34bc002b0631000ac4cf4002b125b000ac1064002b0439000ac08a4002b06e9000ac03dc002b12cb000ac10d4002b06cd000ac10a4002b0c99000ac054c002b0157000ac04ac002b0129000ac1c84002b0f41000ac0234002b0d7d000ac22c4002b0657000ac221c002b0413090840046001600118388800460c420011830e800460c3200118001800460cb20011800080046001e00118317800460c260011830b800461a7e00118673800460c9e00118318800460c660011835b80046124a00118370800460c6a0011801880046008e0011811080046047a0011896480046086a001183b98004608720011837484892001707110005c18840017061d0005c1864001700030005c1964001700010005c003c0017062f0005c184c001706170005c34bc0017064f0005c18c4001706330005c1854001706110005c1adc00170a8b0005c391c001709250005c4ae40017133d0005c496c00170d370005c0054001710b90005c002c002300170008c18d400230011001bc1f8c006f0021001bc273c006f015b001bc4f94006f05f5001bc35840c4d0017899e8005e24b6001782de8005e0b76001782c58005e079e001784288005e22f2001784298005e0e4a001789f98005e080a001782ff8005e0822) (ReplayFast.packedGroup 2 0x2b0011000ac162c002b03cf000ac1c94002b0411000ac214c002b05ff000ac16ec002b05bd000ac45e4002b0405000ac002c002b06e1000ac2144002b042f000ac0004002b12b9000ac1c44002b0621000ac1874002b0619000ac1854002b0611000ac1adc002b))))
def a20 : List (Nat × Nat) := [(1,0x5f807983040fa040), (5,0x3cc1e20c105b01f4080011), (8,0x7c03cc1e20c105b01f40a0040), (10,0x7f03cc1e20c105b01f40a0040), (24,0x1abc1e60f106782040fa079), (28,0x16007f83cc1e20cf06081f40f2050), (32,0xaa814803401600a004f0248044014004)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf0004c18bc001300030004c184c001306170004c1c44001306b70004c2494001306330004c002c001313250004c189c001306210004c18740013064f0004c34fc001306310004c1ba400130ce70004c1b1c001305810004c001400130d370004c4b2c001311d70004c480c001304010004c25bc00130a370004c1d4400130d2f0004c18640013125b0004c0024002308510008c1b34002306810008c0c7c002306570008c0044002b0051000ac0b5c002b0837000ac247c002b13f3000ac498408850011899e8004624b60011851180046126204428004c00040013000f0004c18bc001300030004c184c001306170004c1c44001306b70004c2494001306330004c002c001313250004c189c001306210004c18740013064f0004c34fc001306310004c1ba400130ce70004c1b1c001305810004c001400130d370004c4b2c001311d70004c480c001304010004c25bc001305d50004c1094001306190004c1854001306110004c2a2c00130e470004c4ae40013041d0004c4cf40013125b0004c18d4001311d50004c373c001300090008c092c002302450008c1954002309310008c4eac00230de9085c400360002000d8007800360c5e000d8001800360c26000d830b800360e22000d835b80036124a000d8319800360016000d8992800360c4e000d8310800360c3a000d8327800361a7e000d8318800360dd2000d8673800360d8e000d82c080036000a000d869b800362596000d88eb800362406000d82008003612de000d821180036083a000d899e8003624b6000d8202800360272000d8365800360fce000d812284752000b07110002c0004000b000f0002c18bc000b00030002c184c000b06170002c34fc000b06310002c1adc000b09250002c18cc000b000b0002c4c94000b06270002c1ba4000b0ce70002c1b1c000b05810002c34bc000b06210002c1874000b064f0002c1b84000b06190002c1854000b06110002c0054000b000d0002c4b2c000b04350002c28dc000b12030002c10b4000b04010002c1bb4000b096f0002c1b84000b00030002c184c000b06170002c0004000b000f0002c18bc000b06310002c18cc000b000b0002c4c94000b05810002c0054000b000d0002c4b2c000b04350002c005c000b04290002c0014002304050008c063400230f85021b40036002e000d8000800360d6e000d849280036001e000d8317800360c66000d800580036264a000d8313800360ea2000d82c0800360e22000d8310800360c3a000d8001800360c26000d8327800360a42000d830b800360c62000d820e800360dc2000d82e0800360b7a000d81fe8003623be000d818780036146e000d81f184c2a000b06e10002c005c000b04290002c0054000b00010002c4ae4000b07110002c1884000b061d0002c1864000b06150002c1844000b06b70002c2a2c000b0e470002c1834000b000f0002c18bc000b00030002c184c000b06170002c34fc000b06310002c2494000b06330002c002c000b13250002c189c000b06e90002c339c000b06c70002c1d44000b05810002c34bc000b064f0002c1074000b12cb0002c10d4000b0a370002c10b4000b06810002c0044000b031f0002c0034000b00050015c195c0057042f0015c1c84005708510015c0224005700f908ea4005e002a001780008005e0d6e001784928005e001e001783178005e0c66001780058005e264a001783138005e0b020017820b8005e0e22001783108005e0c3a001780018005e0c26001783278005e0c2e001783188005e084a0017820e8005e0dc2001786c98005e085a0017807e8005e25960017821a8005e07a6001781668005e0de2001785bd8472a002b0711000ac0004002b000f000ac18bc002b0003000ac184c002b0617000ac34fc002b0631000ac1adc002b0925000ac18cc002b000b000ac4c94002b0627000ac1ba4002b0ce7000ac1b1c002b0751000ac1604002b0417000ac34bc002b0621000ac1874002b064f000ac1094002b0423000ac1074002b06e1000ac0544002b0ced000ac10d4002b0a37000ac0f4c002b042d000ac03f4002b1203000ac1004002b096f000ac04cc002b0135000ac0044002b02cd000ac2dec002b11cb0378400460dc2001182168004601fa0011895c800460e2200118310800460c3a0011830c800460c2a00118308800460d6e00118545800461c8e00118306800460d8e001182c080046267a0011892d800460852001183408004616d60011818f8004624c200118015800460cae0011853080046011207208005c00040017000f0005c18bc001706330005c1094001705b30005c4b14001705a70005c1cdc001707110005c18840017061d0005c000c001706130005c193c001705210005c185c00170d3f0005c34bc001706310005c108c001706190005c1854001706110005c1adc00170a8b0005c391c001709250005c4ae4001706e10005c4cf4001705bd0005c16ec001706590005c002c00230e530008c183400230011000ac0544002b014f000ac0534002b0ced000ac10d4002b0773000ac0f4c002b0439000ac4894002b0229000ac03dc002b0437000ac47bc002b1203000ac162c002b0851000ac45e4002b06cd000ac17fc002b042f000ac1014002b0429000ac04d4002b0015000bc0e84002f08a7000bc1954002f0ff3000bc3794002f0a13000bc084c26b900158388800560c420015830e800560c320015899e8005624b60015832b8005613260015858984d82002306e10008c0004002312b90008c1c44002306210008c1874002306190008c1854002306110008c1adc00230a8b0008c391c0023000b0008c183400230e530008c000c002306590008c003c0023062f0008c18cc002304250008c16cc002312c50008c169c002307370008c184c002306170008c34bc002306310008c4cf400230011000ac162c002b03cf000ac2144002b0853000ac1c94002b042f000ac168c002b0411000ac1424002b0015000bc2134002f039d000bc195c002f08a7000bc32341969) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd89f28251a001300010004c003c0013062f0004c000c001306130004c185c001307110004c1adc001309250004c18cc0013000b0004c4c94001306270004c18840013061d0004c193c00130d3f0004c18c4001306e90004c339c001306c70004c1604001300050004c34dc001312cb0004c475c001312030004c10040013096f0004c175400130a370004c10940013041d0004c1864001306150004c4cf40013125b0004c0034001300090008c4f94002306c30008c0044002b11d5000ac373c002b0245000ac2d1c0ca900118388800460c420011830e800460c320011830a800460c220011899e8004624b600118428800460d9a001184be8004608b60011854a8004608220d748004c00040013) (ReplayFast.packedGroup 2 0x1b05810006c28dc001b05db0006c0b340d010009800080026001e00098317800260c620009838880026000600098309800260c2e00098002800261a6e0009831980026001600098992800260b0200098697800262596000988eb80026146e00098004800360042))))
def a21 : List (Nat × Nat) := [(2,0x1e60f106081f4080010), (4,0x1e60f106081f408003e), (5,0x1e60f106082d80fa040), (6,0x7983c41c20c105f02dc080036)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a70008c0004002305ab0008c0014002311190008c1adc0023000f0008c18bc002306310008c1c44002300030008c184c002306170008c34fc002312a90008c34f40023058b0008c00240023097d0008c104400230af70008c0804002301fd0008c073c002306cd0008c0f44002306210008c18740023064f0008c18cc002306e10008c1864002309d30008c1dc4002306d50008c195c002303fd0008c1964002308ff0008c4d7400230b350008c01ec002300850008c205c002304310008c008408b9000b82c58002e26ee000b82ff8002e0d9a000b835b8002e124a000b83708002e0e22000b83108002e0c3a000b830c8002e0c2a000b80ac8002e0d8e000b896b8002e000e000b83138002e0caa000b89268002e1a4e042c8004c0004001306b70004c003c0013062f0004c18c4001307110004c000c001306130004c185c00130d3f0004c16b4001305a70004c16ac001300050004c4464001312a90004c34f400130d2f0004c18840013061d0004c193c001306330004c2494001306190004c4cf40013125b0004c475c001302770004c00240017000b0008c18d400230011000ac213c002b06d7000ac0ef4002b058b000ac1014002b05ff000ac1dc4002b0725000ac1f44002b0323000ac0ca4002b0411000ac195c002b0659000ac2bdc002b01fd000ac0804002b0207000ac23fc002b0813000ac1cd4002b135d000ac0564002b13e505274004604ee0011835b800460e220011869f800462552001186738004608460011849280046267a0011892d800460c4e001183a1800461462001182f98004618ce096e8005c09dc001706b70005c1c4400170d3f0005c4aa400170d3d0005c148400170ce70005c4cf40017125b0005c16b4001705ab0005c169c0017055f0005c4d0400170b150005c08fc0017096f0005c2b6c00170cd70005c235c0017019f032540026000600098388800260c420009830e800260c3200098005800260cb2000982c080022001703fd0005c0004001711d70005c003c0017062f0005c18c4001707110005c000c001706130005c185c001705ad0005c169c001705ab0005c0014001711190005c34f4001706210005c18740017064f0005c18cc001706b70005c2494001706190005c496c001700f30005c03dc001706570005c189c001700970005c17d40017067d0005c102c001706350005c14341ba5000981fe800260b5a000982d3800260002000982d580026000a0009888c8002623ae0009813b800260d6e00098007800260c5e00098318800260e2200098001800260c260009830b800261a7e00098954800260c420009830e800260c9e00098290800260c6600098492800260dc20009899e80026258a000982e0800260b7a000982d9800260ea20009818880026061e000981f88002607c6000982b7800262166000981ec800260012000b89068002e0022000b88608002e0016001581de800560852001586e0818d2002300010008c475c002305ad0008c169c002305ab0008c0014002311190008c1c44002306210008c18740023000f0008c000c002306130008c193c002305210008c18bc002306170008c339c002306310008c1adc002309250008c1074002306190008c496c002306270008c1d0c00230a310008c03ec00230dc90008c25bc002306570008c18d4002303ff09864002e07fa000b80008002e0d6e000b80078002e0c5e000b83188002e0e22000b80018002e0c26000b830b8002e1a7e000b82d68002e0b4e000b82d58002e000a000b888c8002e2552000b86978002e0c42000b830e8002e0c9e000b83198002e124a000b830c8002e267a000b82d98002e2182000b82fa8002e077a000b832b8002e139e000b831a8002e19ee000b80478002e03fa07f48004c0ff4001300010004c475c001306b70004c003c0013062f0004c18c4001307110004c000c001306130004c185c00130d3f0004c16b4001305a70004c16ac001300050004c4464001312a90004c18840013061d0004c193c001305210004c2494001306e10004c4cf4001300110004c10b4001300090005c002c002b067d000ac18d4002b07a7000ac157c002b03ff000ac2c5412dd001181fe800460b5a001182d3800460002001182d580046000a0011888c8004623ae0011813b800460d6e00118007800460c5e00118318800460e2200118001800460c260011830b800461a7e001189548004619ce00118697800460c420011830e800460c9e00118492800460dc20011830c800460c2a001183088004624b6001183768004601fa0011896b80046143e001183138004603ee0011833e80046268206348005c16b4001705a70005c0004001705ab0005c0014001711190005c09dc001706b70005c003c0017062f0005c18c4001707110005c000c001706130005c185c00170d3f0005c4aa400170d3d0005c18840017061d0005c193c001705210005c339c00170d2f0005c249400170a8b0005c4ae40017133d0005c496c001704190005c00240017084f0005c18d40017055f0005c4d0400170b150005c07c40017023f0005c25bc0017092b0005c2b6c00170cd70005c067c0cd5000982d6800260b4e00098000800260b56000980028002622320009813b80026001e00098317800260c620009838880026000600098309800260c2e0009869e800260c420009830e800260c9e000982908002619ce00098697800260d6e0009849280026083a00098370800260c4e000983a180026261e000986e48002627ca0009831a80026128e13848002c1c44000b06210002c1874000b00010002c003c000b00030002c184c000b064f0002c1484000b06170002c18bc000b06310002c18cc000b06b70002c2494000b041d0002c1864000b05c10002c16f4000b05bb0002c002c000b05810002c1d44000b13250002c189c000b00050004c34dc001300090008c0ff4002300fb0008c0c3c002306570008c0f8c002302f70008c0034002313310008c4c2c002306350008c0f3c002311790008c0a74115d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x97d0005c012c001701cf0005c1aec001704110005c2bdc0017025d0005c002c00230011000ac4934002b0627000ac0994002b0607000ac17cc002b0951000ac1964002b03fd000ac4bac0cad0011800080046001e00118317800460c6600118318800460e2200118001800460c260011830b8004619ce001182d6800460b4e001182d580046000a0011888c8004600120011835b800461a7e00118954800461a7a0011802580046039e0011800580046267a001182c58004612fa001182088004615ee0011812e800460d9a00118697800460c420011830e800460c9e00118492800460dc200118008800560c4e00158132800560be6001588ef800560d3e001589f2837320023133d0008c16b40023) (ReplayFast.packedGroup 2 0x1700090005c0004001706b70005c003c0017062f0005c18c4001707110005c000c001706130005c185c00170d3f0005c16b4001705a70005c16ac001700050005c4464001712a90005c34f400170ce70005c18840017061d0005c193c001706330005c2494001706190005c4cf40017058b0005c0f440017))))
def a22 : List (Nat × Nat) := [(2,0xf307883040fa040), (4,0xf307003040fa040), (5,0xf907983040fa040)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1782898005e04ea001782af8005e267a0017892d8005e0652001783428005e2476001782058005e23ae001785ca8005e255e0fd4800ac0004002b000f000ac18bc002b0711000ac339c002b05ad000ac169c002b05ab000ac0024002b1119000ac2134002b0425000ac108c002b0003000ac109c002b000b000ac475c002b0011000ac1bf4002b0329091d400460dc20011872980046000600118000800460d6e0011849280046001e001183178004613e60011831a800460a260011813a80046083a0011820780046267a0011892d8004601ce0011896b800460212001189d980046021600118088801e2001706e10005c394c001700010005c003c0017062f0005c1c4400170d2f0005c4d2c001709470005c16b4001705a70005c16ac001700090005c4464001703bf0005c1094001704230005c000c001704270005c1adc001709250005c27cc001706350005c144c001702750005c10740017040f0005c4cf40017125b0005c002c002303fd0008c0ca4002301090008c4ec40df9000b82118002e267a000b892d8002e0e22000b82f28002e0d0a000b820a8002e0816000b864a8002e12de000b82068002e032e000b80a48243a001300030004c0004001306b70004c24940013000f0004c18bc001309f30004c18d4001302750004c108c0013133d0004c1c440013000b0004c4aa4001301610004c34fc00130c750004c002411a5000b80008002e001e000b83178002e084a000b82118002e0006000b82138002e0d6e000b84928002e13e6000b831a8002e04ea000b82af8002e083a000b82078002e0dc2000b83888002e0c42000b830e8002e267a000b892d8002e0016001180f880046040a0011811f80046001200118219800460c9e00118469800461a6e00118309800461a5e00118307800462696001181ef80046128a00118486825ba001704230005c10740017133d0005c4d0400170c730005c185c001706130005c183c00170e530005c05cc001707ef0005c2bdc001701c304ef40026082e0009800080026001e0009831780026084a0009821180026000600098213800260d6e000984928002613e60009831a800260a260009813a800260abe0009820e80026081e0009899e8002624b6000982d6800260b56000982d38002604060009810380026047e000980848002601ce0009837e80026000a000988eb8002602de0009856d800261ba60009846b80026033e0009862f8192a000b03c10002c0e3405d1000380008000e001e000383178000e0d6e000384928000e0e22000383108000e0c3a0003830c8000e0b5a000382d58000e0b4e000383198000e0c6200038001800160c260005830b800160c9e00058673800161a7e0005800280026223200098954800260012000b8005800460c6a001182af8004604e2001189a08004604ba0011811180046047e0011823d8004611260011832c8004626ba00118008800560c4e001581e080056064607708008c08a4002306c70008c0824103d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd3f000ac00540043060f0010c195c004300e50010c498c004301090010c0444004301170010c0594004300170010c1bf4004306ed0010c4b5c004313bd0010c287c004308170010c1fa40043015d0010c010c004304c70010c022c0043055103374005e109a001780018005e00020017835b8005e124a001780078005e0c5e001784f98005e0c6a) (ReplayFast.packedGroup 1 0xac1c44002b0621000ac1874002b0619000ac1854002b0611000ac4cf4002b125b000ac1064002b0d2f000ac339c002b))))
def a23 : List (Nat × Nat) := [(1,0x7983040fa040), (2,0x3fc1e60f0070833818209f), (4,0x1fe0f306081f40e204f), (5,0x65d2e803fc1e60c103e81840a004f), (8,0x5d0079830415c07d02a013c07601f), (10,0x703357997438a0ff07983c419c0c1057024010007d028013c08203c01d80e0044012), (11,0x1fe0f3078833818209f03e814007c03b)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  have h24 := step23 h23
  exact h24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2567 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2567 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2567 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2567 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2567 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2567 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2567 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2567 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2567 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2567 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2567 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2567 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2567 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2567 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2567 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2567 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2567 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2567 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2567 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2567 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2567 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2567 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2567 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2567 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2567 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2567 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2567 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2567 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2567 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2567 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2567 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2567 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2567 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2567 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2567 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2567 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2567 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2567 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2567 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2567 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2567 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2567 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2567 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2567 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2567 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2567 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2567 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2567 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2567 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2567 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2567 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2567 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2567 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2567 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2567 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2567 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2567 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2567 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2567 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2567 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2567 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2567 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2567 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2567 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2567 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2567 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2567 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2567 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2567 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2567 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2567 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2567 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2567 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2567 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2567 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2567 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2567 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2567 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2567 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2567 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2567 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2567 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2567 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2567 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2567 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2567 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2567 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2567 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2567 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2567 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2567 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2567 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2567 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2567 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2567 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2567 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2567 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2567 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2567 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2567 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2567 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2567 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2567 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2567 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2567 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2567 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2567 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2567 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2567 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2567 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2567 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2567 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2567 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2567 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2567 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2567 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2567 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2567 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2567 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2567 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2567 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2567 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2567 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2567 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2567 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2567 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2567 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2567 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2567 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2567 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2567 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2567 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2567 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2567 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2567 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2567 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2567 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2567 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2567 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 14, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2567 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8910) : outRef i%2≠0 → outRef i/2<2567 ∧ newAt (outRef i/2)=i := by
  by_cases he0_70 : i<4480
  · by_cases he0_35 : i<2240
    · by_cases he0_17 : i<1088
      · by_cases he0_8 : i<512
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
              · have h := routePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
        · by_cases he8_12 : i<768
          · by_cases he8_10 : i<640
            · by_cases he8_9 : i<576
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
            · by_cases he10_11 : i<704
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
          · by_cases he12_14 : i<896
            · by_cases he12_13 : i<832
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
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
      · by_cases he17_26 : i<1664
        · by_cases he17_21 : i<1344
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
        · by_cases he26_30 : i<1920
          · by_cases he26_28 : i<1792
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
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
    · by_cases he35_52 : i<3328
      · by_cases he35_43 : i<2752
        · by_cases he35_39 : i<2496
          · by_cases he35_37 : i<2368
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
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
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
        · by_cases he43_47 : i<3008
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
              · by_cases he50_51 : i<3264
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
      · by_cases he52_61 : i<3904
        · by_cases he52_56 : i<3584
          · by_cases he52_54 : i<3456
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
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
        · by_cases he61_65 : i<4160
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
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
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
  · by_cases he70_105 : i<6720
    · by_cases he70_87 : i<5568
      · by_cases he70_78 : i<4992
        · by_cases he70_74 : i<4736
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
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
        · by_cases he78_82 : i<5248
          · by_cases he78_80 : i<5120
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
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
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
      · by_cases he87_96 : i<6144
        · by_cases he87_91 : i<5824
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
        · by_cases he96_100 : i<6400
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
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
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
    · by_cases he105_122 : i<7808
      · by_cases he105_113 : i<7232
        · by_cases he105_109 : i<6976
          · by_cases he105_107 : i<6848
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
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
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
      · by_cases he122_131 : i<8384
        · by_cases he122_126 : i<8064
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
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
          · by_cases he126_128 : i<8192
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · by_cases he129_130 : i<8320
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
        · by_cases he131_135 : i<8640
          · by_cases he131_133 : i<8512
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8910 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8910 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8910 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8910 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8910 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8910 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8910 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8910 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8910 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8910 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8910 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8910 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8910 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8910 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8910 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8910 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8910 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8910 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8910 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8910 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8910 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8910 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8910 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8910 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8910 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8910 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<8910 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<8910 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<8910 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<8910 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<8910 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<8910 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<8910 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<8910 → wantedMask (newAt (2112+i.val))=get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<8910 → wantedMask (newAt (2176+i.val))=get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<8910 → wantedMask (newAt (2240+i.val))=get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<8910 → wantedMask (newAt (2304+i.val))=get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<8910 → wantedMask (newAt (2368+i.val))=get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val)<8910 → wantedMask (newAt (2432+i.val))=get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val)<8910 → wantedMask (newAt (2496+i.val))=get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 7, newAt (2560+i.val)<8910 → wantedMask (newAt (2560+i.val))=get4 s24 (2560+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2567) : newAt i<8910 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_20 : i<1280
  · by_cases he0_10 : i<640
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
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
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
    · by_cases he10_15 : i<960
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
          · by_cases he13_14 : i<896
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := newPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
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
          · by_cases he18_19 : i<1216
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := newPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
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
          · by_cases he28_29 : i<1856
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := newPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_38 : i<2432
        · by_cases he35_36 : i<2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases he36_37 : i<2368
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
        · by_cases he38_39 : i<2496
          · have h := newPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases he39_40 : i<2560
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
