import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3a8606b817a03034ccd8505bcd7a157055b1604b4a165059315d605d812202f107e04780b89840aa82a926002a725f897d80b423708c87a505907991e5879505845fd08804290a20287106c414104c14205042830a082810d403460d0434003080c109d427408b022608940b702d8133 else 0x419526f41a106a49a11183f48b693f94b5944e8b5d4814b633f720ab828606f818a04d80d09563a289632640eb12629208263e0a081ba061813203344f07641d94d5f1de8d8b1ea911517e05d617545e53cd8e3a17acfcc17aa085818204b80c842e821206c817e04a80c4ea83a902b8) else (if page < 3 then 0x517ca9254ed458516ca9755d145a5590935249d40424bc92e54e0930500861018206074ff460b1829456183460c52e13fb4fe8609514945182d040f52d939c0d713985079416505604f4f013b74e840fb4e6c0f84e4a0b382b20a2825e08881c2063813a0352e99017316907530d8c38 else 0x555d60083f60e783020af829a09c8232075819e03a82096273fc54da3fc94dc3fcd007537d0025365004584cf49518cf483d5546951895e23d4d4675844e6f39e540c39d0e73577ce7639d55f9839a0bf82ba074819a05180e55042ddcb742dd4b852dd8b815320b8355dd5832a64a8e)) else (if page < 6 then (if page < 5 then 0x4d295c54d355c759193434d2d5c64d395c8591d5c959b610d843210a84020c382e60b281e206a8155598566562e842e10983fe0e5830a0b882c60a8827a08e81de0698151585487922048b121f48ad23084220fe83060b0829e09d823607681a205380ed14a4531154452d1535551156 else 0x5f6dc9b68adb3967c99f16eb1a066c3dbe5684db256e759966e0199a64cdaad64c993664c593462d9b7d62d1b7a615d8536b7d7ce6b817cb6b617c96b55ad45f21a2864ad7bb64e59385cf992964a173a6255894624585861358475cd572e5eb17ab5ea57a85e9d3404d053495711342) else (if page < 7 then 0x4da13694de536a4dc9c464dd13766ffdd7c77a5bf678f1bf975e1b6f47711e647811dd48e123b48d5b867729b896b1d0f644150fc4579161456dcaa6b89ca973bda456965cd575c1ce174e1ccc728d9aa72959a6650193b64f98c96321d1f631dd1c6319d1b729d7de5f75ca05f71c9c else (if page < 8 then 0x7621d917d6dd577591f427581fe57411d037405d02742dd0a7c39c537035f4c6f15bcb6f49bc47cddbce6d75b636d95b5c6a15a7e69f5f027cbda836a09eff7c99efb7d154a8524d495650d9427b458676199ecd6191ec55f957e27b85ee04ea93b04ebd3ad7b21c174ca536c4d9dc47 else 0x550551451a940e4b010b6425d00d3d5ceb839e8d95350cc782e1ca9a26549381edc743185c4470d882c7093417d0401eb07ac5eb57ac9eb67ae5eb37addeba7aedff07ee5fba7fc9fff7ea5fad7fb5fec7eb9fee7939e587935e577969fe27f8df997f85df077c9f8c77c5d8a761dd8f)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x1a2066d19a4665194451e1470510143c50d1424507140c50114004f913b44e313504d113404cd13244b812d84a4127049b1268498125c495124048e1234486120c47c11cc47211bd32e7b013865a1168259f967359bd660597164958c5620585d60c58055ea572d59e562957d55b1558 else 0x2b7cade2b74adc2b6cada2b64ad82b5cace2b34acb2b28ac82b0cabc2ae8ab82adcab52ac0aab2aa4aa82a8ca3428c4a2728809ff27f09ed277c9da27489cc27089a4268499b220887f21f487c21dc86f2170854212c83020b4828208080f1ff87ec1fa47e21f407c91af46b71a64692) else (if page < 12 then 0x43410bb3ed4fb33eb4fa83e9cfa53e6cf993e48f913e40f8e3e30f8a3c1cef13b58ed53858e153840e0e3820e053804dfe37ecdf837c8de23730dc036a4ce7338cce23384cd13300cb932e0cab2cc4b2c2cacb292c94b232c80b1f2c5cb162c4cb122c44b102c3cb0e2c14b012bf4ae6 else 0x1a58656191c28905d014403bc0ca02fc2b30a6816c03b00a8853a14c852213e598963e58e963856d95b556c55ae56b147f51f547151bd43c50e542d50b14294fad3e34f853cc4bc52e74b912df4b4d2cd4b2d1d147311c746e91b846cd0eb43a50e8439d0e0436d0da43610d743510d2)) else (if page < 15 then (if page < 14 then 0x57ecd3e35055e33500cf033b161533ad5ff33a95e4577499426495761ed954f54f13a04e7d5561ae553e2a0126e2a1d1f12a14f3a000491f465c91e39811162458e5d4450741350873749e073c467873b34f10b542c90b142c0d3803b8d3403b4d3232f0ca23254c941cd072e036872c else 0x6ee1d4878dde246d3dcf76d29cf17775a9e6ae5c846abde276ac9dcd6ac5c7e771dc7c71ddc756ab97516aa18cc62e18a962998a36261896624d88e5f857cf5f357bd5ee17af5eb57aa5d097405cd97315cb57b25cdd53f579565942d16515938eb650996143ad56125840d9336493c6) else (if page < 16 then 0x2ab4c131f6d2984144ded40f5ac27a9d3f97de1f7a7f45f797f41ffc74a5d2d74b1fe874adf1e7f99fe472b9cb17bc5cb07f69caf7f5dfd57205edd7b71fcf7b6dfd87f35fc97c75fa27e81f9e7bb9aee7e29aed7e19ab67b69f777b65ab77b61f727e1df757dc57226ec9e71752de38 else (if page < 17 then 0x47b5ddb444568159ea14b851a14584f613c84ee13984e213784da13584d213384c613084ba12c84a6126848e120846211584380345a0d2896c0c2ce1691b47069179e780c4886d1895a4c610907d11f3f7c357821d4894b1d74b447228fc67bf9a9f2c84b220b94e0741347543060d57 else 0x7e09fb518ac00e321c00c190864018e863318c062f006400f1c5470a1c4870b503d245499109c428d0605578d2e442cfba3c68e1a30a497a588d32a47a479259595c254794b028f488d10455f657dd5db55c55335139634591560f012c1144fcd66759b164b592964c4cb5e994b61e35))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0xb2c95c741546425612b657461426ad57292d0d666613178e65f198265e16a9012003066e1f43296d8f55258bcf044d12763659035add6b05d256657a39760727cffb17c9040495c0065354c7e4a6d00a63f56035ce213f52a96322de0ff64078753718406b5ef17626f69f11621d87c else 0x76c9db05a1d80866cd9b47a21e8a7a2d960655995765a17a06061c5a7bd96867bc99c36715f2364259055aa9d30604dd2a7abd90d7e996805ddc1e8544c4d601914ce184913147f82f7852515205688d70549ce64599c1e5ee5a873fe84d87a95b1601a9e5e1245dce48f918d5c90791) else (if page < 21 then 0x70c6ce06fc2e60bb4192660d76e781d80b6569a9463a17836f59ad071019b563b18e67a6de9c7a79fbb79b19b65e0581a6089c9604941237881e1a7859e186dcde877ebde6b7a31e6e79b5ef56bed80407e955c6e4db947c89b9565659767231f5d0cb1c4370f180560397f763697ef else 0x775d8787e71e3061e5e2f5e4178f5bcdf6f53dc18f2f642ef225ca6b2288fea462918041206e5053cb6f1bf59503d297a1000cf9708351884a7126249654760f800410010c163074c14344c31b0c681f00c8518446303394a4d2950e983bb0f6d4fb414d0540e783d90fb81a906202d1)) else (if page < 24 then (if page < 23 then 0x3554d4b074921348a42f80ba100f48a9300035c0d1226517b35d0e951e3878a25c8e9c1c7878634986f377b5cfa7564151691d7da6235b6a5d3935762b0caf60092276c458e4643d8215f55b432f7196465f5321095c1207361aec6ec587a6dad80d5e35dd8776979662018845e6570b else 0x24cc75766dd223060dc3d6a68206232951b54895a23874b713d9d5c35770fbb4cad4b1513d4503c70e1c52c932c47ad10d3ef13f55518dad36b95a450bd430077cb456ee494814b15195515521718d25b7e559e00bd4f9e2594d5e01c436563a577a388137b79e8d0b7535ac64945b56) else (if page < 25 then 0x8558ed36753d74f61b1436785f55d55b3b16e01ef156120a045c655009c02823eccf722b614706f925d15698ae5d8d12348540660bac2ea0b8d103573d3cd1b3467529c05ad53600655454cf51b25653055a14a14c85bc545951a54902d05319da10f194c106455600f1c75f2de5c3b else (if page < 26 then 0x14acbe505fc6fa0354f3d3cf115516958f3531c0f56831bb760bc5ac155d75b75440cf6a188cd4a397fb590d9cc57403e938c9c99086214333d86ca57d4c2449486e20661c5f3084a083890d8d0478eb259f051f3b34ecb6a897d307055c00858b46718975c5b6152340e0d9c575c1dc else 0x5ce533c554dd472291abd225567559052ed1225a0113c849d11d47f226ac7d93ee0fb94b4563f3849b5a6d650e5721dbc67719d9b4294cf80e5cb3f405477840502fb0f783df406cd470ef41d415982b4393cd4948cc29d2e581aa480c2991808e2b0b2839504388d90f00b561bec387)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x23dc5a60e8807f3a20a6006c4222176007a07a48eb39905e60c6425a14f8e34044422823a0e870bc4025301901d250476863e9b1b16105d76e7d47417fc8bf73cc30b0a413251df43aa45401a548b45331b61147486d21d1b8c3b473c8a9412797d4630d8be6c81cc54410e112de88d8 else 0x78fd77b0e492b34ab52464615c6c71adc60420dc5960a9c6d14fc62938e436a0dc131f52e43085509a232a0815e6a81f3b70848c8282986c6bf98752ee9f7c428006d6855cc9730d09a73b11fd0e350303f0535f4ad0ff73968d964aa52aa738119b5db15d63fe5c154019cdb4d65355) else (if page < 30 then 0x324ca9e7f19d865a45fc549d162871b9c0560816d958ad8c16a20fce59f4e43413d01a6a856540c75e1b0e01788396107e10a86ed19cc5a36ea09062dc83b917f8a9024b5d9c45bd182183df7e708d6647bcc474314cd601da55eb52f8e841839fd440fc1a00405e0244092af47792b0 else (if page < 31 then 0x721438b774135a7ab90f473d531d2db011679a495171745b56ebc3b17e0da9275f50f97f481da3081b6d656dcc462a003d187048f3040d3a70015207a60ff00f854d73025dff6148bb159000d61d652ab757ca3c1481a3f1ef52ca37a088f5460b3928fdced7635d8c7365d547d54c92 else 0x69b4d444870a9c0f707351d786f156845be529d06c49ccc473115b7131756a252b18eb31543d22e18bb33474fec5f5d4823f9cf4e15edb726a7513374fdc6574398e10cc12541b85b180c4d9bc706976a1d60a5014bd2f57ad0a026b25135797d6444039daf305dbdc03f982570895cd))) else (if page < 34 then (if page < 33 then 0x7fccb3557398f96539a551f689ac1fcdff4220cfb05659b665211ba56e69f6e5a9578660e96cd5bf9c0e5b4583c5e1d6cf1919c0f7e016d35b39f6a5a2cd99366181053e9337628937c72450775c540695a35e8945dcd914c4419939c5dd25e4ddd11be5f7048348dc24681c23ea85d1 else 0xa94e8b41ed07c394590707608fc17dd8bf1d38c7331dcc614480c644894c6763f18d83179023318d9e97cd8c603161e005a78c5f3171ff56604a6f4df5cd37351be914b902c6794b4b6775d405b249ad7db186f1e79b0d6cc4b3b012861a60ed6e952196c801b17052efd6e85c65489) else (if page < 35 then 0x39506041cc4b28088d21217405da4d45c5b30b429224c9c666419a952ed08a63d15b9b6f4534c673533e3d4136e630997f2a5829122f0c724524f2b7fe56d27ae166a60b163c6c84b332cb4a3556bdba756d1fc71879bc901803b843c85e962313441d3cc300431cfb4624b54732dcc2 else (if page < 36 then 0x766059117643662fb0316228cb970b688aa3c7c1b359e02dd47cc1e61b3c19d39f112215e912647e15d96760574304858b3f4011904543ac6c4c3170b4cd627a142d71d2971806d4b4822ac1b904f8b4f2d4576553480e024e4b477515b6c7a8de7f1545b5845191446bc42a45c11000 else 0x853ce822720a614cfd6ec67454bf2fc92f6609dd065b0908265701ca4189276245102245c54dd85015a56575fc85c0d5ee7fe805640ec538112cfc73d603e82fcc1e72fdc966150c8cf0f980912f8c19f15cc54a5a38b8f7328c1a732036d0df1b322250bc4))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2b50933170d68116491e415cd10063b97fa2be45eb593056d340c1e316d22760890ded77b0df34fd493177b562350bd0be2c5072f13713882ad00003c9942c3df904269902680b3cbd768a54330894bad5ca972844d13b84b4036116e0ef5184c571176856f79554411695cc509a458d else 0x89d83bb89da27646b48db2b4d36989d9c8347ee27689d8be989da2764695c5d339857d03ee27689d802915790ff0cb5ab42b6dd310e7e27689da27646eceef89d81da2f88df872b9dfc41ac61044a41d1448000766d81dc1f0c5d689d810c31b5a471c99c5e082865c6ff627618d85b6) else (if page < 3 then 0x89d85d709d874989d9c4589d91dc7ba227624c8c9f261912b16419bf4124815812819a438833a45f85d819a117d3f5d21189d833b6434df110b0e5d89d8e4a06e227689da27689d8ff389d8c0d066d1bf89d8106587627689da2764e00c4489da27689da27689d857e068227689d8b57 else 0x6ed227689d9b7689d8c0c0ce0a1d3a1227689da2760c1912489da27689da27689da27644b627689d8bab4b249567f15a105f318b6733cda24afcceb63c140d43dc5d97318ba573205dc4815aba5f2d0c889d912115a97e906e81d535dc79d11d627689d855d89d851489d91b589d942a)) else (if page < 6 then (if page < 5 then 0x89d958689d8a9f43a940189d9e6689d8d5c6d356ab048627689da27689da27689da27689d818816ea27689d910e89da27689da27689da2764a9cdf6617d48289da27674040d689d82ea89da27689da27689da27689da27689d9d205d8585c89d873789da27689da27689da27689da276 else 0x89da27689da27689da27689d91a689da27689da27689da27689da27689da27689da27689da27689da27643084ba89da27662104c889da27689da276704e27689d863f89d8609216e27689d85c789d865d165227689da27689da27617dcbcf6b562764a5e27600da2767a8627645b2276) else (if page < 7 then 0x89da27689da2767e0a27650d4c9389da27689da27689da27689da276562627689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689d99c089da27689da27689da27689d9e7e89da27689da276 else (if page < 8 then 0x89d9cd589da27689da27689d9b7589da27689da27689da27689d977689da27689da27689da27689da27689da27689da2766b7227689da27689da27689da27689da27689da27689da27689d9f8489da27689da27689da27689da27689da27689d9bde89da27689da27689da27689da276 else 0x89da27689da27689da27689da27689da27689da276193a27689da27689da27689da27689da27689da27689da27689da27689da27689d942e89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689d9e9789d97a389da27689da276)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x196627689da2766a2d9a989d87ad89da27689da27689da27689da27689da27689da27689da27689da2765aea27689da27689da27689da27689da27689d81d089da27689d905889da27689da27689da27689da27689da27689da27689da27689da27689da27615a627689da27689da276 else 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689d86875c8e276072627689da27689d974e39f227606a227689da276122198289da276107227689da27689d858e89d8799508e276101627689da27689da27689da27689da276) else (if page < 12 then 0x89d892c89d8ad5730227689da27689da27689da27689da27689d970425883940eacbe789da276520627689da27689da27689da27689da27689d899a89da27689da27689da27689d858189d9fa889d85db89da27689da27689da276396e27689da27689da27689da27689da27689d8119 else 0x89da27689da276813082289d801089da27689da27689da27689da276310627689d9b2d276a27689da27689d85e489da27689da27689da276562a27689da276276e276602568889da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276)) else (if page < 15 then (if page < 14 then 0x216a27689da27689da27689da27689da27689da27689da27689d90cd89da27689da27689da27689da27689da27689da27689da27689da27689da276794e27689da27689da27667a856289da27689da27689da27689da27689da27689da27689da27689da2765aecd0189da27689da276 else 0x89da27689d8c4289da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689d993c89da27689da27689da27689da27689da27689da27689da27689da27689d9778) else (if page < 16 then 0x89d908a89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da2765fba27601b227689da27689da2766eb227689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276 else (if page < 17 then 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27648b227689da27689da27689da27689da27689da27689da276286627689da276 else 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x89da27689da27689da27689da27689da27689da27689d906189da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689d90c189da27689da27689da27689da27689da27689da27689da27689d8bd889da276 else 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689d843089da27689da27689da27689da27689da27689da27655da27689da27689da27689da27689da27689da27689da27689da27689d9ae589da27689da27689da27689da276) else (if page < 21 then 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276 else 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276)) else (if page < 24 then (if page < 23 then 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276 else 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276) else (if page < 25 then 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276 else (if page < 26 then 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276 else 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276 else 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276) else (if page < 30 then 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276 else (if page < 31 then 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276 else 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276))) else (if page < 34 then (if page < 33 then 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276 else 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276) else (if page < 35 then 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276 else (if page < 36 then 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276 else 0x89da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da27689da276))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0xec05e02d015ca423f2908eca4223a4062029012e701b80bc04fb80a404e007dc05e029013e1010806402304042019008e101080740238408202100fe1010807c0230404201f008c201f00e80463e11d8f84663e111f806c02e00f8e84663a111b603b00f806ed807c03600bec03e01b005db01d8074037d807403600bb601f00e806fb00f807403719088d900c805c013900b80540135c06e01f00bee01f00b801eb80dc032017ae01f00c805f700f806402ff00c805c00fc40a2031008d1008803c0133c05e01f007cf00f803c0177807c01e00b9e02f008803e7807c02200fbc03e011007de011007801fe011007801e7804401e00bbc02200f005fc02200f005cd016807401b3405a011006cd00e804401b6807402200db402200d002f402200d002da011006802fa011006802e480a4022009920190088026900c804401348044012005c8044012005c8044012007,0xa840a570a410a2b0a1509e709b9098c095f0931090308d508a70879084b081e080807f207dc07b0079a07840756072806fb06cd06a006720645062f060105d505a7057a054c051e04f104c504970469043b040d03e003b203840357032a02fe02d002a302770249021b01ed01c001930167013a010e00e000b200850058002c0000) else (0xc102080e40638208102080f70408203d018e0810407e031c102080fc07bfc07e03b01bfe03b01b80bff810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01ffe04101f80ee080fc07601f8203f01d80be761379d84be7611f9d8476761199d8446740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b019006aec0f603b00ddd81ec07602bbb01d80ac0377607b01f80eeec07e03b00dcdc25f3708fcdc23b3708ccdc223fc0ee03f01bcd80ec03e01c00dc06402600b4d816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b5b81dc06e027b701b809c02f6e07701c80df88104062011e20310148046080c4052011e203101680478810406202d8203101680a7880c405e011e204101880be080c405e0119784a65e11d9784665e111bc056027007cb42532d08fcb423b2d08ccb4223ac07602f015eb01d80b4057d80b405600b,0xb240af50ac60a970a680a390a0b09de09b009820954092608f808ca089c086e08580842082c0816080007ea0786072206be068f06600631060205d305bd05a70591057b0565053704d3046f040b03a703780349031a02ec02be029002620234020601d801aa017c01660150013a012400f700e100cb00b5009f0089005b002d0000)) else (if page < 3 then (0xfa06102e8137081740aa01dfa06102e8157081740aa04dfa05d02d8137081740b601dfa06102e816f081740b604d8103c81840b3e40c205900ce102c8124033e40c2059024f902c8154033840b205500cf903081640ab840b205700ce102c815c093c40c2051008f10288124023840a2049008f10308144093c40a204d008e10288134023c40c2051026f1028813c023840a204f008f1030814409fc40a204f024e1028813c0934409e04d008f1028813c09b840a204f026d3c2774e06701b80bc050027812801dbc0be051027ed02e813408b4409a045006dd028813408bac0b604f025eb02781340976c09e04d025d242339c0ae04f023e7027812408f8a06502a81171409a045002e2815409a045c5024811400b8a05502481168213ba084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020a0030010004101f00f0070030c104081040438208102080c704082031010e08104072021,0xb240af60ac80a9a0a6c0a3e0a1009e209b409850957092908fb08cd089f08710843081507e707b9078b075d072f070106d306a506770649061b05ed05bf05910563054d04e904bb048d045f0431040303d503a7039103630335030602d702a80279024a0234021e020801f201dc01c601b0019a0184012000bc008d005e002f0000) else (0x3f81e40ee057fe07903b819ee2161b8853ee2141b884dee212fb884b6e2129b8847ee211db88446de1278103f81c40dfbc0ce04f017ff037819c09fbc0d604f017ff03781ac09fc40de04f017ff03881bc05ffc0e206f027f1037819c05fc40de067027f103781ac05ffc0e206f035fd036813405bf40da065026f1036813405bf40e206d016fd03881b409bc40da065026fd03881b40cbc40da06b016f103681ac09bf40e206d035f10348124053e40e2069014f903881a4093e40d2065014f10348194053e40e2069032f9034819c053c40d2067014f903881a40cf610a7d842836109bd8423f6108ed8423361088e102f81740a3fc0be04f00fdf02b813c03f7c0b604f00fff030817c03f840be04f00fe102f815c03f840be057027e102f816c03ffc0c205f02dc081f40c205dfa06102e80770817409a01d,0x9d209a409760960094a0934091e090808f208dc08c608b0089a08840855082707f907cb079d076f0741071306e506b70689065b062d05ff05d105a305750547051904eb04bd048f04610433040503d703a9037b034d031f02f102db02c502af02990283026d0257022901fb01cd019f01710143011500e700b9008b005c002e0000))) else (if page < 6 then (if page < 5 then (0x10207d0388106040fa071030c081f40f20418103e81e40c30207d03c81c6040fe061020c081fc0e20418103f81c40c30207f03c8106040fe079030c081fc0f20718103f81f40c30207f03e81e6fe17dbf85e6fe171bf8586fe141bf84eefe137bf847efe11dbf8467f81dc0de05ffe07b037817ff81ec0ee06fbe85e6fa171be8586fa14dbe8506fa13bbe84defa12fbe84b6fa129be847efa11dbe8467e81ec0da05df606b02d80eff81ec0b603bfe07b03580efe81ec0b603bfa07b03580eff81f40f603bbc85c6f2161bc8506f2137bc84bef212dbc84a6f211fbc8476f2119bc8447b819c0ae037fe07702b80dff81dc0ce037f207702b80dfc81dc0ce037f2077033815ff81e40ee037,0x85d082e07ff07d007a107720743071406e506b606870658062905fa05e405ce05b805a2058c05760560054a0534051e04f004c20494047e04680452043c0426041003fa03e403ce03b803a2038c03760348031a02ec02be029002620234021e020801f201dc01c601b0019a0184016e01580142011400e600b8008a005c002e0000) else (0xaf054829c10f6e0af054829f841820a1048f08304142099e10508264123820a104c8247841820a104ee0828413a091c10508274133c20c1050827f0414209f048e0828413e099c1050827c13b3e09b04b823f7c14209f04dd0827c13608fdd04e825411bba0a104e82568413a095046ee827413608d9d04d825411b4209d04d8236ec13e09b045ed82ec13a09bbb04e826c1177609f04e826f64142099044d0826412e089bf05b827c12fae0b704b821f5c16e09f04bdb827c12e087d705b826412f6e09904b821f5c13e09904bdb827c1320979f04c825c10f820b1050824744142091046e7827c11e087dd066827411b9a0ad04e8236b413a08d042e6827412208dad04e824411b3a09104682173413a08d045d6827411a08bad0488234117920a904c822724152091044d48264122089c9054822410b32091044821724132089043d48264112087c9048822410f52091044821e64122089043c081c40c20418103c8184083020790388106040f2071030c081f40c2041,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0xc105c8284083820bd0508106020c105f81070417e0a1020e082fc162041c105f82c4143820bf05c81070417e0bd020ff830417e09fff06082fc15ffe0c105f82df0417e0b704fff830417e0bbc105f82ec13f820bf05d82bfe817c0bc05d82c815409abe05e02ec1640aa04d00ebe817c0bc05d82c815403afa05f02f01760b204d00ebe81780bb05902a813403afb05d826c077f60bb05580eeec15609b01ddd82cc15609bfb05f82ec1677e0bb059826fd817c0b805b82c814c096be05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbdc16e09701bfb82dc14e037b7053825c06fee0b7059829edc1660a704bdf82dc1660a7f106082c4153820b10548247041620ad048e082c415a0a9f106082c415f820b105782a7041620af056d882bc15a0a9ef05782ac14fde0b1057823fbc1620af053d882bc15608fed05882b411b620ad0528236c415a0ab046dd82bc15608beb05682ac117d60bb05682aeec15a0ab045f582bc15a0abaf05682ac117760af05682af9c16e0af053db82bc14e087e7054829c10fce0b7054829edc1520a7043f382bc1520a7,0xd200cf10cc20c920c630c340c050bd60ba70b780b490b1a0aeb0abc0a8d0a5e0a0809b2095c090608b008810852082307f407c50796074006ea0694063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x7783ac19e0afff07883bc15ffe0f1077833ff41da0cd056fe83c41da0adfd07883b419be20ed07582b7f41e20ed075fc83a41920a9f10748324153d20e506482a7a41ce0c9054fc83a41ce0a9f1074839c153e20e90738327841ba0d9050ff837c19e09fff06f835c19ffa0dd0668277f41ba0d504efe83841ba09de106e833413bfa0e106e8337f41ba0db04ef08364192099f906c8354133f20d906b8267641ae0c904cf883841a2091f10688324123c20d10648247c41c20d1064f883841a20cdf1068833c123c20d10678247841a20cf064f8834419e0cdd10678334193c20df068833fb81bc0d0067832818c04ede068033c1940c6047013bb81bc0cf065031811c04edd066831411ba20cd0628237741a20cd062f4832418a089d90648314113d20d906483172418e0c5044f4832418e0c5d7067831c10f9e0c9063821f9c19e0c9063eb833c1920c7e5062821408bca0d506281175419a0c5022ea832418a045d5066832418b0006082f81780b80580282000c105f02f01700b00204041820a1020e082c41420418083041620a1,0xc870c580c290bfa0bcb0b9c0b6d0b3e0b0f0ae00ab10a820a530a2409f509c6099709680939090a08db08ac087d084e081f07f007c1079207630734070506d606a706780649061a05eb05bc058d055e050804b2045c042d03fe03cf03a003710342031302e402b502860257022801f901ca019b016c013d00e6008f005f00300000) else (0x3540aba2051cd026e48126fc07f66033b1018d780beb405b5602ba9014d3809e9404b420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130e00785002c041e20e1060c041f20e1060c041f20f1060c041fa0e1060c041fa0f1060c041fa0f9060c041fe0e1060c041fe0f1060c041fe0f9060c041fe0fd060ff83ec1ee0ef8083fc1ee0df8083fc1f60df8083fc1f60ef8083fc1f60f7fd07a83b41bb0107e83d41bb0107e83d41dbfa0fb07a83b6020fd07d8376020fd07d83b7fc1f60db05dff83ec1d60bbfd07d836c177fa0fb07582effc1fa0fb05dc041f20f5074c041f20f7074fc83dc1ea0d9f907b83d41d3ee0e706b82dffc1ee0d705bff83dc1ce0d7f907b835c16ffe0ef06782bfbc1ce0cf057ff83bc1ce0af,0x916090108ec08d708c208ad08980883086e08590844082f081a080507f007db07c607b1079c07870772075d07480733071e070906f406df06af067f064f061f05ef05bf058f055f052f04ff04d004a004700440041003e103b103810352032202f202c3029402650236020701d701a701780149011a00eb00bc008d005e002f0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x1e00ac03800b0027f009e03c00780279809e02600780275c09e0170078027e00980380060027fc0fc04801f80f8010fc07c02400f80780087e038012007c0300043e01c009003c0180021e00e004801c00c0010f806702400f004e0087803381200700270043e019809003c0130021e00cc04801c0098010e006602400c004c0087003201200600240043c01800900380100021fc0ba04801f8074010fc05702400f802e0087802b812007001700438015c09003000b8021900ae048012005c010fe05602400fc02c0087802a012007001400433815009002700a002180090020008c021fc09e04801f803c010fc04f02400f801e0087c027812007800f0043c013c0900380078021c009e048018003c010cc04f024009801e00857027812002e00f0042b013c09001600780215009e04800a003c010fc04e02400f801c00878027012007000e0042b81380900170070021fc09804801f8030010fc04c02400f801800878026012007000c00433c18a0c10278114083c506271408901040ff81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f28197840c3be05fdd02eed816f640b3ae057,0xd7d0d410d050cc90c8d0c510c080bbf0b760b2d0ae40a9b0a520a0909c00977092e08e5089c0853080a07c10778072f06e6069d0661061805cf0586053d04f404ab0462041903d00387033e02f502ac0263021a01d101bb01a5018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0xfe05702780fc02e00f7e02b813c07c017007be015c09e03c00b803d5c09e03980b803de00ae04f01c005c01ee005702780c002e00f6702b813c04e017007b3015c09e02600b803d900ae04f012005c01efc05602780f802c00f7c02b013c078016007bc015809e03800b003dc00ac04f018005801ecc056027809802c00f5702b013c02e016007bf015009e03e00a003df00a804f01e005001ef005402780e002800f7002a013c060014007b3015009e02600a003d5c0a804f00b805001ef804f01e004601ece04f013804601ecc04f013004601eae04f00b804601efe07802700fc07000e7802700e607000e7803801380700300073c019c09c0380138039980c004e013008001cfe05d02700fc03a00e7802d813807001b0073c015c09c03800b8039800ae04e010005c01cf005602700e002c00e6002b01380400160073c015009c03800a0039e009e04e01c003c01ccc04f027009801e00e57027813802e00f0073f81e009803f01c0031e009803981c0031fc0e004c01f80c0018fc07002600f806000c7803801300700300063c019c0980380138031980c804c0130090018f006002600e004000c7f02e813007e01d0063f015c09803e00b8031e00ae04c01c005c018c0057026008002e00c7802b01300700160063c015009803800a0031e0098038008c031e009e04c01c003c018cc04f026009801e00c57027813002e00f0063e013809803c00700319009c04c0120038018f807001e00c0013fc06701f009c013ce05b013806c013f805701e005c013,0x11a4115b111210c9108d10440ffb0fb20f690f200ed70e8e0e450dfc0db30d6a0d210cd80c8f0c460bfd0bb40b780b3c0b000ac40a7b0a3f09f609ad0964091b08d20889084007f707ae0765071c06d3068a0641060505bc0573052a04e10498044f040603bd0374032b02e20299025d021401cb0182013900f000b40078003c0000)) else (if page < 12 then (0x67033016c04e02600db801740b603000e806df80f805701f00f002efc05701f00e602efc07802b80f80700177f038015c07e03000bbf01c00ae03e018005df00e005701e00c002ef806702b80f004e01778033815c07002700bbf81980ae03f013005df80cc05701f009802ef806602b80f004c01778033015c07002600bb381980ae027013005df80c805701f009002ef007002b00e006001678032015807002400b3c016c0ac03800d8059c00b6056018006c02cfe07c02a00fc0780147e03e015007c03c00a3f81e00a803f01c0051f00f005401e00e0028f807002a00f006001478038015007003000a3f019c0a803e0138051e00ce05401c009c028fc06602a00f804c01478033015007002600a3e01900a803c0120051e00c005401c0080028e005b02a00c00360147e02b815007c01700a3f01580a803e00b0051f00e003c0180047f80ce03e0138047f00ce03c0138047e00ce0380138047f00c003c01000479c0b602700d8047f80ae03e00b8047f00ae03c00b8047e00ac03800b0047f80f804f01f00f001efe07802780fc07000f7e03c013c07c038007bc013c073038007bf01c009e03e018003df00e004f01e00c001ee004f01cc0c001ef007002780e006000f78033813c070027007b8019c09e030013803dfc0cc04f01f809801efc06602780f804c00f7c033013c078026007b3013c073026007bc019809e038013003dc00cc04f018009801ece064027809c04800f7f030013c07e020007bc018009e038010003dc00b604f018006c01e,0x1197114e110510bc108010370fee0fa50f5c0f130eca0e810e380def0da60d5d0d140ccb0c820c390bf00ba70b5e0b150acc0a830a3a09f109a8095f091608cd0884083b07f207a9076d073106f506b9067d0641060505c9058d054404fb04b20476042d03e403a8035f031602cd0284023b01f201b6016d012400db009200490000) else (0xcc027b009d40275803c0171c04e007b803c00f1404a0058a00d002c500480163005cc0171801e3002f002f6a3abf40396f16381ec2357ff03f01f007e03e01e3f81f80f003f01f00e1fc0f807801f80f0070fc07c03c00f80780387f03e01c007e03c0183f01f00e003e01e00c1f00e003c01cc0c1fc0f007001f80e0060f807803800f00700307e03e019c07c03c013bf019c07c039813be01c00ce03c018009de00e006701c00c004efc07003300f80600267803801980700300133f019c0cc03e0138099f00ce06601e009c04ce006703300c004e0267f03c019007e0380123e01c00c803c0180091e00e006401c00c0048e006603200c004c0247e03e018007c03c0103c01800730380103f81c00c003f0180081e00e006001c00c0040f006703000e004e0207803301800700260103381980c00270130081f80f805d01f00f003af807802e80f007001d7f038017407e03000ebc019c0ba0380138075fc0cc05d01f809803ace06602e809c04c01d7e03e016c07c03c00dbf81e00b603f01c006df80f005b01f00e0036f807802d80f007001b78038016c07003000dbf019c0b603e013806df00ce05b01e009c036f006702d80e004e01b70033816c06002700dbf01980b603e013006de00cc05b01c0098036,0xeac0e990e870e750e550e340e150df40dd30db20d9f0d8d0d7a0d670d570d3f0d270d0f0cf70cae0c650c1c0bd30b8a0b410b050abc0a730a2a09ee09a5095c091308ca0881083807ef07a6075d071406cb0682064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 15 then (if page < 14 then (0x77034819f2811404bb40ca025ea06d032e903280979808f5808f981af3808f9819f2808f9819738197d816c037740b601bf605d02df702b805fb81640afd40ba055ba055022d902a81179815ea804f98157d0168077e810407b0407a01dfa03d01dfa03b00efa03b016c101e80efc80e4033e40820398203900cc101c80a7c80e406fc80dc033c80dc05304072037ea015ea0259402bd407be8057a80e7900af2025ea033f4067c80cfb01b80cf280b404b6809400b94052025a404a005b4052025cc0475808e7011ca023aa01d00ad500c80572015002f4032015,0x6d706b60695067406530632061e060a05f605e205ce05ba05a6059205710550052f050e04ed04cc04ab048a04760462044e042e040d03ec03cb03ab038b036a03490328030702e602c502a5028502640250023c02290215020201ee01db01c801b401a1018e016e014d012d010c00ec00cc00b900a600930080005f003e001f0000) else (0x5e82ec13b7a0bb056e082f4177f20c105ce082e4133820b9054dc82dc133720b7054e082e416fe80bc05c02c8148094f504afa82969412bea0b9b904afa82cecc12b660a5bb05b82cf9415a0a5e50548296b41520a5d504e82567412a0859d04c82572c15608bab04d822f2c11e08bab047822e6c11e08bcb046822eac11a08b9b046822e3c11a08bc7053821f1c12e087a704b821e9c11e08797047821f1c112087a7044821e5c112087c504682169411a085c50448216541120858d04482162c10f16085f207502af903a8197e81e40ebcc067ec0e7dc0e7bc0d602bde06b025fb03781af681ac057ec0da06bde06d035ef033809f4819c04fa40ce047,0x7ef07cd07ab0789076707450723070106df06bd0674065f064a06350620060b05f605e105cc05aa0588056605440522050004de04bc049a047804560434041203f003ce03ac038a036803460324030202e002be029c027a02580236021401f201dd01c801a7018601650151013d0129010800e700c600a500840063004200210000)) else (if page < 16 then (0xc105882780e002c014007ac006102f01700b00500107803301820a1038017403c01d00c5f810007f03d01d80bc03eb802000e206c03401400616803801a40cc06402400a2e008003881b80d804f02680c37817c0a004f826812dc20de06e03601a00c1e28134093ea0e506afe83d41abfa0f5072fc83d41abf20f5072fe83e41ebd60cb055fd83ac157de0eb055fd83bc1d7da0eb055f683ac197f60ed075f783b41d7ce0c7053fb839c14fee0e7063f7839c14fee0ef073f4839c14fee0e9073f783a41cfca0c5052fa839418bda0e5062fa83b41cbd20e5062f5839fac1cbce0e5fb06d832fec1be0dbfb06e836f7c1ba0dbf706b831f7c1ae097f706f835f641ae097f706c835f5418a095f506a8317d41ba0d5dd06a8317641aa095d906a8317741b20d5db06bed83575c1abc80d4066032018a084bd0568277f41820bdc105e82b7f417a0bb,0xa4009ea0993092308cc0875081e07ba07710728070506e306c1069f067d065b0639061705f505d305b1058f056d054b0529050704e504c304a1047f045d043b041903f703d503b30391036f035a03450330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000fb00e600d100880066004400220000) else (if page < 17 then (0x710075c405b71006ddac1fc07eed60fc03e73e38bf14376f0236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bfcea261cc024cc9822ec5c21ac341fcff03d1fc8797ba0d374c192df42d3aa808604200180093ac200080bf02000fe07a03b013c07db80c104e826813310038813405e02000880380194004001c408203e01e00e00400118003841820be05e02c01331003881840520200088038011cc0d6064031c10d0007c83d81ca0c505c7141980c804e0240038010f1070830417c0bc05802667407a01f00f007602a00d4001820be05e02dc140040c105f02f0170081018ff03c01de0ea073033b8a0e5066f141ca0c9ce04f024011e08a04347809e03e010007c0340168f01640ae03e010007c0351e02f016c07c03b010007c02d6004001840b804f026808003fea0e805802a414d7004001c40d806102780c005fc50668327d01820bb05b82901290106082780fc078030007a020ff06082780f006000f5e01f00ec04001f00e805802800c80830415007c03c01800517003c81c40dc06803081400611e02f00f804001f00d005ac008003081780b80500104b80dc03e01800bc054026,0xdaf0d990d830d6d0d480d230d0b0cf30cdb0cc30cab0c930c7b0c630c4b0c330c1b0c030beb0bd30bbb0ba30b8b0b730b5b0b440b2d0b160aff0ae80aa90a840a2d09f1098d091c08c50861082507db0784072e06d70680063705ee05cb05a8055f050804b1044d03e903ad0349032602dd0286022f01c00169010500ae00570000) else (0x1fc0f807b83981adf80fb077837f901a80cc06402d01580a80220097203501980c8022009002800c004a381c80d4066032008b901680ac05401100480140060025bc0e405a02b01500256903901680ac05400951c0e405a02b01500251b03901680ac0540094340e405a02b01500250903901680ac05400951c04401200500180090901100480140060025e40e803c01c00c80480148c81d007803801900900294103a00f007003201200523a07401e00e006402400a4321f983401940500257a03a505f02f007c03cf287420bc01e74037505c02c8070032e906f60b20196f435105800c22e10cc1b0058d4064e0a40126362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a80146482fb05000832617e82680353089320ee03765e31a8300081978c6a0ba01d5f82d304b005a7513041e8074e046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04e0072d415fc130018b4811c00ee7c715073019b961c5c1cc066e587030720193811b641b405adb06af06a0153581a1c19804ced473f07903c00e4070eac74107801c3ab1cb41d406aaa808a0420028009550114086005001b441974190048ed20fc07c01f00f1dac1f0078ed474107901cbb41cfc1e4072eae0f203971419c040e28338181c50270103880ba,0xed90e9d0e6e0dff0d900d460cd70c8d0c430bf90baf0b650b1b0ad10a870a3009d90982092b08df08940863081807e707b607840753072106ef06bd068b065a062905f705c505930562053004fe04b20480044e041c03f803c603940362033002fe02cc0280024e021c01dd019e016c012d010800d600a4007f005c003900160000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x220071030810403e0110070032740ba03d00f807602a00d4001e20ee0760340153c50328136740ba01f00ec07202a00d71008203fe806ed03501980c9c08d63c80cc064031412be20e406a034419e0c504258010006102c013c09202000ff141f80f806603200f8078e406a033018a0a904882275813c09804b821bb41d60b0057829811ddc0be05802bc15408eee05f02bc1540a604766027012008d0450213901680a8037011006402e00a0025540050018009bc0ce05f02dc1620ab050027c134090fe070037c1b40d60674700c205501d807c03bb80bc050027413408cee06f033c19a0c6047013a800c0038810407c03c01c0082aa0214014006fe07d03d01e409e04d01f00f006f920b0050024411c08cbc05802b41540a40466602b013808f0468213401900b0054028013009104602134018a0b0050024410bdac2020c103e01e3880c105fee02f014009d04d0217c81d40e405b82a414fd58e06071037819005f7004001c40dc06b02680c00237004001c40dc06802680c2f808003e81d00d805c01e4e0170088024010007802800c004eac70303881bc0c804ffc07c03d81a80cc06402d008afc08003f81cc0dc03eeac71707503980e206f017ea83341780a004e8233ab1c0c1c807903881a80d39a0c90520264118085dd86afff077036c1a00cf066831809dd042020f206081f80e4070dd86c302f813c03fd00e2e06f02780be000fa07a03a01c40dc06c03400f00610007f03d01d80bc03e010007c034016e706382e01600a9052554042013c03e00f0025c02c01520a4047821f7019a0bc04e826810bc00df06d035819c09eea06d03381980cbea06d033019608ada05d027813608a,0x135212ee1297124d122a11d311b011711159111d10c71063100c0fb60f7a0f310ee80e9f0e560de70db50d380cef0ca50c5c0c060ba20b700b010ab80a6f0a2609b6096d092e090b08c20879082d07c90772071b06ac066005fe05b4055b051204b90470045803f5039c035d031e02a1022401db018f014600fd00b40078003c0000) else (0x10007883b81d80d00584001e20ee074034016190098048022410c084d805c028013209404460028413c09c04c02438014209e04e02601210007f83d81dc0de05f4001fe0fa077037817d0007f83e81ec0de05f6f02f814009f04b023af814009f04d025811dbc0a004f826812c08ede05f028013e09a04763029812c08e044021ee01600a90530290111d00b805802a414c0a4f807803a41cc0e40645402601200890430213c01c00d10670330191c00d10670330190090f007003441980c80487e03c01da0ea0720333b01780b00568290119d80bc05682a814808ccc056024011a08a0427803b41d40e406602b36018209d04c8223c81de0e907202aff41f40f906e0307b01820ad0548232000fd07d03b01b9dac2000fa07b03b81bc07ee2832410b1803a81600400190047141e00e006a82400a3c506a82b812002e00855400f804401e004d620d5030817c09fe00cc06401840a2011bf02000fe07a030815c07c037bf02000fe076030816c07c03b8e00ec03e01d00c8033a01c0ef008003c81d00e206701bcb807c03701800bc054011003ff03c81840a003700f80663c03e01b808003e01a008801fc41ca0b705782a78a0b701bfe83841bc0dc0680304141700a004e826411e087d805c028013209604a74037681c40de064017db024006c010fd07d03c41b80cd060c001820be058027413355005e01f0078012000fd07d03d019a0c505e6082c415209e0170078021c4059f1417603bbc02000fa07903b01a0071fa0f5066032018a084be05b028013e09a04c0238116016,0x11e5119b1151110810bf1076102d0fe30f990f4f0f060ebd0e740e2b0de20d990d500d070cbe0c750c2c0be30b9a0b510b080abf0a760a3a09fe09c20986094908f008cd0883083907ef07b00771072806c40660061605fe05a7054304ee048a044e042b03d5038c034302f702c8027f023501f6019f01490133011000b900700000)) else (if page < 21 then (0x11802c00e004001900a00223005801c008003201600a46007002000c80580280088e00f004001d00d00500191c02e00f004001d00a003220050018008002200c0047703041760af056823b141780b005682a810bf20f607283601920b8b805002741320960447082f813e09a04b023b701780a004e8268129b80bc04e826812808cce057024011e08a0437f02fc1740b6057027bd81bc0d806b831812d0007083781b80d005070030014209c04c0243701780a004e8250119780a004e826812808c8083f81f00f00700302020fe07e03c01c00c08083f81f80f80780302020fe07e03e01e00e08003f41e80ec06e02f3801800a104f02601215c09e048023c114086e805c02a414c0a40447402e01600a90520223d81dc0e8073831814d46033015809c0470035180cc04e024011c00d0007c83d81e80e805c4001f20f607a0360171f20f607a03a01b00b88003e41ec0e806c02e3e81bc0dc06d8328135fe0fa07b03b81bc0be8003fc1f40f6077037bf41f40f407603701790007f83e81ec0ee05f4001fa0fa07a03b01790007e83e81e80dc05e7c03801b20d606a0323801b20d606a0320131700a004c82581280889401a00600290130022f008003c81d80d0058e006e83681a80cc04e7e03741b40d40660273f01c00dd06d0350199f80e006e835019809cde05f027c1340960475f02c015e0aa053023bb817c0b005782a814d0007883b81d80e80684b00d803001680a80190007083781b80d80504001c20dc06c0340141b00b804c8258128088d805c02801320960446802c01400910470223401600a00488238119a00b00500244118088,0x12a9125211fb11a4114d10f6109f1056100d0fc40f7b0f320ee90ea00e570e0e0dc50d7b0d320ce90ca00c560c0c0bc20b780b2e0ae50a9c0a530a0a09c10977092d08e308990850080607bd0774072a06e10697064d060305ba0571052804de0494044b040203b90370032702de0295024b020101b7016d012400db009200490000) else (0xf807b83981ac0b6ba04f027013608afe07e03ec1d40dafe07d83a81b40bada04f027013608afc07d83a81b40bad605b027812e086d605b026012e086d404e026012a084fc07c03d41c80d4e2033c09f8005002080f8078038018008002200c0044001e40ec07403081780b005001c0082000fa06102f014004001d00a00323c05e01f00dc04001f00d0066c008003881840bc04d0100076e80f404f01d80dc03e01d00cdc00e2068030813c08202fbc02000f207603881940717804001e40e805f02b80e2e008003881b00d004f0184600c205701b80800320148c00dc04001900a004400f6003e818409e04d020807e3807b02d80f004001d00a6803241820a9050024411d7c03e81e80e807103080b73c1920a604b023811008784012005001000480180096e03f01bc0d406602700ba90058028012408c0440045e010007903b01d00b0038bf02000fe07a03b01b807d7c04001f40f407403600f2f808003e81e80e805c01e5b80fc07003781a80cc04e9701b807c030017809801d0c02600b003800d005001210048014006001200600258010006102f01600a0020b002000c205e02e01600416004001840b805802800825806c01e00c005a02a0124b00d803c01680a804800c9600f006002d01500900192801c00c005202601200225806c01e00c005a0240065e010007903a01a00b0038bc02000f207603a01a00714c03601700a004d0250032fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc0540260075c010007103701b00d0050b802000e206e03401400617004001c40dc06c02800c23c03e010007c0340160074b807c03001780a804c00e9701b807c03001780a801d1002800c0040011007002220030010004401c00c0044400a0030010004401c00c,0x151414d8149c1460142413e813ac1370133412f812bc1299120f1192112210be105a0ff70fa00f490ef20e9b0e440ded0d960d3f0ce90c920c3c0be50b8e0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000))) else (if page < 24 then (if page < 23 then (0x4b809e03e01800bc0540269401c40ca03801800a404d1802c00dc04001f00c8022f808003e81b00b604d01ddf010007d03c81b00d603b8e017007801f00e80640191c02e00f003e01d00a0032800c004001040760370185f010007d03a01c40d603bc105f02ec1520a004881025803c01800b4054011002c7007802000e80680220058f013c08203700f80680337804001e40ec07402480e2f207603701a00ce0460134ec0f406e03601ac09402abc81d80bc05802b811802d3703b01780b0057023005a7607a02f01700b604a00d5fc0f406e03601ac09402a8c81d00b805802a81100291f03b01780b0057023005a8207403601a00ca0440124700b803b010007c03a014ff07d03e41dc0c105bfc83c41dc0ec06082a6000f107703a01a00ad8c016003e019008801e000f10770324152091e805c02c01520a4043de02bc15a0a9046022f5418a0bc0500274135e20e10628304122085fe07e03e01c0081020dd82c015a0a4048822e5806c01e00c005a023b805682a414c0910445f00fe07d0388194077b00c906082a413a099ec05e02b41520910467283341780ad05502339c1700b005482901116e0b00548290132087e203e41920b00548266800bb0400104076020de06082dc13e0990476082dc15e0aa054823a000c105d82bc1520408d016803c01c00d802a4c06601b00a004e006f107382dc15a0a9f206f83741a8097f106682b415209ddf04f027013608afd06a828013a09ac104e826412c088b604f026012e086fe07b83981ac0b6fe07c03dc1cc0b6e605702a014e086ea05702b015608aea05d02b815608ae605b02b814e086e405602a014a084,0x12e3128c123511de1187113010d91082102b0fd40f7e0f270ed00e790e220dcb0d740d1d0cc60c6f0c180bc10b6a0b130abc0a730a2a09e00996094c090308ba0871082807df0796074c070306b90670062705de0595054c050204b8046f042603dc03920348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x1c08d5e07902d01640331e02f00f807602000f807402d0007083781b00d00600278130090be02000fe07d0360170077e00c004001d00d005002200e0060023f41c20de06c0340141c20db05d828013a0949401c40ca03801800a4011c408f01fc0b602000f80677601680ac054d620d702d0153a003800d40660320182fc03a01ce0b805b82c015a028d5e0e006a017c0a804f00fe3605b02b806c02ee280e00307140720192fd82b805d8dc180040d120ce02768906601335703300997e015802cbf00a80146ae067013b2e030008197017403ac680b601b63405700bb430320091bb01b40d602d015ae882b015002c0145fa05602a0058028e2c0e407001900c1a1c19c0cc027013358033819804e02670235784600c205a01b8080032008e205f823c08003f815c04001f8003f41e80db05d82763c06102b80f806e02000f806a30058014807c032016008f0235781680ac054e046c306a81680adc08d5e0d702d0153f01e00ea07202f01600ad0550292f808003e81e80f205c01e7f03e01ee0e606cec032418209d04c82463803c01000740340190066b006702b809c02ee284e80f403e01e00ec06e01ab604001fc0f407603700f8070037019009aaa047807c03700f806803201100247807c03700f80680320110077082f013a09a04a02338a0cd042cb009a03c01780b4054029e20304083fe0fa07b03b81c20c105f4a00e206701b80c00520248003c41dc0d0066830415bc506082dc1640af053025af808003e81b00c205501e4001c20de0680324182099,0x11b5116911051094103d0fc20f790f300ed90e820e500e1e0dd20d6c0d130cd40caf0c8a0c650c400c1b0bf60bd10bac0b870b620b3d0b180af30ace0aa90a6a0a2b09ec09ad096e092f08bc0858080e07aa0753071406d50696062605cf0593054a04f304b4045003c6035302ef02a60283022c020901b3015c010500ae00570000)) else (if page < 25 then (0x55400c8044014009db06682ec13a0940466362e883b017602e01600a358197438a04c0246ae0e28130091c407c832415209d04ce3407602ec05c02c0145c010007d03881b809a030008ec032417009904b0217e41920b005482901332c036013407803001680900232801c00c0052023004554088013c09a0300100064023d00d5e17e03f81f40c8054027810407755009a011006801a3005801c0080032013f207801c80e005a02b015002400a0030013a001c80b405602a004801400600258010007f030815c0a002000cf40376808e3807d02d80ec04001d00cf3e376c6007002000c804c0117c04001f40f406903280f23005502480e0040019008dd82b414009d04a022eec15a0a004f827410b7e04001fc0dc06b02f00ec06f7c03f81f40d806102680eeaa013c02200f0024700c204d01e008003a0140064001840bc05002680f004001d00a0032aa04400a004f02280c00400110067b02ec1700b7053027c06dda8d5e06a03301933019006a03301900980488003081780b005001c008003201600a4d816c03e01c00dc04c013b002000fe06102d816004001db002000fa06102c0134040011e806ed03f81bc0c804faa802f008803c009abc1c006002d01580a9da8d5e023e046af009f0235781ce2005002780c0052020008801fb51c0e3c05e02780f804001f00b00465006802480c0052026008f6a03901a80cc06402d01580a9ac40b405602a6b103f81840be0548003081780b8050018008002200e00670235781fc0be054027ff83e41e20ee06803241611e02d813c07c03b010007c01dc08d5e06102f815009f1002780c00400110060023811abc0f206102d01663c06102d80f807602000f803a3c06102d80f807602000f805b811abc1c005f02d015003ffe0e106e03601a00a0,0x147f144013f7139e135f132d12e31297123311ea11a1113d10f3108d100d0fce0f840efa0e870e230dfe0da70d8f0d450cee0c970c4e0c050ba10b4a0b0b0aa70a2a09b70961092208cc084f07f80794073006e406a506590634060f05ea0586056e050a04b3044d041b03dc035f031302bd0259020d01b6016a010600a200490000) else (if page < 26 then (0x2000c205802680f003a014008fd03a01c40c205e02680f004110028008003a011007002c0111c030816c07602000e80525003801800a404c011002df010007d03c81ac07602dbe02000fa07403580ec05b7804001fc0f207403400de8007d038810407c03801000477018209d04c82337601fc0be054027cb00d804501e00c005a00580030417c0b8058027412300070830417c0b80580276000f907b03a01700b00548222c008003081780b004901000462004f02480c005e02000c8047d01780b805902b4132085fd07c83941aa0c9056c6007002000c8058022005e203e4123c403a01840aa03c012007c033c08d5e1c40bf02000fe06e02f015007db00b804e8264122088d620f00386e02f013a09a04a02475881a80cc0649701c40dc03e01b80bc05200ee201b80d802f01680a71c15c0a8053d540148064014009eae6b1d62023d62013eac70303e81c40da066e203f81f20f203e8082f808003e81e80c205501e4001840bc05702800dc04001900a5001c00c004001900b005002200e0047c839c16e0b005482938807f03e80832f071018009c02000725c07103700f806e02f01500a71b174415c0a801b809eaa047007602d015808003a01a00363405702b007602beac7030e203e01e007f03ed7e04800431a030416202e0166340e203f01e00a901700b38810107c83a41820b10548253880f90608274132087e201fc0ae0260100064028008d620e00305540148044014009e2044410007f030816c04001fcd05e02c015a0aa05266832415a099042fc839c1900b0054829013009004270235781fc0c205f02a5c010007d03881940a004901863406682ec05c02c01475638181fc0e206f0324600ae04901b8080032008,0x13ba135712f51291123a11e3118c113510de107a103e0fff0fa80f510efa0e960e320dce0d780d2f0cd80cb50c510bd10b880b630b1a0ae80a840a3a0a0b09cc09b4099c0984093808ee0897082707ab0762073206e60682063605c30584052b050604c7046e040a03c0035c033702f80294024b020f019f015300ef00a300570000) else (0x5d828013e09d0460216f007d03c81d80b0041bc01fc0f2068030815f8810007883041700ad8c016006e01f00e80672418a0c104e826412d1c02e010403a01a00cf3f07f03f00fc07ce7e0fe07801f80e1d041e00c00380102e9027012001c0087101e409f04e82472f03001200400085d204f024003c010ba4098048006002174813c09800f0062e9027813801e00e5d204e0260038018aaa0fc05701f005d5541fc0ae03f00baaa833018004c02073f07e03c00f8070e820f005401c0051c407e8384182099e203e41c20c104cf0035416c06001b74030415a0a90534001fa0e50668277c81740b6059f101c20c10585d02d8166032e060238f833810007f03901b80c805e02a014009e04d01f008802400ebf04781760b704001fc0e204f01d80dc04001fc004001fc0ec06e02f010407c03c01c00c2d810007f03b01b80bc03e01c00dc064016c004001c40dc06c028010407c03c01c00c2e807c03b01800b4054024010007403400c8003881b80d004d01f00c005e0260074001c40dc06c02800f806002f013003bf81f40ec071037014009a03e01d80c2000fa07a038819407803801800a404de807c03c01d80c005e02a013006801d2808c02dc0d003701800a40400190044001f40e806c02e010406e02f00c80467412c03d00f807603001680900177809402dc10007903280dc0600298003881940a004d01c00c00520268083b01b80c105d82b413a08c01ddd00f0076032017808003e016005dd02000f404101d80dc06002a0104400e2061018008002200e0045f810007f03b01b80d603e01dcb807c03b01800bc04c011005d0017608002080f8076038008fd03881a007603701780b405310038818406001f00880380192e037010407c02f015004401dc80b4056011006402a00a0035fc10007903b018406e01f00cc780bc03e01d808003e01d0077101c0080038818006002f00fc001f40e805b01d808003a01488013c092030014808002200e,0x166f162615dc1592154814fe14b5146b142c13ed13ae136f133212f312b41275123611f711b81179113a10fb10bc107d104010030fc70f8b0f4e0f1f0eef0ec00ea80ddc0d440cba0c300ba60b1c0a9f0a2209a6092908ad082f07b2074106d0066005ef057f050f04ab044703e3037f031d02b9025501f3018f012b00c700640000))))) else (if page < 32 then (if page < 29 then (if page < 28 then (0x3811abc2c008003081780a004d0100066000fa07a03a01840b004d01e0080023b80bc03e01800bc04c02000f805801dc80c805a02b015005802801280480090007f038819c0bc03701800bc055c40be047010007d030809404001da003701800bc03e01900a00440115500a004f01d80c003a0190088027b51abc2e008003f81c409a029008d5409700f806e02f01500a4022004e205e023008003c81840400190044001e40c205e028012405202000ce001e40e206e028010407c03c014c001f40f407403881b80a002d008c0010407603801780b404802000670036819009802e01600ac0155500fa07102680c003a019008f4037687100fa07101780b4053550250030014809803200a00368607c82c01520a600c804401300079038812406002901000665c07103380f806e03001780abe81840bc050020807402800cc802c014009402400a0030013e81c40dc068030817809a020fa07403881b80c204d01e00c2c208003e81e80b802000e806a6c0b602080ec06e02600b7903701ac0bb0500274119c407c83c819a0c104e82665806c01800b404801d008dc01000710328134052011e203c819e0c1056827c13be00ce03801a80cc0640276340e203f01700710188046c008003081540a001d00cfc83b81ce0cf06482dc1531c02e00ec04001f00e80323803b0100074028011005ff83c41820bc05b82c0081c509b01d808203b01b805b8811e020807c0340190075e010007f03c81d00b003788014005a02000880380117c04001fc0fa07403600ee3c06102780f803e016008c600b0037010007c032014bc02000fa07902c015c06f7c04001f40d806102d80eef808003e81d00c205b01dc600b005701b80800320148f017808203700f806401dec0ee073833c1920b7054df010007d036015403b7403880f204e8078021b00c905b8280132087eb06682c015a0a4045dd82c015a0a404e822f880f2070835013a099cf06082dc15e0aa054fc835c1760b704f80dafd169c1e00a803800a3811abc0c205f02a007e3006102a80dc03e019,0x177e16fe168116051589151914a8143913c6135312e0126f11ff118f111f10af104d0fe70f810f1b0eb50e520dee0d8c0d2a0cc80c660c020bab0b550afe0aa70a5009f909a3094a08f3089d084607ef0799074206eb0694063d05e6058f053804e1048a043303dc0385032f02e502990250020701be0174012b00e20096004a0000) else (0xff07e83d01b80c105deb032e871410b780a004e826812808003081780a0030010004401d8d8bf20b6057010407f740b6057010407f7c04001f40f407902681140797804001f40f206802c00e34419a0c505e02c015a0a4cd06583141780b00568293441920c505c02c01520a4c680ae0560104063920c505c02c01520a60527402e01600ad0548222000fd07603ac1b80b00568292000c205e02680f003a019008f030bf05f02f00e403f81f40f207203201780a804101f00880252c028813408a03c01800b405310038814005201f00c804401d10038814005202000c804401d0006082f815a0a90206b032e87140c2051027c700b802000e8068019ac0cba1c502ac001c20dc06c0324140091a002000c204101f00e006001d8c016007002000c805000fe80bc05b82c815a0a904a4001fa0fa076038419bc407f83841820a08c01e40aa037010007c033f80f007002701020600208073701b40d0067033418808c0457c03801b20c804c6683041740ae05682a412208ab882000f206802c010407c0300106b032e87141ab3a05d01bc0d603e01e00ec06555009e02f0078012000c105f02e015a09f048f403981820b805b02b815a0a9ec06082b41540a99b02d80de06701f00e006e0328003e41ec0c906282e01600a9e8070235785f810007f03701900bc05401f00efa01820b805682a40dc05001f00c005e020008803ae008003881940a00450186af0b803f8100071036014008a030017f7034019e0ca063030411c041c680b6057010407fd001c007103781900c002feac7030b802000fa0710370140060029c680b605702a004ffc0b6057027808203ffe05d02b813c04101ffc839418a0b805b02c015c0a9d505b0260082039c505c02d81600ae0548217b51abc0fe07103781935783f80e206f03200be000c105f02e015a0a905071507f03f00f807103780bf4419a0c506082b4153cfc1fc0fc07903c0102041e7e0fc07802040fe041,0x1650160715d5153114e514a9144513ee1398134212ec12ad1257120e11aa1147107910150fb10f4d0f030eb70e6d0e3b0de40d800d290cd30c890c4c0bf50b920b2f0af30a900a1f09ed0989094a08f30890085407f0078c06f2064e05f70577051404d5047c03fc03bd0374032b02c8028c023601ea019e014700ee00a5004c0000)) else (if page < 30 then (0xba45a90115d22d3827804401eff07903c41de0e4f2077839019e0afbb04f826c10c084f207503981c9c507e033019009c02080f758033815c07f03881bf641aa0bc05c02c8149c20d5060827fe01e00e406402e01600a90520223a01900b805802b415209804802138a0fe06a82b80e206ffc07803901980bc05802b41560a4045ec030414009904b0252fd02b012004101880bf5887101fc0f807801f65c07f03580ec06e03001780a6e008003881b80ca0500184001e40ec07103701940a00380187a03041700b205682a4129ac40e700071037014009a03c01800b404800c8003f41f20f606c02e22004f02680c004001d008803bec1b60be05b028013e098047021ae008003c81c40dc05001800a6fc02b0150041018e3605b02b812003600f803e000c205e02e014007802000e80680291e02f00f804001f009d000fe07102080f80780380100047d41b80cd056828013b6c06e034019c0ae04601f00dc06402600cf02357817c0a804f00fc780c204f01f008003e01a0075fa05602a00e2031008df010007d03a01b009a01db002000c205e02e01400330007883b81d80c906282c2000fa07a03c81d80d806801e00e2f008003e81e40d005701c6ae0e2814409e011d5c1c506af102000c105076b076037018207c03c6b032e87141980c8e28330190098048006002174813009003081040433605b01d807c03b01c00dc04d3605b01d807c037013005b58197438a065d6065d0e281c40a204fbf81e80dc06b027813405a02ad6065d0e2814409e011d5c1c5072f5638185c01c808003c81c40dc04f02680c220050018007402200e0046b032e871400bf20f6072838418a0b8ff06b82f81700b7059026406daa0b6057010407ff40be05d82a813403adf05b02b808203f,0x1440141b13dc13a01364132812f912a21256120d11de116e10fe10b410370fee0fa20f560ef20e9b0e2b0dd50dbd0d400cf60c920c220bbe0b7f0b260aa90a5f09ee09a5091b08cf086b081f07c80771071a06aa0653061405ef05bf0573053404dd0491042d03d603a4035802f402a8028301f6019f016d012400c10085003c0000) else (if page < 31 then (0xc906282e01600ad054829a2005002680c005a020008803a000fe07c83d01d00e605c02dbb583f81f8081020fe83e81e20ec06e0306f81700b705902c01520a404380dbe41e20d506283041700a9fd070830417c0b805001038803f00fd54022807402200d0034001fa0f407583701793a05d00f807803b011806ba01820b705782a41492c03600f005a02a0120047c81cc0cd06082b415209d8f017806e02f010007c03200efe07c03dc1d20d6f706b830414009904a71017e0aff605f02dc14c09601b6b032e87141cbc40bc81a00600290100064011dac38810107903040f0020e2035c1700b1057828013e09ae2037813e09a04b023bc81e20be05b82bc1540a9e203e817c0bc047822eb012006c02800c005c012004fe07c83d4180011e202b813c07801700780216004001840bc0550280082e008003881940a0030012f1017e09fd620f803081680b2054e203fc17fd58e0606f032013c05fd58e0614e06701b80c805e028013c05602700775635783c00fe06f032013f58197438a16004001840bc0580278082000f9072835c18a0b8d604f026012e089a001e40c204101f00f0060020d6210106081f80e12c01e00bc05a02a00880163c06102f00f807601f00e805b1a02b813c04101ffe83c81da0e6056d5507f02700fc01cba009000879039819a0bc05682a41237481820a100f00700315541900c00240102aa83001500400145d004c0063b5169c0b405602a5d004f007ae802700390007903c41dc0e406803341600a9ff07903bc1c80aff207883bc1c80aff2073039019a0c105d82b4153e40ed073033415be40f1077839019f740b4e022,0x12c81272120e11aa116b112210b2105c10060fe30f970f4d0ef60ead0e560e000d9c0d600d170cf40cab0c790c150bbc0b580b0e0ab80a6e0a0c09d00979092208cb08a8085c083907ed075306fa067a063005f40590055104fa04960457041b03dc03b70361031502d6029702720233020e01e90178013c0100009d006100250000) else (0x3880c10580246fd17441580a8012c701fc0f004e02600fc070030816c07774823809e04e02600c205b01d808003d2e03880f805e02a013003ae9027813809800f0056000fa074030816c07c03b010007c02d1c02680ec04001f00e80535783800d406603201825c06e01f00bc054026008ff83e418204ef006702b812004e02080c7f017409c02080f78019c09e0480138082021e0067026012004e02080878a0fa05f02f01760aa04d5d204f0260120041010f403201700b0052026012008904265d0e283381980c80276d82f014009d04a0232e9027013006102080865c03e01800bc04600ee041c506703300c205f00ff1028004101e00c00418d8ba212805b02a00d003001780938185c01fc0f003601a008202fde05f028013e09a043f141fc0ce05081f809d97016604101f80bfb51abc0e4071036819805bc08d5e55408f04700c203e01d807c03a011e203e815e0ad04d7e83e41760b805902901297e03f81e80f206102f00f806f0007903c41d80e406802bc15bd80c105802b41540a4e506282f01600ad0556082b41540a40488232000fa07403881ac0760300168032f808003e81c40ca05c01e5f416e08003c81d00b003c01b80c804001900a7e836c1820bb04e8266000c205802a814007802000e8033880c105702b01500a00487101820b00506282e01600a90530217811abc23c06102a00f807601f00e805b811abc38811f03c81840b402600f8076d80ec05e02780f806e026010007c02c011aaa0fc06001f0081fa0f907b03a0183c407c83001380810308100039c507b02e016e0b2053025a000fe07903a01b80d005e01f00de000fd072837018a0bce060f003850018007f03c81040760370187e83c41dc0e806802c35885801f008003081780b40500107f03801be0ce04f71409a005c105c02b41520a60447101e20c105070303901a80cc064,0x155a152a14eb146d13ed1396134a12cd1276122a11d311a4114e111210bc1066100f0fc30f530f070ebe0e720e280dcf0d850d120cac0c630c190bda0b810af40ab70a6109fd09990950090708be084e07f7075f071606a6064f061f05d6055604d6044c040d03d1036d031602a6025c023701d3018a011700db00b8006f003f0000)))) else (if page < 34 then (if page < 33 then (0x1c407e83e41e40f1aaa0fc04f01f003dc0cba055507901a80cc064f206b03341760a004e82334015a0a9050024411dc407902bc15a091ba00c105080700317401820a100f0072e8030414201e00c7101fe0f907903c6e915541e009803800631b15541e00ae03800bb58033813c07f030817fe41e40da06c82675815541fc0ce03f013bc81c20dc06c03501a009f04ef101e40cd057828013e09dff07903841be0d4de05f028013e0960448212b412208d0436282a412208a044cf824411e084f206a033c17c0a004f8274109e40e106f835013f9e09f04782132415208a044e682b411a086cf048823c1095f8aaa012ff079037c1a809ffd07903841ba0d6cf057823c1095e0910478213c81b40d606a4502181098d8ba20f2072033c17c08e04200b8058028c6c5d1077026411c08401b00b8058028d8050026412c0888003e81e80e206e03601a00b8050d6214103e81e40d806802a0106f014009d04a023c11797c182041e283d817c0b805b82c814de00c1057024011e08402080c6000f207883b81a80d00628304152084ae04f027010804f00f007001e004ce06502b815409e04d02401180860427f83e81f20ee06f02faf008003c81940b004501c5e0100079033816004f820be05c02bc15a0a00205802800e006002000c805002200e0045c010007103701b00a00298003fc1fa0f807703ac1ac0be05b6482e016c0b005702b41520990434001fe0fa07c03781ac0be05b4001840bc05b02800ec04001d00a6c20e28352e8047013c09c04c017008203be204780c205b00f8066f008003c81d00c205701b80678808003c81a00b00290100064028008e203f81f80c105701f80c202eaa81c404001f40f207603400bc052011,0x13b9137c133d12e4128e1245120811c9118a114b110e10c21076102a0fee0fa20f3f0ee80eac0e560e270deb0dbc0d590d1d0cee0cbf0c900c610c3c0c000bc40b950b660b370b150a880a0809cc095c08f608ad0888083107ce075006e00663061a05c30579052304a7045003df036f030b029b0276021001c6016200e400800000) else (0x2740ba01f00ec06402d00d002e740ba03f81f407c03b01900aafc02b0120041018e340570240082031bc04a010007903380dc060029bb05802bc15a0a404671010007f03c81c40c20300148080032008e205e023008003c81a00c202000cdc010007103601a00c2030008f101f40bc05782741170007903401840bc050010006402d74013c0900308086e80278130090010dd004e0240082021d6065d0e281fc0fa079037013c076037ba009e04c0104043dac2f80fc07c01fc0b803bba009e04e0104043aa0c505e028013a08cfd07003381980c105f02f01700b0050024411c08cba00980480104043d58cba1c507f038010007d03881b80c004f01f00c2e80270130041010eb032e871419e0b005002641230007e83ac1b60cdf904e0240082021f904e0184082021f907b03941b00c505c7203301900c505c02801320880425d204f0270120041010dd204e0260120041010f101fe0fd07903c7fc1e40e405f02c015e0aa0476b10b003e010006102f014004001dcbe1c5020eb032e83f41f20f407903901600ad054eb032e83f41f20f407382c015a0a9e203d81d80cd06082b415209fba05540e204782300c1050816007c01c00b00478a0ff07c839019c0cc064030413a09002080c3880f2060027c132091ba00bb05b8244108041010807fc81a80bb05b8274132091e203c81e20af056f903b81c80be05b82c015e08e0425d0080030417c0b80580078039f60df06b0353601700a004c825011a08aba00c1050827806e01c00bf101e409f04e8267880f2070827c1337401fe0f206f835003d740130037011005c014004e203e41e40e106000472412208a044e783341600ad0500244109dc0de067832818c091042013bc81dc0e406082f815e0ad0470213c015c090038007c01e004f206a033c17c0b7050027c109f80f907803040820300106783241600ad0500244109e40e406782f81760b00578213c81c80de068033c19a0be05802bc10804e,0x166a160615a21563152414c0147713ec137b131712cd125d121e11df11a0112010e11088104910000f5c0f1d0e760e370dd10d940d580d1c0cd30c630c170bcb0b8e0b2b0ab80a930a1309a0093c08a2080a07c0075a070406c7065705f105c2056c051304d60499044d03f403aa037b032502c2025201fc0199014300ed008a0000)) else (if page < 35 then (0x1c404001e40ca04101800a6c00790308178092041008cb006002d0150074036015f004f01c00d4066032007aaa071023c01f00c80440137c04001fc0fa06502280ee5c07f02780dc05e029008dc00f20710360184052011fd066830415a09d03e0107bc1ce0b805802ac1520a4ed61c4078830415a020e2047803e019008802f5783800f205a02c8067b01760b005782b4149fa0cd05682a814808cdc06682b413a09a04a71028004101e00c00411c02e00ec03e01d00cdf00fa079030813405baa0c505d828013e09d8003fc1fa0f406d8277f81f80f804081c4083b80ad0500274128091be01f40f206c02e01075783f00e206d03300b7e81820bb05b82a80839a0bb05802b414808bee06082dc15e0a904768706601f40ba05600ec7007601d00c80440171c030816c07601d00ce002781300900308086f007d03c81840ae037e201fc0fa07101780b7880ff07e83e41e5820ad054823c109c407f83e41e40c1e7e0fe07c01f80f1d00c105682a4111cfc1f00f003c01c3880f20708274133d041f009e03c007aaa83c013c07000f55507802700e001caaa0f007001c00c1c4079038413e09dd5e0e00398183ec1ee0ef0724041f20f1008c001c20de06c034013bd58e0655409701c40c803e01d80c005e00e0024780bc037010007c03400ef605f02dc14c09f04380dafc15503880ac05400f806002f008e082ec13a099046022fb483f01f00810308106000f207603081780a002000c805bb587101fc0fc0105d0016809402400a0037101fa0f106082a6f008003c81d80da06501c4e80d605b01f00f007602a00ff603a81820ba05702b41539a0bc05802b41540a9,0x12f5129e124711f0119a114110ea1093103c0fe60f900f440efa0eae0e650e1c0dd30d890d3f0cf50cac0c620c190bd00b860b3a0af10aa80a5f0a1309c9097f093608ec08a20865082907ec07ad0771073206f506b60677063805f905bc058a055b052b04e1044703f0039a032702de0292022201e30197015a0103009f00490000) else (if page < 36 then (0x3ec1e40f107603901c20d006082c38812e08f01dc06002f010007c0230007903a01c40dc05802800a4023a00a0030014809003e019008803bc81d80e806102f01700b00410105f023808003e81b009a02000e803358197438a05e01d80dc03e01d00cdd01fc0fa04101d80dc06002a010554088014008a02f010004401e00cfe06102d80f807602a0100074033d00dda1c404001fc0fa03001780b7b01c00b403e01d00c8058022008fd07903c41c80e1066830415a07cc0028010407c03c014806402200cfe07d03c81d80bc05802080f80770007903401840bc05001000640110007903b01d00b002000c8058029c00b4052026010007402200e0044001e40e206502800f006002d0155f810007f03c81780b603b01bd540b0817807c03b00f80740237e04001fc0fa06e03380ec06f7e04001fc0e205b02780f8077ac438817c0bc01f40f20710327141ba0cd05802a0140098048c780fe04f01d808003e01d008d800f2071030816c0b005001055408e81b00c204d01800740233605b01fc0ce03801b80c805f55038812e09400bc05201100355409601b0076030016803000d780b803e01d807c03a0190077101e40dc06d030415209d04cdfc10007d036013404001d0067c03c010007c03a01300700326c0b603f81e407c03b01b809a000ff07e83b81c80de06a02fb700f807602f01680a401c00ca081a00920300148080032016f2072033c1820be05782b41098409e03e018007c02c0110047102fc11e04001fc0b602000ffd02d80f807602a0100074033c409e03e01780a804001100458028008003e019008803000ffc0fa07602780c005e02600ff1026c07902b80e004c01ff406082ec16e09f04e82178a0fe07803800de060027c6006e029010007c032005e203b819e0c105782b4033c408e82000fe05b010007f8a0ff07582f81760b2056c001fa0ec06e028013a09a8003f41f20ef07203241830007f83f41c80d406782faaa07102fa05800f8064023f20f2070834019a0c104cde010007f03c81840aa037bc02000fe07902c015406fc406082e016009e04e02623c05e01d80bc03e019005ef033c1760b7050027c109c541fc0f006701bc0c802f,0x18f61886181517a5173616c7165615e3157315001491141e13b0134012d0126111f11181111310a3103f0fd90f750f110eab0e470de30d7f0d190cb50c4f0be90b870b230abf0a5e09fa0996093408d0086d080b07a7074506e30681061f05c80572051b04c4046d041603bf0368031102ba0261020b01b4015d010600af00590000) else (0x38a12d08003c81e00e406082f81780b80540278138098038018409a04802080ec05a0209603901980c105782b01500a104882100e0061026810407602d0155fa09603c01580a804e01c009a04101e00b405401c8e03c013c098038018409a03b016808003be00e006703301740b604f02701300700300106000f107203141820be05e02e01600af0540244109c20c9050026412c091fe07801c00c205f02a013f5785801f80f006a02000e006102a013c0920450107e03c01c00c004081fc081d00b00548298111f20f607a03a01b00a9ee07203041600af054827c11c084c6c5d105702b0082031be05d02ac14009f04e025811d74023009c04c00e004001600463605b02b815804101b00c72f02e815804101ed0010006102080f807803000ce5d0e283f81f80f007001b80d406002780f8061dac1fc0fc04001e40ec06e034017807c038e7e0fe07801bc0d604fed4741357e5d0e283800d40660306082ec14009f04e825811dc58d6065d0e283935019e0bb05b828013e084cba1c507801c00d4066f3aa811e02f00ec06e02000f80380097003c81c40dc06c028013c09a0308e017009a03b0100074032011b505550480048021d58e066b032e87142e008003c81c40dc05001800bfa01bb4c6817005d82000e206e028013406002ee806ed04001c40c805002680f806e02f014803b811abc2c00d404001f40c2054027812408a020e046af0e202000fe07903081600ac02000c80235885801f20c104001f40c205002481140413a07703b01d60ca05d00f807803b01b806b881780a004f01f00dc05202000f80640236c08002080f807803701900c004c01f00ce5e2e882e816c0ac03400e006002f014803b811abcaa811e030815006e02f010007c009f40f407903081780a004d02280f00410005002080f807003000e804401c008bc04f02680f8076030010007c03a011aa81c408881c40a0030014807c032011f206d035019e09f04e826411c0860424001840bc04d022810407c02d0148083f01e00ea07203301820ba05702b4153c08cba1c50b002000fa06102f014004100078832418a0c105c02d815c0ad054ee02800f806e02f01480800320110076e02800f807602f016808003a0110076483141820bf05b82b41520a004cc0017008203e01e00c003a01a00cf903881b80c205e0280124060020,0x1ab2199818bf1818178d16f61651160815b2150b14b51479143013c01374131112ab1252121311af11151088103c10170fcb0f750f360ee00e940e8c0e190da80d440d050c5e0bc40b2a0a9009f6096908de085507cb073e06b1063505b8053c04bc043f03c2034502c5024701cb014f00df006f0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2362 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8527 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000000000000000002000000000010005001000000002510001005100000000010002000021020800200100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8528 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8528 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8528 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8528 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8528 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8528 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8528 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8528 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8528 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8528 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8528 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8528 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8528 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8528 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8528 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8528 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8528 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8528 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8528 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8528 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8528 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8528 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8528 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8528 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8528 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8528 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8528 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8528 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8528 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8528 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8528 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8528 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<8528 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<8528 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<8528 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<8528 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 58, refAt (2304+i.val)<8528 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2362) : refAt i<8528 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_18 : i<1152
  · by_cases he0_9 : i<576
    · by_cases he0_4 : i<256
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
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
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
    · by_cases he9_13 : i<832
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
      · by_cases he13_15 : i<960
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
  · by_cases he18_27 : i<1728
    · by_cases he18_22 : i<1408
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
          · by_cases he25_26 : i<1664
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases he27_32 : i<2048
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
          · by_cases he30_31 : i<1984
            · have h := seedPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases he32_34 : i<2176
        · by_cases he32_33 : i<2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases he34_35 : i<2240
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8528, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2362) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8528, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2362
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x881029dc3e740a770f17029dc1e040a7707e7029dc1d5c0ed90519829e814660d020518829bc2a140a6f005d0545414be1ac6052f8340835aa0a5b02cf05334149e150e0527855b8149e019a0527805882afa0a2f123b028bc09bc0a2f0273028bc21a40a2f086d028bc24740a2f0c55028bc38040a2f0ccf028bc44c40a2f0f23028bc1f84216d0513805a8144e018a0ab6827fc217409ff08c9027fc218c09ff08c5027fc32a409ff1173027fc0314016902758139809d604ea0642827bc1d1c09ef0735053240e460e6e0af081afc209406bf082307ed404962476012583ad804961b0e012582558049609520125861e80496068a012581858049605720125877a80496072201258411804962192012587448289a02430bd90090c21a4024304ab0090c12a4024301250090c048406bf0bbb01afc204c112502c783e780b1e0f9602c787cb80b1e02de02c7816382592051f077b0147c1ddc051f03650147c0ba4051f09e70147c27e4051f07470147c1d7c06bd018185248060624be018183b380606070609f880b7c1f2c02df07cf0815404e610f601398430804e61792013985e3804e617a20139817e82e1201a3068f0068c1c5c11e900a187b48028611ea00a1838a802860e2e00d08047c2014011f005f053e401160076004580b080116100a0045802f829f20037123b000dc2e34003704ab000dc0ad400370385000dc0de40037037f000dc0df400371269000dc3e440037103f000dc0bd4003702eb000dc0bc4003702fb000dc1194003704a9000dc1fb400370f87000dc006c008b00450047c00dc011f05270047c1664011f11270047c22d4011f05df0047c18cc011f06810047c0394011f091d0047c46c4011f038d0047c3fc4011f0bcf0047c4034011f00610047c2434011f09170683400de08ca0037817d800de05e200378175800de05ea003781bc800de207e00378022800de171a003787c3800de095200378255800de0246003783f6800de199e003787c8800de205a00378433800de10c60037822b800de030200378047800de0ad2003785e9800de118e0037827f800de0b52003782ee800de0a2e00378072800de10c200378805800de1e0200378432800de00c20037842d800de10d200378823800de10da003786c1800de1f46003788e0800de23e60037822d800de006e00a18486802860bb600a1842280286116200a181478028606120ac88047c48ec011f01810047c2e34011f09790047c12a4011f04ab0047c048c011f0f910047c11c4011f03790047c40b4011f08670047c218c011f085f0047c46c4011f108d0047c125c011f0f0b0047c023c01430f110050c3584014305a10050c165c014305a50050c2174014308890050c0504014312650050c09d4014300e70050c21840143089b0050c3acc014308650050c097c014308690050c38a410d9008f824b8023e171a008f87c38023e12f2008f82548023e0956008f80918023e08f6008f87c88023e08ca008f88168023e10ce008f84318023e10be008f80728023e1fa6008f8047802860a5a00a182928028620d600a182898028609ee00a1829780286028200a184868028604ea00a1869f8341a011f0b8d0047c11ec011f0f910047c3f4c011f00490047c0394011f01810047c3e1c011f04a90047c12ac011f01230047c1fb4011f06c30047c261c011f04650047c1a04011f115d0047c4704011f00610047c036c011f019f0047c2ff4011f0ec30047c3da4011f00370047c00ec011f008f0050c050401430bcf0050c3f240143092d0050c2eb40143067908f64023e070a008f82328023e0ffa008f87628023e02de008f81408023e04ea008f831b8023e0cae008f88c981962008b123b0022c2e34008b09790022c12a4008b04ab0022c048c008b047b0022c3e44008b102d0022c219c008b08630022c217c008b0d5d0022c3c3c008b0d5f0022c1524008b054b0022c14ec008b085d0022c0394008b08890022c46c4008b108d0022c2184008b089b0022c151c008b0fd30022c125c008b0f0b0022c2194008b01410022c1534008b08690022c09d4008b086d0022c38a4008b025f06ff4006e0d86001b85c68006e0956001b815a8006e070a001b81bc8006e06fe001b81be8006e24d2001b881f8006e05ea001b81758006e05e2001b817d8006e08ca001b88168006e10ce001b84318006e08de001b80228006e0036008f82a48023e24e6126e800dc1194003702b5000dc0bec003702f1000dc0bac003702f5000dc0e1400370379000dc0dfc0037037d000dc40fc00370b8d000dc12ac00371269000dc01140037046f000dc11ec00370987000dc006c011f008f0050c49c4014305990050c1734014300e50050c0124014306910050c02841a69008f800d8023e0116008f89398023e0a4e008f84d681662008b123b0022c40b4008b08670022c218c008b085f0022c2e34008b046d0022c0204008b10bf0022c2854008b09610022c11a4008b0ef90022c14dc008b01390022c1aec008b06910022c0284008b00450047c023c0ba7127302e9c2a940ba7052702e9c449c19850139823d804e60d86013987c8804e60b9a0139828a804e60aba013982e9804e60b92013980c0804e60d0201398024804e61fa60139813a804e602820ec48022c006c008b0f870022c12a4008b04ab0022c048c008b06c30022c3e44008b06910022c0284008b0aa30022c397c008b01390022c01140c9b05270326c16640c9b11270326c22d40c9b06430326c1934152b115d054ac0394152b0049054ac33ac152b090d054ac0184152900458050801160d220045835d8011608f6004589368011600c20045803d801160222004580cf80116154a00458022848461ac2121188958330a008b06c30022c3e44008b00e50022c0124008b0fd30022c042c008b08050022c1ff4008b02750022c01140a5d0537823d814de1f2205378254814de1abe0537829b848460a92121182a68484601ca121187e98484604ea12108939c48ec24e70b8d0939c1fb424e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x597819b8165e11920bd082a6c48ec0a9b088102a6c1dec0a9b087d02a6c1dbc0a9b093b02a6c0e1c0a9b104702a6c216c0a9b054d02cbc0cbc0b2f10c106ad4153610c6054d88348153616420d84800bc005c1b69054b891d8152e12e2054b86678152e1842054b843b8152e21820878801fc2204007f087f001fc032c007f00cd001fc3dbc007f087b001fc0804007f0191001fc09b4007f0fbd001fc2444007f0255001fc00fc194d0081843f802060102054b86498152e1102054b80658152e0d8a054b843d8152e16d2054b86538152e136e054b8039847720a8f087f02a3c21ec0a8f02f302a3c0be40a8f0f0f02a3c3c540a8f003908f4414f62476053d8447814f620fe0876829dc26240a77) (ReplayFast.packedGroup 2 0xbbb0eab02eec337c0bbb0f7d063b4176e08ca05db88388176e20de05db83678176e002a05db83408176e150205db802b829da0ba7119102e9c1fa40ba7079702e9c0e3c0ba70a4f02e9c3dac139905a98748816a61d52119082d2c11940b4b106f02d2c41c40b4b11c9091a4165e065e))))
def a0 : List (Nat × Nat) := [(11,0x8e017009a03b010007c03a011), (13,0x3901820af0540284122084038013408203b), (27,0xf0072030415e0a104882100e0061026810407602c), (31,0xaa81c403f81e40c202d015808003e01d), (34,0xc205e02b80f807002000f8068032014), (64,0x155038811c01c00b4056029010007c03a011), (71,0xbc05801f00e004001f00d006402c014), (80,0x13a05d01680ac05401f00f007601a009002800c004), (104,0x2d01580a8033009002800c004), (144,0x65d0e2833809c005), (146,0x7141f20f607502f81760b805b82bc13e036), (156,0x18d01820b204b00d805c028), (183,0x7141ce0c705f02e016e0b2), (192,0xe806c03041700a90530264110041), (314,0x3c01c00ce04081fc09c041), (327,0x1bc0d806082ec13e09a04c822c11003a), (355,0x1c5073835818e0b805b82c8130086), (431,0x65d0e2839419c04e), (456,0xd605b029c130097), (635,0x19c0ae055829c12008f), (639,0x6362e882d815c0a803f81d809e03e01c00dc064011), (649,0x2d80ec06e01f00e006e03201800bc04c00e), (651,0x65d07803b41600ad05482040fe041), (652,0x30015c09c04c010005c015), (659,0x17e09702ec16e08003f81b807c03b01b80c005e00e), (662,0x3701780bb04e825011808b), (663,0xba409c04c024002a010), (667,0xa003e018008003e01a00b004401c008), (669,0x5550e203941800b804a01f0080028), (670,0x76b0e203c40f8078), (675,0xba01c40708304142038016807c022008), (677,0x6b10e201f80f8070), (678,0x31b155438810007f83040f807002000b8050012), (715,0xc6c0f106082c405c028), (722,0x2e815501820a103601840b804d01d80c003c011), (724,0x1ab838a10007f83f419e0be), (745,0x4001fe0fd078039019e0c505f02f0158045), (749,0xba00c105081700a0030016807802200e), (750,0x1ab838a11002780c005e02d010006402200e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6af825481abe128206af880f81abe128606af84de81abe1e0206af842d81abe208e06af841f81abe119606af85f181abe24a606af85e981abe00fe06af879681abe022606af808b81abe034a06af812181abe155e06af824381abe0d5e06ff837f826fe0dbe09bf87c0826fe100a09bf8793826fe152e09bf867a826fe08be09bf8787826fe131e09bf843b826fe232a09bf824a833a20d5f06bf0357c35f40d5f0ac10357c21dc0d5f06af04dfc126c137f0a4f04dfc12541555083f80c6820fe0d36083f8103820fe0082083f8560820fe0166083f82fe820fe0186083f80d1820fe1e2a083f8402820fe1e4e083f8557820fe08be083f8787820fe090e083e84dec01a4137b06c304dec42ec137b086704dec2174137b125904dec232c137b0f2d04dec081c137b004104dec046c1b5d094383618250e1832094384a08250e093e0943879e8250e197e0943865e8250e050e0943885d8250e10ce094384a1826f6144209bd8823826f6040e09bd842d826f6119609bd842e83c021287006904a1c0a1c128706bf04a1c127c128710bb04a1c219c128704a904a1c3cf412870c1904a1c06341287094104a1c288412870aa104a1c081c128706df04a1c1abc128708cb04a1c2f8c1287125304a1c2f4c12870f2d04a1c378c1287011304a1c19c41287098f054b4250600d20941885d8250610ce0941810f82506043a094187968250624a6094181038250600820dae82fec1a6c0bfb003902fec05b40bfb06b102fec1c740bfb0da302fec017c0bfb00bf02fec30140bfb00b302fec081c18310051843380146021e0051808e80146043e0051863080146154200518823801460d620051835080146137a005186d1801461c9a00518337801461792005184658014612b20051845d8014617a600518028843fa0b7f123b02dfc3c340b7f102702dfc25bc0b7f079b03b640f1e167e03c781e3816fe0b7e05fd83cb817f60f260a0a82dfc48ec0b7f03c702dfc3bec0b7f105d02dfc297c0b7f078902dfc3c340b7f03ab04a040dce24760373877d80dce06ce037381b580dce1a8e037381b780dce06da0373861080dce06f6037381bb80dce06f2037381b9816fe06e205bf823b816fe171a05bf885d816fe10ce05bf8255816fe095205bf8409816fe137e05bf81c6816fe078a05bf8758816fe168e05bf80fc816fe13fa05bf8608816fe1dea05bf8248816fe074a05bf81d0816fe111e05bf8249816fe07e205bf81f9816fe140205bf8502816fe0d7e05bf843b816fe15da05bf8928816fe160205bf8229816fe08aa05bf8824816fe128605bf838c816fe04f605bf83b6816fe174205bf822c816fe05be05bf8728816fe139a05bf8788816fe1e2a05bf8870816fe13de05bf82ec816fe248a05bf82df817f60dda088882ecc21940bb30e6b0482416fe192a05bf885d816fe10ce05bf8434816fe10da05bf8922816fe1d3205bf8729816fe116205bf85f2816fe144e05bf82df8176617c605d982ec817f60bfa0a65879c846d2144f06bf0513c0814144f0d990513c0854153d09ef813d827be0d7e09ef80b6827be1ce609ef810f827be042209ef8927827be1b46125284e6c219c139b086304e6c2174139b125904e6c2314139b121f046440f8e10d203e3813d80f8e0e3203e3835f80f8e217603e3843380f8e10c603e3842f80f8e18f203e3845880f8e02fe03e3849780f8e048e03e3812580f8e15a203e3873980f8e02da0d6080fcc0f1403f303e304fe404fe1d32013f879c804fe013a013f874b804fe050a013f8918804fe03e6013f80fc804fe150e013f879b82ada026701930099c04cc027f1105009fc04fc027907bf83de81efe0f7e076c84d9c21a4136710d1045842646079e0ba084b2c219c12cb086304b2c217412cb08c704b2c231412cb0ffd04b2c218412cb08cb04b2c06dc12cb08bb04b2c3f3c12cb007f04b2c0264195509258142824960d7e0925842e8249617a20925878a8249621c2092586eb82496036e09258085824961126092580fb8249612620bd68482c2194120b0bcb0482c2184120b0bc90482c3864120b085d0482c1a6c120b1221078a4208e0e32082384f88208e13e6082382508208e093a0823873a8208e16ca0c388403c48ec100f0f110403c41c4100f036f082941ff601de07fd807181ff610f207fd820b82f2a0ef3123b03bcc1eec0ef3049f03bcc1de40ffb108703fec128c0ffb043f03fec3a940ffb0f3103fec0f44207907cf83ba81f3e066207cf85a281f3e1b1a103a832fc127c0cbf1087032fc128c0cbf0785032fc10fc0cbf0ea5032fc28b40cbf07ab050f4055e02ae065f80da8201a0c7f0823031fc20940c7f0bb9031fc22c40c7f07ed05e2418c6247606318748818c6123a063183d9818c60f6206318891818c6192a0631845a818c61112063187ab818c60cbe063187c8818c610ca0631849282f1a026f0a83009bc2a14026f01370318c26cc0c630631031fc056c0c7d06bb844081aee095606bb83df81aee0f6606bb87db81aee13a606bb83a082c12033709b300cdc200c0337019b054240f86120a10228178c48ec05e3103d0178c102c05e309ef0178c0bc407c3081101f0c1db407c30af501f0c0cec07c30a4f01f0c196407c303e1035dc0be40d75065986738196605f60a1e81f0c196407c30fdd01f0c0f840f9f0a4703e7c331414c102f1820580bc60ebe02f1874380bc615de02f1817881f3e05e6065883e5c3bfc0f97002b03e5c38d40f97104703e5c48cc0f97085b03e5c0bac1df9011f84118047e104a011f82558047e0952011f808f81f2e024607cb85eb8224a0d77078f035dc1e2c0d770991035dc3a1c0d770a1f035dc1d6c0d770a4f057a419661fba0659871f81966148e0659858481966198a06598162829820caf0379032bc0dfc0caf0385032bc0e0c0caf02f5032bc339c0caf0f15032bc35cc1e1d064d80138193601360ab6831bc0bcc0c6f02f9031bc3c3c0c6f0d73078a418ce24760633877c818ce208210a682efc05ac0ff9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7f9041fc3e2c107f0aaf041fc43ec107f0ec9041fc028c107f04a1041fc11f4107f0487041fc24fc107f103f041fc2b34107f0ccf041fc264c107f0983051541bfe247606ff84c381bfe095606ff825481bfe203e06ff856081bfe0d6206ff835081bfe093606ff837f820fe090e083f83cb820fe155e083f881e820fe033e083f81e8820fe16a20f0e837fc33040dff0971037fc3e4c0dff0f6b037fc28ac0dff08a5037fc12840dff0899037fc1fe40dff0083037fc096c01a506af860c81abe031a06af824f81abe1e7a06af84b881abe184206af876a81abe197e06af865e81abe00d206af814381abe0d8606af835f81abe06f606af81bc81abe06e206af823b81abe171a06af885d81abe10ce) (ReplayFast.packedGroup 2 0x1b8c25c406e30c2101b8c11dc06e3036d01b8c21e406e311e301b8c21dc06e3006901b8c0a1c06e306c301b8c1afc06e3049f01b8c0dec06e3037701b8c0de406e30371037fc2e340dff04ab037fc21740dff0bd3037fc1bfc107f021f041fc098c107f0221041fc3cb4107f))))
def a1 : List (Nat × Nat) := [(40,0x32f15f82820ba05b02b0100079034016008a03e01c008003e019), (143,0x32e87141ca055), (153,0x6701b80d605b028013c07c03c01d80a803e00e), (155,0x4401e00e0066032008a030010004401c008), (159,0xeac703358197438a0ce03c81c40bc04f02080f805e00e), (171,0x5c00f20710370184092030), (205,0x78033019008003081780b8030010004401c008), (252,0x4001e20ee0738324160091), (376,0x10007f83e01e80ec07503a01cc0de06d03501980c806082f81780b805b82c015c0a70520284108036), (440,0x35897e01ac0c105f82bc15807903b01840bc05a02c010407601f), (441,0x70307f83c41c80c906082fc122041), (483,0x8003fc1e20e4070832018a0c10580280130091), (496,0x75036819c0cc05702a813c09a048023010c084), (497,0xd6065d0e2833813c09803e81e40d8068030812008203c), (735,0x4001e20ee07203401900c506082f01700b205802a4148084), (748,0x32e02e816c0ae05602a013008002080f807801f), (751,0xb001840bc05c0280124040019), (766,0x35882d80f207503080f807603801b808003e019), (792,0x7141e00e507002b80de060), (793,0x39019e0be05b82c015e084), (795,0x2e804701c20c1050817008201a), (799,0x6b00e2839419c04e), (806,0x9701b808203e017809803e011), (811,0x2e804701820a1048817008201a), (812,0x4001ba0da06a03301820be05c02c0142091), (815,0x76b07c83d01e00ec07003501980c104e0104060020), (855,0x6b106082fc16c0ae05601e40c205a02a010407601f), (861,0x3b01ca0bc05d02c015c0ad), (956,0x1dac1f20f0072835018a0c104e8104060020), (991,0x1ca0c505e02e0164094), (997,0xba40c1050813c05e02200f004801e004), (999,0x7403041760ad054829013a084), (1022,0x1daccb80fd07d810407e02f), (1027,0x5d007f835019e0c104e821003c01c), (1041,0x2f817808003fc1dc0de066032017c08003e81e40d40660320114078038), (1154,0x32e02e816c0ae054026010004101f00f006001f), (1170,0xcba5f8066032015009e04c01e40e206e02080f8078030), (1202,0x32f17441740b605602a00f207103700f806002f), (1224,0x1c20c90608274132091), (1241,0x358197438a0b0050026412204e), (1254,0x1978ba20ba05b02b81580a8034010407000e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f180b2813c60d0a0c368008c21fc0023087b0008c1b1c002306810008c003400230c890008c32d40023100f05d6400360d02000d80b2800361b72000d87d580036033a000d800680046002204f185698256200e706810039c21f400e7076f0039c2e3400e708810039c1dec00e7093b0039c0e1c00e704a70039c3e9c00e704650039c21fc00e7087b0039c02a400e700070039c13c400e70a750039c003400e700110039c256400e70ad30039c01cc0b7b005902dec06740b7b0c9702dec450c0b7b0db905d64057e10f6015f843f8057e01ea015f843b8057e1842015f84b88057e10de015f84358057e10ce015f84648057e10ba015f87ff8057e09b6015f86ad8057e10fa015f83b78057e171a015f84408057e0ef6015f849d8057e070e015f82538057e1f4e015f82328057e178e015f84328057e10d2015f84368057e1e2a015f88378057e20e6015f80c88057e0092015f83638057e23ae015f87a18057e1562015f84018057e02ea015f86048057e175a015f82fd8057e103a015f80af816f6223e05bd8030816f600ba05bd82f0816f60bee05bd85b4816f6165205bd84db816f60b7a06ad805481ab6106e06ad868781ab6001a0c928052c0294097104f18232813c610fe04f1843d813c600ae04f18023813c600ba04f185db813c617de04f188a1841c209730465025cc36a409730a75025cc005409730013025cc26dc20e104b18801817d20633123b018cc22040633087d018cc0c641e990255878a809560d6e025585b5809561672025587b280956212e02558356829ea008702630021c0964008702530021c09540087087b0021c21fc008700f50021c119400870caf0021c1a6c00870ca10021c13cc008704b10021c13c40087085b0021c1ae40087118b0021c080400870deb0021c02e400870d090021c00f400870043025cc132409730f13025cc0b9c09730cf9025c4147604c6051d81298147604aa051d823281476195e051d843f8147610f6051d8464814761ab6051d828e81b060be606c1826d81b060bf606c1842e81b060d82076380b681d8e0402076386f581d8e15820763868481d8e18fe0763835881d8e1b6610708380c1c040ec7088103b1c29740ec709f703b1c3bdc0ec7104f053541c960e4a076383af81d8e0ec6078583e181e160f8a078581a581e160e5a078584ee81e1607d209fa8380c24ec0e030f3f04fb40abe10b602af878080abe10ba02af843080abe10ca02af843480abe10de02af844f80abe10d602af815781c0610ce0701853481c0610c6070183a781c0610be0701877f822b20dff0a59037fc25440dff074f037fc22b40dff0eff037fc217c0dff0863037fc219c0dff086b037fc21bc0dff0bd7037fc25c40dff03db037fc21dc184106e1854681b8604c20a988357c0f6c0d5f074f0533419d610b606758780819d610ba06758430819d610ce0675845e819d610c60675842f819d61dfe06758457819d605de08ac8338c1c540ce30709047c4160610fa0581843d8160612b2058186ed8160619860581834181606015e0a7a815dc48ec0577103d015dc0aec0b03109d02c0c12ac0b030e7d02c0c3a8c0b0303c902c0c35d40b03103502c0c22140b03029302c0c413c242500f180788160601d605808206c0c2c081b040d0522413d6130e04f5818c83a0a088307850220c296408830a670220c0dfc0883042b03b641026139e040983a0810260e7a096081fec0f6c132503f1891d80fc603f203f1875880fc607e20ef481d4c1eec075307bd051640dde0f2e037783cd828aa050f036d0143c1024145d0189891d80626090a0189878f8062610ba018984308062610ca018983c1806260656018985c68062609560189825080626045a01898114806260312028781bb80a1e07ee0287822080a1e050e03a9851680ea60ed203a983f380ea61f7203a984e980ea61f7603a9818780ea60e5603a981d48257206ef123b01bbc3c7c06ef085d01bbc218406ef086501bbc21dc06ef04f501bbc308406ef036d01bbc10ec06ef03fd01bbc27c406ef097101bbc28bc06ef0e3901bbc1e8c20790287891d80a1e0f060287819580a1e171a0287825580a1e07ee028788b780a1e0882028784e180a1e145a028783cb80a1e07ae028783b480a1e0fce028784e980a1e1e12028787dd80a1e0e560287875880a1e12da09d880c4c48ec0313086900c4c21b40313091d00c4c315403130ccf00c4c35bc03130d5500c4c3d5c03130e3900c4c0db403130f0b00c4c10dc031311b700c4c40f4031307a305174029e10ba00a785e88029e014e0f1e80b4c2ac402d3080300b4c05a403130171063c401a603120069803480a1e050e037788be80dde18f2037780a980dde02e2080281b8c395c06e30f3301b8c200c06e3016901b8c05c418f100918255802460eaa0091883b802461cda0091873883a8a005b01890016c25c4005b0c210016c32fc005b0cbd0016c01a4005b02870016c1b0c005b06bf0016c42ec005b08670016c12a4005b0f2d0016c044c005b01170016c206c005b0c070016c19d4005b00910016c232c005b0be30016c2174005b0bd30016c00b406e30f0101b8c01fc06e3110b01b8c216c06e30aa701b8c411c06e3067104ac4024602260091860380246034a0091808e8024602360091802a80246031200918242802460916009184c38024609560091834d8024615c60091874e8024617360091806a8024601220371825080dc604520371837080dc611920371843b80dc6155e0371842e80dc609060371878a80dc6133201ff83b5807fe0f3a01ff83a7807fe145601ff84c68287a01670c190059c063401670beb0059c127c01670f3d0059c25c401670c210059c3b54016702870059c1b0c01670b8d0059c261c016706bf0059c11dc016710bb0059c219c016704a90059c1abc0167036d0059c21e4016701ff0059c0dc4016708cb0059c1a6c016700410059c34e4016700b301bbc038406ef021d01bbc2d7406ef0e3701bbc407c06ef0d7b01bbc1c041f01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5bd835b816f6002205bd8787816f620e205bd84d2816f6007205bd80c8816f60bf605bd888f816f60bee05bd8278816f60b7a06ad85d681ab6045a06ad864881ab6201206ad802a81ab6122206ad802f81ab6034206ad812b81ab6093a06ad866c81ab61bfe06ad855881ab623a606ad866981ab6136e06ad844f81ab6090606ad80b581ab6173a06ad824b81ab61cb606ad82f081ab617a206ad81f781ab61b6e06ad892e81ab61ec606ad83b481ab617a606ad852381ab6089e0da882dec21ec0b7b0fa702dec41c40b7b003902dec21fc0b7b00f502dec21f40b7b076f02dec2e340b7b088102dec1dec0b7b093b02dec0e1c0b7b04a702dec11940b7b016102dec316c0b7b019d02dec06842165) (ReplayFast.packedGroup 2 0x15f891d8057e10ee015f86108057e12e2015f84378057e10d6015f84338057e1192015f842e8057e1ffe015f826d8057e1ab6015f843e8057e0ede015f85c68057e1102015f83bd8057e1276015f81c38057e094e015f87d38057e08ca015f85e38057e10ca015f84348057e10da015f843f8057e10f6015f807a8057e02be))))
def a2 : List (Nat × Nat) := [(6,0x155010006102a81400780370100074032011), (8,0x3811abcaa81c404001fc0c20500100074032011), (22,0x1ac438a10005e02e016c0ae056028012c07903b01840b604101f00ec06001f), (33,0xed41c40bf83f01f00e0060828413009004001fc04c010), (52,0xd6065d0e285800f206102d810403e011), (57,0x1c08d5e5d02aa07101820b003f81c40c20500148074032011), (72,0x1ac0cba1c505e02e01600ad054828012208e), (82,0xba0554088030414207102800b4022008), (83,0x5f80540240082031), (89,0x358830417e0b605601e40c205a02a010407601f), (120,0x38016c09e03f818008203f), (175,0x3880fc06082c015c07f03e01840a002e), (180,0x1ac0cba1c50b002000f206102f016c0a0020), (196,0x1820af05682400f607002d8104076010), (255,0x10007e83e81c00da06282f0132095), (298,0xba012c08c02600d803c01b80c005a02a0100044014008), (323,0x8003fc1f40ee073835c1820af), (343,0xd6057f05e028013a09a0468130044018), (349,0x6b032e83681a80cc050027c13a099), (396,0x3880f105f02bc15208b), (440,0x1ac0cba1c50b002000f206102f016c09e020), (443,0x2000fd07d035418a0bc), (468,0x2000fd07d039418a0bc), (504,0x10007e83c41dc0e40648314160091), (510,0x1fa0fa078833418209d), (516,0xee06602f81600af056024011a084), (518,0x3b81d00e706b831816e0af), (544,0x1fa0ed06082c814809d04d0250118041), (600,0xe203f81f80e006082b80fc02e), (604,0xba0554088030414205001800b4022008), (632,0x8003081780aa05001c0080032016), (634,0x7141f40be05d82bc13408b), (654,0xc6c1c40bf83f01f00e006082b814209804802000fe02e), (704,0x155038812808c00e00600290100064014006), (824,0x7b03681980c8022009002800c004), (826,0x1978afe0a10200088038018), (855,0x3f419a0bc04e826813208c), (880,0x10007f03d01c40dc06c02f014007c030), (895,0xafe0bc050027413408c03e0130044018), (896,0x3880cf060028413809804b024010c084), (914,0x74839c17c0b704c0254120089)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20702fbc36840bef0b5f02fbc443c0bef015905204178610fe05e183648178610f605e1835c81786110205e185a481786134605e1810881786046605e180678178618a20e7282d6c05b40b5b006f02d6c1c640b5b027902d6c21fc0b5b06c902d6c21ec0b5b069b02d6c21f40b5b06f102d6c2dbc0b5b023302d6c08dc0b5b024b02d6c3ebc0b5b0b4902d6c45a40b5b113f0685414762476051d843d814760072051d86a08147602da051d8037814760e32051d813c8147610fe051d8364814760d72051d834d8147610fa051d87808147610b6051d8823814760cf6051d8335814760cfa051d86308147623be051d87d78147600be051d806c81476033a051d81088147611c2051d810281476172a051d8618814761ce6051d837b8147620f6051d80138147619e6051d81138147616ee051d85b7814761bc2082c8245c05b4091704650245c1c64091702790245c21fc091706c90245c21ec091706b90245c2f1c091708650245c21a40917086d0245c25c409170c270245c21bc0917086b0245c219c091708c90245c2174091710710245c3dbc091700390245c3fcc0917019f0245c411c091710690245c216c0917015d0245c3c04091706890245c335409170d830245c2eb40917020705734067e10f6019f88388067e0072019f838c8067e04f2019f843f8067e08ca019f87b78067e1fe6019f80b68067e02c6019f85d68067e1b42019f81088067e042a10b280b1c463c02c70f6f00b1c21fc02c706c900b1c220402c7087b00b1c1a1402c7017b00b1c360402c70cb700b1c335402c7005f00b1c2d5c02c700cf00b1c19cc172d015f843e8057e0ede015f85c68057e1102015f83bd8057e1276015f81c38057e094e015f87d38057e08ca015f87ff8057e0916015f85e38057e10ca015f84348057e10da015f848e8057e18aa015f843f8057e10f6015f843b8057e1ab6015f826d8057e1842015f84b88057e10de015f84358057e10ce015f84648057e10ba015f80af8058e0bf60163835c8058e02c6019f822e8067e02da019f82f08067e02ba019f86aa8067e1b62019f82588067e01ea019f81008067e0a3a019f80be8067e20e2019f801c8067e0322019f83fc8067e019e019f85718067e011e019f810a8067e0d620daa80bec05b402fb0c2100bec21fc02fb087b00bec1a0402fb017d00cfc31fc033f0db300cfc0164033f019f02d6c084c0b5b0ad502fc405f610f6017d843f805f601ea017d8100805f6135e017d80b6805f61842017d85db805f62452017d864b805f60422017d8803805f61362017d880e805f60e36017d8115830ea02c7015f00b1c17ec02c7087700b1c308402c7097100b1c21bc02c7086b00b1c219c02c708c900b1c217402c70fff00b1c136c02c70d5b00b1c21f402c7076f00b1c2e3402c7088100b1c1dec02c7093b00b1c0e1c02c704a700b1c3e9c02c7046500b1c122c02c70bc700b1c219402c7086900b1c21b402c7091d00b1c315402c7087f00b1c21ec02c7106f00b1c41cc02c70f6f00b1c05f402c7016302d6c30240b5b0d8302d6c05d40b5b11d702d6c200c0b5b015d02d6c35540b5b0db102d6c12c40b5b11d902d6c46640b5b025707e14057e2476015f87ff8057e09b6015f843e8057e0ede015f85c68057e1102015f83bd8057e1276015f81c38057e0916015f889b8057e223e015f82588057e0bee015f80ae8057a02fb0fa700bec21dc02fb0c2100bec25c402fb086f00bec21ac02fb086700bec232402fb085d00bec41cc02fb087f00bec41bc02fb004900bec3dbc02fb0fff00bec136c02fb087d00bec1dbc02fb0b8d00bec220402fb077b00bec24ec02fb038700bec129c02fb046500bec2f1c02fb086500bec21a402fb086d00bec21ec02fb05ad00bec018402fb019f00bec084c02fb0bb100bec17e402fb100300bec36c402fb05f700bec057402fb11cb00bec2ab402fb017d05d6417e6186605f988c482eb20b5b087b02d6c1ae40b5b0fa702d6c21dc0b5b0c2102d6c25c40b5b086f02d6c21ac0b5b086702d6c23240b5b085d02d6c41cc0b5b087f02d6c41bc0b5b004902d6c3dbc0b5b05ad02fcc17e40cef0fff033bc136c0cef0d5b033bc21f40cef076f033bc2e340cef0881033bc1dec0cef093b033bc0e1c0cef04a7033bc11940cef048b033bc2f1c0cef0865033bc21a40cef086d033bc24740cef0c55033bc254c0cef0fc3033bc360c0cef01a1033bc08540cef0ab1033bc2abc0cef0ce1033bc05740cef014d033bc05d40cef0d55033bc2eb40cef0fa1033bc36c40cef0207033bc01040cef0b55033bc40740cef04b1033bc24440cef0ac1033bc19dc0d830a410360c08ac0d83071b047b4178610fa05e183b781786171a05e18440817860ef605e1849d81786070e05e180af81786200605e1821c817860bf605e186d8817860bee05e1843b81786184205e184b88178610de05e184358178610ce05e184648178610ba05e187ff8178609b605e186ad81786094e05e187d38178608ca05e185e38178610ca05e184348178610da05e1843f8178610f605e180b6817860b7a05e18360817860d8e05e1834081786001a05e1867f81786175a05e1844f81786040e05e1856a8178600b205e1802381786042205e188a281786144205e1863f81786092205e180da81786036e05e18052817860bc206db85e881b6e17a606db889981b6e0eaa06db88a5841320d83123b0360c05b40d83087b0360c1ae40d83085d0360c25c40d83087d0360c1dbc0d830b8d0360c22040d83077b0360c24ec0d8303870360c129c0d830fa70360c11940d83086d0360c3c3c0d8310710360c00e40d8306ad0360c2ac40d830aad0360c360c0d8301790360c1b6c0d830d810360c227c0d8300470360c017c0d8302110360c45dc0d830aa10360c02940d8304910360c06dc0d830bd30360c2f9c0d830f6305e841ab620e206ad87b781ab6033a06ad80d0842ca0b7b016d02dec11940b7b087f02dec472c0b7b019f02dec06840b7b114302dec402420e1) (ReplayFast.packedGroup 3 0x87b0108c1ae40423069b0108c368c0423021102f0c23840bc306f70739406362476018d8037806360946018d861080636221a018d8246806361df6018d843d806360072018d838c8063604f2018d843f806361fe6018d879d806361a82018d80b6806360d92018d835c806361102018d834280636031a05e180898178600be05e1810a81786046e05e185938178621e205e1856081786227e05e1862881786093a05e1860c81786094205e1843781786145e05e1843581786087608bc80c6c1a14031b068300c6c19ec031b06e900c6c1b9c031b087b00c6c00e4031b071900c6c09e4031b087f00c6c01bc031b0ff300c6c05b4031b116900c6c3694031b05e100c6c23d4031b08e700c6c06340bef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c900ccc01bc0333022700ccc37f40333087b00ccc00e403330ff300ccc19ec0333068300ccc1a040333068500ccc23c4033308eb00ccc17840333005f00ccc08cc0333116900ccc33cc03330abb00ccc23d403330ab500ccc008c033311a700ccc0664152d05e1801c8178616f605e185d781786001207f48108c1c640423087f0108c1b240423) (ReplayFast.packedGroup 0 0xccc21fc0333))))
def a3 : List (Nat × Nat) := [(175,0xe203f01820b005701f00c202e), (177,0x155038808003e81d00c205802a807c032011), (190,0x76a357955038817e04001fc0f20610100074032011), (198,0x70331a87101e207d03c81940c203e00f806402a011), (204,0x71010007d03a01c80e006b03481980c806102c015807c02200f806402a011), (207,0x7023579740aa81c406082840fa0790308070032011), (264,0x38808003e81e40ca058010007c032014), (581,0x7020e203c01820ae05081f40f20610170070032011), (654,0x1c0cba05550e201f40f206101f007c032011), (726,0x7100fa07903881ac0c205a011007c032011), (734,0xba01c406082840f2071030816c0a0019), (752,0xb404600e006903301900b0037010007c032011), (764,0x70235785e02c008003f81e40c205802b00dc04001d), (854,0xba05540e205841820a102c007002c011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf081fdc48ec07f7046501fdc125c07f7088101fdc1ecc07f7048d01fdc1f9c07f707e301fdc1fac07f703fb02f0c119c0bc3086b02f0c22f40bc3086102f0c21740bc310e702f0c0b340bc3104507e54119e10de046785eb8119e12e2046786678119e18420467843b8119e111e0467813b8119e18e2046781118119e049211d081fdc48ec07f7046501fdc209c07f7105301fdc439c07f7085d01fdc218407f708bd01fdc21ac07f7086f01fdc25c407f70edf01fdc21dc184103b783e380ede0fb203b7889080ede086a03b783f380ede11fe03b783c782bea0613123b0184c3c14061307d10184c1ee406130f2304ea408ce110202338186808ce0efa02338150808ce21da023384e8808ce0f7211208118c1b1c0463004905b4406762476019d844080676061a019d87ad806760efa019d843e806760ee6019d84c4806760e9e019d889780676189a019d881d806760612019d815e806761336019d81a58067614da019d84cc80676142a019d84af806760f3e019d814980676033a023183c6808c61fb202318514808c6063a0231820881db2033b123b00cec1e7c033b07c700cec4194033b103d00cec2e8c033b0eef00cec1d641e150199801c829ea02f70a6700bdc242402f7116100bdc0a8c02f70bd300bdc1a5c112d00d9891d8036604f200d98657803661f0200d987b7803660e3200d9843f803660d9200d982518036610f600d9835c803660d3600d984408036602da00d9801c803661c8a00d985bd80366169200d986bb803661b4600d98630803661fe600d985d78036619b200d980048036608b200d980bd80366043e00d9810a80366044200d9810e80366049600d985938036622d200d986d28036622ee00d986188036611f200d98823803660d1600d983468036610b600d9805c80366234600d9878980366093a00d985d68036611e600d9862e80366221a00d9843680366179e00d985ea8036610d200d985e280366076a00d9843280366179a00d984308036601b20199842e8066617a20199855e806661e1e0199824a806660332019d862f806761232019d81fd825ea02f7087b00bdc05b402f70da300bdc116402f70b7b00bdc113c02f7003900bdc2ebc02f70f6f00bdc1c6402f7027900bdc21fc02f70ff300bdc1ae402f70c6100bdc35dc02f70e4500bdc3e0402f706c900bdc128c02f7088100bdc21f402f70ac100bdc39cc02f7113f00bdc02c402f7049100bdc2eb402f70c1b00bdc23ec02f708f100bdc23cc02f7086d00bdc443402f7068d00bdc178402f7086900bdc057402f7086500bdc218402f7085d00bdc2f4402f70f0f00bdc066402f7011300bdc023402f701a100bdc08dc02f70b2700bdc30c402f70aad00bdc2f3402f70bd500bdc44cc02f7017b00cec2f4c033b023107b2406660946019984368066610d2019984328066610fa019983b8806661b76019980ae8066609320199843d8066601620199824e80666007201998657806661ede0199843f806660d92019986d280666179e0199806c806661bfa019985ea8066602f60199811e8066623fa01998562806661bca0c9c80bdc128c02f7087d00bdc1dc402f70dbb00bdc218402f7049900bdc3dbc02f7087f00bdc1b2402f70abb00bdc2b2c02f7048700bdc2f4c02f70c9d00bdc458402f7002700bdc117c1a5500d9879d8036610f600d9801c803661ede00d984408036610fe00d9825080366019e00d985ca80366100a00d9801380366091200d985e380366080a0a34803bc21ec00ef0719003bc1ae400ef016d003bc09e400ef0ac1003bc081400ef0713003bc3dbc00ef006f003bc21fc00ef06c9003bc220400ef005f003bc08cc00ef1169003bc01dc01b306d3006cc1a1401b3017b006cc32dc01b30cd5006cc2d5c01b300cf006cc089c01b30689006cc19cc01b309a3047c401de04f200778037801de02da007780ce801de1862007787b7801de10f60077801c801de00be007786d2801de10fe00778440801de021e00778593801de046600778044801de0d7200778739801de09220077838c801de158200778102801de0e2600778000801de227e007787f9801de195e00778364801de09460077843e801de175a007785f6801de10da007785e7801de17aa00778434801de10ca007785e6801de10c20077803b80366183600d984b980366221a00d9806c80666025a0199855e80666019e0199806680666172a019987b280666004e01998233806660d22019985e3806661ece0bd08096c48ec025b08890096c1254025b01c70096c226c025b09190096c0fec025b03b7050840366247600d9843e803660ede00d9843080366012a00d9802f803660e2600d9844480366110200d985e98036622d600d9844d80366036e00d986dd8036623fa0c84803bc220400ef087f003bc01bc00ef0279003bc043c00ef0b27003bc21b400ef0869003bc2f3400ef077b003bc219400ef0861003bc05b400ef019d003bc30c400ef0bd5003bc08cc00ef0095003bc21ec00ef0719003bc1ae400ef0ac1003bc081400ef087d003bc02c400ef0713003bc44fc00ef0e73003bc00e400ef0f6f003bc3fcc00ef06c9003bc1a6c00ef06f3003bc16b400ef0cf3003bc2ddc00ef0199003bc2f4c00ef070b003bc1c1c00ef08e1003bc3fb400ef0467003bc2f1c00ef0c9f003bc0c34191d0001843d800060e320001835c8000602da0001813c80006158200018102800060e260001889f800061ce60001801c8000610fe00018037800061fe600018364800060d360001843e800061a82000187c080006044e000182d6800061bfa000180cc800061b46000187d78000600b2000180238000600be0001806c80006025a000184708000619e6000185bb80006196e000188b4800061b4a000186fa800060e1600018416800060cfa000184788000611de00018000801de11ea00778521801de000600778349801de0ce6007783fa801de02b20ac28000c23ac000306650000c000400ef0023003bc2ad400ef0df9003bc01dc1505) (ReplayFast.packedGroup 3 0x116282f0c09ac0bc3087b02f0c08040bc3087f02f0c03d40bc3026102f0c088c0bc30d1702f0c248419e103fb891d80fee110203fb83be80fee061a03fb83b480fee215203fb818480fee13a203fb815580fee08ca03fb80ce80fee054203fb881d80fee055a03fb88b280fee065603fb823980fee093603fb824b80fee20ea03fb87ad80fee08e203fb823780fee10f603fb85ed80fee07f605e1877a817861df205e1878581786092605e183ec817861e8e05e187e081786059a05e188738178610ba05e1863d8178610c205e1845e8178610d605e184378178617ae05e185ec8178612e205e1866081786199e05e180a281786184205e1843c81786111e05e1813581786124205e18765817860446))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x665824b81996110206658186819961dbe066584478199610ee06658135819960bc2066582fb8199617ae066582fd8199608e60e8e82fdc48ec0bf7076502fdc1da40bf7088102fdc0c340bf70f5b02fdc26240bf7087d02fdc36340bf7116502fdc43d40bf70f2302fdc0aac0bf7030b02fdc1f1c0bf7103b02fdc28540bf7073301a5417de055a) (ReplayFast.packedGroup 1 0x19962476066587858199610de066584b88199618420665843c819962152066586678199619820665877c8199617b20665824d819960ed2))))
def a4 : List (Nat × Nat) := [(0,0x1c0c38817803e81e40c806101f007c032011), (59,0x38817808c81f40f2064030807c032011), (108,0x38811803e81e40e406a03301900c2024010007c032011), (150,0x1d041fe0e8067833418207e03e81c80da02d), (189,0xbf055406e033417809d04d025004a00a), (204,0x8c00e006e02000f8064028008), (206,0x71015e0ad0500274132084), (280,0x47007602000f8074022005), (281,0x1c407b83d41de0af056829013a08b), (388,0x1ea0f007783b41cc0ad), (475,0xfb07c03dc1ea0ef), (509,0x3880f5077839815e0ad04e8100042011), (563,0xd121c407e03e01e00cc0370190060011), (752,0xeac7030e205c41c807f03c81d00e206e), (763,0x1fa0cd05682a814809d), (765,0xe203f41ea0ef05802bc15a09d), (818,0x6890e203e01ea0ef07202bc15a09d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x123b00cbc21ec032f087f00cbc03d4032f04a500cbc0ca4032f032b00cbc11cc032f0c2100cbc25c4032f086f00cbc21ac032f107500cbc2204032f030d00cbc21f4032f0d6700cbc2f34032f08bd00cbc3d1c032f086900cbc2184032f086d00cbc22c4032f085d00cbc2f44032f091d00cbc053c032f0f1100cbc065c04d7026b018fc44bc063f08b5018fc019c063f0271018fc32bc063f031f0268c227c09a30def0268c07b409a30261069e40c7e0936031f83b480c7e1102031f83be80c7e055a031f82fb80c7e13a2031f831780c7e092a06968135c3c4404d7014f0135c1a2404d71223078a406ce247601b3824d806ce0ed601b383b2806ce0ed201b3824b806ce20ea01b38440806ce061a01b38854806ce1eb601b38238806ce0efa01b38237806ce131201b3843f806ce10fa01b3843d806ce0cf601b387df806ce0fce01b383f4806ce0bee01b382fd806ce111e01b38332806ce1df201b38785806ce08e601b38195806ce065201b38192806ce064601b38435806ce10f201b38433806ce01ea01b3818f806ce13a201b38229806ce055601b38150806ce207601b38215806ce0366026b8135813461f8204d1822f8134605a204d1816a8134605b204d1881e81346033a04d184e181346058a04d1834481346094e04d1852b81346069604d183e381346174604d183d3813460f4604d185fa8134613ca04d1823e81346089e04d182688137e09be051586b381456117a0515853a8145618e6051580f483b2a09bf087b026fc1ae409bf0881026fc21fc09bf06c3026fc379c09bf0ae9026fc31ec1e3d04d1843d81346040204d1843f8134601ea04d1835c8134609be04d183618134616e204d183418134615d204d1808a81346043e04d1887b8134209bf0583026fc148409bf00390348409ae2476026b84c4809ae1102026b843e809ae2242026b820d809ae0696026b8162840f20367026b00d9410ae1eb6042b84c4810ae1102042b843e810ae059a042b8160810ae1f82042b889080d2a04d7087b0135c080404d706b90135c21fc04d7026b0215c06bc08570adb0215c3b640857021f0215c088c08570f8f0215c24c408570d670215c053c0c4501b3891d806ce085601b38136806ce04de01b38314806ce09be01b382e0806ce0c4e01b38312806ce0b0601b386c5806ce0d2a01b380d981456028a051580148145623f205208215c21ec0857087f0215c03d40857042b028ac17040a2b0627028ac160c0a2b01b3028ac065c1f29042b843d810ae0402042b843f810ae01ea042b835c810ae0d86042b869d810ae22fe042b82ae810ae032e05c8818fc48ec063f087b018fc21fc063f067b018fc1f9c063f0f0b018fc21e4063f00f5018fc1da4063f0881018fc2624063f0765018fc1dac063f0fbf018fc1994063f086b018fc17ec063f0323018fc0ca4063f032b018fc11cc063f0ef9018fc223c063f07e9018fc126c063f0497018fc41d4063f10a9018fc3d6c063f077d018fc21f4063f0495018fc0c7c08570f230215c10940857042b028ac109c0a2b048f028ac1f1c0a2b0fc1028ac296c0a2b034b028ac117c0a2b02d1028ac0b340a2b0465028ac116c0a2b103d028ac0afc0a2b07a5028ac1e840a2b0a4d028ac2fec0a2b047d028ac1a5c0a2b0691028ac1a4c0a2b026f028ac2dc40a2b117f028ac044c0a2b055d028ac17240a2b0b67028a41a5e10fe0697843d81a5e04d60697854681a5e03ee0697811181a5e1f1e0697867881a5e117a069780db81a5e10c20bd08349c21ec0d2702010349c21fc0d2700f50349c1ae40d2706910349c09bc0d050691826f81a460a42069182e081a460c4e069182c181a46005206918003814da0d07087b0341c21fc0d0700f50341c1b0c0d070b710341c34ec0d07025d0341c345c0d0711790341c065c1b79067b891d819ee0eca067b83b4819ee1102067b8186819ee2152067b87ad819ee0efa067b84c4819ee10fa067b8335819ee0656067b8191819ee0cf60683815681a0e165e068384e881a0e1e160683878281a0e221a068383e081a0e0f8e0683823281a0e06960683875f81a0e20f20683849181a0e0f42068381ea81a0e15da0683852a828e20cf7123b033dc22040cf710a9033dc19ac0cf70323033dc0cac0cf70473033dc21dc0cf70765033dc1da40cf71075033dc0c340cf70f5b033dc1df40cf7067b0341c1ec40d0707b30341c12340d0707e30341c1ee40d0707eb0341c223c0d0709d10341c0aac0d0702a10341c40ec0d0706830348c21ac0d2304350348c44340d2308270348c11940d2310530348c06740d110435891d810d61eb6043584c4810d611020435843e810d6086a069187e081a4605a20691881e81a4608160691816280d2a086b123b021ac2624086b0881021ac21f4086b04350348c107c0d23034b0348c0b14207904cf810f8133e048611d0813bc09dc099f01c50267c31c4099f09310267c1fcc099f01b7026741a2e0446068b8124847420d0704970341c21bc0d070bd70341c333c0d070edf0341c07140d0704050341c2f640d0701430341c48dc0d0702230341c092423a1067b891d819ee1102067b8854819ee0cd6067b8191819ee0656067b83b5819ee0eca067b83b4819ee20ea067b8186819ee1eb6067b83be819ee1312067b843e819ee1e16067b8886819ee08ca067b8626819ee0cee067b84e8819ee0556067b881d819ee033a067b8341819ee0696067b8890819ee1f82067b8166819ee2282067b8344819ee10d6067b8332819ee080e067a8344c439c0d13085d0344c21840d1308670344c22f40d1308630344c217c1fbd0683891d81a0e08ca0683883a81a0e10fa0683816081a0e058a068388a081a0e21ce0683842e81a0e10c20683833d81a0e10d60683843381a0e117a0683843181a0e10be0fde833dc48ec0cf7076b033dc22040cf7086f033dc19940cf70c95033dc1f940cf70bf3081e419de0fa209d48335c1da40cd7030d0335c1df40cd711650335c323c0cd707d10335c1ee413a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2a10002c0ab4000b103b0002c1134000b00210002c001404d704650135c06740d110005843f800160d860005843d800160d660005807a8001604e6000580848001604ba0005808980016021a000582528001610c60005842f8001611020005843e800161a7a000586b2800161e8e0005857480016000a0a808010c22c400430bcf0010c2ee4004308690010c24740043086509174001604e60005843d800160d660005843f800160d860005807a800161a6e0005824a800160212000580fb80016151e0005876d8001604ba00058493800160226000584408001610fa0005869e800160042000587888001618f6000586f380016035600058002809ae09fa026b82aa809ae0b1e026b8499823e2032f) (ReplayFast.packedGroup 2 0xb123b0002c21fc000b06c30002c21ec000b06b30002c03d4000b02730002c11cc000b032b0002c0424000b01f70002c21bc000b086b0002c219c000b07690002c41d4000b08810002c0c34000b04710002c1df4000b046f0002c34dc000b04950002c2744000b04530002c0aac000b))))
def a5 : List (Nat × Nat) := [(2,0x1d00d601c407a83381620af056827813a07f03881b80a0041), (203,0x76a0e203d419c0b105782b413c09d03f81c40dc040), (217,0x1dac3880f507782bc15a09d), (315,0x2e00ce05402400fa07903881b809a030), (533,0x3880ef07202e015e0ad053027c13a087), (538,0x3880ff07783501700af056829813a087), (615,0x1ac438814103e81e40e2064), (821,0x7e03d41e00ef05d82c015e0ad), (827,0x1f80f007783b41c80cc), (836,0xcbc0c004f0260120021), (837,0x1ac438817103e81e40e2064)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf1f0020c3c44008300650020c457c008301130020c05240083004100a5c0654183d0149891d805262152014980d980526000a014980118052600420149843680526179e0149883a8052610d2014984328052610c20149842e805261e3e01498788805260052014981948052617a20149819580526003a014980328052608e60149843f805260d86014988af80526021a0149868080526178a014984ba8052602260149860780526021e0149843d805260d6601498191805260ed6014983b2805260ed2014987ad8052613120149843e8052617da0149823f8052602120149878a805260292014b85e18052e057e014b81e48052e0696014b85048052e18de014b81198052e0526103a80a4c48ec029310a900a4c2204029302d100a4c3f04029307d900a4c107c0293041b00a4c3d1c0293082700a4c1ec415d901098003804260d0a0198803cc21d400f30be1003cc2ef400f307b104544019e0da20067836a82fb20047123b0011c198c0047089b0011c31540047089d0011c1ba4004706f10011c1bb412e50021891d8008618420021848e80086184a0021844e83152003b123b000ec2f34003b062d000ec21a4003b089d000ec21b4003b0c55048e40016247600058194800160656000580d9800161842000584b88001610de0005843580016092e0005883a80016000a001d800e800861ace002185e680086117a002184348008610c2002184588008610ba002185e8800861e22002180108008e0d12002381fd8008e00ce002388978008e0802062a8010c48ec004301b30010c3084004308690010c21b400430c270010c30a400430f010010c216c004310470010c00a40043014f0010c2474004303230010c11cc004309710010c21bc004307650010c1da4004308810010c0c34004310a90010c3d6c0043077d0010c26240043087d0010c008400470a850011c2a0400470d010011c397400470c230011c324c004704530011c318c004708930011c3c54004704510011c27440047089f0011c247c0047103b0011c0c24004702bd0011c1f1c06950021891d800860052002187b78008610f60021835a80086029e0021843f8008610fa0021802e8008600f20021890a800861e2a0021889780086116a002180c7800861b4a0021891c80086015e0cf6800ec48ec003b0497000ec06cc003b0005000ec0ca4003b032b000ec11cc003b0c21000ec25c4003b0769000ec41d4003b0881000ec0c34003b10a9000ec1df4003b087f000ec21ec003b0975000ec1acc003b06c3000ec0084003b0149000ec3c7c003b0f11000ec0194003b094d000ec0434003b014b000ec008c003b0029000ec0074021308b10084c2f3c021308690084c247402130c290084c309c021308650084c315402130f010084c21840213010900cbc216c032f0bd100cbc2ee4032f104700cbc324c032f0c63053a4052e2476014b81958052e10fe014b83618052e10f6014b83598052e12ea014b883a8052e0292014b878f8052e00ca014b84a68052e021a014b81948052e08e6014b83b48052e092e014b84408052e061a014b83be8052e1502014b82298052e13a2014b824a8052e0f72014b869b8052e1e16014b81428052e0512014b87a38052e0bae014b83298052e1cba014b889783c520293123b00a4c21fc029306c300a4c21ec029306b300a4c25d40293032300a4c0ca40293032b00a4c11cc029301b300a4c30840293097100a4c21bc0293086b00a4c219c0293086300a4c1d940293076900a4c125c0293088100a4c0c34029310a900a4c1df40293085d00a4c23140293086100a4c379c0293086500a4c21a40293086d00a4c247402930c5500a4c04240293089f00a4c0524029709d100a5c0aac029702a100a5c40ec0297014b00cbc3c2c032f07eb021a4052e2476014b843f8052e0d86014b843d8052e0d66014b84ba8052e0ed6014b83b28052e0ed2014b84c48052e1102014b889a8052e1f7e014b86b88052e1c06014b80e2834da0293123b00a4c1dac0293076500a4c1da40293098900a4c2204029307d100a4c1ee4029309d500a4c3c2c02930fbf089a404262476010981958042608e60109824b80426055a01098597804260bee010984e8804261e160109870180426092a0d368010c48ec0043087f0010c1b0c0043087b0010c1acc004309750010c06cc00430c210010c25c40043086f0010c21ac004308670010c218c0043085f0010c1dac004310750010c22040043030d0010c1df4004300210084c2534021301130084c04240293014f00a4c052c0293014300a4c3c7c02930d6500a4c21740293086100a4c21940293086900a4c21b40293089f00a4c2474029302ad00a4c2cbc029308b500a4c3c2c02930b9300a4c44bc029304b300a4c117c16cd0109891d8042608fa010984b8804260ed6010983b48042620ea0109844080426061a010983be804261162010985e78042610d20109848e8042610ca010984308042610ba0109878f8042602aa010980ae8042602b6010985dc80426116a010985e280426055a0109863e80426165e010982fb804261726010981ea80426212a0109857680426059e010981c583902000b123b0002c0ca4000b032b0002c11cc000b0c210002c25c4000b086f0002c21ac000b08670002c218c000b085f0002c1da4000b10750002c2204000b030d0002c1df4000b087f0002c21ec000b04a50002c03d4000b01970002c1acc000b06c30002c09cc000b01090002c044c000b01f70002c0974000b09270002c2234000b000500a4c0084029301490135c22c404d70bcf0135c21a404d7065d0135c219404d708610135c217404d70bd10135c3c7c04d70f110135c37bc04d70f470135c2ed404d711ad0135c2ee404d70bab0135c0ab404d70b2f0135c17dc15d9014984408052610fe0149843e8052610f6014980a7805261a7a0d648010c48ec004310750010c1194004306890010c44bc0043019d0010c3f940043014f0010c052c004301430010c0524004304e30010c323409c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x86d00a5c002402970a7500a5c011c02970c4f00a5c320411650149843d805260d6e014984408052610fe014983618052623ca014985748052618e60149800480526112608648020c0c8c008303250020c1d94008308810020c0c340083077d0020c21f4008302cd0020c3f040083004100a4c0aac029302a100a4c40ec0293042b00a4c0b04029307e700a4c23f41e9d0041891d801060fb2004183b5801060ed2004184e88010614ce004183dc80106084a004183d5801061e160afa8002c48ec000b032b0002c11cc000b01b30002c41d4000b10a90002c21fc000b087b0002c00140083001d0020c25d4008306c30020c00840083086d0020c2f3c008308690020c2194008308610020c21740083) (ReplayFast.packedGroup 2 0x2e12e2000b84378002e10d6000b84338002e10c6000b843f8002e10f6000b80a48002e10ba000b84628002e10c2000b835a8002e10ca000b845e8002e1126000b84ba8002e0d86000b800582ba20293097100a4c21bc0293087100a4c21ec02930f1100a4c3c5402930f6f00a4c1adc0293014900a5c2f340297086900a5c224c0297))))
def a6 : List (Nat × Nat) := [(2,0x1c407a83bc19c0b105782b413c09d), (5,0x7020e203b01ac0d4064030015009e04c014006002e016008002200c), (14,0x76a07803000e0040), (16,0x3b51abc1e0070), (17,0x3b51bb41e0070), (32,0xe203d41de0b105782b413e09d), (51,0x1bb00e605a), (60,0x73e07001980c8060), (132,0x11802a80e006e029010007c032011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8690162c2194058b0dbb0162c2944058b093b0162c2204058b077b0162c129c058b08610162c2624058b03610162c0a54058b059d0162c08cc058b0bd30162c071c05250295891d80a5604d60295849d80a561102029583bd80a5610fa029583b780a5608c60295868280a56178e0295817e80a561b120295859180a561426029587a580a5610420295878580a560eae090a8149c11bc0527045f0149c09ac052704ef0149c223c05270c210149c22d40527091d0149c21b4052708690149c2194052708610149c21740527087f0149c21f40527059d0149c41bc052710710149c0b84052706810149c005405270b230149c29e405270ca50149c022c141d006581358019600ca0293888480a4e08760293832880a4e195e06528135c0cd41ffd0233891d808ce1102023384c4808ce1276023383bd808ce06c202338169808ce209a0233843e808ce0ede0233843d808ce066202338717808ce1cce023387c2808ce1f4e02338880808ce1e46023381f5808ce068202338171808ce14a20233833b828d2039f01cf068b4026610f60099835a8026610fe009988378026620e2009983408026600f60099804b80266012a0099804c808ce15a6023388a28160200f7087f003dc1b1c00f70881003dc21ec00f70cc9003dc3fb400f70025003dc30b400f700cb003dc471400f7007b05b440196111e0065861080196116a0065848e8019610da006584348019608ca00658032808ce1f060bcc80e1c48ec038703db00e1c3524038709c300e1c10641de90065891d80196111e0065861080196116a0065848e8019610da006584348019610ca006584308019610ba006582778019621ca0065886b8019600ca01c3884e81672013f002b004fc053c013f085d004fc21ec013f106f004fc41c4013f1209004fc2f44013f093b004fc2e34013f009f00e1c00ac0387014f00e1c21740387087f00e1c481c03870bd300e1c3964038701c30119c129c04670d0507884070e1e7e01c382318070e10fa01c383b88070e013e01c380158070e029e01c3843f8070e171a01c381988070e1cb201c387138070e1f4e01c382538070e092201c388378070e151e01c386f88070e03d20e8c80dec48ec037b045700dec2204037b087d00dec1194037b01bd00e1c1dfc03870d9300e1c35a4038710ad00e1c43840387075100e1c0a940387029500e1c1dcc03870cd100e1c42ac03870791052d406f6247601bd886e806f6215e10d280dcc09cc0373026f0325406ae185601ab87f7806ae0e3a09a880b3c059c2311019783758065e0dde0197837982fa202f30b1300bcc220402f3078100bcc21ec02f3048700bcc05e4032f017100cbc29a4032f08a100cbc2eb4032f076b00cbc228c032f0cb500cbc129c17650195891d80656199e019584378065610d60195889280656213601958656806560d02052080a5c08ac02970083074a4052612e201498665805261842014984d48223a01730931005cc070c017301bd005cc06ac017301b7005cc223c1875006384338018e10c60063842f8018e218a006386568018e1ace0063845e8018e00c600b98430802e610ba0f108020c21fc0083087b0020c25d400830f6f0020c03d40b09000b891d8002e0eca000b83b48002e20ea000b84408002e061a000b88548002e1eb6000b84c48002e10fa000b88b28002e0cd6000b83dc8002e0612000b82128002e1df2000b81858002e0f8e000b87e08002e142a000b81a58002e0e8a000b81728002e0e6608208002c48ec000b10a90002c2204000b00050005c17ec0cd50005891d800160366000586108001612e2000584378001610d6000583b2800160ed20005824b8001620ea0005844080016061a00058854800161eb600058238800160efa000584c48001610fa000582398001606560005819480016064a00058191800160082000580028002e15d6000b82028002e07fe000b877c8002e0806000b82468002e0fce000b83f18002e0f72000b83f58002e14a6000b84e88002e08a6000b81558002e0542000b81568002e2076000b82268002e001600b9822f802e605a200b9816a802e605b200b9881e802e6120600b980ce802e6090200b98162802e6073600b98344802e6069600b984f2802e6093a00b985d1802e60f4600b98227802e6141a00b981d7802e608fa00b9805c8052614ea014980868052603d20149808a80526179a0149845e80526003a014984348052610da0149844f80526123a0149892380526245e0149862a80526116a014981418052624c21134808ac21fc022b06c308af402e6184200b984b8802e610de00b98435802e60d1200b98433802e610c600b9842f802e610fe00b9843d802e60d3600b9843e802e61e3e00b98650802e61ace00b986b2802e61ac600b9842e802e6118a00b9842d802e612ea00b98359802e60d8600b988af802e6007200b98430802e6021e00b98089802e6022a00b9808d802e6023a00b9805c8052610ca014988ce8052614f601498629805261b5a014986948052618d2014983818052610d20149834280526125a01498436805261e260149833c80526220a0c3a8005c48ec001708810005c1df40017030d0005c1da4001700410005c001400170ef90005c1ee4001709d10005c0aac001702a10005c40ec001704530005c1fac001707e30005c1f9c001703ff0005c101400170aeb0005c0c8c001703250005c0ca40017032b0005c11cc001701b30005c3084001709710005c21bc0017086b0005c219c001708630005c217c0017076b0005c1d94001710750005c42a400170f5b0005c11c40017046f0005c26240017087f0005c21f400170fc10005c23f400170afb0005c0edc0017078f0005c1eac001707af0005c0d2c00170a690005c116c001707390005c0af4001704650005c2934001703af0005c11f4001703b90005c002c02930f1f00a4c359c02930d6300a4c2174029308c500a4c1b0c0293115f00a4c21840293086500a4c21a40293089300a4c21b4029311b300a4c06e40041) (ReplayFast.packedGroup 3 0x9f83258027e04d6009f82778027e10fa009f83b78027e111e009f86108027e116a009f848e8027e10da009f84348027e10ca009f86dd8027e14a2009f82538027e0a0e009f82dc8027e10c2009f842e8027e1e02009f842d8027e208e009f83278027e111a009f84408027e10fe009f843d8027e058a009f81ab8027e083a009f82188027e1dea009f82468027e0eae009f81f58027e1ece009f85238027e13c2009f85e38027e052e009f819f8027e01e6009f86828027e1c3a009f82ce8027e013e02cf87a780b3e209e0bce8162c3e9c058b087f0162c1944058b06c90162c0194058b064b0162c09ac058b04ef0162c21f4058b076f0162c223c058b0c210162c22d4058b091d0162c21b4058b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6510032c32bc00cb06530032c21f400cb076f0032c2e3400cb08810032c1dec00cb093b0032c0e1c00cb042f0032c10b400cb026b0032c13bc00cb0dbb0032c262400cb0065004fc0fa4013f0305004fc365c013f034b004fc497c013f0a13004fc1914013f045b004fc113c013f0bc7004fc00ac013f014f0659401962476006587d38019600ca) (ReplayFast.packedGroup 1 0x32c3e9c00cb088f0032c308400cb08b50032c247400cb086d0032c21a400cb08650032c218400cb085d0032c41bc00cb10710032c1a0400cb087b0032c1adc00cb))))
def a7 : List (Nat × Nat) := [(2,0x3880f507782bc15a09d), (5,0x3880f507782c015e0ad), (32,0x1c407f030013c03f), (49,0x19783880c004f0270120021), (50,0x7101f80fb07c03801920c105802a8152078038818004001e), (61,0x2aa071025c07103700f805e029013008003a011), (76,0x1740aa81c406082840e206e01f00c005e029013008003c011), (92,0xd5e17007c02000e206e0368134060029), (138,0x1c40a00104060020), (164,0x6b10bc03e010007403881a80c8037), (165,0xbf81fc0dc06b027813407602d), (179,0x5e010007f03c815406e019), (188,0x1c08d5e1c407e828013a09a03081780ba0500268080032014), (202,0xe203c01c20c004f81c0080015), (203,0x3a003800c0023), (213,0x35785e01c008003c81c40d406403001680ac037), (220,0x3e01e00e004081fc0c0041), (222,0xba01c40600244082021), (225,0x4001fa0ec073033417609d), (231,0xbf02000fe07603881ac07c03b), (281,0x1c408083e81f00f007303801920c105682a815209f), (309,0xe20304152091), (329,0xe203e01c00c105502a414209b03c01b00c003c01800b404001e), (330,0xc681c407f83e81c00c105802a8152080038818006001f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1102b24074608e601d1843f80746036e01d180d480746035e01d18166807460d8a01d181688074604d601d184c5807461aca01d1826080746099201d1842f807460e3201d18431807461b9a01d184338074603a202d3843580b4e1996086e8168c3c4405a305610168c156405a305570168c231405a307190168c373405a308630168c074405a308670168c332c05a3086f043540b36058a02cc8167c0544059f01c50167c05fc059f07f70167c0924125d02cd878880b36097602cd819982f02058b026b0162c0cc4097902c3849d80b0e110202c383bd80b0e171a02c3843e80b0e105602c387d380b0e10fe02c3843d80b0e101a02c3826180b0e0b3e02c382ba80b0e16da02c3819980b0e0ab602c382b380b0e036e0d10815ac0714056b0155015ac1fdc056b0c71015ac06bc126902b1800c83b4a0547087b0151c1ae4054701b70151c001c05470f55055040a5e038a029780bf80a5e186202978123824ba052b0567014ac167c052b113d040740a4e2476029382be80a4e0aea0293828680a4e00de0cb880adc108c02b707ab050d402be247600af849d802be110200af83bd802be171a00af843e802be105600af87d3802be0ede00af84c4802be10f600af8166802be1ad200af8892802be015e015b838f8056e1896015b849c8056e1afe015b88d08056e0e52015b83918056e0852015b83cc8056e1436015b83d48056e0f56015b84f38056e0fe2015b81b08056e067e015b81908056e160e015b87d48056e0f66015b85248056e082a0aec8057c48ec015f11250057c35a4015f08810057c0b34015f093b0057c1dec015f0b8d0057c21f4015f082b0057c3e9c015f09890057c02bc02b7118300adc3f2c02b709e700adc1fc402b7095700adc40ec02b702c300adc0d8402b7073d00adc40bc02b70dc700adc108c02b7075300adc1eac143500af891d802be224a00af86b4802be110200af8166802be127600af83bd802be171a00af843e802be105600af87d3802be0ede00af84c4802be015e015b852c8056e12a2015b83a98056e0f52015b891f8056e1632015b881e8056e1436015b84f58056e1ea2015b83d18056e0846015b81a58056e09ee03608057c48ec015f11250057c35a4015f08810057c0b34015f093b0057c1dec015f0b8d0057c21f4015f082b0057c3e9c015f076f0057c2624015f00af00adc40ec02b709cf00adc0b0402b70dbf00adc0c6c02b709eb00adc0d8402b7073500adc10c402b707ad00adc0d2c02b707a304aa402be247600af8892802be1ad200af8440802be059a00af849d802be0ef600af85c6802be10fa00af8415802be1f4e00af87c1802be0ede00af84c4802be10f600af8150802be0e7a00af83a0802be248600af81b0802be068600af819f802be058600af8218802be214600af83a9802be162600af8534802be14a200af847e802be0f2200af83cc802be147600af84af802be19360fa8804fc48ec013f02a3083c4025610f60095835b8025608ca0095853d802560b02009583408025622d210708045c2fc401170b8905f44022608e60089843e802260ede00898430802261af20089819b80226065e0089888a82f1a010f087d0043c1dbc010f09f50043c0ad4230d004784408011e10fe004780238021e06a6008782368021e10fa008783b78021e171a008783bd8021e1276008781c38021e094e008787d38021e0ca2008786578021e0ca6008781358021e09de008784478021e18420087845a8021e123a008784368021e10d2008784328021e1b760087824c8021e0a0e008782dc8021e10c20087842e8021e1e020087842d8021e208e0087843d8021e0b3a008788378021e20e2008781738021e05d2008786ef8021e17aa008780328021e17a60087864e8021e0eaa008788a58021e062a008780798021e0112008788d48021e010e008b85e78022e092a008b81ef8022e138a008b885a8022e2096008b81a18022e05620f4e8044c48ec0113044f0044c002401130b2d0044c291c011306350044c0fac1de90087843f8021e10f6008780798021e2356008783408021e0d6e0087849d8021e123a0087843e8021e2352008785e78021e07be008780438022614f60089802c80226012a008988a280226134e008984a580226112a0089889c8022605820a168043c21ec010f087f0043c03cc010f087d0043c116c010f00af0043c00f4010f0f4f0043c2fb4010f04550043c3654010f023d07fb4019610f60065835b80196123a006584368019610d2006584328019610c20065842e8019610fe006580e380196002a00658507801960116006580448019604760065862b80196228a006586ca8019617da0065863f80196007a12548023c21f4008f076f0023c2e34008f08810023c1dec008f093b0023c0e1c008f04a70023c3e9c008f06510023c32bc008f06530023c21fc008f06c90023c09ac008f04ef0023c223c008f0c210023c22d4008f091d0023c21b4008f08690023c2194008f0dbb0023c141c008f05b90023c2184008f085d0023c3c04008f085b0023c411c008f09890023c011c00cb03610032c0a5400cb106f0032c41c400cb0ddf0032c2f5400cb11010032c2f4c00cb01c701494011e10fa004783b78011e171a004784408011e0ef60047849d8011e070e004782538011e0ca2004786578011e0ca6004781358011e09de004784478011e18420047845a8011e123a004784368011e10d2004784328011e1b76004782178011e008e0065868280196178e0065817e8284a008f0fa70023c09ac008f04ef0023c21f4008f076f0023c223c008f0c210023c22d4008f091d0023c21b4008f08690023c2194008f0dbb0023c1944008f08810023c1dec008f05070023c16e4008f08610023c2174008f0f010023c216c008f10470023c21fc008f087b0023c41bc008f10710023c377c008f06810023c2f54008f11010023c2f4c008f01c70023c0054008f00650023c2f14008f015b0023c0024008f00a50023c011c010f0087004fc2b4c2385) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x87f0038c127c00e30a510038c0b0c00e301d10038c01c405a3026b0168c0b1405a304c10168c132405a306c50168c1c64059d007187d3801c603a20071843d801c60d7200718788801c610ba00718430801c610ca00718434801c610da0071848e801c6127600718440801c60ef6007185c6801c610fa00718415801c6094e00718239801c605a200718264801c610ee007182be801c60b22007182b0801c6066600718923801c602a20071803880b4e0ada02d3869080b4e039202d384cb8331a05a3093b0168c220405a3077b0168c2e3405a3087d0168c20ac05a304a70168c3e9c05a304730168c21fc05a3087b0168c1b2405a307190168c0b3c05a304c10168c15c405a305590168c0ccc05a3) (ReplayFast.packedGroup 2 0x58704a70161c21fc05870a510161c335c058704c30161c1304058704cb0161c0544058701c50161c05fc058701d90161c0894206501d1891d8074604d601d1816280746098e01d1826480746226e01d1889e8132a00e3093b0038c220400e3077b0038c2e3400e3087d0038c20ac00e304a70038c3e9c00e304730038c3e0c00e3))))
def a8 : List (Nat × Nat) := [(35,0xe203f01f00e006082c0152078038818004001e), (50,0x1bb0aa81c404e026010007d03880c005a02a0100074032011), (56,0xe203f01c00cc06082b814009e03c81c403c010), (67,0x7101c00c10508278138098), (68,0x6342aa07102000f106082c407c011), (69,0x3a004a01c0071035018007003701800a4048008), (74,0x1740aa81c409404782300c105080c005201900b0044010006), (79,0x1ac0cd05d828013a08b), (87,0x3880cc060828013e09d), (173,0x2020fb07003741a80cc), (232,0x7101f80c105882a413c07803880bc03c010), (329,0x7101fc0fc07c838015c09e04c00b803c011), (330,0xe204041f80e006082b013c078038818005e01e), (331,0x10007d03a01c40c205802680f0040011), (337,0x71010007903a01c40b00300148080032011), (344,0x100071037014009a03c01800b4048011), (346,0x1d58e0617004001f40f207102680c005e011), (353,0x38810107f03f01e00e006602780fa07103400bc03c010), (358,0xe2030416209e01600a003c010), (359,0x8003e81d00e20680308134078030)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x258440800960ef6002585c68009610fa0025841580096094e002587d38009608e60025843f80096004a007f82be801fe0aea007f8464801fe0af6007f82b8801fe0af2007f80ae801fe10ce007f889b801fe1972007f80e2801fe1112007f8435801fe0526007f8258801fe00d6007f8623801fe10de007f8298801fe0492007f84b8801fe18e2007f8641801fe1b82007f8643801fe0aae007f863a815ba004b123b0012c06c4004b00710012c3c44004b085d0012c2184004b08650012c21a4004b086d0012c2474004b0c550012c21cc004b093b0012c2204004b077b0012c2e34004b087d0012c20ac004b04a70012c3e9c004b04730012c072c004b05a70012c21dc004b059f0012c1644004b11370012c0574004b0d710012c381c004b0025003fc37bc00ff0a8d003fc158400ff01c9003fc0cc40ad90025883e8009610f60025843f8009601e60025849d800961102002583bd80096171a0025843e80096105600258253800961f4e002582398009604c2002580f78009603e2002580f9800960a4e00258012801fe185a007f88e2801fe0ac2007f8198801fe0ada007f8362801fe00fe0f2880e5c21ec0397087f00e5c03cc039701b100e5c01c403970f1100e5c21740397086100e5c21940397086900e5c21b40397091d00e5c24ec0397088100e5c1dec03970b8d00e5c21f40397082b00e5c129c03970fa700e5c11cc039701cb00e6c166c039b08b500e6c1624039b080f00e6c0a54039b015500e6c0714039b01d900e6c34bc039b033100e6c2a34039b00ad00e6c02c4039b020900e6c156c039b01f300e6c3484039b0edd07c04072e247601cb843f8072e0d9201cb843d8072e01e601cb87888072e10ba01cb84308072e10ca01cb84348072e127601cb84408072e0ef601cb85c68072e10fa01cb84158072e094e01cb87d38072e08e601cb80ae8072e039601cd85eb807360aa201cd82c7807360b1a01cd844f8073609f601cd843580736226e01cd865c80736111201cd84b88073610ce01cd82c98073600de01cd80358073610c601cd80ec80736227a01cd8112807360a1e01cd82998073610be01cd846380736193201cd83a7807361dfa01cd819880736189a01cd842d80736195201cd846280736207601cd8823807360d6a01cd870d80736089601cd86968073603e601cd86168446a0397015d00e5c21fc039706c900e5c3c440397085d00e5c21840397086500e5c21a40397086d00e5c24740397093b00e5c22040397077b00e5c2e340397087d00e5c20ac039704a700e5c3e9c0397047300e5c07140397017f00e5c0734039701d100e5c072c0473007f011cc006404730a0f011cc07c40473023b011cc31c404730fb104cb40746247601d187888074610ba01d184308074610ca01d184348074610da01d1892380746225a01d1889b821e2039b01c500e6c0764039b0c4700e6c092418e101cb843d8072e10fe01cb80798072e1e2201cb842e8072e10c201cb84328072e10d201cb84368072e123a01cb849d8072e110201cb83bd8072e171a01cb843e8072e105601cb82538072e1f4e01cb82398072e135601cb862c8072e12e201cb86138072e10de01cb84358072e10ce01cb84318072e10be01cb84638072e1dfa01cb81988072e10b601cb86548072e118a01cb88238072e0d6a01cb86908072e132e01cb89168072e18e201cb80128072e03de01cb80f9847120363123b00d8c01c403630f1100d8c21740363086100d8c21940363086900d8c21b40363091d00d8c31540363093b00d8c22040363077b00d8c2e340363087d00d8c20ac036304a700d8c3e9c0363047300d8c3e0c0363076f00d8c26240363002100d8c16840363059900d8c162c036305a300d8c15dc0363088900d8c226c036301b100e5c44c403970f5300e5c44dc0397006f00e5c01ac03970d6f00e5c14440397053500e5c47ac03970c9900e5c1d3c0397056900e5c31340397103b00e5c0aac03970cdd00e5c33b403970fd900e5c1f94143501b180bf806c61f0601b182bb806c6127601b18440806c60ef601b185c6806c610fa01b18415806c6094e01b187d3806c608e601b1843f806c6035a01b18235806c60ffe01b1803f806c6039a01b188ad806c6003201b1811d8283a035b123b00d6c1c64035b0ccf00d6c21bc035b086b00d6c219c035b05a100d6c2224035b089b00d6c21fc035b06c900d6c15dc035b112b00d6c3c44035b085d00d6c2184035b086500d6c21a4035b086d00d6c2474035b087b00d6c1574035b0ca900d6c0544035b092f00d6c2e94035b01cb00d6c1c24035b097300d6c0814035b01ad08004054610f60151835c8054610fe015180798054622560151843e8054604720151811e8054604960151887b805461a460151867b8054622f201518042837b200e30f110038c217400e308610038c219400e308690038c21b400e30fa70038c3e0c00e3093b0038c2e3400e308810038c21fc00e3007100a8c008402a3059900a8c131402a3058b00a8c168c02a3057700a8c335c02a30b6d00a8c0ccc02a306c900a8c223c02a3055d00a8c15a402a3007f00a8c456c02a3023b05c7401c6247600718788801c610ba00718430801c610ca00718434801c610da0071849d801c61102007183bd801c6171a0071843e801c6105600718253801c61f4e0071843f801c600e2015187a28054603a20151816280546058601518168805460986015182638054609820151825d80546226e015180a8806c6038a01b180d880b4e099602d3862380b4e1c1602d381248405a05a30f110168c217405a308610168c219405a308690168c21b405a3091d0168c335c05a303330168c44b405a3055f0168c37740ad502c582d380b1619ae04c88161c3e9c058701d10161c3c440587085d0161c2184058708650161c21a40587086d0161c24740587093b0161c22040587077b0161c2e340587087d0161c20ac05870f830161c0b0c058b04390162c131c058b112d0162c157c058b03330162c37740ad5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf84b88003e0af2000f84448003e08ae000f84408003e0d16000f84958003e0fee000f82b98003e036a000f80d48003e0ade000f87c08003e076a000f867a8003e0e22000f87d98003e0476000f85b58003e08a6000f800a8003e001e007f8298801fe12b2007f883c801fe089a007f81ee801fe072a007f84a7801fe0762007f83a48292a00e3015d0038c1c6400e30f110038c217400e308c90038c219c00e3086b0038c21bc00e309710038c15e400e304730038c071400e3017f0038c0b3c00e30dcd0038c24bc00e301b70038c06a400e301af0038c091400e305570038c3e0400e303310038c1c3c00e305630038c006415390025891d80096036200258038800961e220025842e800961276) (ReplayFast.packedGroup 2 0x7c0574001f07190007c21fc001f06c90007c2204001f01c70007c003c002b11db000ac06bc002b00cd000ac43bc002b024905654003e2476000f80e38003e092e000f838c8003e10fe000f83648003e09f2000f82a78003e17ba000f842f8003e1dfa000f842d8003e208e000f87888003e10ba000f84648003e10ce000f84358003e10de))))
def a9 : List (Nat × Nat) := [(7,0x1c407f833415c0a004f02000fa07903881bc0c203001700b403c011), (18,0x3880fc07003301820ae05002780f001e), (56,0x1820b1057027810007d03c81c40c204d01e00b803c011), (168,0x1c40be83c013c08003c81c006002f014809803c011), (214,0x3880f005702a013c08003e81e40e005c02680c003c011), (216,0x3880fc07003301820ae05002780e001e), (232,0x1d043880c104f01f80f001e), (354,0x7101f809e03e01e003c010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23f83bd80d7201d7123b0075c11dc01d700eb011fc420c110d023d8133808f601ea023d88dc808f6047e0da68041c0064010700830507408ee0eea023b819b8383a0473123b011cc3bec0473038f011cc0fd404730e49011cc0efc047303d3011cc4174047311ff011cc26740473037508db408662476021981b7808661dda02198828846da042f123b010bc209423cd01f18672807c605da0d5e80f7c175403df05d100f7c170c03df05cf00f7c0f041f19018581a4806160f9a034480b5c05ac030b014700c2c063c030b096b00c2c06140bbd01cd813c837a20397086700e5c42ec17b501a781548069e095601a781d38069e239e01a785018069e140201a783a78069e051601a78817840ea027b04ab009ec11cc027b02a7009ec1e1c027b013d00d3c0e9c034f11cf00d3c280c034f0a0100d3c1d3c034f028b00d3c40bc2075013d8239804f60956013d8153804f60f0e013d80e4804f60f2e013d8243804f617a2013d83c4804f6128e013d8842804f608aa013d881f804f620aa013d8442804f6110e013d8788804f6205a013d8081804f6020a013d807c804f610ce013d8464804f6013a013d809e8069e0ece01a7852c8069e205e01a7822f8069e212601a785008069e078a01a781e18069e0b8a01a782e48069e0b9a01a7840c8069e03420eb8809ec48ec027b0885009ec251c027b0455009ec12ac027b01c9009ec2f44027b0861009ec2194027b0869009ec21b4027b0fb5009ec274c027b0747009ec1f5c027b1093009ec3bd4027b0a01009ec123c027b047d009ec0f14027b03c3009ec333c027b0f91009ec354c027b123d009ec1714027b05c9009ec1734027b0e53009ec4904027b0915009ec04c4027b0ebb009ec2064027b01a7009e407260eb201c983dd8274a038f115300e3c4214038f02a700e3c1e1c038f109100e3c1d9c038f096f00e3c1eec13a501c5814680716060609e280e0c086403830aa900e0c238c0383045300e0c116414b501bf811282102037703bd00ddc281403770a0100ddc0a94209101b780fb806de1e8201b7871282d4a00df07730668401ae090e006b80ba801ae1462006b860c801ae09360ad88007c48ec001f0f830007c15dc001f0b8d0007c24ec001f087d0007c1dbc001f000f0035c15f400d70f710035c15d400d7015d0035c220400d7077b0035c20ac00d7043f0035c15ec00d7087b0035c10dc00d7057f0035c080400d70f110035c217400d708c90035c219c00d7086b0035c21bc00d709710035c01ac00df05310037c15e400df08890037c2f7400df085f0037c115c00df04a70037c3e9c00df04730037c3ea400df08c50037c06dc00df01af0037c15c400df00070037c143400df074f0037c01bc03770c4d00ddc42840377031d00ddc120c0377081100ddc28840377049b00ddc088c037711fb00ddc37041905006f891d801be0e9e006f849d801be1102006f83bd801be171a006f843e801be1056006f83b7801be1312006f80da801be07b2006f8214801be07a2006f881e801be2226006f866e801be057e006f87ae801be2076006f8588801be0e5e034a8003c01bc000f00070879406d6127601b58440806d60ef601b585c6806d610fa01b58415806d6094e01b58676806d614b601b586b0806d608b201b58037806d602da01b5800384012035f088100d7c21fc035f03db00d7c0fe4035f02ad068f406a6247601a981ed806a6110201a987d6806a619da01a988df806a6055a0fa88035c48ec00d70b8d0035c24ec00d7087d0035c1dbc00d70f110035c217400d708c90035c219c00d7086b0035c21bc00d709710035c308400d7000f0035c21dc00d70f710035c15d400d7015d0035c220400d7077b0035c20ac00d7093d0035c21ec00d704370035c15fc00d702010035c1ae400d7043f0035c15e400d708890035c129c00d70fa70035c11cc00d7087f0035c1a6c00d706c70035c01ac0353007f00d4c0334035300f300d4c320c03530a8f00d4c3b2c035301a900d7c155c035f0f8100d7c0cc4035f01bf02b1403ce0df200f38883803ce0df600f38110803ce11c600f3885e803ce0d0e0c168066c1fdc019b0a8d0066c06bc1905007f80fd801fe0446007f885e801fe23160c168007c48ec001f0f110007c2174001f08c90007c219c001f086b0007c21bc001f09710007c15e4001f08890007c24ec001f08810007c1dec001f0b8d0007c21f4001f082b0007c3e0c001f04a30007c003c00ff04a5003fc32bc00ff0ca3003fc127c00ff0447003fc009400ff0575003fc0a4c00ff006b003fc37140a61000f891d8003e10fe000f83648003e1e22000f842e8003e1192000f84338003e10d6000f84378003e12e2000f84d58003e0af2000f84448003e1276000f84408003e0ef6000f85c68003e10fa000f84158003e094e000f87d38003e08e6000f843d8003e0afe000f80e88003e1c8e000f838c8003e0aea000f80ae8003e001e007f8038801fe151a007f8111801fe0492007f889f801fe1b3a007f85c18306200e309710038c070400e30cbb0038c1a2c00e301a905474003e2476000f87888003e10ba000f84648003e10ce000f84358003e1f4e000f849d8003e1102000f83bd8003e171a000f843e8003e1056000f82538003e10fe000f83648003e10de000f84b88003e1356000f80e88003e0afe000f87238003e0aea000f80388003e17ae000f838c8003e0872000f827c8003e0a9e000f85ee8003e10be000f877e8003e10b6000f88238003e0af2000f84448003e08e6000f83b78003e10f6000f824b8003e001e007f82b1801fe0662007f8462801fe036e007f800a801fe22e2007f80dd801fe0382007f865d801fe0292007f8495801fe0e0a007f810b801fe0ae6007f8511801fe183a007f8227801fe000e007f8649801fe0ade007f8286801fe08a2007f81da801fe191a007f881d801fe057a007f81cc801fe1b22007f8512801fe1236007f83ca801fe0792103c800ac21f4002b087b000ac07bc002b0223000ac348c0d15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x26d84ac809b6179a026d8434809b610da026d8614809b6123a026d862c809b604d2026d843c809b604da027187ce809c604f20271813e809c60b62027188368226a04db123b0136c2f3404db08690136c21b404db0c290136c247404db0c590136c1bd404db08890136c09a404db08790136c430404db113b0136c35b404db028302d8409a604da02698134809c604e202a5829e8226a052b0055014ac1b2410590293817b8499a03270bdb00c9c218c0327085f00c9c133403270eff09194014e0956005382548014e071a005381c78014e1e32005383f68355a005f01930017c00bc00a70053088c40a2e0326028b84ac80a2e121a028b80298446204cf0f6d0133c29dc04cf06e305cf408fe06c6) (ReplayFast.packedGroup 2 0x4e3123b0138c220404e3087d0138c106c04e304190138c3bd404e30cdb0138c29bc04e30407081e403260ed600c983b380326110200c983be8032610fe00c9852e8032605ba00c9816d80326146200c981aa82742018f08810063c21fc018f00c70064c03241b95026d891d809b60dea026d8444809b60cce026d8334809b60cda))))
def a10 : List (Nat × Nat) := [(3,0x38808003f81e40e206101800a4032011), (7,0x1c406082b81500a004f00b803c011), (10,0x6b10e205c410007d03c81c4060029), (23,0x4780b604f01b808003e00b), (41,0x5550e28354180040), (53,0xd6217807e83e81d80bc04001e40c205f02e815007001d), (55,0x1b00b704e8264122088), (56,0x1d58d621c404001f40f207103701b40a0030), (63,0x1ac42e20f804001fc0f206102800dc04001d), (65,0x9601b00d604d01d80c005a011), (99,0xe2058410007d02e00fc04001d), (100,0x3880fd07603801800ad050826012a090), (102,0xeac7030b802000fe07903881b00a0030), (117,0x1c507202ec1600af04201fc07e037), (121,0x1ac41f008003f81e40ec06d03281840a003c01c00c804001d), (158,0x174038a0dd05682a014009d0488210062028), (181,0xb001f40c204f024808003e019), (194,0x39c17c0b805b82c812c036), (201,0xaaa0c00480100024010), (211,0x38a0dd06682f01600a80500274122084), (212,0x1c407e83341820ae0500274132090), (215,0x7102020fd066830415a09d), (218,0xba41c406e030414009e04e82300f206803080a403c011), (219,0x14104001d00e206c03401940a0030), (221,0x3c419e0b00500274122088), (223,0xbf02000fe07d03b013c07c03b), (224,0x17906e02f014009d03a01b007803801900b4054024), (226,0x2e016e0b00548290122087), (227,0xdc06783141600ad0500274122084), (228,0x1ca0c505e02c015a08c), (229,0x18dc38a0c0), (230,0x7d03c81840bc05002480a4040019), (247,0x3e01dc0e805802a00f80780380180090028), (248,0xba4100070830417c0b8058028403c01c), (267,0xe283f41e20e1066830415a07c), (268,0x8003fc1fa0ee072038418209f), (284,0x2000ff07e83c41c80e10668314182045), (285,0x3c418a0c105b02b8152085), (286,0xb603f81f40f207403600ec06e026), (287,0x3e81820bb05902bc15403a), (307,0x155023805b02280f004001d00c8050022006), (308,0x1daceac7410e202040fe061), (310,0x3880c00408184080023), (312,0x1c407e83ec1f20e606c03241700ad), (325,0xaa811e042016c09e037010007c00c004), (329,0xe1064826412c091), (330,0x9d01f40f405b01f00ec05401f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d70116c39bc045b11010116c3814045b0d8f0116c2724045b103b0116c3884045b02910116c1cec1f09021583958085614e2021583eb82712014700ab0051c028c042b08c7078f4079621f601e584308079610ca01e584348079610da01e5848e8079618aa01e586b780796015601e580518134a03af123b00ebc1dd403af083300ebc38ac03af008d00ebc1e2403af03e700ebc3bd403af075500ebc39bc03af110100ebc3c1c03af0f0500ebc058403af09c900ebc1f7403af09c500ebc40ec03af0afd00ebc28bc03af03ab00ebc0a4403af0f8900ebc28dc03af0f8500ebc419403af103d00ebc1cec03af07370530405d61472017581658338a02cb086300b2c43ec02cb0ee1046440586062e1100806ec48ec01bb0ed1006ec433c20c900bb87ac802ee068e00bb8164802ee0eba09e28056c0f9c015b03010056c205c147d008d81e6802360fca0a3c801ac48ec006b0c95001ac17c4006b05f3001ac384c006b0bc7001ac1f84006b10b904324004e1c1a001381268004e04a2001380eb8004e03b2001380f28004e092e001381008004e0416001381048004e0176001386108004e12e2001384378004e10d6001384338004e10c60013811b8004e0342001380898004e123a001384628004e17a2001384308004e1192001384328004e10d20013874c8004e11620013843e8004e10fe001384408004e015a001386898004e166a0013845e8004e0ede00138009800d602c200358239800d6006a008d86a2802361f4e008d807a822d200270c210009c25c400270bd10009c2184002708650009c3a640027087f0009c21a400270c270009c30a40027086f0009c21ac002708670009c218c002708c50009c3c040027085b0009c411c00270c250009c03740027008d0009c01740027091d0009c466c00270eb70009c2efc002706c50009c3f14002706990009c370c00270aa30009c31ac00270d250009c3c3c0027001300b2c227c02cb0c7f00b2c059402eb02f300bac12e402eb015d045a4059624760165822b805961d4e0165882f805961012016587888059621d2016584db8346202c30bd100b0c218402c3086500b0c21a402c30f5b00b0c308402c3097100b0c21bc02c3086b00b0c22f402c3086700b0c218c02c308c500b0c21fc02c30c2500b0c07b402c301a100b0c023402c3091d00b0c3c5402c3016100b2c354402cb08b500b2c057402cb0f4100b2c03d402cb101b00b2c2efc02cb06c500b2c3f1402cb0dc300b2c2a8c02cb0c6b00b2c3c3c02cb045300b2c227c02cb03db0676405862476016184b88058610de016184358058610ce0161843180586118a0161878a805861eb6016185e88058610c20161845e8058610fe0161848e8058618aa01618612805861116016180f680586034201618046805861122016186a780586116a016180ae805861e820161807a805862036016182dd805860d8a016188a7805861b8601618635805861e1e016186e28171a01eb0465007ac41cc01eb0f43007ac200c01eb017505d6402a601520b7c8058c11cc0163032d0058c2df41189007d862d801f60342007d812f82ed200bf0191002fc118c00bf0caf002fc141400bf0bcf002fc129400bf110d002fc30a400bf0c21002fc25c400bf08b1002fc21a400bf0865002fc218400bf085d002fc3c0400bf085b002fc411c00bf087b002fc21fc00bf00f5002fc24ec00bf091d002fc315400bf1073002fc427c00bf06b7002fc017c00fb02a5003ec355400fb015d003ec13c400fb007d0058c2eb401630c5b0058c05840d59007d8440801f60ef6007d85c6801f61276007d843e801f60ede007d81c3801f608e6007d843d801f60d6e007d8252801f6221a007d8610801f612e2007d8657801f610fe007d807a801f6179e007d802a801f617de007d8116801f600fa00b1812b802c6153200b18488802c61c1a00b18778802c60162016585be80596164205ca802fc48ec00bf04a5002fc443400bf0c21002fc25c400bf08b1002fc21a400bf0865002fc218400bf085d002fc118c00bf087b002fc427c00bf1073002fc32bc00bf0505002fc2f3c00bf0c29002fc3c0400bf085b002fc411c00bf091d002fc315400bf0647002fc222c00bf0381002fc017c02cb06ad00674017e2476005f843d8017e0d6e005f80c88017e195e005f82828017e179e005f82528017e221a005f86148017e1842005f84b88017e1162005f84348017e10ca005f84308017e10ba005f87808017e10b6005f88238017e123a005f862a8017e0c8e005f84458017e10fe005f807a8017e10fa005f83b78017e02ca005f80b08017e02da005f85d68017e1122005f802a8017e17de005f81168017e1922005f82228017e00be0215803e8085604ae0215854c808561222021586aa8085619b202158706808561de2021580588085602ba021586dd80856136e021585be80856150a021582e58085605fa0dd88067c21ec019f06b70067c0644019f0caf0067c1294019f110d0067c21fc019f00f50067c2204019f0ab10067c0574019f00210067c1114019f08910067c0804019f0d090067c3ef4019f00cf010ac2b8c042b008f010ac085404c706b106d54094e03220253843d8094e04020253843f8094e01ea025388eb8094e155e025386048094e2332025384d78094e04ae0fc280bec308402fb087b00bec41bc02fb107100bec05b402fb068100bec05f404a702530131c097c04c702630155c366c0bf102a9843d80aa610fe02a9807a80aa6002202a9883780aa6032202a988eb8200a054b08810152c1dec054b087d0152c1dbc054b0b8d0152c0224070d028382ff80a0e0c2e028383ad80d6a04fb123b013ec3c0c04fb039701d84045e2476011784098045e178a011784418045e104a011785c88045e08f60117863c8045e1162011784328045e21020117870f8045e21120f248065c1b3c0197087f0065c220401970fd10065c0444019701170065c29dc01970e550065c032c22f5001982a28006600320538813cc0a241f31) (ReplayFast.packedGroup 3 0x82900a3c43e4028f0ed700a3c2194028f045900a3c0684028f00ab00a3c0274028f04d500a3c136c028f04bf00a3c12d4028f04d700a3c051c045b018f05724068610d201a1843680686123a01a1862a80686205a01a184338068610c601a1842f80686171a01a182548068608ca01a18667806861f2201a186aa806861d1601a187298068618f201a1845a80686181a01a180a380686245601a186e9806860342022d82a0808b61e36022d829f808b62252121c80ebc48ec03af038300ebc1d5403af0c6d00ebc2e3403af04ab00ebc0df403af037900ebc0e1403af077700ebc0ba403af02ef00ebc0be403af008d00ebc20cc03af017500ebc0f9c03af0ef500ebc085403af078900ebc44e403af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x113900a3c2e34028f04ab00a3c12a4028f037d00a3c0de4028f038500a3c1194028f045d00a3c0be4028f02ef00a3c0ba4028f02f500a3c0a44028f0b2b00a3c2574028f0f8500a3c351c028f047b00a3c204c028f038f00a3c3814028f03ab00a3c1cec028f05bf00a3c3bac028f09c700a3c3884028f01d700a3c421c028f0fe900a3c103c028f) (ReplayFast.packedGroup 0 0xa3c48ec028f037f00a3c0e0c028f075500a3c40ec028f0b4500a3c114c028f))))
def a11 : List (Nat × Nat) := [(9,0x1da8d5e11f05401fc0ee07103780dc050011), (12,0x66030015809c020007002200d), (26,0x7003141700b605802b815a0a903e01e00c002e), (47,0x1c407e03381820a104001fc0c204e010007c038011), (62,0x1c404001fc0c2057028008003e019), (70,0x2000f907b0354170099), (81,0xbf40ac04801c4082031), (84,0x4a00e206501c00a404c011), (86,0x8003e41ec0e705c02c015e0a9), (88,0xbf45d109403041620af0388194070026), (93,0x1ec0be05c02dc1600a90530284132036), (101,0xe20170082030016808003a00c), (103,0x3b49abc38816008083f018208003f81840b002000f806402c011), (110,0x8003f41f20f60758334170099), (122,0x3811abcba0160060828410006102f01580a0018), (139,0x35807141bc0d4068033417c0b0050013809003f), (163,0x3e81dc0e406503041740ae05682a41420990468228108041), (176,0x3ac19a0bc05802b415208b), (178,0xc6c0ae0560240082031), (186,0x10007c83d81d00b805802a4142099), (190,0xed46af2e815503880c105082000fe079030808003c011), (242,0x3f81e00ac04801f8082031), (266,0x7583141820bc05802b4152085), (297,0x702357955038808003f81e40c205c010007c03a011), (316,0xe203e418009c04081c40c201c), (318,0xf107383901bc0d0067832819204e), (321,0x1f40ce06602f817809a0270130074036), (338,0x6342aa07102000f106082f807c011), (340,0x1c08d5e5d02aa07101820a104001fc0c205c028008003a011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc67011bc3114046f005d011bc08dc04a30ebb06cc4037e0d3600df83598037e0d8600df82558037e095200df80ae8037e194200df842d8037e04a200df85bf8037e023200df80628037e01be025780858095e016a025786e48095e01aa025780698095e050a0257836f8095e0dca025784478095e09ce0257809183c4a04a30bbb0128c22c404a304eb0128c25e404a309710128c330404a302850128c24d404a3010b0128c07dc1261015d835980576041a015d85dd805761162015d84bc8057612e2015d8665805761842015d86ea80576111e015d808c80576050a083a800fc1184003f0861000fc2f1c003f085d000fc3c7c003f020d000fc007c02bb015d0128c055404a3063d0128c18e404a304430128c0f5c04a302f305054007e041a001f878a8007e0d36001f83598007e0d86001f85c68007e0952001f81168007e003e02518013809461e220251811b8094614ea025188f7809460006025181288095e02360257841d8095e1d82025782538095e050a0257889a8095e06de10a48128c48ec04a3069b0128c1acc04a300b50128c372404a3049d0128c425c04a30cbf0128c16dc04a305b50128c46e404a310630128c10dc04a310990519408de247602378359808de021a0237805e808de107602378760808de016a02378253808de050a0237889a808de093a0237884c828ca045b0a810116c024c1511020d85bf808360056020d80a78083601260a8080a2c21b4028b0bcf00a2c31dc028b086900a2c2194028b086100a2c2f1c028b085d00a2c2dfc028b0f1f00a2c024c028b002b00a2c051415010207891d8081e1f220207834d8081e0d66020783618081e123a020780108081e184a020784478081e11120207844d8081e18b2020780948081e02360207808e8081e016a020788dc8081e01aa020780698081e040a02078103808360dca020d85d680836024e09288094c48ec0253010b0094c3cb4025304a70094c09bc025308b50094c21e40253105d088e401d624760075873b801d60926007583d9801d6205a00758433801d6171a00758082801d601f60075807f801d621f2007580d0801d6049a00758432801d6117600758667801d61f220075891e801d60d3600758434801d61ca600758920801d610da0075843a801d6123a00758010801d6226200758102801d61d3a00758070801d6043a0075806a801d601a6007584c2801d6153e00758510801d60dca0075843b801d6093600758604801d6175200758518801d6208608b48004c48ec001307830004c0cc400130b8d0004c12ac001302150004c0c5c0013103b0004c1f5c001309c50004c0c54001307df0004c1f74001307db0004c0c440013046d0004c44e4001304930004c1ed4001307b30004c1dd40013102d0004c219c001304a90004c2d340013022d0004c11ec001302ad0004c0e3c00130e050004c3c74001303ab0004c4334001309c70004c421c001300f90004c0414001300ff0004c43e4001301a10004c2194001308bb0004c333c00130f910004c48f4001308690004c394c001312410004c31e4001308710004c1bb40013086d0004c21d4001308890004c247400130d550004c226c001302370004c09340013069b0004c002400eb0291003ac051c00eb118d003ac3e1400eb08b5003ac11a400eb073b003ac1cdc00eb0e21003ac40d400eb0fe9003ac0f2c00eb1263003ac22cc00eb01a3003ac083401690009891d80026205a00098433800260622000983da800260f0600098116800261e3a000983ee800260fae000984e280026171a00098255800260756000984e3800260fb6000985a680026055a0009886680026210e0009819880026042a00098236800260fbe0009818a80026062e0009881d800260952000981c7800261c0a0009887c8002610ca000983d9800260342000986678002624820009843a800261aaa0009824980026247a000983768002611120009844d80026046e00098126800261a8e000984348002610da0009823d8002618f200098729800261d160009845d80026020a0009807c800261fce000983ba800260eaa000985a280026092200098226800262272000984318002610be00098577800260eda0009824d8002604a2000987c2800260e7600098710800261fd2000980948002600ea0009828d8002620d20009826c800260a7e000984ac800261d2600098622800260012025780268095e19f60257806b8489204a3102d0128c219c04a3024d0128c43e404a308650128c21a404a3086d0128c2e3404a301a10128c333c04a30e530128c3a2c04a304930128c48f404a308bb0128c041404a300f90128c113404a308630128c217c04a3044f0128c1cc404a30e210128c3fa404a301290128c01d404a310690128c136404a3053f0128c256404a30e930128c311404a3004d0128c33ec04a300d70912401d60d36007587c8801d600ea025180f18094601360251829780946096e02518257809461a060251875e82eb2049b0be30126c026c13290237887c808de10ca02378434808de10da023785c6808de205a02378433808de034202378667808de1ca60237874c808de11760237807c808de0eea02378198808de0eaa023785a2808de2272023783c1808de165602378181808de169e02378577808de1f0a023786b7808de0e6202378396808de1c42023787f4808de18ca0237812d808de21fa0237823a808de1c960237820783e5a045b07750116c0cc4045b07550116c1e0c045b0b8d0116c12ac045b02150116c0c5c045b103b0116c2d14045b03ef0116c1f5c045b07db0116c2d34045b03150116c1f74045b03110116c1ecc045b102d0116c219c045b08630116c217c045b07890116c25bc045b07e50116c1e5c045b0ed70116c28c4045b04750116c350c045b099f0116c2cac045b03030116c0714045b01d70116c421c045b04650116c3f7c045b03690116c445c045b041307044075e21f201d780d08075e10ca01d78667838e2034300ab00d0c027403430f1f00d0c232410b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2378434808de01be02378464808de10ba0237878f808de1e2a0237811b809460bc602518458809460bde025184bc8094619960251814280946040a025180858094602360e9c811bc40b4046f0867011bc2324046f085d011bc1a6c046f06c3011bc2e34046f04ab011bc12a4046f0251011bc179c046f0f87011bc048c046d025180a780946205a025184338094611920251842e809460d3602518359809460d86025185c6809460952025181428094602160251891080946021a0251808d809461e220251861f80946016a025188dc809461ab2025186ad80946093a0251821b8094606de0a2e811bc2474046f0c55011bc223c046f05ab011bc1404046f0c21011bc3c04046f085b011bc411c046f) (ReplayFast.packedGroup 2 0x2ab0bc900aac219402ab086900aac083402ab0bbb00aac16bc02ab012100aac140c02ab01550103c3c04040f022d0103c216c040f104706164007e0d86001f848e8007e18aa001f873b8007e205a001f84338007e171a001f82558007e0952001f83598007e040e001f800f808de10ca))))
def a12 : List (Nat × Nat) := [(4,0x3e41d60c105682ac152041), (15,0xd5e0fa07c03c01dc0d806a034019c0cc06082e81700b605802b813a09804801f00d406802080ec06e030015009804000c), (58,0x7d03e01e00ec07583041780ba05b02b812006802080c4054026), (111,0x6870e283e019c0cc05d02d812007103501a008203e01d80dc06002f015009804000c), (148,0x1dace046ed0a003601a80d004e81e408203e01e00e0060020), (162,0x357071419c0ae048012007c030015009804000c), (170,0x174038a0ce06602d80e203e01b00c005e02a013008002200c), (174,0xd0e1c507c0338198071035010407c03c01b80c005e02a013008002200c), (208,0xc6c0ae04801c4082031), (235,0x31b07141e00d50570240082031), (262,0xe204f01f00c005e02a013008002200c), (278,0xa003e01800bc054026010004401c00c), (294,0x18d816c0ae048010406c031)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x102d003ac219c00eb0863003ac217c00eb0b8d003ac12ac00eb02ad003ac381400eb10c5003ac430c00eb0b87003ac0adc00eb037b092b401b60f12006d84b7801b60f36076c800fc48ec003f0009000fc1dd4003f0331000fc1d54003f0783000fc2e34003f04ab000fc0854003f0317000fc40ec003f0b45000fc1244003f07d7000fc2714003f0315000fc1f7c003f07dd000fc1f6c003f0311000fc11b4003f1139000fc124c003f07b5000fc1ecc003f102d000fc219c003f0863000fc217c003f04a9000fc277c003f0813000fc4134003f0e69000fc0e34003f0e6d000fc0e84003f039d000fc2574003f0469000fc0c0c003f0737000fc3884003f09cb000fc39dc003f0075000fc007c00db04650036c040400db01070036c3f7c00db10d70036c3a7c00db085d0036c218400db08c90036c232c00db08650036c22ec00db069b0036c037c00db006d0093c049c02bb015d00eac491403ab105100eac447403ab037b04f64057603aa015d86ea8057603e6015d8062805761262015d805a80576040a04e68093c21a4024f086d0093c2474024f0c550093c44c4024f04e90093c48f4024f0b7f0093c0814024f00c5074e4037e062e00df83ba8037e066200df83aa8037e0f0600df85c68037e095600df810a8037e207600df85a28037e0f6a00df83d98037e001200df84ef8037e209a00df81d08037e0fae00df84e28037e102600df84ae8037e139600df800f8037e21ae00df842e8037e10c200df84328037e10d200df84368037e123a00df862a8037e1cd200df81818037e205a00df84338037e119600df818a8037e117600df834d8037e062200df84648037e020200df82368037e0fba00df82488037e08d200df803a8037e1cee00df83ef8037e1cda00df889c8037e0fb600df81ce8037e1c4200df82498037e10c600df842f8037e01be012786678049e22620127891e8049e20d6012782928049e1d16012780f18049e040a0127871a8144a01bf0317006fc1dd401bf0331006fc1d5401bf0783006fc2e3401bf04ab006fc085401bf103b006fc2d1401bf07b5006fc1ecc01bf0009006fc277c01bf104d006fc0e8401bf07d7006fc271401bf0813006fc257401bf09cb006fc007c01bf10d7006fc217401bf0861006fc219401bf0e69006fc0c0c01bf102d006fc219c01bf08cb006fc0c4401bf08c9006fc218c01bf085f006fc3a7c01bf0fdf006fc041c01bf0465006fc11b401bf07dd006fc0c5401bf0491006fc11a401bf0075006fc1cdc01bf0e6d006fc12a401bf038d006fc44e401bf0493006fc037c024f012700aec27b402bb09e900aec0dec02bb02d900aec282c02bb09c302944049e2476012782448049e208a012788288049e0a56012786fb8491201bf123b006fc0c5c01bf0775006fc0cc401bf0755006fc1e0c01bf0b8d006fc12ac01bf0215006fc40ec01bf0b45006fc1ed401bf07b3006fc002401bf09df006fc413401bf03a1006fc1f5c01bf09c5006fc204c01bf095d006fc272c01bf001f006fc435c01bf085d006fc218401bf0865006fc21a401bf086d006fc0c4401bf102d006fc219c01bf08c9006fc218c01bf085f006fc3a7c01bf0fdf006fc041c01bf0465006fc11b401bf07dd006fc0c5401bf0491006fc39a401bf0469006fc0c0c01bf0075006fc39dc01bf0d47006fc1f7c01bf0e6d006fc44e401bf07db006fc0e7401bf0e21006fc1cdc01bf04a9006fc0e3401bf04a3006fc2bb401bf0ed7006fc0b7c01bf02d7006fc418401bf09e9006fc3f8c01bf1123006fc411401bf01db006fc222421a9001f891d8007e0f06001f82368007e0622001f83ee8007e0fae001f818a8007e0eea001f81988007e0eaa001f85c68007e0956001f810a8007e062e001f881d8007e168a001f82488007e0012001f83da8007e0f66001f84ef8007e1cd2001f82348007e0606001f803a8007e1cee001f86a38007e209a001f81d08007e138a001f84098007e12ba001f84e58007e0fbe001f87368007e2272001f83ed8007e073a001f87108007e0e6e001f82548007e071a001f823c8007e089a001f82298007e0926001f82358007e08de001f88168007e10ce001f80a28007e123a001f862a8007e02aa001f83598007e02ba001f83618007e003e00df834d8037e094600df88f88037e15da00df876b8037e08b200df816f8037e05b600df816b8037e01be012784648049e10ba0127878f8049e1e2a012780938081e04fe020786778081e1a36020789108081e043e020781148081e1e22020788308081e13d2020788228081e226a020788b3839ca024f091d0093c3154024f0f910093c0084024f11310093c1794024f05ed0093c41a4024f01290093c043418cd00df83618037e0d6600df848e8037e18aa00df80938037e1e3e00df842e8037e10c200df84328037e10d200df806f8081e1f22020780108081e2262020782748081e02520207808c82dfa024f069b0093c1b0c024f06b30093c2474024f0c550093c21cc024f04610093c12a4024f01270103c3e44040f00210103c44c4040f0c270103c04a4040f07190103c0464040f08df0103c3454040f06730103c1bf41ba10127891d8049e0d36012783618049e0d66012782558049e09520127806f8049e04fe012786778049e10d20127868d8049e02320127808d8049e023a012784328049e0e2a012781148049e1fee012784008049e1a2a0127861a8049e016a012786e48049e01aa012784308049e004e0127836f8049e10ba012787888049e163e012784f48049e11da012788228049e024e118080aec40b402bb0b8d00aec2f2c02bb08bb00aec21a402bb086100aec2f1c02bb085d00aec3c7c02bb020700aec083402bb015d010dc2eec043708b1010dc1aac043700fd010dc25e404370ccb010dc05240437021b06ea4081e1796020786678081e0c36020787498081e0056022c80aac232c02ab0be300aac265402ab0bc900aac217402ab086500aac0554040f0ccf0103c181c040f0e930103c00ac0459) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4930080c1ecc0203046b0080c12a4020307890080c25740203006d0080c1e2c02030ea90080c1e5c020304610080c11d402030d430080c247402030f770080c267c02030b2b0080c0c0c02030c550080c3e140203044f0080c1cc40203072d0080c037c020303850080c0de4020302f30080c27fc02030f590080c11f4020309d90080c127402030f5f0080c12b4020303ad0080c1294020304890080c0404020f0ea30083c2194020f08610083c2174020f0f1f0083c41c4020f0a750083c024c020f0bc70083c3f1c020f00270083c3434020f022d0083c1c14020f0b1d0083c079c15710101891d8040612e20101876a80406192a010186108040611160101888880406111e0101843b804060d7e010188f080406130a0101875080406041e0a74806fc40ec01bf0775006fc0c0c01bf0f85006fc1cb401bf078d006fc1e2c01bf0331006fc1d5401bf0b45006fc1e0c01bf0b41006fc240401bf0369006fc445c01bf0e09006fc416c01bf043307af401d60eea00758198801d60eaa007583c1801d6171a00758255801d6042a0075818b801d62076007585a2801d6003e007581f6801d60012007583eb801d6138a0075818a801d60fb60075889c801d60f6600758232801d600ea00df83c48037e12ba00df80368037e0f1600df83c68037e168200df823a8037e1a8600df84808037e133e00df81818037e06d200df81608037e222e00df87c28037e1c1200df882d8037e08660f5e803ac119400eb) (ReplayFast.packedGroup 2 0x80c01d4020307750080c0cc4020307550080c1e0c02030b8d0080c12ac020302150080c0c5c0203103b0080c2d140203001f0080c0fb4020304990080c0024020304910080c1134020307d70080c2714020304530080c0c54020307df0080c1f74020307db0080c0c440203046d0080c44e40203))))
def a13 : List (Nat × Nat) := [(15,0x7803ac1820ad05582a4120041), (54,0xe4066032018a0bc05c02c8148084), (58,0x75830415a0ab0548240082021), (111,0xf806a83141820ba05b82b41520a004e8228108036), (128,0xeb066030415a0ab0548240082030), (170,0x18d838a0f0067033016c0ae04800f806c030015009804000c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f3006dc402c01b70869006dc012401b7067f006dc1a3c01b70061006dc025c01b700db00aec07ac02bb086d00aec25f402bb0f0100aec247402bb085b00aec315402bb104700aec035c02bb089700aec263c02bb118500aec3fdc02bb0a9300aec093c1add00d787458035e024200d786678035e15ba0c94803ac1b0c00eb0e77003ac218c00eb085f003ac1acc00eb069b003ac07cc00eb085d003ac218400eb08c9003ac219400eb0075006bc357401af0039006bc02dc01af0d1d006bc07d401af00d700aec256402bb0e8b00aec048402bb0ccf00aec2b74192900d788948035e1e4200d7804e8035e04e61220803ac012400eb0db5003ac036c2449004d84338013610c6004d842f801361ac2004d86af801361e22004d87fa801360d7a004d83658013614ee004d842e801360182004d806d8013610c2004d846580136186a004d845d801360d36004d89128013611ba004d8026801d60ce60075837e83742003f0783000fc0cc4003f0b8d000fc12ac003f0215000fc0c5c003f103b000fc1f5c003f09c5000fc0c54003f07db000fc0c44003f1139000fc1dd4003f102d000fc219c003f001f003ac035c00eb015d003ac0c0c00eb0f85003ac1cb400eb00750103c2574040f02070106c3814041b01010106c2e1c041b03690106c0e1424ad007583c1801d60662007585c6801d609560075810a801d6062e0075881d801d60eea007580ae801d60606007587c2801d60e5a00758398801d6133e00758816801d6062a00758188801d601ae0075887c801d6117600758432801d601fe00758082801d600ea020d83aa80836168a020d800f8083607da020d8004808360922020d83eb808360fbe020d83ee808360fb6020d889c808360f66020d825480836162e020d83c4808361d46020d83cb8083601be020d84b8808361eee020d81c28083606f2020d8179808361842020d84ff808361eb2020d864a80836111e020d843b8083608fa020d84ec80836093a020d838c80836130a020d825680836075a020d8110808360496020d8244808361b3a0f8a8103c1d54040f03310103c1e0c040f0b8d0103c12ac040f02150103c0c5c040f103b0103c0574040f0b2b0103c40b4040f03150103c0c44040f00d70103c43e4040f08bb0103c03ec040f00f90103c007c040f00090103c1f5c040f09c50103c114c040f07dd0103c11b4040f07b30103c219c040f08630103c217c040f04a90103c2574040f038f0103c0eac040f09930103c2bbc040f0aed0103c392c040f04750103c07cc040f085d0103c2324040f009b0103c358c040f0d6b0103c26b4040f00490103c036c01a901f38787807ce1e2a01f38024807ce135a01f3806d8035202bb123b00aec40b402bb031500aec0c4402bb00d700aec43e402bb08bb00aec03ec02bb00f900aec01d402bb077500aec0cc402bb075500aec1e0c02bb0b8d00aec12ac02bb021500aec0c5c02bb103b00aec2d1402bb001f00aec0fb402bb000900aec1f5c02bb09c500aec114c02bb07df00aec1f7402bb07db00aec44e402bb07b300aec219c02bb086300aec217c02bb04a900aec351c02bb024d00aec01b402bb02ad00aec0e3c02bb0e0500aec0eac02bb099300aec2e1c02bb0aed00aec0e1402bb037b00aec3b5c02bb045900aec2bbc02bb029100aec3e1402bb073700aec495c02bb010100aec057403e70d6b00f9c3c3c03e7009b00f9c232410b9015d80248057614f2015d806d84892020308630080c217c02030d650080c3c440203009b0080c232410b900d7891d8035e00ea00d783ba8035e066200d783aa8035e0f0600d785c68035e095600d7810a8035e062e00d7881d8035e168a00d7800f8035e07da00d780048035e0fae00d784e28035e08a600d7818a8035e0fbe00d783ee8035e0fb600d781888035e08da00d7889c8035e0f6600d788168035e10ce00d784318035e10be00d782548035e020200d781568035e071e00d787028035e075600d784c98035e170e00d787f38035e15da00d782538035e089200d781c28035e06f600d7821d8035e01ae015d86a3805761cee015d876b8057608b2015d8577805760522015d87c28057608d2015d839d805760e6e015d871080576206a015d892b805761452015d80ae807ce03e6020786af8081e1e220207842e8081e10c2020784648081e1196020784328081e1176020783598081e1a36020784348081e0216020780888081e02320207853b8081e159e020785bf8081e0db2020785f5822c203e70e7700f9c219c03e701d500f9c217403e70f0f00f9c079c03e708bb00f9c2f1c03e70bc900f9c009c03e706b300f9c2a2403e7011900854079e009201e7853c8079e01b601e780888079e12ee010a80eac232403ab08cb00eac009c03ab06b300eac2a2403ab011900854057610ce015d84318057610be015d878f805761aca015d86b580576132a015d842e805760d66015d8430805760216015d845d805760222015d8024829e201af046d006bc0cc401af0755006bc1dd401af102d006bc219c01af0863006bc217c01af0b8d006bc267c01af0b2b006bc0c0c01af0f75006bc3e1401af0475006bc113c01af0731006bc1cb401af0e21006bc495c01af0e15006bc035c02bb0f1f00aec358c02bb0d6500aec35ac02bb085d00aec1af402bb086100aec042c02bb08bb00aec0444135900d784338035e10c600d7842f8035e02b200d7806b80576178e015d8464805761176015d842e805761e1e015d878a805760d7a015d84d6805760222010a806bc049c01af00d700aec217402bb08bb0430405661ac20159835e805660216015980868056618160159853a805660b2a015980ac8161a01af0027006bc2a0c01af010d006bc035c02bb010b00aec035402bb06bf00aec1af402bb004902854049e1e2a012787888049e0d7a012780138049e02160127808682a0a020f08650083c2f2c020f08610083c2f1c020f085d0083c3c3c020f0f1f0083c3c54020f0f110083c1a04020f00270083c012417ed) (ReplayFast.packedGroup 3 0x4d80368013608f2004d81c6801361cda004d81f68013620ee004d87108013608ca004d81c28013606f2004d80a38013605d6004d817d8013615de004d83b6801360936004d8576801361cca004d824380136143e004d8242801360f1e004d880a80136009a0059803a8016617960059845d8016610c2005985e38016617920059842e801660d6600598787801661e2a00598365801660072005983408016616ea0059802c8036e018200db80f58036e1aee00db853d8036e186a00db805b8036e1d3600db806b8036e0dba00db836b8036e158e00db838b823a200eb0e77003ac40ec00eb044d003ac1b0c00eb0075006dc232c01b70be3006dc2f2401b7085d006dc219401b70f0f006dc3c5401b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x983ba8002608d60009823780026205a0009843380026095200098236800260622000983ed800260fba000983ef800260fae0009818a80026062e000984e28002620760009822980026089a000985a2800260922000980048007e003e004d822b801361c7a004d814680136166e004d80e280136054e004d8234801360e76004d86a3801361cee) (ReplayFast.packedGroup 1 0x262476000983c1800260662000985c68002609560009810a800262272000983d9800260eaa))))
def a14 : List (Nat × Nat) := [(4,0x1d60c105682ac152041), (107,0xcba1c50b803c01c00ce034010405e005), (128,0x18d815c09e048010406201e), (131,0x32e02e815c09e04e026012003c0180080018008), (147,0x5d004f026010004101f00f006002f0100044018008), (172,0x2e9038019c0c804f026010004101f00f006002000f0044018008), (234,0xc6c5f905b02b810004101f00f006002a013008003e011), (243,0xba040010407c03c01d80c005402000f807402800c), (249,0x174017409c04c00f807803b01900a803e00c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13b843b804ee0d9a013b838c833f2025306b30094c218402530bc70094c217402530f1f0094c3c5402530f110094c0574025300270094c3d84025301130094c030c0253010b0094c1a7c016d00bd891d802f60f6600bd83c1802f6066200bd85c6802f6095600bd810a802f6001200bd8880802f61c5e00bd81f9802f60f6a00bd8791802f60eea00bd8718802f6003e00bd803a802f60fa600bd83e8802f6017a012984f8804a6145e012983d182bfa017b123b005ec007c017b0331005ec1e0c017b0009005ec4404017b0755005ec2514017b0b8d005ec12ac017b0215005ec1ed4017b0775005ec38c4017b07b3005ec38bc017b03f3005ec3c8c017b0075005ec277c017b0e69005ec2c0c017b0721005ec2574017b03a5005ec1cdc017b0b11005ec036c017b044d005ec1f54017b039d005ec44e4017b07d1005ec39b4017b0e21005ec12a4017b038d005ec2bb4017b0469005ec0e84017b0479005ec1acc017b0491005ec114c017b07d3005ec1254017b046b005ec40b4017b0477005ec0de4017b0367005ec0dbc017b0d47005ec3b5c017b02df005ec3004017b0147005ec04ec017b0bcf005ec062c017b0861005ec2f1c017b085d005ec3c7c017b0f11005ec0574017b0027005ec068c017b0869005ec2f2c017b06c3005ec3724017b011b005ec02f40253012900f5c33bc03d7083d00f5c25fc0c8101a384588068e177601a386678068e192a01a3841e8068e051201a380f4843ba0317086500c5c22ec0317086900c5c1b0c031708b100c5c2eec0317097100c5c333c03170c9500c5c048c03170c2100c5c0a240317088f00c5c21dc0317103100854051e205a014784338051e171a0147807d8051e21f2014780d08051e10ca014786678051e1f22014784348051e2482014784368051e10ea0147848e8051e2262014786aa8051e07c608b4809dc48ec027706b3009dc219c02770863009dc217c0277013b00a3c30d4028f014100a3c1c4c028f049d00a3c28cc028f048900a3c051c031706c300c5c37240317015d00c5c21740317086100c5c23240317086500c5c21a40317086d00c5c247403170c5500c5c222c0317018b00d1c00e40347003100d1c358c034701a300f5c042c03d7012900f5c444403d7027f02944068e021a01a3808c8068e03ee01a386058068e1a2a01a387ea8068e01ae01a3847282aca0317086900c5c21b403170d6500c5c00ac0317018b00d1c043403470a8100d1c053403470c9507494062e0216018b80948062e2222018b81428167202bb0f1500aec00e41e21014783598051e17960147845d8051e10d2014784308051e178e014784368051e10ba0147878f8051e1e2a014787888051e00560147801c8051e1ec20147805b8051e1bf6014780898051e0d3e014780ed804a202830e9d00a0c3a6c028308bb00a0c21840283085d00a0c3c54028300390788404ee0d66013b808d804ee018a013b8432804ee1176013b8434804ee0d86013b8436804ee0216013b8094804ee04fe013b8142804ee051206508094c247402530c550094c3e44025300210094c04a4226100c58062804ee017a013b8061804ee10c2013b85e3804ee10ba013b878f804ee1e2a013b8788804ee0056013b8326804ee1502013b809d83d8201b70775006dc40b401b70867006dc218c01b7085f006dc119401b70fdf006dc0dbc1c1100758816801d610ce007585c6801d6095600758254801d607de007587f5801d60f1200758256801d603ae00758843801d6216210cc800fc48ec003f07b5000fc1dd4003f0e31000fc1244003f0331000fc1e0c003f0755000fc0024003f0945000fc114c003f0e2f000fc1f54003f07d3000fc1f44003f0f23000fc0fcc003f0495000fc4404003f0b8d000fc12ac003f0215000fc44e4003f07b3000fc0a9c003f1059000fc0a7c003f028d000fc3e14003f073b000fc1cdc003f001f003ac3bac00eb0789003ac25bc00eb006d003ac1e4c00eb0a09003ac11d400eb0d43003ac01d401b70367006dc10e401b71021006dc3f8401b70e33058a401d6171a00758754801d6123a0075862a801d60956007583c9801d60fca007583c5801d61de600758254801d6161a0075851e801d6070a007581bd801d6088e00758502801d61fc20075823e801d613b60075822f801d6095a007581d6801d609120075803a8036e10ca00db84308036e178e00db842e8036e1e1e00db878a8036e21a600db83408036e173e00db88438036e03d600db804e8036e1f9a00db86aa8036e1ba608b4803ac48ec00eb0b8d003ac3aa400eb091d003ac315400eb0e03003ac12a400eb0ea3003ac25c400eb0ccf003ac325400eb0c21003ac3b9c00eb10cb003ac21dc00eb0dcf003ac2a4400eb0bd7003ac07ec00eb122704494007e2476001f81988007e0f06001f83aa8007e0012001f84a28007e20b2001f83ba8007e051a001f87c28007e0e76001f82348007e053e001f81538007e0d66001f83da8007e1c62001f82488007e08a6001f87178007e0faa001f83e98007e0fa2001f87918007e07e6001f824a8007e171a001f82558007e042a001f889c8007e0f66001f88168007e10ce001f82548007e08f2001f81f78007e071a001f87368007e15da001f883b8007e1c42001f82328007e070a001f81bc8007e05d6001f817d8007e05ea001f85778007e0eda001f823a8007e1a86001f87f08007e08be001f857b8007e162a001f82428007e0f1e001f88088007e15fe001f859e8007e1c2e001f800f801d610ba00758430801d610ca0075802c801d60186007580fa801d6034600758464801d610d200758436801d6123a007587e6801d612e20075845a801d6009a00758458801d618f2007580a0801d60316007585d8801d615ba007589068168a00b300b7002cc02d400b306df002cc013400b30c21002cc223c00b3020104e04013610d2004d84368013612e2004d872982eb2003f06b3000fc3c3c003f0f15000fc3c44003f06cb000fc2e7c003f0039000fc0304016d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x758198801d60f06007583aa801d6128a00758880801d6171a00758255801d6042a0075889c801d60f6600758816801d610ce00758431801d610be00758254801d600ea00bd84ef802f608f200bd8734802f6071a00bd8736802f6074a00bd81ce802f608d200bd8581802f61c4200bd8390802f60e6e00bd84ae802f6162200bd805e803a6094e00e981c2803a606f600e9821e803a603d600e984f6803a6146a00e987ef803a6028e00e9824e803a601ee00e98103803a601d2020d873c8083610ba0f108103c1acc040f010b0103c046c040f00b50103c0504040f047508cb407d60d6601f58085807d6023601f5810f807d6016a01f5835082a7a01ef06b3007bc1a7c01ef06ab007bc03dc03eb06cd00fac02d403eb01f50103c0874040f0a9f0103c13cc040f06510103c43bc0ca901eb891d807ae0d6601eb8816807ae10ce01eb8431807ae10be01eb85c6807ae091201eb8740807ae208a01eb87ef807ae028e01eb8094807ae10ca01eb8434807ae027601eb8436807ae123a01eb862a807ae034601eb834f807ae0d9a01eb86aa807ae10ee01eb856b807ae184201eb8923807ae03ea01eb84b8807ae184a01eb8330807ae016a01eb8920807ae111601eb8453807ae040a089080d1c21a40347086d00d1c247403470c5500d1c042c034701f700d1c2b5c03470ccf00d1c3e440347113100d1c3554034703e3045a404ee1162013b85dd804ee12e2013b8667804ee192a013b8610804ee111e) (ReplayFast.packedGroup 1 0x75891d801d6003e007583da801d60eea00758718801d6092200758004801d61c5e007583ea801d60fa6007583e8801d61e46007581f9801d6092a))))
def a15 : List (Nat × Nat) := [(15,0xeb06082d815c0ad0548244082037), (38,0x70232e87140b4056), (44,0x32e871426c10007d03e01ec0ee06f02d80b403e01c00dc064026), (58,0xff075830416c0ae05682a4082037), (98,0xc681370570278130090027810407c037018009804000c), (109,0x10007f830415a0a904c0240082021), (148,0xc680b60570278130090040017808203e01b80c004c020), (157,0x1a1c1f80f8078038019c0cc02f0138082020), (160,0x197826c0ba05b027813007601f00e006e026), (174,0x5d004f026006e017), (197,0x1978c6a0fc07c03c01c00ce066031417406c034013808a04101f00e0060020), (209,0x32e87141f80f8078038019c09e04c02000d8068027812008203e01e00e0060020), (250,0x5b02000f2076034010407c03c01b80c004c020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x758198801d60f06007583aa801d6128a00758880801d6171a00758255801d6042a007583d9801d60eea007581f7801d6210e007583c4801d612de00758036801d608ca00758866801d60f260075823a801d61a86007586c684282003f123b000fc1ed4003f0775000fc38c4003f0009000fc38bc003f0f23000fc0fcc003f0331000fc1e0c003f0755000fc2514003f1101000fc2e34003f04ab000fc0854003f07b3000fc40b4003f0867000fc218c003f085f000fc007c00eb0075005ec0fbc017b0789005ec25bc017b006d005ec1e4c017b01d7005ec11d4017b0d43005ec421c017b0465005ec4334017b1159005ec3634017b10a107ef401d624760075803a802f6003e00bd83da802f60eea00bd8718802f6092200bd8198802f60f0600bd83aa802f6001200bd84a2802f608a600bd8717802f60faa00bd83e8802f61e4600bd81f9802f6092a00bd8880802f6171a00bd8255802f6042a00bd889c802f6092600bd83d9802f6205a00bd8433802f610c600bd842f802f6095200bd84ef802f61cd200bd81c6802f61cda00bd81d2802f6074200bd81ce802f608d200bd8581802f615da00bd8710802f60e4200bd839b802f612ba00bd8588802f6017a00c5817380316248600c586a3803161cee00c5876b8031605be00c5816b8031620c200c584f480316167a00c5824480316018a00fd807e8051e10ca0147845d8051e10d2014780a38054e02e2015380d08054e02a601d3874f80696233e124c80b8c21a402e3086d00b8c247402e30c5500b8c333c02e3123d00b8c35bc02e3113100b8c355402e301e108714054e10d2015384368054e123a0153862a8054e0d36015383598054e02160153808d8054e03ee0153812e8054e15ae0153891e8054e1ade015386aa8054e1c5a11d480a3c3f8c027500fd873b803f60d6600fd8255803f6095200fd8430803f6178e00fd887c803f610ba00fd878f803f621ae00fd8085803f6021a00fd808c803f6023600fd80d2803f603ee00fd87e6803f612e200fd8074803f6179600fd86e4803f61a2a00fd874e803f60dbe00fd8001803f6179e00fd85dc803f6123a00fd8091803f6116a00fd85d6803f602a600fd80b88200a00070f150001c2dfc00070c0b0001c1a3400070003084b403a610d200e9874c803a6116200e985ef803a6230200e9801582ada018b06ab0062c1b0c018b06cd0062c03dc179500bd891d802f6066200bd83c1802f6001200bd8880802f60eaa00bd84a2802f6171a00bd8255802f6042a00bd800f802f60f6a00bd83ba802f61c6200bd83d9802f61c5e00bd81f9802f613be00bd8734802f6160600bd8390802f612ba00bd81d2802f60e6e00bd8588802f60faa00bd81ce802f6227200bd83e8802f61cda00bd8710802f608d200bd81d0802f6095200bd81c6802f600ea00bd8585802f60d6600bd8248802f608a600bd8791802f6092600bd8816802f610ce00bd8431802f610be00bd87ef802f61c2e00bd8074802f6017a00c5834f803160d5200c58355803160d9a00c5807e8031610ee00c586108031601ee00c584328031610c200c580948031610ba00c58244803161e2a00c587888031602ba00c5853080316016e00c5881e80316017e00c580628051e090a014786d18051e179e014785ff8192201ef123b007bc21dc01ef0c21007bc25c401ef0869007bc3a6401ef0e53007bc490401ef086d007bc22c401ef0c3b007bc21d401ef0c25007bc008401ef01d3007bc222c01ef0d71007bc224401ef0c1307ca403a6247600e98359803a6205a00e98433803a6171a00e98082803a621f200e980d0803a61fd200e98080803a610ca00e98667803a61f2200e98434803a6247a00e9874c803a61ca600e98920803a610da00e98376803a61d7600e9843a803a6004200e98444803a61ade00e98898803a6041200e9879a8492a017b123b005ec01d4017b0e17005ec0cc4017b0783005ec0024017b1101005ec1d54017b0945005ec2e34017b04ab005ec0854017b001f005ec1ed4017b0775005ec38c4017b07b3005ec38bc017b03f3005ec277c017b0e69005ec2c0c017b0721005ec2574017b03a5005ec1cdc017b0b11005ec40b4017b0867005ec218c017b085f005ec3f7c017b07d5005ec0e74017b1139005ec1f44017b0e6d005ec3884017b0f23005ec12a4017b038d005ec2bb4017b0469005ec0e84017b06b3005ec114c017b00bd0074c129c01d30b3d0074c3de401d311550074c380c01d302f30074c333c01d300210074c21d401d30a0b0074c2f3c01d312410074c0b7c01d308650074c1db401d308610074c031401d304750074c217401d3015d005b402f600ea00bd870b802f6066200bd83c1802f6001200bd8880802f60eaa00bd84a2802f6171a00bd8255802f6042a00bd800f802f60f6a00bd83ba802f61c6200bd83d9802f61c5e00bd81f9802f613be00bd8734802f6160600bd8390802f612ba00bd81d2802f60e6e00bd8588802f6205a00bd8433802f610c600bd842f802f61fbe00bd83ea802f6073a00bd889c802f60fa200bd8736802f61c4200bd8234802f60d6600bd8248802f6092a00bd8249802f6021600bd808d802f603ee00bd805e803a6016e00e980ae803a610ba00e98430803a6119200e98432803a61f9a00e98434803a612e200e98920803a6116200e9843a803a615ae00e9891e803a6238e0d6e805ec48ec017b0075005ec385c017b0331005ec1e0c017b0009005ec4404017b0755005ec2514017b0b8d005ec12ac017b0215005ec007c017b07b5005ec1dd4017b0e31005ec1ecc017b0e2f005ec0fcc017b09df005ec39a4017b0b03005ec1c84017b095d005ec0e94017b0737005ec2c44017b102d005ec219c017b0863005ec217c017b0fdf005ec3c8c017b04a9005ec0e34017b0aed005ec11a4017b03a1005ec39b4017b07d3005ec11d4017b069b005ec3b5c017b02df005ec0b6c017b02d7005ec0d64017b08bb005ec298c017b0129005ec0e24017b0489005ec1fbc14a1) (ReplayFast.packedGroup 3 0x91d005ec3154017b0491005ec1254017b00bd0062c0d9c018b03890062c129c018b01a30062c1b34018b06030062c3554018b01db0699402f6247600bd83af802f60f6a00bd8004802f61c5e00bd8791802f607e600bd8843802f610d200bd8436802f6123a00bd862a802f6092600bd83ba802f60f0600bd85c6802f61c0600bd8528802f6034a00bd8704802f6029a00bd80c7802f6069a0e7a803ac1ed400eb0775003ac38c400eb0009003ac38bc00eb03f3003ac0cc400eb0783003ac1d5400eb0945003ac440400eb0b8d003ac12ac00eb0215003ac1ecc00eb0075005ec277c017b03a1005ec2ccc017b1013005ec1c8412b90075891d801d60f6a00758004801d61c5e00758791801d607e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10d7005ec421c017b09df005ec39a4017b0b03005ec1cdc017b0783005ec4404017b0945005ec0854017b0721005ec2574017b1139005ec490c017b0f11005ec3b1c017b0be3005ec03b4017b07d5005ec0e74017b07d1005ec39b4017b0e21005ec11a4017b0479005ec3c54017b06bd005ec2654017b0bc9005ec2194017b0869005ec21b4017b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x867005ec232c017b085d005ec1d54017b0331005ec2e34017b04ab005ec1dd4017b07b5005ec38c4017b07b3005ec0024017b0e2f005ec0fcc017b0f23005ec01d4017b) (ReplayFast.packedGroup 0 0x5ec48ec017b001f005ec40b4017b))))))
def a16 : List (Nat × Nat) := [(1,0x174025c11004c013c07c03701800bc04c02000b804401800a), (15,0x75830416c0ae05682a4082037), (58,0x1d60c105b02b815a0a904c8240082030), (94,0x1d60e006082ec16c0b305702b41520a0048013c082030), (116,0x6b032e871425c0fe078039019c03e01800bc04c011), (123,0x197438a0fe07e03e01e00e406702000f807403501a007c037), (184,0x197438a0fe07e03e01e0070035013c076037), (210,0x197438a0fe07e03c01c006a030013c07c030)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc380268030e135e0ffa805ec3e44017b0ccf005ec030c017b00bf005ec0304017b0867005ec218c017b085f005ec4954017b085d005ec2184017b0865005ec22ec017b0869005ec394c017b004d005ec22c4017b1265005ec206c1ff10075891d801d6171a00758254801d60956007583c1801d60eea007583aa801d60f6600758198801d6042a00758004801d622020075889c801d61c5e007583e8801d6003e00758539801d61a8e00758036801d6071a00758806801d624b600758816801d610ce00758431801d610be007584a2801d612c60075817f801d620b20075881d801d6054200758862801d61cda00758234801d6211a007581bc801d606da0075823b801d608e200758229801d60faa007583da801d61e46007581f9801d6092600758235801d608de00758576801d61dae0075822c801d615de0075814e801d61cce007581d0801d6073a0075881a801d61c420075822d801d615e6007583c7801d60f4a0075850e801d60fde0075803a802f6017a00ed8430803b610ba00ed8788803b61e3e00ed8787803b6015600ed87c8803b601da014787e98051e116a0147848b8190a01db080b0076c2f2c01db061f0076c186c01db123d0076c08141f3d00bd87f3802f610ce00bd8431802f610be00bd8862802f610ca00bd845d802f61b9200bd8060802f6017a00ed8055803b61ad600ed86b2803b600920a78805ec21a4017b0ccf005ec05c4116100758433801d610c60075842f801d6218a0075881b801d61792007584ca801d61e2200758787801d6117600758055801d61016007587c8801d61fa6060c800fc48ec003f0009000fc38bc003f07d5000fc1f44003f07b5000fc3c8c003f03f3000fc1254003f0331000fc1e0c003f1101000fc2e34003f04ab000fc0854003f1139000fc1d54003f0775000fc40b4003f0867000fc38c4003f0491000fc007c00eb0be3003ac2f2400eb0865003ac01d4017b00fb005ec0934017b009d005ec333c017b0601005ec1844017b0ea3005ec0244017b07ed005ec0fbc017b0e6d005ec0e74017b02eb005ec0bec017b02f5005ec183c017b0e21005ec0f8c0c190075891d801d6003e007585e4801d610ca00758816801d610ce00758465801d610ba007585f1801d60f6a007583ba801d61c6200758248801d6001200758717801d60faa007583e9801d60fa200758791801d607e60075824a801d60662007583c1801d60eaa007584a2801d62202007585c6801d609560075810a801d62272007583d9801d600ea00bd8153802f620b200bd8787802f6051a00bd8365802f61f0a00bd839d802f6028e00bd8076802f6140a00bd8048802f6017a018f87368063e0776018f864a8063e1dd6018f88658421a01db0bc90076c219401db08690076c40b401db08670076c232c01db085d0076c2e3401db04ab0076c12a401db04650076c0bac01db02fb0076c0acc01db10870076c3c4401db0e210076c182401db00ed00c7c182c031f05ff00c7c22c4031f060500c7c3cb4031f012308184051e2476014784348051e10da0147848e8051e18aa014782488051e171a014782558051e0952014782568051e017a014782328051e070a014781bc8051e05d60147817d8051e05ea014788438051e1e220147878a8051e13be014780768051e0d7a0147823c8051e0346014787018051e13e2014785178051e0f460afe805ec1dd4017b0b8d005ec12ac017b0a05005ec39b4017b09db005ec3bac017b0789005ec431c017b0eed005ec4384210d0075891d801d6003e007585e4801d610ca00758816801d610ce00758465801d610ba007585f1801d60f6a007583ba801d61c6200758248801d60662007583c1801d60eaa00758004801d6128a00758229801d61c5e007583ea801d60fa200758791801d607e60075824a801d62202007585c6801d609560075810a801d62272007583d9801d60952007584ca801d600ea00bd886b802f61e2a00bd8843802f60d7a00bd84ef802f61cd200bd81c6802f61cda00bd81d0802f6073a00bd8234802f6160600bd8576802f61c4200bd8390802f612ba00bd805e8051e1a8e0147873b8051e11760147876b8051e028e018f83618063e05be018f816d8063e0056018f80a98063e01fa018f80858063e199e018f80868063e1d260a8080a9c129c02a70a0b00a9c053402a7027f00a9c0a140c29014d8308805360502060c805ec48ec017b0331005ec1e0c017b0009005ec4404017b0755005ec2514017b0b8d005ec12ac017b0215005ec1ed4017b0775005ec38c4017b07b3005ec38bc017b03f3005ec3c8c017b102d005ec219c017b001f005ec232c017b085d005ec01d4017b10d7005ec421c017b09df005ec39a4017b0b03005ec1c84017b095d005ec1cdc017b07d5005ec0e74017b1139005ec1f44017b0e6d005ec3884017b04a9005ec0e34017b0aed005ec3c54017b06bd005ec2654017b0be3005ec1244017b07d3005ec1254017b0987005ec0534017b0153005ec490c017b00bd00c7c3c44031f00ed00a34054e171a015381bc8054e05aa0fe080a6c0cc4029b078300a6c1d54029b094500a6c1dd4029b0ed700a6c0b5c06b1014785e48051e10ca014784348051e0c16014783038051e0c12014782ff8051e1162014786778051e02461030805ec48ec017b001f005ec40b4017b0867005ec232c017b085d005ec1d54017b0331005ec2e34017b04ab005ec1dd4017b07b5005ec38c4017b07b3005ec0024017b0e2f005ec0fcc017b0f23005ec01d4017b10d7005ec421c017b09df005ec39a4017b0b03005ec1cdc017b0783005ec4404017b0945005ec0854017b0721005ec2574017b1139005ec490c017b0f11005ec3b1c017b0be3005ec03b4017b0469005ec2654017b0bc9005ec2194017b0869005ec21b4017b091d005ec3154017b0495005ec124c017b00bd00a3c0314028f0e0300a3c03f4028f061100a3c183c028f061300a3c48f4028f01fd08d2403f603b600fd80a7834c2018b03670062c10f40711) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x75882c801d608d200758846801d606f6007581b6801d608ee0075892d801d60faa007581f9801d6205a00758433801d6020a0075807f801d600ea00ab81f7802ae18da00ab8715802ae1cce00ab87bd802ae093a00ab8586802ae082200ab8227802ae073e00ab83c7802ae090200ab83d1802ae1c4200ab850e802ae0fde00ab805e802ae119600ab84ca802ae10ba00ab8055803061e2200c18787803061e2a00c187c8803060c0200c18306803061fa60e62805ec219c017b0863005ec217c017b10c5005ec0504017b00bf005ec02f4018300ab0060c359401830d630060c14bc033100bd812c802f6018200bd87c8802f624d600bd805e8030e02ba00c3842e8030e10c200c384328030e1176) (ReplayFast.packedGroup 2 0x1d62476007583da801d6001200758717801d61e46007583c1801d60662007585c6801d609560075810a801d62272007583e8801d6003e00758539801d60eaa007584a2801d612c60075817f801d6207600758150801d61fce007583ba801d60f6600758880801d61a8e00758036801d61cda00758254801d6071a))))
def a17 : List (Nat × Nat) := [(15,0x3ac1820b605702b4152041), (58,0x3ac1820b605682a4082031), (98,0x7f83841820bc05d82e01600a0), (126,0x100071036013c07c030017809802200e), (166,0x7e03c01c00b604081c0082036), (169,0x3f01f00f006e03601a00b60500204082036)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14f00c5c2a040317005700c5c024c03170a7700c5c2adc031701db03fd4053e1d26014f80a78333a01830fe70060c219c018308630060c217c018300310060c030403170d6b00c5c012403170d0700c5c018414f100c180188030610d200c1843680306123a00c1862a803061fce00c180c180306094e00c1851780306093a00c180608062e1c86018b81448062e05020d5480c1c21a40307086d00c1c247403070c5500c1c03f403070ccf00c1c3e4403070d5500c1c31e403070e9300c1c22d40307017f060a4051e1fce014784338051e10c60147842f8051e218a014784cf8051e1e220147878f8051e1e1e014780608051e093a014781a28051e145e0147822d8051e094e014784058051e17960147845d8051e10d2014785e38051e0276014780138051e01fa014786fd8051e03c6123c8060c0304028f0c2100a3c21dc028f088f00a3c09ec028f06bf00a3c2614028f021f008540306247600c180c380306123a00c1862a803060182014785e38051e004e014786128051e116a014784458051e2222014780a38060e10ee018384478060e0306018b838c8062e181211f680c3c21b4030f0bcf00c3c31dc030f086900c3c485c17950147848e8051e00420147845a8051e12fe014780f4843ba0287075f00a1c0cec141100f78743803de057e00f783af8282201db123b0076c28d401db0a370076c102c207900bd84ef802f60f1200bd8036802f613c200bd83c5802f60f1a00bd819e802f6120e0a34803ac48ec00eb07b5003ac002400eb0e2f003ac3c8c00eb03f3003ac40b400eb0867003ac218c00eb085f003ac0cc400eb0783003ac1d5400eb0945003ac2e3400eb04ab003ac085400eb001f003ac2cac00eb103b003ac0a8400eb10c5003ac421c00eb07d3003ac453400eb0fe7003ac1cfc00eb1139003ac2c8c00eb099f003ac114c00eb07d5003ac1f4400eb0495003ac440400eb0493003ac1ecc00eb0775003ac11bc00eb04a9003ac2cf400eb0f89003ac01d4017b069d005ec1a8c017b06a5005ec1a9c017b06bf005ec223c017b0c21005ec25c4017b00bd0076c3c4401db0f1f0076c3c3c01db00ed007bc3aa401ef038d007bc26ec01ef091d007bc25a401ef0c55007bc22d401ef0dd3007bc419c226900ed891d803b612e200ed8004803b61c5e00ed81f9803b60f6a00ed8791803b6210e00ed8528803b6167a00ed8421803b60fa600ed800f803b6229a00ed8198803b60f0600ed83aa803b6128a00ed85c6803b6095600ed810a803b6165600ed881d803b6054200ed87f3803b60e7e00ed822e803b6227200ed8591803b6133e00ed8229803b60faa00ed8880803b60f6600ed83ba803b608d600ed8254803b6205a00ed83c4803b6143200ed8576803b608f200ed8734803b6053a00ed851b803b6116e00ed8234803b61cce00ed881e803b610ae00ed81d0803b6090200ed815f803b610aa00ed8503803b6141200ed8429803b606f200ed83af803b610a200ed8427803b611b200ed8469803b611a200ed8466803b6018200ed85e3803b6004e00ed8455803b6018600ed85e5803b6009200ed8460803b617ee00ed845c803b60cde0f488061c21a401870c790061c03a4018708b10061c024c1d9d00c184b88030610ca00c1845d8030610d200c187298030618f200c1843680306116200c1875d8485a017b088f005ec3084017b0971005ec3e24017b046b005ec12ac017b085d005ec40dc017b0861005ec2194017b0869005ec3a8c017b0e39005ec3a64017b0e8b005ec394c017b1241005ec21b4017b089f005ec22c4017b0e69005ec2864017b0bdf005ec4604017b08a1005ec21d4017b0021005ec050c017b01a5005ec11a4017b0a37005ec34c4017b08a3005ec44d4017b0187005ec3104017b00310812401d62476007587c4801d6167a007587f3801d610ce00758431801d610be00758862801d6133e00758235801d608de00758255801d6095200758085801d603ee00758121801d600ea00bd842e802f6206e00bd8430802f610ca00bd845d802f610d200bd8436802f6123a00bd862a802f6015600bd83c4802f6143200bd814e802f6146e00bd8733802f6207a00bd8248802f6090200bd87e6802f6031600bd8026802f6116a00bd840a802f61b3e0d548055c21a40157086d0055c12a4015709bb0055c38e401570e230667401d6021a00758433801d610c60075842f801d6218a007583aa801d6095600758254801d61e220075878f801d61e1e0075803a802ae071a00ab84dd802ae1dd600ab8227829d200eb123b003ac07dc00eb0111003ac3f9c00eb04ab003ac1e2400eb0a19003ac0a7400eb0a37003ac399c00eb103d003ac124400eb03a1003ac120400eb02bf003ac282400eb0459003ac29e400eb0049003ac012c00eb0bcb003ac22ec00eb004d003ac3f34178d001f891d8007e0662001f83c18007e0eaa001f80048007e128a001f82298007e1c5e001f83ea8007e0fa2001f83da8007e1e46001f81f98007e092a001f88808007e171a001f82558007e042a001f889c8007e0926001f83d98007e0eea001f82358007e08de001f88168007e10ce001f84318007e10be001f82548007e003e00758238801d624b600758846801d612c600758539801d608ee007581b6801d606f200758234801d605fe007586a3801d620760075882c801d600da00758150801d6071a00758736801d6218a007587f3801d600ea00ab8843802ae15da00ab876b802ae08b200ab8577802ae053a00ab8733802ae092200ab81d0802ae073a00ab881a802ae1c4200ab822d802ae15e600ab83c7802ae090200ab83d2802ae143a00ab83f7802ae167a00ab8055802f60d6600bd8085802f6023600bd8121802f61b9200bd805b802f6179600bd845d802f60d4200bd8434802f601ee00bd8430802f6125e00bd842e802f6228e0f0e8055c219c015710370055c2f2401570f110055c3c3c015708bb0055c012401570a790055c0184015701110055c207c0157010b0055c1afc0c11) (ReplayFast.packedGroup 3 0xb8d003ac12ac00eb0215003ac007c00eb0b2b003ac40ec00eb02a1003ac431400eb1087003ac1f4c00eb114d003ac3f9c00eb073f003ac117400eb1139003ac2c8c00eb099f003ac114c00eb07d5003ac1f4400eb0495003ac440400eb0493003ac1ecc00eb0775003ac11ac00eb046f003ac12a400eb00750060c0dac018300bd0060c11e401830e690060c0e340183029d0060c11a401830a190060c2bb401830e670060c1244018303a10060c03b4018304890060c03dc0183103d0060c1214018301430060c392c018304590060c051c0183085d0060c40dc018308610060c2194018308bb0060c21a40183013b0060c030403170d6500c5c357c0317002b00c5c060c031704a700c5c0e240317))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75800f801d6164600758717801d60fa6007588a6801d6133e007583e8801d608d600758237801d6205a00758433801d600ea00c1879280306117600c180728030601c600c1881b83c4200eb123b003ac1ed400eb0009003ac38bc00eb0f23003ac0fcc00eb102d003ac219c00eb0863003ac217c00eb0331003ac1e0c00eb0755003ac251400eb) (ReplayFast.packedGroup 0 0x1d60f0600758198801d6171a00758255801d6042a0075889c801d60012))))
def a18 : List (Nat × Nat) := [(15,0x1d60c105b02b4152041), (58,0x3ac1c00ce06082b415209e04c8240082030), (85,0x32e87142e00fe07803801aa09004001b006002f), (94,0xff07d03e01e00ee07303901c00ce066032018a0be05e02e016e0b0054829013c084), (97,0x358197438a0fe078039019c04801f00c005e026010007402200e), (118,0x1fe0fa07703781b80d406502f816e09a), (123,0xff06c035c17c0b805b8264110036), (161,0x3601700b7059829c132088), (167,0xcba1c5078014409e011), (193,0xcba1c507e03c01c0080036017809e04801f00c005e026010004401c00c), (195,0x357071419c0ba02f012007c030010007c03a011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7584b7801d600da007584f0801d60f260075819d8266200c3123b0030c1ed400c300090030c38bc00c30f230030c0fcc00c303310030c1e0c00c307550030c251400c30b8d0030c12ac00c302150030c007c00c30b2b0030c40ec00c302a10030c40b400c308670030c218c00c3085f0030c44e400c300290030c00cc00c310c50030c421c00c307d30030c453400c30fe70030c0be400c30b230030c267c00c304530030c1f4400c304950030c1ecc00c307750030c11ac00c3046f0030c39a400c30e6d0030c0a7400c30b810030c0f3c00c304690030c1fbc00c30e670030c129c00c3043d0030c40d400c309f90030c121c00c304910030c385400c3045b0030c116400c3004f0030c3c4400c30f1f0030c3c3c00c30b730030c018400eb0111003ac08d400eb010b003ac1a9c00eb06bf003ac24bc00eb0621003ac192400eb11cd032d4013e10ce004f84318013e10be004f88628013e1fce004f842e8013e206e004f84308013e10ca004f845d8013e009e007584b8801d61842007587e6801d610ee0075843c801d604920bf88027c21a4009f08b10027c00ac009f0d6b0027c3594009f00490027c29dc009f0061040f400ae10d2002b8458800ae029e002b80158013e01d2004f804982a020067123b0019c3bb4006710510592400a6003e00298198800a60f06002983aa800a60012002984a2800a6171a00298255800a6042a0029889c800a60052003381b4800ce0066004f85958013e05d2004f815c8013e2076004f839f827aa0067001f0019c0cc4006707830019c1d54006700090019c2514006711010019c2e34006704ab0019c0854006707750019c40b4006708670019c218c0067085f0019c00cc009f10c30027c435c009f0e9f0027c0a84009f085d0027c3254009f103b0027c2184009f03030027c2194009f0f7f0751400ce24760033800f800ce0052003381b4800ce0f0600338198800ce171a00338255800ce042a0033889c800ce001200338591800ce1c5e003383e9800ce229a003383aa800ce128a00338229800ce0f6a00338791800ce07e60033824a800ce220200338249800ce0f66003383ba800ce205a00338433800ce095200338843800ce01820033823c800ce1cd2003381c6800ce08d200338181800ce15da0033881d800ce08a200338150800ce0e7e003387f3800ce15de003383b6800ce06760033850b800ce091200338822800ce167a003380198013e009e00758071801d601de007582a1801d60c320075830e801d60a3e0075873181372009f08670027c2f1c009f08c90027c22ec009f085d0027c039c009f0f1f0027c3c3c009f0f150027c17ac009f0e6302fa400ce167a003387f3800ce10c60033842f800ce0952003380198013e10d2004f809d8013e034a004f8027801d611920075842e801d61e3e00758787801d61e2a007580a7801d60d0200758731801d61ba605e88027c013c00eb0d6b003ac358c00eb052f003ac493c00eb0111003ac07dc00eb0c43003ac205409c9004f80158060a006708650019c2f2c006708610019c2f1c0067085d0019c3c7c00670f0f0019c3c54006706810019c1af40067010b0019c04440067010d0019c043c006701190019c07dc00670b9f0019c29dc0067067d0019c013c006700310019c00ac00670bcf0019c00cc00eb0a75003ac29fc00eb0135003ac459c0c7500338015800ce179e0033863f800ce006600758823801d61c460075842d801d60b660f008018c2a0c00630fd50018c31fc00630f010018c216c208d0029891d800a60f0600298198800a6171a00298255800a6042a0029889c800a600120029800f800a6164600298717800a60fa6002988a6800a60eaa002984a2800a608a6002983e8800a60f6a00298791800a607e60029824a800a62202002983d9800a60eea00298816800a610ce00298431800a610be00298254800a600ea002987ef800a6210e00298060800a608f200298734800a6071a0029805e800a608d200298181800a615da0029881d800a60542002984fa800a615de002983b6800a6067a0029819c800a6071200298253800a614a20029851a800a6091200298072800a6005200318432800c6179600318430800c6178e0031842e800c61e3e00318787800c61e2a00318013800c61a0e00318030826b2005300e50014c3f9c005308670014c218c0053085f0014c3f7c005308690014c04ec005300290018c00c40227044f0089c232402270e670089c2174022704910089c3c54022706bd00d1403961e4a00e58072822ea005308670014c00c4005308c90014c217400530f1f0014c3c3c00530f150014c00a40227014f0089c1af42431003187f3800c610ce00318431800c610be003180188044e03060113878f8044e1ad6011386b18044e10ba0113835e8044e10c2011380858044e1176011380898341a018309df0774402f6247600bd803a802f60f6a00bd8004802f61c5e00bd8791802f607e600bd8816802f610ce00bd8431802f610be00bd87ef802f6210e00bd8788802f610ba00bd8430802f610ca00bd8434802f610da00bd848e802f618aa00bd805e803060f0600c1819880306171a00c1825580306042a00c1889c80306003e00c1859180306119200c183e980306229a00c1845d8030601c600c186b2803060eaa00c184a28030608a600c183e880306092a00c18880803060f6600c183ba80306095200c1823c803061cd200c181c68030608d200c181818030615da00c1881d80306054200c184fa8030615de00c183b680306067a00c1819c80306071200c1852880306146a00c1824480306027600c180158060a017b123b005ec007c017b0009005ec38bc017b07d3005ec1f44017b07b5005ec3c8c017b03f3005ec0cc4017b0783005ec1d54017b0945005ec4404017b0b8d005ec12ac017b0215005ec1ecc017b0775005ec12a4017b04a7005ec380c017b036b005ec02f401830a2f0060c0e2401830e690060c0e340183033d0060c27d4018302db0060c2bb41c95) (ReplayFast.packedGroup 3 0x750027c39a4009f038d0027c0a74009f03cf0027c4814009f00610027c11a4009f0e670027c40d4009f09f90027c20e4009f04890027c4174009f04910027c116c009f04590027c129c009f0e150027c024c009f085d0027c40dc009f004f0071c218401c706d90071c219401c708bb0071c02f401c7002b0071c35ac01c7080b06b2402f612e200bd865e802f6197e00bd876a802f6184200bd87e6802f610ee00bd843c802f6111e00bd8130802f6044600bd8124802f622ea0e608049c3854012708670049c218c0127085f0049c431401270f110049c3c7c01270f0f0049c202c01270bcb0049c22ec01270bc70049c009c0127002b0049c2a5c012709710049c07b41f99007584ef801d60f12))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x90027c007c009f0b230027c38bc009f07d30027c4534009f099f0027c1d54009f09450027c114c009f07d10027c1ed4009f0f230027c0fcc009f04950027c4404009f07b30027c1dd4009f046b0027c11bc009f102d0027c219c009f08630027c217c009f04a90027c2cac009f02f90027c40ec009f02a10027c00cc009f10c50027c421c009f) (ReplayFast.packedGroup 1 0x9f123b0027c00a4009f07830027c0cc4009f0b8d0027c12ac009f02150027c44e4009f))))
def a19 : List (Nat × Nat) := [(20,0xeb07003381820ad0548240082030), (21,0xd6065d0e283f81e00e406700f806002f013008002200c), (24,0x5d0097044007c0300178080032012008803801800a), (25,0x1c20c105b827c13208e), (39,0xeb067030415a0a904c8240082030), (73,0x65e2e807141fc0f007203381740ae04f027012006c0340178082030013005802800c), (94,0x35883f81f80f8078039010006c03401780a804502080f807602f), (96,0x7c03c01cc0e406402e01600ad0548260120084), (114,0x19781740ae04f010407e01f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b8609800ee0456003b85ac831220053123b0014c0cc4005307830014c12ac005304a90014c00a4007702ff001dc0c0400770ef5001dc0e4c00770fb7001dc0c3c20750029891d800a60662002983aa800a60eea002983c1800a61efe002987d2800a61a960029889c800a60f6e00298539800a61a8e006c800fc0024003f0331000fc1d54003f0775000fc40b4003f0867000fc2e34003f04ab000fc007c005302fd0014c452400530fa5089c4007e2476001f82558007e21f2001f80d08007e10ca001f86678007e1eae001f87518007e126e0e688004c48ec001303310004c1d54001307750004c1e0c0013102d0004c219c001308630004c217c00130b8d0004c12ac001307b30004c1ed4001304930004c0854001311390004c0024003f1101000fc38bc003f0945000fc1254003f03f3000fc3c8c003f07d1000fc1f4c003f0453000fc007c0053114d0014c2c8c0053002b0014c00ec00530029002bc040c00af0105002bc03ec00af00ff002bc43e400af01a1002bc075c00af0fe9002bc219400af08bb002bc333c00af123d002bc1e2400af0869002bc3a6400af0e53002bc490400af089f002bc1bb400af0e69002bc21b400af0875002bc222400af0469002bc0c0c00af0d55002bc226c00af103b002bc0a8400af0057002dc399c00b7029d002dc2bbc00b7005b0030c2d3c00c30d6f0030c319400c311bd0030c35ac00c3009b029f4016e171a005b86678016e2482005b843a8016e1aaa005b84348016e10da005b80108016e123a005b87298016e1d32005b87c88016e15da005b88988016e0eda005b819e8016e0672005b802d8018604ca006181238018618ca0061843c8018617160061851a80186116a00618244801861cae120c802dc1c6400b70da7002dc454400b70eb5002dc21e400b7017f002dc2e2c0a910057891d8015e0dda005784448015e1136005787c88015e171a005782488015e07de005788988015e00ae005b80268016e1d5a005b81018016e0256005b81098016e0496005b85b18016e23ea005b80f1814fa00af0869002bc21b400af0021002bc2e3400af0ccf002bc394c00af0e99002bc04bc00af0b79002bc05dc00af0229002bc099400af0245002bc3abc00af0c65002bc2a7400af049d002bc21e400af0e93002bc395c00af036b002bc2e2c09d9004f81ce8013e073e0e66801dc1dd400770331001dc1e0c00770755001dc002400770945001dc007c0077002b001dc38bc007707d5001dc1f44007703f3001dc440400770b8d001dc12ac00770215001dc44e4007707b5001dc1ecc0077003b0027c1e24009f078b0027c012c009f08350027c0c0c009f073107c24012e171a004b82558012e0952004b82568012e1c42004b81d68012e076609d6801dc002400770e2f001dc1f54007707d1001dc1e0c00770331001dc2e34007704ab001dc085400771139001dc1d5400770775001dc39b400770e21001dc0e740077039f0733400ae0eaa002b80e2841620053123b0014c007c005303310014c1e0c005307550014c0024005309450014c2e34005304ab0014c0854005311390014c40b4005308670014c218c0053085f0014c00a40057004f0015c00ac00770465001dc430c00770fdf001dc0a8400770369001dc3bb400771051001dc40ec007702c104f6400ae2476002b8027800ae0052002b83c1800ae0662002b85c6800ae0956002b810a800ae2272002b8004800ae003e002b8591800ae1c5e002b83e9800ae229a002b83aa800ae128a002b8229800ae0fa2002b83da800ae1e46002b81f9800ae092a002b8249800ae0f66002b83ba800ae205a002b8433800ae0952002b8843800ae0182002b8734800ae071a002b8736800ae08d2002b8181800ae15da002b881d800ae08a2002b8150800ae0e7e002b87f3800ae15de002b83b6800ae067a002b819d800ae0672002b85c5800ae14d6002b870a800ae0076002b8733800ae089e002b8083800ae10d2002b8436800ae123a002b862a800ae1c06002b80158012e1176004b84308012e178e004b842e8012e024e0f1e8015c48ec005708690015c21b40057091d0015c315400570e030015c218c0057085f0015c01840057002b0025c23240097085d0025c3c4400970f0f0025c3c54009706bd0025c26b4009701110085400ae0056004b84b88012e1982004b86678012e1842004b843b8012e10f2004b84478012e044a004b80ec8012e1242004b838c8244a0077123b001dc385400770fe7001dc11e400771087001dc40b400770867001dc218c0077085f001dc2e34007704ab001dc1244007703a1001dc00ec009704890025c1fbc009704870025c012c00af0057002dc219400b70869002dc21b400b7091d002dc315400b70e03002dc018400b70049002dc217400b708c9002dc00ac00b70971002dc308400b70fcd002dc21dc00b7088f002dc092422a100498788801261e1e0049878a8012600921202802bc218400af0bc7002bc217400af0f11002bc3c7c00af0f0f002bc3c5400af100b002bc009c00af0057002dc025c00b711bb00184012e2476004b87f38012e1796004b845d8012e10d2004b84308012e10da004b842e8012e123a004b87878012e1e2a004b862a8012e0d02004b853b8012e0d7a004b87018012e0222010a801dc48ec00770e15001dc3f9c007704a9001dc01d40077085d001dc3c4400770f1f001dc3c3c00770f15001dc1a0400770187001dc1af400770093001dc24740077003b0025c315400970e030025c042c009701110025c26b400970b730025c2e7c00970bcb0025c22ec009706d90025c012c00b7005b005ec2f1c017b0c190061401d624760075870a801d61fce00758433801d610c60075842f801d6095200758430801d6119200758432801d6117600758434801d610da0075848e801d618aa00758701801d600c200758015801d612e20075805e801d61842007587e6801d60dae0075871d8223a00c30d6b0030c359400c30d630030c1af400c309ad0030c04440215) (ReplayFast.packedGroup 3 0x5780d08015e049a0057887c8015e10ca005785c68015e199e005787298015e10d2005784368015e1eae005789208015e10ea0057845d8015e092a005787f48015e113e005780988015e00760057834d8015e1a8e005787458015e1f22005780eb8015e20520057807f8015e01f6005780818015e01f2005785778015e0eda005782138015e10860057842c8015e145e005785198015e06f2005781b78015e20ba005780808015e24d6005788458015e1cae005784558015e108e005784618015e1092005784258015e11aa0057846b8015e109a0057846d8015e00ae005b80ef8016e0e1a005b829f8016e15be051a802bc22fc00af0133002bc215400af0c090467400ee1f22003b86b7800ee2492))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x495002ac3fa400ab089f002ac04c400ab003b002ac10dc00ab0d47002ac075c00ab08a1002ac3e4400ab00fb002ac03e400ab0057002ac28bc00ab0a33002ac110400ab0379002ac0dbc00ab0489002ac1dac00ab0951002ac040400ab1157002ac121c00ab08a3002ac441400ab022f002ac015416b50057891d8015e020a005788168015e10ce) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x105002ac40b400ab0867002ac068400ab024d002ac43e400ab0865002ac2e3400ab0ccf002ac394c00ab0869002ac21b400ab0f57002ac490400ab0875002ac22ec00ab) (ReplayFast.packedGroup 0 0x2ac48ec00ab))))))
def a20 : List (Nat × Nat) := [(4,0xeb06082b4152041), (15,0x1e00ee066030416e0ad0548240082031), (20,0x1c507703a81980c105b02bc15a0a9), (21,0x2e016e0b005682a412208d), (29,0xe7e6af07f03c010007003601ac0a804f02500ec06e02a), (36,0x174013c09c04c02000b804101f00f0076030), (37,0x3c01dc0cf06603281900c6060824011c041), (39,0x32418e0c505c02c015a0a9), (42,0x7e83e81ec0f007703b41b00d006703301940c105e02e81700b605702901340980480230108079035810406202a), (43,0x3f41f40f607803b81da0d806803381980ca06082f01740b805b02b814809c04c0240108079035810406202a)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1b002bc0f9400af0727002bc278400af0b45002bc1f3400af103b002bc015c00c30e2f0030c251400c304950030c0fdc00c302a10030c1cfc00c3005b0030c1d7c00c304750030c350c00c30061004bc3a8c012f0789004bc3f74012f078b004bc1e34012f0793004bc3dcc012f0085004bc2d2c012f047d004bc024c012f0fe1004bc0de4012f0365004bc2bcc1dc5009384b88024e1842009384478024e10ee0093838c8024e09420093857d8024e069e0093855e8024e13e6009384178024e048e009382448024e192a009387c58024e02e608028042c2e34010b037b0042c10ec010b0afb07f0401862476006185c680186003e006180048018600520061877a80186163600618255801860eaa006183ba80186066200618596801860e4e006181f280186168a0061802b801861c5e006181fb801862076006183c180186128a006181508018600b60061823a801861a860061839f801860e860061824a8018613c200618234801862272006188168018610ce0061812680186121e0061887c8018610ca006184348018610da0061848e8018618aa0061824c8018601fe0061807d80186020a006180818018601f200618254801861cda0061880980186241600618710801860892006181c280186088a006181bd801860876006187f08018609420061857d80186090a00618766801860202006180308021610f20085889a802161ae2008587958021618420085872980216113e0085845880216116a00858601802161cae121a8030c21a400c3086d0030c247400c300610042c3a64010b089f0042c22c4010b00750042c3084010b12470042c0134010b0c2f0042c082c17310075843b801d61292088e8030c25c400c30c950030c308400c301910030c21dc00c3088f0030c3ef400c307190030c09941579005b81988016e0eaa005b83ba8016e0f06005b82558016e0952005b80368016e071a005b88098016e2416005b85778016e088a005b857681db200af123b002bc2e3400af04ab002bc1d5400af0775002bc0cc400af0009002bc3bd400af0b2d002bc1c9c00af001f002bc0f9400af0b45002bc40ec00af09e1002bc11a400af1139002bc40b400af0867002bc00a400af0b1b002bc093400af090f002bc123c00af10f9002bc219400af0499002bc03ec00af0105002bc040c00af00f9002bc1e0c00af04a9002bc11b400af0313002bc1d0400af074d002bc1d2c00af1103002bc351c00af08bb002bc125400af03f7002bc01b400af038d002bc39b400af1013002bc482c00af0e21002bc112400af0385002bc111400af037b002bc10ec00af0aed002bc3b5c00af0aef002bc254400af0487002bc286c00af078f002bc1ea400af0af1002bc285c00af0101002bc015c00b70971002dc3cac00b70c21002dc21dc00b7088f002dc1c640479005784348015e10da0057874c8015e1ca60057844f8015e1162005785f28015e00ae005b89228016e1876005b872b8016e1006005b843c8016e048e10de802bc48ec00af091d002bc315400af06f1002bc04c400af088b002bc015c00b7088f002dc44d400b70891002dc223400b70c65002dc099417f10057834d8015e00ae005b80ee8016e1c6e005b83868016e1ae2005b812082e9200af069b002bc015400af0d71002bc089c00af0b6100694015623720055812c831220053123b0014c12ac005300550014c00a400af0b1b002bc26841de90055891d801560662005583c1801561e120055802b801560f6e0d4a800fc48ec003f0009000fc0cc4003f0755000fc1dd4003f0783000fc40b4003f0867000fc2e34003f04ab000fc007c00ab0055002dc015c00b70d4b002dc1edc00b707c1077a4015e2476005781808015e064e005787db83bd200ab123b002ac12ac00ab10f9002ac068400ab0865002ac333c00ab0ea3002ac3d5c00ab0e69002ac1f241de9001f891d8007e01fe001f80828007e01f2001f80048007e0662001f83aa8007e0eea001f83c18007e205a001f84338007e171a001f82558007e003e00558014801561c1e005588148015621f2005580d08015603ae005581268015610ca00558667801561f2200558434801561ca600558751801561eae00558436801561cd20055873680156009e0055877a80156248200558234801560f8a0055818380156091e005583e680156165a0055843a8015620760055880980156247a005581d18015600aa005787178015e174e005784a28015e1f36005781508015e0e860057839f8015e2262005785778015e1c42005787f48015e00ae005b84c38016e00b6006187f08018606b2006181b38018608ea006186b7801862492006186098018604020061805a8018604b20a9a802dc1dd400b704a1002dc109400b70417002dc3b5c00b70d6f002dc492400b70475002dc080417310057891d8015e171a005788168015e10ce005780eb8015e15de005783798015e2076005782288015e21f2005784328015e0342005786678015e1d16005781268015e0206005786a38015e1176005783b68015e084a0057802b8016e010a005b84648016e0a7e005b826c8016e20d2005b828d8016e10ba005b83408016e108a005b884b8016e15a6005b805f8372200ab123b002ac2e3400ab0009002ac007c00ab0029002ac43e400ab0865002ac40b400ab0867002ac068400ab0ccf002ac3d5c00ab0ef5002ac123c00ab123d002ac1bcc00ab0775002ac0cc400ab04ab002ac383c00ab0755002ac3a8c00ab0e69002ac0c1c00ab103b002ac114400ab0b2d002ac0e8c00ab1013002ac490400ab0875002ac1f3400ab07c5002ac11a400ab004f002ac39b400ab0869002ac227c00ab0e8b002ac093400ab1029002ac03ec00ab00f9002ac1e0c00ab046d002ac0c4c00ab0ee5002ac1d0400ab074d002ac1d2c00ab1103002ac22ec00ab0f9b002ac388400ab0495002ac1a6c00ab1131002ac3fa400ab0131002ac015400b704a1002dc034c00b700e1002dc2d8400b70dc9002dc077c00b71097002dc232410b9) (ReplayFast.packedGroup 3 0x4ad0014c423c005304890014c00a400c300910030c219400c308610030c2f1c00c3085d0030c027400c30f150030c3e4400c311310030c43ac11690029891d800a612e200298667800a6192a00298610800a6013a00298447800a620720029887583c52003f123b000fc0024003f0b8d000fc1e0c003f0775000fc0cc4003f0057000fc3bd4003f0755000fc007c005300290030c0f9400c307c904f04015e0eaa005782558015e0952005781c98015e0f6e005780e48015e1f6e005785a28015e0e82103a8014c48ec00530b8d0014c00240053001f0014c00a400af10f9002bc219400af00fb002bc041400af0103002bc0cc400af0755002bc1dd400af0783002bc12ac00af0ef5002bc2cb400af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4910014c0a7c00530b430014c2c6c0053120f0014c32c40053099f0014c25140053074d0014c45b4005309670014c3aa40053091d0014c3154005302990014c0414005301030014c44e40053090f0014c11ac0053046f0014c40b4005308670014c12a4005303850014c0dec005304430014c280c00530f590014c43640053047d0014c116c0053) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3310014c015c00530ef50014c12ac005307550014c2cb4005307270014c007c0053029b0014c01b4005310570014c2cec00530d470014c24dc00530d4b0014c1f0c0053) (ReplayFast.packedGroup 0 0x14c48ec005300090014c2e34005307830014c1dd40053))))))
def a21 : List (Nat × Nat) := [(15,0x3301820ad0548240082031), (20,0x4041980c105682a4082031), (42,0x2d810007f03c81b80d605e01f00ec06e026), (43,0x7141ca0bc05c02c015a0a9), (45,0x38a0fc07883901980c105b02c815c0ad054827010c084), (58,0xed60fc07c01fc0f404f02680f8078037), (66,0x4041f80f107503681820bc05d82a8134041), (73,0x6b108003f01f60f807b03c41dc0ea06d03041780bb05982c01320800360140078020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfdb002dc3c4400b711af064a400f62476003d85c6800f60956003d83c1800f60eea003d83aa800f60662003d802b800f60012003d877a800f6165a003d8393800f60072003d8826800f600da003d823a800f61a86003d81bd800f62272003d881d800f6168a003d83e0800f6211a003d83c4800f61d0a003d81f2800f60052003d8487800f60f1a003d8481800f60096003d83cd800f60f2e003d8248800f61916003d81c2800f6094e003d800f800f6089e003d8816800f610ce003d8431800f610be003d8229800f612ba003d85a0800f622b2003d822f800f606a2003d87ef800f61c5e003d85d3800f6092a003d873f800f60886003d84dd800f6007a005b802d80176178e005d84648017617c6005d84dc8017610ca005d842e8017602ba005d853a801761fb6005d87888017600ba081e802dc26ec00b70863002dc217c00b70fdf002dc384400b70ea9002dc12a400b7005b0042c2174010b0f1f0042c3c44010b01270042c29d4010b00270042c1aa4010b01e90042c37cc010b10190042c388c010b060f0042c05b41a99005b84dd8016e10c2005b84658016e10ca005b87518016e1fb6005b80558016e12e2005b864a8016e136a005b80f68016e1356005b88f08016e16ce112c801ec26ec007b0ea1001ec3c54007b0a75001ec2174007b01e9001ec2184007b08c9001ec02ac10c90039891d800e6171a00398255800e60f06003983ba800e6066200398004800e600ae0039877a800e60eaa00398596800e60e4e0039889c800e60052003981c2800e606f600398048800e6094e0039800f800e6089e00398816800e610ce00398431800e610be00398254800e60e42003984fd800e61cd2003981c6800e607d2003981d1800e608d200398180800e6060a003983e6800e6012e00398229800e60542003983a0800e60e7e00398861800e615de00398717800e613d60039824a800e600b60039823a800e60ec2003986a1800e61476003987f0800e60842003985d3800e6087600398042800e61c2e00398242800e60072003d878a800f61ac6003d86b0800f61aba003d842e800f60d96003d8464800f61196003d8013800f60d66003d8541800f6021a010a801cc218c0073085f001cc430c00730039001ec2174007b0f1f001ec3c44007b0f0f001ec1b2c007b0127001ec488417c50039835e800e610c60039842f800e610c200398464800e6119600398432800e60072003d805b800f60236003d805f800f60216003d8354829ea00730869001cc00f400730039005ec0134017b0d65005ec357c017b09ab005ec3084017b112d005ec21dc017b0719005ec451c1a4d005b891d8016e1c5e005b82558016e0eaa005b83ba8016e0662005b83c18016e00ae005b877a8016e165a005b83938016e0eda005b82138016e00b60ba6804bc48ec012f0009004bc2e34012f0783004bc1dd4012f0331004bc015c012f0ef5004bc1d54012f04ab004bc00a4012f0b2d004bc1c9c012f0721004bc27ec012f0e69004bc1f24012f0305004bc0c04012f0469004bc39b4012f0451004bc44e4012f0385004bc0dec012f0091004bc129c012f001f004bc113c012f090f004bc40b4012f0867004bc218c012f085f004bc12a4012f0945004bc11b4012f074d004bc1d2c012f0313004bc3884012f09eb004bc39dc012f0fdf004bc025c017b06bd005ec02d4017b00bd0060c2174018308610060c2324018308cb0060c2194018308bb0060c346c0183069b0060c00e4018308690060c1b0c018307150060c042c018301190060c047401830b7f0060c0354018301210060c2eec018305530060c1b940183012304ad402f6012e00bd835e802f610ce00bd8431802f610be00bd87ef802f61cee00bd80ae802f61e2200bd85f1802f6179200bd8763802f6117600bd8544802f60d8600bd808c8042a016b06bd005ac026c016b085d005ac0274016b010f005ac02fc016b010b005ac1a7c016b06c3005ac02dc016b08bb05e44027614f6009d892a8027608b20a58804dc219c01370861004dc232c013708bb004dc1b0c01370dc9004dc046c0215009784338025e10c60097842f8025e1fbe0097873b8025e1e2a009786b18025e1ac20097842e8025e10c2009780ea8025e0d8608ba8048c1d5401230b2d0048c1c9c0123045b0048c1cb40123103b0048c27ec01230e690048c0c1401230b0f0048c26040123074b0048c1cfc12890029891d800a6003e002985c6800a60956002983aa800a60eea00298198800a60012002983c1800a600ae0029877a800a6165a00298393800a6227200298227800a6121e00298816800a610ce00298431800a610be00298254800a60536002984b3800a605320029882b800a612de00298036800a60f2e0029814f800a61676002985a1800a61662002984a2800a61a8e0029824a800a622da002983a6800a60e96002984cf800a616360029849b800a6196200298666800a6241e002986a5800a60922002983e1800a600520091825380246070a009181bd80246086e00918221802461406009187ac8024621b20091823e8024608b60091825680246211e009182448024600c2009187518024612e20091866780246192a00918610802461dce00918546802461fae00918447802462402009180fd8024621d6009182848024615c205228030c219400c30bcb0030c218400c30bc70030c1b0c00c3085d0030c3f1c00c30f0f0030c3c5400c310d30030c1a0400c306bd0030c29ec00c3010f0085400a60f1a002983c5800a60f06002981bb800a615f2002981b5800a61eb20029871983cba003f123b000fc2e34003f04ab000fc1d54003f0775000fc0cc4003f0009000fc1e0c003f0057000fc3bd4003f0b2d000fc1c9c003f001f0014c0a6c005309670014c0a64005310570014c01b40053078b0014c1e340053029f0014c2cec00530b430014c351c0053099f0014c2c6c005309370014c483c00530d4b0014c1f0c005300290030c0ddc00c30af90030c0dac00c30f590030c38cc1e5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3e5001ec00a4007b090f001ec1e24007b078d001ec240c007b004b001ec0dec007b108d001ec01b4007b0475001ec1e6c007b0797001ec0e14007b0091001ec129c007b001f001ec113c007b102d001ec219c007b0863001ec217c007b0e11001ec3a14007b0d43001ec00f400bb0945002ec271400bb10db002ec11b400bb0351002ec125400bb09d5002ec430c00bb09eb002ec39fc00bb0443002ec26ec00bb005b002ec009c00bb085d002ec218400bb0865002ec3a8c00bb0fdb002ec02ac00bb0c95002ec333c00bb01f7002ec46a400bb0e4f04184009e1e3e002787888009e1e1e002780138486200b70bc7002dc232400b70be3002dc26e400b70865002dc217400b7015d002dc3a8c00b7) (ReplayFast.packedGroup 1 0x7b0775001ec0cc4007b0009001ec1e0c007b0057001ec3bd4007b0b2d001ec1c9c007b1139001ec00e4007b104d001ec40ec007b0b45001ec1f04007b))))
def a22 : List (Nat × Nat) := [(15,0x1980c105682a4082031), (19,0x2e80278138090040014008203e01c00c005e008), (20,0x1980c105682a4122041), (28,0x8083301820ad0548260116041), (30,0xe284041e40cc062830416c0ad0548290130041), (45,0x31b07141c00d506703301900b6057027813009001f00c005c008), (48,0x19701740b3057027013008002080c002c008), (72,0xe706282f81780b805802b41520a004c025c12008e), (77,0x32f17e41740b6040010407c0380180098040016), (78,0x2e804601780a004d0260118038010006402c008), (90,0x65e05e02e816c0a004d026011808002080f8060026010006402c008)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2362 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2362 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2362 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2362 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2362 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2362 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2362 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2362 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2362 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2362 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2362 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2362 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2362 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2362 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2362 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2362 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2362 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2362 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2362 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2362 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2362 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2362 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2362 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2362 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2362 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2362 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2362 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2362 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2362 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2362 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2362 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2362 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2362 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2362 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2362 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2362 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2362 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2362 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2362 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2362 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2362 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2362 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2362 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2362 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2362 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2362 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2362 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2362 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2362 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2362 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2362 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2362 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2362 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2362 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2362 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2362 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2362 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2362 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2362 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2362 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2362 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2362 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2362 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2362 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2362 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2362 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2362 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2362 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2362 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2362 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2362 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2362 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2362 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2362 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2362 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2362 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2362 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2362 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2362 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2362 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2362 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2362 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2362 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2362 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2362 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2362 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2362 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2362 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2362 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2362 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2362 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2362 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2362 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2362 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2362 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2362 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2362 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2362 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2362 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2362 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2362 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2362 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2362 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2362 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2362 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2362 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2362 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2362 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2362 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2362 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2362 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2362 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2362 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2362 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2362 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2362 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2362 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2362 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2362 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2362 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2362 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2362 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2362 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2362 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2362 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2362 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2362 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2362 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2362 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2362 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2362 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2362 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2362 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2362 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2362 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2362 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2362 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 54, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2362 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8822) : outRef i%2≠0 → outRef i/2<2362 ∧ newAt (outRef i/2)=i := by
  by_cases he0_69 : i<4416
  · by_cases he0_34 : i<2176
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
      · by_cases he17_25 : i<1600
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
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
        · by_cases he25_29 : i<1856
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
    · by_cases he34_51 : i<3264
      · by_cases he34_42 : i<2688
        · by_cases he34_38 : i<2432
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
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
          · by_cases he38_40 : i<2560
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
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
        · by_cases he42_46 : i<2944
          · by_cases he42_44 : i<2816
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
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
      · by_cases he51_60 : i<3840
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
              · by_cases he58_59 : i<3776
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
                · have h := routePg59 ⟨i-3776,by omega⟩
                  rw [show 3776+(i-3776)=i by omega] at h
                  exact h
        · by_cases he60_64 : i<4096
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
  · by_cases he69_103 : i<6592
    · by_cases he69_86 : i<5504
      · by_cases he69_77 : i<4928
        · by_cases he69_73 : i<4672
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
          · by_cases he73_75 : i<4800
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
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
        · by_cases he77_81 : i<5184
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
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
          · by_cases he81_83 : i<5312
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
      · by_cases he86_94 : i<6016
        · by_cases he86_90 : i<5760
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
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
          · by_cases he90_92 : i<5888
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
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
    · by_cases he103_120 : i<7680
      · by_cases he103_111 : i<7104
        · by_cases he103_107 : i<6848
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
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
        · by_cases he111_115 : i<7360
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
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
          · by_cases he115_117 : i<7488
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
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
      · by_cases he120_129 : i<8256
        · by_cases he120_124 : i<7936
          · by_cases he120_122 : i<7808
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
        · by_cases he129_133 : i<8512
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
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8822 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8822 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8822 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8822 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8822 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8822 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8822 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8822 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8822 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8822 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8822 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8822 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8822 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8822 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8822 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8822 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8822 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8822 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8822 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8822 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8822 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8822 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8822 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8822 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8822 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8822 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<8822 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<8822 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<8822 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<8822 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<8822 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<8822 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<8822 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<8822 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<8822 → wantedMask (newAt (2176+i.val))=get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<8822 → wantedMask (newAt (2240+i.val))=get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 58, newAt (2304+i.val)<8822 → wantedMask (newAt (2304+i.val))=get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2362) : newAt i<8822 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_18 : i<1152
  · by_cases he0_9 : i<576
    · by_cases he0_4 : i<256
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
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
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
    · by_cases he9_13 : i<832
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
      · by_cases he13_15 : i<960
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
  · by_cases he18_27 : i<1728
    · by_cases he18_22 : i<1408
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
          · by_cases he25_26 : i<1664
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases he27_32 : i<2048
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
          · by_cases he30_31 : i<1984
            · have h := newPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases he32_34 : i<2176
        · by_cases he32_33 : i<2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases he34_35 : i<2240
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
