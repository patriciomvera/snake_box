import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x54214d725f906e1dd27619d3273f9caa711419a74b9ca526e10203510d411c30d3d1bf0d351bc9d2a7289c3c2c29c7d06b41881c5418105f9cf27279c3a70d2e9033e0cf4b9b9c302b725d01b9259496406d829d0fb051214084fa13e41910c403fb03d03f203c03020c002b90a942a4 else (if page < 2 then 0x33759eb338da2963027b79eb67a32cccb442cf0b3e680d8659e887bc1ec18601ecc7b262ec7b81ed995a9d4a717655c4ec13b44f5658274310503575fba75d9c867039bd813804dd7fa04cce2b597d3f259614db9d3a7419cb0baf4734baa9df274d24cc934410494a260507125e4978 else 0x58296179f8e7da9e327839da67329c69518545d52468327d99e0a7689d527469cc671950999b566d99b89f5e7cf4d2535e661dad74d6daf14a3d2826add28c63367a6461519061c51886ad118c6b4e7c29e2a7819d9e7539d167309c619aa66b0ddd37ccddc65ccded37c4ce533598c5)) else (if page < 5 then (if page < 4 then 0x8e89d6d8c69d6b75a9d69808a1fa7fbe13489120008791f797dc5f757dddeed86ee1c186f1e5d86e1d5783e9d54754e0f07549d5183b5ede7de9ef37b8dee27265e3977d1d2674927e79f967dc9e5678e9e1677b9dae7579d267349c727e49f6e7c19e527849d5a7489ccd60b5861a30 else 0x88be22b865219d979e19a979a08a82265e37bfe5b27bf65b096bde0096a65a896865c0602580d89e97395ef97cb5ee17cd5ee57d15eed7ca5f3225f894649b895e4fa896a41992495bd57395c256fa3ad87161cc8ebd4ac52d54af54be07480fe3d8815a4108f31efa8e95e788e99e74) else (if page < 6 then 0x6d99b626d35b496cddb116c01af56ba9adb6b05a996955a416885a0d67cd9bc59b9369475119241f101c37dcce62ed4b4926247ca14c04150d702ce074c13e963658f964e59596525989a3e6cf9a466d1944a51e94864a4929a4ae99be4a592b666e9b0242a900e62598926c99aee21f else 0xc603140c283070c101ca06ec187060012803d80f303b818a03be82569d558f5625587524d484520547b51892ea4b592cd48e521d485d21647e91e043cd0e843990b03564d3b3454d1430f4c3630d4c15301c60d18285ed17385ca17245be16ec5b815d8563150259e5f91b7e6df1b78))) else (if page < 10 then (if page < 8 then 0x7255c9672219f16aedaba6d191d0474d88b6bc9af041e1ad56b498026accfa93e9dab62eccbb02ec5a2c2619a045ffc90267a57fe68159ef67a99e603480d55978ccf49d55d72ca14d82c7916e241101b23e166c23f901555a945a40350073d7c8f5044c8ee04488081fec3530d0431a else (if page < 9 then 0x3a1568f4f513bb835d85c9ada6de8ed26cb8eca6ca8c8e5d09afe3228bbe5bc9ad25bb9af66b29aba1d09a161ce842a10999b610899a666799a9c7f93ca4de860637a92320cc8bca0c293860c58bb647883122ec91d24718baa2e372ee0ba78ede327555d4074e5d2a749dd227369ca2 else 0x4c8d523588ca53292ff490d1185745a87672595031a8a6c62cc0596159b586d7d73f95a56e164ee4ef575648a533db7b6dce828a06a819a062816a056814a04e812a046810a03803c59fe1200d95f4a78a64b8946448385d4b74989e62297b891a8190d9b05c25de82bc91c3b09036)) else (if page < 12 then (if page < 11 then 0x1fd4fa5798c7854801ae2b3d51a61201a454cd35184fde40022247958a95654c25eb77205e078fe4a2b910c4bb632a81f83218114485f5300d8c907aae2fc7a1dbb872cce746d552779579352591d1950018f372524f3a5938b566c252527a8dadda07197e4e1091b97c9e280070018 else 0x11844b113242090da022f220422828f5cd07d55ce38f7a52093163ef8285e99839e2a97a75e97901e69e73f9dbe0bac16e05be4d7934655c94ea53884665d584602756845f458bf645a8ab62a5774dd7675f6453915e4ce7e39f3476bdb809749fa17e8a6058ee9da8963268973be396) else (if page < 13 then 0xbc4b8c3ace3f79359cfa794dcc79432172794016605b64e09621da29225d1299fe4ea78620e999465181af8e81329c89e55849844f20eba3f8df11884168d05192d863558295f7155e28f965230fc4b90128ebf3b2cebd3f00fe009b826a55655640f9d68a5a3046b12113df4f593d7 else 0x6854498583492c24860a80a0868c73d59c3673996837592a549111194c0195162d18b5491511a6549a86574d4cc4c059ca42798940cccd9e883cb5b19359c194404c8410035d106de9a72c1cf272f97d73f5092d837164031e50334094271531010d55351b72e5c95f46d8b962381050)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x127914a53f5b2e40e9a9e3f48de931ea8203ed887b25089436b3964107d44605914ed141cc29018ed1ec6a142928b35aa60a4583836a597c10a5acd1e44269056802c2be8fb7a0902277951cd40205a9d637888000e62d402019bd3ed40fd21e9b4006a282773919c2674596a00b81ed else (if page < 16 then 0x46dfe21efcde779a8ad0465da0883459db6db9b281600599159c9d02f409b221c643b3ee090f251cbab136c1de39c8286456c20b32fd5eb0ca94ff2d70cb01154ad11238db1137049d3a108b511a410b0ca4fe93f9cb24548e395573605865e220b52ddbf47a9d96673300ff2b11684 else 0x2d0e0b003f8ab94d0d3553918b2e12d4327826e65f7ae408e800d3ae3a810a03a751666a9102241f5ff68041aa58cb1aa32b2449b45244672de8c8a78cda4232548921d942da0974fc32dd46f3222125e4928655327cc77454ceab31f0ad307001db3f31735328151d831c6582235605)) else (if page < 19 then (if page < 18 then 0x94d0736827d4b011aa6b701bd3442448eb86730dd5593d34512e858226b063c263d2414428a6e6701a7b3620c6c3d38f4f76e223f939d2466fcdb41083c51320946443ac0dd8847de1c555c7bb2b49b53974e4414a9a28a6b087ba9ae414057024fe73cc451363a2ca54fc3b067d41b2 else 0x5a055c9848554607d84bc0808cd981684c099499554634ad42c8db5a81c101d22b095124ada5839361aa94d5cb8650ca537a70c4f48b04a93fc133f53f1519088e2d18e49e9255216710f7564485043b789f492332125913ef94fe94a5b3053ee23a04e5fa676f5a9b70a4dd06db13c0) else (if page < 20 then 0x1d9c7045dec11640a43222d062d27a5a0a67eae07c5f199b15455b5d9009a72028448171d04c74cec65b8cd915d24a1cb47af8aff1e5873e2d509527a19b704c9d7da8fb21831949e919939e0a25b55cf775924226ccbd327492346fb5ba67755be96fac7f96e154f7792230395c4e47 else 0x653813c91b087d3a71dbf7b19669a075f219ab406914d8091012cc9424304a025302dd1148c8f2ad06f75d101da1be076610746853a344af56c8d8f108888219394e63aec68605881582b99b715e942173684b572d60eb736a8b482d2917d36823da868c1a52ded5117ad843f0de5120))) else (if page < 24 then (if page < 22 then 0x58450386aac1b300dc0cb936650231d1aaa74c47c25f09f22895021938c15ba523de6863487b51ed18d3854c7b9260d9fa0d8c74529507412af06c0572db722f494b47015ecc4e0814384315ec3e99b2d04146934bb0b3a244538c264252a3ad60b4653c70271bc6c731c41f712d87a3 else (if page < 23 then 0x72a05568b591f36b98d9d3ae5b2b176863117f0e5f18a86c81c0c7461d1cabf3b2a3c468e86218f1a3c58bf9a48699dec13a0c87c36bc5a11f0c7003d74d9046a94c151846bc47b838059bde1d45bc2503f4424993d2110710c8862ad49188da0bd740a20d236ee35e119450671b2192 else 0x89a212f91b95bf3144360739c08a70282d50b590a7856cc5c92cdbd9965e53094c652f8f50ed23b41c5e885a3fe7fe1eb07b3a09c86726c191c209599422a290b642c829662b841e3126c523f16ce5b389aae2728ec664c9aa8b871e801043230e4c0df545fa0a8b0087f9e52735a3c7)) else (if page < 26 then (if page < 25 then 0x31c8dc215a41720b5c1a20b4c10796647734250325491dadea03463e76a456fa031a6a42d038147accce00cd2fe47b405b01a1692472432b0405554056d9d63cd1f5f8fa4f1c7319d0082a55c34d9d8e07f0807c3f61c4e6511cb14e39ba47091ca3708c07687d40876fb1abd4d95368 else 0x6bf0adb6db45d12de45683821a6e178836911b19fd918566d1b51a7a1d8dd6f656e3b86b0196b4a592974e144994ea838624401e91978d9965518f236323e48a2e07895d651c943d07295f24421c9c43e7a79b52649d69564895016499925599e1d550961d47f71c6027565004c6cde4) else (if page < 27 then 0x70715c675702af5711acf961d0bc1ae138b2eddb6a6da49222498ce2426cdf033046e931be1d21b91b421f207c72c50ff20df076d2ac10bf42106aa32f5032546c5514bb49bd4d307880f005316da1a1290f06831b293cf672db4e403899e18e9b1e21e44a101391ea170d16d6c4825e else 0xa0b47441f1513b554c6fa1f1923b48d8de11f1079e197c6f14f3955d2eda43d18f459b5a1d1f0307c9d36a4a2f837b1baa375c29410ad46d52f447f86b5e0903f0728)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x56e549a2a711c083395aea05c7362becd0e10b86b31cd61b9876e1f392861f759840923abd06f51511dea05d59ca05c5517a413275144ad15b66817a05c0d742040061d40929a05e1de027533c87f5cb756946bb41d2817148a8170004d6f0b600001de063790a945590a4a64599445a else (if page < 2 then 0xa05e817a05c42336c16632eecab32650bb9473c88847409933f5cc3836321df7e64b3f56e9fd96ce54a67f6281787d8d0d409a81777061da871281787fc8771aa4dda376c13387fa3d052b95a1017e817a05cac241cc42610b14db56ae12817cd36c1ea079b509493208444bd514c523 else 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817)) else (if page < 5 then (if page < 4 then 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817 else 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817) else (if page < 6 then 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817 else 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817))) else (if page < 10 then (if page < 8 then 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817 else (if page < 9 then 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817 else 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817258a817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817)) else (if page < 12 then (if page < 11 then 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817 else 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817) else (if page < 13 then 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817 else 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817 else (if page < 16 then 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817 else 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05c49ea05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817)) else (if page < 19 then (if page < 18 then 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817 else 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817) else (if page < 20 then 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817 else 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817))) else (if page < 24 then (if page < 22 then 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817 else (if page < 23 then 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817 else 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817)) else (if page < 26 then (if page < 25 then 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817 else 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817) else (if page < 27 then 0xa05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817 else 0x2817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817a05e817)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0xb703b80fc06f6e07701c80dedc07203700bdb80e406e027c405e02d008cbc2532f08fcbc23b2f08ccbc223bc05e02b013cb423f2d08cf103680c405b880b405600dd603b015802f580bc05600bd603b01780afb01780ac017ac07602d015f602d015802fb01780b40572908fca423329088e9014809c0132708be701b80bc04f9c06e029013ee029013801f380bc052027dc05e029013c7c23b1f08cc7c2231d088db01d807c0376c03e01b005f601f00d802fb00f807403719088d900c805c0135c06e01f00bee01f00b801eb807c032017dc03e01900bfc032017003d1008803c0134402200f006cf017807c01f3c05e011007cf00f804401f7807c02200ff804401e007f804401e00ba204d0088036d00e803400b3403a011006f402200d002cd0088034017d008803401724052019004c900c804401348064022009,0x9ec09bd098e095f0930090308ed08d708c108ab089508670851083b080d07e007b207840756072906fb06ce06a1068b0675065f0631061b05ed05bf0592056405370521050b04f504df04b1048304560429041303e503b7038a035c032f030302d502a70279024b021d01f001c40198016a013d010f00e300b50089005b002d0000) else (if page < 2 then (0x3081740aa01dfa06102e8157081740b601dfa06102e816f081740b604dac852eb2147ac8517c8164092019f206102c8067081640aa019c205902b8067c81840b2057c205902b8126a2145e2061028804788144092011e206102881278814409a011c20510268047881840a204de205102780470814409e011e2061028813e9e11fa784470817c0a204fa703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ecf037814409f4d08eed02e813401b3c09a04b005d9028812408b47093d1c22f47087d1421b8a0650228017140aa045002e2815409a045c5024811400b40040010407c03c01c00c00418208102080f70408203d018e0810407e03dfe03f01d80de7611f9d847676119bb03d80ec0377607b01d80aeec07602b00dcdc25f3708fcd80ec03e01c00dc06402600b4d816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b5b81dc06e017b703b80dc04f6e037013805fb80dc04e017,0xbbe0b900b620b340b060ad80ac20aac0a960a680a3a0a0c09de09b00982096c093e091008e208b408860858082a07fc07ce07b807a20774071006ac06480619060305d505a705790563054d0537052104f204c304940465040103d203a3037403460330031a030402d502a602770261024b01e70183011f00bb008c005d002e0000) else (0xfa07b02d80efe81ec0d603bbc85c6f2161bc84def212fbc84a6f2119bc8447f81dc0ae037f207702b80dff81e40ee037fe07903b815ee2161b884bee2129b8847ee211db88466e2111e206902880c7881b40d2051e206f0348147881bc0da051b7857ede159fe06f02780bff81c40de02ffe071037813ff81c40de067e206f03580bff81c40de06bfa07103680b7881b40ca02dfa0710368197881b40d602de206d0358136d2145f206902480a7c81c40d2029f20710348127881a40ca029f20710348197c81a40ce029f2071034819ec214fb084dec212fb084a6c211fb08476c2119b08447081740b2051c205f02e8147f817c09e01ffe06102f807f0817c09e01ffe06102f813f0817c0ae01fc205f02d807fe81840ba01dc205d0268077e81840ba04d,0x92808fa08cc08b608a0088a0874085e08480832080407d607a8077a0764074e07380722070c06f606e006b2068406560628061205fc05ce05a005720544051604e804ba048c045e0430040203ec03be039003620334030602d802aa0294027e02680252023c0226021001fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x1760af05682af9c16e0a7043f382dc15e0a7b7057829c10fce0a9053821edc1520a7043f08304142091e1060828413b820a104e82470414209d04cf0830414209fc1050827c123820a104f82777c17e09f047ef827c12e08fdf04f826c11fbe0a104f823e8413a095046ee828413a09bdb05d827c137b60bb04e826eec13a09b045dd827c13a09bd705b825c10fae0b704f825f5c13e097043db827c12e087d705b826412fae09904b821edc132097043eb827c132097d1048823c11bbe0cf04f823f3415a09d046e6827412208dad04e824411b3a0910468216b413a08d045e482a4132089c9048822410f32091044821efe179bf85c6fe161bf84eefe137bf84befe12dbf84a6fe11fbf8476fe119bf8446fa171be8586fa14dbe84eefa12fbe847efa11dbe8467f81ec0b603bfe07b03580eff81ec0d605b,0x9c9099a096b093c090d08de08af08800851082207f307c4079507660737070806d906aa067b064c061d05ee05bf059005610532050304d404a504760447041803e903ba038b035c032d02fe02cf02a002710242022c0216020001ea01d401be01a80192017c01660150013a0124010e00f800e200cc00b600a0008a005c002e0000) else (0x1fa0e106e8277f41ba0db04efc8364192099f90708364133f20d906b8327841b20d704cf083641ae0c9f10688324123c20d10648247c41c20d1064f6833418a08ded06e833418ba20cd0628237b41a20cd062ee834419a0c5d10648314113d20d10648317641a20c9062e8832418e0c5d7067832418fca0c50428117541920c5022c001820be05e02e01600a080030417c0bc05c02c00810106082840830106082c4083820b10508106020c105c8107041720a1020c041820bf020e082fc142041c105f82c4083820bf05c8107fc1820bf04fe082fc15e09fff06082fc16f820bf05b827ffc1820bf05de082fc17609fc105f82ec15f820bf05d82def81780bb05902a813403afa05f02f01760b205500ebe817c0bc05d82c813403afa05e02ec1640aa04d00ebec1760b3055dd82cc15609bfb05f82ec137f60bf05d82aef81700b7059029812c036f605f02e016e0b204b00dbd817c0b805b829812c036f705b829c06fe20c10588247041620a9048f883041620adc105882b4123e20c105882bf041620af056f682b415608ded05882b4157d60bb055822fac1760ad055dd82b415608b,0xd250cf60cc70c980c690c3a0c0b0bdc0bad0b7e0b4f0b200af10ac20a930a640a350a0609d709a80979094a091b08c4086d083d080d07de07ae077f074f072006f106c2069306640635060605d705a80579054a04f4049e044803f203c303940365033602e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0xfb03dfc81e7dc0efea075f1038f781bfb40dbd606be9034f3819f940cbc2061df02fee8177640b3ae057d502ae88146f407b5e02fab015d480a69c04f4a0259f00fce80766c037320199700bc880463c01f1a00d8b005c480261c00f0a0058083c41c20c18083f41c20c18083f41e20c18083f41f20c18083fc1e20c18083fc1fa0c1fd07d83d41bbfa0fb07a83b6020fd07d8376020fd07d83b7f41f60db05dfe83ec1d60bbff07e83ec177ee0e706b82dffc1ee0d705bff83dc1ce0b7ff07b839c1aff20f706b82dfe41ee0e705bfc83dc1ce0d7ff07c83dc1cffe0ef06782bff41e20ed056fe83c41da0cdfd07683ac19bfa0f107683afe41e20e9073fe837419a09d,0x820080b07f607e107cc07b707a2078d07780763074e07390724070f06fa06e506d006bb06a60691067c06670652063d0628061305fe05e905d405bf05aa05950580056b05560541052c04fc04cc049c046c043c040c03dd03ae037e034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x5600f005ec01e00b9600d005d600d005ec01a00b8e027003ce017003ce009003f802400f1404a0059401a005a803400b14012005b003d80178b1c0ff81f80e003f01f00c19c0cc05d013809803ace06402e809c04801d66032017404c02400ebc01c00b6038018006df00cc05b01e0098036ce06602d809c04c01b66032016c04c02400db201740b602400e806dfc0e005701f80c002ee006702b80c004e01767033015c04e02600bbf01e00ac03e01c00599c0cc056013809802ce006402b00c004801667032015804e02400b33816c0ac02700d8059c00ae056018005c02cce06602a009c04c01467032015004e02400a3301900a802601200519c0ae054013805c028ce066027809c04c00f6402e813c04801d007b8015809e03000b003d9c0ac04f013805801ece066027009c04c00e67032013804e02400733019009c0260120039900b604e012006c01ccc057027009802e00e7c03201200780240043801900900300120021c00ba0480180074010f805602400f002c0087002b012006001600433815809002700b0021f00a804801e0050010e005402400c00280086402a01200480140043201380900240070021f009804801e0030010e00480180026010e283138a044808207fc0fffa07d,0xe7b0e5b0e3c0e1b0dfb0ddc0dbb0d9b0d7b0d5d0d3c0d1c0cfd0cdc0ccb0cba0ca20c590c100bc70b7e0b350aec0aa30a5a0a1109c8097f093608ed08a4085b081207c90780073706ee06a5065c061305ca0581053804ef04a6045d041403cb0382033902f002a7025e021501cc0183013a00f100a8006c00560040002a00150000)))) else (if page < 10 then (if page < 8 then (0x3141120858b042c38217e81d40abf40ea065f2075032fd03c81d75812c057ec0d602bde06b025fb03781afd81b40d7a40ce027ee069033ef034819f4819408bb40d2065d6023ca023d6065f605b00ddb025806ee816c037ec0ba05bb205700bf702c815ee815408b640aa015ea05902ad902a8116d815f98156d8156b81568806402a013009004500251018806402a012008a004fa04101ec101e8076080f405b0407a03b8203900cf901c80df901b8067901b80a7a8057a8096500af501efa015f404be80e7d019e50168096d0148096b011d500e8057a015002d500c80572015002ec0277009cb015802e5806c0172c01e00b,0x79a07780763074e072d070c06eb06ca06a90688066706460625060405e305c205a10580056c055805440523050204e104c0049f047e045d043c041b03fa03e603d203be03aa035302fc02db02ba0299027802570236021601f601e201ce01bb01a701940181016e015b013a011a010700e600c700a6008700750063004200210000) else (if page < 9 then (0x8003f81e80ec06102f01600a003e0105f810007f03d01d80bc03eb802000e206c03401400617004001c40dc06c0278134061bc0be050027c134096e28134093fa0f5072fe83e41ebf60eb055fd83bc1d7da0eb055fd83b41d7de0e7053f7839c18fee0ef073f4839c14fca0c5052f6839418bea0ed072f4839418bd60e7eb072f38397ec1b609bfb06f836f741b609bf706b825f7c1ae097f706f835f641ae097f706c835f7c1b20d7db06bf203501980c806282130417a0bbf906082e704172099c105c82a7041720b7f504afa82969412bea0b9b904adc8297d416766095b3052dc82ceec16e0b3e50568296b41520a59d04a821674132095ab046822e3c11a08ba704b821f1c11e08797047821e9c11208797044821e3c112087c505282171411a085,0x92008a3084c07f5079107480725070306e106bf069d067b06590637061505f305d105af058d056b05490534051f050a04e804c604a404820460043e041c03fa03d803c3037a03580336031402f202d002bb02a60291027c02670252023d0228021301fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x86808802400a0030012fa07401e00e006402400a5fc0e803c01c00c80480148e81d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0ba01d70237683800c1b68d5e0d606a01580a9ac0d0e0ce0275a82bf82700396a0afe09800c6b034383300995501140840050013441974190048ed20fc07c01f00f1dac1f0078e28338081c506703038a04e02071418004ee202eb8803ae202db88036ed60fe03f76b07e01f39f1c5f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315feaa02181080060025f810007f03d01d809e03edc06082741340998801c409a02f010004401c00cee05d82c015e0a60477503381980cb0454001f20e506c03141710007e83e81f20dc05dc001840bc05802800f804001f00d003bc41c20c105f02f01600999d01e807c03c01d80a8035fc0f007783a81cc0cee2839419bc507283263c04f01f008003e01a00b4001c20c105f02f01700af048d8010006102e013c09a02000fd180cc056024011c00dc50668327d01820bb05b82901291e02f00f804001f00d005ac008003081780b80500104b80dc03e01800bc054026,0xd940d4a0cf30c9c0c450c130be10baf0b7d0b4b0b190acd0a9b0a690a370a0509c6099409550930090d08ea08c708a4088e08780862084c0827080207ea07d207ba07a2078a0772075a0742072a071206fa06e206a3064c061005ac0563052704dd0493041603c00369032002fd02da0283021f01bb0171014e010500ae00570000))) else (if page < 12 then (if page < 11 then (0x155003e0110078012fc08003f81e80c205701f00defc08003f81d80c205b01f00ee000fa07a02a80ec04001f00ede010007903a01c40ce0379700f806e03001780a8022007fe079030814006e01f00cde0100079038819c0b0037b401e00e006903301900911e01f00dc04001f00d004400fc505b80dfa01bb40e206f03200be000c105f02c013a099ca05d82b413a08e045d54017807c01e004e202cf8a0bb01dde010007d03c81d80d0038eac7030b802000e206c028011406002ff506e028013a08cfd07a83301900c50427141b80c905e02b013a09a04802341150007e83d01e20dc056e6032017409801d0062000f1077039418a0b09700f806e03001780a805200ee2819409bc08d63c80cc064031412bc406281165c06e01f00dc06002f01500a7b817c0b005782a811d5500140060024700c205501d807c03bb80bc050027413408ccf05f02c015e0aa0536482c01400910470233401900b0054028013009104602134018a0b0050024410b0007903b01d00c205e02e0160070020ed610106081f00f19c03d016f101820bfeac70303881bc0c802fbe02000fa07403601700792c038819407803001680aa700b8044012008003c0140060027e03901bc0d4066032013805c0229b01bc0ce03e01c00dc064016fc07c03d81a80cc06402d008af808003e81e80e206501e71026c11e02b80e004c02000f806bab1c5c1ca07f03881be5807103280ec05e02dc104e826813208ceac70307201e40e206a034eec357f5638183900fe06f032013e000fa07a03a01c40dc06c03400f00610007f03d01d80bc03e010007c034016ea06d03381980cbda067033019608aa3808802400a00300124e022009002800c004,0x1381134212de127a121711c0115c110710b010590ff50fd20f860f3c0ef30eb40e9e0e7b0e240da40d680d1f0ca10c570c0e0bc40b600b3d0b250ae90ac60a620a1909e7099d0954090b08c208520809078c074d072b070806bc0665060e059f053004cc046a041303a20356030c02d00277025f02060189010c00d00094004a0000) else (0x11e01f008003e01a00b003a5c03e01800bc0540260074b80dc03e01800bc05400e88014006002000880380111002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500115803001640ac0540240063141780a004e826810bdc0c105d82bc15a08ec505e02c015a0aa042c001fa0f407582ec15b0007e83e81e80ec05dc001f20f607a03241710007e83d01b80cd056ee02f014009d04d02537017809d04d0250119ec0de06c035c18c0968003841bc0dc0680283701780a004e8250119780a004e826812808cfe07783a81cc0ce0574041fc0fc07c03c01c19c0ae04f023c114086e805c02c01520a60445280d404e026012c0154602b01380900470035180cc04e024011c00d0007c83d81e80e805c4001f20f607a03601710007f83e81ec0ee05f4001fa0fa07a03b01790007e83e81e80dc05e7c03641ac0d40640263e01c00d906b0350191c00d906b03501900989401a00600290130022f008003c81d80d0058be05802bc1540a60477702f81600af055029a000f107703b01d00b08003841bc0dc06c0282000e106e03601a00a0e806c03401920c604458028012208e0460223401600a004882301110007883b01d00d00584001e20ee07603401610007c83d01d00d805c70028413c09c04c02437817c0a004f826811d700b00548298148088a804c02401120860427803801a20ce0660323801a20ce0660320121e00d10670330190090fc07803b41d40e40667803b41d40e406602b36018209d04c8223f41f40f906e0306000fd07d03b01b9c506482179c19e0be05b82c015e0aa,0x1295123e11e71190113910e2108b10340fdd0f860f3d0ef40eab0e610e170dcd0d830d3a0cf10ca80c5e0c150bcc0b830b390af00aa70a5d0a1309c9097f093508eb08a10857080e07c5077c073206e8069f0656060c05c20578052f04e6049d0453040903bf0376032d02e4029b0252020901c00177012e00f200b6007900560000)) else (if page < 13 then (0x88812805401a00700300171f03d01780b805b025006ac007f03881840b004f0104001e20ee074034015bfa0f907b03c41d00b8c806282a01200890435d82c015a0a4048822f6018a0b8050026410b0007e83e81f20cd05df101f20c905802a4133760a004e825012208b8b015806c01e00b801a4c06601b00b804e0068003f41f40ec05cfe83e41d00d8060e082741320960447f03e01ee0e605b7302b81500a70437f03f01f60ea06d7f03ec1d40da05d6d027813809b0456b02d813c09804bfe03e01ea0e406a4001fe0fd07a03701771e03f813c07c02000f8068023f40f4071030817809a03c010580100071030817809a02000ec600d204902280e004001900a5e010007903b01c40ca038bc02000f207402b80e002f7004001c40d806802780c2c008003081700ae0500104b00e206c01d80bc05a024d006483041520a0048823a000fd07a03b01c20bb04edf80fe07a03b01c40bc03e87013805c010007802800d6e03f01bc0d406602700babc07e030017c0b40560275400e00600288138098048a601b00b805002681280897804001e40ec07402c00e2b007802c81580a804800c5f010007d03d01d00d803cae01f00ba05a02a01300392e03700f806002f013003a1804c016007001a00a00258010006102f01600a0020b002000c205e02e01600416004001840b805802800825006801c00c00520260124b00d803c01800b40540249401a007003001480900112801c00c00520260120022f008003c81d00d005801c5e010007903b01d00d0038a601b00b805002681100197e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c02c00e8f017807c02000f806801d7004001c40dc06c03400c2e008003881b80d00500185c010007103701b00a0030,0x145013f913a2134b130112b8126f122611dd11931149110010b6106c102f0ff30fb70f7b0f3f0f030ec70e8b0e4f0e130dc90d650d030c9f0c3b0be40b8d0b360adf0a880a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0xe046af03c81840b40598f01840b603e01d808003e00ebe02000fa07103581700771e030816c07c03b010007c02d1e02f00f807602000f807402dc20db05d828013a0949401c40ca03801800a4011c408f016c05e01f00c804757071410bbb00b405602a6b106b81680a9ac41a807f02f815009fabc1c00d402f815009e01fc6c0b605700d805d74c15802cba60a80145fb05700bb44833809da2419804cd5c0cc0265f805600b2fc02a0051ab819c04edb60e003065c05d00eb1a02d806d8d015c02ed620d606a01580a97e81580a801600a343833819804e02671006002f014808003e019005f102fc11e04001fc0ae02000fc001fa0f406d82ec13b1e030815c07c037010007c0351802c00a403e01900b0047811abc0b405602a4001fa0f4070836c1772e03f81ac07c03001780a801d6c08003f81e80ec06e01f00e006e03201357e06c03141700a004c82500171e01f00dc03e01a00c804401dc20bc04e826812808cbb04f8274122085e2833410b8a0b8050026412c085e2030408328038819c06e03001480923c07f02d80ec04001f00b7141820b705902bc14c096be02000fa06c03081540791c03e815407602000f80765c04f01f00c005e02a0134a00e206501c00c00520269400dc06002d0148098011ec0e705f02dc1640a901b4b007803001680a8022005bc02000f207603a01240717f03d01b80d806b02500aafe07a02f01700b604a00d5fc0ec05e02c015c08c016be81e80dc06c03581280557d03d01780b805b025006a3207402e01600aa04400a4740ec06e034019c08c026,0x121011c41160110910a510410ff80fa10f4a0f250ef30ec10e750e1c0ddd0db80d930d6e0d490d240cff0cda0cb50c900c6b0c460c210bfc0bbd0b7e0b3f0adb0a770a2d09c90972093308e9088507fb0795073106e806ac06890640061d05c6056f051804c1046a041303bc0365030f02b80261020a01b3015c010500ae00570000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x1c404001fc0dc05e01800bc05401f007740376871010007f03881900bc02d014df810007f038819c0bc03e01beb107801c25c07103580f8076030017809b5881a80cc0648003881b80d806801b80bc052024d6207f02f815003f1f04001f40d805c01d808003e01deae6b1d62023d62013e204d825c06701c00c005e02a00b71026c06702b80e005e016eac70303e81c40da066be02000fa07a030815407940070030010006402c0140088038011f00c005e02a013008003e01a00b003bb51d00d5e17c04001f40e206a0330170079c403f81f40418d8ba20ae05400dc04f55004e00d0050026bf02400218d01820b101700b35883800c15500520110050027341780b005682a8149d58e0607f03881bc0c9550032011005002758197438a04c0244d80ce05701f00e006e032013007fb51abc0e206f032013eaa04400a004d018008003201100776a35781f40e206d0335c010007f03881ac09a030008ca0070030014808c01155009a011006801ba001c80b405602a004801400600258010007d03081540a002000cf40376808f9f1bb6300380100064026008bb056828013a094045dd82b414009f04e8216aa013c02200f00276a35781a80cc064fc06701f00d4066032013a000c205e02c014007002000c805802955022004f02681140600200088018009e20ec05d82bc15a0a4aa802f008803c009abc1c006002d01580a9da8d5e023880140060020008803800bc08d5e013e046af039c400a004f01800a4040011003f6a381f603141780ad05502175881680ac054d6207f030817c0a9c08d5e07f02f815009f5806c02200f005c01400600244009e0300100044018008,0x1309128b120b11a71182111e10ec107c103d0fcc0fb40f9c0f840f130ebc0e700e190d9d0d220c950c650c190bda0bb50b760b510b120ac90a7d0a3e09ff098e094208cf0883081f07d50796072306bf069a0682063805ef05a60567052804d2045503d5038c034d030102dc02850260023b01d701bf01760144010500b900570000) else (if page < 16 then (0xc005a02a0100074034005fd066828013a09a048f8033819006102880475783800fe05f02a007eec1600ad052027411718030815406e01f00ccb00fa06501800b40557803f81e40d006102be4831418209d04c825aba07c03c01d40c8054e7e0fe07e01f80f9cfc1fc0f003f01c2e9027012001c0085d204f024003c010ba4098048006002174813c09800f0062e9027813801e00e5d204e0260038018ed406a0330190027c40708304161c0c0477c08c02000fa07a02a80f007002000c805ad810007f03b01b80bc03e01c00dc064016be04b017608003e81c4076030016806e000fa07403881ac07c03b01800bc01dc00c0052026012008002200e0060022000f207403401840bc05802800e00417809402000f207603400c0052008bc04a016e08003c819406e030014c400e2061018008002200e0044001f40e805b01f00ec05401dbf02000fe07603701ac07c03b9700f8076030017809802200bbf01fc0f2071037017807c0378003f81e80ae037010007c0356004001f40c205e02c008003b2e037010407c02f015004401d7f04001e40ec06101b807c0331e02f00f807602000f807401dc407002000e206001800bc03f2e03881ac07c03b01800bc01d2e03700dc06002f014807c01dfc0ec071030816009e03e0104700c205b01d808003a0148f017807602000f805801d2801c00c005202600880165803b01800b4048011005cb00fa06b01d80c005a0249601c40d603b01800b40497804001f40f205701b8066f008003f81e40e806801bff03e81e00ec07583381940ae0556d82f81780bb05902a807500070830417c0b80568247a003800e206f032018009f00070830417c0b805802771a03d817c0b8059025806db80cc05e02b014009d04a0240109b80bc050027413208cd6206102f815009fe80bc05c02c815a099042c6007002000c8058022005e201d00c205501e009003e019e046af0e205f810007f03701780a803e,0x163015dc1593154a14fe14b5146b142113d7138e1344130512c612871248120911ca118b114c110d10dd10c5103a0fb00f320eb50e3a0dbd0d4c0cdb0c770c140bb00b4c0ae80a850a2109bd095908f50891082d07c90767071006b90662060b05b4055d050604af043f03e90392033902e20289021901d00191013b00e400800000) else (0x35881e40b405900cfa02f016e0b205682a4129e00e006002d015008003201600880163007902a80dc04001f00ceb103781a40c804f017eb103f81bc0c802fb882000f206802c010407c0300107903a01a00c205e02801040332e01f00ec06002f016809801d2c01d80bc05a024008802f5c1920b805b8280132094d6065d0e28356ec1600ad055029011955009e02f0078012000c105f02e015a09f048dc0100071037019408a030b002000c205e02a81140417e8ba20ec06082a8058028b002000c20550280114041da8d5e17004001f40e206e02800c0053a1c19c07f03881bc0c9280328114070030014809b1a02d815c0a8013c001820be05c02bc13a09180030417c0b80568280123da8d5e07f03881bc0c90007c83d01e00d806403141700a8eac70307303900cc064e046af2aa07100c203001780a403e019e046af0e204780c205a02a008003e00eeac7032aa071010007d038817005a029dc05e01f00c005e026010007c02c00eb704001fc0d603c01d80dc06002f00d702357955038812f03080bc03e01ddc06602f01580a004a024011a08bd621c40bf02000fe07103301900bdc40be047010007d030809404001de046af08c01840b403700f8064029da8d5e17004001fc0e204d0148046aa04a007003001480980480110057102f011804001e40c202000c8022000f207603a01a00600290130092000fa07a03a01b007c03b015006a2004f02480c005202000f80470815c07c03700f8068032014be04b010007d03580ec06002de202000fe07a03380c005e02de201d805e029010007c02c011be047010007d02d80ec04001d8003e81b00aa03b010007c03b7607f03c81c407603701780a6c007d03881840ae04d01071023c07f02b808003e01db002000c205c02b807c0332801b80c005202400c801e2002f016808002200b0044a009203701800bc052024ff07883041780b705801023e08003e816c07602000ede010007f03c81d00b00378003f41b80cc064031412b1e030813c07c01f00b00463005801b808003e01900a5f010007d03601840b603b,0x17ce178f173916be1667161b15dc156b150914a5144e13f813c6137d133e12e71290123911e01189110910bd106610270fd00f790f2d0ebc0e700df00d700cf00c740bf70b840b140aa10a3009bd094a08d7086607f60786072206c0065c05f80594053004cd046a041303bc0365030e02b70260020a01b3015c010500ae00570000))) else (if page < 19 then (if page < 18 then (0x10007e83d01d60dc05e4b00d803c01680a8048011f706b830414009904a7b02f816e0a604b00db5784781c00d402a013c07c02000f805801dac0cba1c5072f56381955025c06e032010407c02f0148038009da8d5e06f032013c05f1802c015407002000c805ac008003081780aa0500106b107c01840b405902a5f810007f03d01b809e04100ff5638185f010007d03d01d00e206601e75638181bc0c804f017f56381853819c06e03201780a004f015809c01d7402000c105f02e015a01c0085d006e030411801c00c5d00480042e9030414201e00e0062aa83f015807c01655507002a00c0028ba009800c76a2d381680ac054aaa0fe07001f80c174013c01eba009c00e5d02d3808ae916a4045f00f007203201700b005482901110006082ec1700b0050027e000fe07e83d01be0dc06082ea000fa07a03280ec06002f016ec03201820a805002641280900426b1039de01f00e004001f00c805802800e00463605b02b812003600f803e3c05e01f008003e01380030817809203800c80500236004001840b80580278083811abc0be054027807f3418a0c104e8268133be0ba04f026c1157804001f40f206802b80e35707140a204f008eae08c01840aa01f00cf6b076037018207c03c6b032e87141980c88003c41ca0d006282c31a030417e0360174001c20de06e032418a0a0d6065d0e2819758197438a05102780475707141cbac0cba1c5002fd02f81760aa04d00ebfc1fa0f406e0304177ac0cba1c5042de028013a09a04a02000c205e02800c00400110076b12e803fc1be0d400f68832418a0b805802a41497e0bc02000fe07903a019c0bc03e01c4700b802000e8068019ac0cba1c502ac600b00380100064028007,0x13b11367131012c7127e11f111bf112510d91082102b0fdf0f7b0efb0eaf0e150daf0d630d3e0cf20cb30c740c4f0c100bd10bac0b870b620b3d0acd0a760a1209af093f092708ab0852080807a5074e070206b9067d062605e7059b054f051004c60487043003fe03b2038d035b031202c9029701f301a7015100d3008900570000) else (0x35885f81a808003f81e40dc06402f015007dfa0db05f02ec16409f01d7e838413a09a04cde0100079032816008a038b005001c00c004001900a004401c0089701b807c02f01500a401d1002800bc05202000880380116004001840bc0580280077f41c20cd06082b41232e033813c07c03001780a401db0838a0d4e283fc1f204ee806ed03881a80d2029e204780c205b00f8066f008003c81d00c205701b80675787101fc0c105801f80f1c406082c01237e8ba20ac0540097ab1abc3880c105801f40f206102b007c03a014e204d80d206701f00e002d0007d03a01840b603e01d808003e016d5e0e003501980c8060d620f0070035c19c0c804801b00d00580228104060020e283e817c0bc05d82a81350007e83e41d60dc05e6282f01740a004f0274128085cba1c5067033019004ee283381980c804c0138031b60bc050027412808ce283381980c804e0138039c506703301900ac02700b25c03e01800bc04600ec6c5d109402d815006801800bc049c0c2e00fe07801b00d0041017df80fe07a03c81840bc03e01bde00fa07903b01840b00379400dc05e0290120044011d80c105802b41540a4e506282f01600ad0556082b41540a40488232f008003c81d80ca04501c5f80fe07a03c81d80dc04101f4001f40e807103580ec06002d0065f010007d03881940b803cfd06d830417609d04cc700c205b01d808003a00ce203041600a0e046af08f01840a803e01d807c03a016e046af0e2047c0f206102d009803e01dfd07c83d81d00c18003881b80d005001c00c00520260124001fc0f207403701a00bc03e01bc001fa0e506e0314179c0c1e00708003f81e80f207402f016007c037fe070037c19c09ee2813400bc507803801a20ce0486082e015a0a905302238181c80d406603272035018a0c104e826813209604271007e01fe7e10107083040fc07ceac7030e285c010007f03881a009a030,0x15ce154114eb14af145813dc1385132112ca1281121d11f811c8117c113210ce1075104510060f6c0f150e980e4c0d980d410cf70c940c480bf10ba80b510afa0ab00a3d09d70973091c08c5087c083307ea0793072f06bf0668061f05c8059805180498045c03df036f0325030002900254023101e7019e015f00ef00cc00800000)) else (if page < 20 then (0x2e007903881b00c2029008f1025c06b01780a403e011fd066830415a09d03e01070014809804001900b0016000f207603280c0052026e2047803e019008802f5783800f205a02c8067b01760b005782b4149fa0f105682a812208cfd06d828013e09d04a6e02b414009d04a0247f41c20de0648304123f40c105d82dc154041ce06402400e2061028de00fa079030815c06fcfc1fc0f803f01e3fc1fa0f907582b75783800e6060eac7032aa04b80dc06401f00bc0520110024780bc037010007c03400ee203c419e0c105782125c07f02780f806002f015003b8803f017e340e2030415c0ac05400c003e018008e682f01600ad05502a6f012804001e40ce03701800a6e8155427411e02d80f807803b010007c02d760af0568290122085bb05802bc15a0a40467102f011804001e40d00610100066e008003881b00d00610180046aa04b025003b01c00b4052026008d8410007d03d018404001d00d65c09b02e816c0ae05400f8070016fd07003381980c105f02f01700b0050024411c08ced60f906082f81600a003e5f810007f03c817809e037017e5f0e28107f41f20f107703401920adfd07d83e41b20bb04cdd02aa071023c11806082840b003e00e0058023a00cf06282c01400910467d837c1ac0d4d805c0280132094046822ae8030414209e01b807002fdc0c505f02ec1600af05680eb2412208a044d5507f02b00fc02cba00c105080700317401820a100f0072e8030414201e00c55507002b00c002caf04f823c109bc0be050027c12c0890426282a412208a044cf824411e084cf048823c1095f8aaa0128a04302135885f810007f03701900bc05401f00def014009d04a023c117c507b02f81700b7059029bf41f20d106483141837f03c81d80e205802080f8060020,0x145a140313ac1356130212ac1262121611cd1184113b10f210a9106010170fcd0f8e0f520f200e930e3c0df20d8e0d6b0ceb0ca20c3e0bb10b680b1f0aae0a4a09d709730900085c0803079f077a072406db064105eb05bc0566050d04aa047b043c03fd03be037f0340031102bb027f0250022101fc01da015a011100ba00710000) else (0x197438a0e5067013b2e871419c04e002f141ce0c705f02e016e0b2bc05801f00e004001f00d006402c014d5e16007f02000c2058028013c08a020e805802a414c088ec05802b415408ccbc0ba056010407bda8e826afc105d828013e09d04b023b8b1ac0cba1c507255408f0178076037010007c01c004b50555048004802155025c06e02080f806002f00d805c022004aa805e01f00e003e01900a004401c00a0026b12aa071010007f03881900c205400f8076fc11e05d81fc0e206e03080ec03e01900b5d008f030414209e02f00ec06e01f0075b01fc0f2071037017807c037019005aaa0460060029013008003201600a002a200c104e8268132096018008002200e8003e81e80c205e02800ec03e01d8003f81e409e037017808003e019aa81c40b0814006002f010007c0238207903a01c40dc06102f01240831901f00c004001f00b0044016008e204b823c07701800bc04001f008c001e40e807103701600a0029008e802800c005202400f806402200e94046006e030014809803e019008f903b01d00c205e02e0160082020e206e034010406e02f014809001ddc0be05d82c015e0ad0478210075c40bf04780fe07102f009c04001fd005001800a404802000c804401d0007903b01d00b002000c80580292808c00c0052026010006402c011bf02000fe07902f016c076037b001e40e206102d81600a00209b80dc060029013007c032011aa81c409704a005e029008801aaa04b00d803b01800b4018006a804001e40920300148080033fa0f1072038419a0c105681f36c1820be05d82c815a08b020e102780f806001f00b0044011c40bf047810007f02d808003ffc09e03001780a804001f00d4001fc0ec04f017808003e01afe07a03b01c40c205c02780838813603c815c07002600fde010007903b01d00c2019e203b819e0c105782b40337003c81c40dc05002080a78811d04001fc0b602000ff141fe0eb05f02ec1640ad8003f41d80dc0500274135c408f008003e01d008801e7407f03580f007602f00d5e010007f03c81840aa0378003f41d80dc050027411910030813406001d008803a2005002080a40320110064b00fa07101e00b4054029,0x18f518b61877182017a4172416e816ac166d164815f215b315401501147413e7135a12cf124f11d2115210d410640ff40f810f110ea00e2f0dbf0d500cdf0c700c010b910b200ab10a4109d0096c090808a4083e07d80775071206af064d05e90587052404c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 24 then (if page < 22 then (0xe0607d03d81980c803be204b80dc03001780b404dac438812f03e81e40e2064aa812808c00dc060029010006402c007afc1c408f00f804001f00c803800c004d6255409701b80c804f01f00dc06002f0024001fe0fd07602ec173fe0fd07a03b01820bbe046af2aa071010007903081700a003c017808003e01dd621c408c81f40f207103258029c140091046021f2e87141e00e006701c40a2011c105682a4083820bb04f827412c08e8003841820bb05c02c013f8409e03e01b80c003e0190088022000f207603081780b005002080f80700300107203041760b005782b411c03ae283c016c090028813c06dea0dc056828013a08bf00700338198090028813bc01c00ce066014409c011e006703300e205102700474383c01c00ce066014409d0006082ec1700b004f82672e87141e00510278046e8027813003700bf0232e87140b4056a003e01800bc054026010004401c00ced46af08f82a00fe07703881bc06e028008f0235797402c00c105082000c205e02b014003128038819407002901300478808003f81840ae050010007c033c407e03381820a104001fc0c204e010007c038011fa06082ec1640af05500eb8a0fd078838419a0c105681f2e904001c20c105f02e01600a100f00739c17c0b805b82c812c036e2837419a0bc05802a014009d04882139418a0bc05802b41190007d03a01c40d006102680f0061740aa81c409404782300c105080c005201900b0044010006e203801820a104f02701317e04001fc0ec07103580f8077d001c0060011f6a35783c00e11c01d808003e01d00880178817808c81f40f2064030807c032011e203f01820b005701f00c202eba01c406082840f2071030816c0a00198003081780aa05001c00800320168003f81e80e206e03601780a003e01865e2bf828408002200e0062000fd07d039418a0bcd6065d0e2858010007903081780b604f0107283141780b805902535807141ca0ce0274b80dc04101f00bc04c01f008f2033c17c0b705802bc1091c02e013407602000f807402355038807f03c818405a02b010007c03b4007c030010007c03401600880380116c07603700f807003701900c005e0260076362e882d815c0a803f81d809e03e01c00dc064011,0x198c194018e9189018101790170316b9167015bc1563151a14b41485143c13e5137612df127c122511dc1186113010da1081102a0fde0f9f0f600ee40e570dbd0d660cf50c500bfa0b960b160ac00a4209f9098908c80871080d07db07a9075206d4067005f00580050304aa046003d3038a034b02e70291022d01ad013100a70000) else (if page < 23 then (0x19c0ae04f023c10bc4058026012002e0140060021fa0e607202ec1600ad05271018203101668832e82e01600ad05482280f2071034eb10e2040418208003e81e40e2061028008003fac438810106082000fa07903881840b405602800838187101820b00387101820b005701f80f80610170043880fd06082c00fc07000873f07e03041780b705802400fc07c03801000210007f03c81c40c205e02c00f806e0310106af0e2030416007003501980c80108003e81d00d804d01d808003e01d008f102020c105602a014208003881840ba05001600a003e011d0e1c407803041600af05682000c205d02800a0023c407803341820b005782b40c2028008eaf0e204782020c1030816404001f00ceb10e2040418206102d01640ac020e203c01b00cd06082c015e0add606870e203c01820b005782b40fa06102eeb034387101e00c105802bc15a0710308144021c407e83041600af056f101d80c105802bc15bdc0be05d82c015e0ad0537030e2047c10007f03c81c40bd5543880c105801f00e0060ec06082c015a0a40464001f40e806c03081780b805801e008376004e7407d02d80f807602a00ff101820b004001f40f206802a00e0046010ba01c40be05802380c105082000fa07103081540232e01f00c005e02300f80465007903880e0060029011f1010007f02d80a804001fe204e80ba05b01f00ab8a0d705f02e016e0b205300db2f17e418a0af055829c08a03a01b5d02aa047823009e04c00f806e02000f80680238d8ba21c407880b805955038812e094044006002f014808002200ce200f7fc1fa0be05d82b414009f04e822af007f03c81c407a037014ff03c818407a03701000640118d8ba20ae05401e40e8071030816007003701780a40490007e83e41ec0c105c00f40600290100064011fe0fc07b03c01da0e607203781980be05df101fe0cd06082c015a0ab054828413a098e806082ec15a0a904e821357838010007f03d01e40e803e01b808003e01a00c8052000f206802c00f406e02000f806757840418207f03e01e80e206101f00e006e030014809804001f00d005b880c105782a7880e0058027010007103000c005001f00e4001e40ec07101e80c0052026d80608274132096bf01fc0f407903080f806e01fe202c015e0a98f00f807602000f807402c00ed5c0ce04f004401fc80cf06082ec15e0ad0426d0364192099,0x1b251ae91a851a2f19ff197f18e5183e17ff178e1737169d161315a01523146413bd133f12bf124c11e8115b10c11077102d0fd70f710f180ecf0e520e3a0de30d580cb10c5a0c030bac0b620afe0a8b09f109a5091809020892083b07d90725068d060305780522046e03fe031602e6025b01f801bc0158012800c40085002f0000) else (0xe106f830413fc506a03041760b70500274133e80e406a03301900c505e02e0165978c6a0fa05e02c815409a01d7141980c804e01540391001780a40400190088038019c507e03e01a80bc05c02c810b55009e01f0078013901a80cf062830415a09d04882131a174038811e06082b405202000f806801c00add85d00e204781820ad014808003e01a007002afc071018202c0147141fc0fd07c832418209f04cf141fc0f0067032013806f00e4001fa0f906f83501780b8de06a02f81760a004f8238109c407f83e41830007e83d01be0d906a02f2000fd07b83d01be0d405e4001fa0f406f83581a80bc8003c41d80e406802bc15bc408083f81e00e003e8083b587102020c103c00839016e0af055829c1090007083781b00d60608277f41da0e6056c001c20cd05d8274123b80d605d828013a08ce203b01cc0b00568233e41b40d405b8280132094f906d0364133f20f107503a6e816c0b3df06a02e014009b04c8253fc1c20df06a7141e20e106e03601a80d00507f83bc1c80aff1077839015fc80d606a032018a0bc050027c13a094e106f835019fbe0dd06a025fa81c80b7054829fa0840418207e03901c3b41cc0cd056f5703976a3a081cbfc1e20ef0727f837c1a809fef0748390157b40d606a7503981c9c409d01b40d603e00d7100e2031008eae2aa07101c00c1038818006002000f8074022005e046af2e815503880c105081f40e2061018007c03bc40b8058027408003881ac0c205b02800f8060020aa81100388184060029010007c02200ce200cfb41cff8811f04001e40d00610100067880fe07e03c01600af056829013b760b0056828013a091045dd82c015e0ad04e8217880ff06682c015e0ad,0x1390136112fd128d122711dd1179111510d610660fcc0f320ef30e8f0e2b0dd40d710d410cea0c930c3c0be50b8e0b420af90aa20a730a2909e009960940091108e208c0086a083b07d707a8077906fc06cd069e0662061605e705cf05aa057b054c051d04fb04d9048f045f03b80311026c01ec01d601be015a00e90093004a0000))) else (if page < 26 then (if page < 25 then (0x38811d04001fc0c202b010007c03b7d03e81ac0c205b01f00ec03fc406081f40f2071035818404001f00c8043701800a404802000f8044018008003eec2aa07101820af01800b404402000c8044015bb0aa81c406080c00520240100064022007dd85540e2030406002f0168080032011007002ae8071013c09801800b4052022010004400bc40bc8307a01bb4aa81c409704b006002f0168046fd17443880c103e01e005802888014006002f016808002200beac7030b802000e2066032014006002f016eb103c81c40d4069d625d02aac7807c02f010007c026011dd06d030413a09904471018209c04800b805001c00876a3579740aabbb43880c105801c00c17443880c103800b805110030812406002901000440198d8ba20c105880b80597c03e81e80f206101e0077b515540d406603200880140060027101e20c105680bb1b17443880fd06080b805955023c03e01d808003e016008802c0095f838811e01780ac04001f00700138817e04001fc0f207103580fae008003881ac0d0030015cb007603001680a402200bba011c060828407602000c004400b7804001e40ec06102a80e2aa0710220071030808003a011007001b5887102f817803e81e40c2054c105d82dc160021ce057027812008ffd07a03c41b80c1056e08104043ae0c505c0280132085c504e824411a086df06d82f014009d04a65e31a83e817c0bc059026807597438a0fe06701bc05fa1c38a0ce06601a80cc04eda064830413a099048f5638197e8aa812e05602a00dc06401f00c005e00e0026b032e871425e08003881b80d003801800a4049a80cf06082ec14009f0426b00e283381980c80276703141600ae0500278122085cba1c507f03e01e00e506a033810003e0187283141820b605002741320910448213c41c80d40688314122084c5058028012208e042f203841a80d10628244109d00dda55409701b80c803e01d80c005e00e0027883841bc0d4064830414009db5009002780bc02400f0027141bc0c105d828013e09d04782132e871410a065cba1c506701fc0de02fed465d0e283380de02f,0x18021791172d16a21627158d1500146613d913b6133612d0126c11df11a0117b112410db107710450ff90fad0f490efd0ea60e330df60d9d0d1d0caa0c460bef0b980b250ace0a4e09e809ac09700927090508bc0880083707d10785072c06e3062f0595053f04f3049004030386033002e7029101f70194013b00ca0098004c0000) else (0x17e8ba21c406082c015e07d03881b7b51abcc6c5d10e204b81820a104802000fe07c03c01c80e206102f016c05002000cf6b08083040fc07ce20380182090035818005a010e204e80fe06b016806b880e006082400c0029010007c032010e061c409403040fa07203881a80600290106af0e205c41c008003e81e40e40710307101c00900388180062010bf01c408802bc0a00200088038019c08d5e1c40be047810007d030808003e01600770235781f40c205d02b7142020ce058e701f407bd003880e0060818005e0290100074023d043880f1070030415a07e03071018203101480478a0f607382f81700b7059021fc01980c8030814409f0007e83d01e00e406e03301780accba1c506603200cbac40fe05f02a013f1b174438a0fe07c03901ac0c105f02ec15a03a01b00bb1b174438a0f6072030417c0bb05680e806c02ee2835419c03d0186b10bf047810007f03701640a804f02080f804001f0076b132e85c01980c804001e40e206e02781140611c01e008003a0130064600aa04501c00800320168800c005e02000f8044018008f006602600c205100c0047811abc2c008003081700a0045010007f8a0ff07e838409dc5040813ae804001fe0fd07703901a80c100f4001fa0f1077032418a0c1056c001fa0f107083781920c50507e83c41c20de06603141820918003e41ca0d70628306000fd07c83c41d20bb8003f41f20e106c82ef1a03a01700b0057022006e027e284001fa0f1070833819a0c18003fc1e20ec0680314161ac42c00f804001840bc04d0100046000c205e02680c003a0110076d830414009d04a0233b583bc1c80c906081f00f1c5057824409d97438a17e072838010007f03c81b807dc5072032415e0910276b10bf05e01fc0f007002000f206401f00df8a0e1057824409d97038a0e406702bc12204ecb85f805782ac08203dfd07883941c00d4066031418209ce281380630007e83941c00d4066031417809c80030417c0ad04c8246000fd07883901a80cc06283041600af0548212e804001fa0fa07003681b00c50608078031c507f83f41bc0c105df100e2031017eb1030817c0a801f,0x1879180616f716b81654160a158c14ff147f142813b5131b12cf129f127d11fd1197115a10f610ad103c0ffd0fbe0f0a0e700e330d7f0ce50c9b0c440be00b8a0b0a0acd0aaa0a3709d3096f090c08c20878082e07c80764070d069a063705ee0595056504e5049b040e03d10378032c02bc0299022801de014600b9006f003f0000)) else (if page < 27 then (0x2000f107603901a80c505802ac122084e284001fe0fd070030417c0bb04f0270075ae0c9062830413a099043dd006d032418209d0148044013f40c105e02ec16e09a01d6870e283f41f20d406483040fe071037819a000fd07c839c1b00c1c6c5d10e202c005c0288003081780a004d01000740340118003f81d80e206e03601780a003e01875632f87101ec0c103f01e40e206f033016c07002f01600a003c01ced60f6077030417c0bb03f01f3b583d81bc0c105f02ec0fc07c8003081780b805001f00ec03e01d00b7101820b003f01f00f207103401980c205c02c80f805802600e805b880c105801f40f2071030816403b7e8ba21c407f83f01e00c905c02c013c09c04c80b0051ac43880c105801f40f2071030816403fc406082c00fa079038818406002d00ef101820b00168074023c406082c003c01de203fc1f80f006082c015a0a904e5f80e2030416007f038018005802900e80477601cf7687101820b003c01c0023abc3880c105801e00e0011bf01c40bc04a012008003c81c4052019e805fa2e887102320c105482000f207103581900b002f01276a35787101820b003f01e40e0061011007402200cbf01c407003040e006001700b0023dacd5e1c406082c00fa07903880740338d03880c101700a31b07101fa0c105800b80580289400dc05e0290120064023c4078030416007003000bc05201de205e025008003c81d80e202901376b0bc0404182079034016006fc406082c005c02800f0060021c0cba21c406082000fe07903881bc05dc406082c00e20310170078031c0cba61c4078030416007f03c814405fc0cba21c407f83041600a903e81e40d40600178047811abc38811c03081700ac02000e8032aa8304142090011007803001200873f0e203c41820b003f01f38187102fc0c105801fc0f2058e204a41820b0dd85540e204782300c1010007c032011ed41c40bf04782380e004001fc0c0056010007c03a011e0617004001fc0f207203881a80c805001876a35787102fc08003f81c80d2064030815c0a9abc3880c105801f80f8078ed45d10e203040f20690170097b515fc1820a10200070031da8aaa0900085550e204041fe0c103c01c3b5169c027740aaa1c408f030416006102d015003e00eaa8110038818406002000f806402200a0026362e887101d80c105800b80598d83880ee06082c00f804c01700b0021c403880c4053bb43880c105801f00f00720386af0e204601820b003e8184032008,0x1c361bb81b2d1ad71a711a1b198e194418f81888180b173016ca166415e7150e149d13e9136912eb12a1126411f31166114e10f5109c101c0f5b0eb40e410dc10d820d1c0cc50c540be30b7d0b190a990a3509b5090e088e081b07c2075c072c06ac05f8056b04d10478041203b90387032e0309027c01ef0189010900d900730000) else (0x1740aa81c4060828413c08003c81b00c205c0280134076030010007c023abc3880c105801e40e206101680a0023abc3880fd06082c00f20710308047b51abc2f012c09402dc10007903880ec06e03001680a6f008003c81a00c205501c76a35797403880c105082000f2071030817805e02000f8047b59abc3880c105801e40c2011c6c5d10e203f41820b003f81e40e202ced66882e887101820b003c81c40d202ced670235797443880c105801f40f2071030814003fc08d5e5d00e204782380c105801f40f20700308047811abc3880c105801f40f207003080c4023c08d5e5d00e205fc1820b00380184030011d5e1c406082c00c201e008f6b2e987101820b005481f00c20500185e01000790398160071748afe0c1050808803c01cd5e1c40968304161d0038811e08e01c80c205e02e815004001f00e80480237483880c10580078021da8d5e5d10e205e025c0b004001e40e206102a80fb1b174438817009703b01820b0038819c0a003e01800b2e804601820a1030815406e01cba41c406082c003c018e8070235787102f817804001f40f2061d106483141600a905370235783800be05400fe602841360900468228109abc1fc05f02a013c03f55008a0170050027581974aa81c5088018406002000c804401d7e07f02d810007302f00f806dae0d405f02ec1700b705702a014e0a004f80db9f1b0c38a06a02780f806002f014808003e01a0077141f40be05e02ec16409acc06282b012008d04544008a030010004401c005b002000c205e02c013c040011,0x11bd10d510550fe20f2e0ed70e160db00d300cb00c090b620ad50a4809ef096f092508cc088d07d9078d06e6063205cc0580050004b7046b041503c9038a02fd02990202015b010400bb00640000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1766 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10285 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x1000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000002000000024000000102001002100120000801000180020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10286 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10286 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10286 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10286 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10286 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10286 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10286 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10286 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10286 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10286 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10286 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10286 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10286 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10286 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10286 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10286 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10286 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10286 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10286 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10286 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10286 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10286 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10286 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10286 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10286 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10286 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10286 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 38, refAt (1728+i.val)<10286 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1766) : refAt i<10286 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10286, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1766) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10286, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1766
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1582198005609a20015821d800560d4a0015812880056060a0015861b8005612460015826580056153e0015858980056094a001585a78005616c6001581618005609e60015846c80056008a0015861d8267a00170db10005c24140017050f0005c1cbc0017052b0005c1334001704330005c13440017043b0005c1a94001702510005c0c1400170c6f0005c133c001704cb0005c0eb400170dbf0005c1c3400170a6f0005c1c44001700bf0005c2a94001702b30005c0abc0017000b000ac062c002b019d000ac366c002b07eb000ac05a4002b0a09000ac15ec002b06b9000ac1bfc002b07f1000ac346c002b03f503164002e1b7e000b805f8002e154a000b83868002e0a92000b82618002e097e000b825d8002e0e26000b838b8002e0996000b81d68002e1b62000b84828002e1b52000b82668002e09a2000b861b8002e1246000b86918002e0d4a000b82678002e002a000b84b28002e0dfa000b837c8002e002e000b80418002e0016013386b8804ce165e013386ac804ce13820133854b8263200170db10005c1334001704d10005c30dc001704cf0005c2414001700150005c1bf4001700130005c132c001700370005c15b4001709650005c02fc00170dbf0005c1c5c0017070d0005c14ac001704330005c10ec001706a50005c0944001703050005c248c00170c5b0005c36cc0017099f0005c14fc00170a230005c002c1a8d001586df80056017e00158552800560e1a001582a48005609860015825f80056097600158537800561b6200158287800560e5e0015829580056099a001582198005609a20015821d800560d4a0015812880056060a0015861b8005618de0015826580056002a013380998106602d204198693810661b6a041986cd810660312041980c6810661b6e04198525835c2026700150099c36fc0267070d0099c1bfc0267052b0099c1334026704330099c13440267043b0099c1a94026702510099c02fc02670aa50099c0abc026702b30099c132c026703ad0099c36c40267050f0099c1cbc026703050099c30dc02670c6f0099c24e402670c3d0099c1fac026708450099c1ae4026700170099c1b0402670c570099c1ed41b65001586df800560e1a0015837f800560996001581d6800561b620015829580056099a001582198005609a20015821d800560d4a0015812880056060a001586378005608320015861e800560d7200158015800560a560015826680056086600158268800560876001583528005604a200158182800561b62001586df80056017e0015855280056056600158157800560a1e001583978005618de00158265800561272001583f580056186e00158360800560e1a001581d680056187a0015842280056002a01338009804ce0b66013380998140e0fb2050386cb8140e19be050386918140e139a050383898140e0e2e050384828140e1246050382678140e100a050384108140e153e050384908140e157a050384eb8140e0d120503815c8140e0a0605c6820cc133408330d23020cc14ac08330433020cc13440833043b020cc1a9408330251020cc0c1408330c6f020cc337c083304cb020cc1f1c08330dbf020cc273408330725020cc02fc08330aa5020cc1c3408330549020cc130c083304bf020cc12ec08330a6f020cc0eb408330db1020cc36a40833050f020cc1cbc083304cf020cc05ac08330169020cc1ae408330d27020cc370c08330d9b020cc06240833018d020cc36dc083309fd020cc345c083307a10597402fe1b7e00bf8386802fe099600bf81d6802fe1b6200bf8482802fe0a5600bf8266802fe086600bf8268802fe087600bf8352802fe04a200bf8182802fe186e00bf8691802fe0fb200bf8637802fe099e00bf85cb802fe01c200bf805f81066139a041983e381066026204198392810661b86041986cb8106608320b5f825382d7e0df20b5f837f82d7e0d720b5f80b5816ca094f04cd0253c132c094f00830253c021c1a710419804f81066023a041980af8106617220419837f81882017f0b97005fc36fc017f070d005fc132c017f03ad005fc36c4017f02cf005fc14ac017f04cd005fc10cc017f04d1005fc10ec017f06a5005fc0944017f0305005fc30dc017f0923005fc1f64017f0c6f005fc2d7c017f0dcb005fc02fc08330dc1020cc267c083309a7020cc365c083300ed020cc23bc08330c3d020cc00f40833006f0525402fe1b6200bf85af802fe002e00bf86e4802fe17d200bf825a802fe097200bf825e802fe05ee00bf8295802fe099a00bf8219802fe09a200bf821d802fe0d4a00bf8128802fe05fa00bf83ec802fe1b8e00bf82e8802fe01c200bf85cb802fe1b7e00bf8386802fe0a9200bf8261802fe097e00bf825d802fe096e00bf8265802fe075a00bf8182802fe186e00bf8637802fe09e600bf8278802fe083200bf86aa802fe0fee00bf85bb802fe1b8600bf86cb802fe163a00bf8271802fe108a00bf801d802fe023a00bf80af802fe094e00bf8241802fe017e09c28422c2414108b04cf0422c1bf410890b1d849182c7603da0b1d820c82c7609a20b1d821d82c76163a074a86e5c2d7c1b970dc906e5c0bdc1b97052b06e5c13341b97043306e5c13441b97043b06e5c1a941b97025106e5c0bf41b9707d906e5c371c1b9705d106e5c36fc1b97070d06e5c15241b9704c306e5c12fc1b9704bb06e5c12dc1b970db106e5c0c141b970c3706e5c248c1b9702cd06e5c372c1b9b04f306e6c355409e10dcb80708372e0e1a0dcb85958372e18b60dcb86e08372e15de0dcb807f8365a16bf0dc905afc2fa416bf04b505afc12e416bf04bd05afc038416bf0b9705afc0bdc16bf0dbf05afc1c3416bf054905afc130c16bf04bf05afc12ec16bf04b705afc36c416bf02cf05afc14ac16bf04cd05afc10cc16bf04d105afc10ec16bf06a505afc094416bf030505afc30dc16bf092305afc133c16bf0d7105afc13d416bf0c5b05afc2c4c16bf06c705afc2d8416bf0b5f06e5c2d441b9704e306e5c0bcc1b95) (ReplayFast.packedGroup 3 0xbf858e83552002b019d000ac0474002b0091000ac00ec002b003f000ac1334002b04d1000ac30dc002b052b000ac10cc002b043b000ac1a94002b0251000ac002c002b0bd3000ac1c34002b0549000ac130c002b04bf000ac12ec002b04b7000ac3534002b00e1000ac2e5c002b0db1000ac2414002b0da9000ac0c14002b0923000ac2e34002b0b2b000ac133c002b04cb000ac1d64002b010f000ac23b4002b0621000ac120c002b06b9000ac1e04002b016d000ac0f3c002b057d000ac03a4002b02f5000ac0524002b084d000ac023c002b0097000ac1494002b0015005fc312c017f0d3f005fc316c017f099f005fc30fc017f0045005fc15fc1875001581698005601c20015829580056099a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbf8320802fe020a00bf84cf802fe096200bf825a802fe097200bf825e802fe09c600bf8180802fe12c200bf80c5802fe02be00bf8261802fe097e00bf825d802fe096e00bf85cb802fe05ee00bf8537802fe1b5200bf8287802fe165600bf8267802fe07b200bf809d802fe0a3600bf84e1802fe012e00bf84b3802fe0fe600bf8278802fe09e6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbf840c802fe0a5600bf8219802fe087600bf8352802fe04a200bf85e9802fe0e1a00bf82a4802fe124600bf8182802fe01c200bf86d8802fe021200bf8310802fe01d2) (ReplayFast.packedGroup 0 0x2fe023a00bf8266802fe09a200bf861b802fe001600bf868c802fe1a9a))))))
def a0 : List (Nat × Nat) := [(5,0x1abc3880c105801e40c2011), (10,0xd5e1c408f830416007f0308168070011), (95,0xd5e1c408f830416007e03281840ae011), (595,0xe205e025008003c81c4052017), (1058,0x702357871023c06102a008003e00e), (1422,0xe203fc19a0c105802b415209d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4330047c1344011f043b0047c1a94011f02510047c0c14011f04b10047c35c4011f04f30047c13d4011f08590047c0bd40bd5007d86d8801f6099a007d8268801f6186e007d8295801f60866007d821d801f60d4a007d8128801f60016007d85e9801f60e1a007d800a801f6077a007d8422801f6002e007d8267801f60996007d8482801f60d7a007d804a801f60056007d8490801f60212007d803c801f61a32007d82a4801f60986007d825f801f60976007d825b801f61a9a007d8070801f605ee007d86d4801f6060a007d8491801f61656007d8310801f60906007d85ae801f6133e007d8258801f61ae2007d825a801f609ea007d8500801f60972007d8279801f616ae04bc803cc005400f304cd003cc134400f30c37003cc14ac00f30433003cc10ec00f306a5003cc094400f3000b003cc2f4c00f3070d003cc152400f304c3003cc12fc00f304bb003cc1c4c00f30d4d003cc038400f30b97003cc1c5c00f30db1003cc0c1400f30923003cc348c00f30b8d003cc2cac00f304cb003cc1d6400f3010f003cc01f400f30845003cc004c00f30017003cc01e4011f03c30047c1b04011f08170047c2afc011f01970047c06a4011f01ab0047c267c011f0a970047c120c011f0d710047c2634011f03a90047c20cc011f0b8f0047c1d34011f057f0047c189c011f06f30047c0da4011f036b0047c1fb409f5007986d8801e60016007986a6801e6099a00798268801e6186e00798295801e608660079821d801e60d4a00798128801e617a60079838b801e60e1a00798389801e60a9200798261801e6097e0079800a801e600fa0079803c81ae200fb010f003ec12ec00fb00e1003ec2e5c00fb052b003ec133400fb0433003ec134400fb043b003ec1a9400fb0251003ec0c1400fb0c37003ec248c00fb0d23003ec133c00fb04cb003ec23b400fb011b003ec046400fb01a9003ec14f400fb07f5003ec28f400fb0d9f003ec2a5c00fb098d003ec294400fb0d71003ec0ea400fb07a5003ec15fc14d1007986d8801e6021e0079800a801e6099a00798268801e6186e00798295801e608660079821d801e60d4a00798128801e60016007985e9801e60e1a007982a4801e609860079825f801e6097600798388801e60e26007986a6801e601c2007985cb801e614de0079838b801e6120a00798182801e6124600798691801e6099e00798265801e6077e007984b2801e60dfa0079837c801e6144600798509801e6002e0079803d801e60106007980d4801e6090600798561801e61b4e007986b8801e6152e007983d2801e6131a057e800ac1334002b04d1000ac30dc002b052b000ac10cc002b043b000ac1a94002b0251000ac002c002b0bd3000ac1c34002b0549000ac130c002b04bf000ac12ec002b0d4d000ac0384002b0b97000ac36c4002b0905000ac0c14002b0923000ac133c002b04cb000ac00f4002b003b000ac027c002b011d000ac0674002b0015003cc0efc00f303c3003cc00dc00f30107003cc120c00f303d1003cc33a400f300fb003cc2cdc00f30d19003cc15ec00f30781003cc021c00f30085003cc01f400f30149003cc2c5400f30d71003cc2b1400f30c5b003cc267c00f30b09003cc1e1400f304f5003cc342c00f3005705f440056033a0015808e80056099a0015826880056186e001582958005608660015821d800560d4a00158128800560016001585e9800560e1a001582a48005609860015825f800560976001586a68005601c2001585cb8005605ee001586d880056120a001586d480056060a00158491800560fb20015859580056099e0015826580056002a007981d5801e607520079803e801e600f2008f81818023e0eb2008f80878023e0ef6008f85548023e0c1a008f831c8023e11da008f83108023e0906008f83928023e0292008f804b8023e0d72008f80728023e1ae2008f86a08023e0a4a008f846a8023e0972008f869f8023e097a008f826f8023e0ba2008f854f8023e0cda008f85b082d8a00f304cd003cc132c00f30015003cc01e4011f03a90047c0eac011f011d0047c01cc011f04d10047c30dc011f052b0047c10cc011f043b0047c1a94011f02510047c002c011f0bd30047c1c34011f05490047c130c011f04bf0047c12ec011f0d4d0047c0384011f0b970047c29bc011f0db10047c2414011f050f0047c0c14011f09230047c1f64011f0d190047c04cc011f0d970047c1ae4011f04830047c02fc011f01050047c267c011f0d710047c005c011f0569031240056023a00158005800561a9a0015807080056099a0015826880056186e001582958005608660015821d800560d4a001581288005617a600158386800561b6200158182800560fb20015800a8023e1a32008f80998023e1b2e008f835c8023e0c42008f81e68023a0267018b0099c057c0267011d0099c01cc0267003f0099c1334026704d10099c30dc0267052b0099c10cc0267043b0099c1a94026702510099c002c02670bd30099c1c34026705490099c130c026704bf0099c12ec02670d4d0099c038402670b970099c36c4026709050099c0c14026709230099c2cac02670b3f0099c1a74026702f30099c04fc02670da1039e4023e0016008f868c8023e02be008f808e8023e0122008f82668023e09a2008f861b8023e0a56008f82198023e0876008f83528023e04a2008f85e98023e0e1a008f82a48023e0986008f825f8023e0976008f825b8023e0e22008f83898023e1a9a008f80708023e172e008f817b8023e14de008f838b8023e1b62008f84828023e1b52008f82878023e060a008f84918023e171a008f82678023e0996008f80158023e0212008f83208023e011e01338310804ce020a01338074804ce133e0133854b804ce0962013384c6804ce096a0133825c804ce097a0133805f804ce0266013b86b8804ee09ea013b816a804ee10b2013b8023804ee16ae013b84ae804ee0e82013b8290804ee0f3e04f28099c01cc0267003b0099c005c026705690099c1c541819) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbf835c802fe002e00bf8400802fe19fe04f48047c1c34011f09050047c0b3c011f04cf0047c132c011f0c5b0047c2e4c011f0d9f0047c269c011f06f9035c401f60016007d803c801f61a32007d800a801f61a9a007d8070801f6172e007d8266801f609a2007d861b801f60a56007d8219801f60876007d8352801f604a2007d85e9801f60e1a007d86d8801f6120a007d86d4801f6060a007d8491801f6099e007d8265801f6077a007d8015801f60d7a007d8422801f61242007d8161801f6002e007d803e8023e0232008f80b28023e0326008f83e88023e011e00bf862d802fe133e00bf8074826ba011f070d0047c1524011f04c30047c12fc011f04bb0047c12dc011f052b0047c1334011f) (ReplayFast.packedGroup 2 0x2fe124600bf8266802fe09a200bf861b802fe1b6200bf8295802fe086600bf821d802fe0d4a00bf8128802fe001600bf85e9802fe1a9a00bf85cb802fe002a00bf803c802fe1a3200bf803e802fe023200bf8047802fe096200bf80c9802fe0e1a00bf82a4802fe098600bf825f802fe097600bf825b802fe060a00bf8267802fe108a))))
def a1 : List (Nat × Nat) := [(10,0x1abc38811f06082c00c2011), (60,0x1abc3880c105801fc0c2011), (62,0x1abc3880c105801840ae011), (71,0x1da8d5e5d00e204782300c105081f40e206102b00c004001f), (95,0x35787102c20c105801840a8011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d81d6801f607e6007d84f1801f60aee007d861c801f60e12007d83b1801f6030e007d807c801f602fe007d803c801f60aba007d84e2801f6155e007d8285801f605f6007d8694801f60db6007d803e801fe1a6a007f836f801fe1086007f85c081b8a00fb04cf003ec05fc00fb03f3003ec31bc00fb04cb003ec15dc00fb03ad003ec12fc00fb04c3003ec1db400fb0549003ec133400fb0529003ec1f1c00fb08c106b5401e6031e00798259801e6096e0079825d801e6097e00798261801e60eda007982a4801e6165600798267801e6026200798095801e618ca00798370801e616120079836f801e613a600798294801e600ba0079824c801e607aa0686800ac002c002b052b000ac1334002b0433000ac1344002b043b000ac1a94002b0251000ac0c14002b0c37000ac31bc002b04cf000ac132c002b03bd000ac0efc002b0015003cc369400f304b3003cc12dc00f304bb003cc12fc00f304c3003cc152400f30b5b003cc1c3400f30bd3003cc0eb400f30c3d003cc370c00f30087003cc021400f3007f003cc04c400f3012b003cc319400f30aed003cc2bec00f30777003cc23bc1a69001581e080056174e001581fc8005612be001580058005611ba0015829580056099a001582198005609a20015821d800560d4a0015812880056060a0015861b8005618de0015826580056002a007985e9801e6075a007986e1801e60aee0079803c801f60ec6007d80aa836e200f30c6f003cc14ac00f304cd003cc10cc00f304d1003cc10ec00f306a5003cc094400f30305003cc132c00f303ad003cc370c00f30131003cc30f400f30085003cc241400f300fd003cc0fe400f30c37003cc248c00f3095f003cc2cac00f304cf003cc207400f30527003cc061c00f3018d003cc1fd400f30049003cc12cc00f306e1003cc12dc00f30b09003cc12ec00f306df003cc12fc00f30777003cc31940985004983f38012603da07e2800ac03f4002b03f9000ac257c002b000b000ac2374002b04b1000ac12d4002b04b9000ac1d4c002b052b000ac1334002b0433000ac1344002b043b000ac1a94002b0251000ac0c14002b0c37000ac248c002b0b2b000ac132c002b070d000ac1c5c002b0d13000ac1524002b04c3000ac12fc002b04bb000ac0054009300dd0024c137c00930049003cc2a5c00f30025003cc03ac00f307f5003cc1e0c00f3038d003cc00f400f30187003cc1a0c00f3069d003cc33ac00f3036d003cc0bcc00f3013f003cc158c1a110049825b80126120a00498167801260a560049826680126086600498268801260876004983528012604a2004983ec80126186e0049817b8012617aa0049818080126060a004984918012612be004982678012609960049816680126103a0049829e801260af2004982cd8012605e60049809f8012602a20049803880126012e00498684801260a860d5e800ac1c34002b0549000ac130c002b04bf000ac12ec002b0905000ac257c002b000b000ac1d4c002b08dd000ac14ac002b04cd000ac10cc002b04d1000ac10ec002b06a5000ac0944002b0305000ac30dc002b0923000ac133c002b04cb000ac005400930d150024c20740093053d0024c0bcc0093013f0024c1cf4009300710024c05741b410015839980056023207f48005c14ac001704cd0005c10cc001704d10005c10ec001706a50005c0944001703050005c30dc001709230005c1f6400170db10005c002c002b0bd3000ac3534002b070d000ac2e5c002b00e1000ac01e4002b0d19000ac01f4002b0ce9000ac0054009304830024c187400930d970024c03ac009300490047c316c011f0b9304cf401261b62004983ec80126099a0049826880126186e004982958012608660049821d801260d4a00498128801260016004985e9801260e1a004981828012600f20049868c8012600fa00498674801261a9a0049807080126002a00498241801261b2e0049816f801260c3a004981e380126079200498075801261982004981808012612c2004982a48012609860049825f8012609760049825b801260e26004985cb8012614de0049838b80126120a004986d4801260a1e0049849180126171a0049859580126099e00498265801260092008f80c48023e032a008f80c68023e0322008f834d8023e152e008f84c68023e011e00bf84e1802fe0c0200bf805f8039609e600e58636803961ae200e581d480396072a04fc805fc0f8c017f04b1005fc12d4017f04b9005fc12f4017f070d005fc1524017f04c3005fc12fc017f04bb005fc12dc017f0a6f005fc143c017f00bf0072c15a401cb07250072c13d401cb03ed0072c2e0401cb062f0271402fe05de00bf85ef802fe05ee00bf8268802fe087600bf82b0802fe099a00bf8175802fe025a00bf8329802fe09e200bf843e802fe1aaa00bf820b82c6a011f070d0047c1524011f04c30047c12fc011f04bb0047c0bcc011f013f0047c36840e7900498258801261b62004983ec80126099a0049826880126186e004982958012608660049821d801260d4a00498128801260016004985e9801260e1a004981828012600f20049868c8012600fa00498674801261a9a0049807080126002a00498241801261b2e004982a48012609860049825f8012609760049825b80126172e00498482801261656004982678012609960049837d8012612520049834e801260ec2004983928012605e60049867f80126027e0049804b8012605da0049827a8012609e60049800b801260092008f85e38023e05820ac6800ac002c002b0079000ac3464002b04cd000ac1344002b0c37000ac14ac002b0433000ac10ec002b06a5000ac0944002b0bd3000ac1c34002b007d000ac33a4002b00150047c1524011f04c30047c12fc011f04bb0047c3534011f00e10047c2e5c011f0db10047c2414011f03050047c248c011f0b2b0047c133c011f01190047c0594011f01210047c064c011f06fb0047c24a4011f07250047c023c017f00bf0072c1a7401cb02f30072c04fc1b41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8f82678023e004a008f863d8023e01da008f84ab8023e1b5a008f848481ae200ff04cb003fc133400ff04d1003fc30dc00ff052b003fc10cc00ff043b003fc1a9400ff0251003fc2f4c00ff03ad003fc257c00ff0753003fc0c1400ff0923003fc31bc00ff0d37003fc2d0400ff0d5d003fc03b400ff0d61003fc2a5c00ff04c3025f401f60a56007d8266801f60866007d8268801f60876007d8352801f604a2007d83ec801f6186e007d817b801f617aa007d83ac801f6060a007d8491801f612be007d8691801f618de007d8595801f6099e007d8265801f61aae007d86d2801f60966007d825b801f60976007d825f801f60986007d82a4801f60ed2007d83b5801f60eda007d8386801f617a6) (ReplayFast.packedGroup 2 0x5fc14ac017f04cd005fc10cc017f04d1005fc10ec017f06a5005fc0944017f07d9005fc30dc017f02f7005fc2f54017f0301005fc257c017f08dd005fc248c017f04b3005fc13c4017f07e3005fc0124017f01ed005fc356c017f0d5502794023e07e6008f86378023e0996008f82bb8023e13c6008f81d68023e120a))))
def a2 : List (Nat × Nat) := [(5,0xd5e1c406082c00c2011), (10,0x6af0e2030416007d03881840aa030), (36,0x17481820a10480070030010), (60,0xba61c40be82c00f407903881b00d205b), (62,0x3880c105801f40e206102a00c003c010), (63,0x1dac3880c105801f40e2068030815003e010), (71,0xd5e1c406082000fa07903881900c2054010007c032010), (95,0x2fd07101820b003e81e40e206101800a0030010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf825d802fe096e00bf8074802fe078600bf8265802fe075600bf84af802fe001600bf846e802fe0a5600bf8266802fe086600bf8268802fe087600bf8352802fe04a200bf8182802fe18de00bf80b5802fe12c600bf82b8802fe0c8e00bf82d9802fe074e00bf81d2802fe0e4a00bf8098802fe106a00bf86b8802fe1a9204f0804fc023c013f0549004fc130c013f04bf004fc12ec013f052b004fc1334013f0433004fc1344013f043b004fc1a94013f0251004fc0c14013f0c37004fc31bc013f04cf004fc132c013f0bd3004fc131c013f0cfb004fc1fc4013f0963004fc36f4013f0573004fc04c4013f0155004fc0e94013f063f06b84023e0a56008f82668023e0866008f82688023e0876008f83528023e04a2008f81828023e186e008f82658023e0e1a008f85e98023e19f6008f80768023e02d2008f83da8349200fb0015003ec14ac00fb04cd003ec10cc00fb04d1003ec10ec00fb06a5003ec094400fb0305003ec30dc00fb07d9003ec133c00fb04cb003ec152400fb0711003ec365c00fb06b9003ec130c00fb0965003ec12fc00fb019d003ec12ec00fb007d0047c2f4c011f0a35067d401f612ca007d808e801f600e6007d8267801f6006e007d8265801f6004a007d81d5801f6120a007d84af801f60016007d846e801f60a1e007d8295801f6099a007d8219801f609a2007d821d801f60d4a007d8128801f6060a007d861b801f614de007d8689801f600fa008f80768023e1712008f85198023e14f2008f80988023e0256008f80a98023e0716008f86b88023e0ac60c0c803ec259400fb019d003ec01cc00fb04cf003ec00dc00fb04cb003ec009400fb03ab003ec241400fb0015003ec257c00fb000b003ec237400fb052b003ec133400fb0433003ec134400fb043b003ec1a9400fb0251003ec0c1400fb0c37003ec248c00fb0d19003ec33f400fb057b003ec061400fb0085058a4005612be00158005800560ea6001582578005611ba0015829580056099a001582198005609a20015821d800560d4a0015812880056060a0015861b800561a46001582678005609960015800a801f600fa008f84828023e011e009f83868027e0a92009f82618027e097e009f825d8027e096e009f80728027e004a009f805f8027e11a6009f86748027e12ca009f84ab8027e013e00f380c5803ce074a00f381fb803ce168600f38400803ce0df600f38392803ce05ae00f38179803ce027e00f3835182172017f04cb005fc002c017f0015005fc01f4017f00e5005fc0094017f07d9005fc023c017f070d005fc365c017f095f005fc344c017f0905005fc1334017f04d1005fc30dc017f03c3005fc02fc01e701870079c062c01e708350079c340401e708450079c121401e7038b0079c0dbc01e7037d029f402fe01ca00bf800a802fe001600bf803e802fe011e00bf805f803ce12be00f38689803ce0e1a00f38482803ce0a5600f38266803ce086600f38268803ce087600f38352803ce04a200f383ec803ce186e00f3817b803ce17aa00f385ef803ce1b5200f38182803ce165600f38267803ce099600f38079803e601f200fd818d803f6027e00fd83e8803f6104e00fd81d1803f6074e00fd830c803f6012e0628807cc257c01f3000b007cc237401f304b1007cc12d401f304b9007cc12f401f30549007cc040401f304e3007cc0b3c01f30923007cc1f6401f302c9007cc2aac01f304c3007cc12fc01f304bb007cc14ac01f304cd007cc10cc01f304d1007cc10ec01f306a5007cc094401f30c37007cc2f5401f30bdf007cc2d5c01f30b1d007cc13d401f30847018a403ce078600f38265803ce004a00f381d5803ce0fb200f38386803ce1b2e00f384af803ce001600f383a9803ce095e00f38687803ce1a2600f38537803ce0e2e00f38482803ce0a5600f38266803ce086600f38268803ce087600f38352803ce04a200f38182803ce186e00f385c6803ce165600f38267803ce102a00f3837d803ce023200f3808e803ce024600f383ad803ce106a00f38680803ce108a00f38242803ce0eca00f383a1803ce071600f381b8803ce17e200f381be8148a01cb00150072c002c01cb007d0072c023c01cb00bf0072c1c3401cb05490072c130c01cb04bf0072c12ec01cb04b70072c1f6401cb0d970072c241401cb02cf0072c14ac01cb04cd0072c10cc01cb04d10072c10ec01cb06a50072c094401cb0c370072c0bdc01cb0bd50072c2f7c01cb03010072c257c01cb07530072c12bc01cb08dd0072c0c1401cb09230072c348c01cb04cf0072c132c01cb030d0072c345401cb01ed0072c00c401cb01050072c039401e7002b0079c1af401e70d650079c00fc01e7018b0079c1dbc01e700dd0079c20dc01e7013f0079c1cf401e703210079c1a8c1abd00e5808280396099e00e580188039614de00e5838680396120a00e5859580396099a00e582658039611a600e580bf80396101600e5852a80396137e00e58326803960dee00e584228039601ba00e58068803960f7200e5804180396010e00e58014803960c5600e580798039601ea00e582e48039601ca00f9837d803e6100200f9840f803e60eb600f980aa803e602a206808072c05fc01cb01050072c00c401cb0c7d0072c1a1401cb038102e5402fe0fb200bf8386802fe1b2e00bf8537802fe12be00bf8005802fe0ea600bf8257802fe0a5600bf8266802fe086600bf8268802fe087600bf8352802fe04a200bf8182802fe186e00bf8491802fe18de00bf8595802fe099600bf81f9802fe13c600bf82bb802fe1b3600bf8469802fe19d200bf839e802fe031600bf85a3802fe12ca00bf86b083452011f000b0047c0054011f007d0047c2414011f052b0047c1334011f04330047c1344011f043b0047c1a94011f02510047c0c14011f0c370047c31bc011f04cf0047c132c011f0bd30047c278c011f007f0047c04c4011f012b0047c023c017f00bf0072c12dc01cb04bb0072c12fc01cb04c30072c30e401cb07090072c31f418c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x57803e8015e0986005781e18015e097e0057825d8015e096e0057804f8015e14de005786898015e017e0057868c8015e157e005780b68015e01ca0057816a8015e108e0057827a8015e16aa005782798015e12ba005783be8015e1026005782928015e0d2e0057809e8015e0de6005785168015e00ae07548072c005401cb0d190072c023c01cb05490072c130c01cb04bf0072c12ec01cb04b70072c241401cb095f0072c002c01cb08dd0072c14ac01cb04cd0072c10cc01cb04d10072c10ec01cb06a50072c094401cb03050072c133c01cb04cb0072c31ac01cb0d710072c052401cb00550072c183401cb077f0072c066401cb05630072c0e2c106900bf8537802fe0a9200bf8261802fe097e) (ReplayFast.packedGroup 2 0x15e002a0057817b8015e12be005780058015e11ba005782588015e096a0057825c8015e097a005786d48015e0a1e005782958015e099a005782198015e09a20057821d8015e0d4a005781288015e060a0057861b8015e1a46005783ec8015e1656005782678015e0996005781d58015e011e005782a48015e1b2e))))
def a3 : List (Nat × Nat) := [(10,0x35787101820b003e81c40c2030), (43,0xd5e1c406082c00e206102a00c003e019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f82598023e1b4a008f86378023e060a008f84af8023e11ba008f84828023e0996008f82678023e1246008f803e8023e1b46008f868c8023e021e008f86d48023e1656008f81d58023e004a008f80758023e0fea008f81c68023e1536008f801e8023e0332008f853c8023e01ae008f852f8023e012a008f817a8023e0292008f84268023e0a4a0d06803ec01c400fb006f003ec14f400fb07f500244015e060a005786378015e0996005785e98015e14120cfa8007c0054001f02f70007c002c001f052b0007c1334001f04330007c1344001f043b0007c1a94001f02510007c0c14001f0c370007c348c001f0c6f0007c133c001f04cb0007c003c00af0da5002bc12cc00af04b7002bc12ec00af04bf002bc130c00af0549002bc1db400af08bd002bc1c3400af009f002bc2f4c00af04c7002bc33ec00af09cd002bc1f1c00af0131002bc206c00af0707002bc20e400af0909002bc1d2400af06df002bc06ac00af0605002bc2d4c00af013903714003e002a000f80058003e0a56000f82668003e0866000f82688003e0876000f83528003e04a2000f81828003e186e000f84918003e12be000f83ec8003e099e000f82658003e120a000f802b8003e00fa000f80478003e0a92000f86cb8003e0d72000f82618003e006e000f825f8003e0976000f825b8003e0966000f80248003e01f6000f8007802d617a600b5868c802d61a2600b5859c802d6030a00b58509802d61a5600b583d4802d606f200b581c7802d60a7e00b58014802d60dee00b586b2802d6023a00b5833e802d601ae00b5806e802d601a200b5830f802d607e200b582e5802d601ea062a8007c01f4001f000b0007c0054001f00570007c023c001f06b90007c257c001f09230007c1524001f04c30007c12fc001f04bb0007c12dc001f04b30007c0124001f00fb0007c1f64001f0d970007c2414001f02f70007c2374001f04b10007c12d4001f04b90007c12f4001f0da90007c14ac001f04cd0007c10cc001f04d10007c10ec001f06a50007c0944001f03050007c30dc001f0d230007c31bc001f04cf0007c132c001f000f005ac33ec016b0a6f005ac344c016b00b5005fc1bdc017f0d65005fc00fc017f0073005fc0474017f07a9005fc187c017f03a7005fc0e3c017f0577005fc02fc01cb0b6f0072c35c401cb0b550072c371409e500bf84af802fe001600bf800a802fe0a5600bf8266802fe086600bf8268802fe087600bf8352802fe04a200bf867d802fe1a2600bf8265802fe075a00bf8482802fe1b5200bf8182802fe18de00bf8267802fe0ac600bf83d7802fe0e4a00bf8095802fe0c8e00bf828a802fe010a0d62805ac132c016b03ad005ac1524016b04c3005ac12fc016b04bb005ac12dc016b0905005ac12c4016b04b5005ac12e4016b04bd005ac143c016b0b2b005ac1334016b0083005ac021c016b04a7005ac191c016b0d71005ac13c4016b0569005ac20f4016b0aef005ac1204016b0afd005ac035c016b02d7005ac13cc016b09cf02714003e05fa000f835c8003e01f6000f82a48003e0986000f825f8003e0976000f82678003e006e000f83ec8003e1b2e000f83898003e120a000f817b8003e12be000f80058003e11ba000f82958003e099a000f82198003e09a2000f821d8003e0d4a000f81288003e060a000f861b8003e0996000f81818003e02d2000f851a8003e1672000f80c28003e1426000f850e8003e0ba2000f80ce8003e0d16000f81c98003e0a12000f86958003e1b7a000f84228003e070a000f80148003e001e00b5802a8148a011f09050047c0bdc011f095f0047c1d4c011f08dd0047c14ac011f04cd0047c10cc011f04d10047c10ec011f06a50047c0944011f03050047c30dc011f09230047c348c011f0c6f0047c133c011f04cb0047c1f5c011f070d0047c2f4c011f04c70047c33ec011f03ad0047c05a4011f010f0047c2d34011f06470047c22dc011f008f005ac129c016b009f005ac0124016b08c9005ac00c4016b07b3005ac299c016b0a61005ac130c016b04bf005ac12ec016b0dbd005ac35c4016b0a87005ac1ffc0ac5009f82958027e099a009f82198027e09a2009f821d8027e0d4a009f81288027e0e1a009f867d8027e186e009f85e98027e0966009f83708027e1612009f86d78027e1a5e06de8047c1bdc011f06f90047c2a5c011f07090047c130c097d007d802b801f6120a007d800a801f605ee007d8005801f60a56007d8266801f60866007d8268801f60876007d8352801f604a2007d8182801f6186e007d8491801f612be007d8637801f6099e007d8265801f60056007d8084801f600fa008f83868023e17a6008f867d8023e075a008f80738023e02d6008f869b8023e0ae2008f85a68023e1a4a008f83d58023e025e008f837b8023e090a008f83d38023e034a008f80d48023e0d12008f80248023e06fa008f850d8023e0c42008f81ba8023e0b8e008f86978023e016a0636803ec042400fb04cb003ec00ac00fb0057003ec241400fb0015003ec257c00fb000b003ec237400fb052b003ec133400fb0433003ec134400fb043b003ec1a9400fb0251003ec0c1400fb0c37003ec248c00fb0c6f003ec133c00fb0549003ec130c00fb04bf003ec12ec00fb04b7003ec12cc00fb07e3003ec012400fb0031003ec248400fb011d003ec067400fb064b003ec023c00fb0bd3003ec01f41a31008f808e8023e0a92008f82618023e097e008f825d8023e096e008f80848023e0786008f82588023e096a008f825c8023e0996008f80738023e02d6008f848f8023e12e2008f82d98023e05a6008f806e8023e05de008f80988023e09be008f82788023e036605cc803ec152400fb04c3003ec12fc00fb04bb003ec132c00fb002b003ec241400fb0da9003ec14ac00fb04cd003ec10cc00fb04d1003ec10ec00fb06a5003ec094400fb0305003ec30dc00fb0b2b003ec133c00fb016d003ec142400fb0781003ec025c00fb02f5003ec052400fb084d003ec14941a0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb8d0007c2cac001f04cf0007c132c001f00150007c003c007f0057001fc1c34007f0549001fc130c007f04bf001fc12ec007f04b7001fc12cc007f0da5001fc2414007f007d001fc368c007f0d19001fc043c007f008f001fc3454007f0031001fc14f4007f0391001fc03fc007f003f003dc027400f7011b003dc066c00f70c7f003dc1bdc00f7064b003dc187c00f7077b003dc126400f7007b004fc021c013f03c7004fc060c013f060d004fc13e4013f0725004fc0bd4013f0149004fc0e5c1a0d008f80058023e099a008f82688023e186e008f82958023e0866008f821d8023e0d4a008f81288023e002a008f80078023e00ae008f83868023e0a92008f82618023e097e008f825d8023e096e) (ReplayFast.packedGroup 2 0x158265800560a92001583868005617a6001581d680056060a0015863780056077a001581df8005600ae001586e18005602ae0b728007c257c001f000b0007c1d4c001f08dd0007c14ac001f04cd0007c10cc001f04d10007c10ec001f06a50007c0944001f03050007c30dc001f09230007c31bc001f))))
def a4 : List (Nat × Nat) := [(7,0x1abc3880c105801c40c2030), (10,0x6b10e204041820710308154062020), (43,0x3b587102020c103e01840aa020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8261800fe097e003f825d800fe1246003f8691800fe0aba003f8455800fe0a16003f8321800fe1886003f8043800fe0c6a003f8679800fe090a003f80a7800fe1622003f86b8800fe0c66003f80f6800fe13960b30800ac14ac002b04cd000ac10cc002b04d1000ac10ec002b06a5000ac0944002b0305000ac002c002b050f000ac3164002b000f000ac2e5c002b07d9000ac1ec4002b0905000ac2774002b0ba7000ac13b4002b0c37000ac1c34002b0bd3000ac31bc002b04cb000ac0fcc002b0577000ac1d8c002b0cf1000ac1d64002b03ad000ac2cac002b04cf000ac00c4002b0d59000ac2074002b0d43000ac0054007f0097001fc239c007f0189001fc062c007f0aa3001fc15b4007f0029001fc34dc007f08ab001fc142c007f047b001fc190c007f0c43001fc18d4007f00df001fc05340bdd002983a7800a609860029825f800a6097600298267800a6026200298095800a617d200298484800a609ea00298030800a616260029846b814fa002b09dd000ac2e9c002b050f000ac13b4002b0763000ac0fcc002b07c3000ac20ac002b0719000ac05f4002b0aff000ac22ac002b02eb02884003e0a1e000f80058003e18b2000f83ec8003e13ba000f85d38003e09da000f82668003e09a2000f861b8003e0a56000f82198003e0876000f83528003e04a2000f83868003e17a6000f86378003e060a000f82658003e07e6000f82bb8003e0ec6000f86788003e0e9e000f82618003e097e000f825d8003e096e000f82598003e1246000f84af8003e1a46000f82678003e11ba000f86778003e1b4a000f83d88003e120a000f86b88003e19ea000f83e38003e0262000f86798003e0092000f857f8003e1886000f8018820aa0017050f0005c14ac001704cd0005c10cc001704d10005c10ec001706a50005c0944001703050005c30dc001709230005c257c00170c6f0005c133c001704cb0005c002c001f000f000ac2dc4002b0549000ac1c4c002b0711000ac130c002b0ba7000ac12fc002b04bb000ac12dc002b04b3000ac3694002b0905000ac018c002b00150014c1d6400530bab0014c00fc005307310014c366c005309e30014c23240053018b0014c063c005306b90014c299c005308450014c1be400530b430014c25940053037f0014c00a400cb00490032c14fc00cb038f04ad400560016001580078005616e2001582a48005609860015825f8005609760015825b800560966001586d2800560fb200158031800561b2e00158482800560e2200158389800560a1e00158397800560a560015826680056086600158268800560876001583528005604a20015818280056186e001584918005612be0015863780056099e00158265800561a060015800a8019600f6006580248019600f200658032801f61672007d8533801f6072608c8803dc05a400f703ad003dc009400f700ed003dc286400f707b5003dc0e9c00f7093b003dc026414f10065828780196001e006585b8801960e2200658681801960996006583978019600160065800a8019602d2006582a48019609860065825f8019609760065825b801960966006586d2801960fb200658031801961b2e0065829580196099a006582198019609a20065821d801960d4a0065812880196060a0065861b8019600f2006585098019200f3000b003cc003c00f30b71003cc152400f304c3003cc12fc00f304bb003cc12dc00f304b3003cc369400f304cf003cc00c400f304cb003cc143c00f30711003cc340c00f303ad003cc1cbc00f30015003cc018c00f30905003cc14ac00f304cd003cc10cc00f304d1003cc10ec00f306a5003cc094400f30305003cc30dc00f30c6f003cc1ae400f306ff003cc00ac00f307f1003cc205c00f307bb003cc202400f30091003cc060c00f303f5003cc256416cd0065826780196006200658482801960996006580c2801961672006583d480196124a0065828480196071e006581bc801960052053e8031c003c00c70b710031c1c4400c7000b0031c143c00c7072f0031c14ac00c704cd0031c10cc00c704d10031c10ec00c706a50031c094400c703050031c31bc00c704cb0031c018c00cb0d030032c28240029006380058018e001e006385b88018e0a92006382618018e097e0063825d8018e096e006382598018e1b4a006383888018e0a56006382668018e0866006382688018e0876006383528018e04a2006381828018e186e006384918018e12be006386378018e099e006382658018e0eb2006385d58018e007e006386cd8018e0312006380c38018e0d36006383fa80122007f052b001fc1334007f0433001fc1344007f043b001fc1a94007f0251001fc30dc007f0bd3001fc2584007f080d05524005609a20015821d8005612be0015835280056099a001585b682daa001f095f0007c002c001f08dd0007c14ac001f04cd0007c10cc001f04d10007c10ec001f06a50007c0944001f03050007c30dc001f09230007c133c001f04cb0007c003c002b0b79000ac3414002b0c83000ac35c4002b04bb000ac12fc002b04c3000ac1524002b070d000ac2f4c002b02fd000ac0054007f003f0031c33ec00c700a10031c1c1c00c70d330031c2da400c707bd0031c03b400c708eb0031c066c00c70d310031c2df400c70b390031c07b400c700630032c249418b9003f8266800fe09a2003f861b800fe0a56003f8219800fe0876003f8352800fe04a2003f8682800fe12be003f846e800fe1906003f86b8800fe0976003f825f800fe0986003f800a800fe0a92003f8386800fe17a6003f85bc800fe00ca003f8182800fe18de003f8267800fe0996003f861c800fe13c6003f8384800fe02fe003f801f801e602ae0079803c801ee16ea0da4801fc257c007f08dd001fc35c4007f04bb001fc12fc007f04c3001fc31bc007f04cd001fc1344007f0c37001fc14ac007f0433001fc10ec007f06a5001fc0944007f0549001fc1c34007f0bd3001fc30e4007f0187001fc0c14007f007f001fc27141a69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4c30014c12fc005304bb0014c277400530ba70014c248c00530b2b0014c133c005300970014c0254005308e70014c061c0053018b0014c15b40053003f0014c04c40053012b0014c35c4005309090014c267c005309a70014c0164005307850014400fe0a1e003f8005800fe18b2003f8266800fe09a2003f861b800fe0a56003f8219800fe0876003f8352800fe04a2003f83ec800fe09da003f8386800fe17a6003f81f9800fe1656003f8637800fe060a003f8265800fe0aee003f84ee800fe174e003f8267800fe012e003f8473800fe031e003f80c5800fe030e003f804a800fe002a003f8007800fe172e003f83d8800fe120a003f8167800fe0ec6003f8678800fe0eb2003f81d6800fe0e9e) (ReplayFast.packedGroup 2 0x5300150014c14ac005304cd0014c10cc005304d10014c10ec005306a50014c0944005303050014c002c0053050f0014c31640053000f0014c2e5c005307d90014c1ec4005309050014c0b3c00530c370014c13b40053070d0014c2f4c00530c6f0014c132c005303f30014c15dc005303ad0014c1d3c0053))))
def a5 : List (Nat × Nat) := [(5,0x6af0e20304160061), (7,0xd5e1c406082c00fa010), (10,0x1abc3880c105801f403e01d), (20,0x1abc3880c105801f405601f), (61,0x17805d82000fe079030817807c03b01b808003e019)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a7000fc007c00430c830010c1ec400430a0b0010c0174004306b50010c1ddc00430d570010c369400430d9d0010c0e24004305750010c0df4004300830010c36ac004307850010c26340a7d001f82958007e099a001f82198007e09a2001f821d8007e0d4a001f81288007e060a001f82678007e0fb2001f80058007e13ba001f85d38007e0a1e001f82768007e0e1a001f80078007e19f6001f862c8007e186e001f85e98007e18de001f82658007e075a001f80b48007e0c8e001f83a48007e0142001f800a8007e024e001f84848007e0f82001f80d38007e0332001f80c18007e0262001f82638007e0e9e001f82618007e097e001f825d8007e1b52001f84918007e12be001f85958007e1a7e001f86b88007e00b2001f809c8007e19ee001f867c8007e0d1a001f847e8007e1ab2001f81ea8007e0746001f84ce8007e133e001f84f98200a002b04cd000ac1344002b0c37000ac14ac002b0433000ac10ec002b06a5000ac0944002b050f000ac1f64002b000b000ac13b4002b070d000ac2f4c002b0c59000ac31bc002b04cb000ac0eb4002b0305000ac003c002b0cfb000ac05a4002b0647000ac131c002b074f000ac130c002b04bf000ac12ec002b0923000ac257c002b0d23000ac133c002b0d37000ac1e6c002b03c7000ac0054003f001f0010c237400430b970010c0084005309550014c273400530d3f0014c35640053099d0014c267c005307f90014c0094005309f30014c2d340d41002182878008600160021862c8008612be0021800f8008611ba002185cb80086002a0021829580086099a002182198008609a20021821d800860d4a0021812880086060a002183ec8008609da0021838680086001e0021867d80086186e002185e98008618de00218265800860f36002181d28008613ba002185d380086075a002180b4800860c8e002183a480086099e0021805080086098e002183a78008609860021825f800860976002186d480086124600218691800860f82002183cf80086033a002180d5800861a7e0021830180086094e002183e480086000200218010800a61336002985838267a003f0015000fc14ac003f04cd000fc10cc003f04d1000fc10ec003f06a5000fc0944003f0305000fc143c003f07d9000fc002c003f04ed000fc1c34003f000f000fc33ec003f0c37000fc2f4c003f0c6f000fc132c003f079b000fc0e94003f0c59000fc0eb4003f0169000fc191c003f04c7000fc1d3c003f04c3000fc12fc003f04bb000fc2774003f0da9000fc348c003f04cf000fc36f4003f0d71000fc3414003f09cd000fc1e7c12110015829580056099a001582198005609a20015821d800560d4a0015812880056060a00158287800560fb2001580058005609da0015838680056001e0015867d80056186e001585e98005618de00158265800560f36001581d2800561a6e0015862c80056075a001580b4800560c8e00158263800560e9e0015826180056097e0015825d80056096e00158259800561b520015849180056099e00158641800560f62001586ab800561b3a001584ce8005613e6001586de80056030a001583cf80056104609548007c1f64001f000b0007c1d3c001f04c30007c12fc001f04bb0007c12dc001f04b30007c132c001f04cd0007c1344001f0c370007c14ac001f04330007c10ec001f06a50007c0944001f050f0007c13b4001f070d0007c2f4c001f03ad0007c3164001f02f70007c2774001f0ba70007c0c14001f09230007c348c001f0c6f0007c2cac001f04cf0007c2f54001f03f30007c33c4001f05770007c1d8c001f000f000ac2e5c002b0015000fc355c003f0d9d000fc2674003f001f0014c34dc0053055d0014c1814005309f30014c021c005300850014c05fc005308e70014c061c00530a370014c35c4005304f10014c050c1a59001f84918007e002a001f86ab8007e133a001f82878007e0016001f862c8007e001e001f85cb8007e099a001f82688007e186e001f82958007e0866001f821d8007e0d4a001f81288007e0fb2001f82768007e0e1a001f85e98007e18de001f81828007e0996001f81f98007e0aee001f84ee8007e19e2001f83a78007e0986001f825f8007e0976001f85d38007e099e001f80988007e0256001f86dd8007e1ae2001f84848007e1256001f84e98007e18ce001f800f81f3a002b050f000ac002c002b0c59000ac003c002b0b97000ac1f64002b09dd000ac2e9c002b04ed000ac1334002b04d1000ac30dc002b052b000ac10cc002b043b000ac1a94002b0251000ac1c34002b0bd3000ac31bc002b0305000ac132c002b03f3000ac15dc002b0763000ac1d3c002b04c3000ac12fc002b04bb000ac248c002b0b2b000ac133c002b0905000ac1ec4002b00150014c00a4006f003f001bc239c006f082b001bc061c006f00370030c018400c701310031c35c400c7099f0031c21e400c7079d038c40186099e00618014801860a560061826680186086600618268801860876006183528018604a20061818280186120a0061861b801860a1e006183ec80186001600618276801860e1a006185e98018607e60061862c8018613ba006185d38018618de00618265801860aee006183b180186007e006184158018600660061801b8018607120061800a80186001e006185cb801860f62006181d6801860e9e0061826180186097e0061825d801860fae00618491801861a460061869b801860aba006184f980186010a0061854b80186133e006184c6801861ae2006183a6816d2007f0015001fc14ac007f04cd001fc10cc007f04d1001fc10ec007f06a5001fc0944007f0305001fc002c007f050f001fc3164007f000f001fc2e5c007f07d9001fc1ec4007f0c37001fc13b4007f070d001fc2f4c007f0c6f001fc132c007f03f3001fc15dc007f074f001fc130c007f04bf001fc12ec007f09dd001fc248c007f0d23001fc133c007f017f001fc05f4007f0aff001fc33cc007f012b001fc35c4007f0d37001fc27cc133d) (ReplayFast.packedGroup 3 0xf84658003e095e000f82678003e00ba000f85cb8003e13a6000f85958003e09a2000f82668003e0996000f840d8003e188a000f841f8003e17d2000f80d08003e0346000f81c48003e0d22000f83d78003e131a071a8005c14ac001704cd0005c10cc001704d10005c10ec001706a50005c0944001703050005c30dc001709230005c1f6400170c6f0005c2cac001704cf0005c132c0017050f0005c002c001f074f0007c2774001f04ed0007c3164001f04c30007c2e9c001f07d70007c1c34001f04bf0007c2f4c001f04bb0007c0eb4001f04b70007c12cc001f000f000ac33ec002b00a1000ac05a4002b0647000ac1d24002b0015000fc049c003f0909000fc1f04003f0199000fc068c003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f825c8007e096a001f82588007e11ba001f85cb8007e0f62001f84918007e133e001f80708007e153a001f80768007e059e001f82658007e134e001f800b8007e13a6001f861b8007e00de001f80398007e10f2001f8686826ba002b000b000ac1304002b04bd000ac12e4002b04b5000ac12c4002b0923000ac355c1339000f82588003e07ba) (ReplayFast.packedGroup 1 0x1f82958007e099a001f82198007e09a2001f821d8007e0d4a001f81288007e060a001f800a8007e0fb2001f84af8007e0016001f82608007e097a))))
def a6 : List (Nat × Nat) := [(5,0x35787101820b0), (7,0xbf01c406082000fe07903881ac05e011), (10,0xe2030416001e), (15,0xe204bc1820b003c81c405e01c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa10022c2934008b06f90022c00fc008b06d70022c285c008b0b530022c3134008b028d02e8400fe1196003f8257800fe0002003f8164800fe120a003f8167800fe1656003f8267800fe0996003f8638800fe072a003f834a800fe1026003f8169800fe0a7e003f829c800fe131a003f816b800fe0712003f845b800fe11fa003f824c800fe021e003f85cc814720053095f0014c002c005304c10014c12f4005304b90014c12d4005304b10014c23740053001f0014c350400530cdf0014c132c005303ad0014c0054005309050014c0b3c0053052b0014c1334005304330014c13440053043b0014c1a94005302510014c0c1400530c370014c248c00530d230014c1f6400530c6f0014c133c00530029001fc267c007f09a7001fc0b24007f0d4b001fc0004007f0c59001fc3514007f0739001fc1a54007f0b45001fc31c4007f08cb001fc0114007f04af001fc2634007f053f001fc3124007f00690620400a612be00298005800a609820029825e800a609720029825a800a609620029846e800a6003e002986a0800a619be00298365800a60996002981d6800a605fa0029800a800a6120a00298295800a6099a00298219800a609a20029821d800a60d4a00298128800a6060a0029861b800a61a46002983ec800a618de00298595800a6099e00298018800a61ab2002986a2800a60dae0029817b800a6167600298098800a6094e002985a8800a616a600298465800a605e6002982e8800a6095e002985c0800a60db20029806d800a6001a0029823d800a602ba002980af800a6154600298664800a60bfe002984c6815fa003f0015000fc257c003f000b000fc1304003f04bd000fc12e4003f04b5000fc12c4003f08dd000fc14ac003f04cd000fc10cc003f04d1000fc10ec003f06a5000fc0944003f0305000fc30dc003f07d9000fc00dc003f001f0014c356400530be90014c1b5c00530029001fc1ec4007f0ce3001fc354c007f0ce1069d400a6099600298005800a609820029825e800a609720029825a800a612be00298258800a611ba0029800f800a61ab2002985f4800a6008200298266800a61a4600298295800a6086600298268800a6087600298352800a604a200298182800a618de0029801b800a60f8e002984e6800a60dae0029800a800a6002e002984e9800a6075a0029861b800a6165600298267800a600420029801d800a600e6002980c5800a6033a00298502800a6167a002984fe800a60a9a002983df800a60db200298465800a605ae0029804b800a60e9600298257800a618a200298585800a605a20029867d800a61062002983ed82632004304cb0010c0104004304cf0010c00c4004300370010c005c004309d30010c12d4004304b10010c1ecc00430bed0010c001c0043005b0010c1efc00430ac70010c01c40043011304424007e12be001f80058007e0982001f825e8007e0972001f825a8007e0962001f846e8007e002a001f800b8007e13a6001f81678007e099a001f82688007e186e001f84918007e0996001f84cf8007e134e001f800f80086004200298037800a600e60029843c800a60de200298014800fe01da003f8686826ba005300150014c1334005304d10014c30dc005304cb0014c21e400530b710014c257c0053000b0014c1304005304bd0014c12e4005304b50014c12c4005308dd0014c14ac005304330014c10ec005306a50014c0944005303050014c1f6400530c6f0014c13b400530d210014c1bb40053079d05a540086003e002185b88008600160021826080086097a0021825c80086096a002182588008612460021800a80086059e0021826580086134e002184cf8008612be0021846e80086006e0021800b8008613a6002181d680086099a0021826880086186e00218219800861a46002183ec80086099e0021859e8008611960021825780086004200298276800a6168a002984c6800a60052003f801e800fe0076003f8034800fe0f0a003f801f801660d86005983df801660daa005985f48016605a6005984368016610220059816880166057a0596801fc00dc007f04cb001fc31cc007f053f001fc2be417d100298258800a613a60029801b800a6167a00298465800a6095e002985a2800a6131a0029800b800a613ea00298525800a618e60029841082fa20043001f0010c248c0043000b0010c1304004304bd0010c12e4004304b50010c12c40043099f0010c257c004308dd0010c00dc004300150010c005c004309d30010c132c004303ad0010c0b3c0043052b0010c1334004304330010c13440043043b0010c1a94004302510010c0c1400430c370010c31bc004304cf0010c03b4004300210014c36b40053003d0014c019c005309f50014c1bc400530a5d0014c1abc005301090014c043c005300950014c2eac00510037803b82de2005309d30014c3184005300170014c132c005303ad0014c31bc00530b2b0014c292c0053054d0014c15d400530c3d0014c2fa400530691039a400861246002180058008609820021825e8008609720021825a800860962002184cf8008601da0021800a80086059e0021826580086134e002184af8008611ba0021800b8008613a60021816c800860a560021826680086086600218268800860876002183528008604a20021818280086186e0021863780086099e002184e280086105e0021835d8008605de0021815e8008617d2002186568008600ee086e800fc002c003f04c1000fc12f4003f04b9000fc12d4003f04b1000fc248c003f0015000fc0b3c003f04cb000fc269c003f099f000fc257c003f08dd000fc005c003f09d3000fc0eb4003f052b000fc1334003f0433000fc1344003f043b000fc1a94003f0251000fc0c14003f0c37000fc348c003f07d9000fc31bc003f0b2b000fc133c003f0b97000fc352c003f07b1000fc2fa4003f00ed000fc0154003f087b000fc007c00430b3d0010c15d4004305fd0010c232c004300850010c12bc00430a190010c2bdc004303a70010c00f41005) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5986ac801660dae005980ff8016616a600598626801660ba2005985c0801660db20059806c801660206005986b7801661512005980868016600720059836980166140a0059814680166058605408022c00a4008b04cd0022c348c008b052b0022c10cc008b04d10022c10ec008b06a50022c0944008b03050022c31bc008b000b0022c1304008b04bd0022c12e4008b001f0022c3504008b04cb0022c257c008b04b50022c12c4008b08dd0022c337c008b07c70022c2734008b06cb0022c0eb4008b02fd0022c0054008b09050022c0b3c008b0c370022c248c008b07d90022c133c008b099f0022c269c008b00010022c1ce4008b0ae10022c20bc008b06d30022c00f4008b00670022c026c008b) (ReplayFast.packedGroup 2 0x1f800a8007e12be001f80058007e0982001f825e8007e0972001f825a8007e0962001f846e8007e0a56001f82668007e0866001f82688007e0876001f83528007e04a2001f81828007e186e001f83ec8007e099e001f817e8007e003e002986a0800a60d960029866f800a6005200458022801660062))))
def a7 : List (Nat × Nat) := [(15,0xe20304160079), (16,0x31a071023c0c1056818405e029010007c03a011), (27,0x1c406080c405e011), (31,0x2e8071027412c094047819e0be05802bc0f806603201840b403001680a404402000f806402200a)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298295800a608660029821d800a60d4a00298128800a6003e002985e9800a6120a00298691800a6171a00298267800a6007a0029801d800a600e600298048800a6148a0029859e800a613fa002983d6800a60f7e002982fe800a613a200298465800a605ae00298257800a60026002984c6800a6070e002985a2800a60a3e002986a7800a6158207da8009c132c002700410009c0ea4002704d10009c2cb4002708310009c0b04002702d1043340036120a000d801d8003600e6000d838780036167a000d8517800361196000d825782632000f04cd0003c1344000f0c370003c14ac000f04330003c10ec000f06a50003c0944000f001f0003c2f4c000f070d0003c0054000f095f0003c002c000f04c10003c12f4000f04b90003c12d4000f04b10003c2374000f03050003c248c000f07d90003c133c000f0d410003c1b2c000f0cdf0003c00a4000f04ed0003c2d14000f0d510003c2e94000f0aa70003c232c000f04af0003c2634000f003f0003c3514000f06d70003c2d44000f0b530003c0bcc000f00130003c267c000f08d50003c00c4000f0b950003c15fc000f000d0003c2fac000f00070015c00ac007306d3001cc035400730033001cc05640bed002b8386800ae09da002b85a2800ae0982002b825e800ae0972002b825a800ae0962002b86a8800ae174a002b8553800ae1196002b8257800ae131a002b8265800ae0afe002b8267800ae14d2002b8173800ae120a002b8583800ae005600398506800e605e600398268800e603fe0039817b800e60ac200398266800e60a72003982c0800e603f20039810b800e6175200398256800e60db2003983c3800e601b60039817c800e608b6003982fb800e616ca0039858f800e60072004580cb801161a3e035e8006c0bcc001b04d10006c07fc001b04c10006c12f4001b04b90006c12d4001b04cd0006c00ec001b015f0006c00cc001b06d30006c1604001b0ba90006c1b64001b000d0022c036c19d90033806a800ce0c8600338300800ce025a07928009c002c002704c10009c12f4002704b90009c1b2c002704b50009c00fc002706d70009c2d44002702f30009c1344002701ff0009c1f64002700290009c257c002704b10009c237400270d450009c350400270cdf0009c132c002703a90009c00540027052b0009c1334002704330009c10ec002706a50009c0944002703050009c30dc002700250009c004c006709f90019c1e14006702d30019c056c00670b4f0019c14e4006702f50019c1b4c006700d503004004e099a001382678004e0a56001382688004e186e001380058004e12be001382608004e097a0013825c8004e096a001382588004e11ba0013800a8004e120a001383658004e1a820013866f8004e08660013821d8004e0d4a001381288004e003e001385e98004e0e1a001383ec8004e0052001382768004e168a001386a88004e174a001385538004e1196001382578004e131a0013801f8004e1a8a0013836b8004e03fe001382658004e004a001380008004e059e001384918004e0592001385558004e170600138009800ce09c20033829f800ce0fee00338168831d2002703650009c0d8c002700130019c00cc008b04ad0022c2a14008b01f90022c0354008b05390369400fe099a003f8268800fe186e003f8295800fe0866003f821d800fe0d4a003f8128800fe003e003f85e9800fe0e1a003f83ec800fe0052003f8276800fe168a003f8005800fe0982003f825e800fe0972003f825a800fe0962003f86a8800fe174a003f8553800fe1196003f8257800fe131a003f84af800fe11ba003f86a0800fe19be003f8365800fe002a003f8482800fe059e003f8491800fe1a46003f8265800fe1ab2003f84cf800fe134e003f8164800fe0002003f863b800fe18e2003f8526801620053095f0014c002c005304c10014c12f4005304b90014c12d4005304b10014c237400530d410014c337c005304cb0014c0ea4005306cb0014c1334005304d10014c30dc0053052b0014c10cc0053043b0014c1a94005302510014c007c00530bd30014c0054005309050014c0b3c005303050014c248c00530d230014c2cac005304cf0014c00a4007f099f001fc269c007f02c9001fc0004007f0739001fc2b84007f06d3001fc0114007f06d7001fc31c4007f0395001fc1a54007f0617001fc204c007f02d3001fc011c007f0539001fc0b5c007f0059001fc00f4007f0067001fc026c007f0187001fc2934007f06f9001fc23f4007f053f001fc0f7c007f003f002dc2094189d0059866f801660996005981ca801661026005981d48016600020059839c8016611960059825780166099e0059839680166131a0059829f80166155a0059803483102008b000b0022c0054008b09050022c257c008b04c10022c12f4008b04b90022c12d4008b04b10022c2374008b09230022c00a4008b099f0022c132c008b0d410022c337c008b00010022c2b84008b06d30022c2334008b06cb0022c14ac008b04d10022c1334008b0b830022c285c008b0b530022c3134008b0a8b0022c0a34008b041b05c3400a612be00298005800a609820029825e800a609720029825a800a609620029846e800a61a820029866f800a60d960029800f800a6002a00298482800a6059e00298295800a6099a00298219800a609a20029821d800a60d4a00298128800a6060a0029861b800a6124600298691800a60fb200298267800a6059a00298018800a61ab2002982cd800a60dae00298164800a616a200298626800a600520045836980116160a004580868011601a60045865280116093a0045836c8011605c60b588014c0bcc005304d10014c07fc005304cf0014c00c4005304cb0014c0ea4005304cd0014c14e4005305810014c0b4c00530ba90014c1e94005306d90014c0364005301030014c35bc0053000d0014c2a24005301090014c00e4005300c10014c046c00530c550014c183c0053061d0014c1514005303c50014c21540053062b0014c03c40771) (ReplayFast.packedGroup 4 0x63018d0018c01bc006304d10018c133c0063095f0018c002c006304c10018c12f4006304b90018c12d4006304b10018c2374006304cb0018c0054006309050018c248c006300290018c2fa400630d590018c267c006300070018c005c006306af0018c0264006306f10018c27d4006303ab0018c0b3c006309a70018c00dc0063001f0018c14ac006304cd0018c10cc0063043b0018c1a94006302510018c0c1400630c370018c2cac00630d4f0018c31cc006306ed0018c229c006307d505a5400a612be00298005800a609820029825e800a609720029825a800a609620029846e800a6000e0029801b800a605b200298266800a609a20029861b800a60a5600298219800a6087600298352800a604a20029800f800a617a60029800a800a6060a00298491800a61a46002983ec800a6099e00298265800a605aa002981d4800a60082002983d2800a6005200318015800c600e200318037800c6034600318049800c6148a003184cf800c613a200318018800e600420039828c800e60f6200398671800e61a760039868f83382005700170015c241400570b3d0015c17f4005708cb0015c12bc188d00298003800a6099600298020800a607520029816a800a6002a002984af800a6001600298260800a6097a0029825c800a6096a00298258800a611ba0029800b800a6006e0029816c800a6099a00298268800a6186e))
def a8 : List (Nat × Nat) := [(3,0xe2030416002e), (6,0x5d00e204a023e05002780c005e029010007c024011), (9,0xaa81c409704a02200b005682a806002f014808002200a), (20,0xe20304160029), (21,0x174038812e08f00c005e026010007c022004), (24,0x71025e11e06082c00e0056), (25,0x1d002e00e004001c40d806002780c0052011), (44,0x5d00e204a02300c105080b405202000c8058022004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cd0008c12e4002302e70008c0c1c0023039f0008c0e6c002300170008c22ec002300230008c00d4002300510008c013c002300530008c17d4002305f90008c331400230c630008c02ec0023001103a2400d61862003581cd800d6014600358173800d6076600358595800d6136a0035825d800d609ee0035800f800d60002003581cf800d6002e0035845d800d6004600358013800d6070e003581da800d6096200358466800d60dae00358366800d6076200358277800d6014a0035825c800d6060e003581ce800d60c2a0035830b800d60e7200358021800d607c200358465800d6095e003584c6800d6011a0035829f800d6006a008f83038023e007a008f801d8023e00e6008f82fa8023e0c92008f82fc8023e198a008f81e28023e0022008f81bc8023e06f6008f83a28023e0776008f84ba8023e0a92008f83b68023e0eea008f83848023e01c6008f843b8023e0a52008f81f58023e0cfa008f808a818c2011b02ef0046c0ecc011b0b2b0046c26d4011b04bb0046c13dc011b001f0046c0004011b03b50046c12c4011b08cd0046c1b5c011b06cd0046c0ec4011b04ef0046c0294011b03b70046c30c4011b04b90046c0c24011b03070046c0e7c011b039b0046c0b6c011b090f0046c2254011b00ab0046c360c011b05490046c00bc011b070d0046c17d4011b04c70046c0b8c011b09fb0046c198c011b03550046c0d44011b01310046c03b4011b02550046c2454011b074f0046c2ec400b900358177800d6000200358052800d6076e00358618800d6097a00358260800d6165600358183800d6073e003581cd800d605b60035801a8023606ee008d856480236198a008d838680236005e008d8263802360bea008d84fd8023605c6008d81e2802360cc6008d83848023609b6008d8434802361146008d80988023613e6008d802d8245200a700170029c014c011b004f0046c181c011b0cc50046c360c011b0377029f4021e073a008781cd8021e0c2a0087803a817f2010b0b2b0042c1364010b00a50042c333c010b03b10042c0b6c010b04330042c15ac010b022f0042c1074010b007f0042c111c010b0449010d4020e0972008383678020e0d9a008382198020e045e0083820e8020e00fe008382238020e0892021a803fc2e7400ff09ab003fc075c1aed006784678019e002e006786188019e00ce007f8034801fe151a007f8420801fe0596007f8036801fe058e0a56803ec13dc00fb0433003ec08bc00fb041d010e401e609620079827a801e618a60adc803bc11240ca900718595801c609b200718052801c6014600718296801c60736007181cc801c609620071800f801c6119e0071846a801c61596007185188023200d300170034c2a3400d3007304ec4019e119e006785658019e002e08408032c2cac00cb09b50032c0b6c00cb0a710032c230c00cb0ad90032c10c400cb08ad02ef4018e17ba006382208018e08620063861582e7200c304330030c08bc0f21005d815a801760612005d813f80176122e005d80f8801761956005d802d80176087a005d82a380176080205d6802dc09fc00b701f1002dc0ad400b7026d002dc302c00b70bb9002dc09cc00b70bdd002dc2e7400b70431037a40156096e005580038015606120055817a80156008a0055827a801560462005584d2801560d8e0055821a801560f220055815a80156056e03468022c12f4008b04c10022c309c008b08f10022c2eec008b0c85026340106075e00a8801fc1354007f00c3026c400e607c2003982b7800e6026a03ba801bc1b54006f06d7001bc10d412150031825c800c6137a0031825a800c6121606d68014c15240053070d0014c1db4005308750014c23940053096902644007e0daa001f857381b5a000f04cb0003c1334000f04cf0003c1344000f0b2b0003c1a94000f07d90003c257c000f09230003c14ac000f04330003c10ec000f0c370003c0944000f03050003c002c000f04c10003c12f4000f04b90003c12d4000f04b10003c2374000f00150003c0b3c000f09050003c007c000f0bd30003c001c005300370014c005c005300290018c1b5400630be90018c015400630d590018c267c006309a70018c0eac0063087b0018c00c40073003b001cc01a400730073001cc024400730b3d001cc17f400730767001cc232c007302d3001cc12bc00730039001fc353c007f0b45001fc2634007f0c73001fc2044007f07a3001fc0af4007f02d102cb400e6099e0039802a800e6120a00398265800e60aea0039859e800e6002e003983d8800e601c2003983e2800e60a2a003983d7800e618d20039862781d1a006300070018c133c0063000b0018c1304006304bd0018c12e4006304b50018c00a400630be90018c0154006304cd0018c134400630c370018c2cac006304cb0018c248c006304b10018c257c006308dd0018c35640063099f0018c0eac006300370018c0054006302cf0018c269c0063087b0018c005c006309050018c00c400730b3d001cc15d4007308cb001cc12bc15ed0031800a800c612be00318005800c609820031825e800c609720031825a800c609620031846e800c6124600318014800c617d2003186ac800c6133e003184fa800c6059e00318267800c6000e0031800b800c609960031852e800c6006e0031800f800c60a5600318266800c6086600318268800c6087600318352800c604a200318182800c6186e003183ec800c603460031801c800c61a9e00318018800fe18e6003f8084800fe0d82003f8688823420073006d001cc01bc00730007001cc248c0073000b001cc1304007304bd001cc12e4007304b5001cc12c40073095f001cc237400730029001cc2fa400730d59001cc267c00730015001cc1bc4007309f5001cc133c00730055001cc1334007304d1001cc30dc00730b2b001cc132c007303ab001cc00dc007302cf001cc269c0073087b001cc005c0073052b001cc10cc0073043b001cc1a9400730251001cc0c14007307d9001cc1ec400730d9f001cc34341a15) (ReplayFast.packedGroup 3 0x4b30049c1f5c012708c90049c0c2401270ae70049c2fbc012708dd0049c1f940127031d0049c0c2c012703130049c12c401270b030049c299c012701310049c13d4012709010049c158c012701630479402460a1e0091827680246026e009183a4802461ada0091854c8024602ce009180c081c62011f00d30047c1d3c1131008d825e802360982008d83a7802360da2008d82618023610d2008d844c8023609d2008d82758023609be008d812c8176a008704b90021c1b3c008706cd0021c10cc0087022f0021c1074043500358311800d601660035827f800d607b603ba8008c0ecc00230b2b0008c26d4002304bb0008c13dc0023001f0008c0004002304b10008c0294002300a30008c30c40023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9381d88024e197a009386478024e073a009381cd8024e0926009382c18024e01260095836b8025613320095818c80256065e0095825a802561936009584c78025603de0095825c80256067a0095831e802560ac600958363802561842009580988307a012705830049c124c0127054b0049c1d240127090f0049c26d4012704bb0049c12dc0127) (ReplayFast.packedGroup 1 0x9385958024e0a96009383a48024e121e009383a78024e09aa009384da8024e09760093825b8024e0766009382698024e0146))))
def a9 : List (Nat × Nat) := [(3,0x7101820b0), (8,0x1be0c105b010407a036017807c032011), (15,0x5f80608104058028), (20,0xd621c507c81bc0c802f), (24,0x65c09b03041740b805b02b814c08801f00e0058016), (26,0x15009804802280b0038012006802800c004), (27,0xbf00c10530220058028), (28,0x7803801a40cc054026012008a004), (31,0xe281bc0a2040), (32,0xa0020008203e01e00c0040019), (33,0xcb80f60608258074036), (34,0x32e87141c20d4067030417607c037819009e02f), (41,0x2aa04a40bc04501f00c005e02000f8044010006), (42,0xcba6362fc83841a80ce06082ec16009d03e01c00de06402780e8058028), (45,0x38a0fd07883841a80c906082f017609d), (46,0x38a0fd07883841a80ce06082f017609d), (48,0x4001c20c105d82dc16009d), (49,0x8003f41be0d906a02f014009d), (50,0x8003f81fa0df06e03041740a004f027408203d), (51,0x5d0060827813a06e02f010407c03701800bc04c011), (52,0x1b80bc04101f00dc05e026010007c034011), (56,0xbf00ce06082d813c09801e80dc04c011), (59,0xdf05b0278130097), (60,0xc6c5d107203041760ad04700e805c02c), (62,0x18d8bf20c105d829812c036), (63,0xdf06b03501820bc05d82dc13a03a), (65,0x32e037c1a80c105e0274074036), (66,0x37c19c0c105d82dc13a03d), (67,0x3e01e80c005e02a014809801c008), (70,0x65d0e283d81c00de06c02580c005602a0144090011), (71,0xcba1c5070014409e011), (72,0x3ab1abc1c008003f81e40e206b03201800bc054028013407c030), (73,0x75638183801a80d0067832413c09d03f81e40e2060027013407a010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc185ff80306010a00c185d08030609b600c183a780306099200c1805c8030601b200c180698030606a600c1819d8030600020b24805cc03b4017301e3005cc0b9c017301e7005cc0b0c017300a7005cc0294017300a3005cc30c40173039f005cc0e6c017302db005cc25dc0173088d005cc2b7c01730001005cc10a401730423005cc0bec01730169005cc02840f1d00b78595802de09ae00b78296802de09b200b7825a802de003e00b78000802de076a00b78258802de119a00b7836b802de059200b78161802de014a00b78667802de076200b78618802de060e00b78672802de073e00b781ce802de073600b7805b802e60ea200b98365802e6018200b98017802e6009e00b98066802e60be200b98396802e60bea00b9830a802e60e7200b9830b802e6058e00b981b9802e605c600b981e2802e6079e00b98169802e6119600b98324802e607ce00b98257802e6131a00b98061802e60d9e00b9825e802e6112a00b9847a802e6111e00b9844c802e60e8a00b98535802e6098200b9829f802e6132e00b98262802e6017a00b98467802e6159600b98366802e60cce00b9844f802e611f200b9805c8031e091600c780648031e05ce00c780598031e022200c783738031e053600c7848182f3a018702c70061c12d4018704b10061c2e0c018709970061c2b2c018706cd0061c10740d3d00c181da80306096200c1846680306058600c1805380306014a00c1805180306076200c1861880306165600c181848030605b600c182fc803060e0200c1806a80306113200c1845480306058200c1836780306192600c1828780306156200c184e380306170600c18118803060e5e00c1821080306132e00c1851f80306045a00c1855d80306119e00c1817a80306176a00c185db80306059600c1817f803060fd200c1847480306033a064e805bc2cac016f04d7005bc14b4016f04d9005bc12d4016f001f005bc0004016f06d7005bc2b9c016f03b5005bc12c4016f08cd005bc0b14016f02c3005bc0294016f00a3005bc0ec4016f0c31005bc0b6c016f02d9005bc30d4016f01e7005bc01ac016f0bf5005bc25cc016f02c1005bc2264016f06cf005bc08cc016f01d3005bc02fc016f05d5005bc0214016f0423005bc214c016f022d005bc0b5c010d006b8595801ae09ae006b826c801ae076a006b825a801ae0962006b8466801ae03ce006b8167801ae0a5a006b800f801ae0002006b8052801ae0146006b81d8801ae1862006b8183801ae073e006b81ce801ae0736006b8017801ae009e006b8036801ae019a006b82f8801ae0e5a006b82fa801ae126e006b830a801ae0e72006b830b801ae12da006b8163801ae06e6006b81e7801ae0d9a006b8334801ae05a6006b8465801ae0c92006b8219801ae046e006b810e801ae016e006b8257801ae083a006b8245801ae131a006b8367801ae112a006b844c801ae0e8a006b8381801ae0e6e006b805e801ae0192006b8063801ae05ce006b80358030608ee00c18165819fa017f0309005fc08cc017f01d3005fc17b4017f0c0702cc402ee165600bb826c802ee014a00bb8667802ee076a00bb8466802ee076200bb8672802ee05b600bb805a802ee119e00bb8355802ee03a600a8805ac12f4016b0309005ac0c1c016b00b3005ac1524016b070d005ac131c016b04c9005ac043c016b0111005ac1dc4016b074f005ac02b4016b02b5005ac2f2c0d8900b3825e802ce098200b38274802ce11060d928058c0c24016303070058c2254016300b10059c02bc016705490059c2624016704c90386402ae09ee00ab8219802ae083a0b348054c07bc015309910054c2f8401530097057240286097200a1816180286165600a181848028605b600a181738028617fe00a180df8028603c200a180f28028603be00a1826c802860a5a00a184da80286076a00a1805180286014a00a1805380286003e00a1825d80286199e00a1825b80286174200a1804f80286119a00a182f680286132e00a1827a80286184e00a1804e80286132208dc804ec0ed4013b08cd004ec2cac013b09b5004ec0ec4013b04ef004ec12e4013b04bd004ec1304013b050f004ec0b6c013b009d0050c065c0143006d0050c1edc014302d70050c224c0143022d0050c0bfc014304230050c182c0143088d0050c13240143070d0276402760bee009d816080272013f04f3004fc2b9c09e1009d8277802760972009d85958027605b6009d8466802760136009d82ea802760992009d821180276045a009d86148027605ae009d817f802760bf6009d80d18182a013704bd004dc13040137050f004dc1c3401370c5b004dc152401370d8f0276402661656009982c18026603ce009985368026613220099846e80266132e0099816180266060e009981848026604aa009980e98026604660099823b802661742009985ff8026605ce009983f78026611aa0099860e8026609b20099805380266014a0099805180266186200998296802660926009981cf80266073a009981cd802660dae0099800f802660132009b80008026e1476009b825c8026e0ebe009b84bb8026e0bf2009b81778026e07c2009b825e8026e05c6009b80cb8026e009e009b808b8026e0982009b849b8026e0c2a009b82878026e0102009b804d8027605ca009d8241802760696009d84ee80276069a009d827680276174e009d82868183201370b2b004dc1364013709b5004dc157c01370583004dc0b6c0137053b004dc177c013701b5004dc108c01370431004dc262c0137022d004dc30a40137040d004dc101401370203004dc113c0137065b004dc169c01370c330486402660586009984c880266132e0099846e802660d9600998000802661a7a00998027825ca012f0baf004bc1124012f05df004bc26ac012f0423011440256086e009580f680256082a009583f780256177a009585d7812a201270b2b0049c11d4012704d50049c0ecc012704d30049c0c2401270093004ac0c7c012b0343004ac083c012b01ef004ac06e41359) (ReplayFast.packedGroup 3 0xce50064c15240193070d0064c131c01930b2b0064c135c019304d90064c029401930ccf0064c029c01930c310064c0c24019303070064c303c01930c130064c1d3c019307790064c03b4019300c70064c18840193085b0064c0b9c019307070064c3214099100c783b68031e0a9200c785958031e09ae00c7826c8031e014e00c780528031e060e00c781d08031e073600c780b28031e02f200c783098031e026200c782888031e066a00c7819d8031e026e055a8061c0ffc018704050061c262c018705950061c07bc170900c182a4803060e1a00c185958030609ae00c1826c80306014a00c1866780306186200c186728030605b600c1816280306186a00c180f38030603a600c1805f803061372))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc986318032614e200c98672803260a9200c9838680326098e00c9826b80326014a00c9866780326014e00c9861880326073e00c981ce80326073600c9816d803260d8e00c9851580326068200c982c180326091200c980648034e11ba00d3838d8034e000200d3851d8034e12ee00d380988034e01da00d383bc8034e00ba074e8064c0b740193) (ReplayFast.packedGroup 1 0xc98296803260dae00c9825a80326097200c985958032614fe00c9853e8032609b200c984da80326097600c9827a8032605ba00c9825b8032609e6))))
def a10 : List (Nat × Nat) := [(53,0x1ac0c68111067027c09e03d017806402200e), (73,0x3ab1c0c1c00d4068033c13c09d03f81e40e2060027013407a010), (74,0x37c1a80c9062830413a099), (75,0x1be0d405f02f01760a004e826812e03a), (76,0x17e0ba00c906082ec13e09d04b014007a037), (77,0x1da8cba5d00e284401c0030010006402200e), (78,0x31a97401fc0e005f028013408003701780a004101f00f406002f010006402200e), (79,0xbf45d10608104058028), (80,0xc6a0df060827c11e05001e80a0040019), (84,0x3501820be05e02ec13e09d04d024410803a), (85,0x6362fc87141ae0c105f02ec14c036), (88,0xcba1c50bf03f810006e02f00f806e005), (89,0x1ac0cba1c507f03380be01f), (90,0x197438a0fe067030417609d04881f00be01f), (91,0x35818d019c08f02780f4032011), (92,0x37c1820be04f827413408f03f81e40c205002080f4032011), (93,0xcba5d007f03381820be05d82440be03d), (95,0xe283781820bc05d828013e09d), (96,0x6b1067033017c0bb05802b815009d04780f4032011), (97,0x18a0c105d82c015a0a804e826011e089), (99,0x6b10b0839019c0cc05702a00f207102c014009c03d), (100,0x1ac41a20ce05702b015009d03c813807a019)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf81f28037e01ba00df81248037e055a00df81598037e193200df860b8037e09ee00df84248037e083a0ab4806ec2cac01bb04d9006ec0ed401bb09b5006ec12ec01bb04b7006ec14b401bb04f3006ec233401bb0a71006ec1b5c01bb02c9006ec135c01bb00a5006ec333c01bb0309006ec035c01bb08dd006ec243401bb0591006ec000401bb020d006ec124c01bb0583006ec32240d8d00d781638035e046200d784288035e086600d7827b8035e159600d783558035e13220ae4802dc2cac00b704d9002dc26d400b70a71002dc135c00b70231002dc0ed400b704bb002dc12dc00b7052d002dc13cc00b708cd002dc339400b704c7002dc029400b70ccf002dc0c2400b702db002dc14bc00b704db002dc10e400b70471002dc260c00b70851002dc1afc00b70b9d002dc034c00b7027f002dc0a040b210003816e8000e16560003826c8000e076a000384da8000e09760003825b8000e0a5a000382798000e119a000385388000e0dae000386728000e0a92000383868000e098e0003826b8000e014a000386678000e06120003816d8000e09ea000380018016e00b600d782978035e09b600d782388035e130600d7835f8035e173a00d786598035e01a600d781408035e087a00d7813f8035e0b2200d782c98035e07f600d781fe8035e036e00d781ff8035e03de00d783558035e042a00d782e78169201a7052f0069c136c01a70cb30069c10e401a704c70069c229401a7094f0069c099401a70b9b0069c162c01a70bc10069c0a440ced005b85958016e09b2005b81da8016e136a005b825d8016e096e005b82968016e09e6005b84668016e14e2005b82a48016e0e1a005b826b8016e05b6005b802d8034e0e9e00d380f88034e01a600d784678035e17fe00be8069c2cac01a704d90069c0ed401a709b50069c12ec01a704b70069c14b401a704f30069c233401a70ce50069c131c01a7027f0069c135c01a701f10069c29c401a706d70069c029401a70ccf0069c029c01a70c310069c034c01af0085006bc2eec01af04f7006bc294c099100d3815a8034e05fa00d381648034e061200d386428034e0b5600d3844e8034e099200d382dd8034e088a00d382218034e14a600d3827b8034e086600d3820e8034e045e021a8064c0b9c01930c850064c02fc019304c90064c0444119d005b816d8016e1656005b826b8016e09b2005b81d88016e014a005b86678016e136a005b825d8016e096e005b82968016e09e6005b85388016e076a005b84668016e18c6005b80408016e01da005b802d80326021a00c984ce8017a00b70b2b002dc135c00b704d9002dc029c00b70c31002dc0c1c00b703a1002dc0e6c00b707cb002dc016c019303e1043b4020600360081800e8020610ca0081846e80206119e0081815c802060466008180e9802a200bf02e7002fc043400bf00bf04674016e0eda005b82a48016e1656005b826b8016e09b2005b80538016e014a005b80518016e1862005b81838016e0742005b81cd8016e0f96005b83108016e07c2005b80908016e024a005b83128016e11c605fa8001c2cac000704d90001c26d4000704bb0001c14b4000706d70001c13d4000702dd0001c12d4000704b90001c12dc000704f30001c318c000703b50001c233400070a710001c3394000705490001c1c34000704c70001c1db4000704d70001c029c00070c310001c0c2400070a7f0001c000c00b70943002dc0d1400b7025b002dc097c00b7025d002dc260c00b70261002dc152c00b704db002dc032400b7005b002fc0c5c00bf0271002fc09bc00bf0213002fc1de400bf074f002fc034c00bf0a75002fc03b400bf0c2d002fc070400bf01f5002fc07dc00bf040f002fc2b9400bf033f002fc212400bf032d002fc049c162d005b85958016e060e005b81848016e015a005b82a58016e0a5a005b836b8016e096a005b825c8016e14fa005b826c8016e136a005b825d8016e096e005b82798016e18c6005b81da8016e119a005b85388016e19ca005b82a48016e0e1a005b82638016e117a005b826b8016e014a005b86678016e014e005b86188016e05b6005b838d8016e0e7e005b80178016e00da005b80ac8016e02de005b802f8016e01da005b83a78016e197e005b802d802060992008183bc802060e760d1c802fc14b400bf06d7002fc12d400bf04b9002fc2cac00bf0a7d002fc136400bf09b5002fc12ec00bf04b7002fc13cc00bf0c63002fc1c6c00bf03b5002fc233400bf0a71002fc135c00bf00a5002fc333c00bf00a7002fc028c00bf0c31002fc0c1c00bf03a1002fc0e7c00bf039b002fc25dc00bf05f3002fc18b400bf0613002fc364400bf02c7002fc191400bf02fb002fc0f9400bf06c9002fc176c00bf0775002fc021400bf005f0040c0cfc0103008102fe4000e0a5a0003836b8000e096a0003825c8000e16560003853f8000e14fa0003826c8000e136a0003825d8000e09ea0003816e8000e096e000382798000e18c6000381da8000e119a000385388000e19ca000382a48000e0e1a000382638000e09ae000380528000e199e000386188000e0612000381cf8000e07360003816d8000e0d52000382448000e04c6000381328000e0682000384528000e01de0003817e8000e01920003806b8000e11ba0003838d8000e00060976806bc10d401af0267006bc098c01af01ef006bc304c01af07fd006bc084c01af05d7006bc075401af042d006bc264c118d00d385958034e09ae00d3821a8034e0a5a00d3836b8034e096a00d3825c8034e14fa00d3826c8034e136a00d3825d8034e09ea00d3816e8034e14e200d381848034e128600d381a28034e0b0600d386cc8034e111200d381698034e084200d382168034e01a600d7818b8035e03de00d7829b8035e132200d785758035e0cd605ce8069c2cac01a704d70069c136401a700a50069c028c01a703b10069c30c401a702db0069c1c6c01a7073f0069c01b401a705fd0069c189401a702d70069c309c01a702350069c0a7c0455) (ReplayFast.packedGroup 3 0x2b3005dc1d3c01770779005dc243401770c17005dc03b401770c9f005dc02ec01c30a770070c051c01c308710070c06a401c301650070c182c01c305110070c0fa40c0100df82a48037e0e1a00df80018037e00b600df817e8037e165600df826c8037e136a00df85388037e09ae00df81188037e05ba00df82968037e0dae00df825a8037e097200df81da8037e097600df825b8037e09e600df84668037e19ca00df82638037e0eda00df80528037e199e00df80538037e014600df86188037e060e00df81d08037e073e00df81cd8037e05ca00df813f8037e050200df83a78037e01da00df830e8037e023200df80d48037e02f200df82f98037e0bea00df84bc8037e143200df83098037e058e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3005dc016c017702fd005dc2cac017704d9005dc26d401770a71005dc135c01770231005dc0b740177052d005dc1b5c017704b5005dc12e4017704bd005dc1304017704bb005dc12dc017704f3005dc3394017704c7005dc1db4017700a5005dc333c017700a7005dc028c01770c31005dc0c1c017703a1005dc0ab4017702b5005dc33ec0177) (ReplayFast.packedGroup 0 0x1770549005dc1c340177))))
def a11 : List (Nat × Nat) := [(1,0x1ac41a20ce05702b007a019), (45,0x1dac1a20ce05782b00f003d), (47,0xba01c506082f01760a004e81840be04f), (64,0x1740aa80d406082f017609d02780e805e00f), (93,0x1ac42020d106702b007a019), (100,0x1dacba01c507e83041780bb05002740be04f), (105,0xed60dc06b834418a0c105e02b00f8078), (107,0x18d8bf25d008003041760af04e8260122017), (110,0x8003f41c00d1067033015e0ac01e806402e009), (111,0x1ac41ba0d106702b007a019)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f81cd8017e05b6005f80768017e01c6005f82648017e01d2005f81738017e00be00ef8087803be017e032c8074c03b401d3061f0074c14c401d301190074c0bec01d301690074c17cc01d304f70074c0b1c01d304330074c107401d3022f010d4038e165600e3826c8038e076a00e384da8038e097600e3825b8038e0a5a00e382798038e119a00e385388038e0dae00e386728038e0a9200e383868038e098e00e3826b8038e014a00e386678038e014e00e386188038e073e00e386428038e111600e381738038e010a00e3830f8038e09ee00e3808c8200a01af02db006bc2cac01af04d7006bc136401af00a5006bc333c01af0ce5006bc152401af070d006bc131c01af03b5006bc26d401af04bb006bc12dc01af052d006bc13cc01af08cd006bc000c01af00bb006bc1d3c01af0a71006bc1b5c01af00a7006bc028c01af03b1006bc30c401af0309006bc0e8401af039f006bc0e6c01af0917006bc035c01c70c850071c02fc01c704c90071c233c01c7010f0071c038c01d300e70074c136c01d300ed0074c03ac01d30b9b0074c03a401df042b0077c10cc01df05bd0077c13dc01df02ff0489403ae0a9200eb8618803ae05e200eb8150803ae11fe00eb82c2803ae084a00eb8179803ae050a00eb8235803ae0ef200eb855d803ae18ca00eb827a803ae10e6093c8074c233c01d302c90074c0c2401d300e90075c10c401d705590075c177c01d704010075c0b2c01d701d50075c29e401d7098b0075c0b1c01d70acb0075c01f401d701fd027b403a6061200e9848b803a60d7e00e982de803a619b200e985ce803a605fe00e98489803a609ee00e9820e803a6045e00e9859a803a6053a00e9853d803a6156a00e98349803a617f600e98129803a608c200e980fe803a6088a00e982c1803a6042a00e982ca8169a01cf04390073c11c401cf094f0073c1afc01cf0cd90073c2e6c01cf0b9d0073c2f0401cf029102e24038e165600e3826c8038e136a00e3825d8038e096e00e382968038e09e600e384678038e021e00e3816d8038e19ca00e382638038e061200e3848b8038e076a00e384668038e14e200e3836b8038e059200e3826b8038e014e00e380518038e186200e381d08038e073e00e381cd8038e0d5200e380718039e0bae00e7829d8039e140e00e785e48039e0ab200e782148039e084600e781658039e03aa00e781438039e0b7a00e784c58039e173600e7817f8039e044200e780728039e09b600e786b98039e052200e781718039e19ba00e7853c8039e159604f68072c043c01cb04b50072c12e401cb04bd0072c130401cb00ed0072c2c6401cb0a790072c13dc01cb02c7055a4038e165600e382448038e021e00e3826c8038e076a00e384da8038e097600e3825b8038e0a5a00e382798038e119a00e386728038e098e00e3826b8038e014e00e380518038e186200e381848038e073e00e381cd8038e037600e381358038e11ba00e384528038e141e00e3845a8038e01da00e381658038e068200e383278038e023a0d80806bc0b6c01af0b2b006bc135c01af04d9006bc029401af0ccf006bc339401af0549006bc1c3401af04c7006bc0ed401af09b5006bc12ec01af04b7006bc14b401af04f3006bc233401af0003006bc02ec01af074f006bc29c401af06d7006bc029c01af00a3006bc0c2401af03a1006bc0b9c01af0085006bc13dc01af00df006bc035c01c7026b0071c229401c705850071c03b401c702ff0071c0a7c01c7091302644037e0a7600df82ac8037e03a600df83288244201af0b2b006bc135c01af04d9006bc26d401af0a71006bc0b6c01af00a5006bc333c01af0ce5006bc152401af070d006bc131c01af03b5006bc12ec01af04b7006bc14b401af04f3006bc233401af0003006bc02ec01af00df006bc1b5c01af0085006bc13dc01af0309006bc245c01af074f006bc029c01af0c31006bc100401af00d70071c1de401c70cd90071c10ac01c704310071c11c401c702530071c1e3401c705df0071c136c01c702130071c074c01c700ed0071c1b1c01c708cf0071c04c4162d00df811a8037e04660910806bc2cac01af04d7006bc136401af00a5006bc333c01af02db006bc0c2401af0917006bc100401af043d006bc0ed401af09b5006bc12ec01af04b7006bc14b401af04f3006bc233401af00d7006fc10ac01bf0431006fc094c01bf021503c64035e165600d781848035e080200d7826c8035e076a00d784da8035e097600d7825b8035e0a5a00d782798035e119a00d785388035e09ae00d780528035e199e00d781d88035e05b600d783288035e17b200d784888035e089200d780e98035e15ca00d780548035e08220554805dc07c40177027f005dc16a40177006302ec4000e16560003826c8000e076a000384da8000e09760003825b8000e0a5a000382798000e119a000385388000e19ca000382a48000e0e1a000382638000e09ae000380528000e199e000381848000e05b600038001802ee046200bb806f802ee017600d7848b8035e01ae00e380f88038e00ba00e3806e8038e19b200e382158038e0ab200e382478038e086200e3841d8361201bb0265006ec099c140d00d7816d8035e01be00d786728035e0a9200d783868035e098e00d785958035e061200d7805d8035e122e00d780018035e00b600d7816e8035e09b200d781da8035e136a00d7825d8035e096e00d782968035e09e600d784668035e14e200d7836b8035e09ae00d780538035e186200d781cf8035e073600d783a78035e01da00d7806b80376121a00dd85da8037601ba00e381738038e190a00e382648038e021e00e384678038e133a00be8070c233401c3010d0070c267400bd00dd85958037609ae00dd81068037601da00dd816e8037609b200dd805380376186200dd818480376074200dd81cf80376073600dd8438803760e4200dd83108037605de00dd808c803760b5a00dd82fa8037604ca00dc806bc0b2401af01ef006bc327c01af00d70070c03240e41) (ReplayFast.packedGroup 3 0xd780538035e014600d786188035e073e00d781cd8035e073200d7806b803c605ca00f1813e803c6050200f185ce803c600be00f1826d803c6087200f18238803c617c600f18642803c6017e00f18264803c6119e00f18087803c601de00f18171803c60b8600f182ce803c605f600f1814a803c6196200f1827b803c60ef200f18565803c60fa600f183a4803c6028e00f182a580d1201df04390077c187c01df01190077c17cc01df08030077c0b1c01df04f70077c107401df022f0077c0a540435005f85958017e09b2005f81da8017e136a005f825d8017e096e005f82968017e09e6005f84668017e14e2005f836b8017e0a92005f83868017e09ae005f80538017e1862005f81d08017e073e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd783868035e098e00d781da8035e136a00d7825d8035e096e00d782968035e09e600d784668035e000600d7805d8035e0e9e00d785388035e0dae00d781648035e0eda) (ReplayFast.packedGroup 0 0xd7816d8035e165600d7826b8035e09b200d780528035e199e00d786728035e0a92))))
def a12 : List (Nat × Nat) := [(1,0xd620d106702b007a019), (47,0x6b106702b0140079030817007a019), (93,0x8003f41c20d4068030417809d), (107,0x1ac42000ce056028007a019), (110,0x8003f41b80d1066831414009d), (111,0x4001fa0e006f837019c0bc05d828013a08c), (112,0x5d00e283041780bb030817c09e01c), (113,0x6b107f833815806102e016007a019), (114,0x31b17e41ce0e005f02e016408003f81e80f207403080f807002000f8068032014), (115,0x8003f41f20e406e03501980c105e02ec15809d), (116,0x18d8bf20c105d82000fe07903a01840bc05c01c0080032014), (117,0xd626362fc84001fc0fd07583701820bc05d82000f205802080f8074030), (119,0x31b17e41f20d706082ec10006102f01700b0038010007c032014)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x918802fc2cac00bf04d7002fc136400bf0003002fc2b9c00bf0ce5002fc152400bf070d002fc131c00bf09b5002fc12ec00bf04b7002fc0e8400bf039d002fc0e6c00bf02e9002fc03b400bf00e7002fc030400bf0779002fc017c01e302310078c08cc01e3022f0078c233c01e304b10078c13c401e304f50078c2c8c09ed00c1807380306017200c180018030619ca00c182a4803060e1a00c1826380306165600c1826c80306136a00c1825d8030609ae00c1805380306186200c181d080306073e00c181cd8030605b600c1810880306051600c18060803c6096200f18074803c605ca00f182a9803c60b0a00f18217803c6085600f1849a803c6043e02528060c3394018305490060c1c34018304c70060c000c0183028b0060c2cac018304d70060c0844018304d90060c2b9c018300a50060c333c018303b10060c0ed4018302db0060c2334018308cf0060c27ec018302330060c074c018300bf0060c1ca4018308c50060c02a401830a0f0060c2ebc018304270060c237401830ae50060c27c4018100e780768039e017200e781818039e165600e7826b8039e09b200e780018039e15ce00e786728039e0a9200e783868039e098e00e780538039e014600e781d88039e076a00e784da8039e074200e781cd8039e073200e7816d8039e09de00e7825a8039e096200e784668039e119e00e780718039e042200e781458039e01ce00f18129803c6046e00f1811d803c60d9a00f18429803c602d200f18404803c602ee008a8073c109c01cf04290073c199401cf09350073c27b401cf046f032c4038e000600e386728038e0a9200e383868038e098e00e385958038e09ae00e3826c8038e076a00e381d88038e136a00e382778038e096a00e382588038e119a00e384fd8038e0a5a00e3800f8038e0d9e00e3825e8038e05d200e381d08038e0ef200e380988038e10e200e3806882b4201730003005cc339401730549005cc1c34017304c7005cc2cac017304d9005cc0ec4017303b5005cc26d4017304d7005cc14b4017303a1005cc0914017302b5005cc0acc0173074f005cc1de40173005f005cc1b3c017304ef005cc12f4017304b5005cc12c40173001f005cc233401730131005cc27ec01730871005cc034415a1005f85958017e09ae005f826c8017e014a005f86678017e0762005f81da8017e19ca005f82968017e0742005f816d8017e00be00b9825c802e6096a00b98258802e6003e00b98466802e6119e00b98098802e613f600b980e9802e60e5200b98438802e6015200b98068802e615a608dc802fc2cac00bf04d7002fc136400bf0ae7002fc26d400bf04bb002fc12dc00bf00a7002fc029400bf0c31002fc0e8400bf04bd002fc017c017304f1005cc28ac01730131005cc21c4017300d1005cc1b7401730ad1005cc122409bd005f85958017e09ae005f826c8017e014a005f86678017e0762005f81da8017e05b6005f84668017e119e005f80e98017e017e005f83948017e0152005f804b8017e11ba005f85728017e15d200b88001c3394000705490001c1c34000704c70001c2cac000704d90001c26d4000704bb0001c12dc000704d70001c029400070ccf0001c029c000700a30001c0ec4000703b50001c30c4000703090001c0c1c0007052d0001c0e840007039f0001c0e6c000702db0001c13cc000706d70001c29c4000708cd0001c12d4000704b90001c000c00bf0245002fc092400bf024f002fc0ad400bf0cfb002fc14bc00bf02b3002fc1d3c00bf00ed002fc017c01c707790071c0f2c01c707070071c038c01cf08cf0073c074c01cf00bf0073c17b401cf00a90073c025c01cf08dd0073c2b9401cf0ae9005c4038e059200e381678038e01ae00e381638038e004e00e385658038e0e1200e3827b8038e07a200e3820e8038e043600e3817d8038e13020638806bc28e401af0a79006bc059c01af03d303844000e000600d785958035e09b200d781da8035e136a00d7825d8035e096e00d782968035e09e600d784668035e14e200d7836b8035e19ca00d782a48035e0e1a00d782638035e09ae00d780528035e199e00d780538035e186200d781d08035e073e00d781cd8035e05b600d7805d8035e0e9e00d7806b8038e133a00e380738038e01da00e380788038e05ca00e38071803ce099200f38087803a201e302db0078c2cac01e304d70078c136401e300a50078c333c01e30ce50078c152401e3070d0078c131c01e303b50078c26d401e304bb0078c12dc01e3052d0078c13cc01e308cd0078c000c01e300bb0078c1d3c01e300e70078c03b401e300d70078c267401e301e70078c091c01e302430078c29c401e306d70078c029c01e300a30078c0ec401e30c310078c0c2401e303070078c0e8401e3039f0078c0e6c01e309170078c039401e304c90078c321401e3029f0078c224401e302e70078c021401e304250078c13dc01e302290078c269c01e302cb053c403960e9e00e5807680396186200e5818180396021e00e580758039601d200e585cd80396079600e58072803c60e1200f18013803c602ce0a388072c12d401cb04b90072c12f401cb04c10072c0f4c01cb03d10072c039401e30b190078c107409ed00e785958039e09b200e784da8039e097600e7825b8039e0a5a00e782798039e076a00e784668039e09ae00e7806b8039e03de00e7846e8039e133a00e781238039e048600e7816d8039e014a00e786678039e19ca00e782a48039e0e1a00e782638039e000600e7805d8039e0e9e00e785388039e0dae00e780538039e014600e781d88039e186200e781848039e073e00e781cd8039e09b600e782388039e17c600e7835f8039e190a00e785ce8039e099200e786598039e021e00e7845a8039e01e200e784528039e093e00e78073803ce05e600f38144803ce05fe00f38244803ce0ef200f381a0803ce0ff600f380a382a6201e304710078c0b9401e301db0078c03bc01e302e30078c35cc01e30b9b0078c0a8401e305e50078c11ac1125) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f50079c10cc01e70919027b403c6018200f1825a803c6097200f18181803c6165600f1826b803c609b200f18573803c6136a00f1825d803c6096e00f18259803c6014a00f18667803c6014e00f18051803c6076200f181da803c6074200f1827a803c6184e00f1848c803c609ee00f18219803c6083a00f183ca803c601ce00f183ef803c612fa00f185ce803c61b1600aa8073c2cac01cf04d70073c136401cf00a50073c333c01cf03090073c339401cf02db0073c27ec01cf027f0073c02ec01cf00850073c22740b1d00c1825a80306097200c1818180306165600c1826c80306136a00c1825d8030609ae00c1805380306014600c181d080306046200c181178030609ea00c1827b80306184e) (ReplayFast.packedGroup 2 0x3ce119a00f38467803ce17fe00be8078c2cac01e304d70078c136401e30ae70078c26d401e304bb0078c12dc01e300a70078c028c01e303b10078c0c2401e303a10078c0b6c01e304b10078c13c401e301310078c030401e300f10079c082c01e709a50079c094c01e7))))
def a13 : List (Nat × Nat) := [(1,0x6b106702b007a019), (47,0xd620ce05001fc0f206102f00f403c019), (92,0xd6210106702800fe07902f00f403c019), (96,0x5f906702fc17607f03c81a00bc03d), (107,0x35882000fe07903a01780ba05802a00f807002000f806402c014), (113,0x6b10780338174079030817807a019), (114,0xd626362fc84001fa0e407003701820be05e02ec17008003f81e40e804502080f8074038018007c032014), (115,0x8003f41e00e106702ec16e0ad050027412003d), (120,0x17442000fd078038419c0bb05682800fe079038817807a01e), (121,0x5d00e283841820bc05d828003c01c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe784278039a01e304f70078c009414b500eb816d803ae165600eb826b803ae09b200eb8052803ae199e00eb815a803ae017600eb802e803ae19ca00eb84fd803ae096a00eb825c803ae097a00eb84da803ae097600eb8051803ae073200eb84a5803ae0d8a00eb8137803ae0a9600eb8073803ae10ae00eb827b803ae004a0a5a8004c12d4001304b90004c03940013005f0004c0c0c00130b2b0004c135c001304d90004c000c00130ae70004c3394001305490004c1c34001304c70004c26d4001304bb0004c12dc001304b30004c1dac001308c90004c1db4001307690004c029400130ccf0004c029c001300a30004c0ec4001303b50004c30c4001303090004c0c1c001302db0004c2334001304e70004c13c40013098d0004c002401d707530075c25bc01d700eb0078c325c01e3032b0078c29f401e304f50078c152c01e300ad0078c158c01e30c270078c23cc01e301a304bf403ae041e00eb815a803ae059e00eb8029803ae04a600eb8213803ae083e00eb8215803ae086600eb8339803ae0d6e00eb827b803ae0cae00eb8529803ae045a00eb80ff813d200a702310029c08bc00a704f50029c294c09ed000983b48002616560009826c80026136a0009825d80026096e00098259800260ed60009846480026076a0009827380026131a0009826b8002600060009857380026119a0009827880026096a0009825c8002619ca000982a4800260e1a0009826380026056a000980528002601460009861880026060e0009829680026073e000981ce8002607360009816d800260002000980758002600120053800c8014e1176005381638014e004a005380118014e00fa0053827b8014e05a6005382198014e045e0053830a8014e04a6005380298314a01d70b2b0075c135c01d704d90075c000c01d70ae70075c029c01d70c310075c029401d709b50075c12ec01d704b70075c0ed401d708cd0075c13c401d70a2b0075c339401d705490075c1c3401d704c70075c0e7401d704950075c122401d70a290075c0ca401d707790075c2b3401d700190075c04c4148d00e5802f80396165600e5826b8039609b200e580018039615ce00e58672803960a9200e5838680396098e00e584da80396097600e5825b80396096600e583b580396119200e583b480396014e00e5805280396076a00e5861880396073a00e5812580396048600e581238039601ca00eb80f8803ae03e600eb8466803ae09ce00eb83f3803ae096200eb8278803ae131a00eb825a803ae145600eb825c803ae01d600f1824a803c6091200f18514803c6065200f183bc803c6159a00f1800c803c602620a468075c2cac01d704d70075c136401d70ae70075c26d401d704bb0075c12dc01d703b50075c233401d704f10075c000401d704b10075c029401d700a30075c30c401d703070075c0e7c01d7039d0075c0e6c01d700090075c006401d708bb0075c0b1c01d700250075c008c01d7007d0075c13dc01d702d30075c107401d70ab50075c185401d707cd0075c2f3401d700530075c0b0401d707370075c29cc01d701ff01914002616560009826c80026076a000984668002609620009825a8002609720009800080026136a0009825d8002609ae000980528002601460009861880026073e000981ce800260736000981958002614fa000982bf8002614c60009845d80026001200eb8163803ae004a00eb83e6803ae05a6007c8072c2cac01cb04d70072c136401cb024f0072c091c01cb02430072c092c01cb005f0072c000c01cb0ce50072c152401cb070d0072c131c01cb09b50072c12ec01cb00a70072c029401cb00a30072c0ec401cb03b50072c30c401cb03090072c0c1c01cb052d0072c0e8401cb039f0072c0e7401cb039b0072c0b6c01cb074f0072c03b401cb00b90072c12c401cb001f0072c233401cb08e10072c27ec01cb00010072c17d401cb00510072c046401cb06170072c360401cb06210072c0bbc01cb02dd0072c2b5401cb028b02d0402e60e9e00b98127802e6048e00b98121802e6186200b98074802e605ca00b9848b8039200bf0303002fc0bf400bf0b2b002fc135c00bf04d9002fc000c00bf0ae7002fc339400bf0549002fc1c3400bf04c7002fc1dac00bf09b5002fc12ec00bf04b7002fc12cc00bf00a5002fc333c00bf00a7002fc028c00bf03b1002fc0ed400bf0c31002fc0c2400bf03a1002fc0e7c00bf039b002fc0b6c00bf005f005cc092c01730243005cc091c0173024f005cc267401730dab005cc2adc017304b1005cc13c40173074f005cc12d4017300ed005cc12e4017304ef005cc12f4017300e9005cc0b9401730917005cc03ac01730b9b005cc02e401e307df0078c27ec01e301ef0078c1d4c01e300010078c17d401e301190078c360401e30ca70362402e6096e00b98259802e603ce00b980f4802e60fce00b98000802e6164a00b9827b802e6083a00b9855a802e612fa00b980e782e7200bf0003002fc339400bf0549002fc1c3400bf04c7002fc2cac00bf04d7002fc136400bf00a5002fc333c00bf03b1002fc0ed400bf09b5002fc0c2400bf02db002fc02e400bf005f0078c1d3c01e300f1007ac13bc01eb04b5007ac12c401eb08cd007ac233c01eb09fb007ac09fc01eb0bff007ac245c01eb089d007ac10f401eb0807007ac10040bad00f1802f803c60e9e00f1805c803c6165600f1826b803c609b200f18001803c615ce00f18672803c60a9200f18386803c6098e00f184da803c6097600f1825b803c6096600f18052803c6199e00f18053803c6014600f181da803c6186200f18184803c6073600f181cc803c605b600f18079803c609e200f18515803c601e200f5855c803d600ba00f58108803d6051600f583ef803d617fe00f58571803d6196e00f5865a803d6084e00f58219803d6065200f58187803d6064a00f584f8803d602d20a808078c0b6c01e30b2b0078c135c01e304d90078c0ed401e300f30078c339401e305490078c1c3401e304c70078c03c40ef1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5d0029c02ec00a707790029c0b7400a700530073c00b401cf02f50073c1d2401cf01490073c152c01cf03490073c082c01cf023104d2400b60262002d850a800b602be002d80d5800b602c2002d8439800b60c16002d830b800b610fe002d80168039e07ae04848029c04c400a701470029c285400a7015f0029c06ac00a701610029c21cc00a706170029c0f1400a70ccd0029c0d9c17e1000985958002609ae00098672800260a920009838680026098e0009815a8002601ca0009802f8002600060009826c80026014a0009866780026136a0009825d80026014e00098051800261862000981cc8002605b6000980048014e00ba005383bc8014e01d6005380298039e028e00e780788039e0866) (ReplayFast.packedGroup 2 0x13005f0004c000c00130ce50004c15240013070d0004c131c0013076d0004c2cac001304d70004c1364001300a50004c333c001300a70004c028c001303b10004c0ed400130c310004c0c24001303070004c14b40013039d0004c0e6c001302db0004c0ad4001300090029c12c400a7001f0029c233400a70c630029c27ec00a7))))
def a14 : List (Nat × Nat) := [(4,0x6b1070833817607f03c817807a019), (22,0x6b104001fc0f207103701780a004101f00e0060029012008003e019), (47,0x35883380fe07902f00f403c019), (92,0x35898d8bf20fd07003141820bc05d828410007f03c81d00bc04502080f8074038018007c032014), (114,0x6b106702ec14207f03c817807a019), (120,0x31b17e416c07f03c81c40dc05e01f00c803e019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d68004c2cac001304d70004c1364001300030004c2b9c00130ce50004c15240013070d0004c131c001309b50004c12ec001304b70004c12cc001300a50004c333c001300a70004c0ed400130c310004c0c1c001303a10004c0c0c001300090013c009c00cb005f0032c233400cb04f10032c28ac00cb00650057c1d3c015f00af006ac125401ab0489006ac28a401ab096f006ac0ca401ab0779006ac2f9401ab07e7006ac1ba401ab00d5006bc0f14149100af8595802be09ae00af8672802be0a9200af8386802be098e00af8004802be000600af8013802be00be00af826c802be15ce00af8053802be186200af8052802be136a00af825d802be096e00af81da802be119a00af8278802be145600af8032802be0e9e00af815a802be0ed200af8259802be0ed600af8464802be09ce00af84c6802be05ce00af8667802be061200af81ce802be015e00d783b88035e19aa00d783ef8035e065200d781958035e046600d780f58035e0b0600d784f48035e196e00d785f08035e0fce00d783bc8035e058600d780988035e01b60a3a8057c2cac015f04d70057c0ad4015f04d90057c0ed4015f08cd0057c12c4015f04b50057c12e4015f04bd0057c0b9c015f09b50057c12ec015f04b70057c12cc015f00a50057c30c4015f03090057c0c1c015f039f0057c0e6c015f03c50057c02bc01af00ad006bc2fdc01af06c5006bc27a401af0111006bc1f9c01af07df006bc000401af0727006bc07ac01af0977006bc32dc1599006585958019609b2006581da80196119a0065825880196096a0065825c80196097a0065818480196060e00658085801960e0e0065819480196015a0065824481b1200bf02e7002fc339400bf0549002fc1c3400bf04c7002fc2cac00bf04d7002fc136400bf0309002fc0c1c00bf02db002fc27ec00bf0053002fc1d3c00bf010b002fc1c1c00bf010f002fc02b400bf0333002fc079c017d005385958014e09ae005386728014e09b2005384fd8014e014a005386678014e06120053816d8014e03e20053815a8014e00ba0053813f8014e0176005380168014e0b1e0053848b8014e0a8e09ea8013c0024004f02e70013c2cac004f04d70013c1364004f00030013c2b9c004f0ce50013c1524004f070d0013c131c004f00a70013c0294004f03b10013c0ed4004f0c310013c26d4004f03090013c14b4004f04ef0013c12d4004f04b10013c007c004f08cd0013c28ac004f09fb0013c009c00a7004d0029c1d3c00a701f10029c09fc00a702b5044e401361656004d826c801360762004d818480136060e004d8085801360e0e004d805680d72005b027f044e4009e16560027826b8009e09b2002780528009e199e002781d88009e0612002781838009e06b6002781ac8009e015a06e88004c0c0c001300030004c3394001305490004c1c34001304c70004c2cac001304d70004c1364001300a50004c333c001303b10004c0ed4001309b50004c0c24001302db0004c017c001302cf0004c0024004f04ef0013c12d4004f04b10013c2334004f09fb0013c009c005b074f0016c07c4005b02b50016c09fc005b00650016c245c005b089d0016c151c005b094d021e4009e16560027826c8009e076a002781d88009e136a002780048009e09de0027825a8009e0962002784668009e09ae002782968009e003e002783678009e00be002781678009e0006002786728009e0a92002783868009e098e002780528009e199e002780538009e0146002786188009e0612002781d08009e073e002781cd8009e01da002780718009e0566002781088009e051600278013800b602e2002d80bc800b60bea002d8310800b60002002d816e800b611ba002d8450800b617ae002d80f78039a004f00ed0013c009c005b02e90016c0c1c005b09790016c184c005b08870016c0bbc005b07750016c16b4005b05a10016c0bd4005b02dd0016c03ac005b0c9d0016c182c005b06210016c17d4005b0bb50016c0fbc005b01210016c0134005b048103654009e0352002780d68009e0c42002783098009e05ba00278177816820013005f0004c2cac001304d90004c26d4001304bb0004c135c001300a70004c028c00130c310004c0c1c001303a10004c0e7c0013039b0004c0024004f074f0013c03b4004f002d0013c03a4004f03cb0013c035c004f02c70013c009c00a700250029c1c2400a704f70029c0f4400a704330029c107400a7022f0029c086c00a702fb0029c286400a701ad023e400b60012002d83a7800b601da002d8072800b600be002d8167800b60006002d8672800b60a92002d8386800b6098e002d8595800b609ae002d826c800b6014a002d8667800b6014e002d8051800b6076a002d8618800b6060e002d8296800b6073e002d81ce800b60736002d8258800b6003e002d8466800b600a6002d8075800b60bea002d815e800b60002002d846e800b60372002d807a800b6041e002d82d1800b60ef2002d816e800b201eb01b9007ac27bc01eb01ff0073403ae023200eb80b8803ae033200eb842f803ae12f2097e8073c0a2c01cf0b2b0073c135c01cf02110073c0acc01cf04d90073c029401cf0ccf0073c0c2401cf02db0073c06e401cf09ef0073c306401cf0ab106bf4014e0006005386728014e0a92005383868014e098e005385958014e09ae0053826c8014e076a005382588014e119a005384fd8014e0012005380728014e00be005381678014e014a005386678014e06120053817a8014e00a600e781598039e042200e781458039e197200e782a78039e0b3e00e7821e8039e0b2200e782018039e139200e785bf8304200a700030029c339400a705490029c1c3400a704c70029c2cac00a704d70029c136400a703b50029c12c400a708cd0029c27ec00a7052d0029c007c00a7074f0029c0d8400a7076d0029c0e8400a707790029c04c400a705170029c1d2400a701470029c050400a701490029c051400a708710029c152c00a70c250029c0d2400a70ad70029c12f41929) (ReplayFast.packedGroup 3 0xad0057c3204015f07890057c32ec015f02f50057c2e8c015f07790057c2b44015f01310057c21cc142900ad816d802b6165600ad8184802b609ae00ad826c802b6014a00ad8667802b619ca00ad82a4802b60e1a00ad8263802b605ce00ad81da802b6076200ad84da802b6190a00ad8277802b6096a00ad8258802b6119a00ad8013802b60e9e00ad8296802b6003e00ad8053802b6186200ad8183802b6079600ad8056802be06ba00af8086802be019600af8459802be197600af80b2802be05ea00af85d1802be142a07788032c2cac00cb04d90032c0ec400cb03090032c0c1c00cb035b0032c0d6400cb00ad03c44009e03e20027813f8009e005a0027848b8009e0a8e0027821e8009e0802))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4c90032c136400cb00030032c2b9c00cb04c70032c029400cb0ccf0032c029c00cb00a30032c0ec400cb03b50032c30c400cb09b50032c0c2400cb052d0032c0b6c00cb02e70032c321400cb06cf0032c13bc00cb04bd0032c12d400cb04b10032c007c00cb08cd0032c28ac00cb09fb0032c009c00cb074f0032c03b400cb00650056c124c015b) (ReplayFast.packedGroup 0 0x32c2cac00cb04d70032c339400cb05490032c1c3400cb00090032c33ec00cb))))
def a15 : List (Nat × Nat) := [(4,0xd620ce03f81e407a019), (19,0x2000fd07083781a80cc062830417809d), (22,0x8003f41c20de064831414009d), (38,0x35883381980ba03f81840be03d), (41,0x7e83841bc0ce05d82b413a03d), (47,0x35883381760ad04e81fc0be03d), (50,0xd620ce03c817c07a019), (115,0x1fa0f106702b815a0a004f027412203d), (122,0x1fa0f106702ec15a0a004f027412203d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8dc8012c0b6c004b0b2b0012c0c24004b04d70012c1364004b00a50012c333c004b0ce50012c1524004b070d0012c131c004b00090012c14bc004b04db0012c10e4004b0be30012c26d4004b0c310012c0ed4004b03b10012c028c004b00a70012c000c004b0ae70012c0014004b09fb0012c009c004b04710012c0b24004b03070012c179c004b06bf0012c2e74004b0cb30012c2e6c004b0d730012c0a44004b02e30012c09dc004b091d0012c2fec004b043d0012c0bbc004b0cb10012c164c004b00db0012c254c004b02f30012c1794004b02250385400160a920005838680016098e0005826d8001608e20005821c800160a5e0005825d8001616560005818480016119a0005825880016096a00058277800160bce0005800280096195e00258250800961ae60b9a8002c1524000b070d0002c131c000b04db0002c11c4000b052f0002c179c000b04b70002c2334000b04f10002c12cc000b0b2b0002c0b6c000b00650002c2e6c000b00050012c1f7c004b02330012c35cc004b02e30012c12dc004b08cd0012c13c4004b04b10012c10e4004b04b30012c2cac004b03090012c0e7c004b039d0012c0e6c004b08630012c1f9c004b00010012c17d4004b0b210012c0144004b04630012c0a4c004b06150012c13dc004b07570012c082c1349000582a4800160e1a0005829780016098e0005826d8001608e2000582f38001605b6000585958001600ca000585cd800161ae600058176800160e9e0005821c8001617c600058642800160992000584668001609620005825a8001609720005825e800160612000581cd8001607320005808780016000a0025812e800961942002582f18009613660025817d800960526002583bc8009609ee002586ba80096004a07d28002c1524000b070d0002c2cac000b04390002c0b6c000b0be30002c3214000b04c90002c1d3c000b010f0002c11c4000b05e70002c0194000b0b9b0002c35cc000b02e30002c2334000b04b10002c0b24000b03070002c0e7c000b039b0002c16dc000b04430002c03bc000b0b210002c0b94000b03cb0002c0014018f05e10063c1bac018f00f701934019606120065824a8323200130ce50004c15240013070d0004c131c00130b2b0004c135c001304d90004c029400130ccf0004c0ec4001303b50004c26d4001300090032c132400cb0cfb0032c0194018f08cd0063c12c4018f04b50063c13bc018f0c850063c08d4018f0bbb0063c2e841af9006580328031e165600c7826b8031e19ca00c782a48031e0e1a00c780048031e19f600c782648031e000600c781648031e098e00c7826c8031e014a00c786678031e014e00c781d88031e186200c781848031e060e00c781d08031e073e00c781cd8031e05b600c784fd8031e015e00c783a78031e01da00c780638035e01be00d784388035e0e4200d783108035e01ae00e3808c8038e046a00e3811c8038e047a00e383248038e069e00e3801280cc201bf04d7006fc136401bf0ae7006fc0c2401bf02dd006fc036c01bf09e5006fc1de401bf0211006fc0a2c195100db80f78036e041e00db80dc8036e0a660534806bc031c01af02db006bc2cac01af0309006bc135c01af04d9006bc029401af0ccf006bc339401af0549006bc1c3401af04c7006bc002401af04c9006bc33ec01af0003006bc27ec01af00af006bc1d3c01af00ed006bc019401af00a7006bc30c401af0307006bc0e8401af039f006bc0e6c01af0871006bc188401af0119006bc045c01af05f5006bc220401af0649006bc0af401af0367006bc035c01b701ef006dc083c01b701b9006dc035401b705a3006dc109c01b70593006dc0a2c169100d781778035e165600d7826b8035e09b200d785738035e19ca00d782a48035e0e1a00d782638035e0b2200d7806b8036e026200db83bc8036e042200db81458168201af0b2b006bc136401af09b5006bc12ec01af04b7006bc135c01af00a5006bc30c401af0307006bc14b401af009f006bc0ce401af0337006bc0c4401af0c63038f4031e05b600c785958031e061200c7826b8031e09b200c780528031e199e00c786728031e0a9200c783868031e098e00c780048031e099200c7867d8031e000600c784fd8031e015e00c783a78031e01da00c780328031e15ce00c780538031e186200c782498031e015a00c783bc8031e01c600c786428031e046a00c7814f8031e019600c786b48031e05ea00c785db8031e01ae00c7820f8031e084a00c7806a8031e0ca200c782df8031e018e00db81728036e05e600db80688036e0c3e00db80b28180201af0ce5006bc2cac01af04d7006bc152401af070d006bc002401af04c9006bc019401af0309006bc131c01af0003006bc33ec01af0493006bc02b401af02db006bc136401af00a5006bc333c01af09fb006bc02bc01af074f006bc038c01af0235006bc321401af029f006bc032c01af0d69006bc0bd401af0779006bc03b401af00a7006bc30c401af0d87006bc075401af00d7006dc07bc01b7020f006dc06e401b709a3006dc035401b700df006dc168c01b70af3006dc0b9401b702dd006dc0bcc01b7061f006dc05940c0100d785958035e19ca00d782a48035e0e1a00d782638035e09ae00d780048035e099200d780328035e061200d780018035e19f600d782498035e015a00d7816d8035e09b200d780528035e199e00d784fd8035e015e00d783a78035e01c600d786428035e046a00d7814f8035e1b0e00d780eb8035e173a00d782208035e019600d786b48035e142200d785cd8035e08ca00d781d88035e045600d785cf8035e176e00d783bc8035e01da00d785738035e014e00d786188035e073e00d781cd8035e121a00d782d38035e018e00d7815e8035e01a200d782fa8035e023206208063c1de4018f074f0063c2cac018f04d70063c1364018f00a70063c30c4018f0ad70063c031c0c4100d580f78213a01970bdb0065c111c019704250065c2e74019701d706c3402be177600268056c2e8c1971) (ReplayFast.packedGroup 4 0x3816d8000e000600098573800260012002582978009609b60025821c8009608e2002585f180096000a002584fd80096004e002583a780096004a005183678014609de0051825e80146096a0051800f8014600a200c785e68031e114a00c782df8031e05ca00c7813e8031e05fe00c785ce8031e196600c785cd8031e05e200c784ef8031e08de00c782368031e099200c783858031e009a00c7821e8031e130600c782f18031e136600c7817d8031e052a00c783bc8031e08fa00c783668031e143a00c780cf8031e0d460c248028c2cac00a304d70028c14b400a304d90028c0ec400a309b50028c009400a304ef0028c12d400a3001f0028c12c400a306cf0028c12f400a302db0028c0c2400a300a50028c333c00a30ce50028c152400a3070d0028c131c00a300090028c14bc00a304db0028c10e400a30be30028c30c400a303b50028c028c00a300a70028c000c00a30ae70028c001400a309fb0028c009c00a3074f0028c0b2400a30d730028c0b8c00a300510063c0bec018f04630063c0a3c018f02910063c1324018f0b9d0063c16dc018f004d0063c09f4018f09830063c26cc018f05870063c1de4018f02ff0063c1eac018f0ad1023f4014605b6005185958014606120051826b8014609b20051805280146199e0051821c8014617c6005186728014613f6005180138014608e2005185738014605920051861880146123a005182f180146164200518141801460002005182c98014601b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x383868000e098e000385958000e09ae0003826c8000e014a000386678000e014e000380518000e0762000381da8000e1862000384da8000e0612000382968000e073a) (ReplayFast.packedGroup 0 0x386728000e0a92))))
def a16 : List (Nat × Nat) := [(1,0x358833807a019), (2,0x6b132f03501820ad054027010007c03c00f807a03a0180080038019), (50,0xe284001fa0e5070035017809c), (86,0x10007f83f41e20e406483141820ad), (87,0x2000ff07e83841a80cc062830417809d), (101,0x7142000fd07d03dc1be0d405f02f017609d), (106,0x4001820be05c02b413a091), (109,0xd006403141820ad0540274130091)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb83fb803ae0f2200eb8129803ae08ae00eb83f1803ae094600eb83a7803ae11b600eb800b803ae01d600ed827b803b60eae00ed806f803b6060600ed8056803b61ad200ed83bc803b6198600ed817a803b60262091a806fc2cac01bf04d7006fc136401bf00a5006fc028c01bf039b006fc0e6401bf04c9006fc309c01bf016905414035e084a00d782158035e085e00d781058035e046200d780ff8035e004a00d784288035e0fee00d784e38035e04a600d786ca808b200a30b2b0028c135c00a304d90028c029400a30ccf0028c2e7400a305490028c1c3400a300090028c136c00a30ce50028c131c00a309fb0028c2b9c00a300030028c26d400a304bb0028c12dc00a300a70028c028c00a303b10028c0ed400a303090028c0e8400a305e70028c141c00a30051006bc124c01af0583006bc039401af04f1006bc035c01bf02d9006fc082c01bf0231006fc334401bf09a5006fc0bd401bf0bb7006fc2ed401bf04c9006fc1de401bf005f006fc04c4123100d785958035e061200d7826b8035e09b200d781da8035e000600d782c18035e01ca00d782588035e19ca00d782a48035e0e1a00d782638035e0bce00d782498035e173600d780048035e09b600d785738035e136a00d7825d8035e014e00d780528035e014600d781d08035e073a00d781cd8035e073200d7816d8035e01ae00df80758037e09ee00df83ab8037e018e00df83bc8037e01be00ed80718132201d704d70075c15ac01d7041d0075c08bc01d70cdd0075c086c01d700d50075c262c01d701cf0075c30d40ac900e584cf8039611aa00e5820a803961af600e583958262a01c704b70071c12c401c704f10071c13dc01c701310071c1d5c01c7016904164037e05b600df81cc8037e073600df81ce8037e074200df86728037e165600df81848037e09b200df826b8037e014600df80528037e014e00df84da8037e097600df80018037e0a9200df83868037e001200df826d8037e092600df806b8037e098e00df82f38037e173600df85738037e096e00df86678037e076200df82968037e15e200df86428037e053e00df811a8037e05e600df804a8037e174200df82248037e0b8200df806a8037e11aa00df861a8037e05ea00df82338037e096200df82788037e00f200df803e8037e02620772806bc2b9c01af0549006bc1c3401af04c7006bc12dc01af0433006bc10dc01af023f006bc235401af04b1006bc13c401af04f5006bc13dc01af0757006bc031c01af0779006bc04c401af093f006bc05cc01af079b006bc35a401af04c9006bc0bd401af0af1006bc0bcc0ee500c781458031e197200c780568031e0b7e00c7817a8031e099200c7817f8031e02d206b28028c152400a3070d0028c002400a304db0028c339400a304c70028c2cac00a304d70028c136400a309fb0028c029400a30ccf0028c0c2400a300d70028c10f400a305470028c031c00a302b90028c100c00a300250028c121c00a3043700284035e19ca00d782a48035e0e1a00d782638035e0bce00d780048035e09b600d785958035e09ae00d7826c8035e13f600d780018035e061200d7816d8035e08a600d7822e8035e08be00d7854a8035e122e00d7831d8035e15e200d7817f8035e099200d7802f8035e01ae00df824b8037e0e3a05d2806bc2cac01af0309006bc116401af045d006bc135c01af04d9006bc029401af0ccf006bc029c01af00a3006bc035c01bf08d5006fc12c401bf04b5006fc12e401bf0c17006fc08440b5900d785958035e061200d7822c8035e060e00d7812b8035e09ae00d7826c8035e15ce00d780528035e199e00d780538035e014600d781d88035e074200d780f68035e082a00d7862f8035e17fa00d783958035e182a00d784c58035e117e00d782c88035e080e00d781718035e0cf200d784898035e182e00428063c3394018f05490063c1c34018f04c70063c2cac018f04d70063c1364018f09fb0063c0294018f0ccf0063c0c24018f02db0063c2fec018f043d0063c1074018f02b90063c1004018f03ff0063c0094018f00510063c07b4018f0c5f03c54014616560051826b8014609b20051857380146000600518672801460a920051838680146098e005184da8014609760051825b801460966005183b5801461192005183b6801460ed20051805380146014a0051805180146060e005181cd8014607320051846a8014609ca005184a4801460962005184c680146096a0051827b8014609720051866b8014609ea005183ab8014611ca005184328014615ea005185418014602c6005180b480146199600518264801460ef20051814582bc2004b020b05c14002619ca000982a4800260e1a000982638002616560009826b8002609b2000984fd8002600060009805280026199e000980538002607620009861880026136a000981848002605b60009821c8002608e2000985f180026004e000983a780026001200258229800961ae60025817180096004a0051848e801460bc600518177801460506005185fd80146087a005182a3801460ef2005182008014600a200c786428031e0d7e00c782648031e178600c784a48031e19b600c780a38031e0cf600c780b28180a00a30bbf0028c154400a301ed0028c328c1789002585958009609ae00258672800960a920025838680096098e0025816d8009606120025826c80096136a002581d880096014a00258667800960006002584fd800960012002586b98009605c60025821c8009617c600258013800960e9e0025823880096014e002580518009618620025817d80096051e00258148800960992002585ce8009604fa0025835f800960b0e00258619800960d9e002580268009605fe002583bc80096097a0025823f800960f560ad08004c131c001304710004c10e4001302fd0004c2f34001308a50004c16fc0013027d0004c2e7400130cb30004c2e6c001302a10004c11bc001304ef0004c1c2c001304b50004c10f4001304b10004c178c001308d50004c112c0fdd) (ReplayFast.packedGroup 3 0x21a8076c000c01db0ce50076c152401db070d0076c131c01db0b2b0076c136401db09b50076c12ec01db04b70076c12cc01db04d70076c0e7401db04c90076c359c01db0d690076c2ca401db00850076c0bd401db07e10076c13dc01db00170520403ae165600eb826b803ae00a200eb8215803ae01aa00eb8184803ae09b200eb81da803ae000600eb8052803ae199e00eb85ce803ae19ca00eb82a4803ae0e1a00eb8263803ae13f600eb82ab803ae01ca00eb8258803ae096a00eb825c803ae136a00eb825d803ae05b600eb81d8803ae01ae00eb827a803ae15ce00eb825b803ae09e200eb8239803ae085e00eb8004803ae09b600eb8259803ae014e00eb81ce803ae073600eb85bd803ae0ace))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xeb81d8803ae01ae00eb827a803ae15ce00eb825b803ae09e200eb8212803ae086200eb8215803ae001200eb826d803ae096600eb8053803ae014600eb81d0803ae073a00eb806a803ae01d600ed8125803b6042200ed8395803b60ef200ed84c5803b6026200ed86bd803b60fc600ed8076803be00be00ef8601803be01c600ef848c803be03a2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xeb8667803ae173a00eb8028803ae19ca00eb82a4803ae0e1a00eb8263803ae13f600eb82ab803ae01ca00eb8258803ae096a00eb825c803ae136a00eb825d803ae05b6) (ReplayFast.packedGroup 0 0x3ae165600eb8184803ae09ae00eb826c803ae076a00eb8001803ae014a))))))
def a17 : List (Nat × Nat) := [(4,0x1ac42000f906702b413a03d), (18,0x1820bb05782b413a085), (40,0xd6210007b03d01b40ce05d82b413a03d), (99,0x1dac2000fd07a03c41c80c906283041780b605682000f203e01c00dc064026), (107,0x2000f506603041780bb05782b413a03a), (111,0x1daccba0fe06702d80f203d01b80bc04c00e), (113,0x31b174416c0ae05402000fe07903a01c4060024), (114,0x17401ae0c906283041760ad04e8210038018), (117,0x1ac42000f606d033817c0bb056827410803d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd781848035e05b600d780768035e01d600d782498035e01ee00d7827a8035e01ae00f984d2803e60bce00f9823182e6a01ef076d007bc152401ef0b2b007bc135c01ef04d9007bc029c01ef00a5007bc028c01ef0c31007bc0c1c01ef039b007bc300c01ef0017007bc183401ef0197007bc068c01ef01ad007bc360c01ef092f04ed403b6165600ed826c803b6076200ed84da803b6000600ed846a803b6096200ed825a803b609de00ed802f803b6097200ed83b4803b6097600ed825b803b6096600ed83b5803b6119200ed8272803b6131a00ed826b803b615ce00ed8278803b619ca00ed82a4803b60e1a00ed8263803b613f600ed83b6803b6014e00ed8051803b6061200ed8183803b6057200ed82c1803b604ae00ed8012803b6180a00ed82bf803b6129200ed827a803b60a1a00ed8479803b60346060c8060c2cac018304d90060c0ec4018309b50060c000c018300510060c135c018300a50060c333c01830b9d0060c110c0183044b0060c2c34018308d50060c12c4018304b50060c13bc018305490060c1c3401830ce50060c131c018304470060c3214018304c90060c017c018302fb0060c0024018309fb0060c12ec018304b70060c12cc018300a70060c30c4018303090060c0b6c018300bf0060c1cac018307e10060c1414018300c10076c160c01db00250076c17b401db09490076c13d401db02cb050f403060a9200c1838680306165600c1867280306098e00c1826b80306088e00c1826c80306076200c184da80306096200c1825a8030609de00c1864280306099200c1857380306097600c1825b8030609e200c1826d80306014a00c1866780306014e00c1818480306074200c181ce80306131600c1807580306092600c18076803060cbe00c1823180306197200c183bc80306026200c1807180306018200f781058269201db0b2b0076c135c01db04470076c321401db02db0076c10cc01db056b0076c107401db022f0076c0a7401db0b350076c094c01db0bcd0076c2e6c01db01f90076c084401db02a10076c080c0f3100eb82ab803ae087a00eb8229803ae08be00eb82438197a00a305490028c1c3400a300090028c136c00a30ce50028c131c00a30b2b0028c135c00a304d90028c27ec00a30ae70028c000c00a300a50028c333c00a300a70028c028c00a303b10028c0ed400a309b50028c0c2400a3052d0028c0b6c00a300510075c13bc01d704b50075c12c401d7001f0075c267c01d708d50075c10dc01d704150075c03ac01db0b9d0076c30bc01db00d90076c10f401db04550076c2a5401db09170076c2a4401db06590076c317c01db0bbf0076c15ac01db02390076c072401db00d50076c086401db0409033a40366165600d9826b80366000600d9826c80366076a00d981d880366136a00d9827780366096a00d9825880366133e00d9846a80366086e00d9818480366014a00d986678036605b600d9805180366014e00d98672803660a9200d9838680366098e00d984fd80366001200d9826d803660a5a00d9800f8036601d600d985ce80366185e00d9820a8036618c600d9836780366186200d98611803660fde00d9804a803661af600d9846e80366058e00d980e180366004e00d984c5803661af200d98467803660e9e00d980da80366144a00d982ea8036606ba00d9853e80366059600d9806c803b60afe0a848075c105401d704370075c30c401d7027d0075c328c01d70c2b0075c12a401d709eb0075c06d401d700270075c114401d708dd0075c26a401d7074f0075c161401d702e30075c0bcc01d7028b0075c1de401d701310075c21cc13fd00518672801460a920051838680146098e005185958014609b2005181d88014605b600518028803ae04fa00eb835f803ae03ae00eb8151803ae0b0a00eb8218803ae084a00eb82ee803ae041202268028c339400a305490028c1c3400a304c70028c2cac00a304d70028c136400a309fb0028c2b9c00a300030028c1db400a309b50028c12ec00a304b70028c12cc00a300a50028c333c00a300a30028c0ec400a303b50028c30c400a303090028c0b6c00a30b9d0028c014401d7042b0075c109401d700d70075c03ac01db05830076c0ffc01db00ef0076c12c401db00ed007bc12d401ef04f5007bc132401ef04b9007bc321401ef029f007bc08d401ef094b007bc335c01ef02e7007bc021401ef0ba1007bc110401ef0d87007bc035401ef08e5007bc13dc01ef0589007bc0b2c01ef0757007bc1f8c01ef006903f0403be133e00ef86178235201db005f0076c2cac01db00eb0076c160c01db02b90076c0b6c01db04d70076c136401db03b10076c339401db05490076c1c3401db04c70076c27ec01db00510076c035c01db04250076c10ac01db00a50076c333c01db0b9d0076c002401db04db0076c2b9c01db00030076c26d401db04bb0076c12dc01db04b30076c1dac01db08c90076c1da401db00a70076c028c01db0c310076c0e6c01db03990076c12c401db04b50076c13d401db04b90076c300c01db094b0076c022c01db04f70076c08bc01db09850076c035401db021b0076c0b4c01db0c090076c0b1c01db01cf0076c072401db084103f04022e0962008b827a8022e0ad6008b83ab8022e02d2008b84db8022e034a008a8075c0b6c01d70b2b0075c135c01d704d90075c0ec401d70ce50075c152401d7070d0075c131c01d709fb0075c014401d700d70075c11cc01d704310075c029401d70ccf0075c2e7401d700090075c136c01d70ae70075c000c01d709b50075c12ec01d704b70075c12cc01d700a70075c028c01d703b50075c0c2401d703a10075c0e7401d705570075c039401d704b10075c12d401d704f50075c12e401d700eb0076c08d401db02430076c090401db02330076c08bc01db04c90076c309c01db072b0076c13dc01db005f0076c038c01db098b0076c1d5c01db09190076c1de401db0d7b0076c037c01db02ef0076c0a2c01db05a10076c304c01db07e30076c005c0fc1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x30060c2cac018304d90060c26d4018304bb0060c12dc018304b30060c1dac018308c90060c0144018304d70060c029401830ccf0060c2e74018304430060c112c01830b0d0060c1394018303b50060c030401af024b006bc090c01af08db006bc035c01d701ef03a94035e165600d7826c8035e076200d784da8035e000600d780288035e088600d7826b8035e089600d785868035e11aa00d782588035e096a00d782778035e0a9200d783868035e19ca00d782638035e088e00d786428035e099200d7802f8035e097200d783b48035e097600d7825b8035e096600d783b58035e119200d782728035e131a00d785738035e09e200d7817d8035e001200d7826d8035e13f600d780528035e199e) (ReplayFast.packedGroup 2 0x35e085a00d785958035e09b200d781d88035e136a00d7825a8035e09de00d7802f8035e097200d783b48035e131a00d780018035e097600d7825b8035e096600d781da8035e09ae00d781258035e11b600d780f78035e03ba00d783a98035e138e00d7807b813d20183))))
def a18 : List (Nat × Nat) := [(40,0x1ac42000f606702b413a03d), (69,0xc6c5d10e282b815008003f81e40bc04f01f00e006e032), (96,0x35884001b40ce056827412803d), (107,0x6b12fc95f819c0ad050827412a07f03c81d807a029), (108,0x358840019c0c905d02b413a03d), (119,0x2e8035c18a0c105c0214038018), (123,0x6b132e955019c07f03c81d80bc03d01780a403e011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d867d80136056a004d81568013609b2004d8127801360492004d8122801360006004d805280136199e004d8053801360146004d81d880136136a004d8184801360a5a004d81cd801360732004d816d8013611aa004d820a80136009a00d182c480346161a00d1833880346058e00d1820380346131600d184c380346011200d180288034615ce00d184fd80346036a00d1839580346137600d184a38034609de00d1833a80346173a00d1843581b32011303070044c15ac011301690044c022401a301a50068c05dc01a3092f064c401360006004d846a801361656004d826b8013619ca004d82a4801360e1a004d8263801360012004d8159801360ef2004d815a801360e9e004d82978013619f6004d826c80136049e004d8158801360492004d812280136014a004d866780136014e004d8051801361862004d818480136060e004d81d0801360736004d81cc8013605c6004d8026803460ad600d180b480346101200d184c08034602f200d180bb80346011200d18163803460d4e00d18330803460fde00d182dc80346088200d184ca80346119e00d1808780346161600d182988034610be00d181e881baa009b02e30026c2cac009b04d70026c3394009b05490026c1c34009b04c70026c0024009b02b30026c1de4009b02b50026c1d3c009b052f0026c33ec009b02ad0026c1364009b024f0026c0ac4009b02490026c0294009b0ccf0026c029c009b03b10026c30c4009b09b50026c14b4009b03a10026c0e6c009b00510026c27ec009b00d70026c1b3c009b04ef0026c013401a304bd0068c12d401a3001f0068c04c401a307cb0068c034415a100d785958035e09ae00d786728035e09b200d782968035e014a00d786678035e00a200d784fd8035e014e00d780518035e061200d784938035e17fa00d785ce8035e160200d783668035e185e00d7821e8035e182e04b88028c2cac00a309b50028c12ec00a306d70028c29c400a30bfd027b40026000600098672800260a920009838680026098e000985958002609b2000984da8002609760009825b8002609ae0009805280026199e00098053800260146000981d880026076a0009861880026061200098296800260742000981cd8002607320009816d80026001200518279801460dae0051853880146133e0051846a80146096a0051806080146086e0051820a8014617fa005185ce8014601de0051827b8014611f6005180288035e01ae00d984bd80366095200d98457803660e9e00d981728036601b200e7817f8039e053e00e782648039e01ce00ed8586803b60fde00ed8171803b6178600ed84a1803b609b600ed8064803b602d205308073c0b1c01cf04450073c070c01cf05c30073c233c01cf04db0073c05a401cf0b0b0073c0694011100d9816d8036619ca00d982a4803660e1a00d9826380366165600d9826c80366136a00d980048036614e200d9826b80366000600d981da80366097600d9825b803660a5a00d9827980366133e00d980608036611aa00d981d080366014600d9805380366014a00d9866780366061200d985ce80366086e00d98077803660dae00d985fe8036609ee00d981cd80366076200d9825a8036600a200d9806b80366095200d9862f80366057a00d9828980366058200d984bd803660e9e00d9845780366097200d9820a803660ed600d9846580366095e00d9863180366186200d981ce80366152a00d9821e80366120e00d9861180366160200d980d980366058e00d9846e803660d6200d98643803660d8e00d985128036618f200d9853e814fa01af00c1006bc2e7401af0415006bc10dc01af0549006bc1c3401af0c31006bc074c01af01d5006bc2ef401af08cf006bc262c01af0c85006bc071c01af04c9006bc2c3401af02e3006bc09d401af0bc3006bc1d3c01af04db006bc043c01af0169006bc290c01af0913006bc0b9401af02ff02de401460612005184cf801460182005185ce8014611aa0051821b8014601de0051820a801460a92005183868014608e6005182388014609b6005180288035e03a600d780ea8035e177a00d784678035e131600d786428035e1af600d780e38035e099200d7821e8035e161a00d780b48035e050200d781718035e04ea00d7846f8035e0c5a00d783a78035e04d600d780d68035e021e00d782c28035e05fe047c8028c11cc00a304250028c12a400a305130028c241c00a302ab0028c071c00a30bf90028c104c1315000980018002619ca000982a4800260e1a000982638002616560009826c800260762000981da80026136a0009826b8002605b6000980048014600a200d781218035e133e00d782588035e096a00d782778035e0d7e00d780eb8035e054600d782128361a00a302db0028c339400a305490028c1c3400a304c70028c2cac00a303090028c002400a3027d0028c245c00a3043f0028c135c00a304d90028c27ec00a300a50028c333c00a300c10028c036400a30051006bc201c176500c1813e803060d7e00c180eb80306086205de8028c0b6c00a30ce50028c152400a3070d0028c131c00a30b2b0028c0c2400a300090028c09f400a309170028c135c00a304d90028c27ec00a300a50028c333c00a300d90028c10f400a3080704a64002600a20009817d800260a920009838680026001200c1826d80306165600c1826b8030609b200c1857380306000600c1867280306098e00c184da80306097600c1825b80306096600c183b580306119200c183b480306014a00c1866780306014e00c1805180306076200c1829680306074200c181cd8030605b600c185ce80306088e00c1822180306089600c185868030611aa00c1827280306096200c1827880306131a00c1825a80306097200c1827780306190a00c182648030600be00c180608035e085200d7806b8039e017e00e783f08039e01d600e7816c8039e180600e7807b8039e0c1a00e783a98039e035a00e78073803b60c2200ed809881de201d704b10075c13d401d70c530075c08c404a5) (ReplayFast.packedGroup 3 0xb2b0068c136401a303b10068c26d401a3004d0068c12c401a304b50068c13bc01a304bb0068c13dc01a3041d0068c135c01a30ce50068c152401a3070d0068c002401a30cfb0068c12dc01a3052d0068c13cc01a3005f0068c029401a30ccf0068c131c01a302b10068c029c01a302ad0068c0acc01a300a30068c12e401a30c170068c1de401a3052f0068c027c01a301310068c0ad401a3074f0068c092401a302450068c30c401a303070068c0e7401a3039b0068c2cd401a3044b0068c0b4c01a30cd10068c186c01a30c030068c067c01a301610068c047c01a308610068c217c12fd004d85958013609ae004d8672801360a92004d838680136098e004d8004801360566004d82978013619ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4ef0068c135c01a304bb0068c12dc01a3052d0068c027c01a30ce50068c152401a3070d0068c131c01a300090068c0acc01a307790068c14bc01a302490068c091401a300a50068c333c01a300a70068c0b6c01a304f70068c107401a300d70068c2e7401a30b350068c034401b302d3006cc086c01b302fb05874035e03ae00d78151835da01a3) (ReplayFast.packedGroup 0 0x68c2cac01a304d90068c0ec401a309b50068c013401a304b10068c12d401a3))))
def a19 : List (Nat × Nat) := [(4,0x6b1080033813a03d), (38,0x6b12e8033813a03d), (40,0x1a80c1056028013a09902080f406c02c), (68,0x6b10e283f81e00e004001fc0f203e01c00dc064016), (96,0x4001fa0db05e02ec14009d), (104,0x6b1067027407a036), (107,0x7e836c1820bc05d82dc13a03a), (117,0xc6c5d108003041780bb05c028005c02c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17800b8037e1aee00df83ef8037e05ae00df81018037e03fe00df815a8037e056600df81658037e09ea00df83a78037e0ef200df860b8037e180600df85108037e021e00df85cd8037e0dba00df85278037e156a00df826f8037e038a00df82c18262a01b30437006cc1db401b30549006cc2cac01b30309006cc0e8401b3039d006cc0b6c01b301c9006cc2cd401b3021b006cc2ad401b302d3006cc0bec01b30b0f006cc20b401b309f7006cc1de401b30129006cc212401b30211006cc126c01b3049506484005e16560017826c8005e136a0017825d8005e096e001782598005e0012001781da8005e09ae001781d88005e119a001782588005e096a001782778005e008e0017827b8005e045e001782968005e09e6001780018005e0fba001786458005e0fce0017816d8005e0612001786728005e0a92001783868005e098e0017803a8005e014a001786678005e009a001781818005e083a0017825c8005e086e0017804f8005e0146001786188005e087e001781518005e12fa001783cb8005e152a001786bb8005e0fbe0017816b8005e0406001785cd8005e19a6001781658005e156a001786018005e002e00d981638036612ea00d98039817fa01a301c90068c110c04350075821b801d608e200758158801d60bce0075802f801d61786007584d8801d60b0e00758226835da00bf02b1002fc128400bf0d7305cd4011e16560047826c8011e0762004784da8011e076a004780048011e119a004782588011e096a004782778011e09ae004780018011e09760047825b8011e0966004783ee8011e086e004782968011e09e6004786728011e0a92004783868011e098e004781848011e008e005f82978017e09b6005f82388017e0bce005f802f801d60942007586b982e6a00bf0009002fc2cac00bf04d9002fc0ed400bf09b5002fc12ec00bf04b7002fc12cc00bf02db002fc135c00bf0ce5002fc152400bf070d002fc131c00bf0003002fc1f7400bf052d002fc233400bf04f3002fc2b9c00bf03b1002fc12c400bf04b5002fc13bc00bf0047002fc14bc00bf04db002fc10dc00bf00a5002fc333c00bf0be3002fc321400bf005f003ac01d401a307df0068c322c01a307e70068c132401a304b90068c1db401a300a70068c028c01a30c310068c0c2401a302e30068c09ec01a309b10068c09e401a3066f0068c2a5401a3074f0068c251401a30bf70068c335c01a3010f0068c360401a3050d0068c06a4131100758238801d6086e00758184801d6159e007585f3801d6042200758425801d61786007584d8801d603b2007582df801d6040e0950802fc152400bf070d002fc2cac00bf0ce5002fc131c00bf04d7002fc136400bf03b1002fc26d400bf03b5002fc002400bf08cd002fc12c400bf04b5002fc13bc00bf0003002fc12ec00bf04b7002fc12cc00bf07dd002fc10dc00bf00a5002fc333c00bf0047002fc14bc00bf02db002fc136c00bf0be3002fc321400bf04c9002fc15ac00bf04b9002fc14b400bf04f3002fc2b9c00bf00a3002fc0e7400bf039b002fc0e6400bf0243002fc08c400bf0233002fc03ac00bf0757002fc1f7c00bf0c03002fc017c00eb001d003ac189400eb0a83003ac01d401a302fb0068c24fc01a302ef048e4017e1656005f826c8017e076a005f80048017e119a005f82588017e096a005f825c8017e0a92005f83868017e19ca005f82638017e09ae005f81d88017e136a005f82778017e0006005f825d8017e096e005f82598017e0fba005f821b8017e014a005f86678017e008e005f82978017e05b6005f826d8017e17c6005f86428017e0992005f82968017e0486005f80758017e1806005f81198017e0fbe005f82798017e15ce005f81188017e0eae005f82388017e0bce005f83b48017e0ed6005f84648017e09ce005f84c68017e013e005f80518017e073a005f836e8017e14fa005f853f8017e0ac6005f85cd8017e0c4a005f86b98017e00ea005f813d8017e101e04de8023c2cac008f056b0023c1364008f03b10023c26d4008f03b50023c0024008f08cd0023c12c4008f04b50023c13bc008f04b90023c135c008f04bb0023c12dc008f052d0023c13cc008f0ae70023c000c008f04b30023c1f74008f04370023c1da4008f076b0023c2324008f04e70023c2634008f05490023c1c34008f02db0023c011c00bf0235002fc090c00bf0231002fc08cc00bf0245002fc03ac00bf0757002fc1f7c00bf00df002fc158c00bf001d053e4011e16560047826c8011e0762004784da8011e076a004780048011e119a004782588011e096a004782778011e09720047826b8011e00060047825d8011e096e004782598011e0fba0047821b8011e0ed2004783b58011e1192004782738011e131a004782968011e013e004782798011e19ca004782a48011e0e1a004782638011e014a004786678011e06120047816d8011e009a004780b48011e008e005f83bc8017e0566005f81088017e1916005f824d8017e159e005f83f38017e0e9e005f80328017e0fbe005f80878017e01ee005f827a8017e176a09a48026c131c009b04c90026c33ec009b0c850026c2eec009b0ba106be4011e0262004785958011e0ad6004781d88011e136a004782588011e096a004782778011e15ce0047825d8011e014e004780528011e0146004781848011e060e004781d08011e073a004780b48011e164e004780718011e161e004780d68011e02f6004781058011e134a004780238013605ea004d8496801360c0a004d84308013607d207748004c3394001305490004c1c34001304c70004c2cac001304d90004c26d4001304bb0004c12dc001304d70004c029c001300a50004c028c001303b10004c0c240013052d0004c0e840013039d0004c0024009b02450026c33ec009b0ce70026c14bc009b02b30026c1de4009b004d002fc12c400bf04f3002fc027c00bf04b5002fc2b9c00bf0131002fc13bc00bf005f0068c034401b3056b006cc246401b300e3006cc0bd41349) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d70004c080c001301ff0004c262c00130b9b0004c13d400130cdd0004c2ad4001302990004c0b1c001301cb0004c309c001307df0004c364c0013001d0004c18240013007304ba4000e16560003826c8000e136a0003825d8000e096e000382598000e09ae000380528000e199e000380538000e0146000381d88000e076a000386188000e0612000386728000e0a5a000381d08000e05b6000382a48000e0e1a000382638000e0006000980048005e119a001783ee8005e0962001782798005e013e0017821b8005e096a0017825c8005e09de001780238005e09ee0017820e8005e045e001780268005e06060017803a8005e09b60017806c8005e173a001781518005e12fa001783cb8005e144e) (ReplayFast.packedGroup 2 0x4c000c00130b2b0004c1364001303b50004c2334001304b10004c12d4001304b90004c12f4001304e90004c13040013088f0004c23d4001308830004c135c001309b50004c12ec001304f70004c08bc0013041d0004c12dc0013052d0004c027c001304f30004c12cc001300a30004c0ec400130c310004c0b6c001307970004c289c0013))))
def a20 : List (Nat × Nat) := [(1,0x1ac419c03d), (4,0x36c19c0bb05c027007a036), (38,0xed61c506a030417c0bb04e01f80f803a), (47,0x3f41f20ea06c03141820b8), (58,0x1fa0f906283041780bb05b82b413203a), (104,0x6c835c17c0b805b82c8132036)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d80e3800f60922003d846a800f6007a004782f88011e00020047846e8011e03de004781078011e037205a48011c07540047020101164005e0012001780018005e16560017826c8005e136a0017825d8005e096e0017826b8005e014a001786678005e0762001782968005e05b60017820e8005e045e0017859a8005e002e002381638008e039e002380e48008e03a2002380118011e05b2004780298011e119e004782588011e09e60047825a8011e15ce0047825c8011e0cba0047847a8011e111e0047822b8011e1316004781008011a00a702db0029c2cac00a7052d0029c136400a704d70029c0ec400a700030029c008c00a702d30029c08bc00a7041d0029c26d400a704bb0029c12dc00a700a50029c333c00a700a30029c30c400a70ce50029c0e7c00a700530037c12d400df04b90037c12f400df08830037c23d400df088f0037c130400df04e90037c262c00df001d0037c0afc00df01d50037c08b400df02d70037c081400df02010037c1a6400df0bad0037c13cc00df006f0042c01cc010b06c70042c2354010b0a590042c1824010b08f70042c2364010b0c5b0042c07c401910053816d8014e1656005382968014e09b20053826b8014e0762005380018014e00460053816c8014e05a6005380528014e199e005380518014e1862005381848014e060e005381cd8014e09620053836b8014e11aa005385738014e0cba005382298014e08ae005380238014e05ae005381008014e1316005383778014e0b06005383548014e082e005382008014e18360053800e8014e0d32005383ae8014e00de005380398014e0596005386638014e0d5a08f68023c08bc008f041d0023c0c24008f09e70023c08b4008f01d50023c262c008f05830023c1aa4008f05e90023c1c2c008f0bfb0023c0844008f02a902c64008e045e002384da8008e0976002381848008e00460047825c8011e096a004783658011e0ea20047836b8011e03fe004780fd8011e134a004784998011e13ce0047823682e6a0047041d0011c23d40047088f0011c262c004701d50011c08b4004702010011c2f44004704f5036b4005e16560017826b8005e045e0017820e8005e166a001780048005e010a001781708005e00060017826c8005e136a0017825d8005e096e001781d88005e076a001781848005e060e001782968005e05b60017810d8005e156a0017817d8005e08860017814d8005e052a001785868005e002e002382798008e0dae0023846a8008e01da0023825a8008e09720023847a8008e111e002385cd8008e05e2002380118011e09ea004785998011e03f2004781168011e03aa098a8011c000c0047052d0011c1b5c004704b50011c12e4004704bd0011c13a4004704c10011c2cac004700b30011c223c0047089b0011c2254004702d30011c1364004709b50011c12ec004704b70011c135c004700a70011c0294004700a30011c30c4004703a10011c0e7400470c270011c037c0047001d0011c2684004700470011c2104004706c70011c008c00a701f502564005e05a6001785958005e09ae001780428005e00060017826c8005e014e001780528005e0146001781da8005e0612001786728005e0a5a001781d08005e05b60017800b8014e05d60053844b8014e11ea005385478014e08ba0053822f8014e0a1e0053825c8014e0e5e0053825a8014e09620053846a8014e01ce005380768014e01be0053800e8014e0992005383f58014e13c2005383868014e11e200538029803de09da00f78312803de02ea0a188076c233c01db099d005f4039e0d9600e783a8827c201bf0111006fc007401bf014b006fc189401bf01a303064011e0a1e004783978011e0992004784f08011e0e4a00478094820b2002f02d3000bc2cac002f04d7000bc0214002f022f000bc1074002f04d9000bc0294002f0ccf000bc25ac002f00a3000bc0ec4002f0c31000bc14b4002f02db000bc2e6c002f02f1000bc080c002f09e7000bc08b4002f02ff000bc0a84002f02cb000bc074c002f01d5000bc2fcc002f098b000bc07e4002f00170023c12e4008f04b50023c1b2c008f04b10023c007c008f08cf0023c011c01bf072f006fc143c01bf06d3006cc00741b11004785958011e09ae0047826c8011e014e004780528011e1862004786728011e0742004781ce8011e1716004783f58011e09ba0047850f8011e13ee004784168011e02520722800bc3394002f04c7000bc1c34002f0003000bc130c002f0b2b000bc135c002f04d9000bc0294002f0ccf000bc029c002f00a3000bc30c4002f03a1000bc0e6c002f04bd000bc220c002f089b000bc29ac002f0ac9000bc1304002f04e9000bc1c94002f04c5000bc143c002f0b8b000bc1fac002f04dd000bc1c14002f04ab000bc06a4002f01ad000bc2a4c002f0611000bc1a3c002f04ed000bc049c002f04df000bc07c4002f0c0b0552400260006000985958002609b2000984da8002609760009825b8002609ae0009805280026199e0009805380026076a00098672800260a5a000981d080026073a000984668002609620009827980026013e0009825a8002609ee0009825c80026083a0009811780026097a0009844d8002611ea0009853580026098200098262800261716000980048005e173a0017859a8005e05a60017800b8011e04360047855a8011e05f60047814a8011e1736004781788011e0406004784f38011e0542004782638011e09ba004783928011e0252082c800bc000c002f0b2b000bc1364002f03b5000bc2334002f04b1000bc12d4002f04b9000bc12f4002f04e9000bc223c002f08f5000bc135c002f09b5000bc12ec002f04f7000bc08bc002f041d000bc12dc002f052d000bc13cc002f04b3000bc0294002f0ccf000bc028c002f03b1000bc30c4002f0ce5000bc0b6c002f02c7000bc073c002f044b000bc0744002f07df000bc3344002f098b000bc0074002f0201000bc08b4002f02cb000bc1244002f0073000bc1894002f0c01000bc052c0099) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3d8366800f60972003d8447800f605b6003d81d8800f60012003d8296800f6136a003d825d800f609ee003d836b800f60046003d84c5800f6097a003d8274800f61106003d800f800f60962003d8261800f60146003d81da800f61862003d8184800f6073e003d81cd800f60456003d8116800f60596003d80e9800f6119e003d801e8021601ee0085806480216007600858042803e601ca00f9846a803e609be00f98330803e6105200f980d782372019306cd0064c12e4019304bd0064c1304019304f70064c12c401930c310064c032401f30607007cc0b0c01f30019007cc007401f308dd007cc1b9401f3020f007cc06e401f30aeb02d8403de000600f7825e803de09d200f78260803de165600f78441803de09ae00f78672803de05ce00f78059803de116200f78642803de098e070c8064c30c40193024f0064c07c4019308e10064c1b9c019300190303402160d9a0085825c8021611ea008584da8021609760085827b80216096200858618802160612008580298021600de0085802380216049e008584708021600020085844c80216003205f88037c0b0400df01b90037c237400df089905014014e136a0053825d8014e09ee005382588014e1862005381268014e0422005381058014e041e005384708014e15b60053845c8014e000205f88023c219c008f0a730023c094c008f042d0023c0a94008f04690023c175c008f065b0023c09a4008f02af02c6400f6058e003d8205800f6080e) (ReplayFast.packedGroup 0 0x3d8595800f60006003d826b800f609b2003d8052800f6199e003d85ce800f6002e))))
def a21 : List (Nat × Nat) := [(4,0x19c0bb05c027007a036), (11,0x35c19c0bb05c02dc07a036), (17,0x5f02f01760b2056827411603a), (30,0xda06702f81760b805902a807a036), (35,0x3ec1c80da062830417c0bc05d82e01600ad055028013a08c), (41,0xe284401820be05c02d81620ad027810406c030014807c038019), (55,0x3581974ba01c508802b413a08d0278104052019), (108,0x39f1b0c38a06a02780f806002f014808003e01a), (111,0x8003f81d809e03e01800bc04c01f), (115,0x31a03b01820bb056829005c02c), (118,0x5d00e283781820bc05d827403c01c), (123,0xcba0ce05d817c07a01f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x6cd000ec12e4003b04bd000ec13a4003b0b2b000ec2254003b04d7000ec14b4003b04d9000ec26d4003b04bb000ec13dc003b001f000ec1b5c003b04b1000ec0294003b00a3000ec0ed4003b0c31000ec08d4003b0231000ec08cc003b06e5000ec233c003b0c27000ec03dc003b001d0067c014c019f08dd0067c01cc019f003b0067c22dc019f06090067c181c019f006d0053c2504014f08cb0053c12bc014f098d0532401ce111e00738261801ce061200738414801ce01f2007380728137a00a70b2b0029c136400a709b50029c12ec00a704d70029c08c400a706e50029c000c00a706cd0029c12e400a704bd0029c13a400a704f70029c12c400a702330029c233c00a7001d0029c03dc00a702350029c309c00a702410029c090c00a704c10029c143c00a7088f0029c226c00a7052d0029c1b5c00a70ae70029c007c00a700a70029c029400a700a30029c30c400a702db0029c06e400a70b850029c262c00a700530039c25d400e706250039c0b5c00e709310039c10b400e705d50039c175c00e702cb0039c0b9400e70ab30039c181c00e708a30039c138c00e700cf0039c047400e7019d0039c06c400e7048d0039c363400e705a30039c2e9c00e702dd0039c09bc00e708e302764014e0372005383668014e0972005384478014e097a005380398014e02c6005380908014e0c0e005381658014e0baa0053829d8014e085a005381728014e1566005385a48014e1146005382718014e05e6005380d88014e091a0053823c8014e0b46005381378014e04e20356801ec000c007b0b2b001ec135c007b04d9001ec0294007b0ccf001ec2e74007b0017001ec1b34007b04b9001ec12f4007b04e9001ec223c007b08f5001ec14b4007b09b5001ec12ec007b04f7001ec1b5c007b0ae7001ec007c007b04b1001ec0024007b00a3001ec0ec4007b03b5001ec30c4007b0309001ec0b6c007b0023001ec262c007b003d0029c0b5c00a701ff0029c080c00a706e50029c2e6c00a7001b0029c021400a700730029c01b400a700c90029c03dc00a706090029c181c00a702c70029c0b2c00a709070029c361c00a708d50029c014c01f7006f007dc03e401f708dd007dc238401f701ef007dc175401f7053b007dc10b401f702a7007dc2acc01f70b49007dc163401f702af032d403e6000200f9844c817e2019302db0064c2cac019304d70064c1364019303b10064c029401930ccf0064c000c019304b90064c223c019304bd0064c13a40193001b0064c23d4019300a70064c028c019303b50064c30c4019303090064c233c0193099d0064c03b4019301d30064c0734019300f30064c0b9c01930ba10064c02a4019309070064c309c019308dd0064c235401930899004e4006e003600c9800e8032611ba00c984678032603a600a88042c000c010b04bd0042c13a4010b0b2b0042c135c010b04d90042c0294010b00a30042c3394010b09d50042c25d4010b02f50042c3004010b0c270042c0a5c1ad1) (ReplayFast.packedGroup 4 0x98b0025c0aec009705d50025c0b04009701bd0025c17dc009708a30025c138c0097002f0025c013c009700cd0025c039400970d790025c28ec009705f10025c18540097072d0025c1ce4009703e70025c0b4c009708cb0025c12bc0097098d0025c14fc009700bd0025c0314009700c90025c19a40097004b033340316000600c58595803160d9a00c5825c80316097a00c5827480316113200c5800e803160a5a00c5826c80316136a00c5825d8031609ee00c5836b8031609ae00c5807b80316002200c58062803ee0dca00fb817a803ee041600fb80ff816ba00e700030039c12f400e704e90039c2cac00e704d70039c136400e700a50039c028c00e703b50039c30c400e702cb0039c074c00e708cf0039c03dc00e70073007dc00ec0c0d00cf82118033e084200cf80f78033e037200cf84988033e044605d48036c2cac00db00030036c12e400db088f0036c136400db03b50036c135c00db099d0036c032400db072b04c5400460006001183668004609720011825e8004609d20011859580046111e0011847a80046112a0011826b800460a5a0011826c80046136a0011825d8004609ee0011800f800460dae0011825880046014a00118667800460146001181da800461862001181848004619ca0011807b8004600e60011801d8004600da0011845b800460c120011830380046058e0011816580046014e00118483800461802001186138004611aa001182638004600220c84800ec000c003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1805180006076a0001861880006073a000181cd8000600960001812580006133e000180f880006133a000183fb8000601f20001800080046147600118373800460022002f84c5800be005e003b801d8013e009e00738066801ce0c2a00738396801ce0e72007381f3801ce0c0e0073815d801ce05a600738333801ce018a007381c18140200970b2b0025c135c009704d90025c029400970ccf0025c2e74009709b50025c12ec009704f70025c12c40097052d0025c1b5c0097001f0025c1b34009704b90025c01cc009700030025c12f4009704e90025c22640097001d0025c223c009708950025c0b84009703b50025c30c4009703090025c0e7c0097039d0025c0e6c009702db0025c1cac0097) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8dd0008c0004002300190008c0b0c002308cf0008c2674002300ed0008c074c00230097057240006000600018595800060d9a0001825c80006097a000182748000611320001826080006111e0001844a8000611060001826b800060a5a0001826c80006136a0001825d8000609ee0001800f800060dae0001825880006014a0001866780006173a) (ReplayFast.packedGroup 1 0x2304f70008c1b34002304b10008c1b5c002304b90008c12f4002304e90008c00740023003d0008c1084002304230008c033c0023))))))
def a22 : List (Nat × Nat) := [(0,0x36819c0bb05b029013a09401e80d802200e), (8,0xd606360e283681ae0d406703041780bb05c02d813a03d01d00d805801c), (13,0x2e803501820be05e02ec13a08402780e805e00f), (41,0x6702fc1760b604e824407a036), (54,0x31a97401ae0ce05f02ec15a09d04a00f405e01e), (66,0x32e84b81ce0d706702f817603d01780a805200e), (83,0x5d009701b808203e01800bc036017009004401c004), (100,0x18d4ba00d706702f817609d04380f405e01e), (103,0x3041780bb05982b413a091), (124,0x1ac0cba1c5088013c060029010006402200e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1767 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1767 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1767 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1767 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1767 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1767 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1767 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1767 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1767 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1767 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1767 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1767 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1767 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1767 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1767 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1767 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1767 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1767 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1767 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1767 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1767 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1767 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1767 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1767 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1767 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1767 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1767 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1767 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1767 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1767 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1767 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1767 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1767 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1767 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1767 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1767 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1767 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1767 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1767 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1767 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1767 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1767 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1767 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1767 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1767 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1767 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1767 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1767 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1767 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1767 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1767 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1767 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1767 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1767 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1767 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1767 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1767 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1767 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1767 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1767 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1767 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1767 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1767 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1767 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1767 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1767 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1767 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1767 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1767 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1767 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1767 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1767 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1767 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1767 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1767 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1767 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1767 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1767 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1767 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1767 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1767 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1767 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1767 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1767 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1767 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1767 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1767 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1767 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1767 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1767 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1767 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1767 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1767 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1767 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1767 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1767 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1767 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1767 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1767 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1767 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1767 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1767 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1767 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1767 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1767 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1767 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1767 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1767 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1767 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1767 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1767 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1767 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1767 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1767 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1767 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1767 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1767 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1767 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1767 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1767 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1767 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1767 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1767 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1767 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1767 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1767 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1767 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1767 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1767 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1767 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1767 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1767 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1767 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1767 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1767 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1767 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1767 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1767 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1767 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1767 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1767 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1767 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1767 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1767 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1767 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1767 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1767 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1767 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1767 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1767 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1767 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1767 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1767 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1767 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1767 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1767 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1767 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1767 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1767 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1767 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 23, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1767 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10263) : outRef i%2≠0 → outRef i/2<1767 ∧ newAt (outRef i/2)=i := by
  by_cases he0_80 : i<5120
  · by_cases he0_40 : i<2560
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
              · by_cases he38_39 : i<2496
                · have h := routePg38 ⟨i-2432,by omega⟩
                  rw [show 2432+(i-2432)=i by omega] at h
                  exact h
                · have h := routePg39 ⟨i-2496,by omega⟩
                  rw [show 2496+(i-2496)=i by omega] at h
                  exact h
    · by_cases he40_60 : i<3840
      · by_cases he40_50 : i<3200
        · by_cases he40_45 : i<2880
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
              · by_cases he43_44 : i<2816
                · have h := routePg43 ⟨i-2752,by omega⟩
                  rw [show 2752+(i-2752)=i by omega] at h
                  exact h
                · have h := routePg44 ⟨i-2816,by omega⟩
                  rw [show 2816+(i-2816)=i by omega] at h
                  exact h
          · by_cases he45_47 : i<3008
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · by_cases he48_49 : i<3136
                · have h := routePg48 ⟨i-3072,by omega⟩
                  rw [show 3072+(i-3072)=i by omega] at h
                  exact h
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
        · by_cases he50_55 : i<3520
          · by_cases he50_52 : i<3328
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
      · by_cases he60_70 : i<4480
        · by_cases he60_65 : i<4160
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
        · by_cases he70_75 : i<4800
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
  · by_cases he80_120 : i<7680
    · by_cases he80_100 : i<6400
      · by_cases he80_90 : i<5760
        · by_cases he80_85 : i<5440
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
              · by_cases he83_84 : i<5376
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
          · by_cases he85_87 : i<5568
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
            · by_cases he87_88 : i<5632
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
        · by_cases he90_95 : i<6080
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
              · by_cases he93_94 : i<6016
                · have h := routePg93 ⟨i-5952,by omega⟩
                  rw [show 5952+(i-5952)=i by omega] at h
                  exact h
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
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
              · by_cases he98_99 : i<6336
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
      · by_cases he100_110 : i<7040
        · by_cases he100_105 : i<6720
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
              · by_cases he108_109 : i<6976
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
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
    · by_cases he120_140 : i<8960
      · by_cases he120_130 : i<8320
        · by_cases he120_125 : i<8000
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
              · by_cases he123_124 : i<7936
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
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
        · by_cases he130_135 : i<8640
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
      · by_cases he140_150 : i<9600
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
        · by_cases he150_155 : i<9920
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
          · by_cases he155_158 : i<10112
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10263 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10263 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10263 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10263 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10263 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10263 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10263 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10263 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10263 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10263 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10263 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10263 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10263 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10263 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10263 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10263 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10263 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10263 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10263 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10263 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10263 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10263 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10263 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10263 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10263 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10263 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10263 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 39, newAt (1728+i.val)<10263 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1767) : newAt i<10263 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
