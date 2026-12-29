import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x65883030c08300062018765b5967060d961657ea24a87aa14a82a9fda7b29cfa6f4ef83bed6814fd4e8157e93e35c593eaa7ae9bc4928c77a7a89e2a6e8599a6e443849b03894999265a6e02fa084a9b70de4378a6d4a1c286c1fe1684594160c57715d834810bc1390ce82e30b881ca else (if page < 2 then 0xa95aa33a7cd7446e6ea55a8ca9c3583961e6dd9c46503940a508940b5092a4fa922a30a85e9f0a74a9c13adceb43ad4ecb3ad9ad668f9b4f6e49a393004c1230019e23031b6e224489722359d82241a2fa8be9c06aec56915a857115b45ab16a9ad96b19abd6af0444110d9656590441 else 0xa23a88d65e99856611982947193564f993765024f793f275093d25029d8a4f69f0a4fb9d3e7c35b5158d565a5bd8cc26199a365f29a3a108841e3bd91ee3748dce4d58e5245c916e35c90c642990ba42b90aa0698efa32e7d0df428c95f418c89f3f810203f7fbaa57a932a34a8aaa1b)) else (if page < 4 then 0xa5a299aa176969a67299ea0ba7dea53e7dd9fb277ca4e29869c8a988a41e6b6a3be98d98ce63fa2fa8bca4f2510943e8fc92b24bb92ae4b892aa4b7900240a8ffe8b88ff6407a4c28f3a2b28d485c1a9f6c0daf56c19b08843687da1de08da31608aa30a8c17ff2876a1b1f63a255f60 else (if page < 5 then 0x2bbcabd24c0918245c8ed1a8c6971a3c68719ac66a19a464318cc63218845bc62ae8686551d0273ddcdd7365cbb72ddca371cdc657175c53711dc2e7009bbc6e9db9c6e29b776d65b2869259ee60d56924d0927c48ed1093b48c86305ca3f26dc5ae11203940c202210632856a59e85c else 0x54ed53a424c158248c8f323988e50dec3420cfc33c080c1d207401cd05d415a0504136aa75a1a67099c166a59a8669999b5a81566558d5474e9d3a64e953954e2d38a4ddd3764d8d2bb45f117b45e515038f4e3c38b8e21387ce143848df534c4d1a3454d143430d0a3418d0532ecaf0))) else (if page < 9 then (if page < 7 then 0x9ed63e7989a3d09e923e69d123db9d0e2fc964658d9e9a7a19cb25838bca2eb810603e7d11f167b09e7a79b9b5672cdca749e127b49e9103441d105428597465cd9723210c8132099ff28f8a3b28f1b6f664d96c65ac93b04717954c956f75a14bf748655c342989b04281691427d53c else (if page < 8 then 0x7159c5501a99d07329cd6a0c9a9d7405cf2aa66a93aa32a8baa22a87aa1aa85aa12a83aa0aa7f00fdf8c8d457109e0e818a3b28bb3c4cef206f68aa3e499d6a5f29a0a3328ca9706983963a889a222887a5d294ba31a33c8cea92f8be6885a212883a47e91b79564a0921e807927e492 else 0x9c4670f9e5df8aa09282684a5d277c3666a833df99a5467807b700a26b6133caa5d9c441a163519997998df80ab6a6175a9aaa88198d9a43aa41e5d3968d3800e20c93a76a8e8bf48cb23548da0084020006801726355b24ead2e446956e96fd1ab434dcb20706db8f6e39b476d19a2c)) else (if page < 11 then (if page < 10 then 0x920df047be29193c314db1d04bab21189435db0a3a7f359bf5e24524013cf903e682ab0aa166859dd7d85f684c0136c537094022d0e8427909c9eb87ad1f8f7e35f8e8b360a4828e4c18c6a54809fa8017e89fac86a20ea6e764238d263480ca68ce84b29099c304097f29f85951a70d else 0xd741f124faa981b697ca69d64896cb9b3b11024049bf04f86b2e47808e84f930404dc95157dc8d802e57b89b384d69a2d68b92e6469dab66e416eb56d13ad6749b3544d4b666cb57814e320a57b79f487a750c20a1c39f9bd262f909a8809aa01e9903a5a69f520b68dddeaa0c86851) else (if page < 12 then 0x120972719e20b705f1fbf760c7ba1c75acc0a6234470226603b0ea91410c93f09010fe0b306b944d99be6845bf20b39ace6ce80cc0b902cd82b24fd66d59b65e2093c8c084651c7c8f25ef6a952064084919c2cf02963610eedc071eb40ca00f090a6b9408800c44638b3e0ec97ed042 else 0x3ace4b912400b03db0f6a60657ee1609c0d2f78f383bf8bb00e6c4570fd0776207479f1e5c57d1c2a4f32794b860d7ca01134cc297eb4ec181dcd24569646679c51bba4023000ae1fa47d281008d89cef17f235f18505e32a20b0d3280a6c8f2d3a84ea68e9411826c142cfe7133c49d)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x3910d3922e4ffa3fecdb19bb25068afa4ce9891a607609cae82c8255122cbaa46fcf833ac84d98d41ee45db44aba0848a5a4a689d9bd90d064cdc2f2292980063d5a260598177b8049a39298186054ea63dbd71859a4f3a6b09b5c16b55b564d127d8b0455d15bd41d9415e6470aa927 else (if page < 15 then 0x8d49651441024e0934530796e91a6ae50a83bf241a833a7ff7a5daa382a05113b3107d4fdcf12594c79d64f67f23e4418915c9c04771c0919dd408c21204bfa5f8085199d4080d048b83c21b363c14ead50245263e661a33c1e772054ca646024d331ae8a483908e332c89b2c2c71a29 else 0x98a68150dc905a1f54d3b93013ec63728b68195aca8b3a45692e96e0630df08734a3656f608ba92c809303405359901d397e8df4e8301b698b113e63d7e69d8eedd91329a0064ebca6d3294e1a4e652d58e05b787badd7ca0308e474323077e4e0dd62ee0505ee17d06cf44c200dd7d5)) else (if page < 17 then 0xaa6e7771e0577217a230112263fe51058072021d38a4e993b1990ea428e5b6408de0dba33e35a8b91ab36d691556ac818b3d99ccf3bb4f854324c077ec97a02f8ea8fa5cddfb4dd63a716cc47d2314f601440efd03d40e41c680f23b68f955eec46b2f88f721cd0ee6592d64c9d59d51 else (if page < 18 then 0x91c80aa70a542a153542d314e5078db16d1059a4680e646b71a78c3b9d91e049df68db78bde2e9c0a7656999d1e743a92a79425f39f3a3a26a115b692da0c28b2240991a8033a61e72b8afde52772e91795062d077be761a3da339a02dc77a40dca5a5c68f7944e93b9432913a5c1077 else 0x80141451ef856e15c055a02ba45871d16db6a6da9c1cad72d1ae093d3db4f11123ccb370b5ad013e9472971a7c00c35aaca20a69844227e77939f89a0ee6fe1ef1a9382a9a4d9bb9ab19f24ebfa9f46be7e69ea8a9f20079ca4113112e69b520e2d55b6942c91d852d84edaa427f2479))) else (if page < 22 then (if page < 20 then 0x2a187ae0b68ba85601d3a9fcdf9b927557791859712335cad56dc48133bcf017551a706f95b5b8d166b84ff541a5e6dd789d2cc062e7a34b682d3f162e147a1150a4384ea61356e97a87775cde01bd6ca328649b9151121119e38222855559238b9c047542044885cb59b4ec60b41df5 else (if page < 21 then 0x86b9dea020449464b86a734c246ba5f64906fc25df21323d60adc7376ab99d703091f75e8d48298a27c67a9d7a46ab5bdb021d80473985c92c7817001e08f16a5c46134d820955fc48675e4b9b3c19cc37ad8f188cda3ef0b007121c95a59329d58b5a29d59295e89f7b7d970739d7ef else 0x51623697bece13025e37c6bed3b38b4810e77d9dd6762e2c60271ea1761634194058bf94c0a0b3159f382274f503d49f7a3de5d5f8af27ef8ee08be7f019b00635eca5e85bdc1d147a420fd9757760b1d7540f685a38f803e59b1e6aa469f15045050c267cf14324639ac592d8e22916)) else (if page < 24 then (if page < 23 then 0xf44fc33e14613970e4e13d84b331d145201e68a0930e4f56f921403ebc08622fd40f405453c501cebb39da7535fd64183ae00fa3a018ae91c67423d9dce29d1e5203a7cc249da181a606ded15fb4add4ac48c02fb4b7d3ac0bdf04465003ab8ed09d385393ae437a3bde7520160001 else 0x3bc5e234fa410fa0f8b238ec1e3e5bb80a48eae4fa93e67462c7c8b15bc18b320a083c1fb808a023ce439d8008e6f49a0d66823f25d795d064c5f0f7e2e74d92fc9c25875a859d605666a9d7ec793276c733a74951701722ee44ee99917b75ed24b05ed94595ec964614b9e2977b4f94) else (if page < 25 then 0x78f5e219efe7b76adc89e56923a09ee27b9683844a150c8272fd4e6d5eb53c51a1154e045269177ad8055a3c8b062c47f03f9592f51dde5e591c87c21359ab0281e3c5da915866ce5de66b1e22668489c66c93b719741189c00688a9faa80933c0b37aacf8202d06605bca3f46a49cfb else 0x2a9e19785d751d13b91750851607046c113ddc91dcc4a62ee981137c17ff116de390dbc0d320be35e1e9883d0bb47dd20a40d41279a6b78807af22802d3031ddd966b63631e300d2034544063807433671d8a4148e85)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x11e406f0b3849caa08f85aa0aa822172a82aa08e8b1e66a82aa0aa82aa084a4aa0aa821e6c83b2cf581b11f4894604085e5170f7e5196a821ed9dee12b88401ed58dc2194aeb1e684ac5180838916468211dd80f159c8662bb00c85ffea8200008614d3ddcf7e38f9d218147d20f947e else (if page < 2 then 0xaa0aa82538aa82113a742aa0aa82aa0aa82aa0aa82aa0aa822176a8221a545faa0aa82aa0aa821cfea82aa0aa82aa0aa82aa0aa823e1aa822192a82aa0a49002d461d1a3883715ac4afaa0981caa098bfaa080d43e384639886a82aa098ac01e808d6a52a8215be4a503c409aaa0aa82 else 0x20caa82aa0aa82aa0aa82aa0aa82aa0aa82aa087b2aa0aa82aa0aa82aa0aa82666c566aa0889708f04925e66a8212aaa82aa0aa82aa08a7012caa82aa0aa82aa0aa82aa0aa82aa09e33aa08490aa0aa82aa0aa82aa0aa821995933aa09372aa088391226a827742a8219a2a82aa0aa82)) else (if page < 4 then 0xaa0aa8211eea82aa0aa82aa0aa82aa084b1aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa821342a82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa087b0aa0aa82aa09cc7aa0aa82210885faa0aa826b2aa82aa0aa82aa0aa8229b99af else (if page < 5 then 0xaa0aa82aa0aa8211e04936972a82aa0aa822bdaa82aa0aa82aa0aa82aa08669aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa084a2aa0aa82aa0aa82aa0aa82 else 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82))) else (if page < 9 then (if page < 7 then 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa088ccaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa082d40b42a82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa08a7aaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82 else (if page < 8 then 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa8282a6a82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82 else 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82)) else (if page < 11 then (if page < 10 then 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82 else 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82) else (if page < 12 then 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82 else 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa09d18aa0aa82)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82 else (if page < 15 then 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82 else 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82)) else (if page < 17 then 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82 else (if page < 18 then 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82 else 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82))) else (if page < 22 then (if page < 20 then 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82 else (if page < 21 then 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82 else 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82)) else (if page < 24 then (if page < 23 then 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82 else 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82) else (if page < 25 then 0xaa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82 else 0x2a8230f6a82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82aa0aa82)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x5d026812c08ba4092045004d902481140132408e045004e2819408a005c502a811400b8a06502a8117140aa04d022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847e82119a084468008002080f80780380180082800c0040010407803801800830408203f01cff02080fc05f0407e02f00fff02080fc06f0407e037017ff02080fc0770407e03b017cec23f3b088ce817407a01f00f00760320157b01d80ac0373708fcd816c03e01c00dc06402600b4bc223780ac04e00f968446d015809401bac07602f015f602f015802f580bc05a02bec05e02d015ca42234809c04a009dc05e027003c7c2236c03e01b005f601f00d802e32111ae01f00c805f700f806402ff00c805c00fbc09e02f007cf017807c01f3c05e011007cf00f804401f7807c02200ff804401e00ba204d0088036d008803400b3402200d005c900c804401348064022009c8044012007,0xacf0aa10a730a450a1709e809b9098a095b092c08fd08ce08b808a2088c08760860084a0834081e07ba0756072706f906cb069d066f0641061305fd05e705830555053f04db04c5049804820455042703fa03cc039f0389035c032f031902eb02be02a8027a024d022101f301c501970169013c011000e200b500870059002c0000) else (if page < 2 then (0x17d0b0df42837d08fff03e81ec077fc0fa07b02dde42c3790a0de4223fc0ee05701bff03c81dc06ffc0f207702bff03c81dc0cffc0de04f017ef033813c05ffc0de067017ef035813c05ffc0de06b017da42b3610a7d8428361097d8423f6108cd84223fc0be04f00fdf02b813c03f7c0b604f00fff030817c03f840be04f00fff030817c09ff40c205d026fd03081740abf40c205d02de102e816c09be40b204900cf90308164033840b204900cf90308164093840b205700cf903081640af840a204d008e1028813c0234409e049008e1028813c0934409e04d008e1028813c09b4f0a0d3c223840be051027d380dc05e028013c09404600753819c05e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460076781bc09e00fcf02f813c01f9e06f02f813f3c0de051027e7817c0a204fde05f028813f6813408a00dba04d02280376814409a045ba05102681166812c08a00d,0xaf50adf0ac90ab30a850a570a410a2b0a1509e709b9098b095d092f090108d308a508770861084b0835081f080907f307dd07af07810753072506f706c9069b066d063f061105e305b505870559052b04fd04cf04a104730445041703e903d303bd038f032b02c7026301ff01d001a101720143011400e600b8008a005c002e0000) else (0xe7067832418fae0cf064831f9418a085022f2835418a045d5066831408baa0c90628116000c105f02f01700b00506082c4142041c105c82c4083820bf05081070417e0b1020ff82fc16e09fff05f82ec13ffe0bf05d82defc1760b704fff830417e09fff06082fc16f820bf05b827ffc1820bf05de082fc17609fc105f82ec16ffe0fb05f82eef81780bb05902a813403abe05c02dc1640a604b00dbd817c0b805b82c812c036f705f82dc14f7e0b7053825fc41820b1054f883041620adf105882b4153e20ed05882b7b415a0ab046d882b415608de10608284133c20c105082778414209d04ce0828413a099e1060828413fc20a104f82678414209f04ee0828413e09da104f82741337e0bb04f826e8413e09d04ded82ec13a09bdb04f82741377609f04e826e7c13a09b045f08364142099d705b827c12fae09f04b821edc13e097043eb82dc132097d704c825c10fae09f04c825e7c132097043e6827411a08bad04e8234117920a904c8226fe161bf853efe141bf84eefe12f,0xbe00bb10b820b530b240af50ac60a6f0a400a1109e209b309840955092608f708c80899086a083b080c07dd07ae0758070206ac067d064e061f05f005c1059205630534050504d604a704780449041a03eb03bc038d035e032f030002d102a202730244021501e601b701880159012a00fb00cc009d006e00580042002c00160000))) else (if page < 4 then (0x2020fd0788386020fd07c83c6020ff0788306020ff0788386020ff07c83c6020ff07e83c7fc1f60f705fff83ec1b60bbff07d83ac1b7fa0fb06d82effc1fa0fb05dff83e41ee0b7ff07c83dc1affe0f907b839e020f107482c6020f107683a7fc1e20ef067fe83c41da0adfd07883b419bfa0f107683afc41d20c9054fc83c41d20a9f907883a4193e20e90738327841be0dd06cff837c19e09fe106f833c13ffe0e106f833ff41ba0cd04efe83841ba09de106e833413bfa0dd06d8277741b60cd04ef083741b609df906c8324133f20e106c8267841b20c904cfc83841b20c9d906b8324133c20d906b8267e41c20d906bf883841a20cff1068833c193e20d10678337b81bc0d0067832818c08eee06f034019e0ca063013b7c19e0c7027e7832c11e04fdf067832c09fbe0d1067813fb419a0c5046f6837419a0c5dd066832c18bb60cf065822fac1b60cf065e7833419608beb0678334197b60cf066832fa41920c5044f483641920c5d9064831c18bae0cf063821f9c1ae0cf063e7832418e087,0xc160be60bb60b860b560b260af60ac70a980a690a3a0a0b09dc09ad097e094e091e08ef08c0089108620833080407d507a607770748071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870458042903fa03a4034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0xcc064026009804800c6702b813004e0170063e0190078024004ee815803a016004ed8158036016004fe013007800c004f801200730300043f819809003f0130021f80c804801f0090010cc06402400980480087002e812006001d00433017409002600e8021900ba0480120074010c8056024009002c0086602a012004c01400432015009002400a0021c0090030008c021c0090030004c0219e0c5060813c08a041e283138a044ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05ddb02dec81675c0afaa055d1028e68137240937e03fb901cd680b6ac05752029a7013cf807e6c037320199700bca80563c01f1a00d8b005c480261c00f0a0058083c41c20c18083e41e20e18083f41e20c1,0x91408cb08820846080a07ce07920756070d06c4067b063205e905a00557050e04c50489044d040403ee03d803c303ae03990384036f035a03450330031b030602f102dc02c702b2029d02880273025e02490234021f020a01f501e001cb01b601a1018c01770162014d01380123010e00f900e400cf00ba00a50090006000300000) else (0x39019f6037019da029012e402a005cc027b009dc0275009d601b005cb006802eb006802f600d005ce017003c7004801e7004801ee009003c501280162805400b1401a0058a009002f6a3abfc03801980780300133f01c00c803e0180091f00e006401e00c0048fe06603200fc04c0247e033019007c0260123e01980c803c0130091c00cc0640180098048cc06402e809804801d70033016c06002600db301900b6026012006d980ba05b0130074036fe07e02b80fc07c0177f03e015c07e03c00bbf01f00ae03e01e005df00e005701e00c002efc06702b80f804e0177c033815c07802700bb381900ae027012005d980c8057013009002efe05d02b80fc03a01766032015804c02400b3801900a803001200519c0c80540138090028cc06402a00980480147f02b815007e01700a3f81f009e03f01e003df80f804f01f00f001ef807002780f006000f7f033013c07e026007be019809e03c013003d9c0c804f013809001ecc064027809804800f7002d813c06001b007bf81f809c03f01f0039fc0ce04e01f809c01cfe06602700fc04c00e7c03301380780260073f819009c03f0120039f00c804e01e009001cce064027009c04800e66032013804c02400733015009c02600a00399c0c804c0138090018,0xe9a0e870e670e470e280e150e030df10ddf0dbf0d9e0d7e0d5f0d3f0d1e0cfe0cdf0cbe0c9d0c7c0c5b0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 9 then (if page < 7 then (0x30417a0bbf905c8267e41720a9b90548267e41820b9c105c8267e41720b7b905b8267041720b7f504afa8296f414bea0b9bd05cdd82dc1675a0a9052ea827412b3a09904ad582341173608d045d3825c10f2e089043e2829410b8a08d042e2822410be40ea055fa07903af7039eb02580afd81ac057bc0d602bce047013f7033809f4819c04f9408a025ea065022ed03281174819408bec0b601bb604b00ddd02d806ee816c097dc0ae017ae04700bd902b805fb81640af640ae047ba055022d902a81179804e8806402a01300900450027d02080f6080f405b0407a03bf204101cc101c8066080e405304072037ea025f402be8097a80e79012fa033,0x7e207c0079e077c075a0738071606f406d206b0069b06860671065c06470625060305e105bf059d057b05590537051504f304d104b0048f047b045a0439041803f703d603b50394037303520331031002ef02ce02ad028c026b024a0229020801e701c601b2015b013a011900f800d700b6009500740060004d003a002600130000) else (if page < 8 then (0x3ab1cb41d406ae8071707501aaaa022810800a00268832e8320091da41f80f803e01e3b583e00f1c506703038a0c002776b07f01fbb583f00f9cf8e2fc08db7ac0d13ab8d0fa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698aff55010c0840030012e013e09d04c8258111b80c104e82681337e04001fc0fa06e02f00f80770007c83941b00c505c4001fe0f6073838419e0bee2839419bc50728326800c0040010407c03001050018008002080f007002f0105180cc056024011c00dc50668326c008003081780b805001071409a049fd07a8397f41f20f5fb075832fb41d60cbf7073829fdc1d20e7e50628297d41ca0c5ed0728317a41ca0c5e7072fd83741b7ba0db065fb835c12fb20d704bef83641afaa0c504afa835418bba0d5062ec835418bb60d5d706af203501980c80628213f417a09dbd0568277f41820bdc105e8276f417609d,0xa520a2009ee09af097d093e091908f608d308ae08890871085908410829081107f907e107c907b1079907810769072a06e106a5064105f705a0057d055a0503049f0455043203db03b80396037403520330030e02ec02ca02a802860264024f022d020b01e901c701a501830161013f011d010800f300aa00880066004400220000) else (0x2000f107703b01a00b08003c41dc0e806802c2000f907a03a01b00b8d805c02801320940444001fe0f6077037817d0007f83e81dc0de05f6f028013e09a04b023b2015009804802241098c0a604b0238110087fc07683a81c80cc0567602f01600ad05202336018209d04c8222000fd07d03b01b90007c83a01aa0c505c714192085aa801f008803c009ac41aa06102f813fab1c0c0fa06d03300b7a01c0ed007803801a40cc0640244b009a03c01800b4054024e282dc06f6c09001b0042fd17441c20cd04e826408203d80030417c0b004e8266aa00bc03e00f0027141620a102771417603b8003f41e80f106e02b6000e106f03541a00c58003c41dc0ec06802a78a065026f02358f883901a80d106783141096004001840b004f024808003f69813801caa800a0030012f01600ad05502901197e04001fc0fa06e02f00ec03fbb0d5fb00b804f8274132096e406a03301900b405602a00880251b03901680ac0540095140e405a02b01500254b011004801400600251c04401200500180091b011004801400600243404401200500180094103a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d417403ae046ed0700183581a1c19c04eb5057f04e0072d415fc130018e587030720193811b641b405add86c306d016b6d1ac41a8054db06af06a0153581a1c19804c,0xfda0f900f460efc0eb30e690e1f0dd60d8d0d440cfb0cb20c760c390bef0bcc0b8d0b4e0b020aea0a930a3c0a1909ea0984093a08fb08cb08a8085e081407ca07a7078f073906d506b0067e063505d105b90570050104b7046d042303d9038f034502ee02bc028a0258022601f401c20190015e012c00fa00c80096006400320000))) else (if page < 11 then (if page < 10 then (0x3c419a0ad05482779816c0ae053821b5816c09e04b821bf01f00f507203530010006102f01700a004101f00c00410007883b81d00d006002b81500900184780fe04f01f008003e01a008d8010006102f013c09202000cd000fe06102080f006e030008c60092038010006402c014be02000fa07a02a81140797804001e40e805701c005fe41ce0d8068033c192088ac01e00c005902b01500917c04001f40f407403600f25c06e01f00c005e02600743009802c00e0034014004b002000c205e02c01400416004001840bc05c02c00825006801c00c00520240044a00700300148098048008bc02000f207403401600717804001e40ec07403400e2fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300111002800c004001100700323005801c008003201400446007002000c8058028008dc06282f013a09a042e282f014009d04d02178417009d04c82581116e0a004e826412c088b805002741320960446e02f014009d04d02537017809d04d0250119b80a004e826812808cc005f82e816c0ae04f7b03781b00d7063025a000e106f03701a00a08c016004001900b0022000fd07a03b01b80bce805c02a414c0a40447402e01600a90520223001620ae05602a0121d80dc068033419408cbe02000fa07a0360173e81bc0dc06d8328135f00d906b0350190098e006c83581a80c804c5280d405a026012c015f80e006e83681a80ccde05f027c1340960474001e20ee07603a01a1e20ee07603a01a00b09601b006002d0150033a01b00d00648318111b00b804c82581280888003841bc0d80680282000f107603a01a00b0,0x141e13e213a6136a132e12b1123311cf116b110710b0105910020fac0f550efe0ea70e500df90da20d4b0cf40c9d0c460bef0b980b410aea0a930a3c09e5098e093708e00897084e080507bc0773072a06e10698064f060605bc0572052804df0496044d040403ba0371032802df0295024c020301b90170012600dd0094004a0000) else (0x4400a004f01800b4040011005c4009e0490180080022007e046af009f6a381c780bc04f01f008003e016008df810007f039813c07ddc0de068033c1940870277603841a00cd06502b413bac40b405602a6b103f81840be054be02000fa074026811407800d8003e41c20de06e0340133fe0f907883b81a00c90584780b604f01f00ec04001f00770235781840be054027ff83c41c20de066828013b1002780c004001100600223c06102d80f807602000f803b811abc0f205a02c80663c07f03080f804001f00d003bf41c20de06c03401417e04001fc0e605e01f6c02dc13e09d04cdf807883601a00c90630064022009d5c1c5042eb106b81680a98d816c0ae01b00bb448330099ab819804cbf00ac0165f805400a357033809db6c1b405acb80ba01d63405b00db1a02b805da18190048d620d606a01580a97e81580a801600a23005802a80dc04001f00cf0235781680ac054be02000fa07a03c8170079ac019c0ae02700bb8417809d04d0250119c50668217b81bc0d0067832812e087c505c0280132096042cb809e03e01800bc0540268c016006e02000f80640111002480c00400110070032000f1072833c18a0b08003e41e80d806482a7e81c20db0678334135fe0f1070835419e0c58003c41dc0e806802b63005800f8064022007d506282f014009d04d7b03c41ce0cf064829bf41e80f10708334177c20cd05e027413208cd8064830415209d04cec03141700a004c82163405a01d007003600afd07c83a01b00c1,0x113f10db1084105f10470fe30f990f430eed0ebb0e7c0e180dc10d6b0d070cbb0c650c0e0baa0b5e0afa0ab10a670a2b09b809930961092208fd08d808b3088e08690844081f07fa07d507b00771073206db069c0645060605bd059a054404fb04a4044d03f603ac0362031902d00286023c01f301aa0161011800cf0086003c0000)) else (if page < 12 then (0x88013c092030014808002200ebe02000fe07d03a0134077fc0ae04f024008203f0086e030413a0990464b00d804501e00c005a0058003e41ec0e805c02c0152088dc06602f01580a004e8250120084b002000c205e02c012404001188013c0920300178080032011d6206102f815009f18030815407002000c8022000f907b03d01c00df06a02e0131ac40d40660324001fc0fc07883a01a00ce06602c015c0acd6207f02f815003fd5cd63ac4047ac402740070030010006402c01400880380118d8ba20ae05400dc04f55004e00d0050026bf02400217e01e20ec05d82a8058028cba0f1070834409c048d0e0f1070834409c04cd620e00305540148044014009d5e0e003f817c0a804fe046af03f81840be054aa814e08802100dc05e027813408a03001000440097e0aa80f906c034019e0c90420064022009aa80190088028013b60cd05d827412808cfa06f03701b60ca05d827f58197438a04c0246ae0e281300917c04001f40e606c01e554009fc838413a09904b554088014009a030010006402200eaa8110027813406002000c80463005801c0080032013bf02000fe07d037016c09e03ee7c6edbe04b010007d030813405e02d008f56381955025c06e03200f806002f01480380090007083601a00cf04f8276aa012402200a004d54027804401e004f907082dc13e09d04cd54088014009e045018008002200ced46af03501980c9550282080030817809e04d02280c0040011aa8110027813408a0300148080022004aa8110027813408a030010004400c0049b02d807c03801b8098027d00dda07f037819009fd58e0655409701b80c803e01800bc05a00e0025a011007803801b005001800910027812406002000c804401d9a0bb050027c13a094f1075837019e0cd0467c83c41dc0d006682b4153da8d5e023,0x14dc1478142113cb138f133812d412641200119c115d1106109510630fd80f990f810f690f510ed50e890e4a0e250dcc0d800d340d0f0cd00c840c380b910b040ac50a7c0a2609e709b5096b0953091708a4083e07f4079007780707066d061605d70598054f04dc049d04100390031002b9026d01d30171010d00c4007b00250000) else (0xd6205f02a013c03ffe0fd07c83841b609dce04001b80c205e027812408a030010004401d55009e02f0078012c008003081780aa04501058010006102a814008a020c680b6057010407f8d816c0ae03f810407f9c0c804f012005e011007f5638183981c80660326002000c205e027812408203c0178067000fa06102f014009a04101f00e00418007d03081780a004d02080e0060020e046af0b002000c205e02801340400199203c01800b4054024010004401c00cbc05801f00dc05201f00c804401d0004101d80e005e02d0120080019100278124060029010007c0231104001f40c204d01800b402355022004f02480c005a020008d54088014009e02d014808002355022004f02280c0040011007c4009e049018007c032011ff07083041780b8058027e6c0b602080ec06e02600b58010006102e015c03e0199600f005e02d0120044017c509b01d808203b01b805a3c05e02080dc03e0190074780fe04f017808003e01af907882c01520a40446af07001fc0be05400fdd82c015a0a404e822ed415541c009c0300073e41ae0bb05b827c06dfe0f1070833413e09dbb050027c13a08c042ca00d003701780b4053fe0f107603a01c20cfc9062830413a09904b4a006e02f01680a4011f20c90548298148088b7054828013a099043c340c802c01400940099a0bb04f8274133cfc1fc0fc03f01f2e9027012001c0086482dc13e09d04cdd204f024003c010ba4098048006002174813c09800f0062aa838013006000c5d204f027003c01cba409c04c0070031e20c905682a41335541f80ae03e00baaa83f815c07e0177e83e81e20e1066f03011d5408802100a004f02280c00400110046002000dc04101f00c005e026010003bf01e00ee06f03501900ac0228f015c09e03e010007c03200e9701b808203e01780a802200e,0x14e814a9146013c9138a133312dc129d125111fb11af113210b510380fb80f3c0ecd0e5d0df90d950d2f0cc90c630c0c0bb60b5f0b080ab10a5a0a0309ac0963091708ce0882083907f007a7075d071406cb0681063805ef05a50569052a04eb04af0470043103f203b30374033502f902ba027b023f022701a7012a00c800640000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0xba009e00f5d004e0073f81f80f90600046e8169c045748b52022ba45a704f008803d0007c83c41d00d806802e0161c20d5060827f601820a004c82581290006082ec1700b0050027e000f907a03c41b00b8054f141fc0ce06603200fc04ed806403041500a004c8250120084d62073dc05e027c13a0990465e01f00e004001f00c805802800e0044400c204d01800b404001100758010006102e013c09202000ccb00fa06b01780b40536004001840b80580278083811abc0be054027807e3c06102780f804001f00d003b3418a0c104e82681330007f83e41d00d805c02d813c099044021af808003e81940b804501e47807c02000f804c01dfe0f907883b81bc0d705f6ae0e2814409e011d5c1c506aeb032e87141980c88003c41ca0d006282c26c0b603b00f807603801b809a000f906c03241820b005702a4140041d6065d0e2819758197438a05102780475707141cbac0cba1c5002ff835c17c0b805b82c8132036d505b02b808203fdf05b02b808203fd6065d0e28216f014009d04d025010006102f0140060020008803b5897401fe0df06a007b1b17e416c0ae02080fee816c0ae02080ff1b02d815c04101f807f588580100079030815009e04901063605b02b808203f01dde010007d03c81a00b0038bf0140078830416208002080f8070020d6065d0e281840a204fd6065d0e281578a0c0028803e000f9074035c17c0b805b80da000f907403601820b005702a4140041cb80ba05702b0057f20d705c028013e09904a6b109701ec0ee06e03200f806002f0076b10a703380dc06402f01500a004f024803b5881fc0de064017eb107f83e41e20e406a030413f6e0a004f8264110085d601c5042819758197438a0d5,0x13b0138b1366132a130512e012a1123d120e11c5116e111710c0105010380fef0f730f0f0eab0e610e0a0dbe0d5a0d110c860c2f0be50b8f0b500b2b0aec0aa20a3e09c0098e0942091d08eb0888084c081007de073a06ee06a20666061a05a7055b050404840438040603d6037202f402b5025f01df0152011300ad006400320000) else (if page < 15 then (0x7e838413a09a04cde0100079032816008a038bc02000f206702c009f0010005002080f80600200088038011800800280104078038018008002200e0044b80ce04f01f00c005e0290077c83c41d20d40660314109b0838a0d4e283fc1f204ebf45d105602a004bf40c205e02c014008203e01c00c0041c507d02f81780bb055026bc41d60bc05802b414808c8003f41f20eb06e02f3141780ba050027813a094042e5d0e283381980c80276d82f014009d04a02325c03e01800bc04600ee041c506703300c205f00fe362e884a016c0a803400c005e024cb80b302080fc05f8008003f81d80dc05e02080f8060020bc02000f20760328114071ac0cba5540e2844009e0300148080023c507c83c41d80e4068033c1600418003f41ca0dc06282f35885801f008003081780b405001071409a005d6214e06701b80c805e02a014009e04d00770303901a80cc064e406a031418209d04d026412c084ed46af2aa04b80e406e03200f807603001780380090007f83e81dc0de05bf56381955025c06e03200f806e0300178038009dac1fc0fc06001b80bc04101f00dc060011d5e11e07003500a804f01f008003e0160076b032e87141cbd58e0655409701b80c804101f00bc05200e00276b31b03fc1e20cf05b0104072010ed46af037819009e02f9d02e807c03c01d80c801a00bfe07c83d4180011c004001840aa050022810407c0300106b107c01840b405902a7903081780b005002080f80780300105f810007f03d01b809e04100ff5638181bc0c804f017f56381853819c06e03201780a004f015809c01d97438a16007002000bc0550107141aa0c1056028013a090a001e40c204101f00f00600208003fc1f20f406c02de5803c01780b4054011002dd006e030411801c00c634057027808203faaa0fe04e01f8039740120010ba40c10508078038018aaa0fe04f01f803d5541c009e030007ae80260031da8b4e05a02b0152aa83f813007e00c55507f03300fc04c,0x168f165315fc15b2153514ab144713f113cc139c135d12e1128a123411ea1187113b10f210a8104f0fdc0f9d0f200ec90e490dd80d8e0d1b0cf80c6b0c2c0bbc0b150acb0a3109a4091708e5084b07d8078c072806ec066f062305a7054304f7045d03f703a0033c02f2029b024f021001d101ac0160012100e200bd007e003f0000) else (0x1fe0f9078839019a0c1054c001fe0fd072035019e0be8f017807602f00f80640172803c819c06002f01480925807d02680c005a024008dd006a83141820bb04f8072000fe070835418a0a004f5f80fe07d030813c07602ffd066830415a09d03e0107fc1fa0f90738360193b60cd050027413208bd5e0fe030817c0a804fdc06682b413a09a04a6a83141760a004f8276000ff07e83d01b609dff06d82ec15409f01d5f00fa079036016c083e20cd05d82c015a086e7e0fe07c01f80f1fa0db04f8274133abc1c00730304041f20f1008c001c20de06c034013bd58e0655409701b80c803e01d80c005e00e002756381955025c06e03200f805e02900880125c07f02780f806002f015003bf41f20f607882a7a01b00d0067832415208a0427882e01520a60520223a01b00d00678324132087d506282f014009d0466da0e283581a806502b6c03241520a004c8252fc08003f81e40bc04f01b80bf2f87141200410107e83e41e20ee068032415bf20f107083781a00a004cf141fc0fd07d03e41e20ee070835019e0900425d0080030417c0b80580078039b00b8050026412808d0456342bf04d825c12805b02b8150084037013c08a03e01c00dc06002fba00c105080700317401820a100f0072aa832013c04800f55507002b80c002eaaa0e00560180059f20e106682f013a099db60da02bf602ec1600ad046021b3c13e08f0427f83e41dc0e406f03501820beafc555009450218109ec0de06b833c19209904b6c02801320960447e83e81d80dc05802b4119ac428207d03c81b00d0054020de028013a094047822f5885f81a808003f81f40dc06402a013c07dac42fc08003f81f40dc06402f015007dac438a0f9030817c0a91e030817808203e00f805801dac40cc056024011c0140060025f810007f03d01b80ae03e,0x14cd1477142013c91372131b12c2126b121411be1175112c10e01097104e10040fbb0f710f280ee90ead0e7b0e4b0e010d670cda0c760c3a0bd70b8e0b380aef0aa30a5a09f609b70961090b0873080d07b706dc069d065e061f05e005a10558053304ea04bb04580433041103bb037f032902c3027a01ed016d012100bd00570000))) else (if page < 17 then (0x76839ffe83e41e20ed074039016f1e02d813c07c03b010007c0237c04001f40f407902680f2e9030414209000f0070021b00c104e826412d10027813406002d010004401db40d906482671a050416c0ae05402100dc04f01f00e0061978c6c0ba057027808203f9701b809e03e01800bc054011de06782f816e09f04d02281090007c83d81d00d8c105682a40839781740b604800cc0219781740ae04f010407e01fba009e04c00dc02fc08cba1c502d015ae8027813008002080f8078030017808002200c0047283141780b00568232020fb07003741a80ccd6065d06d03501980a004f8274133ca0c505e02e0164094d601c5072833809d97438a0e502ae36078830416202e01465d0e2839419c04ecba1c5067013800babc2c00fe04001840b00500278114041dac2000ee07203781a80be03f01e3000fe076030813c08203e01800bc0416006782000de06102c013c0412e067814409e03e01800bc04d97438a0d606a01840b204c00cf402c01520a604465e05d02b008203da002000c204101f00f0060019ed4741357f16358197438a0e4d406782ec16e0a004f82138a0ae042813009002efd07083781a00c904f8266d415541200120084782200c104e82640bc03e018008003e0110075f810007f03e81b80c805e02a00dc04401f00970235785801a808003e81840a804f0248114041c08d5e11104001b80c2054027813408a0200076001e40d006102f014009204101c00c0041ac4aa811e042015009e03e01b808003e004aa8111037017807c030017808003e01900255408802100a004f02280c005a02000c8047811abcaa811e030815006e02f010007c0090006102f013408a04101f00b4052020e0465d0e2858010007d03081780a0020e0617e07202000fe07d032015c09e03ec002c014009204101f00c00320110077903b01d00c204101f00f0060019d6216004001f40c205e02801240410006102f013c09203001780640237408003d010407603701780b4041ac428207d03c81840aa04101c6b10a081f40f205c02c0104071ac42000ff07703901bc0bb05bef036c19a09f04e826411c084,0x1847182f17d91775171e16c51689162515f61569151014ac1449140c13dd1391133812f912ba121311ca1180110d10c41085105310070fc80f890f090e960e190db50d510ceb0caf0c700c0c0be70ba80b520b080ab20a7309db094308a9080f078506f8066b05de055104d4045403d4035702e8027502050195012f00c900630000) else (if page < 18 then (0x7883841bc0d4064830414009db5009002780bc02400f00265d0e282140cb97438a0ce03f81bc05fda8c6a12e05d01b807c03701800bc01dda8cba1c506701bc05fdac38a0fe07e03e010006e01d80dc035c20df060827f8a0d406082ec16e0a004e82678a0d406082ec16e0a004e8264075c5066032013801c002c001f20f1070837819e09f04ec4005e029010006402200e0066b12e91554120010e283801aa090028813c021c509d00f807803b01900a80350007f83901a80cf06082dfb81a80d006782f814009f0424001fa0f906f83501780b8fd07c83c41dc0ea0678336000f107703501a00c506082a41090007883901a80cf0628304152084ff07c83c41c80d006682c38a0ff07c83901bc0d406082deaa03b81c80de06a034019e0c5047021009db40d4067829813e09d04c8238110084da06a033c13e09d04c823810c084ed45550e283681adfa0f907883501a00cf06282c0109e20e405d82dc15a0a9ff07e83e41ee0f106282efe41c20be05b827c133dc0e406f03501a00cf064823809dfe0f907203781a80c105b80db841ba0d604eef83701ac0bc0500274119f20da06a02dc14009904a7c83681b2099e106e03601a80d004f82775781c80d406603200880140060027c83c41d40e9ba05b02cf7c1a80b8050026c1320948003c41d00d40678314160084dc06a033413e09d04c825c109fe0e106f83538a0f107083701b00d40680283901ac0d406403141780a004f8274129a80cf05f028013e09d0427f83e81f20e105f02df841be0d4067ef83741a8097ff07c83901a80cf06082fba0840418207e03901c3c41de0e4067f570397f83c41de0e4ff06f835019ffe0df06a027fe41c20da06cef835019e09fda06b0353a81cc0e4ba412c04e02400d804d01e00c005a024,0x1463140013a71375132912a9125d11dd11ae114a10d9108f102b0fc70f880f310ecd0e760e130dbc0d660cf50c840c2e0bca0b3d0ac00a500a1109a10958090208b9084907e607b70761070b06dc0686061305e405c2056c050804a5047604120395033f02f602c70298024201f601c701af01800151012200f300c400a200800000) else (0x33018a0ac04802341151002280c00400110070016c008003081780b004f0100047b51abc29c0ce03701900bc054028013c09200ecba1c50a7038019c06e03001780a004f024803bab1c0c2220ce03201780a004f01f00c005e00eb500e0048018009e02f007801358197438a0cf05f028013e09ded46ed08083040f807803901c3e81820bc05d82dc13403af905c813bf417a04e9400dc05e02901200640237c04001f40f206102d80efb51554120010ed45a7009d801f80f8066032010006102f01400900208003e81e40d805c02080f8060020ed60fc07c014009a04502080f8078030010004401dc506a830413804802080b005001ccba1c506603200cbac40fe05f02a013f5885f823c08003f81b80b2054027810407c02000f803bb583901aa0cc06403141820bb04201f00f00410184001f00f107703ac1c80c805802b41510007f83f41dc0de05f02eeaa050416c05002080ec06e030010004401c00ae283fc1fa0f1067833009d0007883b81ca0d0062c001e20ee07203401920c506082b71a03fc1dc0e807383181600ae044009e000fd07c83c41d20bb8003f41e20e406a033c1920c50580213e01c00d406402e014009904a0222000fd07c83bc1c80cd0628306000fd078839019e0cd0586b10b003e010006102f0134040011e283e419c0cc064026409db60c1050027412808ce283381980c802a813be41e20ee06803241820b0cba1c506a833809dc507f83f41bc0c105deb1030817c0a801fd625d02aac7807c02f010007c026011dd06d030413a0990445b82a414009f04c8217b51abcba0555d80608280132094046822bf01f00e406a03301900c505e02e0165d58e0655409702b810806402780f807603001780130812407003000c805002200efd07a03c41b80c1056fc83541820a902080c37c1b60bc0500274129978c6a0fa05f02f016409a01d65d0e283f819c06f017c001c20d4068033c1920a004eeb109701b80c803e01800bc05a0290077141fe0f807003501820a004f826411dac038a0ce066032009ddac1fc0f805b02000dc05e01f00e006e03200b4001e20e106f033414009d,0x184617fd17a6174216a8160e1574150e14a8144213ec13ca13a8135112fa12c812a3121811a811011090105110120f5e0eb70e390de20d480cf10ca70c360bb60b6c0aee0a7e0a1a09c3095008f908b00866081007d107870748072306cc0683063a060805b20535048e042c03e3039a035102eb029f023b01bb013d00f100570000)))) else (if page < 22 then (if page < 20 then (0x2e807141820b704700780315502c20ce04201b80bc0500278114060020008d380dc05e02781280920450070026f011804001e40ec0490228080033c80d406783341960be05b821006dfa0f1072035019e0cd062827411808b0424001fa0f4073037018a0bcfd06e830413a0990447e83841a80d006082f013b0807f03e81ec0f207701b7141f40be05d82c813e09dd6207d03081740ac045e0614107201fc0fa07903901900bc05402080f8025d58d5e073ff07c83841bc0c105b80db6014009a03c01800b4052020008803bb598d01a80c1046010407201cf806603201740a804c020009803a0180083781a80c105f027c13208e0426b00e2833810a04ee283f81c00cc06401f80c1ac038a0e502ac001f20e507003501900c50608262000fe078839418a0b00576af0bf03f81f007d03c01900c205402080bf5783f81f807c037819005f7e815809c02080f70417809d04c823c1090007f83b81bc0d405f02ec16ffe0ce060826009c04c00cdf805402000f20490180080033f00f706c8350190098ce066030409c04cd6217e06a02000fe07903201780a803e017eb10a082000fa07902f81600a80418003e41ec0d806a033018a0c105c0210082030d6255408f04400fe06102a011407c030010007c0320110076a03041760b704f010403c01c00c7141820b7050027c13208e8003fc1f20f107703901c00d406703041700b0054e362fc84001fe0f907703901a80c105f00db3807bc80df06a03141820a004e8264109dac38a0ee06a03041780bb04e81f80f974025c06e02080f806002f00d805c0240110070012f81780bb05902b413a08b01d5d00e283781820bc05d827403c01c8003f41c20de06a033018a0c105e02778a0de06082f01760a004f8276fd174418204101600a3b51974ba01c5088038006002000c804401dbe0d4064831418209d04ce5d0e283800a204f008e5c06f83501820bc04e80e806d0007083041760b705802768008002080f80780300100067c01c00d206602a01300900450026b10e283e40de064017df80608104058028ba40c105082400380180085e01000790398160071c08d5e0e002f815003f55008a0170050026000e4070835019e0c9062828013a084,0x194a18f1185717e617751705167b162415db1585152f14d8148c13e513c0136a12ee128811fe119b115c110510d31062100b0f7e0f250ee60e9d0e390de30d7d0d340cf80c6b0bf80b600a9f0a2f09d8093308a60891082107a106fa0697062405a6054204f60469041303c70361030a02a6023701eb01ac0153010900bd007e0000) else (if page < 21 then (0x8003c41dc0ec068030015c0ac0484001f20f407883a01c80cc0628264109da8d5e65c2aa030015c0ac037019008203e01c008001c004aa812f06701b80bc0500278114060020008803b8a10007e03e41e20e407083501980c10420106e915541c00900300042e915541f009c03c0072000fd07083781a009f04ef6a358155438a0e58003f81fa0f906e035417409dd5e5d02aa83800c1e20ee07383401980b005602a7811abcaa80e006002000a804f026811408203e0180046000ff07e839c1b40c905c82b81337e8ba212805602a00700300130022fc046018205802080f4032011e283fc1e20de067833409dc50270126aa04440dc05e02080f806002f010007c022004bc04a0100079024811407a03801800a7b598d4ba210007c83c419e0c5060810407bf20f106783141820a902080c2000f907883b81c80cd06082a6000ff072035019e0c105df083141820b604f026410bdacc6a0ff077037818204101ef141fa0f906f035019e0cd0275d02aa83e01c007803076a357955025c06e03200f806002f01680380098d816c0ae04f010407fdac1e80dc06082ec0fc07cba40dc060824011801c00c0043b51abcba455504c00620008a04101d80e005e02d0100017811abcaa814102f015009203e010007c03200e0024600920380100064027c504f813aaa04b022004d02280c005e02d010006402200ed625d22aa8270039c509b0104076037017806400f8d8bf20de06a030415209f04c821006dd58e0655409704400dc06402280f806002f016808002200ec104e826411e0848003081780a004902080f8078030010006758835010007f03c81b80c806102f015008203e01e00c0041dac1be0d406082e00f8078c5060828013a09a042c041f20c102080c0041cc0c8063825fc41c20de06483041332803281140700300148022aa04400a004502080c005e02901000640236004001840bc049010006402397438a0ce032813ae807141bc0c105e02ec03c01cbe05c02dc1640ae054025811e036bf40a804c0104073fe0d4060827c13a08e0425d006a83301900c10480104038018d5c1c506603238a0d5042e5d066032018a055022f6b07f83b81c80de06a030417c07e03e6081fc08203f,0x195018df186117a01706166e162215d6157f154014dc149d143a1386131512a2123c11e511c2112810aa101d0fba0f560eff0ea90e430ddf0d930cf90cad0c540bee0ba20b320a8b0a410a1e0984094508e1086107a0076406da061905c00577052d04fe04b5045e03d1036d032e02c80258021901c30150011e00fb00af002f0000) else (0x35887141a80c004001fc0fa07902c010407c030d6065d0e283e416e0a90500274133ac0cba1c5070833c1900a004e826410dc506a827809804800f5d12aa03c41dc0e0068030016c08003201800a804101f00c005e00e00270833415a09d04cc001c20d0067831414009d04c813fb59ac0c6a1c508083c41c20c002080f806e030017ee033415a0a004e8252aa04e817409f04e826c10803e01d80c805a0048003fc1c80e106f035019e0c50500274109c507f03841800ae050027c13a0990427141fe0fd078838019e0a004f82741320900427c83241520a004c8253ab1c0cc6855409702d815c06e03200f806000e0027141f80f8050027c13a099042f142000fd07a03c41aa0a004e8250120084e283e01e20e106d836419e0bf050027c13a098ff07c83b81bc0db05d827f5885040fa07902e0160083e20e106f035418a0a0c6c5d10e284d81740b605702a0082016cbc6362e884e81740b605702b007c03c00d54828013e09904a021f58033019005102780475887142020fe078839418009002080f8041ac42fc16006a02000fe079032018409e04501f0083001700ae05602a414c0a404802235885801f008003f81e40c205a0280134041bc0d406082ec14009f0470213841b40b7050026412c0948003f41f20dc06b832418a0bc8003841bc0d00668280133c50a081c80b4056026010406e01f00c804b9c1b00d00678324152088aaa0cc064013009197438a0cc0640017a018a0b805802a410bc507e03301900ac02080f7a083e01c00780307c02dc13807802080f8038011d605d12aa044018204f02080c005e020008f6a35787141c20c0050027c13a099042010405e011e106783141800ae050027c13a09b04c821008bac0cba1c5070833c14009f04e8264109ab838a0e1067828013e09d04200637815a0a004f827413409904702135785801fc08003081700a004f02280831b02d815004101cf142800f9067033019004e0105801fa0f9062830417008003081780a0020f906602400c2051e284001fc0fd07c833c1980c90276b107c833012006102880431b17e425c0d406082f81760b703700f806c030017803b0017c0b704001fc0dc06102f013c08203e01b00c005e01f0075f805402601200098003f41d80e106f03701a00c905deb132e871418008504001fc09e04101f00c005e0200077141f20e1060027c13b0007e83e81e80e6056f142000f107703b01d00e406a032417e084020c001f20e4070835019e0c504e82678a0fd07c83841be0d4,0x1c9a1c001b8d1b0d1ac319db199f192e1887183e17a41719169b160315ba151314af1424138c133612dd129412141187113e10f210650fbe0f4e0ec10e5e0e080da40d4d0cc20c6c0c2d0bee0ba50b4e0b0f0aac0a1f097808e1086107ee077e06fe06bf065b05d00594052304ca0416034b030c029b01e7019d015300bb004a0000))) else (if page < 24 then (if page < 23 then (0xd5e5d007001800ac05400f806c00c004e046ed358197438a141070020009e03e010007c01d8d815c09e04e010407e01ccb812e07f835019e0bf05702b01500a004f821009e03e0186b132e85801980c804001e40c205e02a013c04001fd5e65d0e285041c00cf04001fc0f207002f013c07c02f010007f589abc2f817808f03801a808003e81e40a804f01f00f007002000f803b5785041c00d4027811407c038010007c0320160076af0be05801c008003e81e40ac054027813408201f00df6b3581974bf45d10e285041f80f805602a010003c018702357955023c05e02a013c07c02000f806401c0048003fc1f00f107583901c20d006783341910007b03b81bc0c005f82d815c09eff07883901a80c105f02dc13fabc1e20e407003781a80c105f02ec16e07e0307141fe0d0067833417c0bb05b826411dfe0e4070035019e0c8063830017c0bb05b827c13809801055406002000dc04101f00f007003701800bc05a00e0026af32e9740aaa1c50b003801800800100064025abcaaa1c507f03200de04f017cb809e03e01800bc047978cba5f92aa071425c0fe06a03381820ae01f00c005a00ed5e0fe037819009e02fcba1c507f017c09e01fe0665d0e285041e20e106002ec16e08003c819808203e01d00c005e01fe283fc1e20e106782ec16f8d81a80b6057028011c08402080ff8a0be05e02ec16e0aa04d6c307f03800be04f00ff56381955025c06e03200f806002f016807c009ac42fc0d404001fc0f206402a00f805e01fd621c50a083fc1c20d406803041400790270107fc1c20d406803241820a004ef141be0d405f02f01760b805beb10b002000c2058028013c08a020ed61c507f83501820be05d82dc0fc07cff07383901a80cf06382f81760b78003f81c20d50628304141d58e066362fc87142fc0e406082ec10808003f81e40dc06403080f803f1e02f013c07c02f010007c0350007f83e41ca0c505be5e2fc82e815c04101fe5c05d02b808203fe283f01f00bc05c02c810b8d815c09e03f810407f8d815c09e04c010407e018c6c0ae056027808203f0166af31a05041c00b604f026009e04502080f8032012d5e5d02aa04782300e004f026009e04502080dc03355028208402f013c08a04101b807c033abc1c005f02a013c03fc08d6065d0e28300100061027810407802f00cf40376955025c06e032013c07c03b01800bc0090007f83901a80cf05d827f2e87140f006102f813803f97438a0e006a817c03fc508003fc1dc0de05f02ec16f974aa81c509703800dc06403000f806002f016803b2e87141c005f027807e5803c01800b404801b005ff03d01b80bc04101f00f00700300104001fe0e406a033c1760b7cba5d00e2816803e01900b804801400482021,0x1f4c1ecc1e251dcc1d0b1c641b961aae1a071953189f17f8176d16fc169915ff158114c3140f1375130f12c5120411b8116c1084102d0fba0f630f170e7d0df00d560cf30c8f0c1c0b9c0b2c0ad509ed0989093f08f308b4085d081107b8075f06b806110591054504ab041103ba0361031502b1020a01be016700eb009400140000) else (0x1ac438a17e0bc05801f00d404001fc0c204f01f00ec07002f0106b032e87141f20f1067832015a0a90426af0bf03901c008003f81f40c805402780f807602fbf45d12aa071426c12e09403c41920b604c81b809e03e01c00dc06002f0024001fa0f906a831418374038a0de06a030416e09f04c8062000f907883901c20de06a03141700a004cc001fa0f107703901a80c506082b4109970afc5550e284e826c10007f83b81bc0b602080f807803bfe04f01f809e0110078013e41e20e106f034013e0998003fc1dc0e406f035016e09fe283fc1fa0f106782dc13f0007f83f01dc0ea07202f81740b7d625d22aa8260031cfc1fc0fc06001f80f0011d6214107f03f010004f02280f807803bd5e0fe06002fc0c205f02781075884b80cc06402780f8076030017804758197438a0f106403001700ad054821010004101f00bc023740aaa1c50a081a809e04c02080f807803001780a402355019e0c0040014409e04101f00f007603701800bc01c004eac7032aa04b80c804f01f00ec06002f0070013b51abcba455504f007b8a10007f83f41dc0de05f02defc155025c0c103f813c08203e01d80c005e00e0026b107e833c13e09903801832e871419c0c102701332e83f41e20d006783141820a90380130091fa0f1070835019e0c104cdf80a002000f206102080f8079ac42820fc03c818408203b01bc88107e01d20e406402a012c08e044021f681a80c905b82641280888003fc1e20e406f02f81760b78003841aa0d0062828013d1807083641920bb050027407002000c805bb585e01fc0f804001d00d0037f107203841a80d0067832411c04eff07c83c41c80d606a030417c0b7cb81c506a03041700ae05602a010006e02080f807800ecba1c5067032009dc507c03c41c80d406082b813c07802080ff8a0fd07883901c20d4068033c1760b00424001fa0f907883b81d00e406802dfb583e41e20ee07203781a80be03f01e3fc1f20f1077035019e0be05d82df2e87141e20e006a830015207802080f806197438a12803500e00600290120017811bb4cba1c50b0038010004f01000671b17e4ba00b604c017807c03801900bc05202000f803a000ff07c83c41dc0ed07403901bc0cc05b82b35795542fc0fe07e03901c008003201800a804f01f6b10bf02000fe07d03201780a804f01f7e83e41e20cd04eeaf0bf03901c008003f81f40c806002a013c07dac4cba1c507c83c41a80d006603201800b804202000bc04101f00c35785f81c80e004001fc0fa06403001680a804f01f6af32e07142820fe06f03201800ae05602a014009f047021010004101f00e358871425c0f903200f806002f01680a401d0007883501a00cf06282c0152084e2837819e0bb05b82b413e09a0426b10b003e010007d03081780a0020,0x1fb51ee71e671dc01ccb1c811c0e1b831b051a4419ee1998193418dd186c182d17d4175416ee166e15ad14f91438139e135212ee124711ee11a2111510bf10590ff30fde0f6e0f180eb40e5d0dd20d6c0cfc0c8c0bd80b990b0e0a830a12099209220895082207a206ee065605af052f04f30459037e02d701e2015500e400730000)) else (if page < 25 then (0x4001fe0f107203501a00c506082b41090007883b81c80d4067831415a0a90424001fe0f907703901bc0be05dff83c41c80de06a030417c0bbcba1c507f83c41c20d502765d0e283540a204f008f141fe0d406082f81760b704f80db841800be05b827c133fe0f1072038419e0c505f02effc1fa0f1072033c18a0be05deb00e2833818204e0265540e284d825c12808f030417606e02080f8070030017807c02000eba25540e284d825c12806081b808203e01c00dc06002f00765e32e97e425c0fe06a033809e03e01d00d806002f008e5d0e285f82c00fe07e03801920c004001fc0c8054027810407c03800ceb132e955038a12e06a81fc07c03001780a403fac0ba21c507e83c41c80cf06081840bc04101f5d12aa07141fc0f10728300082030017eb00e285801fc0fc07002000fc04f0208043f41dc0e406f03501a00cf05f02ec16e09f04200e806dd58e065fa2e8955025c0f105881b80c804f02080f806002f0024001fa0f107703901980c506082ec15b0007e83e41e20e8072033c18a0990427141be0d406082e015c09e02080ffb597401e20e50708314082039e7e0fe07883b81c80d006002ec16e07e03c00472e87141f80f907883901c20ce06081380838d8bf21c509703f81a80ce05d81fc09e03e01800bc052011ed61c5078838419e0c102080e4060022e283c41c80e1067830410a041d621c50a084001e20e4068033c1820a90400104061e20e407083501a20c50426b10bf05e010007f03e81e40ec04f02280f8071ac438a14107883841bc0d506002000fe04101f00475887141fc0fc072035018008002080f8060011cba1c5042813009174813c02f011004802200f0024001e20e406a033c18a0c105682135885041f80e004001fc0f204101e6b00e283c41c00cf06081e00c004c02080c0051ac038a0d50260122000fd07883b81c80d006602c01580a9d601c504281300910007883b81a80d006282b4152084cba1c508003f41e20e406782c00e004c0246b00e282140a204f008e5d0e28354098048cba5540e284b81ca04f01f00ec06002fed41c5097024009e03e01d80c005e010aa81c5097039415c04f026012007c03b0180013e41e20ee07203841a00cd0587141aa0900260120021cf8aabcf8b4fac0cba1c507883b819e0be050027ee903801820ae04202000c8060027810407c03c01d8064020004e283e01c00b8050026410bac438a16007e83e41820b804001840a004f0105d2097038015c09004201900c004f01f00ec06002f0080013b51ac038a0e006702b809e04101d80c0021d58e065f92aa07141e20e106082b813e099040013c08203c01deb032e87141e20e106f0304133ac0cba1c508003841a80c104c813bb583e41e20e406a030413e07e,0x1f4f1ed11e531def1d8c1d331ce71c761c2d1bca1b671b1b1a40197f18cb17e3174916af162f15a214f1142313a5132712b6125011b6112910680fe80f840edd0e870ded0d460cac0c6d0c070b960b230a890a4a09cc098d091c088f0843080407840704066a060705bd05a5058d051a044c03f5035b029a020d013f00d900660000) else (0x71427412e07c03801a80ce06683141820ae050027c132090047010407c03000e004001dac038a0f10700304100079027010407c03001780438a0ee07203501a00cf064830410804e0208060021ac01e20e006002b810007902080c3819ac0ba25540e284b81e20e006002c40a204101f00c005fac038a13609704a01f00ee06803301800ae04f820008203000c00435803c41c00ae04001e4082030008eb02e807141fe0f107203501820ae02080ff581974bf01c5088030409e04d02080c00320110075d008803801a80cc060814008203000c004401da80cf05f02ec13e09d04b02135817e8ba21c507e83c41c00cf05f02ec16e09d04001f809e04d01d00d806002f010007802374438a140078839019a0c005d82000f204f024810406001100770232e87142c00e0040013c040019d605d00e283541820ae04f810407f970ba01c506a03041780ae04e810407e03a01b007b8a0f807003501820bc057028013e09d04c810407f1002680c005e029010006402200e8003c41a80cf06283041600ad04265c0a0830415c05e02780f806002f010007c03200bd605d02aa071425c0e006a030413e09d04c82100a204f02080f806002f008801358174038a11006a830409e04c02080c005e011c005f02dc13e09d04ceb032e974038a11006782f813e09d027813006002f01000475807141c00cf057027c13a051027813008203f0178047581970ba05540e285041f80f807883801a80c906002b813e09d028013c09804101f00c005e011004e5c2aa07142200f1070033c19a09f04e82100c004f024010406002f015809c023ac0ba05540e284401aa0c004f827410004f026010407c0300178046fd1744aa8110060814009a04101800bc022004d605d02aa07142820d50608134082030017804401ddc0e406a034019e0c9062830414009d04c821009de20ec072035019e0c906282b4152084d605fa2e8955038a110078827409e04c0180080023740aaa1c5070014409e011aa811e02f011407c02000f803801a009ba0141067814409e04101f00c005e01f0088013f41a80cf064827c13a0990426b034307141b40d4067827c13a09902601235819741fa0d4066027c13a099cb814106082740bc04d02080f806002f00f8046fc155028210007883901a80cf062830410804101c00c005e0110025f82aa05042000f1072035019e0c5060821007803801800bc022004e2850010004f02080f8070030e203c415c080020dd22bf84b813c09c01f00c005e01c008c100ef883941900c506082a413009004265d0e284b02500e0037818007803801800b4052024cba1c5070030010007d03c810405e01f,0x1e331d191c721bcd1b5a1a9919be194b18be1817177d171a15f1152314b0143d139612f11280120f116810660fcc0f830ec20e0e0ccb0bc90aee0a5409ad0909088c07e5078c070c0672060f0582051c048203a702cc0268022b01ab0197012700800000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1649 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10910 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000000000000004004000000000000100000100106022000040018201400000000000000000024001000010014000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10911 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10911 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10911 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10911 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10911 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10911 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10911 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10911 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10911 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10911 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10911 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10911 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10911 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10911 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10911 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10911 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10911 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10911 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10911 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10911 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10911 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10911 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10911 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10911 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10911 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 49, refAt (1600+i.val)<10911 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1649) : refAt i<10911 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10911, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1649) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10911, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1649
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31d837a80c760e12031d81ea80c760be2031d836c80c761082031d83cc80c760ac6031d811b80c760c02031d818e80ffe081603ff82c280ffe005e03ff844880ffa068b001301a2c2efc068b0b0101a2c1eec068b03e101a2c0f74068b03d901a2c095c068b0c8701a2c3224068b061701a2c2c2c068b06cd01a2c1e6419390343812b80d0e0df20343837f80d0e07aa0343858580d0e0d9a034383cc8327205eb0c8b017ac0fc405eb0013017ac2c0405eb03c3017ac016c05eb05bb017ac17fc05eb0229017ac0f8c05eb0401017ac265c05eb0779017ac082c05eb06bd017ac1abc05eb0681017ac019c05eb0065017ac0fcc05eb00bb017ac2efc05eb07bb017ac0f8405eb0c87017ac221c05eb079d017ac0bd4068706fd01a1c1c1c0687012d01a1c20040687060501a1c150c0687088501a1c0d0c068b011301a2c12dc153d02f5864580bd60d5e02f581f980bd60f3a02f5834080bd6110e02f5858080bd607e202f5800980bd6132e02f583bc80bd604ae02f582dd80bd600f602f581e180bd600b602f582ff80bd6045202f581f180bd6080202f5810580bd60e6e02f5844980bd607ca02f5834c80bd60d7a02f585df80bd60f7602f581f080bd607ba02f581ec80bd600ca02f585ab80bd60dee02f5803480bd6017602f5820b80bd6068a02f5865080bd609fe02f5820c80bd6062e02f5823a80bd604aa02f5830280bd6147e02f5820680bd607ea02f585d180bd60f3202f580b380bd602d202f5817a82b4a0c0b035d0302c04b40c0b08010302c0de40c0b093d0302c1a3c1109047583ce811d61602047581e1811d6020a0475806c811d616a604758423811d60c0e047585ca811d60c320475810e811d60fb208cc81a2c2efc068b0b0101a2c322c068b07bb01a2c0f84068b03dd01a2c0fc4068b001301a2c0f0c068b005b01a2c17fc068b041701a2c0fcc068b068101a2c221c068b099701a2c1de4068b025701a2c01ec068b022901a2c1cdc068b089301a2c0f8c068b03e501a2c1abc068b03d901a2c0194068b0b5701a2c1bdc068b00d901a2c01a4068b00bb01a2c321c068b040f01a2c1854068b037901a2c2f64068b09cb01a2c1064068b065901a2c18f4068b0a7301a2c1e64068b084701a2c1f54068b02f501a2c2fa4068b0b15056940d0e07b6034383ce80d0e110e034385ab80d0e07c20343837e80d0e0e0e0343809680d0e0c4e0343840080d0e082a0343844280d0e119a0343811880d0e02260343810e80d0e096e0343829080d0e09c20343820e80d0e06860345807380d160c0a06c0805dc2efc01770b01005dc322c017707bb005dc0f84017703dd005dc0f6401770c87005dc33540177070f005dc188c017703d7005dc0f6c0177041b005dc0f7c01770681005dc336c01770383005dc02ec068b022701a2c0144068b06a901a2c2cb4068b061f01a2c21dc068b036f01a2c2cf4133d00bb866d802ee191600bb85df802ee19aa00bb8387802ee07ae00bb81ed802ee07be00bb839b802ee0d3200bb835b802ee0d7a00bb8340802ee160200bb83dd802ee07c200bb820d802ee062600bb81ee802ee07b200bb866f802ee191a00bb802e802ee00ca00bb806c802ee01e600bb85ab802ee0dee00bb8318802ee198e00bb805d80d160b76034581a2811d612e60475847e811d6017205ac81a2c2c04068b031301a2c3234068b00d901a2c2efc068b070f01a2c0f5c068b03db01a2c0f7c068b0cc701a2c15e4068b07bb01a2c0f84068b03dd01a2c0f64068b006501a2c2d5c068b06f701a2c03f4068b005f01a2c095c068b025901a2c096c068b09ad01a2c321c068b062301a2c0e0c068b03e301a2c0f94068b00e901a2c0954068b01fb01a2c223c068b0345023ac187c08eb0b0b023ac1b3408eb0739023ac180c08eb0ce3023ac20ac08eb0019023ac2dbc08eb0437023ac26a408eb07fb020a40d1604aa034580b080d1611160345850180d1608ea03458128821e201d305790074c0c4c01d30c8d0074c041401d300650074c26b401d303e30074c0f9401d30b010074c243401d303ef0074c132401d305750074c172401d304d10074c03a4068b0b0701a2c0d140e8900bb81ec802ee16ae00bb837b802ee177e00bb8387802ee062600bb8580802ee017608f3851c823ce130e08f3847e823ce105608f38448823ce0e4608f3839a823ce0b1a099c8318c2efc0c630b010318c1eec0c6303e10318c0f740c6303d90318c1c3c0c6303d70318c106c0c6303130318c32340c6300650318c2d5c0c6306f70318c321c0c6306230318c0e0c0c6303db0318c0f7c0c6307370318c1adc0c6306af0318c1a040c63024f0318c09640c63061d0318c26240c6309c90318c26ac0c630ce10318c08ac0c6306310479c19e411e700170479c005411e708fd0479c258c11e7061f0479c0bd411e709b30479c241c11e70c950479c2b1411e704530479c23cc082906318643818c6177e06318580818c60f76063181f0818c607ba063181ec818c60c460631812c818c60e1e063181eb818c607b6063181ef818c60d8a06318318823de042a08f78357823de0e6e08f78340823de135608f781c1823de139208f78646823de01b208f78032823de00be08f7812b823de04b608f781f1823de07ca08f7834c823de0e7208f7830f823de136608f78483823de192a08f78562823de08a608f78486823de18b608f78431823de11ee090382e48240a19c30c870670c2efc19c30b010670c1eec19c303e10670c0f7419c303d90670c188c19c303830670c1c3c19c303d70670c0f6c19c303df0670c1abc19c3061d0670c272419c309890670c106c19c303130670c323419c300650670c2d5c19c306f70670c036419c300690670c017c19c302570670c096419c3025b0670c0f8c19c303e50670c1adc19c306810670c093c19c305bb0670c100419c306d30670c086419c30ce30670c187c19c309070670c338419cb09730672c1a6c19cb00b504234338e16160b308670c096419c30c870670c2efc19c1) (ReplayFast.packedGroup 3 0x997017ac130c05eb020f017ac1de405eb020b017ac0f8c05eb03e5017ac10c405eb0737017ac1a6405eb06bd017ac1a0405eb0257017ac25f405eb0065017ac2d5c05eb00d9017ac028c05eb005f017ac0fcc05eb00bb017ac2efc05eb07bb017ac0f8405eb03dd017ac0f6405eb05bb017ac100405eb057d017ac17fc05eb007b017ac01e405eb02f5018ec0d0c063b0417018ec0d14063b0ca1018ec13fc063b0419018ec15fc063b031d01ffc2c2c07ff0b7d01ffc1b3407ff073901ffc10ec07ff045b01ffc109c07ff021501ffc186407ff07d701ffc2ac407ff035d01ffc0de407ff089101ffc121407ff072301ffc22d407ff060101ffc027407ff023501ffc00bc0925031d800980c761602))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x22b01b2c0f6406cb0c8701b2c2efc06cb0b0101b2c185406cb061301b2c105c06cb059501b2c29cc06cb07d501b2c1dcc09e9031d844380c760dfa031d838380c7606ba031d809680c7610aa031d809280c760ebe031d825780c7606ca031d81cf80c7608f2031d80c38069a05eb0b01017ac0f0c05eb005b017ac322c05eb03f1017ac004c05eb) (ReplayFast.packedGroup 0 0x6cb))))
def a0 : List (Nat × Nat) := [(93,0x35803c41c00ae04001e4082030), (116,0x381997438a0fe0700338100079032015009e04101f00c005e00e), (378,0xd6065d07883801800ae040013008203e01800bc030011), (398,0x3581974ba00ee06a034019e0cc064831413e08e0460220038018), (417,0x65d2e8071423c0e004f013c07c022010003801a009), (418,0x197438a12e08f038013c09c027810407c030017804401a009), (434,0x17e8ba211007883b81a80d006483141800ae0568270108078027813408a0410180060022004), (770,0x7003781a80cd06402a413e09d04c8238110084), (1649,0xcba1c508f038009e03e017808003e01a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x243855d8090e0302024381b58090e0e5a024380f48090e09fa062c80cbc322c032f03f300cbc2c04032f03c300cbc016c032f03f100cbc0004032f03df00cbc0f6c032f03d700cbc02ec032f025700cbc0614032f06ff00cbc052c032f070700cbc17bc032f0c2f00cbc16e4032f0c2b00cbc0654032f040100cbc14dc032f03c500cbc224c032f01ab00cbc0c44032f0c8700cbc1bf4032f001300cbc0964032f0bbf00cbc065c048707790121c206c04870a8f0121c151404870ca30121c0d94048701dd06574065e1916019781f98065e1126019781ef8065e07b6019781eb8065e04ae019781f88065e030a0197837f8065e1602019781e18065e00b6019780098065e12fa019780328065e04b2019780568065e011e0197816a8065e0c02019783ea8065e0ee6019781b28065e0d22019782a28065e162a0197818b8065e16ba0197837d8065e174a02c480cac0fcc032b03df00cac0f6c032b03d700cac095c032b03f100cac0614032b06ff00cac221c032b0b0100cac0f0c032b006500cac2d5c032b06f900cac0f54032b0c8700cac1bf4032b001300cac01a4032b006700cac2efc032b07bb00cac0f1c032b089300cac0654032f0c9f00cbc247c032f077900cbc0fd4032f0a8f00cbc2e44032f07d500cbc13fc032f06fb00cbc2c54032f0be900cbc20e4032f0bef029e406561602019581e18065600b6019581f88065607be019581ed8065607ae01958383806560bde0195812b8065607e6019580c2806560dfe01958643806560dfa019580098065600ca019585df80656032a019783bc8065e1036019785478065e09fe054480cac321c032b03df00cac0f6c032b03d700cac1bf4032b03f100cac004c032b03f300cac02b4032b008f00cac20fc032b0cad0300406161602018581e18061600ca018585ab806160df2018581ea8061600b6018580098061612fa0185802f806160d9a0185864d806160f32018583bc8061609860185864e80616012201858303806160c02018581758175a02970c8700a5c0f7c029703db00a5c0f5c029706fd00a5c322c029703f100a5c004c02970b0100a5c0f0c0297006700a5c016c0297025900a5c04b40297027500a5c06140297014b00cac30ac032b035300cac0d44032b034f00cac1a14032b063700cac17fc032b053b00cac14f4032b054300cac0de4032b07c700cac148c032b021d00cac08540c9d014b82008052e190e014b81ed8052e07ae014b837e8052e025a014b81ae8052e1916014b81f88052e0026014b85808052e0786014b802d8052e07e6014b812c8052e113e014b80888052e0746014b81e28052e074a014b81d58052e159e014b829b8052e0ef2014b82ff8052e0416014b82a18052e06f2014b85688052e0946014b81e88052e029604fc8088c0fcc0223079d0088c1004022308870088c321c022303db0088c0f5c022306fd0088c04b40223035d0088c0184022303f10088c09640223043d0088c224c0223038b0088c08a4022306210088c325c0223053b0088c049402230aa30088c11cc022305450088c0444032b031700cac1e5c032b020d00cac0654032f01a700cbc05fc032f018700cbc220c032f07bf00cbc090c032f054300cbc2f5c032f05cb0317406161916018581f980616110e018586438061607be018581ed8061607ae0185837e80616025a018581ae806161602018581e18061600ca0185802d8061607e20185812c80616077a018581e3806160a4e018580d4806161126018583ce80616113e0185840080616110a0185846580616030a019785688065e034e019782a18065e032e02778187809de0bfe02778577809de0b72027785bc82e2204eb0c87013ac0f5c04eb06fd013ac0fc404eb0013013ac2c0404eb03c3013ac016c04eb0259013ac095c04eb038d013ac0e3c04eb0a07013ac05e404eb0177013ac0e5404eb0c2f013ac32ac04eb08c9013ac17fc04eb03f5013ac150c04eb07d5013ac075414f9000185808000607860001802d8000619160001812b8000607e2000180098000612fa000180328000616ae0001806c8000600ce0001802f8000607e60001805d80006177e000183dd8000607c2000181ee8000604b2000181f1800060d0200018357800060e6e000184cb8000607ca0001821e800061126000183bc8000609860001813a800060bde00018663800060002027782dd809de0af2027782c9809de045602778439809de010e027781fa809de0faa027783b9809de06ca0277820c809de0f4a027781a1809de16b60277836c809de154202778443809de162a027785f4809de05e60277813c809de04ee02f5811980bd60c9202f581268219a04eb03e3013ac0f9404eb0431013ac2c0404eb03c3013ac016c04eb0c8b013ac0fc404eb0013013ac265c04eb04c3013ac1de404eb03f3013ac1cdc04eb0893013ac1abc04eb0681013ac096404eb043d013ac1a6404eb0257013ac25f404eb0065013ac2d5c04eb005f013ac02ec04eb0bbf013ac1eec04eb03e1013ac0f7404eb03d9013ac0bd404eb022b013ac21cc04eb027501ffc0d0c07ff041901ffc0ffc081703650205c0fd4081705790205c2df417a1036583ea80d960ee60512813ac322c04eb02f5013ac08ac04eb06c5013ac0fc404eb0013013ac2c0404eb03c3013ac016c04eb0873013ac265c04eb04c3013ac083c04eb0779013ac082c04eb03f3013ac1cdc04eb0893013ac1abc04eb0681013ac096404eb043d013ac0f8c04eb03e5013ac1a6404eb0bbf013ac1eec04eb03e1013ac0f7404eb03d9013ac019404eb0b57013ac1bdc04eb0257013ac25f404eb00bb013ac321c04eb079d013ac0c7404eb0419013ac0d9404eb0387013ac0e7c04eb040d013ac0ffc04eb0799013ac09d4081707d50205c1dcc0a2503ff858080ffe078603ff802d80ffe07e203ff85df80ffe0f7603ff81f080ffe07ba03ff812c80ffe04ae03ff853380ffe0b2a03ff82bc80ffe082e03ff81fa80ffe0faa0c2881cfc0d74073f012d01cfc1d7c10a9) (ReplayFast.packedGroup 3 0x17f80e8805fe02fe019784a182f82032b035d00cac04b4032b075f00cac1f0c032b088500cac044c032b079300cac08cc032b01b300cac22d4032b06d901684052e0002014b81ef8052e07b6014b81eb8052e1916014b812b8052e07e2014b81f98052e030a014b837f8052e1602014b81e18052e00ca014b85ab8052e0df2014b81ea8052e0026014b802e8052e00b6014b805d8052e04b2014b85df8052e029601958383806560622019582f780656185e019582dc806561856019580ca8065e08020197829b8065e0356019780cb8090e193e0243848f8090e0f32024383bc8090e07ea024382d68090e0416024385478090e0faa024383b98090e06f6024381198090e0aa20243823d8090e10ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14b837f8052e0296017f81dc805fe014e017f8439805fe0ef2017f8261805fe0a8a017f8105805fe041e017f8043805fe070e017f80ca805fe0e0e017f8547805fe0b5e017f80a2805fe06c2017f860b805fe0f32017f842c805fe086a017f83b3805fe0c86017f8235805fe1126017f8110805fe1106017f813d805fe03ba017f8290805fe0f9a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x181f88000601760001812c8000604ae0001864380006177e000180098000616ae000180008052e07be014b81ed8052e07ae014b837e8052e0df2014b81ea8052e030a) (ReplayFast.packedGroup 0 0x61602000181e18000601b2000180328000600b6000186458000607e6))))))
def a1 : List (Nat × Nat) := [(0,0x1ac01e20e006002b810004101f00c005e011), (136,0xd606340e285041e20e406a033018009f04c821009804101f00c005e011), (194,0x2e8033c180080027811408203e01800bc03e011), (434,0x1f20f107703501a00cc06282b4108011), (463,0x6b032e83501980bc04f827413208c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15385808054e0eee015381848176a0283000100a0c089c02830c8b00a0c0fcc028303f100a0c02ec0283025900a0c095c02830c8700a0c004c0283004900a0c014c0283004d00a0c050402a7022b00a9c029c02a7020d00a9c0f7c02a70b2b00a9c1d5c02a703db00a9c19cc02a7071300a9c0f5c02a706fd00a9c048c02a7038100a9c27ac02a701530121c04640487013f0121c153c0487017b0121c12f4048704310121c0e84048708570121c16a4048704910121c2214048707fd0121c18ec0fb5020d86458083604ae020d812c808360282020d80388083607e2020d8053808360e92020d8220808360002020d802880836009a020d8029808360092020d800980836044e020d81f9808360176020d85df808361602020d83dd8083607c2020d81ee8083607b2020d86438083607c6020d8340808360d5e020d839b808361066020d81f2808361126020d821e8083607d6020d81068090e16f6024385228090e10da0243837f8090e189a024386658090e111a024385d08090e033a024381508090e053e024382bc8090e0e62024385e88090e0186024382b18090e1046024382e28090e01b603ba8106c322c041b07370106c20cc041b03eb0106c21fc041b03e30106c0f94041b04310106c1abc041b03f30106c1a04041b02590106c10f4041b08930106c095c041b01410106c01c4041b03f10106c029c041b04410106c08ac041b00010106c0134041b00530106c0124041b00130106c089c041b00bb0106c2efc041b0b010106c1eec041b03e10106c0f74041b08870106c304c041b019d0106c15e4041b07310106c104c041b05630106c07b4041b08230106c1b7c041b03d70106c1064041b06a90106c2cb4041b08c50106c0d94041b0c590106c105c041b03f70106c0c3c0ccd01ed82bc807b6190e01ed8580807b60dfa01ed8096807b60e0e01ed84cd807b601a20cc680cec2e8c07e9014180008050600a601418024805061916014181f8805060026014181138050607e60141805d8050604b20141812b80506190e01418580805060486014181ef805061656014183ab8050607b601418339805060e26014181eb805060dfa0141865a805060702014180918050613d601418658805060e0e014180a98050602320141809f805060a4e014182318050602f60141861580506097a014182f780506046e014181d08050610ae01418068805060dba01418248805060ffa09d6809fc0fcc027f0887009fc0f5c027f0c87009fc1bf4027f0cb5009fc1c1c027f0311009fc048c027f0b01009fc3334027f0869009fc2e0c027f011d009fc0834027f0545009fc2214027f0317009fc07b4027f01f1009fc1ddc027f0be1009fc305c0b81011980918046607020119865a8046607e6011981f88046604b20119812b80466177e011985038046602f2011981af804660726011980bb8046602ea011983ce804661126011982588046606b6011984bf804660f2e0119843480466027e011984628046602820119808c80676033a02758238809d60e9e027585de8122a048700010121c0144048700530121c089c04870c8b0121c0fcc048703f10121c02ec04870bbf0121c2c04048707bb0121c0f84048703dd0121c0f64048702590121c095c04870c870121c0f8c048706810121c1abc048706990121c1cdc048708330121c16ec048703e50121c10f4048708930121c0fac04870243013ac2dec04eb0a45013ac21b404eb06ff013ac313404eb0c6d013ac2e8404eb03f5013ac0a8404eb029f013ac15e404eb0bd1013ac209404eb00d106504090e1916024382dd8090e04520243839b8090e1066024381f58090e07e6024384498090e0d020243812c8090e0d5e0243821e8090e07c6024382008090e07e2024384cb8090e0002024380268090e00a6024381138090e0176024385df8090e1602024383dd8090e07c2024384438090e0f3a0243846e8090e032e024381eb8090e0d52024385968090e13ee024386268090e034e024385b08090e16be0243859b8090e143e0ccc80cbc1abc032f03f300cbc1e74032f068100cbc221c032f05bb00cbc0fc4032f001300cbc321c032f0b0100cbc1bf4032f0cb300cbc04b4032f012900cbc007c032f070700cbc123c032f031100cbc0014032f021500cbc1ddc032f03090276400061916000181f98000607e20001805d80006177e00018580800060f76000181f08000604b2000181e18000601b2000180008065e08360197829c8065e07ae019781ef8065e07c6019783408065e0d5e0197835b8065e0e6e019784cb8065e07ca0197821e8065e1126019780bf8065e0456019783628065e032e024380498090e0b3e024383d38090e123e0243827b8090e12f6024381fa8090e0186024381198090e0faa024383b98090e07da0243827a8090e076a051880cbc08ac032f06c500cbc1abc032f03f300cbc0f5c032f019500cbc1e74032f073700cbc224c032f068100cbc0964032f043d00cbc0fc4032f099700cbc2c04032f03c300cbc016c032f0c8700cbc1de4032f04c300cbc21cc032f020b00cbc083c032f054500cbc0c74032f036500cbc0fd41335017f85df805fe1602017f83dd805fe07c2017f820d805fe07ae017f829c805fe07be017f80ca805fe07e2017f84cb805fe0d6e017f8357805fe0d02017f81f1805fe07e6017f82dd805fe02fe040080cac0f8c032b03e500cac10c4032b03f100cac265c032b0b0100cac0f0c032b005f00cac016c032b06ff00cac0044032b0b7d00cac1de4032b04c300cac182c0685017f829c805fe07be017f81f1805fe07ca017f8643805fe07ae017f837e805fe1602017f81e1805fe01b2017f8443805fe0f3a017f80a5805fe0126017f82cf805fe0f4e017f848f805fe142e017f827b805fe0be2017f81fa805fe0e0e017f811b805fe0466017f81be805fe114e042e80a5c08a402970c8700a5c0f5c029706fd00a5c2c04029703c300a5c016c0297077900a5c1624029705ff00a5c082c0297070700a5c18140a85) (ReplayFast.packedGroup 4 0x61916000181f98000607e20001805d80006177e00018580800060f76000181f08000604b20001812b80006190e00018000803fe044e00ff80a0803fe083600ff829c803fe07ae00ff81ef803fe0dfa00ff81f1803fe0d0200ff8357803fe0e6e00ff8419803fe132e00ff8449803fe087a00ff81f5803fe041a00ff8593803fe148a00ff8436803fe0dfe00ff822a803fe06c600ff8626803fe002200ff8585803fe111a00ff8636803fe174200ff80ce803fe057200ff815d803fe0af200ff818c803fe102a00ff806c803fe01a200ff807f8090e00ae024382618090e1336024381128090e060a024381078090e0e0e024382b58090e06ba0243835a8090e0802024382df82212041b0c8b0106c0504041b05390106c0f7c041b06af0106c0fcc041b06810106c0964041b07370106c10f4041b08930106c0f8c041b03e50106c0fc4041b09970106c1adc041b0c870106c2efc041b0b010106c1eec041b03e10106c106c041b03d70106c1bf4041b00010106c089c041b00bb0106c25c4041b08870106c1e74041b012d0106c04a4041b048f0106c1c1c041b02150106c02dc041b05bb0106c08ac041b020d0121c247c0487059f00f640836044e020d81fa80836033a020d83ea808360ee6020d812a808360ce2020d85d281bea016f0b01005bc0014016f0153005bc024c016f059f005bc1e9c016f00b70106c13c4041b00d302534054e0622))
def a2 : List (Nat × Nat) := [(0,0x6b007883801800ae0400104060011), (91,0x38019e0c005702000a004f024810406002e00c8058022004), (140,0x7141e20d506002f81760b7055827c13a041), (159,0xbf01c507d83501800be05d82dc13e08404001f80f005002080c002200e), (165,0xbf00e006f035019a0c004f8238108080028013c09204101f00c002200e), (169,0x180080028010406001900b004401c008), (191,0x6b00e283801800ae04001e009804101f00c005c011), (202,0x3581974ba01c5070030013c08002080f8060011), (203,0x1ac0cba5d00e2830017c0a104f82000a004c02080c005e011), (206,0x76b07883b81c80de06a02f80fc078), (246,0x76a32e974038a0e0050827c10004f02080c002200e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16981f6805a6048601698469805a619b2016980fb805a6043201698449805a60d6e016980b48063e041a018f82568063e16ce018f857b8063e02aa018f80f28063e03ce018f827b8063e1106018f84428063e046e018f80c781262048705790121c0054048703ef0121c2d4c048705750121c1f34048704330121c204c048705ab0121c0bbc0487042b0281408361602020d864580836177e020d8000808360e1e020d81eb8083607b6020d81ef8083607c6020d81f2808360862020d83dd8083607c2020d820d8083607ba020d81ec8083601ee020d830f8083600a2020d81f880836002a020d81e18083616fa020d82bc808360176020d81fa80836190e020d8311808361722020d81f6808360632020d802f808360d9a020d80328083616ae020d837b808361056020d8585808360996020d807e808360d5e020d81f9808360d02020d812c808360e6e020d821e808360d6e020d835e8083611a6020d80b28083619b2020d820a808361816020d8010808361232020d827b8083607f6020d844880836046e020d80c880836021e020d82db80836048a049c80b4c014402d30b0100b4c0f0c02d3006500b4c2d5c02d3001500b4c017c02d306cd00b4c041402d30bbf00b4c1c3c02d303d700b4c0f6c02d303df00b4c0f8c02d303e500b4c067402d300e700b4c209c02d30b8f00b4c2a4408a500f785df803de000200f78387803de07ae00f781ed803de07be00f781f1803de07ca00f78218803de191600f781f9803de0e6e00f78449803de0d5e00f78340803de160200f783dd803de07c200f7820d803de190e00f781ee803de07b200f78311803de07e200f7805d803de110e00f7807b805a6044e01698354805a6165a01698029805a6196a01698091805a61706016980ce805a60c3a0169820c805a60af20169818b805a616320412807bc322c01ef03f3007bc2efc01ef0001007bc1c3c01ef03d7007bc0f6c01ef03df007bc1a0401ef0887007bc0f8c01ef03e5007bc10c401ef06af007bc096401ef0737007bc10f401ef0893007bc1a6401ef06b7007bc1af401ef0b01007bc1eec01ef03e1007bc106c01ef03f1007bc02ec01ef03c3007bc018401ef0063007bc019401ef0067007bc01a401ef00d9007bc041401ef0b57007bc03dc02d3022b00b4c1b1402d300ff00b4c0c4402d30b9b00b4c15e402d303f500b4c1dcc02d301690106c0954041b00e70106c1724041b07550106c318c041b024d0106c1ee4041b08c70106c1f2c093d016981fa805a60436016985df805a6160201698645805a60f76016981f0805a60e1e016981eb805a60836016981ed805a607ba01698643805a6033a016981f7805a602d2020d80b38083603ee020d822980836082a020d8431808360a26020d854280836062a020d8518808360832020d856980836048a020d8016808361012020d8199808360912020d83978162a02830b0100a0c0f0c0283010500a0c039c028305c900a0c1d540283057500a0c181c0283024d00a0c0cfc0283089100a0c08740283050d0336403fe177e00ff8387803fe07ae00ff81ed803fe07be00ff8362803fe0d5e00ff81f9803fe0f3a00ff8340803fe110e00ff8643803fe160200ff83dd803fe07c200ff81ee803fe07b200ff8311803fe0c3a00ff866b803fe06ba00ff8096803fe0c4200ff80dd803fe06fa00ff8572803fe10aa00ff8229803fe153e00ff823c803fe0bb200ff8092803fe041600ff85518298a01ef0bbf007bc2c0401ef0c8b007bc1eec01ef03e1007bc0f7401ef03d9007bc0fc401ef0001007bc1c3c01ef03d7007bc106c01ef03c3007bc019401ef0b57007bc1bdc01ef005d007bc0f6c01ef03df007bc1abc01ef03f3007bc1e7401ef0681007bc221c01ef06b7007bc0f8c01ef0c87007bc188c01ef00bb007bc16ec01ef0401007bc04a401ef061d007bc0c4401ef0a39007bc23f401ef0b01007bc322c01ef03f1007bc0f0c01ef00d9007bc2efc01ef0001007bc1c3c01ef03d7007bc0f6c01ef03df007bc0f8c01ef03e5007bc10c401ef07bb007bc0f8401ef03dd007bc0f6401ef00bb007bc321c01ef0623007bc106c01ef0681007bc1abc01ef03f3007bc221c01ef079d007bc019401ef0401007bc04a401ef061d007bc2e6c01ef0579007bc0fd401ef0b91007bc0fb401ef0319007bc2d5c01ef06f7007bc017401ef0311007bc16ec01ef0a39007bc20ac01ef0105007bc096401ef0737007bc10f401ef0893007bc1a6401ef06b7007bc1af401ef00ff007bc03dc028301410106c114c041b0af70106c19ac041b00910106c2f74041b06070106c2d74041b08d30106c1764041b0145020c4050607be014181f18050607ca014180b18050602d20141820a8050617f603ee8094c1c3c025303d70094c0f6c0253035d0094c04b4025306270094c2004025304150094c221402530c1f0094c0fd40253037d0347403de177e00f78387803de07ae00f781ed803de07be00f781f1803de080200f782dd803de0d5e00f783ce803de0d0200f78443803de07ca00f78218803de0e6e00f78449803de0d3200f7835e803de190e00f78580803de0f7600f781f0803de07ba00f781ec803de0c4600f784b8803de025a00f78094803de0c3a00f78247803de062200f785cd803de042a00f78276803de0af200f78184803de07ea00f780ce803de172200f78073803de0b9200f78583803de07da00f78514803de01ee0b8a807fc2c0401ff03c3007fc019401ff0c8b007fc0fcc01ff0bbf007fc000401ff070f007fc0f5c01ff03db007fc0f7c01ff0681007fc221c01ff03e3007fc0f9401ff0431007fc1abc01ff0259007fc1cdc01ff043d007fc224c01ff0699007fc1adc01ff06bd007fc1eec01ff03e1007fc106c01ff0c87007fc0f7401ff03d9007fc188c01ff03f1007fc1a6c01ff008f007fc09cc01ff0a75007fc302c01ff0413007fc2bdc01ff026b007fc2c3401ff0891007fc1cf401ff0cd9007fc058c01ff09f7007fc333401ff0419007fc14940fb9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16981fa805a616160169802f805a6099601698366805a6020a01698032805a60e6e0169834c805a60d7a01698340805a6190e01698311805a607e6016985c8805a607da01698121805a6111a01698645805a6177e01698000805a60e1e01698580805a60f76016981f0805a607ae0169820d805a607ba016981ec805a601ee0169830f805a600a2016981e1805a600ca016981ed805a607be016981f1805a607ca01698218805a607e20169800a805a616fa0169802f805a60d9a016985ab805a60dee01698415805a60e6e01698357805a607e601698340805a604b20169821e805a60176016982bc805a607ea01698643805a60d7a0169834c805a6161601698082805a6099601698311805a61722) (ReplayFast.packedGroup 2 0x5a6017601698580805a61916016985df805a6000201698387805a607ae016981ed805a607be016981f1805a607ca01698218805a60f76016981f0805a60836016981ee805a607b20169807b805a60c3e01698028805a607e20169800a805a60786016985be805a60af2))))
def a3 : List (Nat × Nat) := [(123,0x6b007883801800ae04f8200082030), (127,0x358071426c12e09403b81a00cc06002b813e08002080c0030010), (148,0xcbc1c509703781a80cd04f827413209004702100f004f01f00c005e010), (160,0xe066af07883901c00cf064830010007f032015009e04101f00c005e00e), (180,0x6b0078838019a0c00570200082030), (289,0x1c0cd5e17e09703f81c808003e81900bc05402780f806002f00f8070036012)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171854b805c6109a017182a2805c607da01718187805c605f6017183fb805c600c6069c80a0c28dc028306ff00a0c321c028306fd00a0c0f8c028303e500a0c096402830b0100a0c247c0283046100a0c050402e300f700b8c26640e0d0169852e805a60b7601698115805a60d5e0169839b805a60d020169812c805a607c601698208805a6087a01698449805a607ce016981fc805a60d320169835b805a6177e01698580805a60f76016981f0805a607ba016980b4805c607ae017181ed805c602e2018780c3806960af201a581fa8069612d601a585108069614aa01a581b28069614ae01a5851280696082e01a583b680696083201a58187806960fee01a5803180162030f03e300c3c1044030f068100c3c05c4030f088d00c3c08e4030f06af00c3c1adc030f069900c3c1cdc030f0a5d00c3c16ec030f03e700c3c0fe4030f016900c3c08ac030f025900c3c10f4030f089300c3c20cc030f03eb00c3c21fc030f03e500c3c10c4030f06bd00c3c2efc030f0b0100c3c1eec030f03e100c3c0f74030f025700c3c104c030f00af00c3c317c030f018700d2c2954034b036500d2c105c034b0817020c4061e07c6018781f28061e1602018781fb8061e102a018780848273a02e3068100b8c1abc02e306b700b8c1a6402e3073700b8c0f8c02e3041100b8c297402e305bb00b8c0f9c02e303f900b8c05a402e303d700b8c0f6c02e3022b00b8c096402e3043d00b8c224c02e30bbf00b8c2c0402e307bb00b8c0f8402e303dd00b8c22fc02e3017100c3c28ac030f018700d2c0fd4034b076f00d2c2884034b0a5500d2c0d94034b0a5700d2c2a5c034b076d00d2c283c034b041900d2c0164034b03ed00d2c018c0fed018781f18061e0822018781f38061e14ba018781fc8061e0e6e018784498061e0d02018783578061e04b20187821e8061e117e018780b88061e1456018781088061e0d6e0187834c8061e0b76018780b48061e0456018781f28061e0862018785df8061e1602018783dd8061e07c2018781ee8061e0af2018782098061e015e018780c380696144201a5852a8069606ca01a580e980696082e01a5820c80696091a01a5818b80696048a09e080c3c2974030f05bb00c3c0f8c030f03e500c3c10c4030f057900c3c104c030f00af00c3c1a04030f06af00c3c1adc030f069900c3c1cdc030f041100c3c0f9c030f03f900c3c05a4030f022b00c3c28dc030f083300c3c0fac030f087f00c3c2efc030f0b0100c3c1eec030f03e100c3c0f74030f03d900c3c061c034b018f00d2c2c4c034b05c700d2c2f44034b02a300d2c32a4034b094900d2c016c034b03f700d2c0c641321018f852e8063e0b76018f81f18063e0822018f839b8063e1066018f81f58063e10fe018f81f28063e1602018f862f8063e0cca018f81fb8063e01b2018f818c82642030f0a5d00c3c16ec030f03e300c3c0f94030f043100c3c15e4030f041300c3c02bc030f068100c3c1abc030f06b700c3c1a64030f073700c3c1044030f03e700c3c0fe4030f016900c3c28dc030f083300c3c0fac030f087f00c3c2efc030f0b0100c3c1eec030f03e100c3c0f74030f03d900c3c28fc030f061b00c3c32a4030f098500c3c0344030f0c5f00c3c205407ed01718340805c60d5e0171835b805c60d320171839b805c607c601718208805c614ba017182dd805c607ce017181fc805c602d2017181eb805c607b601718115805c604b20171821e805c61126017185df805c61602017183dd805c607c2017181ee805c607b2017180b88061e07ea018785108061e14aa018781b28061e03a60187852b8061e091a0187820b8061e0eda0187820c8061e048a018781878061e1102018780318016202e30c8700b8c28dc02e30bbf00b8c2c0402e307bb00b8c0f8402e303dd00b8c0f6402e3061700b8c10e402e3068100b8c1abc02e306b700b8c1a6402e3073700b8c0f8c02e3041100b8c297402e305bb00b8c0f9c02e303f900b8c05a402e303d700b8c20cc02e303eb00b8c21fc02e303e500b8c10c402e306bd00b8c15e402e3058100b8c258402e3041300b8c261402e306f700b8c02bc02e30c5f00b8c103c02e3079900b8c32a402e3002500b8c034402e30a5b00b8c206402e3081500b8c107402e303f700b8c2344139901698115805a604b20169821e805a611260169851b805a607c6016981f2805a6177e01698580805a60f76016981f0805a607ba01698643805a60dfa0169837f805a6001e016980a0805a60472016984cc805a60e0e01698188805a601ee016981fa805a612d60169852a805a606ca01698512805a606320169802c805a600b60169802f805a600c60169807e805a6197e01698265805a6099a01698299805a6003a0169800c805a60b4e0b7e80a0c321c028306fd00a0c0e0c02830a3700a0c1bfc0283022b00a0c09640283043d00a0c224c02830b0100a0c22fc02830a2b00a0c1c1c028300f700a0c0fd40283096b00a0c1dbc02830a2100a0c24bc0283036500a0c074c02830a9700a0c12340283017100a0c11b4028303b100a0c15cc028301a500a0c1e5c0283018700a0c1e340283036d023d403de07c600f781f2803de086200f782bc803de133600f78209803de130a00f78068803de015e06648000c02ec00030bbf0000c2c0400030c8b0000c1eec000303e10000c0f74000303d90000c0964000303f10000c0fcc00030001007bc1c3c01ef03d7007bc0f6c01ef041b007bc0f7c01ef03e3007bc1a0401ef06af007bc1af401ef06b7007bc1a6401ef0737007bc0f9401ef0893007bc10f401ef0431007bc03dc0283061f00a0c01440283001500a0c2c2c028303c300a0c017c0283006500a0c2df4028306cd00a0c2d5c0283057900a0c1bdc028303f500a0c20ac0283016900a0c1004028306c500a0c1dcc0283014100c7c0fbc031f088d00c7c159c031f01f700c7c0674031f0cd900c7c144c031f0a8500c7c2e5c031f04ad00c7c2d9c031f0af700c7c1ccc031f08c300c7c19a407d9) (ReplayFast.packedGroup 3 0x1718510805c614aa0171861a805c6082e0171840b8106202d3073700b4c0f8c02d3041100b4c317c02d3057900b4c0c4402d30a5d00b4c16ec02d3083300b4c0fac02d3087f00b4c1a6402d3025700b4c2c0402d3018f00b4c0fdc02d3008500b4c020c02d3031900b4c016402d3005f00b4c036402d300fd00b4c132c02d3064d00b4c126c02d3033303824050619160141852e805060b7601418115805060d5e0141839b805060d020141812c8050607c60141820880506087a014184498050607ce014181fc805060d320141835b8050600020141805d80506177e01418580805060f76014181f08050602d20141820d8050607ae014180a0805c607ea017183b7805c6144201718497805c606ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16981f3805a614ba016981fc805a60d0201698357805a60e6e016981f1805a6082201698449805a604b20169821e805a619ba01698580805a60f76016981f0805a607ba016981ec805a6146e0169830f805a60e1e016982dd805a607ca01698218805a60d320169835b805a604ae016982bc805a612c601698209805a6130a01698226805a602d2) (ReplayFast.packedGroup 0 0x5a6177e016982ea805a607aa))))
def a4 : List (Nat × Nat) := [(0,0x35803c41c00c00570200082030), (123,0xed465d2e807141c008002a013406002000f806402200e), (160,0x1ac0cba0f107002b810004e02080f8060011), (180,0x1da8d6065d0e283c41c00c104001e009c04101f00c005e010)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1718646805c6132201718108805c6002201718186805c613fe054a8050c08ac01430c870050c0f5c014306fd0050c095c014302590050c096c014309ad0050c10c401430b010050c15e40143091f0050c104c014305630050c167c014305970050c09ac01430c8d0050c2644014304dd0050c0c3c014307070050c1eb4014302330050c150c0143035d03df40116177e00458580801161916004583dd8011607c200458083801160836004581eb801160282004584cb8011600020045812b8011604b20045812d8011607c6004581f2801160e6e0045834c801160d6e0045835e801160d5e00458340801160176004582dd801160802004580228028607ea00a1851080286031e00a180b88028614d600a182cf80286041a00a182a180286131600a18529802860cb200a18123802860142097680b8c0ddc02e3022900b8c321c02e303d700b8c1bf402e3038300b8c095c02e3025900b8c096c02e309ad00b8c2c0402e30a2900b8c1c1c02e307ad00b8c0d7402e30171013cc004404f306ff013cc1a3c114101718580805c614420171812b805c604b20171812d805c6041a0171833d805c60a86017181238294a008b0c870022c2efc008b0b010022c1eec008b03e10022c106c008b03d70022c1bf4008b03830022c095c008b02590022c096c008b09ad0022c10c4008b05790022c247c008b08350022c104c008b05630022c167c008b067b0022c28a4008b020d0022c163c008b07070022c1eb4008b098b0022c1b4c008b09c90022c26ac008b06590022c0864008b005b0022c0094008b004500b8c1b5402e30c8d00b8c1bfc02e30a1300b8c0bfc02e30a0d00b8c2bb4055d010780a08041e1916010784cb8041e00020107812b8041e04b20107812d8041e07c6010781f28041e08620107839b8041e0d320107835b8041e0d7a010783408041e0176010785808041e0026010780b88041e020e0279813b809e607ea0279813c80a560fae0295820980a5611220295839180a5604f60295811c80a561616029582e480a5607de0295860080a5611a20295838480a56052a029f855680a7e0076073c813dc1c8c04f70013013dc095c04f70259013dc096c04f70bbf013dc2c0404f707bb013dc0f8404f703dd013dc25d404f70873013dc130c04f7099d013dc020404f7030f013dc026404f700a30646409e6191602798000809e6028202798009809e60176027980b8809e6020e0279813c809ee1602027b834c809ee04ae027b812c809ee04b6027b813b809ee07ea027b81bb809ee1442027b81eb809ee132e027b81f1809ee07ca027b839b809ee0d02027b85df809ee0f76027b81f0809ee07ba027b81ec809ee0186027b811c809ee018e027b82e4809ee0fd2027b82b1809ee11a2027b8600809ee111e027b8305809ee083a027b837a809ee0f36027b8186809ee07aa027b80b5809ee191a027b84d8809ee00b6027b8033809ee0bb2027b8556809ee0b220798813cc2efc04f30b01013cc1eec04f303e1013cc0f7404f300d9013cc034404f30c8d013cc21cc04f3030f04ce409de0026027784cb809de07c6027781f2809de08620277812b809de0af20277847a809de0826027782b1809de104602778261809de010e02778040809de07760277806d80262020f01710083c004c020f09970083c095c020f02590083c096c020f03e30083c0f94020f07370083c1a64020f06bd0083c2efc020f0b010083c1eec020f03e10083c0f74020f05bb0083c1004020f01690083c0fd4020f0a210083c0834020f04170083c1ffc020f0a530083c2434020f03ef0083c24ec020f02750083c1724020f03ed0083c25dc020f010705c7409d60fd2067a8106c2c04041b030f0106c17fc041b005b0646405c60026017184cb805c604ae0171812c805c604b6017184d6805c607c6017181f2805c608620171839b805c60d320171835e805c60d0201718580805c602e2020d811580836041a027581fa809d6031e02758135809d6018602758535809d60fae02758209809d61122027584ba809d60b620cce8061c0ddc01870a9b0061c0eec018700c301f6409ae1602026b806c809ae01a2026b84c88333a041b022b0106c004c041b09970106c095c041b02590106c096c041b03e30106c0f94041b04310106c2c04041b05790106c23d4041b091f0106c104c041b08230106c16bc199d01718643805c60dfa01718009805c6132e0171812b805c604b20171812d805c607c6017181f2805c60e6e0171834c805c60d7a01718357805c60d0201718580805c60b7601718200805c602d2017181fa805c61722017181f6805c6031e017180d2805c60cf6017180b8808360ffe090c80d2c10c4034b0a6b00d2c1f5c034b041300d2c2244030d01718643805c60dfa0171812c805c602e201a58405806960e0e01a583d6826aa031f03e300c7c0f94031f0b0b00c7c1724031f0c01037f4061e0e46018780098061e12ea0187853c8061e0986018782638061e10d6018781758168202e3022900b8c321c02e306fd00b8c004c02e3025700b8c096402e3025b00b8c2efc02e30b0100b8c1eec02e303e100b8c19ec02e3080b00b8c243402e3070700b8c1eb402e308d100b8c0d7402e306e700b8c2a7c02e3023303b5405a60026016981f1805a607ca01698218805a604ae016982bc805a611ea01698209805a60ac6067a80a0c0f8c028303e500a0c322c0283073700a0c1a64028306b700a0c1af4028306af00a0c1a040283000100a0c02ec028303e700a0c2efc02830b0100a0c1eec028303e100a0c0f74028303d900a0c09640283025700a0c28dc02830a5d00a0c1044028305bb00a0c0fe40283089300a0c10f40283014100b4c1c3c02d3061f00b4c337402d303d700b4c0c4402d303db00b4c106c02d3016900b8c0fd402e3076f00b8c288402e30a5500b8c295c02e303ef00b8c30d402e3041700b8c1db402e3005900b8c190402e3041900b8c018402e3006300b8c019402e3081700b8c29d402e30c8300b8c11341619) (ReplayFast.packedGroup 3 0x8ed0083c3234020f030d0229401160002004586458011604ae0045812c8011602820045812d80116135a004581f18011607ca0045839b801160d320045835b801160d020045805d80116177e00458580801160f76004581f080116132e00458083801160836004581eb80116008a01718115805c60d8a01718050805c607ea017180c7805c602e2026b8061809ae14d6026b82cf809ae04d6027982a1809e6061e027983a8809e600b60c8c8135c321c04d703d70135c1bf404d70b010135c087c04d7098b0135c21cc04d7005b0135c264404d707070135c06ec0a0d017185df805c61602017183dd805c607c20171820d805c607ae0171812b805c604b20171812d805c6135a0171806c805c604d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d70083c106c020f03db0083c321c020f03dd0083c0f64020f06230083c095c020f02590083c096c020f09ad0083c0f8c020f03e50083c10c4020f06990083c1adc020f06bd0083c1a04020f05790083c258c020f08f50083c3024020f04130083c158c020f06790083c1054020f069b0083c28a4020f09790083c1874020f09890083c028c020f) (ReplayFast.packedGroup 0 0x83c2efc020f0b010083c1eec020f03e10083c1c3c020f))))
def a5 : List (Nat × Nat) := [(34,0xd6065d078838015c08002080f8060011), (80,0xed46af2fc07141c00d40648304100054028013c09a04101f00c0022004), (97,0x1dac2c00f9062830410006102f014009a020), (131,0xed46b032e87141c00c1057020009e04902080f8060010), (160,0xd6065d078838015c080027010407c030), (180,0x76a32e87141c00ce040015009e04901800bc040011), (195,0x1d58e0655406701900bc050027812408a03e01800bc040011), (199,0x76b32e974038a0f907883901c00d4060817c0a804f), (210,0x35797401c00ce03201800bc050027812408a03e01800bc040011), (262,0x38a080027812408203e01800a402200e), (314,0xd5e0fe06702000dc06102a013c092045018008002200e), (315,0x76a32e87141c00ce040015009e04d01800bc040011), (317,0x3ab1c0cba21c506082000c805e028013c09a04101f00c005e011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a880fdc297403f705b900fdc0f5c03f7091f00fdc10c403f705a900fdc2efc03f7070f00fdc28dc03f706ff00fdc003c03f70c2b00fdc30bc03f70c6b00fdc321c03f706fd00fdc096403f7025700fdc2c0403f7027300fdc016c03f700d900fdc25f403f7027700fdc275403f7067700fdc224c03f7043d00fdc032403f7014100fdc1f6c03f7031100fdc07ec1921027782bc809de130a00228139c297404e705b90139c0b5c04e709e50139c0f5c04e7091f0139c10c404e702590139c092404e70c870139c056c04e702cb0139c0f1404e701ab0139c224c04e701410139c20dc04e703190139c0c5c04e7096f0139c30d40a89015b81eb8056e04b2015b81248056e190e015b81e38056e0352015b84498056e0282015b841b8056e0632015b818b8056e12de015b861a81512028306fd00a0c0e0c0283070700a0c1eb4028309c900a0c26ac119d0023848f8008e0af20023802d8008e00be002384be8008e1052002382658008e099a002383838008e003a0023800c8008e0a5e00238011810da008b00010022c2efc008b0b010022c322c008b07bb0022c0f84008b03dd0022c0f64008b0c870022c1a04008b004500a0c089c0283014100adc1c3c02b7062300adc0f5c02b7038300adc106c02b706a900adc2cb402b7005100adc0dbc02b70b3d00adc187c02b7087704cf4050607c6014181f28050608620141864580506017601418000805060d020141839b80506008a014180e9805060af2014182098050604ae0141812c805060282015b812d8056e0d32015b835b8056e0d5e015b85df8056e1602015b83dd8056e07c2015b80ad809ce04560273813b809ce0d8a0273820d809ce07ae0273848f809ce0b3e02738135809ce1336027380688331a04d70c870135c1bf404d703830135c089c04d70bbf0135c2c0404d707bb0135c0f8404d702590135c1c1c04d707ad0135c266404d709c90135c276c04d70b4b0135c23bc10d901d385008074e044e01d385df8074e160201d383dd8074e07c201d381fa8074e07de01d385108074e06ee01d386008074e111e01d384368074e18a20c7a80adc0f8c02b7040100adc322c02b705bb00adc050402b7099700adc000402b7025700adc096402b7025b00adc011402b70a0100adc1cdc02b7083300adc0fac02b703e500adc1a6402b706b700adc1a0402b700bb00adc2efc02b70b0100adc1eec02b703e100adc321c02b7057900adc05a402b7056300adc106c02b703d700adc1bf402b70cd300adc247c02b702bd00adc167c02b70a2100adc2e4402b7067b00adc189402b7024700adc205402b70a5300adc034402b705ff015240506000201418022805061402014181138050619160141839b805061066014181f58050607c6014181f2805060d5e01418340805060176014181f380506177e01418580805060f76014181f08050604b20141864380506146e0141852e805060822014185d48050616f6014185228050610da014182dd8050607f20141844980506087a0141844b8050612d6014185108050603a6014181c180506167a014184a280506174a014182fd80506117e014185b1805061646014183128050604220141832d81b7a008b03e30022c0f94008b04310022c322c008b06b70022c1af4008b00010022c02ec008b0bbf0022c2c04008b07bb0022c0f84008b03dd0022c0f64008b01410022c011402b7070f00adc0f5c02b7041b00adc056c04d7022b0135c1b1404d7025d0135c0fd404d7025f0135c019404d700d90135c2d5c04d706f70135c09ac04e709730139c09cc04f30a75013cc104c04f30891013cc1c8c04f3058d013cc1cd41339026b81f1809ae07ca026b839b809ae0d32026b8340809ae177e026b8580809ae0f76026b81f0809ae07ba026b81ec809ae04b2026b834d809ae0186026b8063809ae0b92026b86008187a04bf0c87012fc2efc04bf0b01012fc1eec04bf03e1012fc0f7404bf03d9012fc188c04bf070f012fc095c04bf0259012fc096c04bf09ad012fc323404bf0991012fc0c3c04bf061d012fc262404bf0417012fc06ec04bf035d03df40976177e025d8580809760f76025d81f0809760e1e025d81eb809760836025d81ed80976190e025d81ee8097607b2025d83118097604ae025d812c8097604b6025d84d68097607c6025d81f2809760862025d834c809760d6e025d8340809760af2025d84b18097611ea025d8604809760826025d82b1809760cf2025d820a809760d36025d80b880976191a025d84c880976061a025d830e809761312025d84778114a02e300a300b8c036402e3009900b8c01fc0775015b85df8056e1602015b86458056e0f76015b81f08056e008a015b83878056e07ae015b820d8056e07b6015b86438056e07ba015b81ec8056e0c46015b80008056e04ae015b812c8056e0282015b812d8056e135a015b81f18056e07ca015b82188056e0e6e015b834c8056e0d6e015b835e8056e0d5e015b83408056e0176015b82dd8056e0802015b80838056e07ea015b85108056e1722015b81f68056e02e2015b81358056e1322015b86088056e04be015b812e8056e04e6015b853a8056e0826015b80328056e020a015b820a8056e0dee015b847e8056e1122015b85c78056e0e46015b81f78056e0e7a015b84478056e02b609ae8135c095c04d702590135c096c04d709ad0135c0f8c04d703e50135c1cdc04d706990135c1a0404d70bbf0135c2c0404d707bb0135c0f8404d703dd0135c0f6404d7069b0135c28a404d700c70135c172404d70c01030f405c6190e017185df805c61602017183dd805c607c2017181ee805c607b201718311805c6070601718387805c60e6e01718357805c60d020171812c805c60c3a017184c4805c60da6017184e4805c613560171810c805c602e2026b8646809ae061a026b8187809ae08a6026b857e8105a02e30c8700b8c2efc02e30b0100b8c1eec02e303e100b8c0f7402e303d900b8c188c02e3005f00b8c019402e30ce300b8c04a40c3d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdf86438037e0dfa00df85808037e00b600df802f8037e00c200df80328037e020a00df84be8037e124a00df82ac8037e099a00df84148037e0eba00df82aa8037e134e00df83838037e151e00df80718037e01be01fb8473807ee003201fb850d807ee05d208b080adc297402b705b900adc10c402b70bbf00adc0f5c02b7070f00adc28dc02b706ff00adc003c02b70c2b00adc30bc02b70c6b00adc321c02b706fd00adc096402b7025700adc2c0402b702d700adc247c02b709e500adc07ec02b70a2100adc295402b7054300adc0c3c02b7015b0139c016c04e702770139c25f404e709d506484056e04b2015b852a8056e0a86015b81878056e1602015b85108056e02b60273834e809ce0ee6) (ReplayFast.packedGroup 2 0x71c297401c70c2b0071c16e401c70c2f0071c0f5c01c70a370071c1bfc01c70c6b0071c096401c702570071c2c0401c7015b0071c0fd401c7076f0071c288401c70a550071c0fbc01c705430071c0c3c01c700df0071c016401c7069d0071c0c5c01c70cbd02a24037e0a8600df81878037e019200df85df8037e07ae00df83878037e001e))))
def a6 : List (Nat × Nat) := [(17,0x1da8d5e5d00a0830413a05e02a011407c030010007c02200e), (34,0x35819741e20e00570200082030), (111,0xd5e5f80a0830415008003f818408a04101f00c005e01f), (113,0x1ac0bf01c5078838018208003c018409c04c02080f806002f), (160,0x5d02aa03b81c80d4068033c18a0c10420138038018), (184,0xa0833810006e03081780a004f026811404000e), (233,0x1dac38a0f107203501820ae03c010407e030), (302,0xed46b032e87141c00c1057020009e04d02080f8060010), (303,0x7142800f9064830410004f02080f8060010), (309,0xba01c506a03241820ae042010407e018), (315,0x1da8d5e5d00a0838018209d02a011407c030010007c02200e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb86498002e037e000b84928002e0eba000b81168002e00160157837c8055e098a015781ea8055e0416015783cc8055e08d20157825a8055e0736015784428055e1266015781a88055e02a20157835c8055e0a82015784498050202a30a3700a8c1bfc02a3025700a8c09dc02a3064101394038e077200e381158038e177e00e383878038e04b200e3812b8038e190e00e385808038e0d8e00e380ba8038e141600e385358038e05a200e381888038e194e00e385108038e17ee00e3802c8038e063202d2801dc2efc007703df001dc0f6c007703d7001dc1c3c00770a37001dc1bfc0077000f001dc095c00770259001dc01c40077022b001dc2c04007700af001dc038c00770159001dc016c00770025001dc00ac0077003b00a8c249402a3075d00a8c1be402a303d500a8c1e6402a3027900a8c0c4402a3083700a8c0c1c02a3030900a8c0c5402a3031700a8c14f402a3098b00a8c000c02a3096700a8c176c02a304d700a8c14ec02a3021500a8c087402a3036f00a8c0d8c02a3015700a8409e6146e0279837f809e6190e0279837e809e60706027985df809e60e1e0279812c809e6160202798383809e60f5a027981ae809e603f602798064809e604e6027982bc809e6130a027983ad809e60d72027982a7809e611260279821e8050204e703f50139c1dbc07dd01fb8356807ee043204ca80acc2efc02b303d700acc1c3c02b300af00acc022c037d00e385df8038e07be00e381ed8038e07ae00e383878038e015e00e380078038e04ae00e3812c8038e00e200e381158038e190e00e385808038e140e00e383638038e02f200e380ba8038e141600e381888038e011600e3802d8038e01a200e3802c8038e063200e3818a8038e0a7a00e384a88038e0af200e384c28199201170bbf0045c0f5c0117070f0045c2c04011706df0045c32fc13150009800080026190e000980228002607be000981ed8002607ae0009837e800260706000985df800260e1e0009829c800260176000986458002604b20009812b800261602000980048022e04b6008b80098022e135a008b80718022e0ee2008b80fd8022e0116015986468056613220159818680566061e01598383805660f5a0159829d805660a86015984778056610ca01598315805660a7a015983488056602b202738209809ce0862027382a7809ce0d92027382a3809ce1392027383cb809ce037e027384ff809ce0fd602738012809ce10f6040680acc321c02b303db00acc0f5c02b306fd00acc0c3402b3053b00acc0c3c02b3054300acc18ac02b3035d00acc262c02b3030300acc2efc02b3070f00acc2c0402b3045b00acc15e402b30ab100acc277c02b30ae500acc22dc02b3020f00acc0d4402b3066300acc1e5c02b307eb01644022e177e008b81ef8022e07b6008b81eb8022e0e1e008b829c8022e0026008b85808022e00b6008b8045805660d92015982dc805660bde01be8045c2efc011703df0045c0f6c011703d70045c1c3c011705390045c004c01170b010045c095c0117005b0045c25f40117005f0045c0174011707710045c10c401170a6b0045c104c011705b50045c116c011705790045c2ac40117008b00acc085c02b3031100acc162402b30c2b00acc056c02b301590139c086c04e70b710139c2c7c04e70b210139c006404e704370139c32ec04e702390139c22f4168d015981bb805661602015985108056607be015981ed8056607ae0159829c8056600ca015985ab805660df2015981ea80566177e015983878056600260159812b8056600b6015984be8056600ce0159803080566190e0159837e805660706015983d5805660dfe015986008056601ce015985e6805660a7a015985098056602b202738376809ce132a0273859e809ce029207ae8045c1f5c011708910045c10c4011704130045c0f6c011703d70045c29ac01170bbf0045c1c3c011705390045c004c01170b010045c095c0117005b0045c25f4011700650045c017c011707710045c321c011706fd0045c0964011707070045c1eb4011701bf0045c02ac01170c250045c32e40117015b0045c1bfc011709ab0045c20a40117008b0139c2d1c04e70b1b0139c234404e700730571407ee191601fb8000807ee008a01fb81ef807ee0a7201fb81ed807ee07ae01fb805d807ee001201fb8071807ee177e01fb8387807ee002601fb812b807ee160201fb8056807ee008e01fb802d807ee00ba01fb8032807ee098e01fb8261807ee16ae01fb8105807ee041e01fb837c807ee07aa01fb80df807ee042e01fb82c4807ee000601fb8547807ee185601fb84c5807ee103601fb83cc807ee03f60273848f816e203f7014900fdc321c03f70b0100fdc0fd403f70a2100fdc0ddc03f709df00fdc190c03f7036b00fdc1bac03f7023302d6406fe177e01bf8387806fe160201bf8261806fe041e01bf8263806fe041601bf8643806fe0dfa01bf8383806fe199e01bf838a806fe037e09228023c095c008f02590023c096c008f09ad0023c321c008f03df0023c0f6c008f03d70023c1bf4008f03830023c2efc008f070f0023c14e4008f0b010023c3234008f08370023c0bfc008f030d0023c0c3c008f07070023c1eb4008f053b0023c150c008f035d0023c23bc008f08650023c14f4008f06910023c011c03f706ff00fdc27fc03f7092105154011e015a004780098011e018e004783568011e0432004785988011e008e08e08071c095c01c702590071c096c01c709ad0071c2efc01c7070f0071c321c01c70b010071c05dc01c701750071c32dc01c70a0b0071c016c1321000985df8002607ae000983878002604b2000986438002616020009851b8002614ba0009863580026185e000982dc800261856000982188002601c6000986188002614d60009820980026061e0009822d800261562000985108002602b60009844980026087a0009861a800260282000982a280026042e0009800180026062e0009842d800261322000980048323a02b703c700adc0f140591) (ReplayFast.packedGroup 3 0xfb822d803ee0af200fb8558803ee04e600fb8510803ee0c8200fb80ab803ee0a0a00fb8234803ee0dde00fb81e5803ee137200fb83b9803ee06aa00fb810a803ee073a00fb853e803ee0a0200fb827d803ee099a00fb8125803ee07da00fb8477803ee01f601bb82fe814f202af0b0100abc288402af0c8700abc0f5c02af06fd00abc0d7402af025900abc22d402af01bb00abc24cc02af090500abc0d4402af0a5500abc1dcc02af02ab00abc22a402af030f034e4002e190e000b81ef8002e07b6000b81eb8002e0dfa000b83838002e06ba000b81ba8002e0f5a000b85df8002e0e1e000b851b8002e0dfe000b80078002e04ae000b812c8002e00e2000b85808002e00b6000b802f8002e00ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe30005c08ac00170c870005c1bf4001702590005c1c1c001707ad0005c002c01f700fb00abc1ae402af054f00abc150402af0a0900abc10f402af08930652403ee190e00fb81ef803ee07b600fb81eb803ee0dfa00fb81ae803ee06ea00fb851b803ee0dfe00fb812b803ee04b200fb8038803ee077200fb8115803ee160200fb8218803ee0826) (ReplayFast.packedGroup 1 0x5c0f7c001703db0005c0f5c00170bbf0005c1c3c00170a370005c1bfc0017000f0005c00ec0017))))
def a7 : List (Nat × Nat) := [(4,0x6b0078838015c080026010407c030), (5,0x1ac0cb81c5078838018208003c013809a04101f00c005e018), (29,0xcb81c5078838018208003c018409c04d02080f806002f), (35,0x32e07142800d406082b8100061027810407c030), (69,0xbf0110060818409a04101800bc03200e), (113,0x1ac0ba01c5070035418208003c018009a04101f00c005e00e), (168,0x357974038a141070030413a07802f815009c03e018008002200e), (172,0x17e02200e006a03040c204d02080c005e00e), (173,0x38a0e50700180098048), (223,0xba0110070035018205002080c003000e), (253,0x4781780a004e825010006102f014007c030010007c02200e), (313,0x76b0e281f80f004e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb8351802ee187200bb8022802ee062600bb82f6802ee07c600bb81f2802ee01e600bb802f802ee07e600bb821f802ee0af200bb812c802ee049200bb81ae802ee017600e3830f8038e002a00e386408038e0daa00e385ba8038e0f0a00e381f68038e043200e381f78038e042a00e380ef8038e03ea00e380718042e16ee010b81e28042e0356010b849f8042e0ffa010b807d8042e0216011582428045606ce011581bc8045606e2011583f180456093e011582568045614ca011580aa82a1a021701b30085c21c4021705350085c1f8c0217024b0274403ee031600fb8085813d201c701a90071c071c01c701db0071c1f9c14fd00dd858080376078600dd806c8037607e200dd812b803760e3e00dd804f81caa01770c87005dc2efc01770b01005dc1eec017703e1005dc0f74017703d9005dc188c0177012d005dc1734017703f1005dc036401770045005dc0414017700fd005dc03cc017703f3005dc17b4017706a3005dc101401770c39005dc227c017700bb006ec09b401bb0621006ec326401bb0453006ec1ef401bb0bc1006ec09c401bb01670134402ee07e600bb83ce802ee190e00bb85df802ee160200bb83dd802ee07c200bb81ee802ee07b200bb8311802ee025a00bb8443802ee062600bb8127802ee07e200bb821f802ee0af200bb82e6802ee077a00bb8313802ee100200bb8133802ee0a7e00bb85ff802ee12ca00bb81f7802ee15ce026e8022c08bc008b06a30611400ee0626003b8127800ee0b9a003b801b800ee07ae003b81ed800ee07be003b8580800ee0786003b806c800ee00ce003b8032800ee00c2003b802f800ee00b6003b81f9800ee07e2003b821f800ee0af2003b85df800ee0f76003b81f0800ee07ba003b81ec800ee04ae003b8643800ee0026003b8056800ee12fa003b859d800ee0ef2003b8395800ee0986003b8119800ee016a003b805c800ee0162003b8394800ee0416003b82f6800ee041e003b8611800ee1872003b811a800ee0776003b85c0800ee0a6a003b811b800ee065e003b81f6800ee19c6003b8022800ee0176003b85f1800ee0c36003b8443800ee0f3a003b801d8037604fe00dd81e280376035600dd80be80376112600dd824380376034e00dd80eb8037603a200dd820b80376110600dd832b8037603b200dd81d980376083200dd83c88037603c60466801dc1e7400770887001dc0964007703c7001dc27d40077003b006ec046c0f2d00bb81c4802ee07ae00bb81ed802ee07be00bb861c802ee184600bb81f9802ee07e200bb82f0802ee0bbe00bb82ee802ee087e00bb81ee802ee07b200bb812b802ee06ba00bb8371802ee0dea00bb81ea802ee0f3200bb805d80376052e00dd80d58037602fa00dd85dd80376090e00dd820e80376048200dd80eb8037617f200dd83ac8037606760722805dc0fcc017703f1005dc0964017703c7005dc06a4017701db005dc27d40177049d005dc1e5c017701a1005dc067c01770115001d4011601e600458030801160bc20045821f8011604ae0045830b801160c2a00458443801160f3a004580898011600760045814280116078a004580d58011602fa004583ca80116090e00458126801160482004580eb8011603a2004583a98011609a600458141801160cda0045818581fe2007703c7001dc06a400770585001dc076c00770883001dc127400770183001dc0644007704ab001dc1e5c007703af0237400de1602003781e1800de01b200378032800de00b6003781f9800de07e20037821f800de0af20037812c800de04ae00378643800de177e00378387800de124e0037837e800de030a00378009800de015a003782cd800de0dfe0037859d800de0ef200378395800de041e00378119800de04160037803d800de0bda003781dd800de0b2e0037811b800de0012003781fa800de0faa00378005800de0e0e00378059800de0b82003784f4800de05d6003781f6800de0f9a003785c8800de0712003781da800de088e003784f9800de0afe003781f7800de0fda02ac8005c04b40017037d0005c0d7408f1000981dd80026046e0009821f800260af200098127800260172000985c0800260e0e000981f680026071206e28000c322c00030c870000c0004001300450004c0f7c001303db0004c14e4001303d70004c1bf4001303830004c0024001707130005c01240017004d0005c014400170cc5066140026190e000980228002607be000981ed8002607ae0009837e80026177e00098387800260a7200098000800260176000986458002604b20009812b800261602000980048002e00160037812d800de0026003784d6800de007600378071800de01160037802d800de006e00dd864680376132200dd818180376061a00dd8187803760e0e00dd83d6803760a7600dd82a180376131600dd84778037610ca00dd83488115a01170bbf0045c0f5c0117070f0045c029c01170b010045c21cc011704c70045c06fc0117000304c5400ee04ae003b812c800ee04b6003b84d6800ee177e003b81ef800ee07b6003b81eb800ee0e1e003b829c800ee0026003b8115800ee190e003b800f800ee00b6003b8023800ee106e003b80ba8282a003f022b000fc0f5c003f0259000fc095c003f0c87000fc2efc003f008b000fc0564003f017505054002e04ae000b812c8002e00e2000b82208002e0772000b85df8002e07be000b81ed8002e07ae000b83878002e0492000b85808002e146e000b837f8002e001e000b801d8002e0016001f81888007e01f6001f84c88007e060e001f81848007e062e001f84c58007e197e001f80018007e003e00dd80158037609b200dd826b80376098200dd825f80376067a00dd800e8037608b200dd806e8139201f70bbf007dc0f7c01f703db007dc0f5c01f7070f007dc28dc01f706ff007dc003c01f70257007dc096401f70071007dc321c01f706fd007dc2c0401f7005b007dc018c01f70c93007dc32fc01f70151007dc150c01f7098b007dc150401f70a55007dc29241469) (ReplayFast.packedGroup 3 0x3b821f800ee0af2003b85df800ee0f76003b81f0800ee07ba003b81ec800ee04ae003b8643800ee007600bb8022802ee0c4600bb8202802ee017600e3830e8038e017200e383be8038e09ba00e3836c8038e108200e385658038e0d2e00e3841f8038e099200e381f78038e0ef600e381108038e0bce00e380198038e082a00e380718042e0c3e010b836a8042e0c06010b8197815ba01c703810071c1f8401c701230071c059c01c7053f0071c1da401c700bf0071c07ac07d900bb8643802ee177e00bb8580802ee191600bb83dd802ee07c200bb81ee802ee07b200bb8000802ee007600bb8311802ee0b9a00bb801b802ee07ae00bb81ed802ee07be00bb81e1802ee01b200bb81f8802ee01ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d7001dc0f6c007703df001dc0374007705ed001dc2c04007703c3001dc03640077024f001dc00ec017700a5005dc0eec017700bd03a5400ee0626003b8000800ee0b9a003b8645800ee07e2003b801b800ee07ae003b81ed800ee07be003b806e800ee0bda003b8580800ee0786003b8082800ee01e6003b806c800ee00ca003b802f800ee07e6) (ReplayFast.packedGroup 0 0x1dc0004007705cd001dc322c007703f1001dc00dc0077))))
def a8 : List (Nat × Nat) := [(0,0x1ac01e20e00570200082030), (4,0x6b12e8058013e09d04602000f206102f01640a0020), (5,0x1f20d804f8274132088), (15,0x17e038a11007003040c204d02080c005e00e), (27,0x1ac4ba01c5078830010006102080f806002f), (29,0x1e20e006002b810007902080f806002f), (34,0x1ac4cba1c50b00354100079030813c098020), (69,0xbf0110070035018204f026810406000e), (110,0xcba1c5070030010006102a810407c030), (125,0x8003c41dc0d006483141800ae04c8240112030)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b8611800ee07ea003b805d800ee01c6003b8158800ee0e0e003b80d58170a006f0b01001bc0f0c006f00d9001bc028c006f0c8b001bc0fc4006f0bbf001bc1eec006f03e1001bc0f74006f03d9001bc0004006f05df001bc1bdc006f05cd001bc1784006f05dd001bc10fc006f0257001bc00dc007703d7001dc0f6c007703df001dc0374007705ed001dc00ec00ff0441003fc1d2400ff00a5003fc1c8c00ff08fd003fc2cec00ff03bb003fc02f400ff007f0054c15bc01530323004e400ee1916003b81f8800ee177e003b8580800ee0f76003b81f0800ee07ba003b81ec800ee0216003b801d802a60c3e00a9800a802a200770c8b001dc00040077043f001dc1774007705e1001dc2efc00770b01001dc1eec007703e1001dc0f74007703d9001dc177c007706f7001dc0f0c00770065001dc173400770037001dc0f5c007703db001dc0f7c0077003b005fc042c017f08e5005fc0454017f0c87005fc188c017f0579005fc0fd4017f03f1005fc0374017f05ed005fc0364017f0259005fc095c017f011b005fc1874017f04f1005fc02fc02530a990094c09b402530b3b0094c0eec0253083d0094c02cc025302370094c27a4025303ed0094c07f4025303890560402fe177e00bf8580802fe191600bf83dd802fe07c200bf81ee802fe07b200bf8085802fe000200bf82e6802fe006e00bf81eb802fe07b600bf81ef802fe01ba00bf801d802fe087e00bf82ee802fe0bc200bf82ef802fe0dee00bf81e1802fe00ca00bf8472802fe022a00bf808d802fe0c3a00bf8643802fe0c4600bf82bc802fe07ea00bf81f8802fe0bda00bf806c802fe04ae00bf85c8802fe07da00bf805f804a61676012981dd804a6016609e8805fc0004017f043f005fc15e4017f0c87005fc2efc017f0b01005fc322c017f07bb005fc0f84017f03dd005fc0f64017f010b005fc188c017f003b005fc0fd4017f0b91005fc0fb4017f0319005fc0fcc017f03c7005fc224c017f03bd005fc1734017f0037005fc0f5c017f03db005fc0f7c017f00dd005fc1774017f05e1005fc177c017f06f7005fc0f0c017f0065005fc2394017f0115005fc046c017f061d005fc221c017f03f1005fc17b4017f0105005fc03f4017f00d9005fc095c017f008f005fc20fc017f00bf0094c1b3c025306d90094c2e4c025302330094c20f4025303ef0094c079c025301f70094c2fa4025308670094c114c025301d502ec402fe087e00bf82bc802fe07ea00bf85c8802fe07da00bf8449802fe110e00bf8202802fe0b9a00bf811b802fe017e012984f4804a60a9a0129829f804a6092a01298092804a6031a0129824c804a604a2012983c0804a607de012980ce804a603ee012980f7804a603e6012984578219a015300010054c10fc015305790054c00ec015303f50054c173401530c8b0054c0fc4015300370054c0f5c015303db0054c0f7c015300dd0054c17b401530b010054c0f0c015300d90054c017c015302570054c2efc015306d50054c1e14015300a90094c2a6402530b3b0094c0eec025303270094c0cbc0add00a98000802a60b9a00a98645802a607e200a9801b802a607ae00a981ed802a607be00a9806e802a60bda00a98580802a6078600a9802f802a60f0a00a98643802a6177e00a983dd802a607c200a981ee802a607b200a98311802a6087e00a982bc802a6007600a981fa802a601b200a9812b802a6172200a981f6802a601520129859d804a6077601298193827a2015300010054c10fc015305790054c321c01530bbf0054c2c0401530c8b0054c1eec015303e10054c0f74015303d90054c188c0153003b0054c0fd401530b910054c0fb4015303190054c0fcc015303c70054c224c015301a90054c0ef4015305cd0054c0fc4015300370054c0f5c015303db0054c0f7c015300dd0054c17b4015303c30054c017c015307850054c1b54015308e50054c0f8c015303e50054c0414015300650054c018c015300610054c1774015302590054c095c015300a90094c023c0253083f0094c1324025302e70094c0bbc025304370094c260c025300770094c0b7c025302430094c07dc0253012900aac160c02ab051300aac098402ab024100aac0c3c09b101298132804a614fe01298122817da02370c87008dc2efc02370b01008dc1eec023703e1008dc0f74023703d9008dc188c0237035d008dc10fc02370579008dc0fd40237037d008dc0fc4023705ed008dc0f5c023703db008dc0f7c023703c3008dc036402370067008dc019402370257008dc04b40237068f008dc14d402370885008dc1f6402370125008dc0fb40237011b0094c152402530a990094c2cec025303bb0094c2034025302330094c0c9c025302370094c0fe4025305530094c12cc025307bf0094c0e0415a9011b81f98046e110e011b81f88046e0a4e011b83ce804a2022b03f1008ac0964022b0257008ac2efc022b0177008ac05d4022b0b9f008ac255c022b0ab7008ac098c022b0723008ac23f40e69010b80008042e087e010b82bc8042e0076010b81fa8042e0b9a010b86458042e07e2010b801b8042e07ae010b81ed8042e07be010b806e8042e0bda010b85808042e0786010b806c8042e00b6010b81f98042e04b2010b812b8042e177e010b80098042e015a010b84bd8042e0faa010b83bc8042e0986010b81dd8042e0466010b81058042e00f6010b81078042e046e010b86118042e1872010b805d8042e0a92010b83b98042e07f2010b84338042e078a010b80d58042e09ce010b81268042e1126010b82898042e091a010b82438042e1086010b827a8042e0346010b80c08042e07de010b81bd8042e0dd6010b85cb8042e06d6010b827e82b22017703c7005d4038e0faa00e381f98038e04b200e381be8038e001600e381e58038e087a00e3805d8038e0ee600e385c68038e10ce00e386298038e0f8a00e3861d8038e03d206d0805dc0fcc01770893005dc1f5401770585005dc2364017708af005dc220c01770c3b005dc079410cd) (ReplayFast.packedGroup 3 0x7f80bc801fe08be007f801d801fe1656007f8636801fe07da007f818c801fe1702007f806c80f02007703f1001dc117c00770313001dc02b400770257001dc2c0400770045001dc308c007700d1001dc20840077007d0263400de1916003781f9800de07e200378000800de087e003782bc800de0b9a003782ef800de177e00378580800de0f76003781f0800de04ae00378643800de07860037802d800de00be0037806c800de006e003b820d800ee0a72003b81eb800ee07be003b8387800ee124e003b837e800ee01ba003b8056800ee0b36003b832a800ee0bda003b859d800ee0776003b8107800ee0ef2003b82cb800ee0466003b811b800ee0416003b81a1800ee00f6003b8004800ee105e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f803f802ee111a00bb8054802ee07da00bb818c802ee078200bb806c802ee100e00bb82f682e02015302270054c07d40153094d0054c2f3c0d4d007f8189801fe049e007f8000801fe0b9a007f8645801fe07e2007f8056801fe0026007f821f801fe0af2007f801b801fe00a6007f81f7801fe044e007f81f9801fe04b2007f812b801fe1602) (ReplayFast.packedGroup 1 0x1fe0002007f82e6801fe1916007f81f8801fe015a007f81f9801fe087e007f82bc801fe006e007f8029801fe07de007f80ef801fe1602007f8127801fe0626))))
def a9 : List (Nat × Nat) := [(27,0x7883801800ae040010407c030), (29,0x6b132e87141aa0c004001e40c204c02080c002200e), (63,0x3c41c00c005702000f204c02080c005e011), (84,0x1c507f83f41e20ee06f02b808203f), (113,0x358997438a0f907883701b00d4060027413208c044021010005e02080f8060011), (141,0xd625d10e283501800ae04f8264100078030815009804101f00c005e010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ff00c5c032403170c8700c5c00dc0317001d00c5c249c031703df00c5c060c031700b900c5c085c03170a5d00c5c2f240317018100c5c30e40317000f00c5c1bf40317038300c5c0c4c0317043f00c5c15e403170bbf00c5c2c04031707bb00c5c0f84031703dd00c5c09640317025700c5c09240317071f00c5c136c0317007f00c5c08dc0317071b00c5c0c040317030900c5c0c640317031500c5c0c5c031703ed00c5c10540317020100c5c2f1c0317074d00c5c224c03170bf100c5c309c0317053300c5c05bc0317016b00c5c000c03170b9900c5c1984031706e100c5c0d8c03170b3d00c5c085403170a1104674060e14ba018385e48060e03020183837e8060e0f5a018380b381c1a030301ab00c0c06a40303054901fc4059e07060167852e8059e1872016784e48059e17920167812c8059e02ae016781fc8059e0a92016781e38059e1126016784d58233a02af025900abc0f1402af089306524013e00b6004f802f820a2003b001d0027c0f5c009f03db0027c0f7c009f0c230027c2974009f00b500274007604b2001d81ca8007604ae001d80ba8007602ee001d81c980076045e001d818980076087e001d82bc800760dca001d82ee80076190e001d85df800761602001d8505800760172001d802780076146e001d852e800760dfe001d861180076001e001d84948007607be001d81ed80076025a001d838d8007600b6001d802f8007601b2001d80798007612fa001d8265800760f0a001d826d800760efa001d818d80076065e001d800e810a2025b03190096c0c5c025b03ed0096c24540a89007f802d801fe00be09b68027c0964009f02570027c2c04009f025b0027c02b4009f045f0027c26b40e4d00378000800de087e003782bc800de0b9a003785df800de160200378645800de0f76003781f0800de04b20037812b800de190e003781f8800de006e004f803f8013e0836004f829c8013e07ae004f83878013e124e004f837e8013e015a004f8027804b607ea012d8189804b6025a015783a48055e00e2015782f68055e0b2e015783338055e126e0157802b8055e07da015780688055e062a0157818b8055e0b36015782c98055e0b2a0157820a8055e0a8a015781078055e0412015782a18055e03ba015780a281e7a009f02270027c0fcc009f0bbf0027c2c04009f07bb0027c0f84009f02590027c1f54009f01550027c013c02af0a4500abc21b402af0b2700abc0dcc02af038100abc0fbc02af0b3d00abc077c02af01e9023b4013e02aa004f83ea8013e044e004f84438013e009e015780ef8055e08ee015783658055e03d2015784428055e15b606a68027c0554009f03e10027c1bec009f03ef0027c055c009f06710027c013c02cf004b00b3c070402cf041500b3c18ec1109015783ea8055e0df6015783968055e07de015781c48055e0ce2015783b28055e094a015783a68055e115e087c80aac1f5402ab06b300aac0e4c02ab00bb00aac0dcc02ab06fb00aac29b402ab09410232404b60002012d85df804b61602012d8645804b60f76012d81f0804b600fe012d820d804b607ae012d8493804b60e1e012d829c804b607be012d801b804b607e6012d81f8804b6087e012d82bc804b60b9a012d812b804b60626012d805f804b6022a012d806c804b601a2012d802b804b60632012d818a804b6062e012d81f6804b6082a012d82a2804b602aa012d832a804b202ab022700aac291402ab0b2700aac0fbc02ab01df00aac223402ab01f504e3404b6190e012d85df804b61602012d83dd804b607c2012d820d804b607ae012d837e804b60e1e012d8113804b607e6012d8443804b60252012d8338804b607de012d80ef802a2025301230094c0fcc025303f10094c32d402530b830094c1c1c02530589041740456177e01158580804560f76011581f0804560836011581eb804560e1e0115805680456190e0115837e80456044e0115821f804560af20115812b804560cea011583518045616760115841780456017201158058804560e0e0115829a804560216011585228045610da011585938045608aa011581b88045606c60115835a80fba0217012d044f402fe07e200bf812c802fe04ae00bf80bb802fe02ea00bf801d802fe156e059e803fc00dc00ff0227003fc322c00ff03f3003fc000400ff043f003fc15e400ff05cd003fc2efc00ff0b01003fc1eec00ff03e1003fc096400ff0053003fc0fbc00ff01df003fc02fc00ff007f0085c0fd4021707d50085c02ec0217088d0085c2e8c021706cb0085c2cbc021708850085c1a9c02170adb0522401fe0002007f82e6801fe1916007f81f8801fe04ae007f812c801fe006e007f805f801fe00fe010b80388042e0bda010b821f8042e0bc2010b82208042e0e46010b83a48042e0772010b80568042e07e6010b82bc8042e00a6010b81f78042e03be010b80288042e1602010b81278042e0626010b849b8042e0cce010b80688042e01b6010b81f68042e0152010b84468042e039a010b85038042e02ea010b83d481712017f0c8b005fc0fcc017f043f005fc15e4017f0053005fc0fbc017f01df005fc0144017f004d005fc0124017f0227005fc2efc017f0b01005fc1eec017f03e1005fc0f74017f03d9005fc095c017f0c87005fc1c3c017f0623005fc114c017f061f005fc0f5c017f0cb5005fc2f9c017f01cd005fc0f6c017f0b2d005fc1874017f03ed005fc0d8c017f0b0f005fc0e04017f0123005fc0c44017f0319005fc243c017f01f7005fc2d24017f03c1005fc0944017f01f1005fc0fd4017f0119005fc03f4017f052d005fc2214017f023104f4401fe1916007f81f9801fe0002007f821f801fe0af2007f801b801fe00a6007f81f7801fe03be007f8026801fe0092007f8113801fe177e007f8580801fe0f76007f81f0801fe04b2007f803f802fe07ea00bf83ea802fe017600bf8446802fe174600bf8365802fe078e00bf8597802fe110a00bf8160802fe15b60a44805dc1acc01770391005dc0e540e31) (ReplayFast.packedGroup 3 0x181007ac28dc01eb06ff007ac003c01eb0313007ac10fc01eb0579007ac116c01eb06e5007ac2efc01eb0b01007ac1eec01eb03e1007ac096401eb0249007ac03d40317089500c5c0fbc031701df00c5c22340317094700c5c297c03170a4d00c5c237c0317094900c5c1c6c0317041d00c5c0fb40317005f00c5c201c031709bb0323403d6000200f582e6803d6190e00f58645803d6006e00f5800e803d6124e00f581ef803d6030600f5805c803d6146e00f5837f803d6001e00f58189803d60bba00f5812b803d6160200f58064803d6031600f5806a803d601a200f5806b803d601ea01918265806460f0a019184be806460efa019183448269a0317000100c5c173403170c8b00c5c28dc0317))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18b80648062e0172018b81898062e087e018b82bc8062e04ae018b81248062e1602018b838f8062e09b6018b803f8062e046e018b838d8062e0d3a018b818c8062e025a018b81f68062e076e018b81008309a01eb0001007ac173401eb0c87007ac322c01eb0037007ac007401eb0927007ac0f7c01eb0183007ac02e401eb0a5d007ac2f2401eb) (ReplayFast.packedGroup 0 0x62e0b9a))))
def a10 : List (Nat × Nat) := [(14,0xd621c5078835418208003c818409804101f00c005e011), (27,0x3c41c00c00570200082030), (39,0x50418209d04c817807c030010007c02200e), (63,0xd625540a081fc0c205402280f806002000f806402200e), (93,0x8003fc1f20d506282b808203f), (95,0x6b132e955038a0d506002000f20610260104060011), (122,0x18d4bf25d0078838015c08003c813809804101f00c005e011), (133,0x35019e0be04f8274132084), (138,0xd621c50b0035019e0ae04001e40c204f026010407e02e), (148,0xba01c508803781800be05d82dc15c0ad04f8274098030017008002200e), (150,0x3b597e01e80f106e030408203d), (170,0x1f20f106a83141800ae04e810407e011), (171,0xe283c41a80d006783241820a004e826410804e), (179,0x32e955038a0f106a03401820a004e826409c04c), (192,0xcba0f1068833c098048), (193,0x1974ba05540e283c41a80c10270130038018), (197,0xd6265d2fc155038a160078838019e0c104001fc0f204c024010407c03000f806402200e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5d000ec09cc003b0af9000ec308c003b02a7000ec0f7c003b030f000ec0f6c003b00df002c40036006e000d8000800360b9a000d85df800361602000d8645800360f76000d81f08003604ae000d818980036003a000d820d800360a72000d81eb8003607be000d8493800360136000d8006802d6015a00b58646802d600b600b5806c802d60caa00b5859d802d6017201be8006c322c001b00010006c1734001b00370006c2efc001b0b010006c1eec001b03e10006c0074001b041b0006c14e4001b03df0006c026c001b03130006c10fc001b05790006c0964001b0a5d0006c2f24001b082f0006c0034016b005d005ac1c6c016b069d005ac0c64016b0317005ac0fb4016b0545005ac08041979000d8000800360b9a000d8643800361916000d801b80036177e000d8580800360f76000d81f080036003a000d820d8003607ae000d8493800360a72000d81ef800360136000d80c1800360172000d852e800361792000d80c080036105e000d851b800360dfe000d818980036087e000d82bc8003608b6000d83728003604b2000d805a80036025a000d80068030608c200c182e08030605f204c0805ac085c016b041b005ac0924016b0bbf005ac2c04016b0895005ac0fbc016b01df005ac251c016b08d7005ac237c016b0a8f005ac147c0a95009b81eb8026e04b2009b812b8026e190e009b85df8026e1602009b81178026e02ee009b80ba8026e1846009b85058026e14ba009b806981a8a003b0313000ec093c003b0037000ec0004003b043f000ec15e4003b05cd000ec2efc003b0b01000ec322c003b07bb000ec0f84003b03dd000ec0964003b0257000ec0074013700c1004dc0f5c013703db004dc0f7c01370167004dc096c013700ad004dc323401370013004dc016c013700a3004dc03640137097d004dc131c01370b3b004dc19d4013700b5004dc02c401370729004dc17b401370c39004dc2e04013703bb004dc0fb401370237004dc0cb401370201004dc0e140137074d004dc02640137009b00c5c091c031700e500c5c0b9403170bf100c5c1e0c0317057f020c4059e07ae016781ed8059e07be016782e68059e003a016781898059e087e016782bc8059e177e016785808059e0f76016781f08059e07ba016781ec8059e04b20167812b8059e0492016786438059e14ba016785e48059e1872016780c08059e029e0167838d8059e00ba016780798059e020a016780ab8059e1866016785e38059e082e016780b38062e01ea018b8007803b202cf00b900b3c000c02cf077d00b3c17ac02cf056d04de4055e07b60157821f8055e0af20157822d8055e0dca015785df8055e1602015783dd8055e07c20157812c8055e04920157844a8055e07de015780ef8055e111a015784a38055e14be015785288055e11be015784a48055e082a015785e081072029f0bbf00a7c2c04029f07bb00a7c0f84029f03dd00a7c0964029f031900a7c0c5c029f03ed00a7c1064029f020100a7c051c197900ed8064803b607b600ed81ef803b6179200ed852e803b6062600ed8127803b6087e00ed82bc803b6177e00ed8580803b60f7600ed81f0803b604ae00ed8124803b600be00ed806c803b601e600ed8082803b60f0a00ed833b803b6168600ed810a803b6047a00ed819b803b60ea600ed819a803b60efa00ed8126803b601da014f83c78053e0e52014f820e8053e07da014f82ae8053e06de014f81008053e184e014f820a8053e02d6014f81b18053a01eb0a5d007ac2f2401eb0181007ac30e401eb0a37007ac185c01eb070d007ac186c01eb0157007ac1ea402cd00c1864580306000200c182e680306006e00c1800e80306062600c1812b80306160200c18060803d6015a00f58646803d6002600f5802d803d601b200f580df803d601720b3a8060c322c018300010060c1734018300370060c00740183043f0060c15e4018302570060c2c0401830a370060c2974018306ff0060c003c018300f50060c0f6c0183012d0060c0fbc018301910060c085c018300b90060c27140183088d0060c297c018309490060c0fb4018303190060c0d2c0183018b0060c1c6c0183080f0060c0304033f09e900cfc017c033f032b00cfc24a40f090191821f806460af2019182e680646003a0191852e80646146e0191837f80646001e019180968064607de0191822d8064604920191837280646112a01918493806460626019182f08064604b20191812b80646190e01918580806460306019180c88067e0472019f84948067e069a019f80398067e063e019f81908067e00ea019f80c58067e07da019f84958067e0a7a019f818a8067e0e36019f802d8067e00ca019f80798067e037e019f83e88067e09aa019f81168067e048e019f81208067e128e019f85018067e02d6047c80c5c2c040317031900c5c2b640e35012d8643804b60dfa012d8493804b6049e012d821f804b60af2012d82e6804b604b2012d812b804b61602012d8064804b60322012d805c804b601a6012d833b804b609b6012d803f804b6046e012d838d804b6025a018b84d68062e0632018b818a8062e062e018b81d48062e09f2018b80c58067e0a7a019f82a28067e1126019f81008067e0fde0c5480c8c321c032306fd00c8c0c4c0323024f00c8c096403230b0100c8c1eb40323070700c8c0dd40323004f00c8c303c0323071b00c8c1a74032309ad00c8c0c640323031700c8c0fb40323054500c8c0804197900f58645803d6146e00f5837f803d6001e00f5852e803d6000200f58493803d60b9a00f5801b803d6003a00f58189803d6087e00f582bc803d608b600f58372803d6177e00f58580803d60f7600f5812c803d604ae00f58124803d6190e00f581ef803d6179200f5861c803d6030200f580c1803d601ea019180698064603160191844a8064607de019180ef80646111a019184a380646149a0191861a8064614a20191838d806460a8a0191820a80646147a0c908069c02e401a70b010069c036401a700d300c8c29840e35) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7f005ac0164016b0319005ac0fb4016b0a25005ac292c016b0a97005ac274c0715007f8064801fe01b2007f833b801fa003b0b01000ec10fc003b0579000ec0fd4003b0a21000ec1784003b0259000ec095c003b0c87000ec2efc003b022f000ec05dc003b0175000ec244c003b0bf7000ec1e1c003b0a99000ec0fb4003b0319000ec0074016b025b005ac026c016b03df005ac0f6c016b03d7005ac150c016b0927005ac282c016b0991005ac016c1431009b80098026e04b2009b812b8026e02ea009b80bb8026e1846009b84ab8026e0e46067a800ec0964003b03f5000ec2c04003b0a21000ec2fdc003b03ed000ec0c64003b0913000ec095c003b0175000ec05dc003b06c7000ec28dc003b) (ReplayFast.packedGroup 2 0xc181bb8030604b200c185df80306160200c184b48030611b600c1854d8030614960a98805ac2974016b0c39005ac2f24016b043f005ac15e4016b03f5005ac1dbc016b0273005ac28dc016b05cd005ac0074016b0377005ac2c04016b0a21005ac0964016b0257005ac321c016b0927005ac060c016b06ff005ac085c016b0311005ac003c016b))))
def a11 : List (Nat × Nat) := [(6,0x1e20e005702000f204c02080f8060011), (14,0x6b10e2835418208003c018409804101f00c005e011), (63,0xd625540a082000fe06102280f806002000f806402200e), (77,0x1d58e0665d0e2835419c080030817809e04c01800bc040011), (90,0x3589974ba01c5078838018208003c013809804101f00c005e011), (96,0x1c50b004001fa0f906a033c182080030817809c041), (105,0xbf016106081e40c204101f00c0032011), (118,0xd625f90e285041e20d406082000fe079030813809804101f00bc03e00e), (122,0x1974ba41c5078835018204e0260078038018), (167,0xed65d10e283c41a80cf060821008203d), (171,0xd625f90e285041e20d4068033c18207e03c818409c041)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d821f800760af2001d801b80076001a001d85008007607de001d822d800760492001d837280076112a001d82e6800761916001d812c80076190e001d802480076009a001d802880076003a005580098015600720055802a802d607ae00b5837e802d60d5600b5837f802d6013600b581c1802d6134600b58343802d6165e06a6802ac0154016b0227005ac2efc016b0b01005ac1eec016b03e1005ac0964016b0c87005ac1aa4016b0b2d005ac0dbc016b037f005ac2cf4016b0363005ac31cc016b0c79005ac214c016b09b5005ac0f1c016b03c5005ac084c016b0917014b4026e0002009b821f8026e0af2009b801b8026e1402009b81f78026e08b6009b81248026e0dca009b844a8026e044e009b86458026e190e009b85808026e0dfa009b83558026e0f56009b837f8026e0706009b84d18026e1982009b83538026e06de009b85b28026e0f66009b81e38026e078a009b80a48277200730257001cc09640073025b001cc17840073043f001cc321c00730b01001cc117c0073009b001cc0f7c00730b2b001cc0f6c00730713001cc0f5c0fe9001d811380076177e001d8580800760f76001d81f080076190e001d851b8007614ba001d85bd800760e26001d85228007610da001d857c800760706001d81ef8007606de001d859e80076161e001d80ef82f22001b00370006c0004001b043f0006c15e4001b05cd0006c2efc001b0b010006c322c001b07bb0006c0f84001b02590006c095c001b000d000ec0fd4003b001d001cc106c00730539001cc0f5c007303df001cc00e4016b025b005ac02b4016b09ad005ac02d4026f00df009bc3234026f0837009bc0c34026f0025009bc152c026f0211009bc004413fd00df82e68037e015a00df84938037e06ee00df821f8037e0af200df812b8037e160200df802d8037e01b200df832a8037e037e00df859d8037e181a00df833a8037e016600df81f68037e0f0e00df84f480eea016b0257005ac0964016b025b005ac26b4016b0c87005ac2efc016b0b01005ac05dc016b0175005ac308c016b045f005ac28a4141500398643800e6177e00398580800e61916003983dd800e607c20039800e800e60836003981eb800e60dfa00398000800e6124e0039829c800e607be0039801b800e6087e003982bc800e6001a003981fa800e61442003982e6800e60bc20039812c800e604ae0039851b800e614ba00398139800e617920039837f800e6105e00398611800e614aa00398064800e6025a003980c1800e60a86003982a2800e6062200398001800e6062e0039817d800e600b200398030800e600c60039806c800e600fe0039826c800e609ae00398060800e608c20039819e800e607da0039822e817da003b0037000ec0004003b043f000ec15e4003b000d000ec0fd4003b0377000ec2c04003b0a21000ec1734003b0bbf000ec322c003b07bb000ec0f84003b03dd000ec0f64003b0259000ec095c003b0c87000ec007400730039005ac096c016b00ad005ac004c016b09ad005ac02d401bf0c8d006fc011c01bf0837006fc0c3401bf030f006fc009401bf03d7006fc267401bf0417006fc107401bf0149006fc075401bf00df009bc1c34026f016d009bc031c026f0695009bc03d4026f090d009bc043c026f0a33009bc04dc17c5010f812b8043e14f20b54807ac2cbc175d00df80568037e06ee00df85808037e144200df83498037e046600df859d8037e01a200df82638037e041600df82508037e107600df82fa8037e06d200df80a6805ca004b05cd0012c02b4004b03770012c0964004b02570012c321c004b0b010012c1bf4004b01bf0012c1eb4004b07070012c0e0c004b0025006fc034401bf035d006fc2cec01bf0675006fc08cc01bf0787006fc11a401bf0875006fc141401bf01fb006fc1ab401bf0355006fc1bfc01bf012103cb402d6002600b582e6802d6015a00b5812b802d604b200b5812d802d606ee00b58580802d6144200b5821f802d60af200b585df802d60f7600b581f0802d607ba00b581ec802d600b600b5802f802d600ca00b58051802d601b200b58261802d6098e00b5859d802d6181a00b5833a802d6041600b58119802d607da00b583c3802d6079600b581dd802d613d200b58059802d6064e00b58191802d6037e00b582bb802d6012e00b581eb802d601ce00b581ed802d6180200b581ef802d6068a00b582348186a007305cd001cc00740073043f001cc15e4007303f5001cc096400730257001cc321c00730b01001cc28dc00730a5d001cc09cc00730039005ac0f6c016b03d7005ac1bf4016b06ff005ac02d401bf000f006fc01fc01bf00df007ac26b401eb09bf007ac016401eb0837007ac13bc01eb03bd007ac149c01eb030f007ac277c01eb07ad007ac1c1c01eb053b007ac0aa401eb010f007ac18ac0f2d00df85808037e144200df852a8037e0a8600df81878037e00b200df834e8037e063200df818a8037e062e00df828d8037e07da00df829e8037e0a8a00df849c8037e11260c54803fc032400ff0927003fc013c00ff007f0383400e6087e003982bc800e604e60039852e800e60b9a0039800e800e61602003981fa800e61442003985df800e60f76003981f0800e607ba0039812c800e604ae00398124800e607be003985e4800e618720039852a800e6016a0039852b800e6082e00398187800e600b20039802e800e600c200398031800e600ca00398096800e60832003983b6800e601be00398001800e609b2003982f5800e614360039826b800e6067a003985c3800e6007200f5838b8263a01bf0259006fc2c0401bf0a21006fc2f2401bf0a5d006fc30e401bf012d006fc019401bf0063006fc018401bf005f006fc2efc01bf07bb006fc0f8401bf03dd006fc295401bf0417006fc0c3c01bf03d9006fc321c01bf00f5006fc003c01bf00c9006fc132c01bf00df00b3c28cc02cf004f05f1404b6028e0cbc806fc105c01bf0257006fc106401bf076d006fc2e1c01bf0b09006fc172c1435) (ReplayFast.packedGroup 4 0x26e1916009b80008026e0b9a009b801b8026e001a009b821f8026e08b6009b81248026e0dca009b85008026e112a009b85df8026e1602009b83dd8026e07c2009b800e8026e0836009b81eb8026e0a72009b81ef8026e0af2009b81f78026e00aa009b805a8026e015a009b812b8026e04b2009b812d8026e190e009b837e8026e0706009b84938026e044e009b81278026e01360137810d804de10c201378352804de018e0137859c804de06c6013781b7804de04a6013785c0804de18a201378594804de13fa0137812382c3a0137024f004dc00dc01370c87004dc2efc01370b01004dc322c013707bb004dc0f840137041b004dc0f5c013706fd004dc0e0c01370001004dc10fc01370579004dc2804013703ef004dc116c01370249004dc1b9401370895004dc089c013707ab004dc1bfc0137009b009bc3304026f06a1009bc1c1c026f036f009bc2d94026f07b3009bc0f1c026f03c5009bc0524026f09c30158402d6015a00b58493802d6087e00b582bc802d6140200b581f7802d604b200b5812b802d6190e00b585df802d6160200b58117802d6140e00b580bb802d602ea00b5805d802d6184600b58505802d607ea00b58351802d6000a00b580688182200ab0227002ac2efc00ab0b01002ac1eec00ab03e1002ac28dc00ab0a5d002ac2f2400ab0a45002ac21b400ab0c23002ac077c00ab088d04e3400760002))
def a12 : List (Nat × Nat) := [(6,0xf107002b810004c02080f8060011), (14,0xf107002b810004c02080c005e011), (18,0x1ac4ba01c507c83801a80c1040013c08203e018006002200e), (28,0xd621c506a830415c080030813c09804101f80c005e011), (42,0x197438a10007f83c41820ae027013008203f), (63,0x1ac4ba0141060827410007f030811407c030010007c02200e), (77,0xf107002b81000790260104060011), (90,0x3589974ba01c508003541820ae040018409e04c02080fc060011), (111,0x6b12e807142820f907003501820800278104060011), (122,0x2000ff07c83c41ac0d4062830417c0b7), (135,0x32f1974bf25540e283f81a80ce06082b80dc05e028013c07c030016808002200e), (150,0x8003c41a80cf062830415a084)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2590057c096c015f0bbf0057c1c3c015f03d70057c0f6c015f03df0057c2c04015f07bb0057c0f84015f07230057c03a4015f0c670057c0584015f04530057c2a4c015f0b650057c30840829009b812b8026e04b2009b812d8026e135a009b86438026e177e009b85808026e0f76009b81f08026e07ba009b81ec8026e0c46009b81c18026e0b9a009b85038026e11c6009b81c98026e0722009b81cb8026e02ee009b860c8026e08be009b85148026e0c3a009b84c48026e1482009b81ba8026e0be6009b808681ec2004b0bbf0012c1c3c004b03d70012c0f6c004b03df0012c2c04004b07bb0012c0f84004b03dd0012c0f64004b08e50012c10fc004b05790012c0964004b02570012c28dc004b0a5d0012c2f24004b061f0012c3064004b0c390012c0144004b014f0012c0094013703f5004dc2c4c01370a21004dc29540137012d004dc105c01370419004dc1db40137030f004dc01640137005f004dc018401370063004dc0194013700d9004dc0304013703ed004dc1b6c01370b9d004dc1134013704cb004dc1e1401370b87004dc2c2401370983050d4009600a20025852e8009607b6002581ef800961792002580c08009604b20025812b8009616020025838d8009601b2002580828009602ae0025807680096019200258226800960cee0025803b82d0a001b00370006c0004001b043f0006c15e4001b045b0006c1734001b06e50006c2efc001b0b010006c322c001b07bb0006c0f84001b02590006c095c001b02490006c0034004b07490012c01c4004b00af0012c009401370a01004dc2254013703ef004dc026c016b041b005ac0f5c016b0927005ac0074016b0a37005ac167c016b05ed005ac02d40177008b005dc0344017700c3049b402d6190e00b5837e802d6025e00b58113802d604b200b5812b802d6177e00b58503802d602f200b58359802d6072e00b580ba802d6072a00b583fa802d60e3a00b5856f802d6017600b58447802d610ca00b580a3802d6129e0be4804dc0004013705cd004dc0034013700af004dc322c01370257004dc096401370071004dc110401370037004dc10fc01370579004dc178401370b01004dc026c016b025b005ac004c016b05ed005ac1c8c016b0747005ac036c016b00c3049b4026e004a009b80288026e0002009b821f8026e0af2009b801b8026e1402009b81f78026e08b6009b81248026e0dca009b844a8026e044e009b82e68026e001a009b80578026e1916009b83a48026e0bbe009b82ee8026e177e009b85808026e0f76009b81f08026e07ba009b81ec8026e146e009b83b78026e0e26009b85228026e10da009b837f8026e0dea009b81ef8026e07aa009b83cc8026e1952009b80688026e126e009b811c8026e1772009b85878026e03be084a8012c322c004b02570012c0964004b000d0012c01c4004b07490012c00dc004b00010012c10fc004b05790012c1734004b0bbf0012c2c04004b07bb0012c0f84004b009b0012c106c004b03d70012c249c004b001d0012c28dc004b025b0012c167c004b05ed0012c26b4004b05970012c2644004b00590012c2f0c004b030f0012c0fd4004b05430012c244c0049001d84938007604ae001d812c8007600e2001d83a4800760b9a001d837f8007608c2001d805a8007602ea001c804dc1734013700af004dc095c01370259004dc01c401370441004dc17840137043f004dc2c040137009b009bc096c026f0013009bc17b4026f0723009bc25d4026f0747009bc130c026f00db009bc021c0775009b82e68026e015e009b812b8026e04b2009b80388026e0e92009b82208026e087e009b82bc8026e0bbe009b82ee8026e177e009b85808026e0f76009b81f08026e07ba009b81ec8026e146e009b861b8026e00aa009b805a8026e013601378127804de0f0e013784c6804de04e601378061804de02120137806b804de099e013783468134201370bbf004dc2c04013707bb004dc0f84013703dd004dc0f64013705dd004dc177c01370749004dc28dc01370c37004dc02bc013706f7004dc10fc01370579004dc095c01370c87004dc0fd401370137004dc1b7c013704c3004dc131c01370ca9004dc026c029b099d00a6c0224029b008700a6c082c029b0a3300a6c1e64029b0cbf00a6c2574029b040d00a6c27c407d90137821f804de0af2013781fa804de04ae0137812c804de00e201378115804de16020137802d804de01a20137838d804de126e013784d6804de0632013782b6804de07da013784a480fba016b05cd005ac02bc016b043f005ac15e4016b0b01005ac249c016b06ff005ac24a4016b00ad005ac0344016b00c3049b402b6160200ad82d8806fa00ab0bbf002ac2c0400ab07bb002ac0f8400ab03dd002ac0f6400ab05dd002ac177c00ab0749002ac30dc00ab00af002ac095c00ab0259002ac01c400ab043f002ac15e400ab0393002ac05d400ab0395002ac007400ab03d7002ac0f6c00ab009b002ac034400ab00550056c0fd4015b078700614026e015e009b81ec8026e0bbe009b837b8026e0bba009b86438026e1602009b836f8026e0986009b86548026e133a009b81078026e1466009b83cc8026e197e009b82fc8103200ab0313002ac093c00ab043f002ac15e400ab0b01002ac016c00ab00d1002ac016400ab0937002ac0c6400ab0315002ac15b400ab0a43020a40076015e001d811580076087e001d82bc80076190e001d85df800761602001d8493800760dfe001d8505800761252001d82d88007601a2001d8061824da001b00370006c0004001b043f0006c15e4001b045b0006c1734001b06e50006c2efc001b0b010006c322c001b07bb0006c0f84001b02590006c095c001b02490006c321c001b000d000ec089c003b0a01000ec2254003b03ef000ec007400ab041b002ac14e400ab03d7002ac0f7c00ab06fd002ac0e0c00ab0055004dc02d40137009b0056c0fd4015b01d30056c0f14015b017b0056c2cbc015b09d30056c2914015b06b10056c272413b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1781ed8005e07be0017812b8005e04b20017812d8005e135a0017838d8005e01b20017804f8005e0bda001783dd8005e07c2001781ee8005e07b2001784728005e190e001783118005e087e001782bc8005e015e001781088005e0cf20017800b802d6141a00b5803b802d6144e03ee804fc095c013f071f004fc027c0ce900af8580802be0b9a00af812b802be04b200af812d802be135a00af838d802be01e600af8033802be00ca00af8030802be062600af85df802be0f7600af81f0802be07ba00af81ec802be11ca00af8643802be0c4600af82f0802be087e00af8057802d60ea600b583be802d6064a00b58119802d6017200b5829a802d60c3a00b58089821d2015f03130057c095c015f) (ReplayFast.packedGroup 2 0x57c0054015f03130057c095c015f02590057c096c015f0bbf0057c1c3c015f03d70057c0f6c015f03df0057c2c04015f07bb0057c0f84015f03dd0057c01dc015f02df0057c0b6c015f07230057c03a4015f0c690057c1054015f065f0057c3084015f0c7f020c4005e0b9a001785808005e177e001783878005e07ae))))
def a13 : List (Nat × Nat) := [(6,0x3c41c00ae0400104060011), (11,0x35887141e20e006a030413e08404001e409e04101f00c005e010), (14,0x1ac4ba01c5070030413c0800268104060011), (18,0x35887141e20c1040018409c04c02080c005e010), (42,0x6b10e2835418209e040018409a04101f00c005e011), (77,0x35887141c00d5060820009e04c02080f8060010), (79,0x65d0e285801c0080030815409e020), (86,0x2e815502200e006a03040a004d02080c002200e), (87,0xeac7032aa071426c12e09404782000f107003501a00c104202000f2054027810407c030017807c020005)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5820d802d6002a00b58510802d604ae00b5812c802d604b600b584d6802d607b600b581ef802d6190e00b581ee802d607b200b58311802d601b200b5806a802d601ae00b58646802d6132200b58598802d60f0a00b58186802d6061e00b5830e802d6131200b5810c802d6042a00b58229802d6133a00b58511802d60e8600b5859782d52016703770059c321c01670bbf0059c2c04016707bb0059c0f84016703dd0059c0f64016706230059c10fc016705790059c095c01670b3b0059c3034016703bb0059c08cc016703ed0059c08dc016709e90059c02cc016b061d005ac2624016b0a41005ac0d74016b03cf005ac0d640f6100758000801d60b9a00758063801d6177e00758580801d61916007583dd801d607c200758006801d60e1e007581eb801d608360075800a801d6006e00758510801d604ae0075812c801d604b6007584d6801d6190e007581ee801d607b200758311801d6087e007582bc801d6045a0075854a801d6078e00758293801d61722007581f6801d600ea00b5819a802d6016a00bb83ff802ee11a600bb863f802ee111e00bb820b802ee02d600bb820c802ee061e00bb84d7802ee00b200bb8030818d2016b0405005ac2efc016b0b01005ac1eec016b03e1005ac1c3c016b03d7005ac106c016b0015005ac095c016b0259005ac096c016b03db005ac0f7c016b0c87005ac0f74016b03d9005ac188c016b0383005ac2394016b043f005ac15e4016b03ef005ac2434016b00af005ac1344016b0725005ac16ac016b0433005ac0944016b056f005ac14fc016b0415005ac03bc016b0127005ac25b408a500758000801d6087e007582bc801d6190e007585df801d6160200758645801d60f76007581f0801d607ba007581ec801d6001a00758311801d60b9a0075854a801d61722007581f6801d60a4e007581e3801d6045a0075801b801d614420075812b801d604b20075812d801d6135a00758387801d607ae0075820d801d611ca007582f0801d60e460075803a802d60ffe00b5863f802d6082e00b5820c802d6061e00b58484802d600ca0058803ac10fc00eb0579003ac0fbc00eb00af05c9401be002e006f8645801be0002006f801b801be001a006f82e6801be177e006f8580801be0f76006f81f0801be0e1e006f81eb801be0836006f8012801be0136006f81ee801be07b2006f8472801be190e006f8311801be087e006f82bc801be04b2006f812b801be016a006f8108801be0cf2006f8103801be00ee006f803a801be00de00bb8506802ee080a00bb82f6802ee07de00bb8060802ee153200bb8136802ee017600c5806c8097a01830c870060c2efc01830b010060c1eec018303e10060c0f74018303d90060c188c0183012f0060c095c018302590060c096c018309ad0060c1c3c018303d70060c10fc018305790060c0ef4018303c70060c2e44018303ed0060c2e4c018301050060c3234018309910060c0c340183030f0060c1874018302610060c26ac145d00b5800b802d6191600b58000802d6006e00b58006802d60b9a00b585df802d6160200b583dd802d607c200b58387802d607ae00b5820d802d6004a00b5804d802d607b600b581ef802d6087e00b582bc802d60bc200b5812c802d604ae00b5805a80306109e00c1803980306013e00c18600803060e4600c180848030601ae00c1806280306099e00c1834681342016b0017005ac322c016b0001005ac00dc016b000d005ac1734016b0bbf005ac2c04016b07bb005ac0f84016b070f005ac0f5c016b041b005ac0094016b009b005ac095c016b0259005ac096c016b03db005ac0f7c016b05e1005ac10fc016b0405005ac17b4016b00b50060c2a64018300bb0060c0364018300db0060c097c0183026d0060c255c018307230345402ee06ee00bb8643802ee177e00bb8580802ee0f7600bb81f0802ee07ba00bb81ec802ee0c4600bb821f802ee0af200bb812b802ee167600bb8606802ee077600bb81f6802ee046e00bb84f4802ee0f4200bb8059802ee024a00bb81e781872016b0037005ac321c016b0bbf005ac2c04016b0c8b005ac1eec016b03e1005ac0f74016b03d9005ac0034016b0623005ac04bc016b0377005ac2884016b070f005ac0f5c016b041b005ac0f6c016b0383005ac0004016b08e5005ac10fc016b0579005ac1734016b03c7005ac2e44016b0c01005ac1a1c016b03ed005ac039c016b00af005ac1344016b07f1005ac0934016b0415005ac267c016b0587005ac189c016b036d02f4402be04ae00af812c802be04b600af81eb802be07b600af81ef802be177e00af8580802be0f7600af81f0802be07ba00af8082802be020200af8646802be16aa00af818782672002f0c8b000bc0004002f0037000bc0034002f05cd000bc2efc002f0b01000bc1eec002f03e1000bc1c3c002f03d7000bc106c002f0025000bc026c002f0257000bc0964002f025b000bc26b4002f03db000bc0f7c002f03e3000bc0f94002f03dd000bc0f64002f08e5000bc10fc002f0579000bc1784002f03f5000bc0c4c002f071b000bc017c002f0061000bc0194002f0067000bc028c002f00d9000bc03cc002f00fd000bc027c002f05ed000bc1a8c002f0c39000bc005c015f061f0057c0054015f0b730057c0fb4015f02010057c02d4015f00bb0057c01dc015f00af0060c1c8c0183022d0060c1324018307210270402ee04aa00bb85df802ee160200bb83dd802ee07c200bb8387802ee07ae00bb820d802ee002a00bb812b802ee04b200bb812d802ee135a00bb821f802ee0af200bb81fa802ee0e3600bb8079802ee00ca00bb802f802ee062600bb81ed802ee07ba00bb81ec802ee11ca00bb82f0802ee103e00bb8229802ee02be00bb859c802ee082a00bb82b2802ee123200bb839481df2016b0015005ac2c04016b05cd005ac26b4016b071b005ac0364016b009f005ac0414016b00f3005ac017c016b0313005ac10fc016b0579005ac095c016b03ef005ac2434016b00e9005ac254c0ef9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2010037c2b7c00df09f30037c111c00df044b0037c29a400df04190037c205c082d002585df800961602002583dd8009607c2002583878009607ae0025820d80096190e002581ee8009607b2002583118009604b2002581138009614020025835480096165a002580268009600a2002581f78009610ee0025830f800960fca0c72800bc322c002f0001000bc1734002f0037000bc0034002f0bbf000bc2c04002f07bb000bc0f84002f070f000bc0f5c002f041b000bc0094002f03db000bc0f7c002f03dd000bc0f64002f08e5000bc026c002f00170037c01bc00eb061f003ac031c00eb00b5003ac027c00eb00750059402d6018e00b585df802d6160200b583dd802d607c200b58387802d607ae) (ReplayFast.packedGroup 2 0xdf02570037c096400df01790037c0f5c00df03db0037c0f7c00df092d0037c224c00df03950037c0e5c00df03930037c281c00df022b0037c0e0c00df0bbf0037c2c0400df07bb0037c0f8400df03dd0037c08b400df00850037c020c00df095d0037c0fb400df))))
def a14 : List (Nat × Nat) := [(11,0x78838015c080026010407c030), (18,0x1dac38a0c1057010407e010), (55,0x76b2e887141e20d5060827410007903081780a204e026810407c030), (87,0xba25540e285fc1fc0d406082b810004f02080f806000e), (89,0x35887142c00f906082000c205e028013c082010), (90,0x155038a16107c83501820ae040018409e04101f00c003e010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2781a38009e05da002782cc8009e07fa002782d08009e0ef6002782c28009e03860a728002c322c000b03f10002c004c000b00010002c0fcc000b00170002c226c000b0b010002c0f0c000b00650002c016c000b01ad0002c0964000b0c870002c1bf4000b01310002c009c000b003f0002c247c000b00050037c07e400df06390037c120c00df090b0037c2bcc00df04010037c08cc00df07070037c20440a6d003f8098800fe07e6003f81f8800fe0a9e003f82dc800fe0bde0aa48002c2c04000b0c870002c1bf4000b00370002c0f7c000b03db0002c0fc4000b00130002c130c000b020f0002c04c4000b02570002c25f4000b0005001fc153c007f0683001fc18dc007f0431001fc20d4007f0b53001fc2c5c0a79000581f88001600260005858080016098e0005810580016098600058643800160dfa0005812b80016177e00058006800160e0e0005854780016000a003f840d800fe0b82003f82a2800fe05d6003f827f800fe028a003f8290800fe0f9a003f8167800fe043a003f80eb820ea006f0131001bc0fcc006f03f1001bc1abc006f05bb001bc2a9c006f05ef03834009e0002002786438009e0dfa002780988009e0af2002785808009e07860027802d8009e19160027812b8009e07e2002780098009e12fa0027800b8009e00ca002781f98009e04b2002783648009e0d76002786128009e107e0027848f8009e15560027810e8009e0e0e00278013800de047a0037801e800de00e60037801b8100a007b089b001ec07e415d50037811e800de07e200378364800de0862003782d4800de10fe003781f9800de026200378612800de113e0037835d800de07be00378047800de01560037844d800de020a0037807e800de04b20037812b800de006e003d83ed800f6099e003d8268800f604a2003d8126800f6007a003f8567800fe1302003f8286800fe03fe003f8441800fe07ee003f818c800fe0b56003f81e6800fe0d9e003f8204800fe0a7a003f811b800fe032605bc801ec04c4007b03f3001ec06b4007b03f1001ec070c007b060d001ec22cc007b03f7001ec2b74007b05ab0204400de04ae0037819b800de062200378218800de0b5200378098800de07d2003781f9800de113600378082800de01fa00378079800de035a003781f8800de0ea6003783be800de049a00378192800de0466003782ad800de0f8200378451800de0aae003783ef800de038600378166800de0c4a003780be800de0f7a00378255800de023a053a8013c0c44004f00650013c023c004f086b0013c0884004f03df0013c0f6c004f079d0013c04c4004f089f0013c0b5c004f09e50013c004c004f089b0013c0174004f01ad0013c2c04004f0a470013c1d04004f0a7b0013c14f4004f01630013c04ac004f086f0013c11cc004f021f0013c13fc004f01450013c0d84004f02150013c174c004f0acf0013c2e14004f063f0013c0784004f0bb503e44005e1602001781e18005e00b6001786458005e07e6001781f88005e00020017812c8005e04ae001786438005e140e001783408005e0a2a001786178005e07be001781ed8005e0a72001781eb8005e030a001782f78005e0dfa0017837f8005e0e0e000d809882ba200030bbf0000c2c0400030c8b0000c1eec000303e10000c0f74000303d90000c0964000302570000c0004001b043f0006c1734001b05790006c00dc001b000d000bc1c3c002f08e5000bc0f5c002f041b000bc0094002f00170013c08ac004f04410013c1d24004f00710013c026c004f0a370013c187c004f044d0013c24a4004f0027001ec093c007b0a99001ec2634007b00c3001ec09cc007b0109001ec035c007b04cf001ec1a3409a1002782e68009e04ae0027812c8009e00e2002785df8009e1602002783dd8009e07c2002781ee8009e07b20027804d8009e146e0027830f8009e1252002780378009e0e92002782208009e04560027821f8009e0af2002781fa8009e062600278013800f6007a003f8393800fe09ba003f83b5800fe135a003f8084800fe07da003f84a4800fe137a03ee801ec095c007b0259001ec01c4007b0441001ec08ac007b043f001ec15e4007b0b01001ec0214007b0083001ec2574007b03ed001ec136c007b00d9001ec0424007b071b001ec26f4007b09ad001ec252407dd0027821f8009e0af2002781fa8009e0626002782e68009e1252002785df8009e1602002783dd8009e07c2002781ee8009e07b2002784728009e089a002786438009e0c46002781198009e0172002780588009e0c3a002784c48009e0a6a002781ba8009e181e002782348009e10ea0027810a8009e06aa0027808b8009e099a002781e98009e08a60027802f8009e007e00278013800f60e36003d8180800f201370257004dc096401370071004dc1d2401370441004dc2efc01370b01004dc1eec013703e1004dc0f74013703d9004dc177c013706f7004dc10fc01370579004dc1784013705dd004dc096c013700a5004dc1c8c013708fd004dc17b4013709ad004dc1d1c01370171004dc036c0137071b004dc030c07e9006f8115801be177e006f8387801be07ae006f81ed801be07be006f8580801be0f76006f81f0801be07ba006f81ec801be11ca006f8643801be0c46006f821f801be0af2006f82e6801be04b2006f851b801be0c3e006f8588801be00de009b81278026e1226009b854c8026e04e6009b820b8026e0186009b806b8318200df03d70037c0f6c00df03df0037c24b400df02590037c095c00df01750037c0ee400df022b0037c10fc00df05790037c2efc00df0b010037c1eec00df03f50037c01bc0137009b005dc0fbc01770949005dc0fb40177095f005dc0c64017700d9038d4026e087e009b82bc8026e07ea009b83a48026e089a009b812b8026e04b2009b80bc8026e140e009b82208026e07b6009b82f08026e07c2009b83448026e00ea009b80848026e01ae009b85998026e0fa20414803ac10fc00eb0579003ac0fd400eb0ac7003ac02f40775) (ReplayFast.packedGroup 3 0x9b80738026e079a009b80378026e0c6e053c8042c0fcc010b01ad0042c0fc4010b02590042c3094010b008f0042c01bc010b01f90042c077c010b0947001e401be07da006f8580801be0786006f8082801be07de006f839d801be099e006f84f681342004f01ff0538400161916000581f88001600260005858080016078600058079800160146000580328001600b6000581f9800160002000585df800160f76000581f08001607ba000581ec8001604ae0005864380016000a002781eb8009e07b6002781ef8009e07c60027835e8009e0e6e002784198009e0d76002782dd8009e07ca002782008009e0e62002782638009e09860027803d8009e13f60027841a8009e0c0e002784358009e041e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f10042c004c010b03f30042c226c010b0b010042c0f0c010b005b0042c06b4010b02590042c321c010b06fd0042c04c4010b00370042c009c010b0085004dc130c0137020f004dc026c014b01f90052c18e4014b04830052c242c014b0af30052c1004014b02330052c1c1c014b0811029b4026e07da009b85808026e0786009b80828026e07de) (ReplayFast.packedGroup 0 0x10b))))
def a15 : List (Nat × Nat) := [(0,0x1e20e00570200082030), (2,0x1da8d600f8078830015c09f040017809804101f00c005e011), (6,0x1c507f03841800ae04f8274132084), (11,0x1ac01e20d506002b810004c02080f8060011), (19,0x3f41e20e106f034013e09d), (27,0xd6065d2e807142200e1060027c13a04c01800bc040011), (30,0x1fe0f107203841a80cf062828013a084), (31,0x35707142200e1060027c13a04c01800bc040011), (55,0x76b07f03f018008404001e40dc05e02080f8060011), (58,0xd6216007c02000fe06102f014009a020), (66,0xed66b02e807141e20e106a030013e08003c817809804101f00c005e011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3381f9800ce0e6e00338449800ce0d020033844d800ce16ae00338643800ce0c4600338079800ce035a003381fa800ce06260033803d800ce16a200338048800ce019600338066800ce03f2003382b0800ce16d200338264800ce0fa60033809c800ce110600338119800ce13820033811f800ce0792003384c3800ce16ce00338216800ce02ca003380198105200f70bbf003dc2c0400f707bb003dc0f8400f703dd003dc0fc400f703c3003dc1c3c00f703d7003dc0f6c00f703df003dc1af400f706b7003dc1a6400f703d9003dc017400f70065003dc005c00f7061f003dc00d400f703f5003dc2d5c00f706f7003dc017c00f70015003dc1b3400f7082b003dc08a400f703e3003dc0f9400f700f3003dc095c00f704cb003dc133400f70219003dc01ec00fb061d003ec28ec00fb09f9003ec006400fb0349003ec10dc00fb0891003ec0bbc00fb07230264401ee177e007b8387801ee07ae007b81ed801ee07be007b8643801ee1602007b83dd801ee07c2007b81ee801ee07b2007b8311801ee0786007b81f9801ee035a007b81f8801ee04b2007b809c801ee15ea007b857d801ee15e6007b8228801ee0efe007b85b6801ee0c56007b85788114a006b0bbf001ac0f64006b0065001ac2d5c006b06f7001ac017c006b0015001ac2c04006b06cd001ac20ac006b070f001ac0f5c006b03db001ac0f7c006b03e3001ac0f94006b0c87001ac188c006b0579001ac1cc4006b0a47001ac1b5c006b0a3b001ac1064006b0af5030e4005e190e001785df8005e1602001783dd8005e07c2001781ee8005e07b2001783118005e0386001781148005e07e6001783878005e07ae001781ed8005e07be001783408005e1136001781f18005e07ca001781f88005e16ae0017837b8005e0d6e0017835e8005e0d5e001780d68005e1512001780988005e0c72001783ce8005e1166001785538005e16a60017824b8005e0c3a001781cd8005e06220017851c8005e08e60017847e8005e1056001780908005e0246001782648005e07f60017801881052000b0b010002c0f0c000b005b0002c322c000b03f30002c0fc4000b00010002c2efc000b07bb0002c0f84000b0c870002c005c000b089b0002c0014006b0035003dc106c00f70539003dc0f5c00f703df003dc1bf400f706ff003dc0f8c00f706bb003dc16ec00f70011003dc194c00f7065d003dc100400f704c7003dc130c00f70229003dc1c1c00f70543003dc082c00f7020f003dc04e400f70509003dc2bec00f70379003dc12e400f70369003dc0d5c0f8d00358580800d6078600358079800d6014600358032800d600be0035802d800d607e6003580d6800d607e2003585df800d60f76003581f0800d607ba003581ec800d604b20035812b800d616ae00358009800d60dee003584be800d60052003581eb800d607b6003581ef800d607c600358357800d60d7a0035834c800d60e6e0035835d800d60b76003581f2800d6080200358449800d6098e00358261800d60452003582be800d60bde00358106800d600f60035803e800d6082e0035801a802c6013600b181f6802c6014a00b181fa802c6040600b185fe802c6088600b1820c802c6033200b1832c802c60ad200b1830d802c6081a00b1849281e62014b0313034f4026e03fe009b80ed8110a006b0013001ac2d5c006b0bbf001ac2c04006b07bb001ac0f84006b03dd001ac0f64006b0257001ac321c006b0579001ac1cc4006b057b001ac21ac006b02eb001ac10dc006b0423001ac1084006b0bd1001ac137c006b06d7001ac132c006b002d001ac27ec006b03310281400a6030a06fe8002c0004000b0c8b0002c0fcc000b00170002c226c000b0b010002c0f0c000b005b0002c06b4000b03f10002c2efc000b07bb0002c0f84000b02590002c321c000b00050014c106c005305390014c0f5c005303df0014c1bf4005303e30014c1abc005306b70014c1cdc005305bb0014c2a24005301310014c009c005303e50014c2a9c0053003d0014c1c1c005305890014c024c0053059f0014c02540053091f0014c01bc07e900058000800161916000581f980016002e0005844d800161602000581e18001600b6000580d68001607e2000585df800160f76000581f08001607ba000581ec80016190e00058002800a60406002985f5800a611d20029837e800a60c2a002981eb800a60bde002981ed800a60b7603de8002c2c04000b03c30002c016c000b0c8b0002c095c000b03f10002c004c000b097d0002c2efc000b07bb0002c0f84000b03dd0002c0f64000b00650002c2d5c000b06f70002c0004000b03f30002c005c000b089b0002c03cc000b0c870002c0014005300910014c0234005306070014c21ac005304c70014c130c005302e30014c0bac005304370014c00a4006b0035004dc0f5c013703db004dc0f7c013703e3004dc1abc013706bd004dc16ec013703e5004dc1004013705ef004dc01ec0137007d004dc0214013703f5004dc0c4c01370987004dc1dec0137069f004dc1354013708b1004dc0fb40137024b004dc00cc0137050b020a40216177e00858580802160f76008581f08021607ba008581ec80216190e008582bc80216147e008582bd8021602660085855580216081e0798801ac016c006b03f3001ac06b4006b0c87001ac2c04006b06fd001ac1be4006b003f001ac009c006b03d5001ac247c006b03ed001ac1e64006b03f5001ac0c64006b034b001ac0bc4006b02f7001ac0c4c083d00298175800a6067600298014800d6006a008583148137a000b0c8b0002c0fc4000b00130002c005c000b0b010002c0f0c000b00f30002c016c000b00010002c0fcc000b01ad0002c2efc000b07bb0002c0f84000b03dd0002c095c000b00050042c0fd4010b03130042c0214013703d7004dc0f6c013703df004dc0f8c01370737004dc1aec013705bb004dc100401370893004dc131c0137020d004dc01ec0137007d004dc105c0137069f004dc0fb4013701ff004dc076c0885) (ReplayFast.packedGroup 4 0x160002000586458001607e6000580d68001607e2000585df800161602000583dd8001607c2000581ee8001607b20005812c80016190e000581e18001600ba0005802f8001600ca0005807e80016000a001783878005e0c46001781eb8005e07b60017820d8005e07be001785ab8005e07c6001783408005e0d5e0017835e8005e0d6e0017834c8005e0e6e001782dd8005e0dee001782008005e1136001784498005e002e0033830f800ce002a00338366800ce10560033801a800ce0066007b8101801ee1836007b85c8801ee1506007b83e9801ee07da007b830e801ee1112007b818c801ee0c06007b811a801ee031a007b842e801ee00f6007d8048801f618ae007d8448801f60b6e007d8122801f60ae20a7e803dc2efc00f70b01003dc1eec00f703e1003dc0f7400f703d9003dc0fc400f703c3003dc019400f70b57003dc1bdc00f7005f003dc005400f706cd003dc20ac00f7070f003dc0f5c00f703db003dc0f7c00f703e3003dc0f9400f70105003dc0fcc00f70257003dc321c00f704cb003dc133400f70b1d003dc090c00f70019003dc114c00f70437003dc2c1400f707fb020a400ce177e00338580800ce1916003383dd800ce07c2003381ee800ce0002003381f8800ce078600338387800ce07ae0033820d800ce07b6003381ef800ce0d7a0033835b800ce0d32003381ec800ce00ba00338032800ce002e0033830f800ce006a0033802f800ce002a00338366800ce0452))
def a16 : List (Nat × Nat) := [(2,0x6b0078830015c080026010407c030), (20,0x2e8033c18009e040013c08a04101f00c005e011), (66,0x76a35796a0aaa1c5070830013e08402080bc030011), (77,0x3f41e20ee070834019a0a9), (82,0x5e010007d03c81a00b0041)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bb001ac0f84006b03dd001ac0f64006b00a7001ac00d400fb007d0043c0f5c010f03db0043c106c010f03df0043c004c010f03e30043c1a04010f06af0043c1cdc010f03f90043c21cc010f07790043c130c010f03e50043c226c010f08930043c1064010f00890043c021c012700810049c001c012703650049c021401270093004ac00ac012b01ff004ac1f4c012b018902894024e1602009381e18024e00ca009385ab8024e01460093802f8024e0af2009383988024e0af6009383038024e05c6009382eb8024e084a009385e88024e0dae009382668024e013a009381948024e068203be8042c0fc4010b00130042c0fcc010b0bbf0042c2c04010b07bb0042c0f84010b03dd0042c0f64010b02570042c321c010b06170042c3224010b09250042c1e64010b05d70042c3274010b00910270401f6006a007d8645801f607e2007d8002801f6014e007d8580801f60786007d802f801f600b6007d812b801f604b2007d8038801f60772007d8115801f607ce007d8000801f607e6007d80d6801f6177e007d83dd801f607c2007d8643801f60dfa007d8014801f60dfe007d820d801f60a72007d8008801f607be007d8439801f60ef2007d8261801f607c6007d8340801f60d5e007d839b801f607f2007d82a2801f60112007d8043801f607ca007d844d801f61126007d81b2801f600f6007d8015801f603fe007d83e9801f603120512803dc15e400f7091f003dc1b5c193900358645800d607e200358002800d6014e00358580800d607860035802d800d60002003581f9800d6035a003585df800d60f76003581f0800d604b20035812b800d6190e003580e5800d6006a007b820d801ee0a72007b81eb801ee07be007b837e801ee07c6007b8340801ee0d5e007b839b801ee1512007b8098801ee004e007b81f2801ee154e007b801e801ee0e0e007b82d7801ee123e007b8308801ee07ea007b818c801ee12b6007b8049801ee012a006e801ac0004006b0c8b001ac0fcc006b01cb001ac0fc4006b0005001ac029c006b0b01001ac0f0c006b0065001ac016c006b0441001ac0ee4006b022b001ac0f9c006b01ad001ac2efc006b07bb001ac0f84006b03dd001ac0f64006b0259001ac095c006b0013001ac2d5c006b0873001ac1de4006b04c3001ac1bdc006b020f001ac0224006b0087001ac001c006b0035003dc0f5c00f70419003dc0f6c00f703df003dc0f8c00f70681003dc1abc00f70737003dc0fe400f703e5003dc224c00f70365003dc01ec00fb0131003ec009c00fb0387003ec00f400fb002b003ec2d4c00fb086b003ec181c00fb0221003ec175c00fb0085003ec32fc00fb0417003ec051400fb0361021a401ee04b2007b81f9801ee035a007b8580801ee07e2007b81e1801ee00b6007b8009801ee10e6007b85df801ee0f76007b81f0801ee07ba007b820c801ee0456007b81b2801ee07ae007b81ed801ee07be007b81f1801ee07ca007b8053801ee0986007b8003801ee04ae007b8043801ee0112007b81ec801ee00ca007b85ab801ee0dee007b83bc801ee0396007b8220801ee190e007b821c801ee081e007b803d801f60056007d80ff801f6105a007d8614801f60c2a007d865f8105a00f70b01003dc258400f70731003dc1e6400f705d70303400d6000a00358645800d604ae00358580800d607860035802d800d607e200358053800d6002600358261800d6010e00358044800d6041e003583bc800d6041600358439800d600ca003585ab800d60002003581f9800d603960035802e800d60456003580d6800d604b200358643800d6177e0035837e800d60df200358544800d6026200358013800d607aa0035856b800d6005600358019800d607be003581ed800d60a8a003581c3800d6006a007b8383801ee151e007b8188801ee0b5e007b80a2801ee06c2007b848f801ee0f32007b8537801ee0ece007b8504801ee0b5a007b8441801ee04660aba801ac04c4006b0a89001ac0fcc006b0259001ac095c006b035d001ac2b84006b0aa90294400ce077200338115800ce07ce0033812c800ce190e00338580800ce07c600338357800ce0e6e003381fc800ce07ca003383ce800ce11260033818e800ce123e05ae8015c2c04005703f50015c257407d9000586458001607e60005800080016177e00058580800160f76000581f08001607ba000581ec80016190e00058002800ae005600338387800ce0c46003381eb800ce002e0033820d800ce00a2061e8015c0014005700010015c322c005703f30015c06b4005703f10015c2efc00570b010015c1eec005703e10015c095c00570c870015c00cc0057041b0015c14e4005703d70015c0f7c005706fd0015c0f8c005706b70015c1cdc005708330015c1aec005705bb0015c005c005704010015c224c005703eb0015c29140057086d0015c2c9c005703810015c2d3400570bed0015c3134005703130015c00d40057005b0015c00ac00f700f1003dc015c00f70319003dc296400f702bf003dc026c0a8500358580800d60986003582c4800d6041e0035828482c92006700050019c000400670c8b0019c0fcc006701ad0019c0fc400670bbf0019c2c04006707bb0019c0f84006703dd0019c321c006700130019c014c006700510019c00cc006b0b7b001ac1c4c006b0a45001ac21b4006b06ff001ac0f7c006b0b4d001ac1cdc006b0833001ac16ec006b029d001ac1c2c006b0893001ac0fac006b0ca1001ac3134006b005b0664400ce000a00338029800ce1916003381f8800ce002600338113800ce0002003381f9800ce035a003385df800ce1602003383dd800ce07c2003381ee800ce07b200338643800ce002e0033837e800ce0872003381eb800ce182a003381ed800ce0d5200338596800ce07be00338638800ce169a0033839b800ce0b760033830a800ce051e00338449800ce0bde00338626800ce00b60cc8800bc072c002f0227000bc0964002f0131000bc2b5c002f0971000bc227c002f0b2b000bc0d440c6d) (ReplayFast.packedGroup 3 0x8790043c114c010f00f90043c20c40829007d8188801f607e6007d83ce801f6190e007d85df801f61602007d83dd801f607c2007d81ee801f607b2007d8311801f60262007d8387801f607ae007d81ed801f607be007d81f1801f607ca007d820d801f60e92007d8220801f6035a007d81f8801f612c6007d860f801f6148e007d820a801f60832007d8091801f602c6007d8239801f608a6007d810a801f60bb2007d85da801f6028a007d81b0801f603ae007d831f81f22006b0b01001ac0f0c006b0065001ac017c006b005b001ac322c006b0257001ac0964006b0005001ac01c4006b0749001ac1104006b03b9001ac08ac006b03e7001ac0004006b03f3001ac06b4006b03f1001ac2efc006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbbf0043c2c04010f07bb0043c0f84010f03dd0043c0f64010f06230043c0f9c010f03b90043c1c3c010f03d70043c0f6c010f03df0043c0fe4010f02590043c1a04010f07370043c1abc010f01310043c2604010f003d0043c06b4010f089b0043c009c010f0a890043c0f0c010f00fd0043c0fd4010f03ed0043c0fbc010f0af10043c0c64010f) (ReplayFast.packedGroup 0 0x10f03f30043c321c010f))))
def a17 : List (Nat × Nat) := [(2,0x35803c41800ae0400130082030), (11,0xd601c5078838419e0ae04f827408203f), (21,0x76b07e03e010006c02e010407c030), (25,0xed46b032e974038a11007883501a00cf04f823011004f0268104060011), (26,0x6b0078830015c08002080f8060011), (61,0x76a357974023c054027811407c02000f803801a009), (62,0xed41c509704601e20e106f03241800bf057027c10806e026810407c030013806402000e), (66,0x38a12e08f030013c09c02080f806002f0088034014009), (67,0xed66b00e283c41c20c004f820009a04101f00c005e010)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x518002801460bc20051821f801461916005181f8801460002005185df801460f76005181f08014607ba005181ec8014604ae005186438014600920051837e801461466005181eb801460caa0051820d8014612fa005180288015e0882005780538015e0b26005783918015e0ef2005781718181a00a30bbf0028c2c0400a307bb0028c0f8400a303dd0028c0f6400a30c870028c012400a30a330028c1bf400a303f30028c096400a30051002bc0e9c00af03a5002bc18cc18b9005185808014607860051802d8014604ae005181f8801460026005184be8014607e6005180e58014600920051802680146190e0051837e8014607ae005181ed80146177e005183dd8014607c2005181ee8014607b2005185198014600d2005184498014600a2005780fc8015e17d20057858a8015e083a0057820a8015e062a005785ea8015e12960057817e8015e0e5e04c28028c0fcc00a308930028c2c0400a303c30028c016c00a302570028c0fc400a300130028c25f400a301cb0028c012400a3004d0028c321c00a306fd0028c0f5c00a303db0028c0f7c00a30bbf0028c1eec00a303e10028c0f7400a303d90028c28cc00a301050028c03cc00a300650028c10fc00a305790028c178400a3023b0028c096400a302490028c30ec00a303ef0028c07fc00a30bcb0028c2a2c00a300e70028c185400a303110028c17bc00a30c270028c315c00a303350028c0ce400a300730028c255400a304cf0028c134400a302510028c093400a307b50028c183400a3028d0028c2ecc00a309570028c1df400a300eb0028c107400a302330028c14d400a3017d0028c04740955004d81f98013604b2004d812b80136190e004d828a8013602ee004d861e80a3a009303f30024c072c00930b010024c0f0c0093043f0024c15e4009301ad0024c096400930bbf0024c2a24009301310024c009c009303f50024c2b5c009303ed0024c00d4009301f90024c2b34187500358189800d60262003580e5800d60b4600358254800d604660035811b82012000b0c8b0002c0fcc000b00010002c2efc000b0b010002c1eec000b03e10002c0f74000b03d90002c321c000b00350002c00140093070f0024c188c009303d70024c005c0093041b0024c01440c3d0005801a80016044e0005864580016000a004983a4801260772004981f3801260002004981f980126035a004981f880126177e00498580801260f76004981f08012607ba004981ec80126190e00498053801260092004d85bd801360e26004d85228013610da004d85938013607be004d81b1801360892004d81c080136169a004d85f68013607c6004d8340801360d5e004d839b801361066004d81fc8013607de004d81f2801361136004d84498013607d6004d8626801360626004d80268015e00ae0067802d8019e10e6006782618019e1646006780038019e134a006781fd8019e17a2006780288183a009b0b270026c321c009b0b7b0026c0c64009b03170026c1894009b0b230026c07fc009b01c50026c077415190049801a80126044e00498002801260002004986458012607e6004980d68012607e2004985df801261602004983dd8012607c2004981ee8012607b2004986438012603960049800b801260dfa004981eb8012607b60049820d801260d52004985968012607be00498029801260092004d80268019e18e2006785a68019e0d02006783578019e0e6e0067830a8019e0e22006784498019e0622006782d78019e18b20067802d8019e05260067818c80f02006b0c8b001ac095c006b0259001ac0014006b0071001ac1d24006b0441001ac0ee4006b03e7001ac0004006b03f3001ac06b4006b03f1001ac2efc006b0b01001ac1eec006b03e1001ac0f74006b03d9001ac321c006b03c3001ac017c006b0065001ac00d400cf070f0033c188c00cf03d70033c0f6c00cf041b0033c0f7c00cf0b570033c0f8c00cf06810033c1abc00cf07370033c0fe400cf06f70033c0f9400cf089b0033c019c00fb061f003ec005400fb06cd003ec20ac00fb007d0044c0224012b03f5004ac080c012b01b503e940226177e00898580802260f76008981f08022607ba008981ec8022607e2008981e18022600ca008985ab802260dee0089802f80226002a00898366802261056008981f9802261136008983878022607ae008981ed8022607be008981f18022607ca00898643802260c46008980798022604ae0089812c8022600e2008983a4802260882008980d680226062600898044802560c0e00958264802560126009585a8802560dae009580fc802560fa600958119802560312009584c3802561152009584488315a012704cb0049c1334012702ef0049c0b9c086d008981898022607e20089800a8022607e60089844d80226177e008983878022607ae008981ed8022607be008981f18022607ca00898643802261602008983dd8022607c2008981ee8022607b2008983118022604ae0089812c8022600e2008983a4802260882008980d6802260122008980728022601c2008985a98022603f20089801e802260fa60089809c8022604660089830e80226130e008983a282daa010f00150043c0234010f008f0043c20fc010f04cb0043c1334010f04c90043c0bbc010f02e7021b401f6002a007d8580801f60786007d8032801f600be007d82bc801f60e62007d836b801f60c0e007d8264801f60996007d8266801f605de007d8173810da00cf0c8b0033c0fcc00cf0bbf0033c00d400cf070f0033c0f5c00cf03db0033c0f7c00cf07370033c224c00cf00010033c1a0400cf089b0033c0f8c00cf03e50033c0f9c00cf00050033c0ee400cf03f90033c1abc00cf0b010033c1eec00cf03e10033c106c00cf0c870033c0f7400cf03d90033c188c00cf03c30033c019c00fb0065003ec018400fb005d003ec1d2400fb0441003ec08ac00fb01ad003ec0fc400fb0259003ec04c400fb00ff003ec25c400fb003d003ec2d4c00fb0087003ec258c00fb0679003ec01f40c0d) (ReplayFast.packedGroup 3 0x69808f801a600d2007d8039801f612aa007d8049801f6099e007d830d801f604a2007d8188801f60f6a007d8306801f60efa029a8034c0f5c00d303db0034c06b400d30bbf0034c2c0400d307bb0034c0f8400d303dd0034c1f4400d30c570034c2e9c08290067812b8019e0026006784be8019e04b20067828a8019e1846006781f78019e0afa0067828e8019e0f9a00678175810da00af0b01002bc0f0c00af005b002bc095c00af03f1002bc004c00af097d002bc019400af005f002bc0fcc00af0bbf002bc1eec00af03e1002bc0f7400af03d9002bc321c00af0a33002bc185c00af0087002bc1de400af04c3002bc021400af0c9d002bc0bac00af00910300401461602005181e18014600b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6981eb801a607b6006981ef801a600ce0069844d801a600ae00698009801a612fa00698082801a601e60069802f801a60bc2006980d6801a6177e006983dd801a607c2006981ee801a607b20069812c801a618ba0069861d801a607de00698449801a603fe006980e2801a6151600698073801a60f9a006983e9801a6095200698303801a60466) (ReplayFast.packedGroup 1 0x6981f9801a61602006981f8801a6087e006982bc801a607860069802d801a600ca0069812b801a60052))))
def a18 : List (Nat × Nat) := [(2,0x1ac01e20c00570200082030), (26,0x1ac4282100070834019e09f04e81f40f2041), (36,0x35887141e20e1060027c13a08002080f8060011), (38,0xd621c50a083c41c20de06a8300138080026010407c011), (40,0xf106002b813e08002080f8060011), (43,0x1ac438a0c004f027010004101f00c005e011), (51,0x76b32e955038a12e08803c41c20d5067813c09803e01800bc040011), (52,0x1ac4aa81c507f03c41c20c004f020009804101f00c005e011), (67,0x2aa04b823c0cf028813c07c030017808003e004), (73,0xaa811e02f00f8056027010007c01c004)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9270010c1954004300510010c1bfc00430c870010c1bf4004305390010c0f7c004300010010c0fcc004301ad0010c0964004300570010c07e4004301c90010c077c004305150010c251c004300210034c19fc00d3008d0034c01ac00d307790034c30e400d30aeb0034c04e400d307070034c2a3c00d3081b0034c31f40a89002181f9800860392002185808008607860021802d8008604ae002181f880086177e002183dd8008607c20021820d8008607ae00218493800860caa002184be800860dfe00218643800860dfa0021829c8008607be0021802f8008604b20021826580086099a00218010801a6193a00698174801a60ef20069821b801a601560069800c801a6187200698383801a602720aea8010c0724004302570010c0f840043041b0010c0f5c004309270010c1954004306ff0010c14e4004303df0010c09640043055f0010c1474004309830010c30e4004300210034c2bac00d304150034c04e400d308030034c217c0a95006785808019e07860067802d8019e0caa0067802f8019e011e006780488019e0ef20067864e8130a00af0b01002bc0f0c00af005b002bc095c00af03f1002bc0f5c00af0927002bc195400af005f002bc0fcc00af0b51002bc015c00cf008f0033c1de400cf0c9d02614015e07ae005784938015e07e2005785a88015e005e005785808015e07860057802f8015e087e005782bc8015e07de005782798015e04320057802d8015e04ae0057832a8015e099a005784be8015e190e0057837e8015e020a005780318015e0bba005781f98015e04b2005781248015e0e4a005782688015e04a2005781998015e0656005782b78015e109e005780358015e1876005780ff8015e038a005786138015e0efe005782338015e0e0e005781228015e0286005785818015e0a8a005781748015e05de04888017c2c04005f03c30017c016c005f02570017c0fc4005f06550017c017c005f0c230017c31d4005f051d0017c32740ef1000780288001e1602000781e18001e01460007802f8001e00b6000780028001e0bc2000782ef8001e0bba0007821f8001e1916000781f88001e177e000783dd8001e07c2000781ee8001e07b20007812c8001e04ae000780098001e12fa000780178001e0772000782208001e00e2000780538001e0e46000783bc8001e0986000783038001e05c6000780408001e000e005782c98015e084a005783cc8015e07aa0057837a8015e0cfe005782668015e013a005781948015e068203be8017c322c005f00050017c0144005f00570017c095c005f03f10017c0fcc005f00290017c0f5c005f03db0017c0f7c005f0b010017c0f0c005f005b0017c004c005f097d0017c0414005f00f30017c0194005f043f0017c15e4005f05df0017c1774005f00010017c06b4005f0bbf0017c1eec005f03e10017c0f74005f03d90017c0964005f00670017c1e64005f03d50017c1bd4005f00690017c226c005f007d0017c07e4005f01df0017c1f4c005f09470017c08cc005f00b10017c0fd4005f00950017402c6113600b1807e802c600be00b1821f802c60af200b18372802c60bba00b185df802c6160200b183dd802c607c200b181ee802c607b200b1812c802c604ae00b18541802c6111200b180d7802c6011200b185f1802c6046a00b181f6802c60c0600b1855e802c6063200b1829a802c6083a00b18275802c604a2073e8017c322c005f03f10017c004c005f0b010017c0004005f03f30017c0014005f03c30017c017c005f00f30017c0144005f00570017c019c005f0bbf0017c1eec005f03e10017c0f74005f03d90017c177c005f05dd0017c1e64005f03d50017c1bd4005f00650017c0414005f02570017c00a4005f03d70017c0f6c005f03df0017c01a4005f089b0017c06b4005f043f0017c15e4005f005b0017c25f4005f007d0017c07e4005f07d30017c02c4005f06070017c21ac005f02330017c0964005f01df0017c251c005f05e10017c1dec005f0bdb0017c179c005f066d0017c1054005f0b4f0017c00bc01730c6f005cc2d9c01730419005cc0eb40a2500b18119802c6087e00b182bc802c60bc200b185df802c6160200b183dd802c607c200b181ee802c607b200b1812c802c604ae00b18048802c60e4600b18266802c600e600b1804a802c6042a00b181fa802c60b6600b180d7802c617c600b18301814d200fb0b01003ec0f0c00fb0105003ec019400fb005f003ec0fc400fb0c87003ec0fbc00fb0b51003ec039c00fb07cd003ec191400fb0725003ec133400fb0607003ec0bbc00fb0333003ec010400fb02e7003ec108c0a05006981f1801a607ca0069812c801a604ae00698117801a60a2a006980bb801a602ea0069833f801a60e02006984ab801a616b200698267801a60d1a04d08033c322c00cf00050033c014400cf00570033c095c00cf03f10033c0fcc00cf00290033c0f5c00cf03db0033c0f7c00cf0b010033c0f0c00cf005b0033c004c00cf097d0033c03f400cf00f30033c019400cf043f0033c15e400cf05e10033c000400cf01ad0033c2efc00cf07bb0033c096400cf00670034c226c00d30069003ec095400fb01f9003ec077c00fb07d3003ec251c00fb0233003ec01f4016300850058c0cdc016303390058c23ec016300950058c0fd40163019d0058c06d4016308890058c02240163038b0058c0fb4016303190058c138c016302510058c1cfc016305170058c049c09590095818981df20113067d04444021607b6008582f080216087e008581f0802160fa20085839e80216082a008584018107200fb03f3003ec06b400fb0259003ec07e400fb01df003ec251c00fb0257003ec0fc400fb0029003ec0f5c00fb03db003ec0f7c00fb0013003ec2c0400fb03c3003ec017c00fb005b003ec2efc00fb07bb003ec0f8400fb03dd003ec0f6400fb008f003ec024400fb0723003ec1de400fb04c3003ec327400fb08fb003ec00f400fb0139003ec186c00fb081b003ec286400fb0419003ec30a4082d) (ReplayFast.packedGroup 3 0x4b80108012e07de004b80298012e00960051820d801460a72005181eb80146082a0051837e801460702005180918014602620051825d8014615ae089e8010c072c004301ad0010c07e4004301df0010c1454004309470010c2fa400430b1503534001e000a000786458001e07e2000785df8001e1602000783dd8001e07c20007812c8001e04ae000781e18001e00b60007802f8001e00a200078003800860836002181eb80086124e0021837f800860caa002184be80086004200698038801a6014e006982c9801a60cfe006983bc801a605c204cc8010c2c04004303c30010c016c00430c8b0010c095c004303f10010c001400430bbf0010c1eec004303e10010c001c0043041b0010c0f5c0043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5380e58014e1512005380988014e004e005381fa8014e15ae005381f68014e06260053801a8014e03f2005381f78014e01ce0053861f8014e15fe005382d58014e01d60053818f815ba00a30bbf0028c2c0400a307bb0028c0f8400a302590028c012c00a30a450028c21b400a30b270028c2d3407dd004b81138012e07c2004b86438012e0396) (ReplayFast.packedGroup 1 0x14e1602005381e18014e020a005380798014e087e005382bc8014e07e6005380d68014e07e20053812c8014e04ae))))
def a19 : List (Nat × Nat) := [(3,0x78830015c08002080f8060011), (16,0xff078838419e0c5057027c08203f), (23,0x65d2aa07141aa0c0040017809804101f00c003e011), (37,0xed665e078838419e0c5057027c08203f), (40,0x3b587141e20e106782b808203f), (41,0x35887141e20e1060027c13a08002080f806002f), (43,0x1ac4cba5f80e283f81e20e1060020009804101f00c003e011), (51,0x2aa033c180080037813c08a04101f00c003e011), (62,0x1daccba1c507f030010004101f00c005e02200f804801c004), (66,0x6b132f17e4aa812e08003fc1dc0e406f01b80c803e01800bc01c004), (68,0x1fe0fd07c83841b209d), (74,0x5e0100079032816008a041)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x211003bc01dc011f013b047f401de07b200778643801de16020077837e801de0c2a007784e5801de082e007784c8801de00b60cbe8003c0004000f00050003c0814000f0bbf0003c2c04000f0c8b0003c1eec000f03e10003c0964000f02570003c321c000f0a370003c1bc4000f08f10003c04d4000f025b0003c26b4000f0007003bc01dc011f041b0047c14e4011f03d70047c0f7c011f09270047c1bf4011f00530047c23fc011f09010047c2644011f0ab70047c016c011f059f0047c1624011f05af0158401de000e0077821f801de0af2007782f0801de000a00778645801de04ae0077812c801de146e0077812d801de135a00778000801de026a00778478801de0de200778102801de190e00778580801de00260077803b8023e07ae008f84938023e0dfa008f80298023e0706008f84cf8023e11fe008f84808023e1322008f84d08023e00b6008f80328023e07da008f84be8023e0bde008f82d78023e058e008f85ef8023e179a008f85e98023e183a008f80b08023e066e008f819a8023e00e6008f84478023e0f1e0844803bc322c00ef0a37003bc004c00ef0bbf003bc2c0400ef07bb003bc0f8400ef03dd003bc0f6400ef0007003bc177c00ef06f7003bc10fc00ef0579003bc178400ef05dd003bc001400ef0257003bc096400ef025b003bc26b400ef0001003bc04d400ef08f1003bc1bc400ef0205003bc0f6c00ef03df003bc01dc011f03830047c267c011f08ff0047c2404011f09a10047c1054011f0ab70047c2814011f09570047c0fb4011f07230047c023c013b0091004ec1e64013b009d0055c019401570bdb0055c21ac015707750055c00b41339009d851b80276177e009d8580802760f76009d81f080276191a009d84c880276061a009d818980276081a009d820e802760b3a03f48048c322c01230a370048c17840123043f0048c1c8c012305790048c0014012302570048c09640123025b0048c26b4012300010048c1bc401230bbf0048c2c04012307bb0048c0f84012303dd0048c301c01230bd30048c0194012301010048c32340123078b0048c089401230a0f0048c0fbc0123014903284023e0bc2008f821f8023e04ae008f812c8023e146e008f812d8023e135a008f85808023e124e008f80298023e17a6008f80328264200ef03db003bc322c00ef0a37003bc004c00ef0007003bc10fc00ef0579003bc178400ef0001003bc001400ef08f1003bc1bc400ef0205003bc2efc00ef0b01003bc1eec00ef03e1003bc0f7400ef03d9003bc095c00ef0c87003bc1bf400ef0a33003bc01dc011f005b0047c0194011f00f30047c00c4011f097d0047c0584011f008d0047c08f4011f07230047c28b4011f07cf04ce4023604aa008d82bc80236177e008d8580802360f76008d812b80236111e008d863c80236108a008d823b80236082a008d818980236049a008d83a982f4a00ef0257003bc096400ef0a37003bc096c00ef09ad003bc2efc00ef0b01003bc1eec00ef03e1003bc0f7400ef03d9003bc321c00ef0c8d003bc264400ef030d003bc0c4c00ef0615003bc107400ef03f5003bc05741181003181ed800c607be0031812b800c604b20031812d800c6121a003182bc800c607de00318009800c6177e00318580800c60f76003181f0800c607ba0031802d800c600c200318032800c612fa003185aa800c60f9a003184ce800c6061e00318624800c60b4a0031850d800c60b960031801881052000f00050003c0004000f01350003c23c4000f06f10003c0814000f0bbf0003c2c04000f0c8b0003c1eec000f03e10003c0964000f0c870003c001c00ef041b003bc14e400ef03d7003bc0f7c00ef06fd003bc1abc00ef0737003bc23fc00ef090101c54001e04ae0007812c8001e146e0007812d8001e135a0007809a8001e11e2000783788001e040a000786438001e1602000780098001e000e007781ef801de07b6007781eb801de0dfa0077847f801de120200778567801de00a6007784c8801de002a0077802d801de098e007782f7801de00060077855c801de10e6098a8029c1bc400a708f10029c081400a702590029c0e0c00a701350029c240400a709a10029c23fc00a7099f0029c1c1c00a703750029c0d7400a70bf50029c22b400a708530029c2fcc1235001585808005613220015802d800560bde001582d780056080205368003c095c000f02590003c28dc000f025b0003c26b4000f01350003c23c4000f06f10003c0814000f0bbf0003c2c04000f07bb0003c0f84000f03dd0003c0f64000f06af0003c1cdc000f0c050003c3104000f04830003c08cc000f0007000ac23fc002b090103624001e190e000785808001e0dfa0007830a8001e0622000784c88001e00b60007802e8001e00ca000785568001e0b5a000785ab8001e0f320007837b8103a000b00010002c2efc000b0b010002c322c000b07bb0002c0f84000b03dd0002c0f64000b02590002c095c000b0c870002c0fc4000b03f30002c06b4000b00050003c10fc000f05e10003c15e4000f00510003c0f0c000f0007000ac0174002b005f000ac0194002b00f3000ac1c3c002b0623000ac2394002b03d7000ac0f6c002b041b000ac0f7c002b0053000ac187c002b0015003bc01a400ef01f9003bc072400ef01df003bc145400ef0947003bc1f4c00ef0233003bc01dc011b07230046c0214011b02070046c0b74011b02d90046c2bac011b01390046c1874011b03110260401de0466007780e4801de177e00778387801de07ae007781ed801de07be00778643801de1602007783dd801de07c2007781ee801de07b200778311801de087e007782bc801de04b20077812b801de00e60077847d801de012a00778575801de07ea0077809c801de035e0077830e801de0c0605348034c0fc400d300150034c2c0400d303c30034c041400d300650034c10fc00d305790034c177c00d305dd0034c096400d302570034c0fbc00d30b510034c01f400d300e70034c133c00d304d10034c01dc0d19) (ReplayFast.packedGroup 3 0x13b0055c023c015703830055c0814015702590055c095c01570bbf0055c2404015708ff0055c2684015709050055c06b4015707d30055c12a4015708bb0055c06c4015700ab0058c05ec0163051b0058c251c01630c850058c04b40163016f0058c091c01630ab305d6402ae04b200ab862280e2a013b0b01004ec016c013b0063004ec32fc013b0a3504c54023e040a008f812c8023e04ae008f80bb8023e02ea008f859a8023e15ae008f80e48241200ef0a5d003bc0f9c00ef0205003bc2efc00ef0b01003bc1eec00ef03e1003bc0f7400ef0259003bc0f8c00ef0681003bc1abc00ef0737003bc0fe400ef0c03003bc174400ef05bb003bc104400ef089b003bc04b400ef08d5003bc2ec400ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x778645801de04b200778643801de16020077803b802ae07be00ab81ed802ae07ae00ab837e802ae0dfe00ab809d802ae001e00ab8047802ae015600b1811c802c6113600b184d6802c618d600b18428802c613b200b18649802c6135600b184c881c1a01570c8b0055c0004015700050055c321c015703df0055c0f6c015703d70055c1bf40157) (ReplayFast.packedGroup 0 0x1de000e00778002801de0002))))
def a20 : List (Nat × Nat) := [(2,0x1e20c00570200082030), (3,0x7882b813e08002080f8060011), (10,0x6b02aa0330190080027810407c03c01800bc032011), (24,0x75638197e4ba25540e285041fc0d406082b809e04101f00c005e011), (41,0x2e807141e20e1060827c13a018), (52,0x1ac4cba1c507f030010004101f00c005e01f), (59,0xd600f1057020009c04101f00c005e011), (70,0x1d58e066352aa07142f012e08003fc1e20e406f03501820be040013c08203e01800bc01c004), (71,0x35807141e20e106a830414004e), (72,0xd625f92aa03c41780ae04f82000fa06402a010407c03b01800bc01c004), (78,0x2fc15502820c10268114082030017806402200e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d0021c0194008701010021c016400870b430021c1e24008702250512400b6168a002d83e7826720007000f0001c00b400070a5d0001c321c000706fd0001c0f5c000703db0001c0f7c000705d10001c10fc000705790001c177c000702050001c2efc00070b010001c1eec000703e10001c0f74000703d90001c120c000700030021c010c00c309ad0030c0a1c00c309910030c06dc0c290043812c8010e04ae004385808010e188e0043802c8010e029e004380bd83112000702050001c297400070c870001c1bf4000703d70001c0f6c000703df0001c1744000704830001c08cc00070bbf0001c2c04000707bb0001c0f84000703dd0001c0f64000700030021c185400870a1d0021c2afc0087004303b04000e001e000385808000e04ae0003802d8000e12fa000380318000e00ba000385df8000e0f76000381f08000e07ba000381ec8000e190e000385198000e0dfa00038001801860a22006180a480186028e0061821b801860eda0061820c801861396064a8021c0814008704830021c08cc008704a90021c08dc0087043f0021c15e400870c870021c2f1400870a1d0021c1edc008703ed0021c2b640511002d852e800b6190e002d837e800b607ae002d81ed800b607be002d82e8800b6177e002d8580800b60f76002d81f0800b607ba002d81ec800b61466002d821f800b60af2002d8102800b604b2002d8225800b6027a002d8361800b60c2a002d8001800b61322002d84d6800b6188a014e8001c2974000703d70001c0f6c000703df0001c174400070bbf0001c2c04000707bb0001c0f84000703dd0001c095c0007005b0001c018c000700030016c2f24005b0cbf0016c28d41339000380308000e0622000381028000e04b2000383618000e177e000385808000e0f76000381f08000e07ba000384498000e188a000386218000e08fa0003865e8000e082e000383b68000e04820003800181362002b0a5d000ac321c002b06fd000ac0f5c002b03db000ac0f7c002b05d1000ac2efc002b0b01000ac1eec002b03e1000ac0f74002b03d9000ac185c002b000f000ac28cc002b043f000ac15e4002b0205000ac0964002b0257000ac05e4002b0177000ac05d4002b092d000ac2edc002b0c23000ac31dc002b0445000ac23ac002b0957000ac224c002b044b000ac04f4002b028b000ac08e4002b047f000ac1854002b0689000ac0914002b081d000ac32fc002b05b1000ac2564002b0417000ac020c002b0223000ac2954002b0c2d001540046000e00118002800460002001185df80046160200118645800460f76001181f08004604b20011864380046002a0011820d800460a72001181eb8004607be0011837e800460dfe00118340800460d5e0011839b8004601720011809d8004613560011844d800460e0e001184d6800460a56001184c8800460022002d802d800b619a2002d82c4816ea002b0007000ac0004002b0005000ac0814002b0bbf000ac2c04002b0c8b000ac1eec002b03e1000ac0f74002b03d9000ac0964002b0257000ac01dc002b025b000ac004c002b09ad000ac02ac002b0383000ac04ec002b00b1000ac0054005b03d70016c0f6c005b03df0016c0f8c005b06af0016c1af4005b07370016c1aec005b00b90016c0f94005b0c410016c26ac005b02390016c2294005b0b530016c27bc005b00790016c3234005b09910016c0bfc005b030d0016c0c3c005b0a0f0016c1074005b099d0016c0524005b010f0016c264c005b0a3f0016c1c0c005b04150016c0fb4005b00f90016c0f34005b002d0021c040c00850079835d801e604ae0079802d801e6014600798261801e6098e0079804c801e6012e00798040801e600f205ba800ac322c002b0005000ac001c002b0257000ac0964002b0077000ac096c002b09ad000ac0004002b00ab000ac04ec002b00b1000ac0e0c002b0b01000ac1bfc002b00bb000ac0f7c002b00150060c08e4018300bd0060c3234018309910060c08940183030d0060c1c1c0183053b0060c0d74018308ab0060c2444018304b30060c2264158500bd8009802f600b600bd802f802f600ca00bd8027802f612fa00bd8492802f60aee00bd85ab802f60e0e00bd800c802f60df200bd865d802f607aa00bd83cc810da002b0c8b000ac0004002b0005000ac01dc002b0007000ac02ac002b0257000ac0964002b025b000ac26b4002b013b000ac02c4002b00bb000ac0f7c002b03db000ac1bfc002b0383000ac0814002b0b01000ac2404002b08ff000ac0054017b0c8d005ec2644017b030d005ec0c3c017b0707005ec14ec017b0543005ec0d74017b08ef005ec0524017b0763005ec113c017b038b005ec057c13a100158567800560026001586438005616020015802d8005600be0015803280056098e0015826180056124a001585ab80056041600158107800560df2001581ea800560f320015800a802f60e0e00bd838a802f6037a0922805dc04ec01770257005dc09640177025b005dc26b401770013005dc2c04017706af005dc1cdc017706bb005dc02e401770239005dc2294017709ab005dc243401770707005dc26440177005b005dc028c017705ef005dc130c01770099005dc02040b7500b9809d802e6040a00b98480802e611fe06c48058c0e0c016302590058c2efc01630b010058c1a04016303910058c0e5c0163050f0058c1f0c0163071d0058c0f7c0163020f0058c0d64016308650058c0f6c0163091d0058c2a3c016303d7042d402ae04ae00ab812c802ae04b600ab84d6802ae040a00ab85df802ae160200ab83dd802ae07c200ab81ee802ae07b200ab8643802ae0dfa00ab81eb802ae07b600ab81ef802ae0d0200ab8357802ae0e6e00ab8620802ae015600b18646802c6132200b18112802c6061a00b18189802c6061e00b1830a802c6083a00b1820b802c6155e00b180a4802c6037200b180ea81bca01570c870055c185c015706fd0055c2c040157005b0055c017c015700650055c2ab4015709250055c32240f31) (ReplayFast.packedGroup 3 0x1ad0021c226c00870c470021c27bc008707d30021c12a4008703ed0021c08cc008702370021c22ec008703190021c06bc008700590021c2b6407e90015852e8005604b20015812b80056177e0015858080056140e001581cb8005602ea001581ca80056176e0015856f800560fe60015829b80056045a001580d6800560b9e001583b780056135a001583378256a0007043f0001c15e4000705e10001c2efc00070b010001c1eec000703e10001c0f74000703d90001c0964000702570001c321c000706fd0001c28cc000706170001c0f5c000703db0001c0f7c000700150001c000c008702390021c22940087089b0021c0a440087090d0021c26b400870bc90021c212400870a150021c01c40087))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x61821f801860af20061809d80186002a006181c18018614ba0061812c8018604ae006185808018612020061847f801861342006184df801861262006185d5801860cde0061814c801861926006182f1801860dd200618139801860ede006185a080186045a095a8021c04ec008703830021c10fc008705790021c177c008702050021c2c040087) (ReplayFast.packedGroup 0 0x6184d680186040a))))
def a21 : List (Nat × Nat) := [(1,0xd621c5078838418209e04e020009c04101f00c005e011), (8,0x35803c415c08002080f8060011), (10,0x1dac38a10007883841aa0a004f027409c04101f00c005e011), (22,0x3ab1c0cbf45d12aa04b818206e032010407c030017807c022004), (33,0x35887141e20e106a033c18209d040010407c030), (48,0x35887142820f1070837819c0c104f027409c04101f00c005e011), (60,0x358197438a14106701b80bc04f018008002200e), (88,0xd601c506a830414009e04e820008203e01e00c005e011), (92,0x6b032e87141e20e106f035018209d), (94,0x1970ba014106082b813a05e027811407c030017808003e011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf80008003e190e000f85df8003e1602000f86458003e0f76000f81f08003e0836000f81eb8003e0dfa000f809d8003e0706000f829c8003e07be000f821f8003e0af2000f83728003e0bba000f81028003e04b2000f812b8003e14ba000f82e88003e176e000f84f78003e0086000f815b8003e135a000f81598003e1792000f850a8003e1096000f82318003e11fe000f859f8003e00e2000f86258003e1356000f811c8003e07de000f815a8003e04fa000f84f382642000700110001c10fc000705790001c001c000700010001c0014000702050001c2efc00070b010001c322c000707bb0001c0f84000703dd0001c0964000702570001c000c001f025b0007c004c001f09ad0007c0054001f03830007c04ec001f002d0007c003c00830c8d0020c2644008302250020c0c4c0083030f0020c0fd40083001b0020c229400830a810020c00c4008304170020c0524008301d50020c2ad4008309d10020c1a4c00830c410020c29dc008301cf0020c0e64008304810020c066c117100318189800c607ea0031809d800c6070600318627800c60e0e003181ae800c6135600318488800c6116e0a4e800dc0c4c003703f5000dc0c3c0037030d000dc08940037013b000dc0e0c00370205000dc0f7400370901000dc26840037001b0018c0f5c0063099d0018c105c0063041d0018c088c006301490018c075400630ab50018c278c006309d10018c31040bc9001b81898006e07ea001b81128006e189e001b85f981c1a001f0c8b0007c0004001f00050007c0814001f00070007c000c001f00130007c0054001f002d0007c04ec001f02570007c0964001f025b0007c0044001f043f0007c15e4001f05e10007c177c001f05dd0007c2efc001f0b010007c1eec001f03e10007c0f74001f03d90007c017c001f00650007c0414001f00590007c08e4001f08a50007c0fbc001f00e70007c1f34001f000f000dc133c003704d1000dc0f5c00370031000dc1a34003703db000dc1e640037023d000dc11040037006d000dc0f7c003703d5000dc30e4003706f5000dc26ac00370577000dc2cc400370be3000dc006c008300410632401660146005980328016600b6005986458016600020059800280166040a005980038016600060059800980166002a00598016801660276005981c18016604ae0059812c8016604b60059800880166087e005982bc801660bc2005982ef801660bba005985df801661602005983dd8016607c2005981ee8016607b2005984808016611fe005984d08016607da0059802c8018607ae006181ed8018607be006184ab80186140a00618391801860c02006182708018600ba006183cc8018607aa0061837a801860cfe006180278018617c600618390801860bde0061805382ae200bb0b01002ec095c00bb005b002ec25f400bb0065002ec2efc00bb07bb002ec0f8400bb03dd002ec28b400bb07cf04ce4016601fa0059802e8016600b60059809d8016604ae0059812c8016604b6005984d680166087e005982bc80166160200598493801660dfe0059802c801860e0e006182f7801860b5e006182a48018607f20061805e801860cfe0061806780186063e006181908018609d6006182988018607de0061856c8018604a2006181618018607ea006180af8227200b30013002cc095c00b3005b002cc25f400b30065002cc178400b3043f002cc096400b3004f002cc19fc00b30073002cc01c400b3006b002cc281400b30723002cc2f4c00b303df002cc2b8c00b308ed0163400b60276002d81c1800b6177e002d8580800b60f76002d81f0800b607ba002d812c800b60722002d81cb800b6176e002d83e1800b60e3a002d8116800b6041e002d8086800b610ca002d8261800b6123a002d802d800b6141e0c8c800ac0014002b0c8b000ac095c002b0259000ac000c002b025b000ac26b4002b0011000ac10fc002b0579000ac0004002b0205000ac2efc002b0b01000ac1eec002b03e1000ac0f74002b03d9000ac321c002b06fd000ac0054005b0c8d0016c2644005b03130016c0c3c005b06150016c0fd4005b04170016c04f4005b01b90016c0524005b01d50349400561916001580028005600220015800180056190e0015800380056177e00158580800560f76001581f08005607ba001581ec800560c2e0015800a800b60dfa002d81eb800b607b6002d81ef800b61466002d8009800b60bc2002d821f800b60002002d8102800b604b2002d812b800b600b6002d802f800b600ca002d8079800b60062002d84be800b6114a002d800c800b6047a002d8039800b611f6002d8046800b6103e002d80af8107200330723001640056190e0015837e8005607ae001581ed8005607be001585df800561602001583dd8005607c2001581ee8005607b2001585198005604ae0015812c8005604b6001582f080056087e001581178005602ee001580ba8005618ea0015833f8005612ae0015813d80056030e02848001c00440007043f0001c15e4000700070001c0004000700050001c081400070bbf0001c2c0400070c8b0001c1eec000703e10001c0f7400070a5d0001c000c002b013b000ac005400330043000cc26b400330019002cc016400c309910030c0c4c00c303f50030c018400c70063003bc283c00ef0281003bc052400ef01b5035f4018e07060063812c8018e1332006383d1824d200c3013b0030c081400c309010030c23fc15390019800180066040a0019821f800660af20019809d80066002a001980218006607060019852e8006604b20019812b80066020a00198030800660472001984528006607de001980078006607ae001981ed8006607be001982e88006617920019850a80066121a001984f78006600e2001983c480fb2001f02390007c0194001f005f0007c016c001f03830007c1774001f02570007c2c04001f09270007c1bfc001f000f000cc013c003304cb000cc13340033097d000cc1c1c003309a7000cc006c003300190031c23e400c709950031c1fec086d) (ReplayFast.packedGroup 1 0x9c249c002705390009c0f7c002702050009c2404002708ff0009c28140027067f0009c013c002707070009c1624002705af01584003e000a))
def a22 : List (Nat × Nat) := [(1,0x7882b810004101f00c005e011), (7,0xd620f1057027810004e02080f806002e), (9,0xd625d00a084401e20e106f035018a0c1057028013a04f02280f806002e010007c02200e), (12,0x3ab1c0cbf45d12aa04b8182064027810407c030017807c022004), (13,0xed663607883841bc0d406703141820ae04e8104072018), (22,0x38a100070835418209e04e820009e04101f00c002200e), (24,0x76b2e803c41c20df06a031418209e04e8104072018), (46,0x1d58e065d12aa07142820c1037019008203e01800bc02200e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1651 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1651 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1651 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1651 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1651 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1651 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1651 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1651 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1651 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1651 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1651 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1651 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1651 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1651 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1651 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1651 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1651 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1651 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1651 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1651 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1651 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1651 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1651 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1651 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1651 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1651 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1651 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1651 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1651 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1651 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1651 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1651 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1651 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1651 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1651 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1651 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1651 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1651 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1651 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1651 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1651 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1651 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1651 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1651 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1651 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1651 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1651 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1651 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1651 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1651 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1651 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1651 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1651 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1651 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1651 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1651 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1651 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1651 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1651 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1651 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1651 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1651 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1651 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1651 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1651 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1651 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1651 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1651 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1651 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1651 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1651 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1651 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1651 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1651 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1651 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1651 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1651 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1651 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1651 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1651 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1651 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1651 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1651 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1651 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1651 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1651 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1651 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1651 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1651 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1651 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1651 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1651 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1651 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1651 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1651 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1651 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1651 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1651 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1651 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1651 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1651 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1651 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1651 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1651 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1651 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1651 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1651 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1651 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1651 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1651 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1651 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1651 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1651 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1651 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1651 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1651 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1651 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1651 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1651 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1651 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1651 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1651 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1651 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1651 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1651 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1651 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1651 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1651 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1651 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1651 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1651 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1651 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1651 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1651 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1651 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1651 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1651 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1651 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1651 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1651 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1651 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1651 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1651 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1651 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1651 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1651 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1651 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1651 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1651 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1651 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1651 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1651 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1651 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1651 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1651 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1651 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1651 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1651 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1651 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1651 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1651 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1651 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1651 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1651 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1651 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1651 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1651 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1651 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1651 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1651 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 2, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1651 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10882) : outRef i%2≠0 → outRef i/2<1651 ∧ newAt (outRef i/2)=i := by
  by_cases he0_85 : i<5440
  · by_cases he0_42 : i<2688
    · by_cases he0_21 : i<1344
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
          · by_cases he15_18 : i<1152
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
            · by_cases he18_19 : i<1216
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
      · by_cases he21_31 : i<1984
        · by_cases he21_26 : i<1664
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
              · by_cases he29_30 : i<1920
                · have h := routePg29 ⟨i-1856,by omega⟩
                  rw [show 1856+(i-1856)=i by omega] at h
                  exact h
                · have h := routePg30 ⟨i-1920,by omega⟩
                  rw [show 1920+(i-1920)=i by omega] at h
                  exact h
        · by_cases he31_36 : i<2304
          · by_cases he31_33 : i<2112
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
            · by_cases he33_34 : i<2176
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
          · by_cases he36_39 : i<2496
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
            · by_cases he39_40 : i<2560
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
    · by_cases he42_63 : i<4032
      · by_cases he42_52 : i<3328
        · by_cases he42_47 : i<3008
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
        · by_cases he52_57 : i<3648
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
              · by_cases he55_56 : i<3584
                · have h := routePg55 ⟨i-3520,by omega⟩
                  rw [show 3520+(i-3520)=i by omega] at h
                  exact h
                · have h := routePg56 ⟨i-3584,by omega⟩
                  rw [show 3584+(i-3584)=i by omega] at h
                  exact h
          · by_cases he57_60 : i<3840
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
      · by_cases he63_74 : i<4736
        · by_cases he63_68 : i<4352
          · by_cases he63_65 : i<4160
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · by_cases he66_67 : i<4288
                · have h := routePg66 ⟨i-4224,by omega⟩
                  rw [show 4224+(i-4224)=i by omega] at h
                  exact h
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
          · by_cases he68_71 : i<4544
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
        · by_cases he74_79 : i<5056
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
          · by_cases he79_82 : i<5248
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
  · by_cases he85_128 : i<8192
    · by_cases he85_106 : i<6784
      · by_cases he85_95 : i<6080
        · by_cases he85_90 : i<5760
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
        · by_cases he95_100 : i<6400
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
          · by_cases he100_103 : i<6592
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
      · by_cases he106_117 : i<7488
        · by_cases he106_111 : i<7104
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
              · by_cases he109_110 : i<7040
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
          · by_cases he111_114 : i<7296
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
        · by_cases he117_122 : i<7808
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
          · by_cases he122_125 : i<8000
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
    · by_cases he128_149 : i<9536
      · by_cases he128_138 : i<8832
        · by_cases he128_133 : i<8512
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
        · by_cases he138_143 : i<9152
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
          · by_cases he143_146 : i<9344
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
      · by_cases he149_160 : i<10240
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
          · by_cases he154_157 : i<10048
            · by_cases he154_155 : i<9920
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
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
        · by_cases he160_165 : i<10560
          · by_cases he160_162 : i<10368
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
          · by_cases he165_168 : i<10752
            · by_cases he165_166 : i<10624
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
              · by_cases he166_167 : i<10688
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
            · by_cases he168_169 : i<10816
              · have h := routePg168 ⟨i-10752,by omega⟩
                rw [show 10752+(i-10752)=i by omega] at h
                exact h
              · by_cases he169_170 : i<10880
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10882 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10882 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10882 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10882 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10882 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10882 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10882 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10882 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10882 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10882 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10882 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10882 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10882 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10882 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10882 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10882 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10882 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10882 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10882 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10882 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10882 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10882 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10882 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10882 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10882 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 51, newAt (1600+i.val)<10882 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1651) : newAt i<10882 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
