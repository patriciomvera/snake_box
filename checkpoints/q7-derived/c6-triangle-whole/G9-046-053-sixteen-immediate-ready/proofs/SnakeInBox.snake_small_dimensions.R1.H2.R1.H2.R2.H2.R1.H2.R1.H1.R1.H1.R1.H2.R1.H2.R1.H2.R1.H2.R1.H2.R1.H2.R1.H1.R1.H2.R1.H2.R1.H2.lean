import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x18843b31cdc3b21ac039617805b60d945b50d905b40cc06ac0bb05b11680f393c985df3c905b2146c0bd02f05181444510143c54e01b454d01b054c149051c145cf23094439003f838a0e2038703ec329018831d093c25d015c05503dc0f5093005104e40e502e00b402b40490110043 else 0x18b000120c893d16e05bf16f4fa63e80f953dc0f563d00f2d21b043621604382168439230c8db0ed83ba236482e0dc03740dbc80320048c00c243031ff430620ac7f90c2084b1fec8293dbcf3f3cb02793cac82c0540110202cf921ef87d13e20f813db0f523cf0f291c4c65b19746f6) else (if page < 3 then 0x3ef0fb93ed4faf3ea8fa33e64f873dd0f443cc4fb83e608e623a0754239c9491cf87401d048e02508fb73eccf973dc88d226787031c148c61c1070624acfb23eb0fa73e84f963e30f713d5cf413cb88691a1c6811a106831a086921a448741a5c944254066819b492819bc93f2518624 else 0x32b4cb43678caf32d4d9f32dcda137b4d86322ce1135b8c6e3734c4c3558deb37a8dc83090dc43718d973464d172d10d15344cb433448d1135a8b0b3594b083438ad03430acf3418c6a2c0cb002ae8b402ce4b362bc8aed2bb0ac22974a5b1e647a0240c7a124107a2241497425d4fbd)) else (if page < 6 then (if page < 5 then 0xdd830c05480c53928e2f3b88f0e3c74e1c3b68ed23c64df537dcec83a9cd593578cdc3ad0ede3254c993250ea4324cea33b58ece3a18e853a10bfc2ffcbfa39f0c012fece7e2ff8e9c39ece9e3a30b153a4cb122c44e8e3a34e802b70ad639a0a8e2a34e7039a8e693968db338a0cac else 0x17e05f617cc5e80fc43f00fb83eb0fa03e50f883e10f783dd0f542a70a982a30a8029e0a7429c0a582950a482900a0cdbd1a8cd0514389de27449c32704957252c94324e492c24248f123a48e123548c9223086520d48171f7c7701d587421c847071a7c678179c5c3157c4400ef439e) else (if page < 7 then 0x23108c21f648bf22c88ac13a438b0db410203e00f60198058014c0413f5cfd63f449c426cc9b123f08fb23e48b522d08af20f883d20e4836207881d20688181fb87ed1fa07e61f947e31cbc7291c907221bb46e51b7c6dd1b6c6d71924648191c64218fc63c18e463818d463417fc5fc else (if page < 8 then 0x394ca0035c8d753a64d743c28d3c39dce7639d4efa347cd233488d213bf4ef63bccc773a58ed831e0c2c30a4c2a3b0cec433e4c892cfcc683194ace3104acb3050ac83048c392c38b062be4aee29fca5e28f0a6520545e424f893c157492924905310e7439a237081223688d80cd0336 else 0x35087322140a9d3740ce425dc8240d4005937f091d05bcfd30fc8b2f09cc3f82804a0519409ff09886e03f60a0332fc23e3ab4cbe32f4ccc3afca1a2898a1209342491b98a1d009cb892224a1317c8b8a19f8ce61c20d8c1e907b9003c3520d3ccf61b48a4c277c4952b88def3780951)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x22f88a8235cfd41fd88263f3c8273f406f01cd0fce1cccfcd18c46bf18c86be3f28fc93f14fc63c4490124088a421188471fd46f11b006070ad82b722a8fc300c40d52674f153504dbe1fd08453964e5f2f08448207c44c0a4c7962824a222e04b2d097c5ba30b800e23b42503838e22 else 0x2d74c0b2a98ccf3344b1f315ce2732785453274d601e38d483904e4530c4d7d32ccde930e0a402950d953204e0d3830d9a13404dc13644d6134c4d7003000a0d24024004c5cf151054214f8386047008c035c98d263098e242c93b24289d8243c3c60f204e713983a70ea035b0d70fd9) else (if page < 12 then 0x7f023a1d8c23808f037a0df0196062008001e418d0c3475e1d8449a126412c04a011701f03102ae4b5e2d90a671e30c0d2e20b8b3998ae93950d612d70e352a50d27327cd902f10c7c2cb0e551448aae2c9c1311a90a912df4b7c0280bc53510bc62abcb2e2a48a9333845d32f1cd28 else 0x1dec2a81df42e6378c05b01a010c0a441f414f09fe279023507a01e71f8420a27a82b4210404f0c941902bd81b50e44ab50da49f12dbc2f328842be1bf809d03e4dcc29acca832a453227b0c54371ca1528c0b203434a691fc4008025070d1c404780d5c6ba11f44761d1c47514e0821)) else (if page < 15 then (if page < 14 then 0x32c494d0a28ab42da085c23b86f92ac8ef2084c5a808485a5221887f222897a2434446217444f083020b11241a406c4215054c1cb074c1ec16981d5169c211074820838d092006f09b01d688373c70675267c1ba1e7c671288c99728909c922ec16b27309bd08b047f1c6460f253077a else 0x6c85eb070817810f443b1aa815b2fe426308581a539209351a18327099026008d097106e4450075040b084064009541b010141ae099c26610fc4011d3c26821ac25b06fc1610ffc47a3880921100096f0b7818233b83c01678b212dd8b7410e81b60704c5e2f742c42fd03fd332c160) else (if page < 16 then 0x2ec88a12acc2f0328c6d921cc48a09a86d306e01e611b48bc06a8b5906ec63d06389000ff04261114dc908bc489128069e05dc168057820f0f0c88b0f085ae12482c80ff81ad18f8b7a2d60b2217a83fb2208760220488409a45af0710956100c1e30b183be215844a16b426106d069b else (if page < 17 then 0x9c86431188434243024315808ea1250483101846f1d706f532ac2a1126c4a40a1045d1220214075c80208fc5a9114886307bcb350fe840810944470efc44e112c458114c3c5243875b168445b115c45c11684861158232121427408f4454228c487121045916a8b31229474522a48a2 else 0x3f7048d0ba84a312304a11110bd52f60bf32dc8d1a2f705d11274cba0b1caf52f48b960a5c49f102464106f41c008d827b12881c3)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3f244393f248da1f340862160fc91c6c7c508282093f245783f24fc93f24000328463609eca7d09a84341d687c62c4058b15f020c317446507308722ea443017a45ea0b8c61606b8435144820d24d85932718a7e14702720fc4d4f16840840ee00cd0eec0682e9cbe52ea047b18b416f else 0x3f24fc93f24fc93f24fc93f246d83f24fc90fdcfc93f24fc93f24fc93f24fc93f24fc93f24fc93f24bce3f24fc91650fc922445761b24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc90eccb0823cc27009945793f248923f24fc93f24fc90af4fc93f24fc9) else (if page < 3 then 0x3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc90e18fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f2416d3f243473f24fc93f24fc93f24fc9 else 0x3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc9)) else (if page < 6 then (if page < 5 then 0x3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc9 else 0x3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc9) else (if page < 7 then 0x3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f2443c3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc9 else (if page < 8 then 0x3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc9 else 0x3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc9)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc9 else 0x3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc9110cfc90aecfc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc9) else (if page < 12 then 0x3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc9 else 0x3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc9)) else (if page < 15 then (if page < 14 then 0x3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc9 else 0x3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f2443b3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc9) else (if page < 16 then 0x3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc9 else (if page < 17 then 0x3f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc9 else 0xfc93f24fc93f24fc91100fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc93f24fc9)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x1f408203d016fd01e80ec03bf408203d01dc101e80ec03bec07a03b019fa03b019806fd01d80cc057e4082039014c101c80a4033e4072037014f20370148066080e406e029ee037019805fb80e406e033e2031014804788104062029e203101780a65e11f978447580ec05e02b948447881a4062029d2039014809790148094013880a404a009e4062029012e9014809c04bc80a404e025c4052027012e701b80a404fb80a404e007ce02f014809ef014809c00fb80bc052027a503280b404b4a06501480969405a029012c7c223f00d805c01f6c07601f00df601f00d802ed80ec03a01bb601f00e806fb00f8074037f00e806c0175c06e01f00bee01f00b801f700f806402f4409e011007cf017807c01f3c05e00f003cf00f803c00f3c05e00f005cf00f803c0173c05e011007de011007801e6807402200d9a011006802e480a4032009920290088026900c804401324052009003c9008802400f48044012007,0xb0d0adf0ab10a830a550a2709fa09cd099f09710943091608e808ba088c085e0830080207ec07d607a8079207640736070906dc06af06810654062705f905cc059e05710544051504e604b704a104750447041a03ec03be039103650337030a02dd02af02810253022501f701c9019b016e0140011200e400b60089005b002d0000) else (0x1f40e206d016fd03881b409bc40da06b026fd03881b40d7c40d2049014f903881a4053c40d2067014d8429b610a4d8428361097d842536108fd84223840ba059028ff02f815c03ffc0be057027ff02f816c03ffc0be05b027ff030817c03ffc0c205f02bff030817c0b7740b604d00ee102e816c03bf40c205d02de102e816c09be40b204900cf90308164033840b204900cf90308164093e40b2057024f903081640afc40c2051008f10288124023c40c2051024f10288134023c40c2051026f10288134093c40a204f008f1030814409fc40a204f024f1028813c09b4f097d3c23f4f088df028813c01f4d088f1036814409bb409a04b006eb026812c0176c09e04d025d2428364092047022e7027812408f4109dd0426f41097d042534108fd042230204101e80e6080fc06e02f8203f01d80be080fc076037,0x9d109a309750947091908eb08bd088f08790863084d08370821080b07f507c70799076b073d070f06e106b306850657062905fb05cd059f05710543051504e704b9048b045d042f040103d303a503770349031b02ed02d702c102ab027d02670239020b01dd01af0199016b013d0127011100fb00e500cf00b9008a005c002e0000)) else (if page < 3 then (0x2fe179bf85c6fe161bf853efe14dbf8526fe141bf84defe12fbf847efe111be85c6fa141fa0750368176040fa07502efd03d81d407bf40f607502efd03d81d40dbfc0f605b01dff03d81ac077fc0fa07b01dff03e81ec0b7fc0fa07b035de42e3790b0de428379097f903b81d40b30207903b81d7f81dc0ae037fe07703380dff81dc0ce057f207703380dff81e40ee037fe07903b819ee2161b8853ee214db88526e2141b884eee212fb884a6e211fb88446e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c2040e2051018f10368144063c40da069028f103781b40630207103781b6040fe071037f1037813c05fc40de067017ff03881bc0cfc40de06b017ff03881bc0d70207d03881b7881b409a02d,0xa420a2c0a160a0009ea09d409be09a80992097c09660950093a092408f608c70899086b083d080f07e107b3078507570741072b071506ff06d106a206740646061805ea05bc058e05780562054c05360520050a04f404de04c804b2044e03ea0386032202be025a022b01fd01cf01a101720143011500e700b9008b005d002e0000) else (0x5f82ec15e09fbf05d82dc13f7e0bb05b82bf0417e0af04fe082fc16e09fc105f82dc15f820bf05d827f0417e0bb057e082fc1760b7fd06082f415b820bd05682770417e0bd05dfd82ec1660abbb05982ac137f60bf05d82cfe41820b904cfc82e416e0a9f906082e416f820bf05c82dfdc17e0b7059df82dc166097bf05c82dc1677e0bb05b82cf0417e0b1057f682f415a0a5ed05882b414b620ad0528236f41620ad052f682b41560a5ad055829411b7a0ad0558296c415a0ab052f582ec15e0abbb05782ac117d60af05682aebc15a0ab045f482c41520a5b10548294113720b10548296a414e0a5044d882a414e0a5bf05d827c137b609f04d822e7c13a09b045d8824411a089cd056827411b9a0ad0488236b413a091046e682b411a08bcd04882341175a091046822f24132091044e4824411208799048822410f020710308106040f2071020c081e40e20618103e81c40830207d0388186040fe071020c081fc0e20618103f81e40e30207f03e81c6fe17d,0xba70b780b490b1a0aeb0abc0a8d0a5e0a2f0a0009d109a209730944091508e608b708880859082a07fb07cc079d076e073f071006e106b206830654062505f605c705980569053a050b04dc04ad047e044f042003f103c2039303640335030602d702a80279024a021b01ec01bd018e015f0130010100d200a30074004500160000))) else (if page < 6 then (if page < 5 then (0x4c8066440231a00d89004c041f20e1060c041fa0f505ec041fa0f506ec041fa0f5076c041fe0fd07dff83ec1b60bbff07d83ac1b70107c83d41b30107f83e41effe0f706b82dffc1ee0e705bff83dc1ce0d7fd07683ac19bd20e706482a7e41d20e7054f083641a20a1e106e83641a30107e83841bbfa0dd0668277f41c20dd04ef0837419a09dfd070837419bba0db0668277f41ba0db066fe83841ba0db8083e41c20d9f90708364193f20d906b8327841b20d7064f08344192091e10688334123a20cd0648247841a20cd064f0834419e091d10678324123c20d106783274419e0cd048f0834419e0cdd10678334193c20dd06883374419e0cd065f5833c19608beb06d833c197b60cd065822f3c19a0cb045f5833c19a0cbdb0678334197c20d90688327a41a20c9044e4831c18a089d1067832418fce0cf063821f5c19e0c7043f3835c19e0c7e7067832418fae0cf064831f4419a0c9062c041820bf058c041820bf05edf82dc15e09f,0xb630b4e0b390b240b0f0adf0aaf0a7f0a4f0a1f09f009c1099109610932090308d408a508760847081807e907b9078a075b072c06fd06ce069f06700640061105e205b305840555052604f704c80499046a043b040c03dd03ae037f0350032102f202c3029402650236020701d801a9017a014b011c00ed00be008f005f002f0000) else (0xac02a80b33815804e0166402b009002cae05600b8059fc09e03f007bf013c07c00f7c02780f001ee004f018003d3c05500f67027809c01ecc04f013003d9009e024007ae813c03a00f5b027806c01eae04f00b803dfc09003f0043f012007c0087002400c00109002a80433812004e008660240098010c804801200217409001d0042d812003600857024005c010ac04800b00213c09000f0043660b2d980cb4a0a4d2809202081fd03efd81efe40f3de06fed036f581afa40d3ce067e1030ef817f740bbb605bd902ceb815f440a39e04fcd026e5812f1c08f7e03fbd01edd80eee40736e037b1018d780beac05752029a7013cf807e7403b3601b,0x7dc07ba078b075c072d06fe06cf06a00671064f062005f105c2059305640535050604d704a804860457042803f903ca039b036c033d030e02f802e202cc02b602a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 7 then (0x1dc0be057ee05902bd902b811ef81640afd40ab640ab2808fd00e806ec80e40332c03600b9600f005d600f005c700b801e3803c00f7007801fc012007e2c703e046efd6069dfe07e01f80f9fc0f803f01e3f01f007c03c7f03800fc060fc07001f00c1f00e003c0183f80fc055fc03e0157800c0055fe06701f809df80ce03e013b8019c06002767015409dfc0cc03f0133f019807c0267003300c004cce0660138099fc0c803f0123f019007c0247003200c0048c802a81233819004e024660320098048fe05d01f8075c00ba03000eb3817404e01d6402e809003afe05b01f806dc00b603000dad80aa036ce05b013806d900b602400dae816c03a01b7f02b80fc02efc05701f005df00ae03c00bb8015c06001757015405d9c0ae02700bb3015c04c0176402b809002eba05700e805d6c0ae01b00bbf815807e0167c02b00f002c,0xa1109f009cf09ae098d0979096509520932091108f008cf08af088e086d084e08300818080007e807b9078a075b072c06fd06ce06ac068a06680639060a05db05b9058a055b052c04fd04ce049f0470044e041f03f003c1039203630334030502d602b402850256022701f801c9019a016b0149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x1d00d8068032418c0c4af051024411e084eb06582afec1d60abfb075832fbc1d60abfb07783af9c18e0a7f7073831fbc1ce0c7e9073831fbc1d20e7e50628297d41ca0a5ed0728297a41ca0a5eb073f583979c1cbb60cb04dfd836c197f60df06dee836c137ee0d704beb831c12fb20d704bfb83641afb60d7a5051ee828413b4209d046ee82741374209d04dec8264113b20a104cd082641137209904bcc825c1134209904bce82672c15608bcb04d822e6c11e08b9b046822f1c12e08797044821e9410b16087de06b025ed03580afd81b40d7bc0da06bde067013f7037819f781a40cfd40ca025f605b00ddb025806fd817c0b77c0b604bf605d02ddf02e816eb811c02f7c0ae017,0x849080007c407a20780075e073c071a06f806d606b406920670064e062c060a05e805d305be05a9058705650543052104ff04dd04bb04990484046f044d042b040903e703c503a30381035f033d031b030602e402c202a0027e025c023a0225021001ef01ce01ad018c016b014a0129010800e700c600a500840063004200210000) else (0x5d10d282b01515fc17403ae004801c40a204ff907082e014009904b0222020f507203841820b4d283901820b1057828bf81c00c004081c74a0e50660132d300700314803401600a0049007801e000f907b03a01b00b8e8471707281a80cd698aa81100388140052020008803b771ac67810201efd07603841a00cd0620232aa013c05e00fd2839413c01ecf051024411e084cf057828811e084afe0ae01751027c12208f042554027807c01f6c05a02b00dba01c0f3c14409f0478213fc1be09fa7033019006e02f016c0a004f00770837c19fc20df04fef833c13f00070837819a0c90506d035ad01380980427083041680a10426082d0142091042554017804401f55003e011007e9416c06a03300db841680a104f8212aa002800dc20d0067832818c08ee006703300e2051e105a0284122084c8048823409804801677034019e0ca063023ae00f004001fc0e206b0280134061de0e406782bc1457804001e40ec0680308124071a507282b7f01f008103881074a0c1020f203501980c8022005001a7007801c80d806802800c5a82bf8070031d40e6072028b4a035d605b026012e086a204502181096004001840b605802800836817409c04d822b660bb05be9416bd08e2e0ea07301fc0e206f,0xe7b0e490e240de80d920d480cfe0cc20c920c6d0c160bcc0b8d0b1a0b020ae00a8a0a580a2809ec09b0098b094f091d08ee08d6089a0878080707e507c307a107570742071306d7069b0669063705fa05be05990550051404d8048f044603d503990335031202d602b3025e020701d501a601900154012500ce0092006f00590000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x1bb8d8a0d602b6b106d01680a9bb8d8a0da02d6ec362e9c339832009197c19804cd3865fd3867306601334d19cf2f188416c036c460ba01d65e311e5e31082e80759c8c437e41680ae01a00bafd82d00698881680ae01a00bb1117e4168034bf45d3bf05d1b5056bb4c57fd203c3811bb41c0060dde0e00306b106b01580a9ac0d360ce02769d067013b2f832009188c16c036c400b401a5f805600b2b51554120010afc0900086c434d8152bf1556aa0218108006aa808a042002b641a503a6c834a0f4afe1a505602a2e816c0b4059d7f0640122bf833809dc80c8062f2033018be00c005882b81216982800c004000f807603001480834a0d006502b01500a20460210099e00c004001e40e206e02800f80600290105a80a0030015009e048020007c037018004300081680a104f82441090007a83901c20de06802d0140084ee05b82c015e0aa04776037019a0ca0620232aa00bc03e00fb803c010007103701b00a0029d28270131680ac022005001b380fe06102fd54027804401ff80fb0750374175fa0fa07a03b01b80bc,0xc710c3f0c0d0bdb0bc30b910b6c0b540b220b0a0ad80ab30a9b0a690a510a1209ed09ae097c0964094c0934091c090608d408af087d084b0826080107dc07b707920760073b071606fe06cc069a06770654062205f305ce05a905870565052904b6044503bb032e031902dd026c022301da01a80144012100e600b7008500490000) else (0x37817c09f04d025811dec0be05c02dc14c096e805c02c01520a60447083781b80d80680282000e106f03601a00a0dc05e028013a09a0467d02f01760b2055026a000fd07d03d01d80bcfe06002fc16c0ae04f5b02b81500a7043009bf817e0ba05b02b813df40be05e02ec1640aa8002f01700b00500103e01e00e907303901510107e03e01e00e00604041fc0fc07c03c0181f00b905b02d0150098fc07803b41d40e40566082fc1680b304fff03e01ee0e605b7c03801b20d604c6402a01300890437303581900c70437f03c01de0ce0577e03741b40cc04e7f03f01f60da05d7f03ec1d40da05d6082fc1680b3057f203501980c805a02b01500455903901a80cc0640115140e406a03301900453303901a80cc0640114940e406a03301900453903901a80cc0640117202d01580a8022005001aa00d004401c00c002800d7502a00d0038018ba8088014006878088014006bf83a80f406e03601ac09402abf83980ec06e034019c08c026b883980ec06e034019c08c0269783980ec06e034019c08c026bf83680f405e02e016c09401a8882700b803c010007403400cb882600b0038010006402c00888822809402a00d003801800bed474103976839f81cba181cba11c0c1d40e40350193a01c5c1d406ae8470307303900cc064ed60fe03f71637683900c9748b4e0a204f008803d74014409e011007ae916a4144022ba05a7051008ad415fc13801cb4c09c00e5a82bf8260031698130018e7c717,0x10f210a9106010170fce0f840f3b0ef20ea80e5f0e160dcd0d840d3a0cf10ca70c5d0c140bcb0b8f0b530b170adb0a9f0a630a2709eb09af0973091108c7087d083307e9079f074a06f506b80688065805f40590052c04c804640400039c0338031302ee02d6028a0258020c01e701b50169012a00f800c60094006f003d00180000)) else (if page < 12 then (0x4b80dc03e01800bc04c00ea701b80bc050027811801d7e04001fc0f407603700fa9c06e028013c0940460075380dc05e028013c09400e9d01e807c03c01d80a80353a03d00f807803b019006a3c05e01f008003e01a00747807c02000f806802c00e880140060020008803801110018008002200e00600223c05e01f008003e0160074780bc03e010007c034016bf02000fe076037017807d7e04001fc0f406e02f00fac008003081780b805001058010006102f01600a0020a601b00b805002681280194c02e014009a04a022003220050018008002200e0064400a003001000440180089b01d807c03801b809802d920b4051024411a089ff05b827c13a0960476f02dc14009f04d023b401600a0048823010f0005e02dc1600a00207b03781b00d7063025b781a00cf065031811ddc0de067832818c08eee06f034019e0ca0636502a813408e046022fa01b00d00648318189f40ee07603ac1940aade050027c1340960477f83e81ec0ee06f02fb401600a00488230111ec0be05c02dc1640a6fe06002fc1740ae04f7f030017e0ba05b02bbc01a20ce0660320121800bd05d02d015809cec06803341940c40467603701a00cd06503124806401a00b0050025e806c032418c0c40447602f01600ad0550232b013809004682280193203900e806c034019d8028012208e0460223b817c0af055029811ddc0b005782a814c08ec804c02401120860047803801a20cc0640243c01d20e60720320151e00e00688338190090e806c03401920c40447603701a00cd0620233401400910470230111a00b00488238118088e405a02b01500a50517502b81580ab04500abc01c00d10670330121ec0ee074039c18c0a6,0x1377132012c91272121b11c4116d111610bf106810110fba0f630f0c0eb50e5e0e070db00d590d020cab0c540bfd0bb40b6b0b220ad90a8f0a4609fd09b4096b092208d90890084707fe07b5076c072306da0691064805ff05b6056c052304da0491044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x10007e83e41d80bf05a02cc1600ad051028010807c0206783301920b405802b41440a104882381100840084001f20ec05f82f01680b305802b41440910420102aa02b815006e034012407c03801780a404c0118083fc1f00f007703801bc0c706002f816d3c09002800f8060027010007c034011003d2023c06802f01600a004901f008003e0079d04b815c07a03700f807803b01800bc017dc0ed06802c015e0ad052824410e02e00853819c07203701780a804f026812404400ee604001e40ec06e034019c0ae04901c009b841a00c905802b4144099048823c109d80e106683241680b005102441180849782000fe06e02f016c0a004f01f003a000fe06e030816c0a004f01f008001d0007f03701840ae05002780f804000e8003841bc0d005a028010804c02455409701b807c03b01800bc05200ee406802d01600a5050024411c084d006482d01600a2050024411c010ff07703901a00cf05f028811c04e8f02d80bc03e01d808003e00e003d540a701b80bc057027807c036017aa811e02f016c07c02000f806401dee0ee067832017c0ab04f82381177f037016c0a004f01f008003e00ebf03f8174080037016c07c01f00dc001c20dc06803341920a00460226f008003c81d80d006101b8067b81a00cf051028013e08e0426941f60db06382f816c09f04753019807102e013409402d008c001c20de06803241680a004255408f017807c01f00e80680237804001e40ec06802c010406f4803c81a00ae05002781240114c03601700a004d007802e000fd076037017e0bb059f703a81bc0da067823810f0007f83b81c80b7051027e000ff07703901760a204ffa82d81680b305281d404bc20b705a027c13408e0427f83f417c0bb05502741350007c83d01d00bf05b82cf901680b10578294122084f907083781a00c105a0213f419a0c1050027413408cf6077039c18c0b10548297fc19e0b704f826811c087e8067832418809104381221c04e017007801e00a0034a00d003801800a404c008bc02000f207603401600717804001e40ec07403400e2800c004000f80700300105601b007803001640ac018ba01f00f0075039019006940060020007c03c0180082800c004000f00700300105f010007d03d01b00b803ca0030007c03c01c00c00412e03700f806002f015009bb01c20cd062027412204c,0x1ab91a07196318be18241799170f168415f9156f14e4145a13dd136012e2126511e811771104109410240fb40f430ed00e5d0ded0d7c0d0b0c9a0c360bd30b6f0b0b0aa70a4109dd0979092208cb0875081e07c70771071b06c5066e061805c2056c051604c0046a041303bc0365030e02b70260020901b2015b010400ad00560000))) else (if page < 15 then (if page < 14 then (0x6941c20c1057827fc01c80e106782dc15a09f04e824411c06ed283b81c80d006782c015e0a804c024411c02e0130043901be0dc068033c15e0ad055829412208c044ff03b81800b605802bc14c09e0476ee36281fc0be04fddc6c503f81840bfd00e2e6c50bf02000fe06e02f00f806fd00e406c032418c088d986941f00f50726cc34a12e07201b807c03001780a401d7007e03e01e00e404001c40dc05001800a74a12e07202e80dc03e01800bc05200eb803d41e00e406402000ea0710370140060029e041a507002400e2051fc07003380f8071028e9d07003380e2051f006002b811e071e8470307201fc0e206f0326942800c0057020007c03001700a4041d08e060e403881bc0c804fb4c14006002000fa03e01800a4041d00e2e5540a704b80dc05002780f806002f014803b4a12e07203380dc04e01f00c005e02900774109783c018009f04802000e206e02780f80600290107f03c019c0c004001c40dc03e01780a404001f0076b10d285f823c0fe06702000dc03e01e80d804001f0076230bf05c029c0f0077038415a09104001fc0ee071037017809e03e01800a401dac434a0e404802000fe06e01f00c005e029010007c02000eb4c0c004802000dc03e01800bc052025010003b0010006e01f00dc06002f014808001dac42c014e04001b80c2054028013c04000ee0617007a83c01c808003a81c40dc05001800a777155034a0ce060027810006e01f00c005e029010003b8185c01e00e404001f40e206e02800c0053d08e0655409703900dc06401f00c005e0290075a62aa06cc1800ac04001b807c03001780b00520200075540d984b815806e01f00c005e02c014803b4a0ff07e83e41dc0e406f02fba01c5c0d4066d6214104001fc0dc05401f008003e00ee8210107081f00f1ac42fc09e04001fc0ec06e02780fb4a10006f034019c09103e018009db20d283f41f3fc0ce03881bc05fd041ea07c03c01d75885f823c08003f81b80a803e010007c01dfc0f504081d40e2041e2e0fe03901c40de02f8003e41c20de06802d0140084d281ce000fd07083781a00b405002134a0fc05602a00f96980ab100388124060029010004401dd041f807ce820f803c7422e8869425c0e405401c407c03701800bc01da50a0030016c0a804001f407c0300105d10d282d815004101cf42381869410807103780bc05be00ef072038419e0cb05b82d015a0a204f824411c0840374001fa0f907203701780b405802941440a004e82100f8040,0x1c5f1c221b981ae61a4f19df19a0196118e11898185b17dd175216d4163c15f015a71568152c14d3145513fc138912e2125711a310ff104b0f490e880dee0d710ce40c4a0b960b090a6f09bb092e08ca0898081807d9076606f506c50689064a05bd0574052804c404ae044a040d03f50391036c034702ad022f01e3017d00bf0000) else (0x155034a08003f81f40dc05e02a013c07c03b010007c01db305600e806c02cddc6c508f03e81c20db06683280be03e010007c01d5501e008003701a00a003e01800bc0400110076ee0d281fc0be01fd360fc03f81f00be01fd282e80b405601d00d8067bb8d8a5a6037017807c02f014809404001f008803b4a0e4070833c182091d2839019e0c1057018003e00fd986941f80f807202d815c08003f81f00dc05e01f00c005200ed986941f80e405d02b810007f037017807c030014808003e00ed283f41c20de0680307e01900a803881a6e00f0066032015008003e81b80a0030d282d815c02e00f807002fa507003380c001f007e702e807401f007e9429c0ce066032017406e02f00e801dd041ea08103f81d40e3a505b02000fe07903701780b405602a00f804001f0077690d285001fc0c005b82000fc03e01800a4041fc0f007203841bc0cf04081f80dc04101f00c005e029010003bf81e00ef072037819e0c003f81800be02000fe9425c0e403701680ac03e01800bc05200ed282b80b40560176942800c005702a010003e018008003e00ffe07803901bc0cf06002b80fe06e030017806002000f803bc01c80cf06002b812007f037017806002000fe942820ae04001fc0dc05e01f00c004001f00756a057024003e00faa80ae048007c01fa507f03380be01ffe07803901c20ce06002e81600a804882380fe06e02f014006002000fe9419c0ba03e01ec0f004e01ed6a067024003e00fce04801c40aa051d2833815802c00f803f5885c410007f037015007c02000f803a3e0c0040014007c03001480940400110077f03c01c80ce06002400dc05e02800f8078030010007f0010007f03e81b80bc03e01d80c00410007e83e81d80e106682f38186941fa0fa07783981c80dc05e019b7703c019c09002f00f806002000ff801c3771b1434a08003c81840a004f018008002388834a11002800c00400110074001fe0fd07703901bc0be0515e02c008003f01e40e406102f81500a004e02480e005202000f74038b869425c0e405d013c07c03001780a74a0fc07d83b81d80e407003781a20cf06682f816c0a104f8233b81c80be05802bc1520a50474001fe0e406f033c17c0a20476ee36281840be01fddc6c52d3047809e03e010007c01dbb8d8a5a608f017807c02000f803bfc1f40ee06f037019e0cd05f02dc135a5072038419e0b00500246d306941c80ba037014009203e01780a403a011d283901820b1048f4038b955029c12e03701780a004f01f00bc04001fd283d41c80e106f03401820a0aa811f03700f805e029012808002200e,0x1d991ce51ca81c011b671b281adc1a8519de1994193018641798174e17121694163d15f315b7153914ed143b13a112d6123f11b4117710ec102e0f970eff0ec00e810e440d5f0cfb0cbc0c800c360bb60b2b0a7a09fd09a6092608b3089e081107ab0747067b05ee052204bf045b041c03a9033602b9026201c8018b00e400800000)) else (if page < 16 then (0xf0067830011fac40b405602a7403901b00d10678324111a702e014c0a203c01dc0e406f034419e08e04001e40d805001800b4023a506f033c17c0a004fdf810007f03c01c80dc06902f01740b203e01b6702400e2061028da60b002000c205e0280134092020d601a5067007c01fa502a80e806da50bf82000c205e02800f804001f0076b104001fc0dc06102a014009e03e010003bc01980ae03f81b80c205e02800f806002e0106ee36281680ade00cc05702000fe06e02800f806002e010007c01da507203401820910476b109782000fe06e02a00f804001f00778039019c0b005002440c20510175380e406e02f01680a805002780880360170076941c00ac0540183f81e00e5070833c18009104001fc060029010007efc08003f81f40dc05b01f007ed306cc2800c0056020007c03001600a4041b20d282e8167d00e2e1a50a704b80dc05002780f806002f0077803901c00ce057028012208e04001fc0c003e0107803901c00ce05702400fe0600107802b8120031f007202b815008003f81b80a004f01800b80400110077802000dc05001f00c005e029010004401d71037014007c03001780a404a020008803bc01c80e106f0340182080037014007c03001780a401de00e406702b813c09004001fc06002000f6b00780338120051f006002b813c09004001b807c030010007ae00f007203801a20cf04001fc0c0030014ff03c01c80e006002400fe0600278083c01c80e106702bc13c07f0100078023d00d8a0fe078039019c0c0057013c05e02000feee0d986941f80f807202b815008003f81b806002f010007c01d900ae04801c40a202eee07203781a00cf052823bb81c80e1067829412208ed284001fa0f907603841bc0dc06882f014008cc440f005700c4059bb83661a5072033815c06e01f00c005202000fc001f20e1067028013a0900388147661a50bf02000fe07d03c81b80bc03e8003f41c20ce0500264120071028e70320120071028e702b803e00fe0617008083c01c80e104001fc0f807b03b81b8060029fe07803381800ae05682a014009103f81b804001f00778039019c07f037ff03c01c80ce06002e812007f037014006002000ff03078039019c0c005d02a012007f03e81b80bc03e018008001de00e4070837818209e03f81b80c004e01f00c005e02000f00474a14007083781a00c0050027810003e01800a404001ed6207f02f815009f40078038018008003701800a003e01800a40417007803901c00d104882000fe06e03000c00539c0cc026007c01fbb834a08003f81b80c805e02a014009e03e010007c01df80ae05401f00e2031,0x1de81db91d871d311c491bff1b671b2b1ab81a791a4919cb193e18a7187517d117871707169715ff15c2151e14ba142d13fd136312bf124f1220116f10e5105a0fa90f1f0ee00e560dcb0d4e0cd10c370b690b200aca0a7409dc099d09030892081407a307670738068405d3059704f30425035a02a8026901d1013900fd00490000) else (if page < 17 then (0x34a09e02780bc01fa50bf03381820bf057027c10007f037019005d69822009002800c005e02d0106b103f817c0a801fddc1a50bf030417e0af04001fc0dc064cbe1a50a703841a209103f81b80a800ed282b805c02c0146230d285f81820bf04f82000fe06e032017b2f96982c00d104882000c205e02a0140041a7414a09104782000fe06e03081500a003e0106ee362969829011e03401840ba050026812407c03b01b808003fac0b4c1a5072030417e09104001fc0dc06403081780a002e0107410bf03d410007f03a81b80d205e02e80fb4a17e04001fc0ea06e032017807c03b01bdf82d01660af04fe9412007f030817c021a50b003f81a20cf04001f80ea06403081780a0020fe07802f8041e00e503f81840a0030014808003e010d983c01800ac03f81b80c205001480835885c410007f03701840a003e01074038b85c025c0f004001b80a003001780a401dc5c1fc0f006882c015a0a0048823810007e03701840bc04f014808001dbb8d8a5a603081740b2049e80717362955029c06e03681780a004f0077170b803f81e00d104882000fc06e02800c0053bb8d8a160078033812008003701840a004f01800a4041d00e2e071037813f771b142e208003701840bc050027808001d580ab050824011ba50bf830015c08003700f806002f014808003fac4c461a50bf05801c80d0067833415a08c04001fc0dc064030815007c02000ff0331186942fc0e404001fc0f607703701900b603e00feb12d306941c80d006783341800ae04f023010007f037018407c03001780a4041d04b4c1a50a0030013c08001f00c005202000f6220d2830015c09e04001fc0dc06101f00c0052020cbe0f0072034419e0ae03f81840a003e01800a40418881e00e4066032015c09e03f81840a003e01480834e16981e00cc06402000dc06102f01400600290106b10d2858013c08003f81840a004d024808003de00e405701fc0de064e846b10bf03bc1c80de068033c19a0c904702000fe06e03201780a803ed62161078039015c07f030814007c030014e2207802b812008003f814007c0290107803901800ae04801fc0c205001f00a40418881e00c0057024010007f01f00a40417f078030010006e02800f8052020d601a50b8833813c08003f81b80c205001f00835803c019c0c004f01fc0dc06102e81640a003e0148082fc0f004001fc0f006e02f01740b205002780f806c0300076b00d2853823c0ce04f02000fe06e030814007c020d282d813c04f01b003fa11ac42fc14e07202000fe06e03681900bc054028013c01dac01e00ce04802000dc06102f00c0052020e8470335883b81c80df068033c19a08e03f81ec0c805602a6b10bf058010007f03701840a003e01069c0d285f82c00ec072034419e0bc04602000fe07803701840bc05001f0082c20f006002000dc05001f00a404197c2e00f0072034419e08003f81b80a0030014f603901b80d10678334119ac4b4c07903081740b2054be02000fe07d03601840b603cd6207f030817c0a9d08e066b107783901bc0d0067832411c07f03d81900ac054,0x231e22e1224921e321a4212420a420671fda1f4d1eb31de51d171c8a1bff1bc31b791ad41aa51a2819aa1937189d17b5175c16cf16351581154214b5147913e112df122b1129108f0fe80f410e9a0df30d590d100c280b9b0b1b0a910a1109a009060852079306ec06a205e1055404930413031e02ad021301bd0164010000c10000) else (0x7693a01b143641a50b805802500fe078039019e0cb064831810007e03881b40d0061028013407003001480836416008803f81e00ee07203801a20cf065832418009003f01a409a020d8a14809403f81e00ee068833c19a09f03f017c07003701800a4023fc0f507803901c00d106783001740b603f81d4041fc0f507803901980c005b02000fe0750280130041bb41fc0f007203801a20cf06001fc0c0020fe07800a0041a507203841a00cf06682fc13e091d283901a00cf066832413e091d283901a00cf066832415e091d283841a00cf066832417e09f0477203781a00cf05782974a0e406802bc140091ddc6c509783a819e0cd06581b80d806b02f80abc01c80ce06082fc15e09003f81900a2020d283901c20d006082fc13fe00e407083781820ae04f01fc0dc04e01f00c004001e008e8033c19a0c9050027c13a08e045ff03c01d40e6070833c17e0b304f8247c0180091047f030d285f81dc0e4068033c19a0c9048023810007f03d81dc0dc06401f00434a0fe072030417e0b005782440fc06e03000834a0fe072033816009104701f80dc06001f008003fa5070030417e07c03c018005dac429e08003f81b80a803e010007c01d978aa81a505d02d810007f03a81b80c805e01f008003e00ed601a506703301900ba05b02000fe07503701900bc03e0077f03c01c20c105f82b812208103f81900c000ffe07803841820af04882040fe06e0106ee2d3069423c07f01f008003e00e,0x10d30f760e900db50d110c6d0be00bb10b400adc0a780a0709be097408da085007f9073b06cb064e061f052a049203ed038903090248018700f000730000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1118 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4060 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x2000000000100000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004002000000000000100010000000000000100000000004001001000008a40000000000000000140022102000120000101020100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4061 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4061 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4061 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4061 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4061 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4061 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4061 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4061 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4061 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4061 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4061 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4061 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4061 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4061 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4061 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4061 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4061 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 30, refAt (1088+i.val)<4061 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1118) : refAt i<4061 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_9 : i<576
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4061, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1118) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4061, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1118
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3570462c0d64118b02c903534230e109608c383e48230e115e08c3842e8230e053208c383928230e09a608c382018230e0f2a08c383db8230e0f9608c382ad8230e030e08c382438230e059208c3840a8230e096208c382598230e08ca08c3842b8230e0d7e035c8425c134c109702c50425c0b0c109708af0425c00e41097085d0425c0a64109707250425c100c1097040f0425c130c109704e50425c13bc109706990425c07e4109708630425c1264109704730425c0b24109700610425c12cc109703770425c12ec109704f90425c144c109705010425c147c109707b70425c1454109703530425c0d1c109707550425c1484109708490425c03b41097044f0425c0d74109507b7839281ede115e07b7824c81ede00c207b7823981ede10ba07b7814c81ede0f2a07b7841181ede101a07b7841b81ede0f6e0342841bc22bc106f085d041bc0a64106f0487041bc204410290099815180266115e0099842e802660532009983928026601320837845c820de117e08378064820de099e083783e4820de030e0837841b8230e09d20828845cc22bc1173085d045cc0a6411730725045cc134c11730403045cc103c117304c3045cc1394117304ef045cc0b14117303c7045cc0b0c11730373045cc1a6411730515045cc0d34117302e1045cc0d4c117302f7045cc1484117304bb045cc113c1173035d045cc119411730713045cc0d6c117304f3045cc13a4117304dd045cc13641173050b045cc1354117304b9045cc10d411730467045cc00d40e1d00c9826980326058a00c9816180326115e00c9801c8032610ba00c9814c803260e4a00c981e38032606e600c9820180326081e00c982708032609b600c98286803260d3200c9828e80326117200c980f88032603ea00c982a480326059200c9825880326096600c981bb80326117e00c981ae80326099e00c98227803260db600c980c380326118200c9835f80326091a00c9803180326097a00c981688032605a600c984308032609aa00c98432803260a1600c980bd8032609b200c982f0803260bbe00c9826e8032602ca00c98274803260d4600c9827980326018200c980648230e06b608c383fe8230e01a204128460c100c1183040f0460c130c118302c50460c0f1c118302c30460c0dcc1183017d0460c215c1183035b0460c13cc118304e90460c139c118304ed0460c1374118308650460c1364118300d90287422fe115e08bf842e822fe053208bf8392822fe09a608bf8162822fe078e08bf8161822fe06e608bf8207822fe080608bf8232822fe06b608bf8279822fe09d208bf826e822fe09b208bf8285822fe0a1e08bf826a822fe097208bf825e822fe086a08bf8233822fe006a0880845cc134c117302c5045cc0b0c117308af045cc00e41173085d045cc0a6411730725045cc1a641173051d045cc126411730473045cc0184117308b9045fc0d74117f06db045fc208c117f080d045fc22f4117f04cf045fc2044117f035b0279422f60e4a08bd8457822f6093208bd8030822f610ba08bd8269822f6080608bd8207822f6098608bd8162822f6078e08bd8161822f606e608bd8274822f609ba08bd826c822f60a1608bd8287822f609aa08bd825c822f6097a08bd845d822f6086a08bd80448119a11770499045dc0a6411770611045dc128411770069045dc139c117701fb0276422e6058a08b981e3822e6058608b981b9822e6081e08b98201822e608ca08b981ad822e609e608b98274822e609ba08b9826c822e60a1608b98287822e609aa08b9825c822e6097a08b9821a822e60e620880804cc0a8c013304d3004cc0b14013302c3004cc22bc01330039004cc217401330299004cc1c9401330403004cc103c013304c3004cc1394013304ef004cc0f1c01330373004cc1a6401330099045cc07e4117301f3045cc156c117307c9045cc0b24117304b3045cc0ddc117304bb045cc13e411730513045cc22e411770515045dc0b8411770317045dc14841177069d045dc113c1177035d045dc11941177035b045dc13cc117704e9045dc1374117704d9045dc142c117704d5045dc12e411770437045dc119c1177005b0373422e609a608b98201822e6081e08b98261822e609ca08b98277822e610ba08b9804c822e60ab608b98164822e6096608b981bb822e6097608b9827c822e6096208b980fc822e60f9208b98151822e6115e08b9814c822e60e4a08b9845b822e609d208b98414822e6030e08b983ac822e6089e04d0845bc0a8c116f08af045bc2174116f0299045bc13cc116f0837045bc0d6c116f04cf02324026605460099826980266058a0099816180266115e0099801c8026610ba0099814c802660e4a0099820180266081e009982618026609ca0099827780266078e009981b9802660d320099824c8026608e60099803080266013208b7845b822e60a2a08b981a6822e605c208b9818b822e60a4208b9825d822e6089e08b9827c822e606ba08b98289822e608ca08b9834e822e606b608b983e2822e609e608b9821b822e609d208b9825c822e609ba08b9826a822e609b2050a83aac12640eab0755045cc1844117300690191422de0e4a08b78457822de093208b78030822de08e608b78151822de09a608b78162822de058608b7801c822de10ba08b7814c822de104e08b78417822de0f7208b7809881e2201330725004cc22bc01330499004cc018401330473004cc134c013302c5004cc0e8c013303c7004cc113401330443004cc0a8c013302c3004cc00e40133085d004cc0a6401330403004cc103c013304c3004cc1394013304ef004cc1a6401330421004cc218c01330201004cc07fc013302c9004cc12c4013304b3004cc0ddc013304bb004cc13e401330513004cc14040133051f004cc22d401330515004cc0b8401330353004cc0c8c01330521004cc01a401330611004cc03b401330099045bc0224116f008d045bc04c4116f085f045bc22dc11730595045cc0cfc11730213045cc1714117308b9045dc22ec0235) (ReplayFast.packedGroup 3 0x611040ac0d6c102b014d040ac0224102b0131040ac13cc102b04f7040ac13a4102b00f7040ac1374102b011b040ac1364102b00fd040ac142c102b06a3040ac1354102b013d040ac1854102b04bd040ac032c102b0009040ac11bc102b000f02eb402660546009984578026610ba0099814c802660e4a009982698026601320815842582056117208158064820560f2a081583e5820560f92081580c382056090e081583df82056102a083783cd820de1056083783f5820da109708af0425c2174109702990425c1c94109704d30425c100c1097084b0461c1f24118708c30462c0b84118b03530462c0c5c118b03470462c0434118b00130462c1f14118b04730462c063c118b018b0462c156c118b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d3040ac0b14102b02c3040ac22bc102b0039040ac100c102b040f040ac130c102b04e5040ac13bc102b0377040ac12ec102b04f9040ac144c102b0725040ac1264102b069f040ac0184102b085d040ac0a64102b0699040ac1474102b03c7040ac0dcc102b0105040ac0424102b06db040ac10cc102b06b1040ac0d74102b0069040ac1194102b) (ReplayFast.packedGroup 0 0x102b))))
def a0 : List (Nat × Nat) := [(76,0x3f81e00e40700344120020), (100,0x1fc0f0072038015e09e04801fc0a0020), (938,0x1da434a14007f030010007e01f00c0052020), (987,0x1fc0f0072038019c0c004801fc0a0020), (1034,0x1fc0f507803901900c005b02400fe075037814009a020), (1061,0xfe07803901c00ce04f82400a0020), (1115,0x197c1fc0f007203801a20cf05701fc060020), (1116,0x7f03c01c009e04801f80a0020), (1117,0x1978c425a60a0030017e0af04000c0052020), (1118,0xcbc0fe078030015e09e04802000a0020), (1119,0x37703f81e009e04801fc0a0020), (1120,0x34a17105d02d813c08003f81d40dc064030814007c020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7250009c100c0027040f0009c130c002704e50009c13bc002706990009c14dc002706190009c1f24002704410009c14540027034d0009c0b84002703170009c0d1c002705210009c12ec002700130086c04340cf3044f033cc13e40cf3035d033cc144c0cf30465033cc0d6c0cf304f3033cc13a40cf30721033cc016c0cf300a703e7411060f920441826981106058a0441816181106115e0441801c8110610ba0441814c811060e4a0441820181106081e044182618110609ca0441827781106078e044181b9811060882067980c4819e60932067980f9819e60ab606798164819e6096206798259819e60eb2067981bb819e6089e0679825d819e606ba0679827c819e608ca06798289819e606b606798265819e609e606798274819e609ba0679826f819e609b20679838d819e60a160679802d819e609aa0679825c819e6097a067982428119a088307950220c1f24088304d30220c0b14088302c30220c22bc088300390220c2174088302990220c1c94088304030220c20a4088304e90220c13cc0883035b0220c1324088304650220c0d7408830441033cc07cc0cf301f7033cc156c0cf304eb033cc13140cf302c9033cc12c40cf304b3033cc0ddc0cf306bf033cc1e2c0cf3017d043241106115e0441842e811060532044184148110609d2044182798110606b6044182328110606ba04418227811060f92044182228110609a604418162811060746044182018110608620441816181106007204418392811060d320441828e81106093a044183678110600e60441809881106023a0441835d8110601ee04418079811060d5a04418263811060a2e04418220819e607be0679827a819e60846051a830cc0a8c0c3304d3030cc0b140c3302c3030cc22bc0c330039030cc21740c330299030cc1c940c330403030cc103c0c3304c3030cc13940c3304ef030cc1a640c3306ff030cc218c0c330201030cc07fc0c330499030cc0b240c330061030cc12c40c3304b3030cc0ddc0c33069f030cc12ec0c330319030cc13e40c330131030cc144c0c330619033cc14540cf30347033cc14840cf30849033cc12740cf306e5033cc12340cf30357033cc08dc0cf306a7033cc0cfc0cf300fd01ac4186609a606198162818660586061984578186600720619820181866081e061982618186609ca061982778186606ee0619825d8186609f206198289818660e4a0619824c818660d3e061980308186605460619842e818660532061983ca81866093a0619837281866023a0619824681866046e06198079818661166061982118186601fa0619835181ac20a6f0099029bc11140a6f02a3029bc134c0a6f02c5029bc0b0c0a6f08af029bc00e40a6f085d029bc0a640a6f0725029bc100c0a6f040f029bc130c0a6f04e5029bc13bc0a6f03c7029bc0dcc0a6f0699029bc08b40a6f0231029bc20540a6f07c9029bc14dc0c330515030cc0d340c3302e1030cc0c5c0c330337030cc14840c3304bb030cc03dc0c33044f030cc13e40c33035d030cc144c0c330465030cc1a740c33035b030cc13cc0c3304e9030cc13740c3304d9030cc142c0c3304d5030cc12e40c330437030cc1a440c330779030cc016c0c330753030cc1b9c0c3301f3024c414de05460537804c814de045a05378118814de102a05378269814de058a05378161814de115e0537801c814de05120537842e814de053205378392814de080605378207814de098605378272814de078e053781b9814de0d3205378417814de0c32053780c1814de0312053780c2814de0932053780f9814de03ee053782ad814de059205378258814de0966053783ac814de06ee05378306814de089e053781ae814de08ca053781ad814de09e60537827b814de09d205378276814de01ee0537826e814de09be0537826c814de007a05378285814de09aa0537825c814de097a05378384814de0cf205378035814da0c3304d3030cc0b140c3302c3030cc22bc0c330039030cc0a8c0c330099030cc08b40c330231030cc20540c33082f030cc1f240c3302a1030cc0a140c33085d030cc0a640c330725030cc0f1c0c330373030cc100c0c33040f030cc13840c3304db030cc14340c3304d7030cc1a640c33051d030cc20a40c3304e9030cc13cc0c33080b030cc13d40c3304c7030cc0d6c0c330127030cc04b40c330131030cc04ac0c3300f7030cc11940c33035d030cc01cc0c3301f3030cc07dc0c33055b030cc13ac0c3304c5030cc0b240c3304b3030cc0ddc0c330533030cc12fc0c3302cf030cc1ae40c33003d030cc180c0c330369030cc01640c33042f030cc146c0c330365030cc0f7c0c330517030cc050c0a5905338392814ce01ee05338269814ce0586053381b9814ce0d2205338004814ce0bae05338006814ce001e05338008814ce00d60533830b814ce007a05338021814ce0a6606188008c0b14002303c70008c0b0c002303730008c103c002304030008c11bc002305390008c142c00230011041bc138c09b100738274801ce09e6007381ad801ce08ca007381ae801ce089e00738457801ce10ba0073814c801ce0e4a00738269801ce05860073824c801ce093a0073836c801ce0c1600738308801ce0d1a00738024801ce00d200738301801ce098a007380fe801ce09d60073803d801ce00e608378347820de058e06a6840ac134c102b02c5040ac0b0c102b08af040ac00e4102b085d040ac0a64102b0725040ac0dcc102b0699040ac100c102b06ff040ac218c102b0201040ac07fc102b0499040ac0b24102b0061040ac12c4102b04b3040ac1a7c102b0319040ac0224102b008d040ac04c4102b06e5040ac2054106f02e1041bc0cfc106f0337041bc0c8c106f0009041bc175c106f00f7041bc01a4106f0617041bc0034106f011b041bc010c106f0045041bc0e64082d081583928205609320815834f82056102a08b2818cc126406330289018cc0b14063303c7018cc0b0c06330373018cc184406330069018cc1a1c06330319041bc142c0941) (ReplayFast.packedGroup 4 0x40f01b8c138406e304db01b8c0f1c06e3037301b8c0dc40baf01f102ebc07d40baf054902ebc0b240baf04b102ebc12cc0baf06e502ebc0ddc0baf012702ebc04ac0baf017d02ebc14dc0baf04d902ebc13740baf04e902ebc13ac0baf04c502ebc13cc0baf04f502ebc131c0baf086502ebc0d6c0baf00f702ebc21e40baf02cb02ebc14440baf000902ebc175c0c7b04d5031ec00340c7b000f031ec12e40c7b042f031ec11bc0c7b0043031ec01ac0c2d05378392814de09a605378162814de078e05378161814de06e605378285814de0a1e0537826a814de09720537825e814de086a046681b8c134c06e3069901b8c147406e3072501b8c0b1406e302c301b8c22bc06e3003901b8c0a8c06e3001301b8c22fc06e3035d01b8c1b6c06e3009901b8c08c406e3028901b8c217406e3029901b8c0f1c06e3037301b8c100c06e3040f01b8c138406e304db01b8c143406e3049901b8c22f406e304f301b8c202c06e304c701b8c0d6c06e3012901b8c049c06e3013101b8c182c06e3061101b8c01bc06e3010d01b8c136406e3068701b8c137406e301fb01b8c13ac06e304a101b8c01e406e3051101b8c104c06e304b901b8c12f406e30435034840436058a010d81e3804360586010d81b9804360a16010d82878043609aa010d83498043608de010d843c804360972010d825e8043606e2063c8009c0264002702a30009c134c002702c50009c0b0c002708af0009c00e40027085d0009c0a640027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x72501b8c0b1406e302c301b8c22bc06e3003901b8c0a8c06e3001301b8c22fc06e3035d01b8c1b6c06e3009901b8c08c406e3022d01b8c217406e3029901b8c100c06e3) (ReplayFast.packedGroup 0 0x1b8c134c06e3069901b8c147406e3))))
def a1 : List (Nat × Nat) := [(8,0xd282b80a801c00c004401e00a), (9,0x3f81e00e4068827c120020), (57,0x6230a004b81fc0f006002b813e0800370140060020), (134,0xd625d00d2847813c09003f80f807a018), (396,0x34a14006002e816c08001f00c0052020), (440,0x3f81e00e4068833c15e09004001fc060020), (544,0x3f81e00e4070833815c09f04801fc0a0020), (665,0x4a02200f005701500a004e026812406e030014808003c011), (667,0x2e804401e009e0480140052020), (780,0xfe07803901c20d106702bc13e020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b8227801ae0d1e006b824c801ae0d1a006b82a4801ae059206a68033c217400cf02990033c134c00cf06990033c145400cf02f70033c148400cf073f0033c113c00cf035d03934015e115e0057842e8015e0532005783928015e09a6005781628015e078e005781618015e06e6005782018015e081e005782708015e09b6005782868015e09ae005782618015e09ca005782778015e0d320057845f8015e0f2a005781ae8015e00860057839f8015e0e720057802b8019e03e2006782a48019e0592006782588019e0966006781bb8019e0d7e006780948019e026e006780be8019e0e66006782f88019e0bd2006782658019e0c9607da802bc134c00af02c5002bc0f1c00af02c3002bc0dcc00af0403002bc103c00af04e1002bc136c00af050d002bc135c00af0739002bc1cfc00af0795002bc22bc00af0289002bc217400af0299002bc208c00af08bd002bc13cc00af035b002bc132400af06ab002bc1e4c00af01fb002bc1cbc00af00570033c022c00cf07310033c126c05a10057839f8015e0d42005782f48015e0d96005781bb8015e00ce00578163812ca008707b501654002600260009804c80026054600098269800260806000984578002605120009816280026078e000982c38002605860009801c8002610ba0009814c800260e4a000981b980026081e000982708002609b600098286800260d320009828e8002607460009811680026046200098223800260012004381478010e00c2004380318010e00aa004380268010e008e0043824c8010e05c20043825e8010e05b6004381658010e05ae0043816a8010e03e2004380fa8010e0876004382a48010e117e0043826a8010e08fa004381688010e0592004381ae8010e0a16004382588010e0966004382278010e0db60043826c8010e08ee004383ac8010e09ba004382748010e09e6004381ad8010e10f2004384328010e02fe004380be8010e091a0043807e8010e01f6004383478010e0d460043828d8010e03da004383538010e027a0043830a8010e0196004380618010e07be004382b38010e0ab2004381538010e0a0a004382668010e0a2e004381db8010e0b920043814d814ba001304d30004c0b14001303c70004c1084001303a30004c1164001300990004c08c40013022d0004c004c001302a30004c100c001308af0004c0a24001305870004c0b0c001300390004c2174001307250004c103c001304c30004c1394001304ef0004c0dcc001306990004c0dc4001305150004c0d34001302e10004c0bdc0013033f0004c0cdc001305210004c12ec001300090021c03dc0087044f0021c13e40087035d0021c144c008704650021c0d6c008704f30021c13a4008704dd0021c13640087050b0021c14dc008704d50021c015c008700890021c049c008704b90021c10d4008705d70021c0444008704190021c07c4008701f50021c10ec008701d10021c15240087032b0021c0c8c008702c90021c12cc0087006b0021c185c008702870021c010c013b0045004ec1664013b042f004ec1ac4013b028b004ec06e4013b000d004ec00bc013b009d0291401ae0582006b8149801ae00d6016382b38058e08de0163814b8058e03da016380f58058e001e016380148058e06b2016380b18149a022302a30088c0dc4022300990088c08b40223033f0088c08c4022303370088c22bc022302e10088c0024022307250088c03dc022304d30088c0b14022302c30088c00e4022304030088c103c022304c30088c1394022304ef0088c0d34022304bb0088c13e4022305130088c004c022306990088c1454022305210088c113c0223035d0088c11940223035b0088c13cc022304e90088c1374022304d90088c14dc022300570088c0224022301270088c175c022302c10088c0f1c022304210088c0e8c022304590088c111c022302890088c161c0223085d0088c1264022301910088c0634022303570088c0d640223011100eac048403ab02b700eac03ec03ab06b100eac146403ab02b100eac06ec03ab059300eac075404b30323012cc01a404b30045030b407560d4e01d5816480756058a01d580ec8075603aa025982498096608d6025980e58096603920259812c80a0e04ae07a88088c134c022307250088c22bc022304030088c103c022306990088c1454022305210088c113c0223035d0088c11940223035b0088c13cc022304e90088c1374022304d90088c14dc022300570088c0224022301270088c175c022304990088c0634022303590088c0644022303570088c1a9c022302c90088c0b1c022302c10088c0b14022303c70088c0b0c022303730088c142c022304d50088c12e4022300a30088c130c022304e50088c13bc0223034d0088c12ec022302f70088c0b84022303a30088c11640223085d0088c0a64022301110141c01d40507032b0141c07ec050703230141c01a4050706170141c0a1c050700430141c0114050706f70141c10bc050706b10141c07340507000d0141c0e7c050706350141c0aac0bb90075824c801d6089e007581ae801d6006a0075826a801d609720075821a801d60e1e00758044801d600ae00758043801d60c2e00758302801d6072e0075803a80a0e0d62028382f780a0e0cea0283815a80a0e07020283825b80a0e0fca02838154818ca010f00350043c1354010f04b90043c10d4010f070f0043c01bc010f00870141c11bc0507028301c2c003c070b002901c2c149c070b05ef01c2c0e140c7b038103f24175e09a605d7834c8175e0a0205d7828f8175e0a2a05d782908175e115e05d7842e8175e053205d783928175e080605d783aa8175e023a05d7808d8175e03ea05d782a48175e073205d7807e8175e064605d781648175e0d6205d781ac8175e0d4e05d781cb8175e06ae05d780368185a06e3001301b8c0a8c06e3085d01b8c1c9406e304d301b8c100c06e308bf01b8c0d7406e3044f01b8c0dc40baf018302ebc06240baf018502ebc1a3c0baf049902ebc1a340baf054902ebc0b240d4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2c50004c0b0c001308af0004c00e40013085d0004c0a64001307250004c0f1c001303730004c100c0013040f0004c1384001304db0004c1434001304d70004c002400d700570035c018400d700630035c015400d7004d0035c126400d702e10035c12f400d704bf0035c0b6c00d702cb0035c0b6400d701f10035c07d400d705490035c22fc00d707950035c11f400d7073f0035c1ce400d702d10035c0b2400d7035d0035c12c400d704b30035c113c00d707590035c1dfc00d708650035c1a8c00d7017f0035c05e400d7064d0035c04f400d706150035c1d5c00d7037b02fe4015e10ba005783928015e09a6005782018015e00ce0057845f8015e00ae006b81ae801ae0306006b80c4801ae030a) (ReplayFast.packedGroup 2 0x6b83e4801ae10ba006b814c801ae09a6006b8162801ae078e006b8161801ae06e6006b8201801ae081e006b8270801ae09b6006b8286801ae09ae006b82b7801ae0b66006b83dd801ae0522006b814a801ae0e86006b83f681cca001300130004c0264001302a30004c134c0013))))
def a2 : List (Nat × Nat) := [(4,0x3f81e00e406882bc120020), (33,0x1e00e4070833815e09e04801fc04001e), (43,0x3f81e00e4070833815e09e0480140060020), (51,0x7f03c019c09e04801f8060020), (53,0x35885c41fc0f006002b813c09004001fc0dc020), (58,0x1d00e2e6c52d304441dc0de067830013c090047021010206f034014009a03e01d80cc060029010007c022008), (67,0xddc6c52d3044410204d02080f8076039014808003e011), (747,0x1c5c2e014009403f81e00af04001f80d005002680c0040008)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e90007c20c4001f04d90007c0d6c001f04dd0007c13cc09d1000d826980036058a000d816180036115e000d801c8003610ba000d8392800360806000d8207800360986000d82728003609de000d834c800360a3a000d81e38003606e6000d8082800360212000d836d8003606ba000d82328003606b6000d82798003609e2000d827b8003609d2000d807b8003609ba000d826c800360a16000d8287800360d26000d83bb800360976000d827c800360a26000d8268800360d62000d83f880036029e000d8076800360272000d845d800360236000d80fa800360a92000d807e800360866000d8164800360962000d8259800360d46000d803680036027a041e8004c001c001302350004c2174001304d30004c100c001301f90004c218c001302010004c07fc001302c90004c12c4001308b502594001e0546000782698001e058a000781618001e115e0007801c8001e10ba0007814c8001e078e000781b98001e0806000782078001e09c20007826d8001e0a1a0007826b8001e0d320007828e8001e0026000780048001e0f92000780158001e00ce0007845f8001e0f2a000781ae8001e00d6000782318001e0e7e000783cd8001e000e000d825f8003605b6000d81678003605b2000d835c8003600ba000d8055800360be2000d82f4800360bee000d81c681f6a000f04d30003c0a8c000f00130003c0024000f07c90003c00ac000f00670003c22fc000f035d0003c113c000f07250003c01ac000f01830003c1a3c000f01850003c1a34000f06a70003c118c000f079b0003c1cfc000f07950003c0264000f08af0003c2174000f02990003c0b14000f03c70003c0b0c000f03730003c100c000f040f0003c1384000f04db0003c1434000f01110003c13a4000f04f30003c1324000f009f0003c0744000f04c50003c08dc000f04f50003c0004000f00350003c016c000f00a70003c17a4000f06eb0003c17dc000f00250003c026c0e99000182f6800060bb200018003800060002000d80068003e001e00c382098030e0972042e804fc00ac013f04d3004fc2174013f0299004fc22bc013f02a3004fc0024013f07c9004fc004c013f0067004fc1e54013f006b004fc118c013f079b004fc22fc013f035d004fc113c013f0725004fc060c013f068f004fc0614013f068d004fc1a9c013f0111004fc13a4013f04f3004fc1324013f02c9004fc100c013f02c5004fc0e8c013f0099004fc0624013f0499004fc10ec013f0289004fc0f1c013f0587004fc07b4013f073f004fc0b04013f01ef004fc0774013f01d9004fc172c013f01d7004fc0734013f01cb004fc030c013f0237004fc0864013f04f5004fc11ac013f02b3004fc085c013f0479004fc10f4013f0251004fc15d4013f0281004fc17c4013f0035004fc02a4013f0129004fc1764013f05f7004fc027c024100c382698030e094e00c382d78030e045200c383958030e092200c383d48030e07aa00c381fb8152a00d707c90035c019c00d707950035c22bc00d7085d0035c0a6400d704d30035c20a400d707bf0035c13a400d7079b0035c13cc00d7035b0035c132400d7006b0061c1b1c059d006b8457801ae0512006b842e801ae0532006b83e281f1a005700090015c1f24005700130015c0264005702a30015c134c005702c50015c0b0c005708af0015c00e40057085d0015c0a64005707250015c0f1c005703730015c100c0057040f0015c1384005704db0015c1434005704d70015c130c005704e50015c13bc005706990015c08c4005704470015c00ac00d705150035c0d3400d702e10035c0c5c00d702f70035c0cdc00d705210035c12ec00d707430035c1a4400d7044f0035c13e400d7005b0035c0d7400d705130035c119400d7069d0035c0d6c00d707c50035c1b9c00d700cb0035c1d4c00d701ef024c400ae0132002b8118800ae0012002b83e4800ae0026002b8157800ae0546002b8269800ae058a002b8161800ae115e002b801c800ae0512002b842e800ae0532002b8392800ae078e002b81b9800ae0806002b8207800ae09c2002b826d800ae0a1a002b826b800ae0d32002b828e800ae117e002b8417800ae06ba002b8227800ae00d6002b8160800ae0306002b80c4800ae030a002b8231800ae0d1e002b824c800ae0d1a002b83b6800ae0d4e002b8164800ae0186002b82b5800ae03a2002b825e800ae097e002b816d800ae059e002b816a800ae09aa002b835c800ae01ee002b8285800ae00ba002b8096800ae09b2002b8090800ae09ba002b815b800ae09d2002b831a800ae09e6002b8128800ae048e002b81ad800ae0a12002b827e800ae10f2002b8015817c203a304d300e8c0b1403a302c300e8c22bc03a3003900e8c20bc03a3085d00e8c0a6403a3072500e8c032c03a3035b00e8c044403a304e900e8c131403a304c700e8c1a4403a3003500e8c016c03a306eb00e8c0c3c03a3087900e8c17c403a305e900e8c1d8403a3002500e8c00ac0e99016381288058e048e0163827e8058e005605068088c103c022304030088c137c022307210088c016c0dd500cb84578032e10ba00cb814c8032e0e4a00cb82698032e080600cb82078032e098600cb82728032e09e600cb827b8032e09d200cb82768032e0d2200cb826f8032e007a00cb802d817fa018704d30061c1a9c018702c90061c100c018702c50061c0e8c018704990061c10ec018703c70061c161c018701ed0061c111c018702310061c076c018705cb0061c075c018701d90061c0734018701cb0061c1ea4018702570061c091c0187046b0061c10fc018705930061c0fac0b91006b8269801ae058a006b8161801ae115e006b801c801ae0012006b8417801ae0f92006b8009801ae0132006b8157801ae0546006b842e801ae0532006b8207801ae0806006b8414801ae09d2006b8279801ae1016006b81ad801ae024e006b829b801ae09b2006b8271801ae00d600c3804e8030e0eda00c383e181b1a013b0447004ec0a84013b02af004ec1e3c0595) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2b806c800ae1022002b81ad820ca002704d30009c0a8c002700070009c08d4002702330009c08bc002700090009c22bc0027000d0009c2174002702990009c20340027000f0009c1c940027049d0009c208c002702c50009c0f1c002704210009c0e8c002704030009c18940027045b0009c0a24002705870009c0a44002704930009c070c002701c70009c0714002700130015c04c4005707890015c0364005708110015c0d6c101d001380038004e046a001381518004e115e0013842e8004e0532001383928004e09a60013834c8004e0f720013808e8004e01b2001382f08004e0fea05de8007c0b14001f03c70007c0b0c001f03730007c103c001f04030007c0bc4001f050f0007c0bac001f) (ReplayFast.packedGroup 2 0x2b8151800ae115e002b842e800ae0532002b8406800ae1046002b824c800ae000e002b8117800ae0466002b811a800ae09a6002b8201800ae081e002b8261800ae058a002b81e3800ae0586002b81b9800ae09d2002b8276800ae09ba002b8034800ae09b2002b8308800ae0a16002b8098800ae0f72))))
def a3 : List (Nat × Nat) := [(0,0x5a8088014009a030014808002200e), (3,0x1fc0f00720344120020), (4,0xfe07803901a20cf057827c0fe020), (6,0x1fc0f007203801980c8057827810007f0378140060020), (7,0x6942c00e0066032013c08003f814004001e), (9,0x7f03c01c80d1067830016e0af04001fc060020), (21,0xcbc0fe07803901a20cf06002d810007f03700c004001f), (53,0x1fc0f0072033815c09e04802000a0020), (78,0x1e00e4070833c18209e04801fc0dc03e01800bc04001e), (136,0x6220d986941c80ae037014007c030014808002200e), (177,0x35896981fa0e106e815003e01b)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb826c8002e0a16000b80098002e0582000b82398002e031e000b80c58002e0326000b821c8002e0e0e000b81ab8002e06b2000b80f68002e0d4e000b82e58002e0ace000b81648002e0646000b81498002e03c2000b82ad8002e0a92000b833d8002e0a06000b82318002e062e000b815b8002e018e000b80058014600420051834e801460a4a01208009c134c002702c50009c0f1c002702c30009c0dcc002704030009c103c002706990009c0034002705150009c14840027044f0009c0d74002704650009c0d6c002704f30009c13a4002704dd0009c13640027050b0009c22bc002700390009c130c002704e50009c13bc0027034d0009c12ec002704f90009c144c002705010009c147c002707250009c001c002702330009c0cdc002700f70009c08bc0027033f0009c08d4002703530009c0a8c0027085d0009c0a64002700130028c0bdc00a307130028c20cc00a307f10028c1a7400a3014f0028c03a400a300ed0028c04e400a303170028c1d5400a305d70028c046c00a305490028c014400cb03990032c03f400cb02c90032c1ac400cb03590032c0e5400cb06a70032c107c06ad001382698004e058a001381e38004e0586001381b98004e0806001382078004e0d32001380068004e0a2a001382908004e089e001381ae8004e08ca001381ad8004e09e6001382748004e09ba0013826c8004e0a160013826a8004e0972001384578004e0072001382618004e09ca001382778004e069a0013825d8004e09f2001382898004e0a020013828f8004e0e4a001380038004e04660013819b8004e01ee001381178004e067e0013811a8004e06a6001381d18004e08b6001381508004e0546001381448004e0b0e0013842e8004e05320013800980196062e0065834e80196109a00658419801960266006580968019602620065809580196025e006583aa8019603e6006580fb801960ab600658195801960dce006581918019605920065801e801960c06006581458019606d20065802c80196096a00658217801960a3200658358801960336006581b08019606ca006582368019607be00658112801960a5a0065830b80196018e006581bc80196018a006582e08019600ca006782378019e0fca006781ab8019e0502006781c58019e0d4e006782f98019e00fa03588009c0a14002704d30009c0b14002703c70009c0b0c002703730009c100c0027040f0009c1a64002705150009c14840027044f0009c0d74002704650009c0d6c002704f30009c13a4002704dd0009c13640027050b0009c22bc002707250009c03dc0027034d0009c2174002702990009c07e4002708630009c0804002704990009c1d54002702c90009c0c8c0027014d0009c03b4002701310009c01a4002707f10009c046c0027071d0009c03f4002703570009c1a9c06b1000d8003800360466000d811a800360546000d8269800360806000d8457800360512000d816280036078e000d82c38003610ba000d814c800360e4a000d81d180036001a001381608004e0306001380c48004e021e001380c38004e030a001382398004e06a2001381998004e111a001381a78004e0e0e001380f68004e01ee001381468004e0d4e001381648004e0ab60013833d8004e08c60013815b8004e0eda001380908004e025a06ea8006c001c001b022f0006c08cc001b02350006c0a8c001b04d30006c0b14001b02c30006c22bc001b00390006c2174001b02990006c100c001b040f0006c130c001b04e50006c13bc001b06990006c1474001b03c70006c0dcc001b000d0009c20bc002708b70009c13a4002704dd0009c137c002704d90009c142c002704d50009c1a4c002704b90009c12ec002704f90009c004c00cf08350033c143c00cf07870033c22c400cf04d10033c1db400cf012d035c4004e09a6001381628004e078e001381618004e06e6001382018004e081e001380038004e046a001380068004e116e001382748004e09ba0013826c8004e0a160013826a8004e0972001383498004e09be001384578004e0072001384178004e0466001381d18004e08b6001381518004e0512001382c38004e10ba0013814c8004e0e4a001382618004e09ca0013824b8004e0886001380098019e0e0e006780f98019e03ee006782ad8019e09ce006782768019e05920067801e8019e0962006782598019e0dca0067809c8019e025a006780be8019e0cba006783018019e10ca006781b48019e00b20067825a8019e085e006781d08019e0336006782ce8019e0aaa0067813f8019e077a006781da8019e0b76006780d58019e087e006781528019e00ce009981998026609ee0099840880d6a00cf03650033c0d8400cf012b0033c04cc00cf04d30033c0b1400cf02c30033c00e400cf07250033c0dcc00cf06990033c03dc00cf046d0033c185c00cf006d0033c00ac00cf05470033c151400cf00d50307400ae0562002b80a1814b2002704d30009c100c0027040f0009c130c002704e50009c13bc002702c50009c0f1c002702c30009c0dcc002700070009c08d40027000d0009c22dc002704e90009c1374002704d90009c142c002706930009c12ec002704f90009c22bc002700390009c20bc002702330009c0a8c0027085d0009c0a64002707250009c1264002708230009c2034002708b10009c20440027035b0009c13dc002700f70009c0474002701310009c1844002704a10009c01a4002704e70009c07f409d9000d800380036045e000d811980036046a000d81518003609a6000d8162800360586000d8457800360072000d842e800360532000d8392800360806000d800480036001a00138009800ae03e2002b80fa800ae0a92002b8164800ae0962002b8259800ae0dca002b80be800ae1182002b8267821da002702a30009c001c002702350009c08cc0027022f0009c00240027000d0009c22bc0027085d0009c0a64002704d30009c20340027000f0009c004c0057002b0033c13cc00cf080b0033c0d6c00cf01310033c215c0f11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd801c8003610ba000d814c800360806000d8207800360986000d82728003609de000d834c800360a3a000d81e38003606e6000d841780036020a000d8084800360db6000d80898003603e2000d80fa800360a92000d82198003606ba000d81648003608ca000d82598003606b6000d81bb8003609e6000d82788003609ee000d825d8003609d2000d82738003609f2000d826e8003609a2000d826c800360de6000d8285800360a1e000d83f88003609aa000d80738003601de000d8078800360972000d84408003610d6000d831b80036085e000d8011800360ce6000d82f380036018e000d8014811ba001307250004c22bc0013000b0004c0184001304990004c017c001300070004c08d4001302a30004c134c001302c50004c0b0c001300390004c00dc0013085d0004c0f1c001303730004c103c001304030004c0024001b07a70006c20bc001b03110006c138c001b030f0006c13a4001b04d90006c13cc001b050b0006c0d6c001b08030006c21c4001b017b04374002e000e000b81198002e046a000b81518002e09a6000b82018002e115e000b81448002e058a000b81e38002e0b0e000b81618002e0072000b842e8002e0e4a000b82078002e0986000b82728002e09de000b81d18002e06e6000b834c8002e001a000b828a8002e069a000b81a98002e066e000b82908002e0976000b807b8002e089e000b827c8002e06ba000b82898002e08ca000b81ad8002e09e6000b82748002e09ba) (ReplayFast.packedGroup 0 0xd839280036115e000d8030800360932000d802a8003609a6000d8162800360586))))
def a4 : List (Nat × Nat) := [(4,0xfe07803901a20cf04f82000fe020), (5,0x3f81e00e4068833c060020), (6,0xfe07803901c00cc064027810007f0378140062020), (21,0xb881fc0dc068033811806e026)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x778289801de02c200778351801de0e36073a8033c0a8c00cf08af0033c217400cf02990033c002400cf07950033c208c00cf05e30033c001c00cf08950033c134c00cf04030033c0b1400cf03a30033c125c00cf000b0033c014400cf07cd0033c08f400cf023b0033c1c9400cf04990033c018400cf0067003bc0d6c00ef04c9003bc119400ef035d003bc01dc012f0307004bc11f4012f0325004bc12e4012f00f7004bc117c012f011d004bc04dc0eb500778392801de115e0077824c801de00c200778269801de058a00778161801de00720077842e801de05320077834c801de0a3a007780ac801de00ee0097828d8025e0c16009781ef8025e02620097828b8025e01e6011c8033c1c9400cf08af0033c126400cf00610033c217400cf02990033c134c00cf04030033c103c00cf04c30033c139400cf04f30033c13dc00cf04e70033c03dc00cf00770033c047400cf01310305401460e4a0051842e801460532005184578014609320051803080146093a005184068014610460051826980146080600518207801460986005182728014609de0051816280146078e005181618014606e600518243801461022005182ef801460bc2005182f2801460bc6005181ad801460996005181be80146070e00518279801460e9a005182748014609ba0051826c801460a160051826a8014609720051822f801460d86081c8005c1c94001700090005c1e540017085d0005c0a64001708af0005c0a8c001704990005c01840017049d0005c2034001708230005c001c001704d30005c0b14001702c30005c00e4001704030005c103c001704c30005c1394001704ef0005c1a64001706190005c218c001702010005c07fc001702c90005c0c64001704b10005c12cc001701310005c0ddc001707870005c0474001704bb0005c121c001705df0005c1784001704f90005c1fd4001708670005c1bc40a25000980038002609a600098162800260586000984578002600720009842e800260e4a0009820180026081e000982618002609ca0009827780026046a0009811980026045e000980058002600c20009802f8002600aa000980268002609320009800480146069a005181a980146067e0051819b80146062e0051825d8014603f2005180f88014603ea005182a48014609f20051817b80146065600518191801460592005182898014600a2006780c78019e0316006781ab8019e0d4e03588028c134c00a302c50028c0f1c00a302c30028c0dcc00a304030028c103c00a306990028c145400a305210028c113c00a3035d0028c119400a3035b0028c13cc00a304e90028c137400a304d90028c142c00a304d50028c12e400a304b30028c130c00a304e50028c13bc00a3034d0028c12ec00a307130028c0a8c00a308af0028c00e400a3085d0028c0a6400a307250028c217c00a3014f0028c039c00a300ef0028c03c400a3070f0028c21ac00a3000d0028c10bc00a306370028c03f400a300fb0028c0d6400a306b10028c1a9c00a303570028c04fc083d000d80778003601ce000d8011800360ce6000d82f380036018e000d8014811ba001307250004c22bc0013000b0004c0184001304990004c017c001300070004c08d40013085d0004c134c001300090006c060c001b01870006c061411190009839280026115e000980058002600c20009824c8002609a60009816180026008e000980268002600aa0009802f80026051e0009800380026045e0009811980026046a0009815180026058a0009801c80026006e0009842e8002605320009834c800260a3a000981e38002606e6000982078002608060009800480036001a005180288019e0f4e006781888019e05c6006782718019e061e006781858019e09d20067806c8019e09b2006782798019e0a16006781ad8019e10de006782328019e10ae006780bd8019e06ba006782468019e0bca006782f18019e01f60067841f8019e0a36006783a68019e07be006780a08145a00a304d30028c100c00a308af0028c0a2400a302c50028c0f1c00a305870028c0b0c00a300390028c217400a302990028c1c9400a3040f0028c130c00a304e50028c13bc00a306990028c147400a303730028c07c400a301f50028c152400a302c90028c12c400a304b30028c0ddc00a304bb0028c13e400a300510033c133c00cf03330033c0cec00cf02f10033c134400cf03210033c119400cf08770033c1ddc00cf035b0033c05fc00cf01770033c05b400cf017d0033c05c400cf04f30033c123400cf04e90033c0adc00cf00fd0033c03ec00cf04dd0033c0d4400cf088d0033c146c00cf04d90033c07b400cf013d0033c0f7c00cf01bb0033c142c00cf05d50033c185400cf05170033c168c00cf04d50033c1c3c00cf03630033c008400cf00250033c14bc00cf027b0033c12e400cf042f0033c11bc00cf07e50033c025c00cf036b0033c034c0bb50051826980146058a0051816180146115e0051801c8014610ba0051814c801460e4a0051834c801460a3a0051846080146091a005180098014601b2005180288019e06b6006782328019e06ba006782278019e00ca006782638019e09ea0067807e8019e01f6006783518019e0a36006780628019e07be006782ef8019e0a2e006780a78019e0276041e8032c119400cb035d0032c113c00cb03770032c100c00cb040f0032c130c00cb02c50032c0f1c00cb02c30032c0dcc00cb04e90032c139c00cb04ed0032c137400cb08650032c136400cb017b0032c142c00cb05df0032c178400cb08070032c05940d450051820180146081e005182618014609ca0051816280146078e005181618014606e6005182798014609e20051827b8014609d2005182738014609da0051826e8014610ca0051826c8014602f60051828581fc2002703770009c0b14002703c70009c0b0c002703730009c103c002704030009c143c0027000f0009c0b9c002702e50009c13640027017b0009c1374002708650009c13a4002708030009c0d6c09e5) (ReplayFast.packedGroup 3 0x6781618019e06e6006780338025e00ee0097807b8025e023a009780968025e0262009780398025e0db20097826e8025e09b2009782858025e09aa0097825c8025e0dce009782508025e08be0326803bc0cbc00ef04f7003bc0cc400ef078b01ad4019e000e0067844a8019e09a6006782018019e058a006781d18019e092e006780048019e10ba0067814c8019e0016006781518019e0f2a006780288019e0f9a0067811e8019e0e4a006784578019e0932006780308019e093a006784118019e05860067801c8019e081e006782618019e09ca006782778019e0bc600678033801de058e00778258801de0966007781bb801de0dca0077825d801de025a00778098801de09f20077836c801de0c16))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x67842e8019e0532006780058019e0546006783ca8019e00a2006783e68019e047a006783928019e115e0067824c8019e00c2006782078019e0986006782728019e078e) (ReplayFast.packedGroup 0 0x6780038019e112a006782698019e0806006781628019e07460067824b8019e0012))))
def a5 : List (Nat × Nat) := [(4,0x1fc0f0072034419e020), (5,0x1fc0f007203441800af04f82000fe020), (6,0x5a60b081a00c205e028012407c03b01b808003e007), (9,0x1a507003301900ba05b027810007f03a81b80c806102800f804001e), (40,0x3f81e00ce06002b810007f03701840a0020), (50,0x6b132f06941ea0ba05b02000fe07503701b40c806102f014007c020), (51,0x1fc0f007203441800ba04f82000fe020), (59,0xce60ce06401fc0be048)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12d0074c04dc01d300cb0074c007401d300d90074c08ec01d300e70074c1b9c01d305ff0074c07bc01d3003d00614039e0fc602e2806cc007401b30137006cc04b401b30139006cc0a6401b300d90073c1b9c01cf05ff0073c1b4401cf02950073c07bc01cf003d0073c1fb401cf03210073c1b04104100d9800e80366061a00d9818880366061e00d983f482082003b079b000ec007405c500cb80be8032e026e00cb81518032e053200cb82018032e03e200cb80fa8032e0a9200cb843b8032e059200cb82598032e06ee00cb84608032e099e00cb811d8032e047a00cb80618032e018e00cb84328032e05ce00cb83ae81d6a018f02c50063c0f1c018f02c30063c0dcc018f040f0063c100c018f073f0063c0bb4018f050f0063c1e2c018f04d90063c0d6c018f04dd0063c13cc09d1005383ae80b9a003704d3000dc001c0037000b000dc1c1c003702c5000dc0e8c00370403000dc10e400370419000dc002400370795000dc0a8c003708af000dc0a24003703c7000dc161c0037085d000dc1c940037011d000dc123400370049000dc03dc003702b7000dc0b240037001b0029c1e1c00a7023b0029c08f400a707630029c1d9400a702770029c19fc0669001b80058006e09a6001b82018006e10ba001b84578006e000e001b80048006e0f2a001b80248006e0592001b82a48006e0e4a001b81518006e023a001b807b8006e002e001b814c8006e081e001b82618006e09ca001b82438006e00360053811c8014e0fce0053800e8014e0dd6005380758014e00ba005380558014e02de005384088206a003b079b000ec21fc05d9001b81978006e0612001b827b8006e05d2001b81988006e003a001b83f480d6a002f04d3000bc0b14002f03a3000bc100c002f0007000bc002c002f0439000bc0024002f0795000bc0a8c002f02c3000bc22bc002f0039000bc2174002f0299000bc1c94002f03c7000bc0dcc002f0699000bc1154002f01f9000bc07cc002f01f7000bc156c002f02c9000bc12c4002f04b3000bc0ddc002f0049000bc04b4002f017d000bc21f4002f06e7000bc014c002f07cd000bc08f4002f0097000bc03dc002f0099000bc0314002f001b000bc005c018f00db0063c037c0a7500c58096803160dce00c5816280316058600c5801c80316080600c5820780316098600c582728031609de00c5834c803160a3a00c5825480316099600c5818e80316064e00c5825c8031608ca00c5801e8031606ba00c583018031606d200c5802c80316085e00c5828d8031606ca00c581ef8031600560516804cc07e40133087d004cc100c0133055b004cc0b24013304b3004cc07dc013301f3004cc0a64013302c5004cc0f1c013302c3004cc0dcc0133040f004cc21c4013304dd004cc13640133050b004cc1354013304b9004cc117c0133031d004cc2194064d009781978025e09560097825c8117a00a7017d0029c04b400a701390029c0b1400a702c30029c00e400a704030029c103c00a704c30029c139400a704ef0029c0ddc00a704bb0029c13e400a705130029c121c00a708570029c177c00a705e10029c179400a705e30029c132c00a701490029c057c00a706a3038d4012609a6004981628012605860049801c80126080600498207801260986004982728012609de004982598012606ee0049825d8012609f20049828980126096200498151801260e4a0049808e80126091a00498372801260d7e004980798012601ea0049811c8012606ba004982328012606b6004982788012608460049807e801260d4606b08005c0024001707950005c001c001702a30005c22bc001702890005c2174001702990005c1c94001704d30005c0b0c001704990005c01840017000b0024c025c0093023d0024c014c0093011d0024c04b4009301310024c184400930049004cc0264018b06d90062c17fc018b074b0062c21fc05d90099826980266000e00998004802660f2a0099800580266012e0099839280266115e0099824c8026600c20099815180266047a0099802980266023a0099809b8026610ba0099814c802660262009983088026600d20099806180266058a009981d1802660806009983128026603f600988061c100c0187040f0061c130c018704ed0061c0c740187031f0061c206410e9005383928014e115e0053824c8014e00c20053842e8014e0532005382698014e0806005382078014e0986005382728014e05860053807b8014e00a600c381978030e095600c3827b8030e05d200c381988030e0c2200c3825c8030e06b600c3822981aba01330097004cc002c01330725004cc22bc01330499004cc018401330007004cc225401330009004cc1e54013302a3004cc0a240133085d004cc0a64013304d3004cc0264018700f70061c0474018701310061c027c0187073f039e4027e0806009f82078027e09c2009f826d8027e058a009f81e38027e0586009f81b98027e0a22009f825080b9a01330007004cc08f401330725004cc22bc01330499004cc018401330895004cc002401330795004cc0a8c01330289004cc134c01330403004cc103c013304c3004cc1394013302e9004cc01dc0e79009781518025e0012009783ca8025e0016009780338025e0e4a009784578025e0932009780308025e000e0097842e8025e0532009783c48025e026207868033c22bc00cf085d0033c0a6400cf080d0033c208c00cf04870033c204400cf05df0033c207c0bc1000b83928002e115e000b824c8002e00c2000b80038002e112a000b80048002e0f2a000b81518002e0512000b842e8002e0532000b82698002e058a000b81e38002e0746000b81618002e06e6000b82018002e092e000b80058019e00a2006783e68019e047a006780338025e03fa0097804b8026601ee0099808e80266025a00998098802660db20099830880266009200998034802660d0e009982ff80266063a009982858026608be0099826a812e2012f032f004bc0c24012f04ab004bc0c6c012f04b9004bc117c0d85) (ReplayFast.packedGroup 4 0x19600a6006581bb8019605460065820180196081e006582708019609b60065816280196078e006581618019606e600658074801961032006584328019602fe006580bd8019602da006580bc801960bbe006582f0801961036006580b28019608ca006580328034606ba00d1843780346089e00d18288803460d4600d1800a80346003200d1809e803460c8e00d1806080346091200d18068814e201d304030074c103c01d304c30074c139401d304ef0074c132c01d304c90074c13cc00c9001b84578006e09a6001b81618006e002e001b80238006e0e4a001b802a8006e00be001b80058006e0012001b83ca8006e000e001b81518006e058a001b801c8006e006e001b842e8006e0d32001b828e8006e078e001b81b98006e081e001b82018006e03f2001b80fb8006e0ab6001b843e8006e0f4e001b81868006e09c6001b81878006e060a001b81648006e02f6001b80be8006e09d2001b826c8006e0962001b82598006e091a001b82798006e0a16001b81ad8006e08ca001b83c58006e06ba001b84378006e089e001b82678006e0476001b811e8006e0616001b81848006e01f6001b807e8006e0a36001b83518006e07be001b809e8006e0a2e001b804a814ba002f000b000bc0024002f0795000bc001c002f02a3000bc134c002f02c5000bc0b0c002f08af000bc00e4002f085d000bc0a64002f0017000dc006c01d3))
def a6 : List (Nat × Nat) := [(5,0x7f03c01c80d106002000fe020), (11,0x7f03c01c80d104001fc060020), (13,0x7f03c01c80d104f82000fe020), (14,0x1a506702b813c00f), (36,0x6c82e00f0072034412208003f81b8060029), (41,0xce05d027807400f), (50,0xd283d41a20ce05d02d813c09104001fc0ea06e03681a00c806102f00f804000f), (51,0x3f81e00ce060027810007f03701840a0020), (75,0xce064012005e00f), (76,0xd285f819c0c105f827c10007f03701900bc00f), (79,0x6942800c005d027810003e01800a404001e), (97,0x69429c0e1068833816c09e04881fc0dc036), (98,0x34a17107203381740b603f81b80d004e01f00c005e029), (99,0x6941fc0ce04f01fc0be054), (101,0x6942e20fe06883381820bf057827812208003f81b80c8020), (108,0xd285c41c80e0067030417e0ae04f02000fe06e02800c0052020), (115,0xf006602b813c08003f81b80a003e01800b804000e), (116,0x1a507a83381740b604001fc0ea06e03681900c205e028013807c020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x699000cc002c00330515000cc148400330009000cc0d1c003302c5000cc0b0c003308af000cc00e400330403000cc103c003304c3000cc1394003304ef000cc0d34003304bb000cc13e400330513000cc21240033044f000cc0d7400330465000cc001c00330289000cc0f1c00330587000cc2174003303a3000cc1894003303fd000cc0064005b04390016c2244005b01f90016c0bdc005b073f0016c1fbc10a50019826980066058a001981e3800660586001981b980066080600198207800660d320019828a800660a42001982278006606ba001982328006606b6001982798006609d20019826e8006609b200198285800660546001984578006610ba001983928006609860019824c8006600c20019842680066026208ba8005c0024001700070005c134c001704030005c22bc001702890005c0b14001703c70005c161c0017085d0005c1c94001703a30005c1e540017000b000cc0b0400330183000cc062400330187000cc061400330499000cc10e400330707000cc005c00330463000cc0064005b002d0032c017c00cb07810032c223400cb01ed0019400b6003a002d839f800b60932002d8383800b6058a002d81d1800b60806002d821c800b60532002d8207800b60986002d8272800b609de002d8161800b606e6002d834c800b60036002d811d800b6047a002d80168019603d2006580f78019600660065802780196089e006581ae8019608ca006583d28019606b600658265801960966006582798019609e20065827b8019606ee00658276801960cda0065801e80196015605fe8027c159c009f04990027c0b14009f03c70027c0e8c009f04030027c1a3c009f068d0027c0784009f043d0027c09440d01003382b3800ce093200338162800ce078e003381d1800ce080600338189800ce062a003380f0800ce087a0033812881a02005b001d0016c1264005b04030016c0a24005b02c50016c0f1c005b05870016c0a64005b02c30016c0dcc005b06990016c15ac005b05cb0016c07b4005b03450016c0cd4005b033d0016c0d2c005b03150016c19b4005b00ab03734006e099e001b81a88006e069e001b83d281a9a00330725000cc062400330499000cc061400330187000cc060c0033085d000cc134c0033028d000cc220c1119001783928005e03120017824c8005e030e001783ca8005e09a6001781628005e05860017801c8005e006e0017814c8005e0806001782078005e0986001782728005e09de001781b98005e0d32001780fc8005e03e6001782ad8005e0592001782588005e0966001781bb8005e0eb20017825d8005e089e0017827c8005e06ba001782688005e08ca0017811d8005e047a001784428005e06b6001782658005e09e6001782788005e09ee0017837a8005e09d2001783368005e0f4e0017826f8005e015606e68005c0024001707950005c001c001702a30005c134c001702c50005c0b0c001708af0005c00e40017085d0005c1c940017000b000bc005c0033001b000cc00b4003300cb000cc00640919002d8457800b60e4a002d802f800b60546002d8269800b6058a002d8161800b60072002d801b800b610ba002d814c800b60f4e002d800e800b6061a002d8187800b605c6002d8274800b6018e002d83c1800b609e6002d81ad800b60fd2002d8445800b610ea04ce800cc006c003308af000cc134c003302c3000cc005c00330047000cc01340033004f000cc1c9400330055000cc017c00330007000cc002c00330707000cc0b14003303a3000cc100c00330439000cc002400330795000cc0a8c00330289000cc0f1c00330587000cc00e40033085d000cc0a6400330699000cc1474003301f1000cc07d400330549000cc0b24003304b1000cc12cc00330377000cc031c00330065000cc08ec0033023d000cc11dc00330015000cc221c003300190016c00b40067088b0019c030c006704490019c205c006707fd0019c05b40067002502f4400b609a6002d8259800b605ce002d8172800b6005a0864800cc12a4003304c9000cc0bb4003304b9000cc13cc11110015826980056096600158258800560e0e0015816280056074600158201800560872001583ca80056078e001582c3800560e4a001581618005606e60015834c80056081e001580298005600660015840c8005610ca0015801680056002a0019800c8026e08a6009b83c28026e0a6a009b825c8026e01f6009b807e8026e0c1a009b82558026e082e009b809e8026e0562009b804a814ba005b01750016c134c005b04b30016c0ddc005b04190016c1c94005b04030016c103c005b04e10016c136c005b02c50016c0f1c005b02c30016c0dcc005b05110016c143c005b02e90016c0bac005b04d90016c03f4005b04dd0016c0bd4005b04e90016c07b4005b06a70016c13cc005b05670016c0bcc005b035b0016c157c005b06390016c0ec4005b04cd0016c1ff4005b05070016c0f24005b009b0016c056c005b002d0068c034c0a51003381bb800ce056e00338269800ce0e0e003383ca800ce0e4a00338201800ce081e00338261800ce09ca00338277800ce0d320033828e800ce058a003381e3800ce074600338161800ce06e600338254800ce099600338264800ce05da0033819c800ce063a00338197800ce097200338232800ce09e60033807d800ce01fa00338432800ce06ba00338274800ce0a36003381a2800ce02e200338227800ce09ba003381ef800ce0376003380f6800ce0d460033826c800ce0a2e003382d1800ce027a00338285800ce0cd6003380d0800ce0336003382ea800ce099a003383fe800ce0a0e0033825a800ce006600d181e48034602b600d180698034606d605288032c0ddc00cb02a30032c0a6400cb00650068c034401d304cf0074c0bc401d3078301a14034606ee00d1814c80346058a00d181e380346058600d181b980346081e00d182018034601d200d183f48034606b600d184348034609e600d182858034609d200d1826e8136200cb00650068c1d7c05e1) (ReplayFast.packedGroup 3 0x6580c7801960316006582398019606ae006581ac801960a920065816481a9a005b00190016c0024005b085d0016c1c94005b01f90016c186408e50019826980066058a001981e3800660586001981b980066080600198207800660d3200198005800660a2a0019829080066089e001981ae8006608ca001981ad8006609e6001982748006609ba0019826c800660a160019826a80066097200198392800660012001981a380066115e0019801c800660986001982728006609de001981a68006609760019827c800660a260019842480066000e0019815180066006e0019842e8006605320019800c800b6062e002d83d3800b608be002d8426800b6025a002d809b81f3a00330725000cc134c0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8269800b60d32002d8005800b60a2a002d8290800b60012002d81a3800b6058a002d8161800b6115e002d801c800b60806002d8207800b60986002d8272800b609de002d81a6800b60976002d827c800b60a26002d8424800b6000e002d842e800b60532002d81e3800b60746002d8312800b607fa002d80168019605ee0065844780196055e) (ReplayFast.packedGroup 0 0x2d800c800b60e4a))))
def a7 : List (Nat × Nat) := [(5,0x1fc0f007203440fe020), (10,0x364100078039019c0cc06403041740b605782a013c09104001fc0da06803201780a003e01c009801e008), (11,0x3f81e00e4068833817e09f04882040fe029), (12,0x1fc0f00720344100020), (13,0x34a0e4070033815c07c03c01b80c003e01800a404001f), (22,0x1fc0f0072034415e020), (25,0xd284001c80e105e02c015c0a003e01e008002e), (39,0x1d0434a10007203841780b005001f00f0040)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3490074c133c01d303330074c12ec01d304650074c03dc01d304f90074c0d6c01d304d10074c13cc01d300190074c04c401d301730074c047401d301230074c178c01d300b50074c0adc01d3039b0074c0af401d3033b0074c146c01d3021d0074c06ec0b7900d382698034e115e00d381448034e000e00d380378034e01a200d381628034e114a00d381568034e078e00d382108034e074600d3822c8034e001600d383928034e00f200d3805b8034e017600ca8068c228c01a302c50068c0e8c01a304030068c189401a3027d0068c0f1c01a304210068c116401a3028d0068c161c01a308a90068c19f401a303b90068c065c01a306fb0068c102c01a302870068c06e40b3100cb84518032e058a00cb81d18032e080600cb83128032e04fa00cb81468032e051200cb81e38032e0b0e00cb81618032e006e00cb82538032e084e00cb81968032e0b1200cb81dc8032e0aaa00cb821e8032e0cde00cb81e28163200f30725003cc22bc00f30499003cc018400f304d3003cc0b1400f302c3003cc00e400f3085d003cc0a6400f30373003cc1a6400f30823003cc203400f305e5003cc178c00f30811003cc177c00f305e1003cc0d6c00f30375003cc0df400f30387003cc13cc00f30019003cc04c400f3011f003cc047400f3039b003cc03cc0a8d006f8269801be058a006f8003801be114a006f8221801be088e006f842e801be0532006f81e3801be0586006f81b9801be081e006f8201801be00de0079816e801e605e200798267801e608ca007981ad801e609e600798274801e600320079826e801e601160079826c801e60a160079826a801e611020079825c810d200df04d30037c1c9400df02c50037c001c00df08a50037c111c00df04430037c032400df06e30037c0ab400df03c70037c108400df03a30037c116400df08af0037c126400df00610037c002c00df02c30037c00e400df02890037c217400df02990037c0dcc00df04030037c103c00df04e10037c136c00df050d0037c02fc00df00b70037c02ec00df04bd0037c0b5c00df02d50037c135400df050b0037c136400df04dd0037c01bc00f30173003cc184400f3002d003cc1a1c00f301fb0275401be0bca006f84498178a005b04990016c182c005b06110016c01e4005b006f02094002e000e000b82698002e058a000b81618002e115e000b801c8002e0e4a000b834c8002e0a3a000b81e38002e0746000b83ca8002e0db6000b822c8002e114a000b81ae8002e088e000b82218002e08ca000b81ad8002e09e6000b8005800b60032002d83f0800b60dc600c8800cc134c003302c5000cc0f1c003302c3000cc0dcc00330403000cc103c003304e9000cc1374003304d9000cc142c003308af000cc217400330725000cc130c00330499000cc01841175000b82698002e0d32000b828e8002e0e4a000b81628002e0586000b84578002e0072000b836d8002e0f2a000b80038002e114a000b82238002e0806000b82078002e0986000b82728002e09de000b81e38002e06e6000b81ae8002e08ca000b81ad8002e09e6000b82748002e09ba000b826c8002e0a16000b83498002e0976000b827c8002e09a2000b826a8002e0972000b82218002e0a1e000b815c8002e0512000b842e8002e0532000b80768002e0116000b84408002e086a000b825e8002e0012000b805b8002e0176000b82788002e115204f68004c0b14001303c70004c0b0c001303730004c100c0013040f0004c11940013035b0004c13cc001304e90004c1374001304d90004c142c001304d50004c12f4001308a30004c0e8c001306250004c130c001304e50004c13bc001306930004c12ec001308a50004c0ab4001304590004c0a34001305870004c177c001305e10004c0aac001308510004c13dc001308a90004c19f4001305d30004c0ee4001306f90004c1bec0013028702cc4001e09a6000781628001e0586000784578001e00720007801b8001e10ba0007814c8001e0e4a000782018001e081e000782618001e09ca000782778001e078e000781b98001e0d32000781518001e000e000980048002e00160019828a80066069a001981a3800660a420019825d80066089e0019827c8006606ba001982898006608ca001984248006606b6001982798006609d20019826e8006609b2001982858006609aa0019825c800660032002d80168032e062e00cb83d38032e08be00cb80328032e012a00cb817b8032e0e2200cb802e8032e015206d2804ac134c012b02c5004ac0f1c012b02c3004ac0dcc012b0403004ac103c012b0699004ac1454012b0521004ac113c012b035d004ac1194012b035b004ac13cc012b04e9004ac1374012b04d9004ac142c012b04d5004ac12e4012b045f004ac1c94012b0039004ac130c012b04e5004ac13bc012b034d004ac12ec012b04f9004ac144c012b0849004ac0a8c012b0299004ac07cc012b01f7004ac156c012b06e7004ac0c8c012b02c9004ac04b4012b003d004ac12cc012b009b004ac0d4c012b023b004ac08f4012b033f004ac0cdc012b00f7004ac0484012b0103004ac03ec012b0359004ac1464012b06b1004ac1a9c012b03df004ac0254019703570065c051c0a55009b83928026e09a6009b80c78026e0316009b81ab8026e0d4e03588032c0d1c00cb04d30032c0b1400cb03c70032c0b0c00cb03730032c100c00cb040f0032c1a6400cb05150032c148400cb044f0032c0d7400cb04650032c0d6c00cb04f30032c13a400cb04dd0032c136400cb050b0032c135400cb04b90032c117c00cb07250032c00e400cb04c30032c139400cb04ef0032c0d3400cb04bb0032c13e400cb05130032c212400cb02a30032c126400cb04730032c064400cb018d0032c08ec00cb023d0032c0d5c00cb03590032c0cfc00cb03370032c1a9c00cb00f70032c1bac00cb00ab0032c04b400cb066d0032c048400cb00fb0032c146400cb06b10032c0f7c00cb00950032c010400cb052b0032c17e400cb037f0032c0e240fc9) (ReplayFast.packedGroup 3 0x2c30069c00e401a7085d0069c0a6401a704030069c103c01a704c30069c139401a704ef0069c1edc01a708230069c015c01a708630069c080401a701ff0069c0b2401a703190069c12c401a704b30069c04c401a703770069c1afc01a704bb0069c0d7401a704650069c0d6c01a704cb0069c13cc01a706f50069c13b401a708650273401e60e4a007983f9801e6090e00788037c1c9400df08af0037c126400df00610037c002c00df00070037c134c00df04030037c0a2400df02c50037c0f1c00df05870037c0b0c00df00390037c217400df02990037c103c00df04c30037c139400df04ef0037c1a6400df051d0037c229400df04210037c0ab400df04470037c01bc01a700d10069c034c01d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f80038007e0512001f842e8007e0532001f82698007e058a001f81d18007e0806001f82188007e0402001f80ff8007e088a001f831f8007e0632001f80988007e02e6001f82f28007e0bc6001f83cc8007e0e5a001f83c88007e064e001f800f80b4a01a7006f0069c1c9401a708af0069c126401a700610069c002c01a704d30069c0b1401a7) (ReplayFast.packedGroup 1 0x7e0016001f80378007e00f2001f80698007e0f7a001f82328007e099e001f81ae8007e0e4a001f83ce8007e115e001f824c8007e00c2))))
def a8 : List (Nat × Nat) := [(3,0xfe07803901a2020), (4,0xddc1a50b003b81c80d006782bc1500800308140040010), (5,0x7f03c01c80af04001fc0de020), (12,0x32f05001fc0f006002bc100020), (15,0x3f81e00e406002bc13e09004001fc0bc020), (22,0xb5057f0a0030010003e01d80c0052020), (50,0xfe07803901a20ce060024410207e01f00c005e029), (55,0xfe078039019e0c005782000fe020), (60,0x3f81e00ce06002bc12008003f81b80c2020), (74,0x1fc0f007203441820bf04f824410207e02780c005e029), (77,0x3640fe07802040fc061), (101,0x6941dc0e4068032015e0910470130090029), (104,0xd283901a00cf06482bc150091), (105,0x1fc0f0072030015e09004001fc0a0020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2181618008600720021841780086000e0021841380086099e00218223800860f5a0021800f800860f76002183a881d1a003f04e9000fc13cc003f035b000fc1194003f035d000fc113c003f0725000fc134c003f02c5000fc0b0c003f08af000fc00e4003f000b000fc20bc003f085d000fc0a64003f049d000fc1a34003f0007000fc0e8c003f0403000fc10c4003f069b000fc1ab4003f06bb000fc04b4003f013100394002e000e000b82698002e058a000b81e38002e0746000b800f8002e0016002181fe81f82001704d30005c100c0017085d0005c007c001705490005c0b24001704b30005c0ddc001701f90005c0084001700c70005c07d4001701f10005c002c004b02c50012c0b0c004b08af0012c00e4004b02990012c1c94004b03c70012c0dcc004b040f0012c1384004b04db0012c1434004b04d70012c227c004b00c90012c015c004b00430012c018c004b07390012c12fc004b02d30012c0b44004b002f0012c05b410c90021842e80086003e002180fc800860016002180038008609a600218162800860586002184578008600720021814c80086078e002181d18008606e6002182078008608060021822c80086114a002183f080086088e002180108009605ba0025817880096099e002582328009610ee002581ad8009602da002582798009609d20025826e8009609b2002582858009609aa0025844080096097204348010c134c004307250010c001c0043001f0010c0b14004303c70010c0e8c004304590010c1f84004308a50010c111c0043085d0010c07e4004300c90010c1b8c0043044f0010c0ab4004304210010c100c004305490010c0b24004304b30010c0ddc004304b10010c07d4004301f10010c002c004302c30010c22bc004300390010c0a64004303730010c103c004304e10010c136c0043050d0010c135c004306990010c1474004300bf0010c02dc004300bb0010c12f4004304bf0010c0b4c004302d10010c0b2c004302d70010c0b54004304d50010c21940043050b0010c05b4004301810010c05c4004304d90010c1374004304e90010c13cc0043035b0010c00bc004300670010c01bc0043004d0010c011c004301170010c00c4004300250010c0084005308130014c00a40d45003182f3800c60baa00318018801e6028a07fc8010c008400f30025003cc104c00f307fd003cc01f41009002f832a800be0be2002f8017810ba00df04d30037c100c00df040f0037c0b1400df03c70037c0b0c00df03730037c135400df050b0037c136400df04dd0037c13a400df04f30037c0d6c00df017d0037c05fc00df08a50037c0ab400df04210037c0e8c00df04590037c12cc00df03770037c0a2400df05870037c00e400df07250037c138400df04db0037c143400df06990037c147400df01230037c01bc00f3006d003cc04f400f30615003cc00a400f300c10409401be056e006f8227801be09a6006f8162801be078e006f8210801be0966006f8258801be0e4a006f834c801be0a3a006f8346801be0d46006f8353801be01f2006f828d801be043a006f80dd801be0b7a006f81ea815320053017f0014c01b40053013d0014c1854005306470014c038c005300c10014c104c005304cd0014c1ff4005300290037c0f2400df02090037c14a400df029d02124019e089e006783928019e01ea00678033801be02ae06a28033c134c00cf02c50033c0b0c00cf00390033c1c9400cf06990033c147400cf03a30033c045400cf00f30033c145c00cf03df0033c082c00cf051b0033c109400cf029d0033c087c00cf05310033c0da40969001f80058007e000e001f82698007e0806001f84578007e0512001f81628007e078e001f82c38007e10ba001f814c8007e0e4a001f82078007e0986001f82728007e09de001f81d18007e0586001f81b98007e00de001f800f8019e0c4a006781fe8019e11460067824b8019e0852006780228019e08560067836f8019e0346006782798019e0b12006782748019e0032006781dc8019e09ba006780458019e087a0067826c8019e077e006782858019e0a1e0067826a8019e0d260067839f8019e09720067825d8019e00ce007981a1801e6099e007983af81c4200cf01730033c178c00cf008b0033c068c00cf04d30033c0b1400cf03c70033c0e8c00cf03fd0033c1c9400cf04030033c103c00cf04c30033c139400cf04ef0033c02ec00cf00b10033c0cbc00cf04cb0033c065c00cf06af0033c102c00cf04b70033c06e400cf05c10033c0d8c00cf02210033c179c00cf038f027e4011609a600458162801160586004584578011600720045842e80116053200458033801160686004581a48011605e20045826780116018e004583af81e0a003f006f000fc1c94003f08af000fc1264003f0061000fc002c003f0007000fc134c003f02c5000fc0b0c003f0039000fc2174003f0299000fc0f1c003f0373000fc100c003f040f000fc1384003f04db000fc1434003f04d7000fc1a64003f051d000fc0e8c003f0079000fc034c003f0737000fc1e74003f07bd000fc1194003f035d000fc133c003f044f000fc03a4003f0091000fc04c4003f0167000fc05cc003f00eb000fc010c003f0431000fc218c003f0201000fc07fc003f0445000fc007c008b063f0022c0b24008b078b0022c12c4008b04b30022c0c74008b03270022c01a4008b00ef0022c048c008b00f10022c146c008b03df0022c145c008b01430022c011401fb05fb007ec175401fb038b007ec0e040ff900f180ac803c601f200f182fd803c6027a06a28077c045401df00f50077c1a3401df06ad0077c090c01df007b0077c055c01df05790077c0aac0c0d00eb839c81aba01d307250074c22bc01d304990074c018401d3085d0074c0a6401d304d30074c0b1401d303c70074c0b0c01d303730074c100c01d3040f0074c138401d304db0074c143401d300190074c184401d304f30074c01a401d304c90074c02cc01d304bd0074c0b4401d3002d0074c07ec08f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x29830a800a60f3205e28012c134c004b02c50012c001c004b000b0012c1c94004b06dd0012c110c004b07ad0012c0084004b08af0012c2174004b02990012c2094004b04e90012c13cc004b035b0012c1264004b07c90012c0b0c004b00390012c20bc004b02890012c0f1c004b03730012c100c004b040f0012c1384004b04db0012c1434004b06990012c1474004b00bf0012c02dc004b00bb0012c12f4004b02db0012c2184004b02d70012c0b54004b04d50012c20b4004b050b0012c05cc004b002d0012c1844004b04eb0012c07f40d0d002184578008600160021842e800860532002184128008609d2002182798008606b600218232800860e4a0021836e800860f920021826980086058a) (ReplayFast.packedGroup 2 0xa6089e0029824c800a609a600298162800a6058600298457800a6007200298005800a6105e00298003800a610ba0029814c800a60e4a002981d1800a6080600298347800a60d2e00298356800a604aa00298038800a601ea002982bc800a60c2200298153800a6029a00298098800a602e6))))
def a9 : List (Nat × Nat) := [(5,0x3f81e00e405782000fe020), (15,0x62307f03c01c80e106f030013e08003f8140060020), (16,0x1fc0f0072033c18009004001fc0a0020), (18,0x3f81e00e4067830013e09004001fc0c2020), (20,0xe060fe07803901c20de060028010007f03e0178060020), (23,0x55408f02d80bc03e01d808003e00e), (34,0x3f81e00e0067030013c08003f81b80a0020), (117,0x35895a82820ce04802000fe06e02a00f804001f), (119,0x3a085f02020e106f03401920a004001fc0e20690288104076029), (120,0x7410bf03d410007f03a81c40dc06d03580f8076037)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c30033c0dcc00cf04cf0033c0c4400cf03490033c0bc400cf04650033c12ec00cf07770033c1db400cf035b0033c1dc400cf04f30033c142c00cf04e90033c137409b1005781628015e078e005781618015e06e6005782018015e081e005782708015e09b6005782868015e09ae0057825e8015e0596005781678015e09aa005783a18015e0a16005783638015e09b2005781ad8015e09ba00578279813a2009b00210026c0014009b000b0026c1f24009b04d30026c0b14009b02c30026c22bc009b00390026c20bc009b00070026c2174009b02990026c1c94009b03a30026c103c009b04030026c22fc009b004d002bc133c00af0447002bc10ec00af0623002bc1d9c00af0703002bc1ba400af04b1002bc049c00af012d002bc14dc00af04d9002bc138c00af009d002bc1db40dd5004d8457801360016004d842e801360532004d84148013609d2004d82798013606b6004d845f8013606ba004d83e48013609a6004d8162801360586004d801c80136105e004d8392801360d32004d828e80136081e004d82018013610ae004d841580136023a004d8246801361022004d8079801360096004d80b58013602de004d828b801360a6e004d81ef8013609b2004d828d8013609c6004d81ce8180a004300050010c002c004307c90010c134c004302c50010c0b0c004308af0010c00e40043082f0010c001c0043085d0010c0a64004307250010c100c0043040f0010c130c004304e50010c13bc004306990010c1474004303c70010c0e8c004303730010c110c0043089d0010c1134004301f30010c07dc0043055b0010c0b24004304b10010c12cc004303770010c12ec004300210026c1b8c009b044f0026c0094009b04cf0026c0ca4009b03210026c0c44009b02dd0026c1194009b003d0026c02e4009b00bd0026c0d6c009b033b0026c0ccc009b04f30026c13a4009b04dd0026c1364009b050b0026c1354009b04b90026c10dc009b06e70026c04b4009b016f0026c2194009b00470026c048c009b00f10026c146c009b03df0026c0874009b05170026c171c009b01430026c0a6c0a55004782698011e058a004781618011e0072004783928011e0d320047828e8011e022a004780798011e0a2e004781ef8011e04160047828d8011e0b8e0047802c82282004b07c90012c134c004b02c50012c0b0c004b00390012c20bc004b02890012c1c94004b03c70012c0dcc004b04030012c103c004b04e10012c136c004b050d0012c135c004b06990012c1474004b00bf0012c12f4004b04bf0012c0b3c004b08610012c0b4c004b02d10012c1354004b003d0012c2194004b050b0012c05bc004b068b0012c180c004b03690012c0164004b042f0012c146c004b03650012c0f7c004b05170012c03cc004b01430297400860016002183e48008609a60021816280086058600218457800860072002184178008610ba0021814c800860e4a002184148008609d2002182798008606b6002182328008606ba002182678008610ae06be8002c002c000b07c90002c134c000b02c50002c0b0c000b08af0002c00e4000b082f0002c2174000b02990002c2094000b04e90002c13cc000b035b0002c0014004307bb0010c15bc004305b30010c1d1c004302910010c0a54004307ed043c400160042000584578001600160005842e800160532000584128001609d2000582798001606b6000582328001606ba00058227800160e4a0005836e800160932000583e48001609a6000581628001605860005801c80016105e00058003800160d320005828e800160746000582018001608860005801280016099e0005821880016008e000580fe80016098a00058034800160c220005809880016000a004d8453801360c7e004d82528013609ea004d8050801360246004d81598013601e6004d807a801360a2e004d8346801360416004d8122816fa000b085d0002c0a64000b07c90002c22bc000b04990002c01a4000b06110002c0234000b008f0002c1c94000b04d30002c0b14000b03c70002c0b0c000b03730002c100c000b040f0002c1384000b04db0002c1434000b04d70002c1ebc000b04c70002c1b0c000b003d0002c02f4000b00f70002c180c000b06170002c12fc000b03690002c0014085d004782698011e058a004781d18011e0806004784578011e00160047842e8011e0532004784128011e09d2004782798011e06b6004782328011e004a004782678011e0862004782218011e0042004781ae8011e089e004783928011e0dba0047824c8011e0f92004781618011e0072004784178011e000e004781e38011e06e6004782078011e09c20047826d8011e0a1a004782d88011e09d6004783158011e008e004d8453801360c7e004d827a801360172004d805080136097a004d8016801360262004d80b38013601de01228023c22bc008f000b0023c2174008f02990023c2094008f04eb0023c0084008f04e90023c13cc008f035b0023c1194008f035d0023c1264008f07c90023c134c008f02c50023c0b0c008f00390023c20bc008f00070023c100c008f02890023c0f1c008f05870023c1c94008f03730023c103c008f04e10023c136c008f050d0023c135c008f06990023c1474008f03a30023c1ebc008f04a70023c131c008f00bd0023c03dc008f00b50023c12f4008f04bf0023c0b5c008f002d0023c023c008f00930023c04c4008f01230023c0adc008f00430023c0b7c008f007b0023c055c008f00f90023c19c4008f051b0023c12d4008f021d0023c067c0b55004382308010e049a004380cf8010e034a004382d48010e043604068018c134c006302c50018c0e8c006304030018c10c4006304e90018c13cc0063035b0018c11940063035d0018c0b0c006308af0018c00e40063000b0018c20bc006302890018c2174006302990018c1a640063051d0018c00a40063072d0018c13ac006301fd0018c1314006306890018c05cc006305e50018c178c006301430018c054c006305170018c0f7c0a35) (ReplayFast.packedGroup 4 0x2c002c000b07c90002c134c000b02c50002c0b0c000b08af0002c00e4000b082f0002c001c000b02890002c2174000b02990002c1c94000b03a30002c100c000b02a10002c0014004300210011c0134004700570011c02fc004700670011c111c0047043b0011c226c004706230011c1d9c004707030011c1db4004704b10011c01bc004701ef0011c01cc0047035d0011c113c0047068d0011c03d4004700230013c1a3c004f00dd0013c0384004f04510013c1d34004f074f0013c01b4004f013d0013c052c004f012d0013c05bc004f06130013c17ec004f015d00914008e0512002380398008e06ba002382278008e0d1a002383b58008e0f42002380b68008e02de002382f88008e0bd2002383758008e0ec20023822b8008e060a002380138008e097200238011810ba00e7040f0039c100c00e704650039c1ec400e7035b0039c137c00e704f30274401be058e006f8269801be058a006f8161801be115e006f801c801be0016006f8417801be10ba006f814c801be0e4a006f8201801be081e006f8261801be09ca006f8277801be0d32006f828e801be0ad6006f83b4801be0522006f83bb801be01ba006f8070801be0eea006f81ae801be0e9a006f83a7801be0ee6006f8227801be025a006f80b7801be02ae006f8346801be0bf6006f807a801be0276006f8091801be0a2e006f807c801be07be051a8033c100c00cf040f0033c130c00cf04e50033c13bc00cf02c50033c0f1c00cf))
def a10 : List (Nat × Nat) := [(2,0x7f03c01c80cf04802000fe020), (18,0xe060f007202e816c0ae04802000fe075030814407c029), (24,0x62307f03c01c80e106f030013e08003f8178060020), (33,0x1fa0ec070834019e0cd06202e815a09b), (35,0x1c0cddc6c509783c01c80de068033c19a0c904701b80d205f02880ec05e029), (43,0x1a507202b813c09004001fc0dc03e01800a4040010), (51,0x34a0e4070033c1820ae04f01fc0dc06001f00a4040011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d8010801f61046007d8406801f600d6007d8011801f6088e007d8201801f60852007d82b7801f60b66007d8202801f60966007d8258801f60bc6007d803c801f609d2007d8279801f606b6007d8232801f606ba007d8014801f60d7e007d80b0801f60262060a803cc1c9400f308af003cc126400f30061003cc134c00f302c5003cc0b0c00f30039003cc20bc00f303c7003cc0dcc00f3040f003cc100c00f304dd003cc137c00f304d9003cc142c00f3050f003cc135400f30749003cc12e4091d006b841c801ae1022006b8274801ae06b604f28010c1c94004308af0010c134c004300070010c0014004302c50010c0f1c004303a30010c116c004307e10010c1264004300610010c0b0c004300390010c002c0043082f0010c100c004302890010c161c0043085d0010c0a64004304970010c110c0043065b0010c0734004301cb0010c162c004302790010c009c004300210035c01ac00f30311003cc01cc00f301fd003cc06b400f30321003cc16ec00f30069003cc00f400f303b5003cc0e9400f3040d003cc184400f3043d003cc102c00f30555003cc082400f303cd003cc023400f30899003cc185c00f304a5003cc0acc07fd00738269801ce058a007381e3801ce07460073822d801ce08060073824b801ce0b1600738221801ce0fc200738392801ce0b62007382e7801ce00e6007980cc801e6032e0079821e801e60352040a8039c129c00e703330039c02d400e7033b0039c163400e705ab0039c0f4c00e703c10039c087c080d006f82f2801be0bc6006f80ad801be02b2006f83f2801be0a36006f80a0801be07be05168035c001400d704d30035c0b1400d703c70035c0e8c00d7045b0035c110c00d7085d0035c22bc00d702890035c001c00d7000b0035c0b0c00d700390035c20bc00d700270035c008400d704030035c125c00d705870035c196c00d701cb0035c162c00d701c90035c191400d707250035c1f8400d704990035c018400d702990035c1a6400d7051d0035c103c00d704c30035c0dcc00d700b70035c02ec00d7004d0035c0d6c00d704650035c0d7400d7006d0035c13a400d704dd0035c136400d7050b0035c1a4c00d708030035c01ac00df01fd0037c06b400df04ed0037c16ec00df00690037c0ed400df03a50037c103400df06110037c155400df02a50037c05cc00df080102f1401ae0532006b82d8801ae00d605ce8036c13d400db08ab0263401ae08ca006b81ae801ae089e006b8162801ae0586006b801c801ae0d32006b828e801ae0806006b8207801ae0986006b81e3801ae06e6006b8274801ae09ce006b826e801ae0e5a006b826c801ae0d1e006b8285801ae0d26006b8250801ae02e6006b82f2801ae0bc6006b815e801ae02b6006b80ac801ae09fa006b83fe801ae0a36006b81e9801ae0282006b81ef81ca2009b04030026c103c009b04c30026c1394009b04f10026c22ac09ed00218269800860806002181628008607460021800280086092e0021800380086115e0021814480086078e002182c3800860cb6002180e5800860b16002180e4800860fc2002181618008600720021800580086105e002180108008a004f04d30013c0b14004f03c70013c0e8c004f045b0013c100c004f04970013c161c004f065b0013c072c004f058b0013c0704004f06450013c110c004f07e10013c22b4004f04a50013c009c009b05b10026c06b4009b05bb0026c0ed4009b03a50026c1034009b040b0026c1554009b023f0026c0824009b05c10026c0ffc009b02250026c0fa40821002782698009e058a002781e38009e07460027822d8009e08060027824b8009e0cb6002780e58009e0b16002783228009e08860027837e8009e0d06002782458009e0b8e002780cc8009e077a002780ca8009e07da002782a98009e0af2002782bb8009e07920027812a8153a004707250011c22bc004704990011c0184004704d30011c0b14004702c30011c00e40047000b0011c20bc0047085d0011c0a64004704030011c103c004704c30011c1394004704ef0011c1a640047051d0011c1e24004703110011c0d240047008f0011c04c4004704bb0011c04740047048d0011c13e4004700f30011c012c004704d10011c145c004706030011c0f7c0047039d028d40086115e0021842e8008605320021840680086104600218392800860932002180308008609a60021820180086081e0021826180086058a002181e3800860586002181b9800861022002181ad8008609e6002182748008609ba0021826f8008609b200218285800860d26002180108008e01ae0023806a8008e0046002782508009e0c22002782738009e00d2002780fe813b2004704d30011c0b14004702c30011c00e4004707250011c0dcc004706990011c023c004701310011c04740047048d0011c03cc0047004b0011c151c0047039d030140086115e0021842e8008605320021841180086101a002184088008606b6002182798008609a6002182ef800860bc200218155800860042002380d68008e0b76002382ba8008e076a048a8010c134c004302c50010c0f1c004302c30010c0dcc004304030010c103c004304e90010c1374004304d90010c142c004307250010c2174004302990010c22bc004304990010c01840043049d0010c208c004304c30010c1a64004305b10010c139c004302910010c1284004307f50010c04c402390005826980016058a0005816180016115e0005801c800160016000584178001610ba0005814c800160e4a000583e480016000a002180108008e00d60023800e8008e00ae002383df8008e0e6e002383de8008e0166002383ef8008e0da2030c8010c00140043000b0010c001c0043085d0010c1c94004304d30010c00840047089d0011c212c004707f303e540086000a00218005800860f92002184578008610ba0021814c800860e4a002184128008609d2002182798008606b6002182648008600420023839b8008e08f6002383c58008e088a00308010c11040f6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6b82b7801ae0b66006b8202801ae0966006b8258801ae0522006b814a801ae0fda006b8392801ae115e006b824c801ae00c2006b8161801ae0072006b8417801ae0806006b8144801ae0b0e006b814c801ae081e006b8270801ae09b6006b81b9801ae016e006b841c801ae09d2006b8279801ae09ea006b81ad801ae0346006b8232801ae1006006b81ae801ae089e006b8035802460bc60091803e8024601da009184208024605c600918288820f200fb0499003ec182c00fb0611003ec058400fb00710351401ae1072006b8274801ae09e6006b81ad801ae0806006b8207801ae09c2006b826d801ae058a006b81e3801ae0586006b81b9801ae02e6006b836c801ae1086006b8288820f2004704d30011c002c0047085d0011c001c004700050011c0b14004703c70011c0e8c0047045b0011c1f84004700210011c15bc004705b30011c1014004704b30011c12c4004707250011c22bc004704990011c0184004702c30011c00e40047082f0011c0a64004703730011c103c004704030011c208c0047080d0011c01ac00470023003ec10a400fb07ab003ec111c00fb007d0048c1d440123050f0048c1e34012304d90048c04c4012304dd0048c1afc012304e90048c0d74012304f30048c119406b5007d8269801f6000e007d8002801f6058a007d81e3801f60746007d822d801f60fc2007d842e801f60532007d8457801f60016007d8161801f60072007d8417801f60e4a007d824c801f600c2) (ReplayFast.packedGroup 1 0x6b8011801ae09a6006b8005801ae10ba006b8003801ae000a006b8162801ae078e006b81d1801ae08b6006b83f0801ae0042))))
def a11 : List (Nat × Nat) := [(2,0x3f81e00e404802000fe020), (16,0x7f03c01c80cf04f82000fe020), (17,0x7f03c01c80cf04001fc0a0020), (19,0x7f03c01c80e1068033c17e0ae054027c12206e), (38,0x69c0d283901a00cf04f8244098048), (53,0x7f03c01c80cf04001fc0c2020), (54,0x65f0d283901a00cf04f8244098048), (55,0x7423819bb8d8a17e07202000fe06e032017807c03b), (57,0x3f81e00ec07203801a00cf05f82e815c09f04882300c0051), (60,0x62207f03c01c80de067830015c09e03f81800bc020), (62,0x1d042800f506002000f607501f00c0052020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x497001ec0a24007b0587001ec196c007b01cb001ec162c007b0279001ec0704007b01cd001ec0a3c007b07e1001ec1264007b0551001ec0b0c007b0039001ec20bc007b0725001ec1a64007b051d001ec0dcc007b040f001ec1374007b04df001ec1364007b050b001ec1354007b0693001ec12e4007b078b001ec00fc007b0059001ec07f4007b01ad001ec0c74007b05bb001ec01a4007b003d0038c0ed400e303a50038c103400e303d10038c0f3c00e306170038c15b400e302b30038c03cc00e30581028b40166057e0059824c8016605320059834c801660a3a00598162801660746005982d880166064e005982e78016605020059803d8016602ae00598338801660bea0059825a8016600b2007181d6801c603560071828d801c60a9a05bc801fc09e4007f0725001fc134c007f02c5001fc0e8c007f0403001fc1aa4007f0345001fc1ab4007f0255001fc01c4007f00f5001fc15e4007f0617001fc048c007f03bd001fc00fc00f300a1003cc10f400f304b7003cc0ce400f30601003cc065c094d006b8222801ae0932006b8144801ae0532006b8162801ae078e006b81d1801ae0586006b81b9801ae081e006b8201801ae0c16006b8308801ae00e2006b8346801ae0d36006b8356801ae0daa006b8344801ae00f6006b8285801ae03fa006b8275801ae09ba04d8800fc134c003f085d000fc22bc003f000b000fc0b14003f02c3000fc00e4003f082f000fc0084003f0007000fc0014003f03a3000fc0f1c003f0455000fc1f84003f0403000fc125c003f065b000fc0a3c003f0029000fc00c4003f0465000fc0d74003f044f000fc0a64003f0289000fc161c003f01cb000fc0724003f058b000fc008c003f07cd000fc1114003f0725000fc0dcc003f040f000fc1274003f001f0035c1a3400d704dd0035c1a6c00d704d90035c1ab400d7050b0035c1b5400d70131035d400c6080600318207800c6098600318272800c609de00318162800c6078e00318161800c606e6003181ad800c6099600318279800c601b60031806f800c609d2003183a6800c609ba00318028800c609b2050a8014c134c005302c50014c0e8c005303c70014c0014005304550014c100c005304970014c00840053085d0014c0a640053000b0014c0b0c005308af0014c00e40053082f0014c001c005307e10014c196c0053028f0014c0a24005305870014c072c005301c90014c162c005300230014c1f34005304450014c1a640053051d0014c0dcc0053040f0014c00c4005304dd0014c137c005304d90014c142c005304d50014c1a4c005304b90014c0144005304650014c0d74005300290035c1cb400d706d50035c023c00d701730035c1ae400d705e50035c178c00d7045f0035c055400d703270035c1ff400d701fd0035c051406390051826a8014609720051814c80146080600518207801460986005182728014609de005181ad801460996005182798014608be005183618014609da005180fe8014609ce0051837380146011e04a08011c134c004704030011c0b14004703a30011c125c004708af0011c2174004702990011c1c940047040f0011c130c004704e50011c13bc004703c70011c0b0c004703730011c0abc004704870011c0144004700bb0011c10ac004700b10011c1b7c0047032f0011c0d04004704cb0011c13cc004701990011c065c004704e90011c10f40047040b0011c1374004701a90011c1364004705750011c142c0047024b0011c094c004704fd0011c1b84004706d50011c05540047017302f140086000a0021826980086058a0021816180086115e0021801c8008600160021841780086000e0021842e8008605320021839280086080600218207800860986002182728008609de002181e3800860746002181b98008608b6002183f080086093200218030800860042002382b78008e0b66002381488008e052a002382028008e0fda002382588008e09660023825d8008e09f2002380358008e004600798156801e6088e00798268801e6099e00798188801e605e200798227801e608ca00798421801e606b6007982f1801e609e60079803e801e609d2007983a2801e609ba00798247801e609b20079825c801e60a1604d48011c01ac00470023003cc134c00f3000b003cc217400f30007003cc001400f302c5003cc0f1c00f303a3003cc116c00f307e1003cc008400f3056f003cc16cc00f30405003cc12c400f30725003cc22bc00f30499003cc018400f302c3003cc00e400f3082f003cc100c00f30289003cc161c00f30299003cc1a6400f3051d003cc0dcc00f3040f003cc1eb400f30079005ac1d44016b02f1005ac143c016b0429005ac1254016b04d9005ac196c016b078d005ac1374016b01cd005ac072c016b0131005ac13a4016b04f3005ac0d6c016b0465005ac0d74016b044f005ac0274016b04a5005ac0bac016b00b50060c0284018304c70060c048c018302b30060c03cc018300f50060c145c0183068d0060c082c0183024502df40276058a009d81e3802760746009d822d802760806009d8214802760b16009d804e80306094e00c1810a80306032e00c1821680306043e040a804ec0a7c013b02c5004ec0f1c013b03a3004ec116c013b0403004ec10a4013b058b004ec16ac013b0601004ec087c013b048b004ec0654081500798035801e609a600798005801e610ba00798003801e6000a00798162801e6078e007981d1801e608b6007983f0801e60042007982b7801e60b6600798202801e6096200798148801e6052a007983f6801e603a600798392801e6115e0079824c801e600c200798161801e6007200798417801e6080600798144801e60b0e0079814c801e600f2009d82748027609e6009d81ad8027608ca009d81ae80276099e009d821480276092a009d832d802760052009d80e0802760392009d815f802760ac2009d8122802760af2009d8048802760bc6009d80b9802760db2009d842181e32012302bd0048c0554012305730048c0f4c09f9) (ReplayFast.packedGroup 3 0x6df0011c13cc004704e90011c137c004708390011c1b3405e1001f80108007e000a001f82698007e058a001f81618007e115e001f801c8007e0016001f84178007e000e001f82018007e0512001f81e38007e0b0e001f842e8007e0532001f81d18007e08aa001f824b8007e0fc2001f832d8007e051e001f80e58007e0392001f82c58007e0046001f83e68007e0052001f80188007e08ca001f81ae8007e089e001f800f800f600d6003d8047800f6011a003d8049800f60262003d801e800fe09d2003f8279800fe0992003f83c5800fe01b6003f806f800fe014a003f83a780c3a007b0465001ec0d74007b044f001ec1114007b04d3001ec0b14007b03a3001ec0f1c007b0455001ec100c007b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2382708008e09b60023834c8008e0a3a002381d18008e06e60023824c8008e00c200238011800a60852002983cb800a605c600298288800a609aa0029825c800a60d7a002981ae800a6089e0029835c800a6011e083a8011c1c94004708af0011c1264004700610011c134c0047001d0011c2174004702990011c103c004704030011c01140047) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x23800f8008e003a002380028008e058a002381618008e115e0023801c8008e105e002382018008e0512002381e38008e0b0e0023842e8008e0532002383928008e081e) (ReplayFast.packedGroup 0 0x8e09a6002380108008e0016))))))
def a12 : List (Nat × Nat) := [(15,0x3f81e00e404f82000fe020), (16,0x3f81e00e406782000fe020), (17,0x3f81e00e406002000fe020), (40,0xd605a60d2839019c0c005f827c10006e01800bc052020), (44,0xe065540d284e825c0fe07703b01c80de067030017e0ba05702a814009f04701fc0fa06e032013806002f), (72,0xd620dd05e02ec1640aa03f81f40f6054), (78,0x1a507603901c20d0067833412208c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4df000cc0d1c00330459000cc229400330447000cc110c00330353000cc002c0033027d000cc0344003307e1000cc0cdc003300bb000cc0024003300ed000c4002e09a6000b834c8002e0a2a000b82908002e089e000b83928002e0dc608b88002c001c000b04d30002c100c000b08af0002c0a24000b02c50002c0f1c000b05870002c0b0c000b00390002c00dc000b085d0002c0a64000b07250002c0e8c000b000b0002c20bc000b0005000fc0084003f0023000fc1f84003f0439000fc1c1c003f0029000fc017c003f07a7000fc0c34003f04e9000fc13cc003f0031000fc007c00ab00ad002ac02bc00ab04f5002ac131c00ab01a3002ac19a400ab05cd002ac199c00ab043d002ac102c00ab01cf002ac093c00ab03ab02ba4007e10ba001f814c8007e0016001f800f80156115e005583928015600520055802f8015605c6005582698015600420055800e80156061e005581628015605860055801c80156105e0055801b801560f4e005582748015609e6005581ad8015611160055839980156061a0055802a801c600f20071834c801c60a3a007181b9801c6024a0071840b801c602da00718326801c60be2007183ed817a20063030f0018c1c94006304d30018c0b14006303110018c1b7c10d900298269800a600420029800f800a600f200298002800a6004600298383800a6058a002981d1800a608060029821c800a6000e002983f0800a600160029800e800a60aa200298161800a6115e0029801c800a6105e00298144800a6078e002982c3800a610ba0029814c800a6081e00298014800c6006200718038801ee007a007b801f801ee09b2007b8034801ee09ba007b8055801ee025a007b80b7801ee09d2007b8035801ee099204f2803cc1cfc00f302ef0063401c609a600718201801c6115e00718144801c6058a007181e3801c60b0e00718003801c6000a00718010801c60046007183f0801c607460071821c801c60e0e00718014801c600620071801e801c600160071800f801c6003a007182a8801c605860071801c801c6105e0071842e801c6053200718392801c606e600718207801c6061a0071826f801c609c600718187801c608ae00718171801c60f1600718057801c609d20071826c801c6097200718399801c6111600718035801c6098e00718285801c602da00718334801c60a0600718328801c60be2007182f4801c60ca607fc801ec1c94007b04d3001ec100c007b040f001ec130c007b04e5001ec13bc007b02c5001ec0f1c007b03a3001ec0d6c007b04cb001ec02b4007b00af001ec13c4007b04f7001ec068c007b0669001ec199c007b05cd001ec10f4007b01cf001ec102c007b024f001ec0eac0ae900318014800c609a600318002800c6004600318383800c6004200318005800c6003e0031800e800c60aa200318162800c6058600318457800c6007200318417800c6000e00318201800c60512003181e3800c60b0e0031842e800c6053200318207800c60062003d801e801c60f820071801f801c609b20071826e801c609d200718279801c6099200718034801c6015600718096801c602de00718156801ae0e4a006b83648179200d304d30034c100c00d3040f0034c136400d304dd0034c0a2400d302990034c1c9400d306990034c147400d306e70034c1a2c00d301ef02624011609a6004581628011605860045801c801160e4a0045834c801160a3a0045805580116025a004580b780116102e048c801fc1194007f035d001fc0b14007f02c3001fc00e4007f0699001fc1474007f03c7001fc0dcc007f050b001fc143c007f04d5001fc1a4c007f07df001fc12e40d71003d8457800f610ba003d814c800f60e4a003d8269800f6058a003d81e3800f60746003d8207800f60806003d826f800f6061e003d8171800f601ce003d8274800f60e66003d80d1800f6023a003d8246800f601ee003d815b800f60cce04c68018c00a4006300230018c134c006300210018c002c0063001f0018c0074006302c50018c0b0c006308af0018c00e40063082f0018c001c0063085d0018c0a64006304030018c103c006304c30018c1394006304ef0018c1a640063051d0018c0f1c006303730018c0d6c006304cb0018c13cc006304e90018c1374006304df0018c1364006307c10018c142c0063050f0018c0ab4006304d50018c1a4c006307830018c12e40063035d0018c1ae40063005d0018c02ac006306650018c17c4006307db02f4400a609a600298002800a6004600298383800a6058a002981d1800a608060029821c800a6000e002983f0800a6004200298005800a6003e0029800e800a6058600298457800a6007200298417800a60512002981e3800a60b0e0029842e800a6053200298392800a6081e00298261800a609ca00298277800a606e600298014800c60686003181a4800c605e200318267800c6097600318063800c608ca003183c1800c606b600318215800c6015e00318279800c6034600318199800c609d2003182db800c60b9a0031826e800c6033200318205800c609b20031821e800c6075600318285800c603d6003182ba800c60c4200318440800c60496003181a8800c602da003183ea813ea005304d30014c0014005300230014c1c1c005302c50014c0e8c005304030014c10e4005300210014c002c0053001f0014c0074005302c30014c22bc005300390014c20bc0053085d0014c0a64005307250014c103c005304c30014c1394005304ef0014c00a4006307dd0018c02c4006303410018c132c006302ed0018c1f7c0da100298010800a6090e00298011800a609a600298005800a6003e0029800e800a6058a00298161800a6115e0029801c800a6105e0029842e800a6053200298392800a601b20029808e800a6009600298014800c6105600318408800c602de003183f5800c60bfe02e28014c0074005304030014c103c005304c30014c1394005304ef0014c132c005306630014c19840053074d0014c1d3c0053005d0014c02ac1035) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f81b98007e0806001f82078007e0d32001f80028007e0a2a001f82908007e089e001f81ae8007e08ca001f81ad8007e09e6001f82748007e09ba001f826c8007e0a16001f826a8007e0972001f80038007e115e001f842e8007e0532001f83928007e05c2001f83718007e0016001f80318007e0886001f84528007e062e001f821b81f12003304d3000cc1a6400330005000cc145400330521000cc113c0033035d000cc11940033035b000cc13cc003304e9000cc0b14003302c3000cc22bc00330039000cc100c0033040f000cc130c003304e5000cc13bc0033034d000cc12ec003304f9000cc144c00330007000cc0a2400330725000cc0f1c003303a3000cc0ae40033069d000cc21240033) (ReplayFast.packedGroup 2 0x4307250010c134c004302c50010c0f1c004303a30010c116c004307e10010c1264004300610010c113c0043035d0010c11940043035b0010c04740043048d0010c03dc004300f30010c0134004300fb03584007e0032001f82698007e058a001f81e38007e0586))))
def a13 : List (Nat × Nat) := [(2,0x1fc0f007202000fe020), (5,0x3f81e00e004f02400fc020), (12,0x1fc0f007202000de020), (15,0x7f03c01c80e00678240100020), (16,0x74038b85c01e00e4068033c13e09104001b80a0029), (30,0x1ac01e00e106803381600ad050024411e051), (31,0xd625d00d2839013c08003f81b807c03001780a404000e), (34,0x6b109783c01c808003f81b80bc054028013c05200e), (52,0x174425c0f0072030417e06e01800bc05200e), (53,0xc4617e0b805381e00ee07082b412208003f81b80bc04f01f00c005200e), (60,0x34a0fe06702780fe05f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2990011c1a64004704e30011c0c3c0047030d0011c1364004705370011c00d4004700a70011c17c4004705e90011c17dc0047038d03ed4008609a60021842e80086115e00218003800860e4a002180028008603060021808780086030e002180c28008603120021824c8008600320021814c800860806002182678008606a2002181a780086111a0021835380086051a0021802f800860592002183d2800860ab60462800cc0a6400330403000cc0024003300190010c0d440043034f0010c2234004302dd0010c1a9c0043028d0010c019c0043055b016440066058a001981d180066080600198223800660c46001983b380d52001302c50004c0f1c001303a30004c116c0fc1000580038001609a60005820180016115e0005814480016058a000581e3800160b0e000581618001600720005842e8001605320005839280016081e000582618001609ca00058277800160746000581b9800160d3200058002800260a2a000981a6800260a420009825d80026089e0009827c8002606ba000982898002608ca000981ad8002609e6000982748002609ba0009826c800260a160009800c800260012002181a380086004200238011800c605ee0031839f800c60fde00318388800c6015200318094800c60052003183de800c6085200318451800c6062e00318366800c60fc200318383800f2005304d30014c0b14005303c70014c0b0c005303730014c100c0053040f0014c113c0053035d0014c11940053035b0014c13cc005304e90014c1374005304d90014c142c005304d50014c12e4005307250014c213c0919002380108008e000a002380048008e068e0023800c8008e09a6002381628008e078e002381618008e06e6002382018008e081e0023834c8008e0a2a002382908008e089e002381ae8008e08ca002381ad8008e09e6002382748008e09ba0023826c8008e0a160023826a8008e0972002384578008e0072002382618008e09ca002382778008e069a0023825d8008e09f2002382898008e0a020023828f8008e000e0023842e8008e0532002383928008e07460023844e8008e08620023824c8008e00c2002380288008e0eaa0023826f8008e0112002384518008e05c2002383de8008e090a07208010c0014004300090010c0d1c004300190010c134c004302c50010c0f1c004302c30010c0dcc004304030010c103c004306990010c1454004305210010c113c0043035d0010c11940043035b0010c13cc004304e90010c1374004304d90010c142c004304d50010c12e4004308af0010c00e4004304c30010c1394004304ef0010c0d34004304bb0010c13e4004305130010c2174004302990010c1c94004303530010c02c4004300210011c0bdc0047073f0011c1fbc004707110011c211c004700a90011c213c091900218002800860012002181a3800860e4a002181a98008601620021800c8008609a60021816280086078e002181618008606e60021820180086081e0021834c800860a2a0021829080086089e002181ae8008608ca002181ad8008609e6002182748008609ba0021826c800860a160021800380086115e0021842e800860746002184258008608aa0021824b800860fc20021832d800861146002181478008600a203168004c0064001304d30004c0b14001303c70004c0b0c001303730004c100c0013040f0004c1a64001300050004c1454001305210004c113c0013035d0004c11940013035b0004c13cc001304e90004c1374001304d90004c142c001304d50004c12e4001308af0004c00e4001304c30004c1394001304ef0004c0d34001304bb0004c13e4001305130004c14040013051f0004c001c001302890004c161c001300370004c2174001302990004c1c94001303a30004c0024004304470010c2294004303170010c1e9c004300210011c10a40047076f0011c009c0047070b0011c1d54004702f70011c0734004701cb0011c023c004701310011c123c0047009d0011c17fc004708550011c0cfc0047004b0011c0284024500218269800860d3200218002800860a2a0021829080086089e002181ae8008608ca002181ad8008609e60021827480086058a0021816180086115e0021801b80086000e0021800480086088e00218452800860f4e0021818b800860032002181e38008606e60021820180086081e0021826e8008609b2002182858008609aa0021825c800860072002182618008609ca0021827780086069a0021825d8008609f200218289800860512002182c38008610ba0021814c800860e4a002181d18008605c20021821b800860e02002183e2800860d8a0021805c80086017a0021844e80086087600218311800860ece0021819f80086066e0021832f8008605ee002183818008606ae002181ac80086040a00218101800860ee2002182588008601ea002183758008600b6002180968008602460021815b8008601f200218358800860a32002181588008600820021810e800860aca0021800f800860b86002181f98008607ea002183bd800860b460021821f8008604f60021811f800860bd60021813c81bba003f02b1000fc0a6c003f0209000fc14ac003f037f027f4002600320009826980026058a000981e3800260586000981b980026080600098207800260d3200098002800260a2a0009829080026089e000981ae8002608ca000981ad8002609e6000982748002609ba0009826c800260a160009826a80026097200098457800260072000982618002609ca0009827780026069a0009825d8002609f200098289800260a020009828f80026000e000981448002610ba0009814c800260e4a000981d18002606a60009800f8002604fa0009822d800260fc20009824c8002600c2000983aa8002601da00098045800260262000980108002605ee00098389800260e1e000982478002609be000982108002601a2000980048008e017603368010c113c0043035d0010c11940043035b0010c1c94004304d30010c0084004700b70011c02ec0099) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3381d1800ce09320033821d800ce004600338451800ce0e0e00338018800ce00be0033842e800ce030e00338161800ce007200338442800ce113a00338231800ce021e0033800c800ce053200338207800ce098600338272800ce09de003381b9800ce08ca003383d2800ce06b600338265800ce096200338259800ce09e6003381bb800ce0eb200338274800ce09760033826e800ce09f20033826c800ce0a2600338285800ce11020033802e800ce015207ce8018c100c006302c50018c0e8c006304990018c10ec006303150018c07b40065002382698008e10ba002384578008e000e002383928008e000a002380c18008e021e002380c38008e030a002380c48008e09320023800c8008e00420023844e8008e00f2002382318008e0806002381628008e07460023821d8008e0582002381448008e078e002382c38008e0532002381618008e06e6002382078008e09c20023826d8008e0a1a0023826b8008e0e720023845f8008e06ba002382278008e0d1e002383468008e03da002383538008e009e002381478008e08ea00238011800c60dd60031802e800c600b600318055800c60be2003182f4800c60a6e0031826c800c609ba00318274800c609e600318264800c60bfa003182fb800c606ce003181c1800c6071a003181b681222004704d30011c0b14004703c70011c0b0c004703730011c100c0047040f0011c1384004704db0011c1434004704d70011c1ce4004708af0011c21740047) (ReplayFast.packedGroup 1 0xce115e00338392800ce09a600338201800ce051200338162800ce078e003382c3800ce000a00338160800ce0306003380c4800ce030a00338010800ce000e))))
def a14 : List (Nat × Nat) := [(2,0xfe0780390100020), (4,0x34a0e4068033c182091), (12,0x1a5072034019e0c105f81fc0f80780370180052020), (15,0x1bb8d8a12f067832418e06e034019c0be026), (16,0x1fc0f007203800fe020), (17,0x3f81e00e404801fc0a0020), (20,0x74038b9b142e014e07802000dc05e028013c05200e), (24,0x6942000e407082c015c0ad03e01e008002e), (25,0x1bb81fc0f007201fc0a0020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1980b5800660032002180c4800860932002182ad800860a920021822e8008605f2002183a081ad200330403000cc103c003302c5000cc0b0c00330037000cc1074003304c1000cc1374003304e9000cc13cc0033035b000cc0f94003304b1000cc0b24003303c7000cc0dcc00330289000cc11fc0033050b000cc12bc003304b9000cc0bfc00330299000cc1f4c0033055b000cc15240033045d000cc1d040d41000b82698002e058a000b81618002e115e000b801b8002e000a000b820e8002e059a000b81f28002e0962000b81648002e078e000b81b98002e0512000b823f8002e0a16000b82578002e0972000b842e8002e0e4a000b82018002e0a6e000b82338002e10c6000b821b80be2000f04d30003c100c000f040f0003c0b14000f02c30003c22bc000f00370003c0014000f041d0003c1304000f04dd0003c13a4000f04f30003c0f9c000f03e10003c0a24000f07250003c1f64000f00070005c002c003302a3000cc02dc003300bb000cc11c4003302fb000cc1b7c003302c5000cc0f1c003303a3000cc186c0033040b000cc06740033021f024f4002e000e000b813e8002e0e4a000b80028002e07ba000b81ed8002e09a6000b81628002e0586000b84578002e006e000b820e8002e0606000b834c8002e0a3a000b82018002e081e000b82608002e09ba000b82748002e09e6000b81ad8002e08ca000b81ae8002e06be000b82008002e07ca000b82588002e0592000b842e8002e10b2000b82ad8002e0a92000b822e8002e05f2000b802f8216a000f04d30003c0b14000f02c30003c22bc000f00370003c0014000f041d0003c0c0c000f07250003c061c000f03dd0003c0f6c000f06990003c1474000f04030003c103c000f04c10003c1374000f04e90003c13cc000f035b0003c1194000f035d0003c0d7c000f04010003c0f94000f04b10003c0b24000f02890003c12bc000f04b90003c11fc000f085d0003c0a64000f02cd0003c02fc000f00630003c2164000f08570003c0474000f055b0003c1524000f004b0003c1174000f05370003c0be4000f07410003c016c0bfd000584578001605120005842e8001609a60005820180016081e000582618001609ca0005827780016058a000581e38001607460005834c800160b0e0005800380016000a000b800c8002e0a2a000b81a68002e0a42000b825d8002e089e000b81ae8002e08ca000b8005800860042003381a3800ce00460033817b800ce0066003983de800e6085200398451800e6062e003983d9800e60fc200398383800f2006700190019c0084006703470019c134c006702c50019c0f1c006702c30019c0dcc006704030019c103c006706990019c1454006705210019c113c0067035d0019c11940067035b0019c13cc006704e90019c1374006704d90019c142c0067085d0019c0a64006704c30019c1394006704ef0019c0d34006704bb0019c001c006700050019c002c006700230019c0bdc006707ef0019c1c44006700a90019c0174006700350019c1cfc006707250019c22bc006700390019c13e4006705130019c2124006704d50019c12e4006703a30019c14dc006707050019c10a4006708a3026f4008e0582002383928008e09a6002381628008e0746002382018008e113a002382188008e088a0023824c8008e0d360023834b8106a0043000b0010c134c004302c50010c0f1c004302c30010c0dcc004304030010c103c004306990010c0064004305150010c14840043044f0010c0d74004304650010c0d6c004304f30010c13a4004304dd0010c13640043050b0010c1354004304b90010c22bc004300390010c130c004304e50010c13bc0043034d0010c12ec004304f90010c144c004300050010c0b04004300070010c00dc0043085d0010c0a64004307250010c0e8c004304470010c2294004303170010c1e9c0043069d0010c008c004302e10010c10dc004300210019c1d4c006700b90019c02f4006704990019c10ec0cbd002382238008e0582002383928008e09a6002381628008e0746002382018008e0852002383b78008e0d360023834b8008e083604988010c134c004306990010c1c94004302c50010c0b0c004308af0010c00e4004304030010c103c004304c30010c1394004304ef0010c00640043034d0010c12ec004304f90010c144c004300070010c002c004304470010c2294004303170010c1a74004305150010c14840043044f0010c0d74004304650010c0d6c004304f30010c13a4004300370010c1e9c004303c70010c0dcc004304dd0010c13640043050b0010c1354004304b90010c0014004302c10010c2174004302990010c0e8c004304370010c0444004307530010c12c4004304990010c10ec0929000b82698002e0d32000b800c8002e0a2a000b82908002e089e000b81ae8002e08ca000b81ad8002e09e6000b82748002e000a000b80038002e058a000b81618002e115e000b801b8002e10ba000b814c8002e0e4a000b82018002e08e6000b81a98002e0136000b81648002e0ab6000b82a48002e05ee000b800580086062e002183d38008600120021835281e9200330005000cc0b0400330007000cc134c00330403000cc22bc00330289000cc0b14003303c7000cc161c0033085d000cc0a6400330725000cc0e8c00330183000cc06240033010f000cc061c00330185000cc1264003300190010c00840047089d0011c10ec004704630011c01e4004700230019c0464006700330020c1f84008307070020c00f4008304650020c0d740083044f0020c1a3c008301ed0027400ce0e4a00338269800ce058a003381d1800ce080600338393800ce06ba00338227800ce0d1e00338346800ce0f3e003383d1810f2004704d30011c100c004702c50011c0e8c004707250011c0014004701890011c1264004700210011c10ec004701850011c060c004702c10011c22bc004702890011c0f1c004705870011c008c006707070019c00cc0083035d0020c113c0083068f0020c07b4009d) (ReplayFast.packedGroup 3 0x85d000cc0a6400330499000cc225400330061000cc1274003307d3000cc0c0400330131000cc12340033011d000cc03dc003300f3000cc0bec00330469000cc08f400330243000cc108c003300f9000cc19640033058f000cc11c400330695000cc1ab4003301a7000cc09340c91000b83928002e000a000b81ee8002e07b6000b82698002e058a000b81618002e115e000b801b8002e083a000b81818002e0d32000b828e8002e0806000b82078002e0982000b826e8002e09d2000b82798002e06b6000b82328002e06ba000b81af8002e0802000b81f28002e0962000b81648002e0512000b82578002e0972000b842e8002e0532000b81668002e00c6000b800580066006a0019802d800660112))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x27d000cc1c9400330005000cc0f74003303db000cc0b0c003308af000cc00dc0033041d000cc0c0c00330699000cc14740033040f000cc1304003304dd000cc13a4003304f3000cc0d6c00330465000cc0d740033035f000cc10040033044f000cc0f1c00330373000cc0a240033047f000cc142c003303e5000cc12c4003303e7000cc0f840033) (ReplayFast.packedGroup 0 0x5c134c001702c50005c0e8c001704030005c001c0017000b000cc10a40033))))
def a15 : List (Nat × Nat) := [(2,0x7f03c01c8020), (3,0x7f03c01c0020), (5,0x1fc0f006002000a0020), (17,0x3c01c80e106802fc13e081)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3822b8000e0972000381678000e09a6000383fb8000e058a000381d18000e0b2a000381848000e044e000382e28000e041a000381088000e07e20003821f8000e096e000383218000e0006003980ef800e60afa003982bd800e607660596801bc0af4006f0465001bc0d74006f0725001bc134c006f0699001bc1474006f03df001bc09ac006f0517001bc13f4006f0393001bc033c006f011b001bc05a40c0d00358269800d608060035815c800d6001600358207800d609be00358274800d609e6003581ad800d6059e00358188800d6061e00358164800d6058a003581e3800d60896003583ff800d60e2a00358150800d60cae003583fb800d604de003582dc800d6000e00358109800d60456003582e2800d606160035800c800d6006600358208800d604c600358130800d6095a0035821f800d607b2003582bf800d60c52003581d98122a006707250019c04040067029d0019c11940067035d0019c134c006702c50019c0b0c0067003b0019c1a640067051d0019c0f7c006702230019c145c006704fd0019c0e4c006700cd0019c046c006701350320400660516001981fd80066075e05848003c112c000f04d30003c0b14000f03c70003c1ffc000f07150003c09bc000f05b90003c0a84000f06570003c1654000f0007000cc089c003305c5000cc0fbc00330411000cc097c0b79000b82698002e058a000b81e38002e0896000b83ff8002e0e2a000b81508002e0cae000b83fb8002e0806000b82c38002e0e2e000b80da8002e035e000b80d98002e036e000b82cd8002e108a000b80058006609620019800c800ce0042003382b1800ce04ce00338134800ce0b72003382da800ce0ff6003381fc800ce0b2a003382ae81c62004304d30010c1acc0043026f0010c09cc004302710010c16e4004308090010c1654004307fb0010c0eec004303cb02ab4006609660019825880066058a001981e380066074600198201800660586001983e8800660c5a001980de8006603ca0019830e8102a001704d30005c112c001707f70005c1ffc001704030005c0b14001703c70005c161c001707170005c06bc0017059b0005c2114001707150005c0a84001706570005c0b240017000b000cc158c00330267000cc16e4003303f9000cc079c00330411000cc157400330483000cc187c00330809000cc082c0b29000b83ff8002e09a6000b82018002e058a000b81e38002e0b0e000b838b8002e035e000b82cd8002e036e000b80da8002e0896000b838a8002e0542000b832b8002e0fee000b83598002e04de000b82dc8002e000e000b83fd8002e0776000b81e58155a000f044b0003c134c000f02c50003c0f1c000f07ff0003c1c54000f026f0003c16e4000f06b30003c1bb4000f02a10003c195c000f03a30003c100c000f05950003c193c000f02270003c102c000f05c50003c0e9c000f02110003c083c000f06770003c15fc000f04110003c10fc000f05d10003c1014000f025f0003c0f4c000f05ad0240400160e4a00058269800160d320005828e80016081e0005820180016058a000581618001610ba0005814c80016115e0005814480016006e000580028001e07b6000781ee8001e07c60007820e8001e07c2000781f28001e05fe000781818001e0982000782578001e09620007826e8001e0972000781648001e09d2000782798001e06b6000782328001e06ba000781af8001e08020007800c8001e000e000b82ad8002e0a92000b822e8002e05f2000b802f8002e091e000b83ef81ad2000f085d0003c22bc000f02890003c134c000f02c50003c0b0c000f00370003c0014000f03e30003c1074000f03e10003c0f94000f03030003c0064000f00070005c1c94001703dd0005c0f6c001706990005c1474001704030005c103c001704c10005c1374001704e90005c13cc0017035b0005c11940017035d0005c0d7c001704010005c0f1c001703730005c11fc0017050b0005c12c4001702ff0005c0a64001704990005c0184001707d30005c002c004302cd0010c00840067045d0019c1f5c0067073503574008609a6002181628008605860021845780086006e0021800280086083a0021800580086059a00218392800860932002180308008610ba002181448008607c6002181f08008607ca00218181800860032002180038008607ba002181ed800860d320021828e800860806002182078008609820021826e8008609d2002182798008606b6002182328008606ba002181af80086080200218258800860592002181e38008606e60021823f800860a16002182578008609720021814c8008610c60021844b8008605f20021817e8008608be06b68005c2174001702990005c134c001702c50005c0f1c001702c30005c0dcc001708af0005c0a24001700050005c10740017047f0005c142c001700370005c0f8c001703e10005c0f94001703030005c0064001704b10005c1c94001704990005c0184001707d30005c002c004302a30010c001c004303dd0010c0f6c004306990010c1474004304030010c103c004304c10010c1374004304e90010c13cc0043035b0010c11940043035d0010c0d7c004304010010c12bc004304b90010c0bfc004300b30010c02e4004300bd0010c1324004304710010c0bec004307ff0010c229c0043045d0010c10d40d5d0019826980066096200198164800660e4a00198201800660582001980c1800660312001980c2800660d2a0019824c8006606020019831380066095a001980f48006603c605708005c1c94001700050005c0f74001703db0005c134c001702c50005c0b0c001708af0005c00dc0017041d0005c0c0c001706990005c1474001704030005c103c001704c10005c1374001704e90005c13cc0017035b0005c11940017035d0005c0d7c001704010005c0f94001704b10005c0b24001702890005c12bc001704b90005c0bfc0017085d0005c0a640017000b000cc156c00330549000cc1174003302f9000cc017c0033048f000cc1f7c0d69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x873001dc02140077008303be400e6058e0039814c800e6093200398392800e609a600398161800e606e60039834c800e6081e00398162800e600760039801a800e6020e00398085800e6010a00398041800e60a82059e801ac134c006b02c5001ac0b0c006b003b001ac0ae4006b000b001ac128c006b03c7001ac112c006b07ff001ac1c54006b02a1001ac195c006b0403001ac161c006b0499001ac1c94006b040f001ac137c006b030f001ac0c44006b04e9001ac13cc006b035b001ac00d400730563001cc0c5400730267001cc01fc007300ff001cc16e400730037001cc10440073025b001cc000c00730213001cc171400730581001cc0f5c007301b1001cc10fc0073024103774000e04b6) (ReplayFast.packedGroup 2 0x3b83ff800ee09a6003b8162800ee078e003b8150800ee0cae003b8113800ee0b8a003b838a800ee0d66003b8137800ee04e6003b8138800ee0cee003b8404800ee0e1a003b813d800ee0786003b81d481682007302b9001cc0a640073000b001cc1264007304d3001cc00e40077))))
def a16 : List (Nat × Nat) := [(1,0x3ec1f20f607803b81ce0e006f034419e0c805f02c015c0a904f824011c02e), (2,0x3f81e0020), (3,0x3660ff07e83c01dc0e4070033c1900c005f02b013e090), (5,0x7f83c01dc0e4070033c1800be05782b013e090), (12,0x6582b81580ab), (16,0x10107f83f41ea0f007703a01c80e006f034419e0be0508240118088), (25,0x35883c01d60e4067833019608003781840a805002680c005a011), (26,0x1b307f83c01c80e0067830017c0ac04f824010006f02800c005c02d), (27,0x35883fc1f60f0075839010007d03781b00c806102a0140078030), (28,0xd983fc1e00e4070033c1800ac04f824010006f02800fc060028), (29,0x3fc1fa0f507803b81c80e006f033c19a0c005f02b0142090)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x591002ac160c00ab0207002a4016e058a005b81e38016e0806005b83188016e0c5e04ac802ac0b1400ab03c7002ac100c00ab06b3002ac1c7c00ab026f002ac16e400ab004b002ac104400ab03ef002ac098400ab05a5002ac0eec0aad004b812f8012e037e004b81fd8012e095a004b82488012e04ca004b8124810fa008307250020c134c008304030020c103c008304c30020c1394008304ef0020c1a640083051d0020c0b14008303c70020c0b0c008303730020c0d6c008304cb0020c13cc008306d70020c13a40083035d0020c1374008304d90020c142c008304d50020c1a4c008304bd0020c12ec008304f90020c144c008304d10020c2124008307230346400e605320039815c800e6000a00398392800e609a600398161800e606e60039834c800e6081e00398005800e6007200418259801060722004180208012e10e6004b82d38012e020e004b8085814fa008304d30020c0b0c008300050020c00e4008304b30020c0e44008304030020c103c008304c30020c1394008304ef0020c0ddc008304bb0020c13e4008305130020c12c4008302c50020c0f1c0083044b0020c0a64008307ff0020c1c54008307f70020c0ae4008304990020c1c94008306990020c1474008303a30020c0dcc008300410025c1a14009701070025c042c009700850025c020c0097035d0025c13440097053d0025c150c009706b10025c11940097035b0025c13cc009704e90025c139c009704dd0025c13640097050b0025c21ec009700e50025c028c009700890025c049c0097004b002ac158c00ab068f002ac0aec00ab0267002ac01fc00ab05b9002ac182400ab026d002ac105400ab036f002ac102409f5004b82698012e058a004b81e38012e0586004b81b98012e0806004b82078012e09e6004b82748012e09ba004b826c8012e0a16004b826a8012e097a004b83ff8012e0542004b832b8012e0e4a004b82618012e09ca004b815f8012e0076004b83518012e09e2004b808081fe2008304d30020c0b0c008303910020c0ddc008302b90020c0a640083000b0020c0b14008303c70020c112c008307ff0020c1c54008302a10020c195c008304030020c161c008304990020c103c008304df0020c0c44008302cf0020c13a4008304f30020c0d6c008300370020c084c0083022b0020c17140083030b0020c0064008300330020c10440083025d0020c0104009705630025c099c009702690025c1604009701b103fd4010605320041820180106058a004181618010604de0041813a801060b720041813180106060a00418316801060102004182b480c1a006f04d3001bc100c006f02b9001bc002c006f040f001bc137c006f04e9001bc13cc006f035b001bc0c44006f04a3001bc0b14006f03c7001bc112c006f07ff001bc1c54006f02a1001bc195c006f07f7001bc161c006f0499001bc1c94006f0595001bc00ec006f0563001bc0c54006f0267001bc01fc006f00ff001bc16e4006f00370020c000c0821) (ReplayFast.packedGroup 0 0x5d808d8017604c6005d80a8801760c7604ec802ac134c00ab))
def a17 : List (Nat × Nat) := [(27,0x7f83d41e00e4070033c1900c005f02b013e09004001bc0c805402800c005c02d), (28,0x3c01c80e0067830015809f04802000de05001f80c0050020), (32,0x6b007c03c01c80e0067024010006f0320140060020), (37,0x3fc1fa0f707583341880b405982bc15608c), (42,0x1fe0fd07803b81d00e407003781a20ce05f02cc15e0ab0508240118088), (45,0x6942000ff077039016609f), (46,0x32f18841fe0f7078039c10007903b01c40d806802c0140082030)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s18 := by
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
  exact h18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1123 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1123 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1123 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1123 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1123 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1123 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1123 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1123 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1123 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1123 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1123 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1123 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1123 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1123 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1123 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1123 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1123 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1123 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1123 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1123 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1123 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1123 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1123 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1123 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1123 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1123 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1123 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1123 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1123 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1123 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1123 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1123 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1123 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1123 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1123 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1123 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1123 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1123 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1123 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1123 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1123 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1123 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1123 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1123 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1123 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1123 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1123 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1123 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1123 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1123 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1123 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1123 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1123 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1123 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1123 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1123 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1123 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1123 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1123 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1123 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1123 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1123 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1123 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 9, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1123 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4041) : outRef i%2≠0 → outRef i/2<1123 ∧ newAt (outRef i/2)=i := by
  by_cases he0_32 : i<2048
  · by_cases he0_16 : i<1024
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
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
    · by_cases he16_24 : i<1536
      · by_cases he16_20 : i<1280
        · by_cases he16_18 : i<1152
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
            · have h := routePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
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
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
      · by_cases he24_28 : i<1792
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
            · have h := routePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
        · by_cases he28_30 : i<1920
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
            · have h := routePg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
  · by_cases he32_48 : i<3072
    · by_cases he32_40 : i<2560
      · by_cases he32_36 : i<2304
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
      · by_cases he40_44 : i<2816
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
            · have h := routePg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
    · by_cases he48_56 : i<3584
      · by_cases he48_52 : i<3328
        · by_cases he48_50 : i<3200
          · by_cases he48_49 : i<3136
            · have h := routePg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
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
            · have h := routePg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4041 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4041 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4041 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4041 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4041 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4041 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4041 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4041 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4041 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4041 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4041 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4041 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4041 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4041 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4041 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4041 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4041 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 35, newAt (1088+i.val)<4041 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1123) : newAt i<4041 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_9 : i<576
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
