import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x9f84b4142c53e09c02743688d8e3684d8d110c1491104148110043d13684db04244d604184d5368043b02ec43902e843810b847111c806f11ac06d11a844410f0437362c3150c58101040030e0c340fd0ab00630a8c2a2018005603dc1fa051013a04e40e603940ac02ac04a0114044 else 0x1b106c31bc86f11b00e0836a0d941bd4114044c6d61b4c07701d80751a60dfb376cdc03694d910de03790df85410e1437a0dfc5420e0854417383360ce85110cd46100ce050f369031e163c31d137431f163858d0bac2f112e42ea0bb85cc0bb44b7368c5cb16302b411d02b6162456f) else (if page < 3 then 0x3664e2c38306261fe8855185861818647961fd0e2b382c5f317e07e821487dd388ce0a36a8d961cb456b15a8569372cdb714506fc1be84bc12ec6ce12e84c01b307d73888e0936a4d951e6871e1c8079b0d0833d1be03401e3c6f61e142fa0bd46ca0be07771b202840a202870a28289 else 0x3094b9d2e5ca3728fcb992e089e02e009df2df8b7d2df0b7b2f289ae2f449ad2f309aa2f2c9752de89742de09732dd8b7325c8b722dc4b9b24bcb9124b0b90114ca272b78ad72b58a982a34a8b2a289db27549d32640968259490a241c906198466219a07bc19a466f38c4e263834dad)) else (if page < 6 then (if page < 5 then 0x345cb0b3410d0334e4ac83390d2429d4a7829dccd93328cfe33b4cea26dc9b633cc9b333b0ceb33149363338933331ccc632dcc992c7cc032c9cc053134b293018c4f31d4b032facafd2fa8afc31c4b012fa4ae62f54c2c2f50c2a2b90bd32b04bbf2aecac0312cabf2ef0c502e80a99 else 0x15f851e13904c311f43e70e5c3430c902fc0af0291085c15304580c4354cca932b8caf3600d49352cd753528d4c3534c883224c8b3234d4535c8d8231e8c7c34f4c7d34f8d6f3198d3435a4c6835f8c543158d2a3154c5734acd642fbcbed2fccbc02f14b4e3464b4b34bcd152d30d40) else (if page < 7 then 0x17f05fb17e85c617005b514b852c13e84f913dc4f513cc4f213c04ef13b04e9127449c125c4951248491123c48a0d7423908d423208c022f08b822a08a4225089044730745822dc042d221488321f086f21b485a201c7fc1fd47eb1f787a71e8078b1dfc7481b786a718f462c17e45df else 0x1b706db1fc047911ec6a51a907d81f5845111406d80aec77a1a882b91a8476a10201460c441420bcc0b80b880e903900590150049010ce4f392887020288091ecc7b21ea876d1db07681d9c7081c1c7061c0c7021bfc6e71b986e31b806df1adc6b61ac86b01ab86ad181c60218045fd))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2f6ccf835b8bda35b0d6a2e8cba62e94cd4358cba43580d5e3584aed2ba8cf62bb0d3b33d4aeb34e8cf434e0aa63348aa5349ccd12a90d25348cd262d90b042770afb2be49da2b68ad825c0ab82ad896e2a3ca8c2acc99f267099b2644929247891b246090b2420904239490f1b744e2 else 0xb54c5b3930c9108448a912ac8ad23208a7236820b3944c832b401c522acc732cb48aa236cd0d2134d213438d4823088c423388ba30cc84c07fc17707ec0281d188bb1590b532d54b611780bb21a00b38002c96c0b5077230705d02d885af2218a0c0ef098531382b730fc8a82f64bdc) else (if page < 11 then 0x1e34e4d1afce481bc0e4916c460d391c60c391859c166c4a2390c4ff3908e3e38fcd7621a87b71ee07101c4459d092424a1d88e3c00cc0d72144d7a30786bd1c3ccb60e6839c0e8c2d919708b130c489e09b48a214609cb0828b5612f4aa80808acb31fc376182c9460e04b52208c4a5 else 0x2b34bc7195865a196c6582ebcc9f2aacbe30284c003114ab02ac88ff2bd8ad4262cb14260c8e92fe8af331acc6f31b0bd827605800fb42bf1d6475100284cb0c103090a74120047011d047c087022008b03680382020842210c7c11fb47c01f548821f0c406101432b0cb02e121e8775)) else (if page < 14 then (if page < 13 then 0x286ccc326309582f20d47324cc952b38af22f74af024f4b8e2944aef19546572b4c43226c89c604cc132160c93a2408a13283809d29489c927389cc24f0b4f1344bdf3168b8f2e34c983250a7f27d4a852538a842514b3b2cfcb3c3170c5d3204d132cf89c03258c8234fc64c34b0466 else 0x17548b62454b192c6845223008bd2ddc865193c9131944535032c35602545e717943b1033c3b50edc3af18781c1070812707c869407d04ed070c3000c0818c01ec081061018618c06310f003c10efc3bd046407d0ef88880a544ee119caca2f849f62544acf24e4c5131dc9111950a87) else (if page < 15 then 0xcbc87b05e482b2138718214c19f1998551079419a079000123303a50ed0624229477305ec87921a43b617c448005cca2c247c44b0564644190c87631085c2013c1bf016c89f1c2423c0d5c1cf224470b23509982f7819c0c5c8972260a052284892232488f1a582de30b8252146864b else (if page < 16 then 0x14fc08e06741a12c84280282028d2090a6f0dac36a2ca015b282815c05882560e741650cc028b218c611046c9bd2564a3419401d4074c0a218701ca194c1cb1214222123064e2cbcca50f98b5a30b436d0e781d12d604b2066c4b00748c921f4cb590680509217454814203a23604171 else 0xe55075c3d1197c3ba0f08a09281c1df0e5425b18d08152c6c5162cc4b30)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xe0437d3a0821c0668cb00f707640a8cb5d1618b90164074e081c17e31f03db2e184f91fd45870124e820e0037c0910bba25c438329fcc082b8cc2e08bc0010dfc897058496205cc1be2bf03a60e08c2f2958b7d0634a9630f464a084438909c038a2900a810e104090df81ca2a5c841 else 0x3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e820e50a933a08e823a08e823a08e823a08a9b3a08e823a08e8219fc3e03a083d422603863a08e8209ece823a083d5305c2163a08ca014a021706a0e822bb026f075c19e09f038712ac4b80f401a02a0c199) else (if page < 3 then 0x3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a083553a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e82 else 0x3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e82)) else (if page < 6 then (if page < 5 then 0x3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a089e13a08e823a08e823a08e823a08e823a08e823a084cd3a08a27 else 0x3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e82) else (if page < 7 then 0x3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e82 else 0x3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e82))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e82 else 0x3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e82) else (if page < 11 then 0x3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e82 else 0x3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e82)) else (if page < 14 then (if page < 13 then 0x3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e82 else 0x3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e82) else (if page < 15 then 0x3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e822a3ce823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e82 else (if page < 16 then 0x3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0816c3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e82 else 0x3a08e820774e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e82)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x7102080c4023c4082031014f102080c405bc4082031017e202f0148047101780b40232f08fcbc2232d08fcb4223b407a02d012fa02d0128037680c405a025c405a025006fa0310168097101680ac04bf80ec05e02bd603b01780afb01780ac017ac05e02d015de02d015802fb01780b40572908fe901c80a404bc80a404a009d2031014809710148094013c80c4052025c4052027012fe037017809f380dc05e027dc05e027003e701780a404f780a404e007dc05e029013d2819405a025a503280a404b4a02d01480963e111fc07601f00ddb01d807c0376c03e01b005f601f00d802ed807c03a01bec03e01d00dfc03a01b005fe03700f805f700f805c00f5c03e01900bee01f00c805fe01900b801e7807c01e0079e01f007802e7807c02200f9a02d00e80366807402200db403a011006da011006802fa011006802e48064022009a4032011004c9014802400f48044012007c8044012007,0xacf0aa10a730a450a1709ea09bd09a70991097b09650937090a08dc08af08820855082807fa07cd079f07720745072f070106d406a60679064c061f05f205c405970569053c050f04e004b10482046c043f041103e303b60388035b032f030202d502a7027a024e022001f201c401960168013b010e00e200b400870059002c0000) else (0x71028813c093840a204f024f1028813c09b840a204f026d102781340934f0a0d3c23f4f088f1036814409bac09e04b005db027812c017ac0b604f025eb02781340979c09e047003d7027811c00f9c092047003d7027812408f4109dd0425f41094d0423f41088fe037017807ff01d80bc03ff80ec06e01ffc076037017ff02080fc03f0407e02f00fc101f80dc03f0407e037017c101f80ec03f0407e03b017c101f80ec06ff407a02d00efd02080f403bf408203d016c101e80b403bf408203d01dc101e80ec03b0407a03b016cec23fec07603300dfb01f80ec067f80ec06601bfc076033015fb01e80ec037ec07a03b019fe03d01d80cfc80e4052019f204101c8067c8104072029820390148067c80e406e019f204101c80de080e406e0198203901b80a66e11f8203f01c80dfb80fc06e033fc06e03300bfe037019809fb80e406e017fc072037019c081c4082031,0xa870a590a2b09fd09cf09a1098b0975095f0931090308d508a70879084b081d07ef07c107ab0795077f07690753072606f906cc069f06710643061505e705b9058b055d052f050104d304a504770449041b040503d703a9037c034f032102f302c60298026a023c020e01e001b2018401560140011200e400b7008a005c002f0000)) else (if page < 3 then (0x2fe111be8586fa141fa07502e80f7e81ec0ea06d8103e81ec0ebfc0f605b01dff03d81ac077fc0fa07b01dff03e81ec0b7fc0fa07b035de42c3790a0f903a81640730207903a80e7c81dc0ea0698103c81dc0ebfc0f2077033dc429f710a0dc423f71088dc01e008003881b80d80680285c01e008003881b80d80680185c01e008003881b80d80500185c01e008003881b80d00500185b42576d092f1036813405bf40e206d026f103681ac09be40d2049014f10348124053e40e2069024e90338124053c40d2067014f1034819c093e40e2069033d8429f610a0d8423f61088c081840be05dc205f02b813f0817c0b604f8103e81840bbf40c205d00ee102e813403bf40c205d026e102e816c03bf40c205d02de102e816c09b020790308167c81840b2019c20590248067c81840b2049c205902b8067c81840b2057c205902b812708144092011e205102680470814409a011e205102780470814409e011,0xaf60ae00aca0ab40a860a580a2909fb09cd099f09710943092d091708e908ba088c085d082f0819080307ed07d70773070f06ab06470631061b05ed05bf059105630535050704d904ab047d044f04390423040d03f703c8039a036c033d030f02e102b302850257022901fa01cc019e01700142011400e600b8008a005c002e0000) else (0xf705c82dc167720b7059829fbc15e0ab053d782ac14e08fef05882bc11fde0b1057829fb417a0ad052de82b414a08ded05882b414b620ad0528236f41620ad052f682b41560a5bd05682ac14b620ad0558296c415e0ad055f582bc15608beb05d82bc157760af055822fac15e0ad055d782b415608bbb05782b4157d20a90528227a41720a9052dc82a414a089e905882a414b620a90528226e41620a9052f482a414e0a5a90538294113720a90538296c41520a7052f382dc15e0a7b7057829c10fce0af054829ebc1520a7043db82bc1520a7ad054829404b3e09b04b823f6c17609f04ded827c13a09bbb04f8274137ae0b704f825f5c16e09904beb827c132097b704f826412f9a0ad04e82373415a091046e6827412208dcd0488234117920a9048822724132091044e48264112087c9048822410f52091044821e040f2061020c081f40c20418103e81c40830207d03c8186040fe071020c081fc0fa041bf85c6fe14fbf8506fe11f,0xb5c0b2d0afe0acf0aa00a710a420a1309e409b509860957092808f908ca089b086c083d080e07df07b007810752072306f406c5069606670638060905da05ab057c054d051e04ef04c0049104620433040403d503a603770348031902ea02bb028c025d022e01ff01d001a101720143011400e500b6008700580042002c00160000))) else (if page < 6 then (if page < 5 then (0x1c20df06e8347f41c20dd04efe83841ba0cdfd06e836c19bfa0e106e836fe41c20d904cfc83841b20c9f907083641afc20d10648247841a20cd048e8833c19a091d10678334193a20cf065831f841ba0d1066ee834419a0cbd10678334197d60cf065822f6c19e0cb045f5836c19e0cbcf066832c117d60cf066832f6c19e0cd065e8833c1920c7d7067831c10fce0d7067831f3c1920c7043f3833c1920c7d7067832418fa20cd0648316020ff06082fffc17e0af04fff82fc16e0afff05f82ec13ffe0bf05d82bffc17e0bb05bff830417e09fff06082fc15ffe0c105f82dffc1820bf05dfe830417a09dfd06082f415b820bd0568277f417a0bb056de82ec15a09dfd06082f4177820bd05d82770417a0bb056fd82ec16609bfb05d82cc157f60bf05d82cefc1760b3055fd82f41760b3bd05d82cc1377a0bb05982afe41820b904cfc83041720a9c105c82a4133f20b905b8267e41820b905be082e416e099c105c82dc153fe0f705f82dfdc16e0b3053db82cc14e097,0xbc10b920b630b340b050ad60aa70a780a490a1a09eb09bc098d095e092f090008d108a208730844081507e607b707880759072a06fb06cc069d066e063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xb1018d680b6ac05752029a7013d080867c03f3a01d9b00dcc80665c02f220118f007c680362c017120098083f41f20e18083fc1c20c18083fc1f20c18083fc1fa0c18083fc1fa0f9ff07d83bc1bffe0fb07b837ffc1f60f7077c041fe0ef06fc041fe0f706fc041fe0fb06ffe83d41ba0bdfd07a83b417b0107e83b417b0107e83d417b0107e83d41bb0107e83d41db0107f83f41f7fe0fb06d82effc1f60eb05dff83ec1d60dbff07e83ec177fe0fd07d836ffc1fa0fb075fc83d41d20b98083e41ea0d98083e41ea0e9f907b83d41730107f83e41effe0f706b82dffc1ee0e705bff83dc1ce0d7f907b839c16ffe0f907b82dffc1f20f706bff83e41ee0e7fd076833415bda0eb06682b7f41da0eb056f4839c1920a9f9074839c15301070837c14301070837c1a3c20df06c8286020e106f8367841be0d9068f0837c1ba0a18083841be0dd,0xa340a1f0a0a09f509e009cb09b609a1098c09770962094d09380923090e08f908e408b408840854082407f407c5079607670737070706d706a806790649061905e905b90589055a052b04fc04cd049e046f0440041003e003b103810352032302f402c5029602670238020901da01ab017c014d011d00ed00be008e005f00300000)) else (if page < 7 then (0xce05d0138075980ba02600eb2017404801d7f02d80fc036f005b01c006d9c0b602700dbc015c0700177002b80c002efe05601f8059f80ac03e00b3e01580780167802b00e002ce00560180059580550166702b009c02ccc0560130059900ac02400b2e815803a0167f02a00fc028fc05401f0051c00a803000a2a00aa028ce0540138051980a802600a3201500480145d02a0074028f004f01c003dfc09003f0043c01200700084801540219c09002700433012004c008640240090010ba04800e80216c09001b0042b012002c008540240050010f505982940ea033012ecc165b3019694149a5012404103fe07ffd03efd81efe40f3ee077ef037f681b7ac0d7d2069e7033ef817f740bbb2059d702be881472c0978e047bf01fde80f6e40736e037,0x91408e508b608870858082907fa07cb079c076d073e070f06e006b1068f06600631060205d305a405750546052404f504c6049704680439040a03db03b9038a035b032c02fd02ce029f02700227021101fb01e501cf01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0xde06b025ed035812fd81b40d79c08e027de067013ef033811f4819c08fdc0d2067de069033f503280976819404b740b604bee05700bf702f815ef815c08f640ae017b2057023f502aca023ba01d006fa01d00df403600db203900cd900c8027a019d8034017e00d005c7007801ee00f003ce009003f802400fc08ddfac0d3bfc0fc03f01f3f01e007c0387c03c00f0070fe07001f80c1f80e003e0183c01c00700307f01f80abf807c02af801c00abc006002aff03380fc04efc06701f009df00ce03c013bc019c0700277003380c004ece02a813bf819807e0267e03300f804cf006601c00999805502667033009c04cfe06401f8091f80c803e0123c01900700247003200c0048c802a81233819004e0247e02e80f803af005d01c0075c00ba03000eae80aa03a,0x940091f08fe08dd08bc089b087a08590838081707f607d507b40793077207510730070f06fb06e806c706a70688066706460634061505f705d605b70597057905610549051a04eb04bc048d045e042f040d03eb03c903a703780349031a02eb02bc029a026b023c020d01eb01bc018d015e012f010000de00af0080005100220000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0xef07582afbc1d60cbfb07783afb41d60abfb07683afbc1da0ebe7063829fdc1ce0a7ef073829fbc1ce0c7f7077839fa41ce0a7f7074839fbc1d20e7eb073fd836c137b60cb04dfd836c197be0db04dfd837c1b7be0db065ee836c137f60dd06dee836c197be0dd06dfb835c12fee0d7063ef835c12fee0df06bef835c18fb20d704bfb83641afbe0d906bed835e94147ba0bd04ede827411bba0a104ede828413b4209d046de82741374209d04ddc8264113b20a104cdc828413342099044ec826412f4209904bce82672c11e08bab047822e6c11e08b9b046822f1c12e087c7047821e9c11e08797047821e9c11208797044821e3c112087a5042c5821fd81ac097bc0d602b,0x830080e07ec07ca07a8078607640742072006fe06dc06ba069806760654063f061d05fb05d905b7059505730551052f050d04eb04c904a7048504630441041f03fd03db03c603b1038f036d034b0329030702e502c302a1027f025d023b021901f701e201c0019e017c015a0138011600f400d200b0008e006c0057004200210000) else (0x5a600e0062000f907b03a01b00b8ddc6b18003fc1ec0ee06d82faaa013c05e00fcf051024411e084b802000e206e0360134092030014e782bc14408f0424001c20d006082f816809f04251027c12208f0427083741b20cd05a0212aa013c03e00fe807038003f41f40f407602f3e817c0bc05d82c81352e035813c06002f016809801d9e0a204f823c109b307f83e01dc0e606f036c17c0bbff06f827ebc14409f0478213f41c20dd06c82d0109c20df067fe03d41c80b403a6d035bfc1be0cfff070837ed01380980426082d014209f0427083041680a10426082d01420910427e03e01ea0e405a7c03d41c80b403a554017804401fa508802d80a0036018008002200eaa801f008803eaa002800dc00ce06601c40a3c20b405082441097007802000fe071035814009a030ef072033c15e0a2ff077839015e0a2ff077839019e0a2bc02000f20760340184092038d282b4153a50608106000e106e035c1a00a0cc056024011c04400a0036b027812e089b5057f00e0062bf81577c1ae0be05c02dc165b301d80dfa81cc0e405169406b4408a0430212f81600af055029811d6004001840b605802800836817409c04d822b660bb05bf203301680a8048023805f4a0b5af051024411e084eb06582afec1d60ab,0xe9f0e7a0e300e180dce0d9c0d600cef0cb30c4f0c130bca0b980b800b360aed0a890a4d09dc09ba097e0935091308d708c208a0087e084f081307d7079b075f072306f10680064e062905ed05b10540050404c8048c0428040503e203980343031402e202ca0281025e022f021901ea01a1014a010e00eb00960080004400220000)) else (if page < 11 then (0x1bb8d8a0da02d6ec362e9c3398320091a70cbfa70ce60cc02669a339e2105d02d8074036c460ba01d65e311e5e31082e80759c8c437ec168034c445f905a00d2fd1744150028bf45d3bf45d105600b2fc1746d415aed315ff480f0ed60f803c70237683800c1bbc1c0060d6069b067013b4e833809d880168034ad45550480042bf0240021b10d36054afc555aa8086042001aaa022810800ad906940e9b20d283d2e816c0b4059d7f0640122bf833809dc80c8062da60a0030010003e01d80c0052020f006002000f2071037014007c0300148082d3050018008001f00dc06002d0105a82bf830015803d00c600102d014209f0488212020ff07a83901c20b4ee07202f816e0b0057828811c084b4c0610108047b81bc0cf066832c14408e0425c01e008003881b80d0050016f6037019a0ca0620232aa00bc03e00f8003fc1dc0e406f02f816e0a2b803c010007103701b00a0029d2827013155009e011007df02f01760b2055026bf41f40f407603701796980c202100fd7f05d00ebe41c20b8050026412c088fe06002e807e03a00fe941c80c105882bc145a507803940e1888150028,0xd250cf30cdb0ca90c910c5f0c470c080be30bcb0b990b810b5c0b2a0af80ae00aae0a960a7e0a660a500a2b09f909d409a2097d09580926090108dc08c408920860083d081a07eb07c607a1077f070c0682060f05c305ae0572052804b80486042303bf0376034402e0027c0259022701de01950163013e00e8009f005500250000) else (0x7d02f81760b2055026be817c0bc05d82c81550005e02e01600a002040017c0bc05c02800810005f02f01700b002040017c0bc0580280081f00f007483981c80a88083f01f00f00700303e01720b605a02a0131f80f007683a81c80acb90538240112008ff05f82d01660aff807b83981ac0b6f806c8358190098f807003641ac098e606b033818e086fc07003741b409cda05d027813809bea06d033819608afe070037c19c09eba04f027013608ac80540260112086fe07803bc19c0aee006e836819809cfc07d83a81b40bafe07e03ec1d40bafe07d83a81b40bada067032c157b409e04d8236e81680b30197203501980c805a02b0150045c80b405602a00d0038018af81c80b405602a4cc0e405a02b0152a00d004401c00c002800d7107501e80dc06c03581280551f06d01e80bc05c02d81280356106d01e80bc05c02d81280356106b01d80bc05802b811802d7104e017007802000e80680191104e017007802000e80680191f04e017007802000e80680196104e017007802000e80680191104c016007002000c80580111f04c016007002000c80580116104c016007002000c80580111f045012805401a00700300171f043011804c016007002000fd041e007203876a3a081cba181cba11c0c1d40e40350193a01c5c1d406ae8470307303900cc064e80717073019bb583f80fdc58dda0e40325d22d48288045740b4e0a20115a82bf827003969813801cb4c09800c76b07e01f3771b141ac056,0x10fb10b21069101f0fd50f8b0f410ef80eae0e650e1c0de00da40d680d2c0cf00cb40c780c3c0c000bc40b880b4c0b100ad40a980a5c0a2009f109c20993093108dc089f0862080d07a9074506e1067d061905b5055104ed0489042503c1035d02f902c702a2028a023e020c01c0018e01690137010500d300a1007c005700320000))) else (if page < 14 then (if page < 13 then (0x1dc0de067832818c08eee06f034019e0ca0636502a813408e046022fa01b00d00648318111f40ee07603ac1940aa8003fc1f40f6077037bfc1f40f6077037817d0007f83e81dc0de05f7d02f81780bb055026bf01800bd05d02d0139f80c005e82e81680acfc05e82e81680ac04e6802c01400910460223d817c0b805b82c814de00d10670330190090c005e82e81680ac04e5f02f01700b00500102000be05c02c0140040fa06f03701b60ca04d4900c803401600a004bdc0de068033c18c08bec05e02c015a0aa04666027012008d0450032b013809004682280193203900e806c034019d8028012208e04602231814c096047022010fdc0be05802bc15408eee05f02bc1540a60475402601200890430023c01c00d10660320121b80d0066832818808cec06e034019a0ca0467603701a00cd0620233401600910470230111c80b405602a014a0a2ea05d02b015608a0157803b41d40e406602b2000f907a03a01b00b8f607703a01ce0c60537702f81600af055029a000ff07d03d81dc0be8003fc1ec0ee06f02fb7817c0a004f826812dbc0be04f826812c08ef605f02e016e0a604b7402e01600a90530223d817c0b7059029812db00b8050026412c0888003841b80d80680282000e106f03701b00a08003841bc0d80680282000f907b03d01b00b88003e41ec0f407402e2000fd07d03b01b80bc8003841bc0dc06c0342000e106f03701a00a0dc05e028013a09a0464001fe0fa07b037817d0007e83e81e80dc05e4001fa0fa07a03b01b90005f02e016009d0204001f20f607a03a01b1cc0b6054029c10c026,0x1255120c11c3117a113110e8109e1055100b0fc20f790f300ee70e9e0e550e0c0dc30d7a0d300ce70c9d0c540c0b0bc20b790b2f0ae60a9d0a540a0b09c20979093008e7089e0855080c07c3077a073006e7069e0654060a05c10578052f04e6049d0454040a03c00376032c02e20298024e020401bb0171012700dd009300490000) else (0xbf01fc0ec07102f013c082037d2838417c0a204f8244109dc0ea06f036819e08e043c001fe0ee07202dc14409f8003fc1dc0e405d828813fea0b605a02cc14a075012f082f816809f04d0258109c80b405882bc14a0910427b03b81ce0c605882a414b0007c839c1b00b705481e2000be05e02a414a0a00207f833c16e09f04d023810f0007f82dc1600a90500103b81820bb05782b411c02ef605602a00e803801b0055780fc05f02d015809c01e9401a007003001480980117804001e40ec07402c00e2f008003c81d80d005801c50018008001f00e00600209501a805c02c015808801540060020007c03c0180082800c004000f807803801050018008001e00e0060020be02000fa07a03601700792e01f00c005e02a013003a5c06e01800bc0540260074b00d803c01800b405400ca701b80bc050027811801d4e03701780a004f025011a9c06e02f014009e04a0075b00e006d035019009802c9701b807c02f015009801d3a03d00f807803b015006a7407a01f00f007603200d4780bc03e010007c03400e88014004001100700300111002800c004001100700223c05e010007c0340160074780bc03e010007c02c00ebf02000fe076037017807d7e04001fc0f406e02f00fac008003081780b805001058010006102f01700b0020b002000c205e02c01400416003081780b8058028008220050018008002200e0064400a00300100044018008b002000c205c02c0140041dc0be05802bc14c0860424d80ec03e01c00dc04c016b601f00da06a0320130059de0b6054029c112026f706b82f814009f04d7803bc1da0e406602b3fc16e09f04e825811dde0e705c02c0152088ff07e83041760aa04d6802c01400910458223fc1f40f906f030416ffe0fd07b03781820bbd0058028012208c043c001780b70580280081ec0de06c035c18c096,0x151c14b81461140b13b4135d130712b1125b120511ae1157110110aa10540fff0fa80f510efa0ea30e4c0df50d9e0d470cf00c990c420beb0b940b3d0ae60a8f0a3809e1098a093308dc0885082e07d70780072906d2067b062405cd0576051f04c80471041b03c4036d032402db02920249020001b7016e012500dc009300490000)) else (if page < 15 then (0x34a16004001f40f006102a014009e03901b00a004001dd283fc1de0e106f02f81760b705481f6d305002200c0040014007c030010004401dbe0cf06002040e30107e83d41c80b403a6942000de05002400e2051027f4107a81f00f0075d6217e08f02000fe06e02a00f804001f0077f03d41020750388107a01c5c0de04f017f4038b955025c06e01f00c005e02d0075a6097830010005e01f00c004001f0077032aa069425c08403881b807c03001780b401da5039c001fa0e106f03401680a004278030010007d03881b80a003e01800b40416982800c004001e407c03b0180082e815807d02080f7fc1e00c005f82b813c0900478212d301574a11005601c4092030010004401dd041f807ce820f803c6942800c005b02a010007d01f00c004174434a0b60540104073a503901a80cc06401600a2d3155022005001800b40400110075d028413c09b047fb03b81bc0d8068033c19a08f043c001fe0fd07c03d81dc0ec072035c1740b705a02c014c0a50510274080025b4c17808803e010007903b01840a003801880a404a02000d804401d0007e83e41ec0e405f02dc1680b005282881080780204001fa0f906c02f41680ac054828814008403e01e0081b30d283f41f40db05f02f01760b405882b40f90107f83e01e00ee070037818e0c005f02da000f9073835c17c0b705882a414a07801b4f01780a004901f00dc04001f008803000f4e06701c80dc05e02a013c09a049011003b3812006e02f014009e030010005c022007ee07203781a00cf05802bc14408e0426941dc0cf05f02d01440a004f821009dc80d005a02bc14a0a00488238108010ee068033c17c0a204f823810804e00f55409701b807c03b01800bc05200ee406802d01600a5050024411c084ff07703901a00cf05f028811c04eee05f02e016e0b205802bc14c084f7077033c1900be055827c11c08bfc07d03781b60ca05e82e81680acbf81b80b605002780f804001f0075f81fc0ba04001b80b603e00f806f4a0de05f028814009f0470213b81a00cf051028013e08e0426941f60db06382f816c09f0477703781a00cf064828811c084ee06f033c1920a204882381090007083781a00c905a0280109fe0b705a028813e0910470213b81cc0db067827c11604e0237c835c1820a004c824410e018d986941fa0fa07603701780b4aa811e02f00f803e01d00d0047a11c0c1680a504201a80cc02d80036417c0b805a02c0108040,0x1bd61b241aa61a1919dd1993192f18f01863181a17db175b16db1641162b15c7153d14ca148e141e140613951370134b12cd1281122a11b7117b110b10180f3d0e8b0dd90d410cb60c2b0ba10b160a8c0a0f099109140897082407b4074406d4066405f40583051204ae044b03e70384032102bd025a01f70194013000ca00640000) else (if page < 16 then (0xc441a502080c405fbb8d8a5a608f83781900b005682a0140091047012407c03801b809804001f00e0023771b14b4c11e02780f804001f0076ee362969823c05e01f008003e00ed283fc1c80e1057827f110694082031008c001fe0e406f034019e0a204778037819e08e0380144023fc0f00386941c80c10588247a01c5caa814e09701b80bc05002780f805e02000ff8034419e09804882000e005e01b80a404001fd2833c1820be04fda60b0044010006102f0140052025010007402200eee07202f81600af056829411d69822005001800a404001d008803aaa047c0dc03e01780a404a020008803b640f006002000e006102f014009e029010007402340078030010007001f00c0052020b4c140088030010003e01800b404a020008803ac00f0068833c100070030817804001df0077037819e08e03801840a2011d284001fa0f907b83901c20d806002dc15e0a9053027011c078e8071736285f810007f037017807c03b9c04001840bc05c02800f004001d00d0033c01d80e4070033819a0ca0640240119d00e406c032418c088d986942000ff07c83901820ad04f823e000be05c02b414a0a00206cc34a12e07201b807c03001780a401da5097039017406e01f00c005e02900767027811c05002200c00280137c04001f40d805f02d80f2aa069429c06e03201780a805002780b005000e8003fc1820bb05802b4140040aa81700a703c010007d03881b80bc054028013c0580280076220d280b0051a504800b0050010d381a5074030412204c02400a3fc1fa0c105d82a414a0a00206941fe0fd06082d81660a90506941fe0e4070834019e0c1ba01a504f02400430007f83e41c80cf05f028b4a10007f839019e0c1059d8010007d030816c0a002000fda60a0030010007d01f00c0052020e807172aa053825c06e028013c07c03001780a401d0007f83901bc0d006782f8145d042e0101078038410007f03d81c40dc06b01800a75886942fc11e07f033810006e01f00f406c02000f803b8185c01e00e404001f40e206e02800c0053d08e0655409703900dc06401f00c005e0290076941fe0fd07c83b81c80de05f74038b81a80cdfe0fd07203841bc0cf05f028b58850410007f037015007c02000f803b8185c01e008003f81f40f607703881b806002de8210107081f00f1fc09e02080fc05fc0c2e00f004001e40e206e02800c005bb30d2850018008003c80f806c0300168083641a507e83e7c0100071037014007a030016808002200e,0x1c681c291b1a1aa71a3419ea19ab194718f118cf189217eb175417171670160d159a151a14751404136a12ec127c11b0113010a610290fe00f620f0b0e8d0e0f0dad0d560cbc0c580b970b650b280ac20a5f09fb09a40965090e08b7085307e0073906d5062e057a04ed045303ef03bd035a02da0240020101c5014500ba008a0000) else (0x6941e00c005a029414407001f00d006002d012808ba01c5caa812e096013407c03c01b80c005e02d015003ad30184082021d903c01020700308106c00f006782fc15e09103801840bc0410105801e00d106782441000700308178041dc0e405f02c015e0a9052823a000ff072037819e0be051023ba01c5caa812e02780f806002f016803b771b140c205f00feee36296980c204f01f00c005a02000f8047c01c207001f7803841820a804f81c34a10007083781a20c906082f416e0a904fc001e00de06082800e006f02780b74a10007f83901bc0c105782b4141a508003fc1c80de06082bc1580a0,0x74706a205ee05bc057204e70469040603a2032202e30256022701de015300e200710000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1041 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3669 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x2000000000000000000000000000000000000000000001000000000001001000240000000000010000000000004011202400000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3670 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3670 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3670 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3670 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3670 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3670 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3670 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3670 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3670 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3670 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3670 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3670 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3670 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3670 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3670 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3670 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 17, refAt (1024+i.val)<3670 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1041) : refAt i<3670 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_8 : i<512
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
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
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
    · by_cases he12_14 : i<896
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3670, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1041) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3670, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1041
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd81df803760af200dd82b7803760ace00dd82af803760b1600dd82ad803760a8a00dd81a380376101600dd81d9803760a5600dd840e80376104200dd83db803760fde00dd80178037609b600dd810280376074600dd82038037609be00dd83f8803760a0600dd825680376043600dd83ed8037601aa00dd83f080376097e00dd81b980376048600dd81b4803760fc600dd80f2803760c8e00dd84098037605e600dd8395803760e5e00dd80bd8037601ba014b80988052e0952014b81998052e0296021d829d808760402021d82f880876054e021d8339808760576021d815c808760442021d826880876092e021d837d808760c4e021d822180876049e021d8234808760926021d82a1808760842021d833f808760786021d83228087604b2021d83e58190a040303330100c1564040304870100c14ec0403032f0100c07ac040301e50100c07bc040303270100c0af4040302d70100c1cf40403066f0100c1c1c0403073b0100c10b40403067f0100c098c0ba1014b81998052e0ab2014b81978052e0876014b81968052e07b6014b82438052e092a014b83b28052e0b3e014b82738052e0782014b827d8052e077e014b82bc8052e0ade014b82b38052e0abe014b82c58052e0ab6014b82a28052e1016014b81d98052e103a014b83db8052e0fde014b826d8052e080e014b826f8052e0fe2014b83f08052e097e014b81b98052e0a06014b82568052e0486014b81b48052e0fc6014b80f28052e0c8e014b84098052e0436014b801b8052e0a9a014b82b58052e0aea014b81d68052e0a8e014b82458052e0406014b80e08052e037e014b81008052e070a014b83398052e092e014b82498052e0a86014b83488052e0c4e014b81928052e057a014b818d8052e056e014b81718052e0786014b82c38052e05de014b81dd8052e0afe014b83508052e0166014b83eb8052e0f7e014b80088052e0d7a014b83608052e029606d6810dc1fbc04370559010dc140c0437032f010dc10ec04370487010dc0cac0437081b010dc1bdc043706f9010dc14ec0665020583f780816005e0205826d808160ab20205828180816090e0205824a808160a9a020582b5808160aea020581d6808160a8e020582be80816065e02058196808160eca020582cf8081609ce020581e08081609f6020581df808160af2020582b7808161042020583db80816006e020582c7808160876020581ed808160ace020582af808160b16020584058081607660205829580816103a020582ad808160a8a02058289808160202020583f08081600e20205806a808160fb6020580c88081603260205840d808160776020581dc808161046020581b980816095e0205812181e52005f05590017c1d94005f059f0017c139c005f03c10017c13ec005f03bf0017c15e4005f056f0017c2084005f07b70017c0da4005f032f0017c10ec005f032d0017c0f6c005f04870017c1254005f05670017c157c005f058b0017c202c005f03b30017c14ac005f081d0017c1fbc005f055b0017c1514005f054d0017c15ac005f05750017c0eb4005f05470017c140c005f034b0017c203c005f07130017c2094005f03a30017c00bc040b051b0102c0dcc040b075b0102c2064040b05e90102c04c4040b03330102c206c0fb5002f8389800be0ab2002f8197800be0876002f8203800be104a002f81d1800be09ea002f83f7800be0a06002f8256800be099e002f8243800be092a002f82a6800be0ad6002f82ba800be075a002f82a3800be0eca002f82cf800be09ce002f81e0800be1016002f81d9800be0696002f8407800be0afa002f8196800be09f6002f81df800be0af2002f82b7800be1042002f83db800be006e002f82c7800be06d2002f81ed800be0ace002f82af800be0b16002f8295800be103a002f83fc800be025e002f8039800be01ae002f83ed800be0656002f80c8800be0326002f840d800be0fe6002f8409800be0776002f81dc800be0666002f8135800be1032002f81cc800be06e6002f83e2800be005e020581bb808160a760205801d80816043a0205810d808160d9a0205833a8081608020205814d808160b2e020582688081604b602058149819da005f05590017c121c005f04950017c1534005f056b0017c15d4005f03ad0017c151c005f07650017c167c005f04e70017c0f04005f080f0017c1fbc005f02050017c08ec005f06750017c0e14005f03250017c0acc005f02b10017c15fc005f05970017c0464005f002f0413c0ffc0b6d08258389820960696082582ac820960a060825824382096092a082582a6820960ad6082582ba82096075a082582a3820960afa0825819782096065a082583b2820960b3e082582738209607820825827d82096077e082582bc820960ade08258410820960f6e0825801b820960b1e082581b4820960876082581ed820960ace082582af820960b16082584058209607660825829582096103a082583f7820960ab6082582a28209609d2082583fd8209600e60825806b820960fb60825840d820960666082584118209606e6082582f481d6a1047076d03e241d6e065e075b821d81d6e080e075b824381d6e095e075b837881d6e090a07e28389c15640e2704870389c12540e27054d0389c15ac0e2705750389c0eb40e2705470389c1d940e27059f0389c139c0e2703c10389c202c0e2703b30389c0d2c0e27080f0389c13ec0e2703bf0389c15e40e27056f0389c20840e2707b70389c0cbc0e27043b0389c0cb40e2703db0389c159c0e27055f0389c162c0e27052b0389c20740e2707ef0389c156c0e2705450389c140c0e2704070389c0d1c0e2704bb0389c1fe40e2700330389c035c0e2707db0389c0cac0e2701930389c206c0e2703b90389c0ccc0e2707e10389c0c340e2701010389c04240e2703a30389c0e3c0e2704cf0389c12b40e2707a90389c1c4c0eb705e903ad41f860d6a07e183f08208e000e04fe8410c15641043032f0410c10ec1043032d0410c0f6c104304870410c12541041) (ReplayFast.packedGroup 3 0x32f00a5c10ec0297032d00a5c0f6c0297048700a5c12540297076500a5c167c029704e700a5c0f04029704fb00a5c0efc0297057900a5c15bc0297056700a5c157c0297058b00a5c156c0297054500a5c0d1c029704bf00a5c0dcc0297040700a5c0e8c029704df00a5c1fbc0297050300a5c12b40297024300a5c191c029704db00a5c204c029702f300a5c1cac0297072f00a5c0704029701bf00a5c125c0297049300a5c150c0297025f00a5c0f240297067f00a5c19dc0297067b00a5c1c2c0297025300a5c0af40297042d00a5c14d40297064300a5c177c0a3900dd82ac80376065e00dd821d80376065a00dd81ed80376090e00dd824a803760eca00dd82cf8037609ce00dd81e08037609f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17b8203805ee057a017b816b805ee0ce6017b839d805ee08e2017b833f805ee0c02017b82f9805ee0bce017b8290805ee081a017b8220805ee0f96064280a5c15640297) (ReplayFast.packedGroup 0 0x17b817b805ee0ab2017b8197805ee0876017b8281805ee0fde017b8409805ee095a))))
def a0 : List (Nat × Nat) := [(23,0x1e00c004f01c007c030), (110,0x6cc1e00c004801c007c030), (165,0x3c01d80e005b82a813e09004601c009c00f), (189,0x1fa0f007003781a20cf06002f816c0a8053824011c070), (256,0x1b308083fc1fa0f007703801bc0d1067830017c0b605882b414208e), (258,0x3c018007002780f8060011), (269,0x3c01dc09f04081c00c2041), (941,0x6941fe0e405f02bc15a091), (1008,0x2d304400a0030014808002200e), (1040,0x1e00c003800f806002d), (1041,0x3a01c5c3661a5097039009e03e01800bc05200e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd824380376092a00dd83b2803760b3e00dd827380376078200dd827d80376077e00dd82bc803760ade00dd82b3803760abe00dd82c5803760ab600dd82a2803760a9a00dd82b5803760aea00dd81d6803760a8e00dd82be803760a0600dd8203803760a2600dd808080376012a00dd81a58037609b600dd811c80376099200dd838c8037609b200dd81b98037601ba011f83db8047e006e011f83f08047e0b1e011f80388047e01e2011f83b681e8201bb032f006ec10ec01bb032d006ec0f6c01bb0487006ec125401bb04e7006ec0f0401bb04fb006ec0efc01bb0579006ec15bc01bb0567006ec157c01bb058b006ec156c01bb0545006ec144c01bb0039006ec1d2c01bb058f006ec01c410210095808080256065e0095821d80256065a009581ed80256090e0095824a8025609f6009581df802560af2009582b7802560ace009582af802560b16009582ad802560a8a0095828980256101a009583fd802560f6e0095801981f82005f080b0017c0ecc005f07ef0017c1564005f032f0017c10ec005f032d0017c0f6c005f04870017c1254005f07650017c167c005f04e70017c0f04005f04fb0017c0efc005f05790017c15bc005f05670017c157c005f058b0017c156c005f05450017c1534005f056b0017c15d4005f03ad0017c151c005f05030017c101c005f052b0017c2074005f002f004ac0bfc012b07f5004ac1ffc012b0347004ac0dcc012b04af004ac1214012b00d9004ac090c012b05e9004ac0904012b023d004ac0d2c012b0333004ac0ddc012b0385004ac203c012b081b004ac025401bb07f9006ec13a401bb03a3006ec133c01bb0819006ec1cc401bb0131006ec09ac01bb0399006ec036c01bb07b7006ec012401bb07e9006ec1b4c01bb041f006ec02cc0b0d00db80988036e0a5600db840e8036e00c600db80328036e0da600db80498036e0b0a00db827f8036e083e00db80138036e024205aa804ac202c012b03b3004ac14ac012b07ef004ac1564012b0487004ac1d94012b059f004ac139c012b03c1004ac13ec012b03bf004ac15e4012b056f004ac00bc012b07ff004ac0dcc012b0503004ac0bfc012b07f5004ac0d1c012b00d9004ac17a4012b0333004ac206c012b023d004ac0e14012b0241004ac0ddc012b0243004ac0d2c012b032f004ac10ec012b032d004ac0f6c012b0495004ac159c012b055f004ac162c012b081d004ac035c012b0095006dc1edc01b70049006dc012c01b706d3006dc02cc01b700b5006dc161c01b704ff006dc0eec01b7041f006dc007401b70783006dc169c01b7011501dc4025601ae0095840580256076600958295802560fde009582ac80256090e009583b2802560b3e009582738025607820095827d80256077e009582bc802560ade00958017802560ffe009581b9802560a060095817f802560fea009581a38025601b2009582f48025606660095840d80256047a009581c2802560482009581bb802560486009581a580256065e0095821d80256065a009581ed80256092a009582b3802560abe009582c580256103a009580318025600ca009583698025601260095804a8036e0b0a00db827f8036e077200db820f8036e004e00db83c18036e0b5a00db809180eea01b3032f006cc10ec01b30407006cc121401b304af006cc121c01b3075b006cc20540c71002f82ac800be065e002f821d800be065a002f81ed800be090e002f824a800be0eca002f82cf800be09ce002f81e0800be09f6002f81df800be0af2002f82b7800be0ace002f82af800be0b16002f8405800be0766002f8295800be103a002f83f7800be0652002f82ad800be0a8a002f82a6800be0ad6002f82ba800be075a002f82a3800be0afa002f8281800be080e002f8410800be0f6e002f801b800be0b1e002f80178036605e600d9826d8036601ba00d98276803660a5200d98386803660e3200d981bb80366047e00d9812180366012200d981c28036606e600d9824c80366007600d9840d803660fb600d980b380366026200d9806d8036601b2011f81028047e0746011f82568047e0e22011f838b8047e071e011f81868047e04d6011f840b8047e0732011f80028047e0282011f81dc8047e0f06011f81dd8047e023e013b834f804ee0622013b8085804ee0226013b82c0804ee0b0a013b814d804ee0352013b8340804ee049e013b8128804ee0b26013b82a1804ee0276021b81e181b7a02830141010dc0444043704ab010dc123c043703e5010dc16fc0dc100058197800160876000581968001607b60005824380016092a000582738001607820005827d80016077e000582bc800160ade000582b3800160abe000582c5800160ab6000582a2800160f86000583668001608020005802d800160f260005825c8001602760005800281b7a040b032f0102c10ec040b032d0102c0f6c040b04870102c1254040b04e70102c0f04040b04fb0102c0efc040b05790102c15bc040b05670102c157c040b058b0102c156c040b05450102c13dc040b076d03e1403760fde00dd80178037609b600dd8179803760ab200dd84108037606d200dd8254803760eca00dd82cf8037609ce00dd81e08037609f600dd81df803760af200dd82b7803760f6e00dd819780376087600dd81968037607b600dd824380376092a00dd82b3803760abe00dd82c580376101600dd81d9803760a5600dd840e803760ab600dd82a2803760a0600dd820380376068e00dd810280376074600dd82568037609be00dd83f880376043600dd83ed8037601aa00dd83f080376097e00dd81b980376048600dd83f1803760e5e00dd839580376102600dd80f78037603ca00dd80f6803760c8e00dd806e808860a7a022180a58088602f6022182f880886054e0221815580886055a0221833980886043a022183218088604a6022183e58088605c20221821280886081a0644810ec0cbc043b0407010ec10ec043b04df010ec09a4043b0261010ec14d4043b067f010ec1474043b0715010ec10d40bbd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3db0000c121c000304950000c1d940003059f0000c139c000303c10000c13ec000303bf0000c15e40003056f0000c159c0003055f0000c162c0003054d0000c15ac000305750000c0eb4000305470000c156c000305450000c12ec0003080f0000c1fe4000300330000c1d2c000307d50000c13c4000303730000c0414000303990000c04240003038f0000c0c34000300730000c04bc0003002f0000c0cac000302d90000c0b6c000303bb0000c0ee4000304c30000c14f40003011f0000c0ddc00030001004bc107c012f0587004bc003c012f00bd004bc048c012f06a9004bc16b4012f010d004bc00a4012f0581004bc10f40afd0001809780006101e000182ad800060a8a000182c280006003a0001804b80006022a00018354800060b4e0001808d800060002013b82bf804ee0a86013b812a804ee049a067c808fc1564023f0765008fc167c023f0503008fc121c023f0495008fc1534023f056b008fc15d4023f03ad008fc151c023f057d008fc0cbc023f032d008fc00e4023f058f008fc10ec023f03db008fc139c023f03c1008fc13ec023f03bf008fc15e4023f056f008fc159c023f055f008fc162c023f055b008fc1514023f076b008fc0bf4023f0639008fc1fbc023f04ad008fc122c023f0385008fc0154023f06cd008fc0bdc023f03f7008fc164c023f02a3008fc092c023f0291031840376005e00dd840580376076600dd83f7803760ab200dd819780376087600dd81968037607b6) (ReplayFast.packedGroup 1 0xc15640003032f0000c10ec000300dd0000c0e8c000304070000c202c000303b30000c1fbc000305030000c12b4000304cf0000c0cb40003))))
def a1 : List (Nat × Nat) := [(0,0x10107801c007c030016808003e011), (2,0x3a01c5c34a12e094039017404901f00ec07003001780a404c00e), (23,0x7803000e003e), (74,0xddc6c50d2818409e03e018008003e011), (108,0x6941fe0e405f02c015e091), (109,0x5a60b0830010006102680f807603701880b404a01f), (110,0x3c00e004f01f00c0040011), (160,0xbc058010007e03c81c80c205f02a014009c04901c00a404001e), (258,0x1d00e2e1a5097039017404f01f00c005e029), (270,0xd283f01f60ee07603901c00de068833c19a0be05b028413e08c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b82c5800ae0ab6002b82a2800ae080e002b81c2800ae0932002b829f800ae0f06002b81dc800ae02be002b80b1800ae00a6002b82a1800ae0972002b8202800ae0376002b8015801a60c5e0069835e801a60c6e00698192801a608c600698316801a6088e05e68029c0f1400a70021034d40106065e0041821d80106095e00418243801060c720041811b80106102a0041825380106080e0041819680106040e004180dc801060e460041834e801060c5e00418207801060c4a0041814e80106054a0041815180106059a004181698010609a20041824b801060c0a004182fb80106089e004180ef8010608f200418334801060c0e004182e280106066a04c0801dc00bc0077080b001dc0ecc007707ef001dc15640077032f001dc10ec0077032d001dc0f6c00770487001dc125400770765001dc167c007704e7001dc0f04007704fb001dc0efc00770579001dc15bc00770567001dc157c0077058b001dc143400770523001dc0d2c0077000d01a340006005e00018405800060766000183f7800060ab200018197800060876000181968000607b60001824380006092a000183b2800060b3e000182738000607820001827d80006077e000182bc800060ade000182b3800060abe000182c5800060ab6000182a2800060a9a000182b5800060aea000181d6800060a8e000182be800060a0600018203800060002003b81a3800ee098a003b83f6800ee0006003b81b9800ee001a003b81a5800ee101e003b805e800ee0a36003b83fc800ee0746003b8097800ee00a6003b8039800ee099e003b8256800ee09ea003b8388800ee0e4e003b81c7800ee04d6003b840b800ee0732003b8195800ee0f4e003b8409800ee0666003b811a800ee0466003b829f800ee06ee003b81c2800ee07da003b82c7800ee0082003b83db800ee0f86003b801d801a60d9a00698002801a608020069802d801a6009e006983c9801a60a820069825c801a601c200698202801a6004205a08020c01cc0083006f0020c0cbc0083043b0020c0cb4008303db0020c121c008304950020c139c008303c10020c13ec008303bf0020c15e40083056f0020c159c0083055f0020c162c0083055b0020c15140083051b0020c101c0083076b0020c01540083081f0020c1b34008300690020c0fdc00830041006ec1e4c01bb0543006ec12e401bb03ff006ec101401bb002b02d1402f60ab200bd83f7802f6005e00bd8000802f6068e00bd8006802f6069600bd8281802f6000600bd81b9802f60fda00bd8197802f6080e00bd8243802f6098a00bd8253802f6087600bd8196802f607b600bd824a802f60eca00bd82cf802f609ce00bd81e0802f609f600bd81df802f60af200bd82b7802f60ace00bd82af802f60b1600bd82ad802f60a8a00bd82a6802f60ad600bd82ba802f6075a00bd82a3802f60afa00bd827b802f60ff600bd8039802f6013e00bd81b4802f60f6e00bd801b802f60b1e00bd8102802f6104600bd83dd802f60a7a00bd816c802f605b604c2804fc0cbc013f043b004fc0cb4013f03db004fc121c013f0495004fc139c013f03c1004fc13ec013f03bf004fc15e4013f056f004fc159c013f055f004fc162c013f055b004fc1514013f04f7004fc00e4013f081102c740036065e000d820380036090e000d8262800360876000d826d800360472000d827681c62000707ed0001c08dc01b100018017800060fde000182ac8000601ba000181d1800060002000381a58000e047207e68000c1fbc000305590000c140c0003032f0000c10ec000300dd0000c0e8c000304ad0000c133c0003002f0000c202c000303b30000c0cb4000303db0000c121c000304950000c1d940003059f0000c139c000303c10000c13ec000303bf0000c15e40003056f0000c159c0003055f0000c162c0003055b0000c15140003054d0000c15ac000305750000c0eb4000305470000c15f4000304070000c203c000304bb0000c1fe4000300330000c01cc000300010001c1edc000700370001c1f840007058f0001c0c34000701090001c0414000707d50001c0e3c000703990001c13c4000703730001c1f7c0007000d0001c1e7c000702350001c08cc000703770001c0e140007003b0001c1b34000704010001c016c000707930001c1504000704b90001c0fd4000704050001c00840007000302d0400360ab2000d824380036092a000d82a6800360ad6000d82ba80036075a000d82a3800360eca000d82cf8003609ce000d81e080036065e000d821d80036065a000d81ed8003609f6000d81df800360af2000d82b7800360ace000d82af800360b16000d82ad800360a8a000d825d800361016000d81d980036101e000d83fc80036025e000d83f7800360a06000d825680036099e000d801780036080e000d81958003605b2000d816d800360776000d81dc80036001a009f820f8027e0b0e009f80918027e0d52009f81888027e021a009f82c08027e0492009f832b8027e0cfa009f82498027e04ae009f80cc8027e0e8e009f824b8027e08ce0678804bc0a94012f01ab034040036025e000d8407800360b0a000d800380036022a000d804f800360d52000d82d3800360236000d800f800360afe000d821e81602000305590000c121c000304950000c15340003056b0000c15d4000303ad0000c151c000307650000c167c000304e70000c0f040003032f0000c10ec0003032d0000c0f6c000304fb0000c0efc000305790000c15bc000305670000c157c0003058b0000c156c000305450000c12ec0003080b0000c0ecc0003080f0000c1fe4000300730000c00cc000307ef0000c140c000300dd0000c0e8c000304ad0000c133c0003002f0000c15f4000304070000c00e40003074b0000c163c0003030d0000c1f54000304f10000c0dcc0003076b0000c0004001b079f0006c08d4001b02330006c0ddc001b03850006c0154001b06cd0006c0fdc001b00410006c1e4c001b05430006c12e4001b03ff0006c1014001b000d004bc00ac0b45) (ReplayFast.packedGroup 3 0x5030015c0bfc005707ef0015c12bc005702fd0015c18e40057002f0015c08dc005708150015c13c4005703a30015c0404005706b70015c0b84005700610015c018c005700af0015c023c005704a70015c00ac00d307b10034c089c00d302b50034c17dc00d3062d0034c109c00d301d30034c084400d301c50034c111c00d305850034c178c00d3069d0034c002400d304130034c1f2c071d002b82ac800ae0a06002b83f7800ae005e002b801d800ae0002002b817f800ae0082002b81bb800ae046e002b8197800ae0876002b8257800ae090e002b831c800ae065a002b81ed800ae092a002b83b2800ae0b3e002b8273800ae0782002b827d800ae077e002b82bc800ae0ade002b82b3800ae0abe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3db0015c121c005704950015c1d940057059f0015c139c005703c10015c13ec005703bf0015c15e40057056f0015c159c0057055f0015c162c0057055b0015c1514005704bb0015c0004005700650015c15340057056b0015c15d4005703ad0015c151c0057080b0015c0ecc0057080f0015c1fe4005700330015c01d4005703730015c101c0057) (ReplayFast.packedGroup 0 0x15c00ec005705590015c0cbc0057043b0015c0cb40057))))
def a2 : List (Nat × Nat) := [(0,0xf003800f8060020), (1,0x34a0ff072030415e091), (6,0x1a507f830413e091), (21,0x2000fd078037c10207001f00b403e011), (29,0x7801c007c021), (32,0x1a507f83901be0c105b82c015e0ac), (41,0x9b01d807c03801b807c012007), (75,0x3fc1bc0d806b831816e099), (79,0xe806ed0d284b81c804f01f00c005e02d)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x490037c121c00df04950037c153400df056b0037c15d400df03ad0037c151c00df03db0037c159c00df055f0037c162c00df055b0037c151400df04bb0037c203c00df07f90037c00cc00df012f0037c01bc015f03bb0057c02f4015f00af006ec0ee401bb018d006ec045401bb07e5027f402f60d4e00bd809281a92015f05590057c121c015f04950057c1534015f056b0057c15d4015f03ad0057c151c015f07650057c167c015f04e70057c0f04015f032f0057c10ec015f032d0057c0f6c015f04fb0057c0efc015f05790057c15bc015f05670057c157c015f058b0057c00ec015f03470057c156c015f05450057c12ec015f080b0057c0ecc015f080f0057c1fe4015f00250057c0da4015f00010057c1edc015f00490057c012c015f00770057c0dcc015f006f0057c00cc015f04070057c140c015f07ef0057c12bc015f02ff0057c00bc015f02370057c1f8c015f04f10057c0e8c015f01010057c1adc015f00470057c12a4015f00af005ec023c017b04a7005ec0c44017b00bd006ec075c01bb0223006ec1eec01bb062f006ec17dc01bb0411006ec17ac01bb0427006ec082c01bb0601006ec161401bb0473006ec11a401bb0113006ec1f2c071d00bd8188802f60ab200bd8197802f60a0600bd821d802f60fde00bd8257802f6007600bd8000802f605fe00bd8017802f6046e00bd83f1802f6095200bd8196802f607b600bd8243802f6092a00bd83b2802f60b3e00bd8273802f6078200bd827d802f6077e00bd82bc802f60ade00bd82b3802f60abe00bd82c5802f60a9a00bd82b5802f60aea00bd81d6802f60a8e00bd81c2802f6017a00dd81bb8037601ba00e183168038609f200e182e78038608c600e180ed803860c5e00e182088180201bb0321006ec111c01bb069b006ec0f840b0100bd8253802f6090e00bd8197802f6065a00bd8105802f6053a00bd8302802f60bee00bd830b802f60c5a00bd827c802f60b0e00bd8182802f609a600bd8192802f609a200bd81ea802f60d7600bd819a8126a00df05590037c0cbc00df05030037c10ec00df07ef0037c12bc00df003b0037c000400df02ff0037c00bc00df02370037c1f8c00df04a90037c129c00df080b0037c0ecc00df032d0037c0f6c00df04870037c125400df07650037c167c00df04e70037c0f0400df04fb0037c0efc00df05790037c15bc00df05670037c157c00df058b0037c156c00df05450037c153400df056b0037c15d400df03ad0037c151c00df04070037c08bc00df05f50037c17dc00df04270037c132c00df05850037c10b400df002b0037c0e1400df006f005ec0ee4017b05ef005ec0454017b05a7005ec006c017b001f005ec150c017b0581005ec1044017b0447005ec18bc017b01e903a2401be0ab2006f83c1801be0416006f824c80dda005701d70346400960ab20025824380096092a002582a6800960ad6002582ba80096075a002582a3800960eca002582cf8009609ce002581e080096065e0025821d80096065a002581ed8009609f6002581df800960af2002582b7800960ace002582af800960b160025801d800960ab6002582a28009609760025840580096076600258407800960ff20025801980096025e002580008009605fe00258017800960fde0025828180096080e0025817e8009600ca0025803a800960c72002581b980096095e0025811b80096102a0025827880096074600258080800960d6e0025801580096004a006f8315801be0ce2006f8034801be0776006f8037802f6077200bd80c6802f60d4e00bd8355802f607a200bd8091813fa00df032f0037c10ec00df00690037c121c00df06390037c129c00df02110037c0a6400df06050037c17dc00df04970037c0ae40cd100698159801a6056200698268801a6054204968015c00ec0057002f0015c202c005703b30015c1fbc005705590015c0cbc0057043b0015c0cb4005703db0015c121c005704950015c1d940057059f0015c139c005703c10015c13ec005703bf0015c15e40057056f0015c159c0057055f0015c162c0057032b0015c0b64005706a70015c1aac005703bb0015c0f4400570123027f400960ab200258281800960fde00258017800960076002580008009605fe0025817e8009600ea002581b9800960082002581bb80096065e0025821d80096065a002581ed80096090e0025824a800960eca002582cf8009609ce002581e08009609f6002581df800960af2002582b7800960ace002582af800960b16002582ad800960a8a0025825d8009600ca002582a6800960ad6002582ba80096075a002582a3800961016002581d980096101e002583fc8009600660025820380096095e0025831c80096046e0025840a8009609e2002581d18009602020025835b80096025e0025825380096004a002b8353800ae0d56002b81e8800ae0b0a002b827f800ae041e002b808e800ae0246002b82fb800ae0afe002b81dd800ae044e002b821e800ae070a002b82c0800ae0932002b8086800ae0f0603b88012c1564004b05030012c1fbc004b002f0012c00ec004b00010012c0bfc004b02fd0012c01d4004b03730012c0104004b03770012c0cbc004b043b0012c0cb4004b03db0012c121c004b04950012c1d94004b059f0012c139c004b03c10012c13ec004b03bf0012c15e4004b056f0012c159c004b055f0012c162c004b055b0012c1514004b04bb0012c0194004b054d0012c15ac004b05750012c0eb4004b05470012c202c004b03b30012c203c004b07f90012c00cc004b04070012c12bc004b06390012c08dc004b08150012c13c4004b03a30012c0404004b06b70012c0b84004b00630012c04bc004b02f30012c129c004b002b0012c0eec004b01250012c0634004b06a50012c0ee4004b03110012c0f44004b02110012c13fc004b06050012c16b4004b00250034c00a400d305410034c12e400d3057f0034c101400d307370034c10f400d304f90034c1a7400d3038f0034c0a6400d301c90034c17840f95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaf83f1802be09e200af81d1802be020200af8243802be092a00af82a6802be0ad600af82ba802be075a00af82a3802be065a00af81ed802be0ace00af82af802be0b1600af82ad802be0a8a00af825d802be101e00af83fc802be006600af8097802be065600af816d802be0fca00af8353802be077200af808a813fa00df080b0037c0ecc00df03470037c156400df032f0037c10ec00df003b0037c000400df07650037c167c00df04e70037c0f0400df04fb0037c0efc00df05790037c15bc00df00250037c1edc00df00770037c0dcc00df04070037c140c00df07ef0037c12bc00df03690037c0bfc00df002f0037c08dc00df07e30037c13c400df03a30037c040400df032d0037c012c00df) (ReplayFast.packedGroup 2 0x2be101600af81d9802be0ab200af8197802be087600af801d802be000200af83b2802be0b3e00af8273802be078200af827d802be077e00af82bc802be0ade00af8012802be0f6e00af803b802be06e600af8203802be0a0600af83f7802be095e00af81b4802be05fe00af8017802be046e))))
def a3 : List (Nat × Nat) := [(18,0x1e007001f00b403e011), (21,0x3fc1fa0c105d82bc15a09a), (52,0x1fe0fd07d83dc1c80a2), (55,0x4001e00df04801c007c01f), (87,0x2020f003800f803e011), (94,0x5800fa06102f01600a0020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2581968009607b60025827d80096077e002582bc800960ade002582b3800960abe002582c5800960076002583f780096005e0025800580096001a002581a5800960ab6002582a2800960006002581b9800960a360025840580096076600258407800960ff20025809780096080e002582628009600020025817f80096094e0025800e800960dce002581d180096095a0025827a800960f4e00258393800960666002581868009604d60025840b800960a7a002581cc80096004a005b81dc8016e0986005b808b8016e0d4a005b81898016e0242005b808c8016e0b0e005b82bf8016e0462005b821e8016e0566005b833a8016e0c26005b82f38016e08c606348012c1564004b032f0012c140c004b003b0012c0004004b02ff0012c101c004b04870012c00bc004b000b0012c1314004b043b0012c0074004b03a30012c13d4004b07270012c0c34004b07ef0012c1e9c004b03330012c0084004b08130012c08cc004b04ad0012c1c44004b038f0012c18e4004b04950012c1534004b056b0012c15d4004b03ad0012c151c004b07650012c167c004b04e70012c0f04004b032d0012c0f6c004b04fb0012c0efc004b05790012c15bc004b05670012c157c004b058b0012c0034004b034b0012c156c004b05450012c000c004b03730012c146c004b080b0012c0ecc004b080f0012c1fe4004b012f0012c129c004b02110012c1e0c004b05fb0012c0eec004b06690012c02f4004b041f0012c044c0b09002182ac80086090e0021824a800860a9a002182b5800860aea002181d6800860a8e002183b2800860b3e0021827380086078200218197800860876002181968008607b60021827d80086077e002182bc800860ade002182b3800860abe002182c5800860076002183f780086005e0021800580086001a002181a5800860ab6002182a2800860a06002180018008606e60021828d800861016002181d980086101e002183fc8008601e60021803980086080e002182628008600020021817f800860afa002182678008607460021800e8008605b6002181dc800860042002581b4800960f6e0025801b80096009200258025800960b1e002583b6800960fd6002581868009601fa0025807c80096071e002581cc80096034600258342800960cce002582a1800960336002582c280096022a0025800d8169a004307ef0010c133c004303a30010c0074004302cd0010c00bc004302450010c1564004304870010c12540043054d0010c15ac004305750010c0eb4004305470010c1d940043059f0010c139c004303c10010c0cbc0043043b0010c0cb4004303db0010c13ec004303bf0010c15e40043056f0010c159c0043055f0010c162c0043003b0010c002c0043000d0010c0d2c0043055b0010c1514004305030010c000c004303730010c146c0043080b0010c0ecc0043080f0010c1fe4004300f30010c01cc004304070010c1314004300010010c0bfc0043057d0010c0bf4004300350010c00e4004300610010c18e40043058f0010c1db4004307eb0010c1afc0043030d0010c03f4004300f90010c0bdc004307270010c0e3c004307b30010c0674004301d30010c0a440043068b0010c164c004304930010c010c0043040f0010c189406ed001d82ac80076090e001d824a800760a9a001d82b5800760aea001d81d6800760a8e001d83b2800760b3e001d8273800760782001d8197800760876001d81968007607b6001d827d80076077e001d82bc800760ade001d82b3800760abe001d82c5800760076001d83f780076005e001d800580076001a001d81a5800760ab6001d82a2800760a06001d80018007606e6001d828d800761016001d81d980076101e001d83fc8007601e6001d803980076080e001d8262800760002001d817f80076094e001d82be80076003a002181b4800860f6e002183dd80086006e0021802380086070a002182c7800860eda002183f5800860d7e002181868008601fa0021807c8008605f60021802e8008600b6002181c7800860732002182cb800860a82002180d180086052a00218345800860caa002180cd80086045a04ca800ec1564003b0487000ec1254003b054d000ec15ac003b0575000ec0eb4003b0547000ec1d94003b059f000ec139c003b03c1000ec0cbc003b043b000ec0cb4003b03db000ec13ec003b03bf000ec15e4003b056f000ec159c003b055f000ec162c003b003b000ec1fbc003b002f000ec002c003b000d000ec0d2c003b055b000ec1514003b0503000ec000c003b0373000ec146c003b080b000ec0ecc003b080f000ec1fe4003b00f3000ec01cc003b0407000ec1314003b0001000ec0bfc003b04a7000ec15f4003b02fd000ec00d4003b0039000ec0184003b0639000ec163c003b06e7000ec1db4003b0377000ec1fac003b06bf000ec03f4003b00f9000ec010c003b038f000ec1ecc003b029102c94002e0076000b80008002e005e000b83f78002e0ab2000b83b28002e0b3e000b82738002e0782000b827d8002e077e000b82bc8002e0ade000b81978002e0876000b82038002e090e000b81a38002e0016001d81a58007609b6001d811c800760992001d838c8007609b2001d81b98007600ea001d803b81eda001703470005c00ec001700010005c0bfc0017002f0005c202c001703b30005c1fbc001705590005c0cbc0017043b0005c0cb4001703db0005c121c001704950005c1d940017059f0005c139c001703c10005c13ec001703bf0005c15e40017056f0005c159c0017055f0005c162c0017055b0005c15140017054d0005c15ac001705750005c0eb4001705470005c140c001704070005c203c001704bb0005c1fe4001700330005c023c001700250005c0da4001707b70005c01240017004b0005c011c001700770005c0dcc001704af0005c08dc001707e30005c13c4001703a30005c0404001706b70005c02bc0017006f0005c18ac001705190005c0c84001703770005c1a6c0017001d0005c0084001704ff0005c002c0971) (ReplayFast.packedGroup 3 0x3c10021c0f6c008704fb0021c0efc008705790021c15bc008705670021c157c0087058b0021c002c0087000d0021c0d2c0087055b0021c1514008700030021c0dcc0087051b0021c202c008703b30021c203c008707f90021c01cc008704070021c1314008702ff0021c129c0087030d0021c1c9c008704f50021c0e8c0087076d0021c03f4008700f90021c1afc0087038f0021c0e64008707b30021c0674008701d30021c0a44008706670021c197c008705930021c068400870043002dc19a400b7048b01bb400960ab200258243800960a06002581978009608760025831c8009600420025824a800960a9a002582b5800960aea002581d6800960a8e002583b2800960b3e00258273800960782))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5590021c00bc008707ef0021c0bf4008700250021c0b64008704870021c140c008702db0021c130c0087053d0021c0914008704950021c15340087056b0021c15d4008703ad0021c151c0087057d0021c0cbc0087032d0021c00e40087058f0021c10ec008706390021c00ec008700010021c0184008700350021c1d940087059f0021c139c0087) (ReplayFast.packedGroup 0 0x87))))
def a4 : List (Nat × Nat) := [(5,0x7802400e003e), (14,0x10007801c009e03e), (16,0x78037c0e003e), (18,0x10007802b00e003e), (33,0xf0038014407c02d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35821d800d6065a003581ed800d6090e0035824a800d60eca003582cf800d609ce003581e0800d609f6003581df800d60af2003582b7800d60ace003582af800d60b16003582ad800d60a8a00358281800d60fde00358000800d6060e00358295800d60192003581b9800d6003a003581a3800d60976003583fa800d60016003581d9800d60186003581c2800d6018e003581bb800d609160035840d800d60a7e003582a6800d60ad6003582ba800d6075a003582a3800d6101e00358080800d60076003581dc800d60f06003581dd800d6006a004383db8010e0fc2004383ee8010e025a0043806a8010e09fe004383558010e0132004380bc81b42006b0101001ac14ac006b055b001ac1514006b032f001ac0cb4006b00350021c1d2c008700b90021c04b4008700d50021c1b44008700bd0021c0f4c0087077f027f400ee0a56003b8005800ee0766003b82ac800ee0a06003b83f7800ee0002003b8183800ee0192003b81b9800ee003a003b81a3800ee0202003b8197800ee0876003b8196800ee07b6003b8243800ee092a003b83b2800ee0b3e003b8273800ee0782003b827d800ee077e003b82bc800ee0ade003b82b3800ee0abe003b82c5800ee0ab6003b82a2800ee0976003b83fa800ee0186003b81c2800ee018e003b81bb800ee0916003b840d800ee0a7e003b82a6800ee0ad6003b82ba800ee075a003b82a3800ee101e003b8017800ee0f6e003b83f0800ee0fba003b8096800ee09fe003b808a81a9a005f052b0017c156c005f05450017c1d2c005f012d0017c0354005f06a70017c0454005f01650017c13fc005f00b703684009609160025829e80096065e0025821d80096095e00258243800960a32002580108009609860025814e800960c5a0025827c8009605720025826880096092e0025822480096088a002580e0800960c4a00258157818c2004304af0010c1464004302b50010c18b4004302a50010c0a8c004304d10010c125c004304570010c116c004301df0010c19bc004302c7033b40076065e001d820380076090e001d837880362001700010005c0c1c001707ef0005c1564001705030005c0cbc0017043b0005c121c001704cd0005c002c003b034b000ec1fdc003b0373000ec0314003b00c1000ec0ddc003b0385000ec122c003b053d000ec149c003b06f7000ec0074004304c30010c0a740043060b0010c11ec004302bb0010c125c004304d10010c11b4004302710010c06b40d01001d837b80076099a001d815a800760c16001d81528007608d6001d826880076092e001d80d98007604ee001d823e8196a001707ef0005c1334001700010005c0c1c001705590005c140c0017032f0005c10ec001704870005c0324001700c30005c031c001703730005c0e14001703770005c12bc001705190005c122c00170527029e400060fde000182ac80006065e0001821d80006065a000181ed80006090e0001824a800060eca000182cf8000609ce000181e08000609f6000181df800060af2000182b7800060ace000182af800060b16000182ad800060a8a000182a6800060ad6000182ba80006075a000182a3800060a06000184058000607660001801780006007600018005800060006000180068000606e6000181a580006101e0001828d800060ff20001809780006003a000181958000605b20001816d800060776000181dc80006000200218353800860d560021808a80086024604fe8000c1fbc0003002f0000c0074000302db0000c0ee40003003b0000c0004004305590010c0cb4004307650010c167c004304e70010c0f04004304fb0010c0efc004305790010c15bc004300250010c1edc0043004b0010c0124004303690010c121c004304950010c15340043056b0010c15d4004303ad0010c151c0043032f0010c10ec004303db0010c159c0043055f0010c162c0043000b0010c00340043034b0010c156c004305450010c140c004300030010c0dcc0043051b0010c202c004303b30010c203c004307f90010c101c004304c50010c0bfc0043030d0010c1c9c004304f50010c0e8c004300fd0010c03e40043038f0010c0e64004301a30010c1a14004306670010c150c0043019b0010c1614004301150010c006c0b4d001d801d800760002001d82ac80076065a001d83b2800760b3e001d8273800760782001d827d80076077e001d82bc800760ade001d8012800760f6e001d8023800760096001d80248007606d2001d8254800760042001d824380076092a001d82a6800760ad6001d82ba80076075a001d82a380076065e001d821d8007607b6001d82b3800760abe001d82c5800760fde001d8017800760016001d8006800760696001d82ad800760a8a001d8281800760006001d81b9800760a36001d8405800760766001d8407800760ff2001d809780076080e001d82628007605fe001d825380076003a004383dd8010e0746004381c28010e095a0043827a8010e0e22004384098010e0f4e004383938010e071e0043811a8010e0666004381868010e04d60043840b8010e06ee0043829f8010e0732004383fe8010e05e2004381e78010e0242004380138010e0a2a004383528010e0222004380858010e0772004382c08010e0f06004381098010e087a004383848010e0776004382fd8010e0afe004382ee8010e0926004380ba8010e03ce004380f88010e0b6e00438185819ea004b05590012c121c004b04950012c1534004b056b0012c15d4004b03ad0012c151c004b07650012c167c004b04e70012c0f04004b032f0012c10ec004b032d0012c0f6c004b04fb0012c0efc004b05790012c15bc004b05670012c157c004b058b0012c00ec004b07ef0012c00bc004b000b0012c0034004b034b0012c156c004b05450012c140c004b00030012c0dcc004b051b0012c202c004b03b30012c203c004b07f90012c04bc004b02fd0012c00940087032b0021c0b64008702db0021c0eec008703b90021c010c00b706a7002dc1aac00b70115002dc048c09fd) (ReplayFast.packedGroup 3 0x1001dc0c1c0077052b001dc032400770373001dc007400770347001dc0cbc0077043b001dc101c007704f1001dc1fc40077032d001dc0f6c00770487001dc125400770765001dc167c007704e7001dc0f04007704fb001dc0efc00770579001dc15bc00770567001dc157c0077058b001dc156c00770545001dc12ec007700c3001dc0e14007700c7001dc0ddc00770025001dc1fd40077000b001dc0ecc0077048b001dc206c0077053f001dc14f4007704af001dc15340077056b001dc15d4007703ad001dc151c0077080f001dc1e54007702bf001dc0ad4007703b9001dc19cc0077002f001dc0a94007702a3001dc0da4007704d1001dc125c007701d7001dc096c0ced003582ac800d6065e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x35821d800d6019200358061800d6018e003581b9800d6070a003581bb800d6095e00358245800d60a7a00358012800d6006a003b81d1800ee099e003b801d8010e0be2004381558010e053a004383398010e05720043815d8010e092e004382688010e038200438127818c2007707ef001dc00d4007703a3001dc133c00770559001dc140c0077) (ReplayFast.packedGroup 0 0x358295800d6001600358000800d6060e003583f7800d60ab200358281800d6065e))))
def a5 : List (Nat × Nat) := [(0,0x3c00e003e), (5,0x7803840e0041), (14,0x34a0ff07202f815e091), (16,0x2000ff07e83d41c80be05d82dc15e0a2), (18,0xd284001fe0e405f02ec16e0af), (23,0x5a606002000f207503081780a0030016808002200e), (26,0xf006001c004001f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1005bc0ddc016f0385005bc0a94016f02a3005bc122c016f04d1005bc125c016f053d005bc06cc016f025b005bc0b040cb5008f83f78023e0ab2008f82438023e092a008f82a68023e0ad6008f82ba8023e075a008f82a38023e0eca008f82cf8023e09ce008f81e08023e0a56008f80058023e0766008f80008023e060e008f801a8023e0696008f826d8023e0086008f81a38023e09f6008f81df8023e0af2008f82b78023e0fea008f80238023e0076008f81dc8023e0326008f80578023e0746008f82818023e065e008f821d8023e095a008f82038023e09be008f83928023e00ba008f815e8023e0ce6008f83978023e011e00b7805b803260d4e00c9834f80326091e00c982bf80326087a00c982c08032607c600c98064803760e7600dd82f3803760cfe00dd8233803760a4200dd812e8037608be00dd832180376092600dd831380376084200dd8205803760bc607ca8064c0c4c019307ef0064c0e8c019305590064c140c0193032f0064c10ec019304ad0064c0004019303070064c101c019304df0064c1c94019304db0064c19cc019304870064c1cbc019300430064c0cb4019303db0064c1254019307650064c167c019304e70064c0f04019304fb0064c0efc019305790064c15bc019305670064c157c0193058b0064c1494019302a30064c125c0193070b0064c096c019304930064c19fc0193065b0064c06fc019302530064c10b4019306470064c14d4019306430064c161c019301e30064c11e40193051d0064c0f640ca100b783f7802de0a5600b7801a802de069600b7802e802de057a00b78000802de060e00b7826d802de0ab200b78281802de065e00b7821d802de090e00b7824a802de0a9a00b782b5802de0aea00b781d6802de0a8e00b783b2802de0b3e00b78273802de078200b78005802de076600b78021802de068e00b7827d802de077e00b782bc802de0ade00b783fa802de008e00b7801d802de077200b780c9802de015e00b781d1802de095a00b78339802de080e00b7826f802de025a00b78030802de019200b7831c802de016e00dd840a80376039a00dd80e180376088200dd822680376089600dd80e7803760c8e00dd83e5803760c9600dd83908124a019307ef0064c0e8c019305590064c140c0193032f0064c10ec019304ad0064c0004019303070064c101c019304df0064c1c94019304db0064c010c0193052b0064c002c019304a90064c1f8c019301ef0064c0794019301ed0064c191c0193014b00bd402de09a200b782ac802de0eca00b782cf802de09ce00b781e0802de09f600b781df802de0af200b782b7802de000200b78183802de006a00b781a5802de0fde00b7826d802de008600b781a3802de0a5600b783fa802de001600b781d9802de008e00b78096802de00c200b78098802de02d200b7801d802de00ba00b7815e802de011e00b78281802de065e00b7821d802de090e00b7824a802de0a9a00b782b5802de0aea00b781d6802de0a8e00b781dc802de032600b78057802de074600b78256802de0ce600b78190802de080e00b7826f802de0e4a00b78196802de016e00c981bb803260e7600c982f380326011a00c9805f803260cfe00c98231803260da200c9836e80326070a00c982908032608be00c9822880326060a00c9831a8032609c600c9837a8143a016f0559005bc0cbc016f0407005bc10ec016f04df005bc1fbc016f0503005bc12b4016f0001005bc0c1c016f0487005bc18e4016f0815005bc070c016f0647005bc136c016f0043005bc0cb4016f03db005bc1254016f0765005bc167c016f04e7005bc0f04016f04fb005bc0efc016f0579005bc15bc016f0567005bc157c016f058b005bc156c016f0545005bc0a8c016f0497005bc096c016f0479005bc0784016f067f005bc124c016f0541005bc094c016f0415005bc1ba4016f03cb005bc14d4016f0643005bc1a44016f0455005bc19440a3900af8197802be087600af8196802be07b600af8243802be092a00af827d802be077e00af82bc802be0ade00af82b3802be0abe00af82c5802be0ab600af82a2802be0a2600af8030802be025a00af8039802be022a00af8086802be09fe00af82c0802be087a00af82bf802be024e00af808e81aaa011f05590047c1d94011f059f0047c139c011f03c10047c121c011f04950047c1534011f056b0047c15d4011f03ad0047c151c011f03b90047c0434011f05810047c0cbc011f043b0047c0cb4011f03db0047c13ec011f03bf0047c15e4011f056f0047c159c011f055f0047c162c011f01150047c1614011f07ef0047c136c011f00010047c0c1c011f05030047c101c011f04af0047c1364011f06730047c1c64011f04250047c0a84011f006f0047c17cc011f01cf040a401ce0d4e00738247801ce0252007382bf801ce087a05808037c156400df07650037c167c00df04e70037c0f0400df04870037c125400df054d0037c15ac00df05750037c0eb400df05470037c140c00df03110037c044400df010d0037c0e3c00df05810037c112c0f9500618197801860876006181968018607b60061824380186092a006182b3801860abe006182c5801860ab6006182a2801860fc2006183a581eda00bb07ef002ec136c00bb0001002ec0c1c00bb0559002ec140c00bb032f002ec10ec00bb005b002ec12bc00bb0373002ec031400bb00c1002ec0ddc00bb0385002ec0ad400bb048b002ec182c00bb053d002ec0a9400bb046b002ec134400bb0497002ec06cc00bb047d002ec11fc00bb065b002ec0b240cdd005b83158016e00d206708023c1564008f00010023c0c1c008f07ef0023c136c008f00430023c0d1c008f032f0023c10ec008f04070023c0404008f03a30023c137c0fe1004381978010e0876004382038010e090e004382768010e0a520718801dc000400770307001dc1fbc00770559001dc140c0077032f001dc10ec00770783001dc1e54007704af001dc0dcc007700c5001dc030400770377001dc122c0709) (ReplayFast.packedGroup 3 0x5670047c157c011f058b0047c156c011f05450047c144c011f00610047c04b4011f00730047c0174011f05810047c10f4011f057f0047c046c011f01270355401760252005d8087801760d56005d8091813fa0077052b001dc002c007703b3001dc00d40077034b001dc011c00770559001dc1d940077059f001dc139c007703c1001dc13ec007703bf001dc15e40077056f001dc000400770307001dc1fbc007704db001dc010c00770347001dc1fd400770487001dc12540077054d001dc15ac00770575001dc0eb400770547001dc140c0077032f001dc10ec0077003b002ec0ee400bb0193002ec0174011f02bd0047c02bc011f03a30047c12b4011f06730047c023c016f0373005bc0314016f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb78021802de090e00b78229802de08ba00b78230802de056e00b7833f802de0c4e00b7824b802de04a600b7838a802de08e600b78210802de0a6a00b78321802de0a4a00b78323802de099600b780f1802de086200b782f681472011f032f0047c10ec011f032d0047c0f6c011f04870047c1254011f04fb0047c0efc011f05790047c15bc011f) (ReplayFast.packedGroup 1 0xb783f7802de09b600b782ac802de065e00b7821d802de080e00b78000802de060e00b7826c802de0e3200b78281802de095e))))
def a6 : List (Nat × Nat) := [(29,0xfd07803000e0020), (33,0x1a506f02f813e091), (35,0xf004f81c00c2051), (45,0x8003fc1fa0ee072037817c0a2), (46,0xb4c16004001f40c205902b814009e020), (48,0x3110694220050018008002200e), (55,0x7b83c01d008803c81c00c2059), (57,0x6ee362858010006102c014009e020), (71,0x1bb8d8a1a504001f40c205002780c0040011), (87,0x1bb8d8a1a504001e40c205002780c0040011), (91,0x1f80fb07803801b60d106782bc13e070)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ef005fc0b74017f0211005fc1974017f01cf005fc140c017f0495005fc1534017f056b005fc15d4017f03ad005fc151c017f057d005fc0cb4017f0765005fc167c017f04e7005fc0f04017f04fb005fc0efc017f0579005fc15bc017f02f9005fc1edc017f0039005fc163c017f04cd005fc1f9c017f03a3005fc2014017f006d005fc0dcc017f043b005fc1bf4017f0347005fc01d4017f0719005fc0b9c017f06eb005fc0f6c017f0567005fc157c017f058b005fc156c017f0545005fc0ddc017f00cd005fc0114017f0385005fc1384017f06cb005fc0894017f0597005fc0bec017f0057005fc1454017f02b9005fc1504017f0275005fc1064017f0633005fc17fc017f06f50269402de099a00b78243802de065e00b78196802de0efa00b7814e802de0cca00b7830a802de0b8a00b7819a8134a011b05590046c140c011b07ef0046c1334011b000b0046c121c011b032f0046c101c011b04c70046c0b74011b006d0046c0dcc011b03bb0046c129c011b00010046c0c1c011b043b0046c0344011b00d30046c0e14011b03770046c1464011b048b0046c1df4011b053d0046c18e4011b04c30046c082c0f8d006d84018200200ab0559002ac121c00ab032f002ac101c00ab000b002ac131c00ab07ef002ac0b7400ab04cd002ac140c00ab030d002ac1eb400ab060f002ac186400ab070f002ac0e8c00ab04eb002ac0e3c00ab00f701cc400ee0ab2003b8243800ee065e003b8203800ee0016003b8263800ee0fde003b816e800ee099a003b8253800ee0002003b8183800ee0876003b8196800ee07b6003b824a800ee0eca003b82cf800ee09ce003b81e0800ee09f6003b81df800ee0af2003b82b7800ee0ace003b82af800ee0b16003b82ad800ee0a8a003b8281800ee0f22003b83b1800ee00b6003b81d1800ee061a003b8257800ee06e6003b827b800ee006a003b81a5800ee0dfa003b8404800ee0e32003b81a3800ee05f2003b80db800ee0f62003b8375800ee0f6e003b81c2800ee060a003b8118800ee00ea003b802a800ee019a003b828a800ee0b0e003b8030800ee06ee003b80d3800ee001e003b8036800ee100e003b8379800ee0d92003b829a800ee0cc6003b820c800ee063a003b8132800ee091a003b8328800ee08be051c801ac1564006b032f001ac10ec006b07ef001ac140c006b0001001ac0c1c006b04cd001ac002c006b02dd001ac016c006b04af001ac0dcc006b0487001ac101c006b04c7001ac129c006b00d1001ac034c006b0385001ac0ddc006b02b5001ac1ec4006b0227001ac1a1c006b02a5001ac18e4006b05f5001ac1344006b01ef001ac09dc0c25000b82ac8002e065e000b821d8002e065a000b81ed8002e090e000b824a8002e0eca000b82cf8002e09ce000b81e08002e09f6000b81df8002e0af2000b82b78002e0ace000b82af8002e0b16000b82958002e0016003581d9800d6103a00358295800d60016003581d9800d6000200358183800d60fde003582ac800d60eca003582cf800d609ce003581e0800d609f6003581df800d60af2003582b7800d6090e0035824a800d60a9a003582b5800d60aea003581d6800d60a8e00358281800d6065e0035821d800d6080e0035801a800ee0696003b826d800ee0086003b81a3800ee0fea003b8023800ee0076008d81dd802360322008d8047802360746008d826f80236011a00b78409802de054e05f08046c1fbc011b05590046c121c011b04950046c1534011b056b0046c15d4011b03ad0046c151c011b07650046c167c011b04e70046c0f04011b052b0046c002c011b03b30046c0004011b03070046c00d4011b034b0046c136c011b00430046c0d1c011b04fb0046c0efc011b05790046c15bc011b07f50046c011c011b003b0046c0eec011b01910046c023c011b03a30046c140c011b032f0046c10ec011b04ad0046c101c011b04df0046c1c94011b008d005bc19cc016f0373005bc0314016f00c1005bc0ddc016f0385005bc0aec0191008d82ac80236090e008d824a802360a9a008d82b5802360aea008d81d6802360a8e008d83b2802360b3e008d8273802360782008d8295802360016008d81d9802360002008d818380236006a008d81a5802360fde008d826d802360086008d81a38023609f6008d81df802360af2008d82b7802360fea008d8023802360076008d81dd802360322008d8047802360746008d8197802360876008d81968023607b6008d82b3802360abe008d82c5802360ab6008d82a2802360a06008d820380236095e008d826c802360e4a008d833980236016e008d82bf8023601ba008d824780236025a008d80988023600c2008d80648023606ee008d8046802fe017e00e1836880386070a00e1805c80386017600e1815c803860f6e00e182c38038609fe00e1837d80386000e00e1820f803860a8600e181e381692019304d10064c1fbc019304db0064c15640193032f0064c10ec019304070064c0004019303070064c1c64019301ad0064c032401c306910070c10a40a2900dd8005803760ab200dd819780376087600dd83f7803760a0600dd825780376000200dd81838037609b600dd833980376016e00dd826880376080e00dd826c803760e3200dd802180376065a00dd81ed80376090e00dd824a803760eca00dd82cf8037609ce00dd81e08037609f600dd81df803760af200dd82b7803760ace00dd82af803760b1600dd818880376019200dd81bb80376017e00dd81c280376057200dd824b803760df600dd812780376092600dd8340803760cfe00dd80ee80376084200dd8290803760c9200dd8323803760b0a00dd8321803760dde00dd82348037607a200dd832281f2a019304d10064c1564019300010064c0c1c019307ef0064c136c019300430064c140c0193032f0064c10ec019304070064c06b4019306910064c189c019306810064c177c019302670064c094c0193024f0064c0944019305350064c190c019304970064c124c019304770064c105c0a39) (ReplayFast.packedGroup 3 0xc18060803160a7600c5810c80316042e00c583058031608d600c5834a8179a018304870060c0cbc018304070060c131c018304a70060c0b74018306eb0060c0cb4018301b70060c13bc018304cd0060c1df4018308070060c19a40183041f0060c10e40183042f0060c186c018306f30060c06b40bc900bf8005802fe011a00bf81a5802fe101200bf81dd802fe0ab200bf8243802fe065e00bf8203802fe098e00bf83f7802fe05ba00bf8253802fe000200bf8183802fe0a0600bf821d802fe042200bf832e802fe038600bf80e7802fe017e00c1805b81be2017f000b005fc0234017f034b005fc2024017f0559005fc0cbc017f04a7005fc0004017f0307005fc121c017f0407005fc131c017f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b002ac0eec00ab0055005fc01b4017f0373005fc0234017f034b005fc1bf4017f0809005fc1c64017f0347005fc0be4017f02e7005fc1edc017f0075005fc0184017f0071005fc02fc018b04c30062c14f4018b03330062c0304018b06f90062c1bdc0a7500c1824380306065e00c1820380306098e00c182538030605ba00c1837580306099a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x765001dc167c007704e7001dc0f04007704fb001dc0efc00770579001dc15bc00770503001dc0cbc0077043b001dc101c00770487001dc1334007702dd001dc131c0077) (ReplayFast.packedGroup 0 0x1dc002c00770001001dc0c1c007707ef001dc15640077))))))
def a7 : List (Nat × Nat) := [(5,0x3c0180070), (26,0xfd07803840e001f), (29,0x7803840e0020), (54,0xd284001fe0e406f030415e0a0), (70,0xfc07803840e001f), (91,0x6942000ff07e03e41de0e8072038417c0b805b82a414c07d), (96,0xd283fc1f80f807783841820be05982a413e07d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x780068001e068e0007801d8001e0766000780238001e090e000781978001e080e000782648001e00360007800f8001e07720007821d8001e065a000781ed8001e092a000783b28001e0b3e000782738001e07820007827d8001e077e000782bc8001e0ade000782b38001e0abe000782c58001e0ab6000782a28001e0a06000780008001e060e0007816c8001e00b6000782578001e06e6000782568001e07460007827b8001e063e000782538001e0a9a000782b58001e0aea000781d68001e0a8e000782be8001e000e003d8182800f6045e003d8118800f60c72003d81b4800f60a2a003d82c3800f6040e003d8373800f60072003d803a800f6034e003d8007800f60386003d82c7800f600c2003d8057800f60c52003d8312800f600e2003d8078800f605de003d8235800f60d96003d82d7800f60b26003d81fc800f6025606c68003c121c000f032f0003c101c000f04c90003c10ec000f032d0003c0f6c000f04950003c139c000f03c10003c13ec000f03bf0003c15e4000f056f0003c159c000f055f0003c162c000f055b0003c1514000f04f70003c129c000f057d0003c17d4000f06eb0003c17e4000f02ff0003c1404000f03030003c0824000f00610003c02bc000f00370003c132c000f05850003c01c4000f00f10003c045c000f058f0003c001c007b06cb001ec16a4007b003d001fc00fc01bb02eb006ec12e401bb0793006ec18a401bb00ed006ec06c401bb06c3006ec049c0afd00c5800d80316003e00c581dc803160ab200c5819780316087600c581968031607b600c5824380316092a00c583b2803160b3e00c5827380316078200c5827d80316077e00c582bc803160ade00c582b3803160abe00c582c5803160ab600c582a2803160fde00c5828180316000200c5818380316001600c5816c8031600b600c582578031606e600c5825680316074600c5827b80316007600c581d9803160a9a00c582b5803160aea00c581d6803160a8e00c582be80316101e00c580688031600aa00c581c2803160a7e00c5815a80316044e00c581f680316019200c582c780316068e00c5806e8031600ea00c5803b81eda003f0559000fc0cbc003f043b000fc1fbc003f0503000fc0004003f0307000fc002c003f02d9000fc016c003f04af000fc0dcc003f0327000fc129c003f0407000fc121c003f0323000fc1e0c003f0333000fc0154003f034b000fc1324003f0719000fc1f24003f0639000fc1bac003f0211000fc1ebc003f0231000fc1cfc003f065d000fc0a74003f0515000fc108c003f01c303124006e0016001b83f78006e05b2001b82ac8006e094e001b80008006e060e001b82818006e065e001b821d8006e080e001b82438006e065a001b826d8006e0696001b80628006e0036001f81bb8007e01a6001f80678007e06e6001f81c28007e0a0a001f815a8007e044e001f82fa8007e0bee001f82138007e0996001f82168007e086a001f82718007e0c12001f837a81302003700e1000dc002c003707ef000dc0b6400370001000dc0c1c00370559000dc140c0037032f000dc10ec0037001b000fc0ad4003f0227000fc18b4003f0447000fc0a8c003f04d1000fc125c003f044f000fc116c003f0613000fc11e40d19001b80708006e018a001b81dc8006e0fde001b826d8006e0696001b82ac8006e065e001b821d8006e065a001b81ed8006e090e001b824a8006e0eca001b82cf8006e09ce001b81e08006e09f6001b81df8006e0af2001b82b78006e0ace001b82af8006e0b16001b82ad8006e0a8a001b82678006e0746001b82748006e062a001b80058006e05b2001b801d8006e0766001b82538006e0002001b81838006e0a9a001b82b58006e0aea001b81d68006e0a8e001b82818006e080e001b81c28006e01a2001b80188006e06e6001b82828006e0006001b80208006e068e001b817e8006e045e001b83db8006e0d06001b82fb8006e0606001b82138006e0996001b82c28006e022a001b80038006e0036001f82d381aca0037032f000dc10ec00370407000dc14940037032d000dc0f6c00370487000dc1254003704fb000dc0efc00370579000dc15bc00370567000dc157c0037058b000dc156c00370545000dc006c003f001f0071c150c01c705810071c104401c704470071c1d1401c701e9031740386018a00e181dc803860fde00e1826d80386069600e182ac80386065e00e1821d80386065a00e181ed80386090e00e1824a803860eca00e182cf8038609ce00e181e08038609f600e181df803860af200e182b7803860ace00e182af803860b1600e182ad803860a8a00e1826780386074600e1827480386062a00e180058038605b200e1801d80386076600e1800080386060e00e182a6803860ad600e182ba80386075a00e182a3803860afa00e1828180386095e00e1816a8038606e600e180688038600aa00e181c2803860a7e00e181138038607da00e182c780386019200e181a38038601ba00e1803a8038600ee07b6806ec040401bb031f006ec0cbc01bb043b006ec0cb401bb03db006ec121c01bb0495006ec139c01bb03c1006ec13ec01bb03bf006ec15e401bb056f006ec159c01bb055f006ec162c01bb055b006ec151401bb0061006ec02bc01bb012d006ec03c401bb0117006ec1b1c01bb06c3006ec1a9401bb03e9006ec0c4c01bb057f006ec184c01bb043d006ec11d401bb0581006ec165c01bb00e3006ec03b4097100c9825380326065e00c9820380326090e00c98262803260fda05f48062c1fbc018b04db0062c0d2c018b000b0062c0b64018b05590062c129c018b00010062c0c1c018b05030062c0cbc018b043b0062c121c018b07830062c0ccc018b00550062c0dcc018b04af0062c1414018b00bf0062c14ec018b02b50062c089c018b062d0062c17dc018b04470062c0aa4018b04d10062c113c0c1100bf8191802fe065e00bf821d802fe080e00bf8243802fe053a0740802ac000400ab00d1002ac034c00ab0385002ac122c06ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x783f78001e0a06000781978001e0876000782038001e090e000781968001e05b20007800d8001e00b6000782578001e06e60007800f8001e018a000781a58001e099200078003800f606ee003d8066800f6070a003d815a800f6044e003d83d8800f60bea003d831c800f603de003d80f2800f609ca003d82fe800f60dea04c08003c1564000f04870003c0cbc000f04070003c002c000f00c50003c0d2c000f04c90003c10ec000f07ef0003c140c000f00010003c0c1c000f02d90003c006c000f005b0003c12bc000f03730003c129c000f0007001ec0bec007b005f001ec0e14007b02b5001ec089c007b0687001ec17f4007b01ff02fc4001e0ab2000783f78001e0016000780628001e0696) (ReplayFast.packedGroup 2 0x1f80ff8007e03fa001f83168007e09f2001f83178007e03b605ce800dc129c0037032f000dc101c00370487000dc0cb40037020b000dc0a7400370701000dc13e400370617000dc1344003704d3000dc126c0037033502e24001e0ab2000780058001e094e000780008001e060e))))
def a8 : List (Nat × Nat) := [(3,0x7e83c00e0020), (13,0x1a508003fc1f80f907703901be0c105f02e816e0b0), (15,0x8003fc1f80ee05f02e81720b705982c015e0ad), (42,0x1b307801c005e01f), (95,0x34a10007f83f41f20e405f02dc160040), (100,0x6942000e406082f8178091)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29d0011c1a240047058f0011c017c0047047b0011c0aec004705970011c0324004705f70011c15fc004700e90011c0d1c004702ff0011c0404004700610011c03c40d85001f82ac8007e065e001f821d8007e065a001f81ed8007e090e001f824a8007e0eca001f82cf8007e09ce001f81e08007e09f6001f81df8007e0af2001f82b78007e0ace001f82af8007e0b16001f82ad8007e0a8a001f83f78007e0a06001f80008007e060e001f80048007e0a32001f82578007e06e6001f82568007e0746001f827b8007e000e001f81dd8007e0076001f81d98007e0016001f82a68007e0ad6001f82ba8007e075a001f82a38007e080e001f82648007e001a001f80238007e068e001f800f8008e0772002380c68008e011e0023803a8008e00ee07b6800fc0cbc003f043b000fc1464003f0301000fc129c003f04fb000fc0efc003f0579000fc15bc003f0487000fc0c8c003f020b000fc1a24003f065d000fc1f1c003f047b000fc0bfc003f0639000fc125c003f0061000fc1ce4003f06ed000fc04b4003f0581000fc0c44003f0129005e40026000e0009800580026000200098183800260fde000982ac800260a0600098197800260876000982438002609b6000981a580026003e000981bb8002601a6000980678002606e6000981c280026095e0009828280026007a00098261800260a7a000981998002600120023810c8008e042a002383168008e0c5e002382238008e08e205e68004c007c001303770004c0004001305590004c001c001304870004c140c001307ef0004c0c1c0013000b0004c136c0013034b0004c034c001303730004c033c001303850004c00f4001304c30004c14f4001303310004c020c001303330004c0ee40013003b0004c0ecc001304cf0004c0e8c001300030004c0d1c001301010004c0cbc0013043b0004c1414001304af0004c008c001303150004c0eec001304a70004c0cb4001303db0004c1254001307650004c167c001304e70004c0f04001304fb0004c0efc001305790004c15bc001305670004c157c0013058b0004c101c001305f50004c17dc001304270004c1614001305ef0004c0454001308150004c074c001301d10004c0714001300bd0004c18bc0013069d0004c16940013021f0004c104c001300090062c18b4018b038f0062c111c018b05e303e5400f6065e003d821d800f60a0a003d8257800f6094e003d8203800f6090e003d801e80316044600c5831c80316042200c5838080316018a00dd83168037609fa00dd815c80376051e04968062c0cbc018b043b0062c12bc018b04870062c0cb4018b04470062c0b4c018b02990062c1344018b04970062c116c018b01df0062c17fc018b062f0062c0724018b06330062c1bd409a5003d8197800f60876003d8282800f6095e003d8253800f6080e003d8243800f6065a003d82fa800f60bee003d8213800f60422003d8265800f60c72003d8216800f60862003d80eb800f60caa003d8317800f60a22003d8337800f608ee003d8169800f608b2003d824b800f609a2003d8234800f6087e003d8301800f60dea04d2800fc1fbc003f04cf000fc0e8c003f0559000fc0cbc003f043b000fc0cb4003f03db000fc121c003f0495000fc1d94003f059f000fc139c003f03c1000fc13ec003f03bf000fc15e4003f056f000fc159c003f055f000fc162c003f055b000fc1514003f04db000fc0d2c003f04e9000fc0c54003f0007000fc00ec003f03b3000fc002c003f04a7000fc0004003f0307000fc1534003f056b000fc15d4003f03ad000fc151c003f057d000fc140c003f001f001ec0094007b048b001ec0dcc007b053d001ec14fc007b04c3001ec0fb4007b020b001ec0a74007b058f001ec1db4007b005f001ec0324007b05f7001ec00f4018b03470062c0bfc018b062d0062c13e4018b01010062c0184018b02b90062c15fc018b00f10062c165c018b00e903614017e0416005f82538017e065e005f821d8017e080e005f82438017e0446005f81128017e0c72005f828a8017e007e005f832e8017e0e02005f82108017e09fa005f80e481892007f01c3001fc073c007f0625001fc108c09f9003d83f7800f6099e003d81d1800f60ab2003d83b2800f60b3e003d8281800f60002003d8183800f6003e003d8012800f606e6003d8243800f6092a003d82a6800f60ad6003d82ba800f6075a003d82a3800f60afa003d8196800f60916003d829f800f607da003d82c7800f60eda003d8003800f60a7a003d8261800f6053a003d8005800f60416003d8197800f60876003d81ed800f609ce003d81e0800f609f6003d81df800f60af2003d82b7800f60ace003d82af800f60b16003d82ad800f60a8a003d826d800f60696003d8274800f6062a003d81dd800f60076003d81d9800f6094e003d8064800f60bee003d81a3800f605fe003d8080800f600c2003d8096800f601e2003d805e800f60d8e003d8361800f60622003d81ef800f609fa003d82c0800f608ca003d821e800f60b26003d82bf800f601ca003d8075812e2003f07ef000fc133c003f03a3000fc136c003f034b000fc0c54003f0007000fc0eec003f003b000fc0ecc003f0559000fc002c003f04a7000fc0004003f0307000fc0cbc003f043b000fc0cb4003f03db000fc121c003f0495000fc1d94003f059f000fc139c003f03c1000fc13ec003f03bf000fc15e4003f056f000fc159c003f055f000fc162c003f0503000fc101c003f0385000fc0344003f0031000fc0dcc003f04af000fc1414003f0003000fc1494003f0041000fc0d1c003f04a9000fc0404003f001b000fc0ee4003f04c3000fc0634003f053d000fc0cc4003f0333000fc0284003f001f001ec1814007b0701001ec17dc007b0515001ec161c007b01f1001ec07cc007b01e7001ec048c007b062f001ec1f3c007b0411001ec0704007b0203001ec0044007b0493001ec17cc007b04f9001ec0e64007b041d001ec1344007b07cd001ec1114007b07cb001ec10940cb9) (ReplayFast.packedGroup 4 0x4c90022c0c1c008b07190022c00ec008b03b30022c011c008b00cd0022c0e14008b032d0022c0f6c008b04950022c1d94008b059f0022c139c008b03c10022c13ec008b03bf0022c15e4008b056f0022c159c008b055f0022c162c008b055b0022c1514008b07a90022c0e8c008b04f70022c011400af031f002bc153400af056b002bc15d400af03ad002bc151c00af057d002bc018400af0071002bc03c400af06cb002bc0bec00af0023002bc088c00af0369002bc00e400af0059002bc015c018b058f0062c165c018b07930062c12e4018b02b90062c0394018b060b0062c1b1c018b029b0062c04a40b01002382438008e065e002382038008e0992002382538008e0876002381968008e0dd6002382fc8008e0c72002381098008e0f92002382658008e0a7a0023829f8008e035e0023837a81442003f0009000fc001c003f003b000fc0ecc003f0559000fc002c003f04a7000fc0004003f0307000fc1fbc003f032f000fc10ec003f032d000fc0f6c003f0487000fc1254003f0765000fc167c003f04e7000fc0f04003f04fb000fc0efc003f0579000fc15bc003f0567000fc157c003f058b000fc156c003f0545000fc1534003f056b000fc15d4003f03ad000fc151c003f057d000fc140c003f0519000fc0c7c003f04af000fc12b4003f0373000fc0e8c003f04f7000fc007c0047034b0011c203c004700d10011c0154004703850011c14f40047053f0011c130c004703ed0011c082c0047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb0022c0004008b001f0022c0ddc008b032f0022c10ec008b05030022c12bc008b03730022c034c008b034b0022c0034008b03470022c0024008b04070022c121c008b) (ReplayFast.packedGroup 0 0x8b05590022c1fbc008b))))
def a9 : List (Nat × Nat) := [(4,0x100078037c0e0020), (15,0x10007802dc0e0020), (17,0x1a508003fc1f20e406082f81780bb05b02a813e08f), (30,0xd284001fe0fc07c83901be0c105f02ec16c0af), (31,0x2000f907b02f81700b705882a414a099), (34,0x4001f20f007781c0060020), (47,0x34a10007c83d81c80c105f02f41760b7)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65b002bc0da400af017d002bc0c4c00af00670367401160ab20045800380116090e00458281801160fde004580058011600120045816d8011609860045829e801160656004581dd801160076004581d980116000200458183801160eca004582cf8011609ce004581e080116092a004582a6801160ad6004582ba80116075a004582a380116065e0045821d8011605fe00458282801160fda004581b980116068e0045802a801160696004583f380116008e0045804780e8a006305590018c001c006304870018c140c006307ef0018c002c006300090018c0b6c006304c30018c14f40063032b0018c0eec0063003b0018c0ecc006307650018c167c006304e70018c0f04006304fb0018c0efc006305790018c15bc006304950018c15340063056b0018c15d4006303ad0018c151c0063032f0018c10ec006304af0018c12b4006303730018c0e8c006300550018c0d2c0063000d0018c011c006303470018c023c006300750018c01dc0f6d002d82ac800b6000e002d8243800b60a06002d83f7800b60016002d8004800b605b6002d8261800b60a7a002d8199800b60662002d81dc800b60656002d81dd800b60076002d81d9800b60002002d8183800b6065e002d821d800b6065a002d81ed800b6092a002d83b2800b60b3e002d8273800b60782002d827d800b6077e002d82bc800b60ade002d82b3800b60abe002d82c5800b60ab6002d82a2800b60a9a002d82b5800b60aea002d81d6800b60a8e002d82be800b6080e002d818a800b609b6002d8267800b6059e002d81a5800b60746002d8274800b600aa002d81b9800b60a0a002d8001800b6068e002d8080800b6011e002d8018800b606ee002d829d800b60116002d8041800b6005a004581828011604460045811280116042a0045831c8011606d2004582c3801160c9200458317801160072004580328011602460045820880116037a004582c7801160f9e00458355801160a86004582c9801160052004580b480116026600458072801160afe0045836380116087a004581f7801160b020045808681b6a005b05590016c001c005b04870016c140c005b07ef0016c002c005b00090016c0b6c005b04c30016c14f4005b03330016c00c4005b053b0016c0cbc005b043b0016c136c005b034b0016c0154005b03730016c1414005b02cf0016c0b2c005b00010016c0c1c005b04070016c00b4008b06e50022c075c008b062f0022c19bc008b04110022c10640925002d82ac800b6000e002d8243800b60a06002d83f7800b60016002d8004800b605b6002d8261800b60a7a002d8198800b60002002d8018800b606ee002d8041800b60116002d8044800b60932002d8199800b60a76002d824a800b60a9a002d82b5800b60aea002d81d6800b60a8e002d83b2800b60b3e002d8273800b60782002d801d800b60766002d826d800b60696002d802a800b606e6002d8001800b6068e002d8267800b60746002d8195800b60776002d8080800b6011e002d8197800b60876002d8282800b6065a002d81ed800b609f6002d81df800b60af2002d82b7800b60ace002d82af800b60b16002d82ad800b60a8a002d8274800b6059e002d8165800b6059a002d818a800b60772002d8183800b60c72002d81b4800b6102a002d8033800b600c6002d8022800b6087a002d8187800b60afe002d808d800b60f4a002d8097800b602fa002d8359800b60d9e002d8014800b6005a06e28022c0c54008b04d10022c1604008b045b0022c0434008b066f0022c02f4008b01f90022c077c008b01690022c16cc008b04970022c1b6c008b03090022c0c640c61003182ac800c6090e0031824a800c60a9a003182b5800c60aea003181d6800c60a8e003183b2800c60b3e00318273800c607820031801d800c6076600318281800c60fde00318005800c6000e00318004800c605b600318261800c60a7a0031826d800c606960031802a800c606e600318001800c6068e00318267800c6074600318195800c6077600318080800c6011e00318197800c6087600318282800c6065a003181ed800c609f6003181df800c60af2003182b7800c60ace003182af800c60b16003182ad800c60a8a00318274800c6059e00318165800c6062a00318198800c6077200318000800c60afa00318245800c60082003181c2800c605fa0031801880116014200458055801160f6e0045801b80116009a00458024801160b1e0045800f801160b020045821e801160afe0045808d801160f4a004580be801160b6a004583678011606160045807480116063a004582cb8011603b60676800fc0434003f00bd000fc05a4003f012f000fc1b6c003f03e7035940026000e0009800580026000200098183800260fde000982ac800260a060009819780026087600098243800260012001f800f80116008a005782618015e0a7a005781998015e0a760057802b8016606e600598257801660a0a00598315801660ce20059810f801660572005983178016608e20496802bc156400af000b002bc1fbc00af0503002bc001c00af0487002bc011400af04c3002bc14f400af0333002bc1e9c00af03a3002bc007c00af053b002bc0eec00af003b002bc0ecc00af03b9002bc063400af0377002bc129c00af0001002bc1d9400af059f002bc139c00af03c1002bc125400af054d002bc15ac00af0575002bc0eb400af0547002bc0cbc00af0407002bc034c00af034b002bc132400af000d002bc011c00af0347002bc023c00af02ff002bc01d400af07bb01b44011600120045800080116060e004583f7801160ab20045828180116065e0045821d80116008a005783158015e0ce20057814c8015e05360057824b8015e056e04d08022c007c008b03770022c1564008b000b0022c129c008b00010022c1fbc008b05030022c0cbc008b043b0022c101c008b04870022c12bc008b03730022c034c008b00cd0022c0d2c008b03850022c1324008b000d0022c0d1c008b0045002bc0bfc00af0075002bc1eec06d1) (ReplayFast.packedGroup 4 0x4070024c0004009303070024c0114009300310024c001c009300090024c0b6c009304c30024c14f4009303330024c14ec009305250024c13c4009303a30024c0cac009303bb0024c04040093008f0024c13640093034b0024c203c009302e70024c0cc4009303850024c029c009300a90024c0ee4009304fb0024c0efc009305790024c15bc0093032d0024c015c009300590024c0bf4009307b70024c0134009300490025c012c00c7001f0031c160400c7043d0031c15fc00c705cf0031c1e9400c704770031c120400c7012d0031c195400c702e5035b40166065e0059821d80166080e0059829280166090e0059831c8016603720059831780166083600598240818da00af0559002bc121c00af0495002bc153400af056b002bc15d400af03ad002bc151c00af0765002bc167c00af04e7002bc0f0400af003b002bc0ecc00af0503002bc1fbc00af000b002bc000c00af0347002bc0cbc00af043b002bc101c00af0001002bc0c1c00af0045002bc00c400af0007002bc002400af02db002bc130c00af053d002bc0ccc00af053b002bc149400af04f1002bc0e8c00af032b002bc0eec00af0101002bc023c00af04d9002bc0d2c00af080f002bc0cc400af0385002bc02ac00af00a1002bc00b400af03b9002bc129c00af032d002bc19cc00af02a5002bc0a8c00af01ff002bc080c00af04d1002bc160400af0497002bc197c00af062f002bc043400af0483002bc1d2400af01db002bc02f400af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5750024c0eb4009305470024c1d940093059f0024c139c009303c10024c00ec009303b30024c140c009307ef0024c002c009300030024c0d1c0093032f0024c10ec0093) (ReplayFast.packedGroup 0 0x24c1564009304870024c12540093054d0024c15ac0093))))
def a10 : List (Nat × Nat) := [(4,0x8003c00e0020), (15,0x8003e81e40d006102f015c0a0038010007c03400e), (22,0x78037c0e0020), (24,0x7803bc0e0020), (34,0x7802c40e0020), (36,0x1e00bc05d02bc0e0020), (44,0x6941f60ee07202f81740b705802bc15802a)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ef0008c1564002305030008c0cbc0023043b0008c12b4002304870008c1254002307650008c167c002304e70008c0f04002304fb0008c0efc002305790008c15bc002305670008c157c002300010008c0c1c0023000b0008c001c002300090008c0dcc002302f50008c129c0023032d0008c0f6c0023058b0008c101c002300cd0008c0344002303770008c0d2c002304db0008c0034002307190008c0d1c002305230008c0ecc002302dd0008c2024002304ef0008c06dc002306eb0008c081c002306e70008c201c002301c30008c073c002306630008c09940023061b0008c003c002302d10008c1894002304230008c06b4002304cb0008c1794002302310008c02dc0775000f829a8003e0d12000f83058003e08d6000f81528003e092e000f82688003e0bca000f823e8003e08ea000f820f8003e0cb6000f828e8003e0832000f817281942001302f50004c0cbc0013043b0004c101c001300030004c1eac001304db0004c13640e31000780058001e0002000781838001e0ab2000781978001e0876000782038001e090e000780168001e008e000781b98001e000e000981a58002609920009826c81c62000f00490003c1564000f05030003c1fbc000f000b0003c011c000f03730003c000c000f03470003c0044000f00450003c00c4000f002d0003c001c001304870004c0024001f02db0007c130c001f053d0007c0ccc001f032b0007c0eec001f003b0007c0ecc001f00010007c0c1c001f032f0007c10ec001f032d0007c0f6c001f04950007c1d94001f059f0007c139c001f03c10007c13ec001f03bf0007c15e4001f056f0007c159c001f055f0007c162c001f054d0007c15ac001f05750007c0eb4001f05470007c203c001f004d0007c012c001f03050007c088c001f02250007c0854001f06390007c0da4001f05870007c18bc001f01bd0007c048c001f000f0014c1374005306ab0014c16ac0053002902bf401360ab2004d8281801360fde004d800580136008e004d81b9801360006004d81a380136065e004d821d80136065a004d81ed80136090e004d824a801360eca004d82cf8013609ce004d81e08013609f6004d81df801360af2004d82b7801360ace004d82af801360b16004d82ad801360a8a004d825d801360a9a004d82b5801360aea004d81d6801360a8e004d801d801360766004d8407801360092004d8003801360012004d816d801360986004d829e801360662004d8000801360022004d82458013606ee004d8041801360116004d804480136008a004d8018801360666004d81dc801360656004d81dd80136060e004d820380136043e004d815d801360572004d8324801360c5e004d82bf80136092e004d8278801360f4a004d80de801360746004d80b480136025a004d8097801360a02004d8047801360e8606b28025c0004009705590025c001c009704870025c140c009707ef0025c002c009700090025c0b6c009704c30025c14f4009703310025c011c009703730025c00440097048b0025c0ddc009700870025c0114009700310025c00b4009703070025c0cbc0097043b0025c19cc0097004b0026c18e4009b06e50026c075c009b062f0026c1044009b047103004012e0062004b80008012e060e004b80168012e0fde004b83398012e008e004b81b98012e0022004b80228012e0ab2004b82818012e065e004b821d8012e080e004b840a8012e0096004d8317801360cde004d820880136083204928025c15640097032f0025c10ec009700470025c0dcc009704070025c140c009700450025c00c4009700010025c0c1c009708150025c13c4009703a30025c0124009700070025c121c009707ef0025c002c009700090025c0b6c009704c30025c14f4009703310025c00440097048b0025c0ddc0097008b0025c0224009703b90025c0eec0097003b0025c0ecc009707650025c167c009704e70025c0f04009704950025c15340097056b0025c15d4009703ad0025c151c009701f90025c077c0097069d0025c125c009704090025c104c009704670025c0a840097006f0025c188c009705810025c02f4009705b30025c083c009700df0025c178c009707cb01c7401260ab200498281801260fde0049800580126008e004981b9801260006004981a38012600620049801d8012607660049800080126060e004981978012608760049820380126061a004980808012607460049827881c92008f05590023c001c008f04870023c140c008f07ef0023c002c008f00090023c0b6c008f04c30023c14f4008f032b0023c0eec008f003b0023c0ecc008f00010023c0c1c008f07650023c167c008f04e70023c0f04008f04fb0023c0efc008f05790023c15bc008f04950023c1534008f056b0023c15d4008f03ad0023c151c008f00550023c0d2c008f000d0023c1f9c008f00470024c0d1c009303a30024c023c009300750024c01dc0f6d001182ac80046000e00118243800460a06001183f7800460016001180048004605b600118261800460a7a00118198800460002001181c280046014e0011805080046015200118199800460a760011802280046006200118016800460656001181dd800460076001181d980046060e00118197800460876001181968004607b60011824a800460eca001182cf8004609ce001181e08004609f6001181df800460af2001182b7800460ace001182af800460b16001182a6800460ad6001182ba80046075a001182a380046080e00118001800460a4a001181a38004609e20011826c800460746001181a580046020200118407800460092001180258004600b2001180f88004603e6001181168004603ce001182c3800460c5e00118091800460f9e0011820880046038200118008801360926004d824b801360732004d820e80136056e004d83e6801360bbe004d831f80136048e051c8025c121c0097053b0025c0cbc0097043b0025c19cc009702a50025c0a8c009702030025c1344009704970025c18bc009704830025c079c0e3d) (ReplayFast.packedGroup 3 0x3b816e800ee005a003b81a5800ee0e32003b8404800ee0f62003b8375800ee0776003b8112800ee0efa003b828a800ee041e003b832e800ee039a003b80e7800ee006a003b8284800ee04ea003b8207800ee09fa003b8249800ee05a2003b820d800c2006b0487001ac0304006b04c3001ac0ccc0a7900318243800c6065e00318196800c60a120031813a800c6036a00318319800c60bfe0031837a8134a005b00350046400a6000e002983f7800a60ab200298197800a6087600298196800a607b600298243800a6092a002983b2800a60b3e00298273800a607820029827d800a6077e002982bc800a60ade002982b3800a60abe002982c5800a609b600298266800a606960029828680eca0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x487001dc125400770765001dc167c007704e7001dc0f04007704fb001dc0efc00770579001dc15bc00770567001dc157c0077058b001dc143400770523001dc0d2c0077000d01a3400460022003b81c2800ee0052003b8003800ee05ea003b82ac800ee0016003b8253800ee0002003b8183800ee0fde003b8281800ee065e003b821d800ee080e) (ReplayFast.packedGroup 1 0x770007001dc002c007707ef001dc15640077032f001dc10ec0077032d001dc0f6c0077))))
def a11 : List (Nat × Nat) := [(3,0x3c00e0020), (4,0x2e806941fe0e406082f815e021), (7,0x10007f83e81de0e406f03701b20cd064030417c0b7056028812008f), (8,0x7803bc1c2070), (20,0x3c01be070), (22,0x7803840e001f), (24,0x34a10007e03e81f20e8072038417c0bb05c02d81540a004f826411e088), (26,0xd283fc1f80f807783901c20c105f02a413e07d), (29,0x3c00e0061)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1182ac800460eca0011818a8004605fe001181978004608760011825880046080e00118243800460de20011801480046000e001181e08004609ce001182ce800460b22001180c58004605e6001182ec80046063e0011824a800460a9a001182b5800460aea001182cd80046065a0011817c80046036e001180e680046039e001180e5800460076001183aa80046008e00118008801360a76004d8199801360a7a004d829f8013607da004d83b98013600ca004d8309801360516004d814380136009a006f802a801be00ae006f8231801be08da006f82cc801be0cf2006f8031801be0016006f800a801be00ce006f80ab801be02aa006f80ac801be030e006f8358801be097a006f836c801be010a06fe8033c000400cf07870033c053400cf013d01af401960ab20065819680196090e0065829d8019606660065829f8019607da00658000801960a56006580c580196000e006581e080196063e0065824a801960a9a006582b5801960aea006583b2801960b360065818e8019608ea006582cc8019600c60065800580196005a0065800a80196029e006580ab8019602aa006580ac80196030e0065835880196097a0065836c80196010a06fe8031c14ac00c707b50031c0cf400c700b10031c05c400c706d50031c060c0d59002d8000800b60a56002d80c5800b60ab2002d8243800b6092a002d82a6800b60ad6002d82ba800b60206000a8008c1564002302f30008c0cbc0023043b0008c12c4002305d90008c0734002301cb0008c0c54002302ff0008c101c002304870008c1bc4002300290008c001c002303c10008c139c0023031f0008c1d940023059d0008c16440023032d0008c06dc0023003b0008c1d54002300470008c073c002302f90008c00040023052b0008c062c002301f50008c0c04002300110016c1e2c005b028b0016c0a1c005b004d0016c0154005b00570016c11b4005b046b0016c19e4005b06650016c1894005b05350016c1714005b04490016c1344005b04570016c00b400c707070031c143c00c70335029f400b60002002d8295800b60316002d818f800b60ab2002d818e800b6057e002d8349800b6029e002d829e800b60c82002d80ac800b605ca002d83c2800b6005a0338802bc1d9400af059b002bc0cbc00af043b002bc121c00af032d002bc125c00af0595002bc11d400af03ed002bc1c1c0a7d0055800080156026a005580ae80156029a005580c381aba009b031f0026c001c009b03c10026c00ec009b00010026c14ac009b018b0026c1564009b04870026c1254009b054d0026c15ac009b05750026c0cbc009b043b0026c0124009b04970026c11b4009b06790026c012c009b010300054012e0686004b807f80cfa009304e70024c1d54009300010024c14ac0093018b0024c0c7c009305590024c1d940093059b0024c1254009304870024c0cb4009304630024c0c6c009304750024c1c1c0093053f0024c0fb4009305950024c04d40093015d0024c1abc009301830024c061c009306d50024c05440093006b0024c03bc009306990024c05240cb1001182ac8004605e60011819780046087600118258800460bb2001180e68004603960011818a8004605fe0011820380046090e00118378800460052001180038004607820011827380046063e001183b2800460b3a001182c880046065a001180db800460076001183aa80046008e001180fa80046002200498309801260c120049823a8012609820049824b8012608d60049833280126066a05c48023c0cbc008f04070023c121c008f02830023c135c008f044f0023c09f4008f04d10023c1454008f0449030f40116063e00458000801160ab2004581978011608760045818e8011608ea004580a780116092e004580ab8011608d6004583588011605d60624801dc00040077052b001dc062c0077075d001dc1b5400770159001dc060c007706ad001dc1abc0077016f001dc1e3406b900298295800a6018605068008c0bcc002305590008c0cbc0023043b0008c12c4002305d90008c101c002304870008c1bc4002302ff0008c0c54002307650008c001c002303c10008c139c0023059d0008c1644002307550008c00040023052b0008c062c002305590008c0cbc002301cb0008c073c0023032d0008c06dc002303230008c0c04002301f50008c101c002304870008c1bc40023043b0008c12c4002301f70008c0bfc002303150008c0c7c002303db0008c1254002305690008c158c0023058d0008c1574002300110014c00a400770613001dc0c7400770475001dc125c0077029f001dc1ce4007706ed001dc00fc00770625001dc134400770273001dc0bac007704cb001dc116c0077060d001dc0b940077002d001dc152c00770343001dc0cfc007704e9001dc03fc007706b1001dc055c029d002d8000800b60a56002d80c5800b60ab2002d8243800b6092a002d82a6800b60ad6002d82ba800b60016002d8081800b6002a002d80a7800b602aa06a28014c0c8c0053032f0014c101c005304870014c135c0053027d0014c1f4c09f90011819180046050600118144800460c26001183768004608ea04968005c14ac0017039f0005c14dc001705510005c0dfc001703630005c1514001700b10005c12ec0017078f036a4001e0002000782ac8001e090e0007824a8001e0a9a000782b58001e0aea000781978001e0876000781968001e07b60007827d8001e077e000782a88001e0af2000782b78001e0ace000782af8001e0b16000782ad8001e0eb2000782a28001e0a92000782a38001e09d2000780818001e00c20007801981fe2000305590000c0cbc0003043b0000c1d94000304950000c121c000305030000c167c000304e70000c0f04000304fb0000c0efc000305790000c15bc000305670000c157c000307ef0000c0004000f03070003c002c000f00070008c0024002303730008c00a40023003b0008c0ecc002302dd0008c00b4002300110022c1464008b034b0022c0ddc008b06f70022c03340709) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3330043c0564010f01830043c14fc010f06ad0043c0f74010f03ed0043c05dc010f016f0043c05ac010f016d0043c0544010f034d0043c04e40b85008383b28020e092a008382438020e0602008383128020e0c42008381818020e0b8a0083836c8020e0306008383568020e02de008380b68020e0702008382de8193a00ef063d003bc18fc00ef0535003bc11f400ef0457003bc125c00ef04d1003bc176c00ef046d003bc119400ef043f003bc129400ef0405003bc19e400ef02e1003bc10940c890075813d8184a00e3006f0038c0d0c00e300fb01a0401be020e006f808180e52009b04870026c0cbc009b032d0026c1894009b06210026c0834009b05c50026c0cd4098100118000800460a56) (ReplayFast.packedGroup 2 0x41c00040107052b0041c062c010703150041c0c7c010705590041c0cbc0107043b0041c0cb4010703db0041c1d94010704870041c0c34010700710041c01d4010705830041c01dc0107044f0041c13440107030f0041c1124010704470041c020c010f053b0043c1d44010f))))
def a12 : List (Nat × Nat) := [(0,0x1e0070), (3,0x6ee078033812005e01f00c004001f), (5,0xd360ce06002e815808003f81b809c03e018008003e011), (8,0x3f81f40f007783901be0c005f02f01740b105782a404001f), (20,0xfe06002e807e01f), (22,0xf006703001740ac03f81b80a203e018008003e011), (29,0x38183c01800ba05601fc0fa06e02f00f8060020), (34,0x7803bc1da0e405f02e016e0a604001780a003e018008003e00e), (35,0x6941fa0e106f8374170088), (36,0xe060fa07803bc1d60e406e030017807f03e01e40bc05101f00c0050020), (37,0x19c0c804801c40a2010), (38,0x34a0f607a839017c0ba05b8298132096), (42,0x1e008003f81e40dc06702f014007c030), (43,0xe061a507e83e81de0e60720370178066), (49,0x34a0c005d024010007f03701ac0bc03e01800a0040010), (50,0xf007783b41c80ce06002e816c0ac04801fc0bc03e01800a004001f), (51,0xe06170078032015808003c81b80a0030), (55,0xce06601c40a2011), (56,0xce06602400e2051), (58,0x4001fa0fa076038419a0bc), (59,0x2000ef07603901c20df06e034019c0cd054028812008c), (65,0x1dac2000fa07803bc1d80e4070837c19c0c005f02f01740a8053024011807f02880f8060020)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43b0055c0cb4015703db0055c0d34015703530055c0cdc015705650055c00540157058b0055c1a8c0157055b0055c161c015700330055c1514015700270382401160002004582958011603160045818f801160ab20045824380116092a004582a680116065e0045821d80116063a0045823a8011603d2004580a780116092e004580ab8011602b2004580c38011608de0045836a801160db200458356801160d5e004582488011606060045817380116008a00ab8358802ae0d7200ab8042802ae014a05728054c14ac0153018b0054c01c4015300a70054c160c015300870054c0cf40153010301bf4029e052e00748009c14ac002700010009c15640027032f0009c0cb4002701b70009c004c014f007b0053c01fc0671001382ac8004e065a001381978004e036e0013817c8004e05e60013821d8004e0962001382ec8004e0142001380148004e062a001382958004e063e001380008004e07b6001382438004e092a001382b48004e0ac6001382c68004e0eca001380038004e0782001382738004e0b3a001382c88004e03160013801d8004e0eaa001380538004e00ca0013803a8004e0c26001381898004e089e0013813e8004e09a20013828a8004e061e001381768004e0152001382a48004e067a001383da8004e0682001382968004e0b12001380a38004e002600ab8013802ae0b62014e8054c1564015305150054c0bb4015300010054c14ac0153018b0054c0cb40153032f0054c06dc015302f90054c121c015304950054c15340153056b0054c15d4015303db0054c002c015300150054c02a4015706d50055c035c015700d50055c03d4015706b10055c1ae4015707570055c1ad4015706a30055c1b1c015707330055c0f34015707c10251402a6000200a982ac802a6090e00a9824a802a60ad200a98197802a6087600a98196802a607b600a983c0802a60ac200a981ae802a60b1600a980598161a00cb00010032c14ac00cb018b0032c156400cb032d0032c0cbc00cb01b70032c0be400cb043b0032c12c400cb03150032c0bcc00cb031f0032c0c7400cb04750032c01940153014f0054c125c015301b90054c05640153046b0054c1b64015303030054c18940153068f0054c1124094100a780038029e078200a782738029e063e00a782ac8029e065a00a781978029e036e00a7801d8029e0eaa00a780008029e0a5600a780c58029e05f200a783b28029e0b3600a780168029e00e200a783da8029e00c600a7803a8029e007200a7823a81662002300290008c0c540023031f0008c0004002305590008c121c002304950008c15340023056b0008c15d40023032f0008c10ec002304070008c0cb4002303db0008c0bfc002300110053c174c014f04d50053c1de4014f03710053c0eac014f05530053c0e0c014f05470053c13ec014f057d0053c0efc014f05550053c15e4014f056f0053c159c014f055f0053c162c014f055b0053c1514014f051b0053c1da4014f07290053c1d9c0f6d0011817f8004601420011801480046062a0011817980046063e001182ac80046065e0011821d80046080e001183b280046090e00118258800460de2001180088029e0bb200a780038029e011a00a781e08029e0b2200a782ce8139a014304590050c11ec0b95008d8000802360a56008d80c58023605fe008d8003802360782008d8273802360ab2008d83b2802360b36008d8197802360876008d820380236090e008d81828023603d6008d836a802360c72008d8335802360076008d83308023602b2008d80c18023605f2008d82198023604fa008d8356802360d5e008d804580236005a008d8041802360f6a008d8031802360f16008d80ae81c0a011700010045c1564011707650045c166c0117032f0045c101c011704870045c0cb40117014f0045c0534011703eb0045c0fec011703f10045c1c0c0e99008380008020e0a56008380c58020e0ab2008383b28020e000e008381e08020e09ce008382ce8020e0b36008381978020e080e008382438020e061a008380168020e0c3a008383da8020e0096008380318020e04e6008383818020e02ba05568008c00040023052b0008c1564002307650008c0c54002302ff0008c0cbc0023043b0008c12c4002304070008c121c002306f10008c00a4002300070008c0f04002304e70008c1674002305910008c062c002302f30008c1764002301f50008c0c7c002300110041c18e4010701ef0041c07b4010700830045c0a2c011702810045c022c011b05830046c021c011b034d0046c0cf4011b037f0046c15c4011b01030046c0054011b00610046c05540f31008b82ac8022e090e008b81978022e0876008b831c8022e05fa008b80008022e0a56008b80c58022e09ce008b818f8022e092a008b82b48022e065a008b81ed8022e0eca008b81938022e05be008b82878022e0f16008b82608022e07da008b8045802360a62008d802a80236069a008d82b2802360e9a008d80b8802360b16008d8356802360306075e8045c00040117052b0045c062c011704e70045c0c7c011705590045c1d940117059b0045c01c40117063f0045c11f4011705990045c02240117009b0045c1b64011701590045c060c0117079d03564022606a60089808180cda010700010041c14ac0107018b0041c1564010707650041c0c54010700070041c0f04010704e70041c16740107031f0041c020c0113004d0044c160c011300870044c0d340113033d0044c0dfc011305710044c1e64011300150044c055400c1008782958021e016a008780b78021e0daa008780c181ab2009b05590026c121c009b032f0026c10ec009b06390026c0bf4009b00010026c14ac009b018b0026c0c54009b07650026c0cb4009b03270026c184c009b04e50026c01d4009b044f0026c09f4009b04d10026c1454009b04490026c111c009b004d0043c14ec010f03330043c14fc010f03ed0043c1dcc010f05310043c0154010f034d0043c0d44010f074d0043c05c4010f04b30043c061c0d59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x34d0055c0cf40157037f0055c15c4015707990055c005401570155003040136062a004d82ac80136090e004d8197801360876004d831c801360002004d818f801360962004d83b280136000e004d81e08013609ce004d82ce801360152004d8022801360a56004d80c5801360b36004d819680136014e004d8026802ae0c2600ab817b802ae08de00ab80fd802ae04fa00ab832a802ae0a2a00ab8172802ae0ca600ab8202802ae0c0200ab8055802d6006e00b58298802d60b2a00b583a9802d6027200b583c1802d6041a00b580a6802d6066200b58023802d602aa00b580ac802d6030e00b58170802d60daa00b58356802d60d4200b5805180cf2015704870055c1254015705690055c0cbc0157) (ReplayFast.packedGroup 2 0x9b05590026c121c009b032f0026c10ec009b00130026c18e4009b02f30026c12c4009b05d90026c0284009b00290026c0c54009b052b0026c0c7c009b00010026c1d94009b00070026c0f04009b04e70026c1674009b05910026c062c009b00a90026c0134015705830055c021c0157))))
def a13 : List (Nat × Nat) := [(8,0x7f03c01de0e406f830017c0ba058818004001f), (9,0x8003f81e00ef072037c1800be05e02e81600af054824004001f), (34,0xf007783b41c80c005f02e81600af05681fc0bc05001f00c004001f), (38,0x8003f81e00ef072037c1800be05e02e81600af04800c004001f), (50,0x1e00ef07683901be0c005f02e81600af05482400fe05001f00c004001f), (65,0x8003c01c20dc06703001740ac05002400fe07703701780a203e01800a004001f), (67,0x18008003f81f40dc05e01f00ec060020), (68,0x19c0a804801c40a2028), (69,0xe0617007802000f60770370140060028), (70,0x3c01c80e1067030017a0ba05882400fe06e02f00f804001f), (80,0xfe07d83bc1be0ba), (83,0x4001fa0fa07083341780ad), (84,0xed610007d038419c0c005e02e815a09003f81c40dc05e02880f8060020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29001dc0c540077052b001dc0c7c00770001001dc00ec009300490031c013400c7007d0031c01fc066d004d8295801360002004d82ac801360eca004d82cd80136065a004d8003801360782004d8273801360b3a004d82c8801360316004d836a8013602b2004d80c1801360d5a004d835780136029e004d80a6801360116004d81f58013607f6004d809c801360b32004d823181652009305590024c0cbc009304870024c10ec009306390024c07cc009301f10024c00040093030d0024c01c4009300770024c09ec009304390336400ee060a003b8295800ee0002003b82ac800ee090e003b8197800ee065a003b817c800ee036e003b8335800ee0cc2003b8219800ee04fa003b801d8012600f60049803f80ce200770029001dc14ac00770001001dc156400770765001dc001c007703c1001dc139c0077059d001dc16440077018b001dc1b5400770159001dc060c007706ad001dc1abc0077008300454004e05e6001382ac8004e065e0013821d8004e0962001382ec8004e080e001382438004e0026003b8145800ee051a003b801d80126090a0726801dc004c007702f3001dc15640077032f001dc10ec007704b1001dc176400770315001dc14ac0077031f001dc00040077003b0024c01140093007d0024c01fc066d004582ac80116090e004581978011608760045831c8011605fa0045819580116005200458000801160eca0045800380116078200458273801160b3a004582c880116008a0049802480136067a004d83da80136010e004d829881e2a009304e70024c0cac009300010024c1564009300490026c14c4009b078b0026c021c009b07990026c0dfc009b05710026c0554009b001500304012606560049824380126092a004982b480126065e0049821d80126065a004981ed801260a02004981a68012606a6004982b28012606aa004982b780126010e0049800a801260b16004982bc801260f16004983af801260f1e03be8022c001c008b03c10022c139c008b032b0022c14ac008b00010022c1564008b032f0022c10ec008b032d0022c0f6c008b04870022c1254008b05690022c158c008b058d0022c1574008b00890022c0114009305490024c152c009303450024c0d0c0093033d0024c156c009304e90024c021c0093058b0024c1e2c0093055f0024c026c009305670024c1b640093056f0024c1e3c009303bf02bc40116065600458295801160002004582ac80116090e0045824a801160a9a004582b5801160aea0045808180116073e0045829b801160aa2004581bf801160a8a00458043801160976004583c5801160f1e0045804d81b620077052b001dc000400770559001dc0cbc0077032d001dc06dc0077003b0022c01ec008b007f019c400ee0ab2003b8196800ee065e003b80db800ee05f2003b8179800ee0876003b8258800ee0bb2003b8009800ee0502003b8195800ee0142003b8014800ee062a003b818f800ee090e003b824a800ee0a9a003b82b5800ee0aea003b83b2800ee0b36003b8003800ee0782003b8273800ee0b3a003b82c8800ee0076004583aa801160f16004580228012600ca0049802a801260a1e0049802b801260eee004982318012607ba004981f6801260b32004980318012600160049800a801260092004d8356801360d5e004d8201801360116004d80ad81b0a009300150024c0004009305590024c1d94009301810024c05fc009301850024c1c74009306b10024c1d5c00930489036340116063e00458003801160782004582ac80116065a0045819780116036e0045801d8011605f2004583b2801160b3600458016801160092004583da8011600c60045801c81662002702f30009c15640027032f0009c10ec002704b10009c1764002700a10009c00a4002703150009c14ac0027031f0009c0004002704870009c1254002705690009c101c0027032d0009c0f6c002707650009c004c008b02e90022c12d4008b04850022c1cb4008b030d0022c09fc008b026d0022c09bc008b004d0022c02d4008b018b0022c01140183007d0060c1404018303530060c1594018303550060c0d440183034f0060c15bc0183058b0060c15e40183055b0060c0efc018305450060c13a4018307350060c03cc0183018503b8402d6090e00b5824a802d60a9a00b582b5802d60aea00b58197802d6087600b58196802d607b600b583b2802d60b2200b581d8802d6075200b581ce802d6072600b582ce802d60a8e00b58273802d6078200b5827d802d6077e00b582bc802d60ade00b582b3802d60abe00b582c5802d60ab600b582a2802d609d200b5839a802d601e607fa8022c1564008b04870022c0cbc008b043b0022c18e4008b04b10022c14ac008b031f0022c0004008b04950022c1534008b056b0022c15d4008b032d0022c062c008b0045005ac184c016b00ab005ac1d54016b0359005ac0e1c016b03af005ac0e44016b0037005ac151c016b013f005ac15f4016b014d005ac163c016b018703e8402ae000200ab8295802ae031600ab82ac802ae090e00ab824a802ae0a9a00ab8043802ae069a00ab82b6802ae06fe00ab81c0802ae0a1600ab81be802ae06f600ab82bc802ae0a8a00ab80a2802ae09e600ab81df802ae09d200ab80ab802ae030e07708026c00a4009b052b0026c0c7c009b00010026c1564009b04870026c1254009b05690026c0cbc009b043b0026c0cb4009b03db0026c0be4009b01b70026c1a4c009b06130026c0134015700810055c01ec0157036f0055c0d8c015705610055c0d940157035d0055c0db40157058b0055c05bc0157055b0055c1ab4015705450055c061c015701850055c13a40f71004d8295801360002004d8026802ae077a00ab81b7802ae031e07608026c14ac009b00010026c062c009b004d0055c0db4015703870055c0e6c015700b10055c051c015706d50055c0564029d004d8000801360a56004d80c580136010e004d83b080d720027052b0009c0004002700130026c01340157007d0055c01fc066d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6381748018e0876006382428018e0e5a006381868018e060a006382588018e063e0063824a8018e0a9a006382b58018e0aea006383b28018e065a0063817c8018e036e006383358018e0cc2006383498018e0c0e0063821b8018e0c9a006380e88018e038e006380ea8018e09220063817d8018e08fe0063824b8018e062e006382358018e09fa006382608018e07ba006381f68018e0a8e006382be8018e0b1e006380318019600f6006581b18019606ba006581af8019606c2006581b5801960e9a006580a18019601ce0065809e8019602e2006582dc8054a00c700010031c14ac00c7018b0031c1b5400c701590031c060c00c7014f0031c053400c706ad0031c1abc00c703fb0031c058400c7075302cb400ee0026003b8179800ee0ab2003b8197800ee0876003b8258800ee0bb2003b818a800ee0a56003b818f800ee0002003b8243800ee007600638031801960c72006580228019605fa0065803e8019600fe07b48031c0bcc00c705590031c0cbc00c7043b0031c12c400c705d90031c004c00c7003b0031c0a0400c7028b0031c0c1400c700290031c0c5400c7052b0031c0c7c00c700010031c121c00c7032d0031c06dc00c7066b0031c198400c702c50031c0b0c00c704370031c14f400c703330031c14ec00c701b90031c012400c7063f0031c01c400c7004d0031c01ec00c7007f019c4012608fa0049822b801260b92004982ed80126083a0490801dc0c14007702f3001dc17640077) (ReplayFast.packedGroup 0 0x18e0002006382958018e0316006382ac8018e065e006382038018e090e))))
def a14 : List (Nat × Nat) := [(9,0xfe07803bc1c80df06002f81780ba05802bc04001f), (29,0xfe07803bc1c80df06002f81740b0057824004001f), (34,0x4041fc0f0072038419c0c005d02a012006e02f00c004001f), (36,0x77837c19c0cb05f02c015e0a6), (38,0x1fc0f0072033818009003701780a003e01e00c004001f), (49,0x2000fa07803bc1c80dc06c03301900c005f02f41740b005782a414009103f817807c020), (85,0x3c019c0cc06403001740a803f81f40dc05e01f00c004001f), (90,0x6941fc0ce06603200fc06e02f00f804001f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x858000802160a56008582ac80216016a008580c580216065a0085819780216036e0085817c802160126008580428027602b2009d83c780276029e009d81b280276028e03968042c0be4010b00010042c14ac010b05590042c02d4010b018b0042c024c010b06d50042c1b64010b006b0042c055c010b01870042c1ac4010b06af0042c02140f35006b82ac801ae065a006b8197801ae036e006b817c801ae0002006b83b2801ae029e006b80a6801ae07d6006b80358027606c2009d81af802760966009d809b81d3201370157004dc061c0ee1009380008024e0ab2009382438024e092a009382a68024e0ad6009382ba8024e065e0093821d8024e065a009381ed8024e0eca009381df8024e0aa2009382bc8024e0aee009382bd8024e0ade009382b38024e0f6e009382af8024e028e009382c58024e029e009383ac8024e02b607348048c14ac012300010048c15640123032f0048c10ec012304870048c0194012306390048c075c012300910049c01f40127007f019b402460ab20091824380246065e0091821d8024600ca0091831c8024605fa00918295802460002009181968024607b60091824a802460ad2009182b1802460b1a009182ae802460eca0091800a80246000e009181e08024609ce009182ce802460b22009180c5802460122009382a48024e0a96009381a28024e0686009383da8024e0ab6009382748024e0b16009382af8024e0ace009382b78024e0af2009381df8024e0f1e0093836a8024e0db20093804c8024e0136009383a78024e093e009382ab8024e09160093805d8024e0f0607548048c00040123052b0048c062c012300070048c0f04012304e70048c15640123032d0048c018c012300830048c01dc012300330048c1ae4012302ef0048c19bc012303250048c1ab40123017f0048c060c012306b50048c013c0db1008380318020e0002008382958020e0316008382ac8020e0eca008382ce8020e090e0083824a8020e0a9a008382b58020e0aea008381978020e0876008381968020e07b6008380448020e0206008382a78020e073e008382a88020e0af2008383c78020e0ade0083836c8020e0ace008380488020e0136008382af8020e06ea008382ab8020e0b16008382458020e0f06008383d181d52002b0001000ac1564002b0487000ac1254002b054d000ac15ac002b0575000ac1d94002b032f000ac0cb4002b00cb000ac031c002b0591000ac0ec4002b035b000ac0ea4002b0349000ac0de4002b059d000ac151c002b0037000ac040c002b00150041c122c010704e70041c15f40107058f0041c14f40107053f0041c0f040107076f0041c13ec010703bf0041c15e40107056f0041c0184010700f10041c0554010706c30041c145c0107014d0041c0ff40107013903c9400ce00660083806b8020e0d6a0083802781b6200ef0487003bc125400ef0569003bc0cbc00ef043b003bc0cb400ef03db003bc140400ef0565003bc0d5400ef056f003bc162c00ef0579003bc0efc00ef078f003bc1dec00ef0033003bc05fc0ee100658295801960002006582ac80196065e0065819680196036e00658032801de00f60077803f80ce200cb05590032c0cb400cb032f0032c06dc00cb052b0032c000400cb04870032c125400cb054d0032c15ac00cb05750032c1d9400cb0065003bc032c00ef00c7003bc164400ef03b1003bc0ea400ef0349003bc0dbc00ef0379003bc167400ef0547003bc040c00ef0015003bc00e400ef048b003bc139c00ef057d003bc163c00ef053d003bc14fc00ef03c1003bc1dbc00ef04fb003bc0efc00ef0579003bc15bc00ef0061003bc03c400ef0155003bc1b0c00ef06c7003bc147c00ef014f003bc0fcc00ef03fd03c9401960ab20065819680196065e006580db8019605f2006582958019600020065824380196092a006582b4801960876006581ed801960eca0065800380196078200658273801960b3a006582c88019603160065801d801960026006580268019600c6006583c0801960ac2006581b2801960f6e006582c5801960ade006582bc80196077e006583c7801960ef6006580198019602fe07708031c12ec00c700150031c14dc0a89003b83b2800ee0b3a003b8196800ee065e003b80db800ee05f2003b8295800ee0876003b81ed800ee090e003b824a800ee0ad2003b82b1800ee0b1a003b82ae800ee0a92003b82a5800ee068a003b81a1800ee0f6a003b82ad800ee09d2003b82c5800ee0abe003b82b3800ee0ade003b82bc800ee077e003b83c7800ee0daa003b836c800ee0172003b8296800ee0eaa003b804e800ee0126003b82ab800ee0676003b824581e0a002700010009c14ac0027018b0009c1564002704870009c12540027054d0009c15ac002705750009c0cbc0027043b0009c0cb4002703db0009c040c0027054f0009c0e7c002705370009c1544002703630009c15e4002705450009c15bc002704bb0009c159c0027078f0009c157c002706d50009c162c002707d90009c14bc002700330009c05fc0f350011818a800460a560011818f800460002001182ac80046090e0011824a800460a9a001182b5800460aea001181978004608760011820380046065a001181ed800460052001180088004e0026003b82e9800ee09aa003b83bc800ee06e2003b81d5800ee0aa6003b81c1800ee00f2003b82a3800ee09f6003b82be800ee077e003b82aa800ee0af2003b82b7800ee0ace003b82af800ee0b16003b82ad800ee0a8a003b828d800ee0ed2003b8394800ee0ece07b68009c0284002700290009c0c54002702f30009c0c7c002705590009c0cbc0027043b0009c101c002704870009c12c4002705d90009c004c0077003b0031c0ba400c704b50031c121400c7072d0031c0a2c00c7027f0031c0a1400c7026d0031c09bc00c700b50031c018c00cb06390032c07c400cb01e70032c193400cb04910032c103400cb046f0032c124c00cb05d50032c125c00cb041f0032c11f400cb067b0032c116c0bb9) (ReplayFast.packedGroup 3 0xc180a780306092e00c182cb80306092600c180ad8030608da00c1807380306032a00c18362803060c9600c1806f8030608920580805dc15640177032d005dc0cbc017701b7005dc14ac01770001005dc10ec017703db005dc125401770487005dc02d40177018b005dc02140177009d005dc1d84017700b9005dc1ab401770325005dc184c017703a7005dc1d54017704e9005dc139c01770545005dc0f040177055b005dc13ec0177058b005dc0efc0177055f005dc15e40177056f02b3402e6000200b98295802e6031600b980c1802e6030e00b9803581b52013b0487004ec1254013b0569004ec0cbc013b043b004ec0cb4013b03db004ec0d8c013b0561004ec13a4013b058b004ec156c0a89))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbb82b5802ee0aea00bb83b2802ee065a00bb80db802ee0d2600bb805d80306019600c18063803060b2200c181d880306075200c181b780306073a00c181c98030606f200c182ce803060a8e00c1801c80306028e00c1824580306037200c18273803060afa00c1829e803060a7e00c1824880306078200c182c7803060ede00c1823f8030603ba) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbb8048802ee080e00bb8242802ee090e00bb8378802ee096a00bb8393802ee04de00bb8136802ee04fe00bb8145802ee061a00bb8295802ee000200bb824a802ee0a9a) (ReplayFast.packedGroup 0 0xbb8179802ee0ab200bb8197802ee087600bb8258802ee0bb200bb818f802ee062a))))))
def a15 : List (Nat × Nat) := [(8,0x3f81e00ef072037c1800be05d018004001f), (9,0xfe07803381800ac03f81b80a203e018008003e011), (10,0x1fc0f007203381760a804801b80bc04101f80c004001f), (25,0x47c18008002800f8060029012808002200e), (29,0x1d0434a0ce06002ec15209004001fc0dc03e018008003e010), (49,0x67007c02200f), (50,0x7f03c01c80ce06002ec152090037017804001f), (53,0x5c01e00cc06402a410007f037014007a030), (59,0x34a0c005402000fe06e02800f8060028010007c02200e), (65,0x1d041e00ce06002ec15009003f81b80a203e018008003e011), (66,0x3f81e00ce06603201800a903701780a003e018008003e00e), (72,0x1fc0f007203381800be05e02ec15e090037017804001f), (73,0x35803c019c0cc06402000dc05e02800c005000e), (77,0xd6217104001fc0dc05401f008003e00e), (78,0x34a0ce05600b003e00f), (92,0xbf83c01980c806002a40fe06e02800f8060020), (93,0x1fc0f007783901be0c005f02f01760af05480c004001f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15800a80242004f00010013c14ac004f05590013c1d94004f00070013c0f04004f04e70013c1674004f05910013c062c004f032f0013c10ec004f032d0013c0f6c004f04870013c1254004f05690013c158c004f058d0013c1574004f00790013c0c7c004f000b0013c18e4004f00450013c009c009f004d0027c00b4009f05830027c01dc009f00370027c14c4009f05570027c1e0c009f03310027c013c00f706d9003dc035c00f70159003dc060c00f706b1003dc1ae400f7014f003dc053400f706ad003dc1abc00f7071b003dc02b400f703fb003dc04e400f703e7003dc0e040b85004f80008013e0ab2004f81968013e009e007b8028801ee029a007b80aa801ee030e007b835a801ee0d5a007b805180cf200ef0077019b400b60002002d8295800b60316002d82ac800b6010e002d82b8800b6067a002d81a6800b600c2002d80aa81e62004f00010013c14ac004f05590013c1d94004f00070013c0f04004f04e70013c1674004f05910013c062c004f032f0013c10ec004f032d0013c0f6c004f04870013c1254004f05690013c158c004f058d0013c1574004f00790013c0c7c004f030d0013c01c4004f002d0013c02a4004f03050013c009c0da900798031801e60a960079827480d0a004f00010013c0194004f00d70013c1ae4004f078f001340196073e0065808180d12004f00010013c1564004f032f0013c10ec004f032d0013c0f6c004f04870013c1254004f05690013c158c004f058d0013c1534004f056b0013c15d4004f03bf0013c1544004f05790013c040c004f07750013c15b4004f05490013c10cc004f002702c4400b6065e002d8203800b6090e002d823d800b60b9a002d82e5800b60ec6002d814b800b604f6002d822e800b60c22002d831f800b60852002d80d28132a0017052b0005c0004001705590005c121c001704950005c15340017056b0005c15d4001705690005c0cbc0017043b0005c0cb4001703db0005c1d94001702f90005c06dc001700650005c00a4001700070005c0f04001704e70005c1674001705910005c062c001700790005c002c005b002d003dc018c00f7004d003dc1e0400f70561003dc0d9400f707b7003dc162c00f7056f003dc156c00f70579003dc151400f703bf003dc026c00f7078f003dc053c00f7077b003dc0fac00f700f103de401e60a5600798197801e6087600798196801e607b600798243801e6092a007982b4801e60ac6007982c6801e60aba007982a4801e60a96007981a2801e606860079819e801e60f6a007982ad801e609d200798058801e60b160079836a801e60abe007983c7801e60ace007981df801e60af2056e8008c14ac002302f30008c0c7c002300010008c1564002304870008c12540023054d0008c15ac002305750008c1d940023059b0008c0cbc0023043b0008c101c0023032d0008c0f6c002303150008c004400f3007b003cc174c00f304d5003cc1de400f30371003cc0eac00f30553003cc01e4010307890040c151c010304fb0040c15f4010303bf0040c1554010305790040c15bc010305670040c157c0103058b0040c156c010305450040c146c010307690040c1d9c010307b70040c00dc0f2d007b818a801ee0a56007b8179801ee063e007b8000801ee0ab2007b8197801ee0876007b8203801ee065a007b81ed801ee0eca007b8243801ee0962007b82ec801ee0176007b800a801ee096a007b8378801ee090a007b8393801ee061a007b8136801ee04de007b8041801ee05f2007b80db801ee00fe007b8040801ee00f600c181b78030606c600c181b28030606c200c181af80306013a00c183db80306019600c1839a803060ade00c1807980306030a00c182bc803060ee203be8041c0cbc0107043b0041c101c010704850041c121c010706f10041c18e4010701d70041c07c4010702290041c12440107064d0041c1454010702f70041c11bc0107040d0041c10ac010706970041c125c010704930041c11f40107067b0041c116c010702170041c126c09a1007f82ac801fe065e007f821d801fe080e007f818f801fe0962007f800a801fe090a007f8243801fe0de2007f8182801fe0a56007f8000801fe065a007f80db801fe00fa007f8065801fe018e007f81b7801fe073a007f81bc801fe028e007f8245801fe0372007f829e801fe0a7e007f8248801fe0ede007f823f801fe042a007f80a7801fe092e007f80ac801fe08d6007f8368801fe06060664803ec156400fb032d003ec0cbc00fb01b7003ec0be400fb052b003ec000400fb0487003ec125400fb054d003ec15ac00fb00b5003ec021400fb018b003ec02e400fb009d003ec1b5400fb06ad003ec1abc00fb0159003ec022c00fb014f003ec0f0400fb0147003ec13ec00fb03bf02bb40056060a00158295800560002001582ac80056065e0015821d80056090e00158032800560c720015811580056002a007d803e801fe00fe0336800ac0194002b052b000ac1564002b032f000ac10ec002b032d000ac0f6c002b0487000ac1254002b0569000ac158c002b058d000ac1574002b0765000ac0054010700070041c0134010703c10041c139c0107059d0041c1d54010705910041c0624010700830060c1b54018305490060c152c018303450060c0d0c018300d70060c060c0183055b0060c13a4018307710060c162c018303bf0060c157c018305790060c15bc0acd00bb8179802ee0ab200bb8197802ee087600bb8258802ee0bb200bb818a802ee0a5600bb818f802ee000200bb8203802ee065a00bb81ed802ee0eca00bb8243802ee012200bb825a802ee0de200bb8242802ee0e4e00bb8136802ee04de00bb8060802ee0c7200bb817c802ee017600c380408030e00f600c381b78030e06c600c381b28030e06c200c381af8030e013a00c383db8030e019600c3839a8030e0ade00c380798030e030a00c382bc8030e0ee203be8060c075c018304910060c11bc018304970060c11ec018304750060c19bc018306550060c116c0b8d) (ReplayFast.packedGroup 3 0x50b0027c0dfc009f05450274400e6000200398295800e60316003982ac800e6065a00398197800e6036e0039821d800e6080e00398242800e6090e00398378800e605d20039818f800e6092a003982a6800e60ad6003982ba800e60eca003982cd800e6061a00398396800e6096a003981d0800e60756003982a9800e607060039825b800e606ce0039807f800e60a8e00398043800e60072004f80588013e071a004f82be8013e076a004f836a8013e033a004f82aa8013e0306004f831d8013e0d5a004f80d08013e033e004f81928013e02e2004f80b98013e0bae004f82cc8013e0afe004f823e8013e04f2065a8013c174c004f00110013c0c7c004f00150013c00a4004f00270027c154c000d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3980c5800e60072007b8027801ee0756007b81c1801ee06ce007b82a3801ee0162007b82be801ee0daa007b82aa801ee02b2007b80c1801ee0d5a007b804581aba009f05590027c0cb4009f032f0027c06dc009f00290027c14ac009f04070027c121c009f04b50027c1c9c009f026d0027c09bc009f00850027c01f4009f009d0027c02c4009f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x39817c800e600520039821d800e6080e003982e9800e6090a00398243800e60de200398295800e605e60039818f800e600020039824a800e60a9a003982b5800e60aea) (ReplayFast.packedGroup 0 0x3982ac800e6065a00398197800e6036e))))))
def a16 : List (Nat × Nat) := [(5,0x7f03c01c80ce06002a412006e02f00c004001f), (8,0x1fc0f007783901be0c005f018004001f), (10,0xfe078039019c0c005f02ec15e090037017804001f), (19,0xfe07803bc1c80ce06002f812006002f00c004001f), (22,0x38183c01c80c005d02a012007f03e81b80bc05001f00c004000e), (28,0x7f03c01de0e406f03381800ba05482440fe06002f00c004001f), (39,0xfe07803901c20ce06002e81600a904882380dc05e02800c004001f), (50,0xce04801c40aa051), (59,0x34a0c0054024010007f037014007c030014008003e00e), (60,0x56a067024003e00f), (62,0x3f81e00ce06603201800a903701780a003e01e00c004001f), (63,0xfe07803bc1c80cc064030017c0bd05d82bc15205e02800c004001f), (65,0x6941de0e406f82f817a0bb05782a0140091)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4e9000bc0064002f00170056c1514015b05bb0056c02cc0a1500a5824380296092a00a582b480296065e00a5821d80296065a00a581ed8029606a600a582b28029609d200a582c5802960ab60544801bc0004006f052b001bc062c006f0029001bc1564006f032d001bc0f6c006f0765001bc0cbc006f0081001bc00dc014b00910052c035c014b01590052c060c014b06b10052c1ae4014b014f0052c0534014b06ad0052c1abc014b03e70052c1c6c014b03fb0052c04e4014b013f0052c0e2c0b8500918000802460a56009180c5802460052009182ac802460eca0091824a80246065a0091836a802460db200918028802460132009180a68024602ae009180c3802460d620091835c802460d5a009183578024607ce009181eb802460e360091805280246070205c08040c15640103032d0040c0f6c010307650040c0d4c010303550040c0d3c010303510040c024c010307350040c03cc0103018503b8401ee0002007b8295801ee0316007b82ac801ee065e007b821d801ee080e007b8242801ee090e007b8378801ee05d2007b8186801ee0e5a007b825a801ee0742007b81c1801ee096e007b807f801ee010e007b80d1801ee071a007b81da801ee0c76007b814b801ee0336007b80cb801ee0996007b8249801ee0866007b80ec8195200730559001cc0cbc0073043b001cc101c007305d3001cc121400730487001cc1bc40073031f001cc00e400f703b7003dc12d400f7004f003dc0c340e4d) (ReplayFast.packedGroup 3 0x3830028c0d5c00a305470028c13ec00a303bf0028c15e400a3056f0028c159c00a3055f0028c162c00a3055b0028c14cc00a305450028c035c00a304e903fd400de000200378295800de031600378014800de0ab200378197800de080e00378243800de096a00378393800de04da00378137800de01560037801b80146014a005180288026602b2009980a680266027e009981c4802660a72009982a2813a200a300010028c14ac00a3018b0028c14c400a305590028c0cb400a306d50028c1b6400a30051004cc02640147014d0051c061c014706ad0051c0064014704e90051c005c0147049d02a24006606fe001981d380066074a001980518006606620782800bc0cb4002f03db000bc1254002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x398014800e6007200518028801ee076e007b825a801ee0e4e007b8136801ee04de00b48028c156400a304870028c0cbc00a3043b0028c18e400a300290028c101c00a304850028c1bc400a3052b0028c000400a304950028c153400a3056b0028c15d400a3032d0028c0f6c00a3018b0028c01ec00a300370028c0e8400a303ab0028c154c00a3) (ReplayFast.packedGroup 0 0xe6087600398203800e60ba600398242800e6090e00398378800e6063e))))
def a17 : List (Nat × Nat) := [(11,0x1a505d015009e04101e807c03000f), (12,0xd2833817407c03d81e009c03d), (27,0x1fc0f0072038419c0c005d02c015009104701fc0dc05e02800c004001f), (28,0xd283f81e00ef072037819c0c005d029412206002f00c004001f), (64,0x7803381980c805402000fe06e02f014007c030014008003e00e), (72,0x2800fe078030017407f03701780a0030014808003e00e), (82,0x34a0ce05400a003e00f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1044 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1044 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1044 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1044 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1044 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1044 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1044 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1044 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1044 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1044 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1044 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1044 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1044 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1044 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1044 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1044 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1044 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1044 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1044 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1044 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1044 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1044 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1044 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1044 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1044 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1044 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1044 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1044 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1044 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1044 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1044 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1044 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1044 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1044 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1044 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1044 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1044 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1044 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1044 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1044 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1044 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1044 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1044 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1044 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1044 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1044 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1044 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1044 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1044 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1044 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1044 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1044 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1044 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1044 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1044 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1044 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1044 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1044 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 2, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1044 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3714) : outRef i%2≠0 → outRef i/2<1044 ∧ newAt (outRef i/2)=i := by
  by_cases he0_29 : i<1856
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3714 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3714 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3714 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3714 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3714 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3714 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3714 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3714 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3714 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3714 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3714 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3714 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3714 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3714 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3714 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3714 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 20, newAt (1024+i.val)<3714 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1044) : newAt i<3714 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_8 : i<512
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
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := newPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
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
    · by_cases he12_14 : i<896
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
