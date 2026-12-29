import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x530bf103b836e043436d0da43f303643ee0358bf00d5806d0d9408e0d9035e0e4439a01403930e483710d88c233054bef2f6cbc904a012904ac2700338268032c067088022101142170108bd92f1c05b01700e80188106041410104000b402cc0b202b80850218082009c026009401f else (if page < 2 then 0x59c16505905e830c4bf703c00f303c80e318ac0df18a062730c0bf601bc07202585e0016005701505e21784c1e17342e50b742e811a4c2e09803f709cc27709343d831b8c2d08302290e7422412ac39c089c39b12a01e607b01e207c43cd07904243188c5030b0bf22f2c14a055814e else 0xf983dc0f6c3e11cd4cd531dc38c3350ccd3308c352fec6910c403140c4c3120cb86f40a5465519506e4194ccd309886d9095c25b095861909646c4185ccd230cc20e08141ff07f8615080820119441fc1840204080c67e07f4613184864f193860f332ccc131ccc322fe0be12f3c162)) else (if page < 5 then (if page < 4 then 0x1c7879233f0cda31f0c3a157c55e1574cfb152055932f07da149452415045431ba46e81bac756343ccfa3360c7a141851c13f04fe1b284fb13f44ff33e4c792ff447c120449112706a8126c6a71dc07471d7868a1a304761a344721a2473811d068b1d4c43010dc65a10cc7513358c78 else 0x23b0a0127fc8ea27f89fd23a49fb0fa03e92328a4228fca3d2318a3c28ac3c60f089fa27e089a27d089927c8a160e3ca1721c8a0d20a835c0b10284230098122f423d25501c1070c1c707141c4221490322248db22108e123788dd22bc8ae22b488f2230851213c7191c6871c1c74791) else (if page < 6 then 0x19d09202474b2f1908643191464423c88f02bd0b242334b1d2c70b1318106051818609182087a21d8afc2becaf11588a6426c4a6626d4a62153854d267053314c450a143850d25bc95c286c9562a14a192a08482121c934289493a28a0a4e2984454117445511644582458419107041b else 0x1e207871e507981e7479529e47961e88b8f1e5c79c1e8c79f1e84a6929b8b4029b475b1d64a572974b372cd0b352e5074e1d0073e28d4a3a2c68a382c60b881cc87131c487112d64b582690b332cc49762c58b141b0469325189402c489432cb8b0d2514b392c3cb0e2cb067919c8675))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x1d3473c1c7c7011be46ec1b7c6cd1ab06901970633187c5f115c855b147449d11e04390ff83e20e903300bf429b09f825d08c0207064811903940990168b782de4b7a2df0ba32df4ba41fe47f81fd47f42b74ba01f90ac42b18ac71f3c7cd2d58aab2d5cb8d2e10a6f1e2c78a1e18789 else 0x192cda835305a33520da236845383680d9f366cd991080d9734d033b36482d2363c2860904d88072cd20361c0ac347cd86006cd1e163858c162058215fc57b15d457414784d210fc4030ea45920dccd19345cba51eccba11e38ae129f44a227c435d200c7fb1fa07db1f007741d8c757) else (if page < 10 then 0x23308c122ec8b922e08b322b0864218885e213885a0ff06311d503a217bc73909f427a09f027b18b422d042c28b0a2426c041c2690230249091c08903700d203400b61fe8dc51f9cdc41f44d6b3700dbf3598dbd1d3cd6236e8733357cdb61c84db41c606e236c06c2355cdac19ecdaa else 0x212884b0c204f40c600741e949e6277866c2a4c858113812a23dcd7135c0d6e35b080505a0aa208aca9934606021db88172e189f03698d8a2ca8a4a2ca0b952e4ca212c28b09287cb082e24b872e28b812df8b272c98b632c1cb532c18b052d486221774999265c97422608972254967)) else (if page < 13 then (if page < 12 then 0x1b4c6f22d38d273490b3c0bf0b72208ca8b1ebc001346835527688c505d412101e8826004067a05f084d07a043410e07302eb081f1e0450823fca9c27889d71a3c37f27945012898a48279c9e40f289dc346c45300bc5cc20e087e03d407307209c402881be07002d32714d3304f0171 else 0x12c83de1cbc13e0bd41532a3881d21f012236b88211de8ad606306071cc447720d85f320bc81809443d0278c81b151483506a01b420b87a420c81861a20d3236dcd1c26f868734b0837083c60319008332b50b3b26f4d3726f07eb3574d2b20a09c33534d55354cd5035646bf356c6ae) else (if page < 14 then 0x4c0126076816b046c1f31a389e005483e318e02fb07e4a8c08fc0bd02bc15f05600ca1a0076909287f215cc7f70af415e07c882b15a49a604b014105081460e008d51b586490b680c02e142e923f430a1e4c8d30bc0804201cb1705a819f175c3c903a41b30f2c23402fc0201408aac else 0x371830e2a281fb0780576204030d20485a004fc66820505a2203c8fa203480e0bf8585050c1e30ea8161115c2ab0c2c2c927582060b702ef15dc1f70fd011e19c02c6164c0d304d413415e8815167c46d04dc7790c3077b15e425404d8133))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x377cddf377cddf377cddf377c5890c88ddf0b74ddf377c9f0377c5ae377cddf20e460c1e2031a2008ddf2000081377cddf377c31b1d5cddf1e1806804847840530ddf168013e0c4c11e16b416815901fe377c27b047c143377cddf0518000032c59f16082142d6807f164059e162c565 else (if page < 2 then 0x377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf05b881a377cddf05d8ddf377cddf377cddf05b4ddf377c9ca20a4ddf377c57f19e81bf20a8ddf04a4ddf377cddf377c658377cddf0504ddf377c15f377c14205b0ddf1e08ddf377cddf377cddf377cddf0514162 else 0x377cddf048cddf377cddf377cddf377cddf0598ddf377c122377cddf377cddf2114ddf377cddf377cddf13f4165244cddf2444ddf377c916377cddf06dcddf377cddf377cddf377c7d6377c7871f64ddf05a4ddf377cddf377cddf377cddf377cddf377c828377cddf377cddf377cddf)) else (if page < 5 then (if page < 4 then 0x377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf0490ddf377c12b else 0x377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf070cddf377cddf377cddf) else (if page < 6 then 0x377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf else 0x377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf else 0x377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf) else (if page < 10 then 0x377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf else 0x377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf)) else (if page < 13 then (if page < 12 then 0x377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf else 0x377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf) else (if page < 14 then 0x377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf else 0x377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf377cddf))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x25c0ae03700f805e02a013003a5a1119602b00d803c01800b405400cda03101680971016809401be80c405a025c405a02b012eb01d80bc057d80bc05600bd602f01680aef01680ac01729088ca015006801c00c00520260124a015006801c00c00520260046901880a404b880a404a009e4062029012e20290138097101780a404f9c06e02f013ee02f013801f380bc052027dc05e029013d2819405a025ca02d01480963e11d8f84663e1118f842e3e1078f027807c02000f806802c00e8f02780bc02000f806802c00e8f02780bc03e00f806802c00eb603b00f806fb00f806c0176c03e01d00dfc03a01b005c6013005801c00800320160047e03700f805eb80dc03e017dc03e017003ee01f00c805fe01900b801e2210b88841e20090018008002200e006002220090028008002200e00600222009002800c004001100700322009002800c004001100700228813402200d9a02d00880366807402200db403a011006cd00880340176804401a00be804401a00b85022809402a00d003801800bc4052011004c9014804401324032011004c9008802400f48044012007c804401200783021808c02600b0038010007,0xd820d1e0d080ca40c760c490c1c0bef0bc10b940b660b390b230abf0a5b0a2d0a0009d309a60979094b091e08f008c3089408660850083a0824080e07f80794073006cc069e06710643061705b305860558052b04fe04d204bc04a6044203de037a031602e802ba028c025f0231020401d801740147011900eb00bd009000640000) else (if page < 2 then (0xa703380dc05e028013c09400ea703380dc05e028013c08c00ea703380dc05e027812808c00ede04f025811e9a11fa68446980cc036014009a04a0220032980cc03601700a004d0250032980cc03601700a004d02200335813c09600bd605b027812e7813409600bd604f026812ed813c09a04ba4847e92111a403200d00500248118088008a403200d0058028012408c008d204902380268813c092047ce04f023801eb813c08e0079e049023801f3813c092047ae04f024811e8a11bca04d0248117f80fc06e01ffc06e02f00fff01f80ec03ffc07e03b017cec23f3a05d01e807c03c01d80a8035ec076033015f6033015806ff01d80cc037e407202900cf901c80dc05337097cdc23f3605b01d807c03801b809802ddc06e03300bf701b80cc04fb80cc04e017ee03f01b80cff01b80cc04fc80dc066017e406e033013fe03901b80cf880c4052011e20310168047101680a4023c406202f008f101880bc053880bc052011e203101780b65e12d9784a65e11f9784465e1079702b807c03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e,0xcfc0c980c340bd00ba20b8c0b760b120aae0a4a0a1c09ee09c009920964094e093808d408700842081407e607b8078a075c072e071806ea06bc068f06610633061d05b9058b055e0531050304d504bf04a90445041703e903bc038e03610334030702da02ac027e0251022301f501c8019a0184016e01580142012c00c800640000) else (0x5a81d407a03701b00d604a015790348124053c40d2049014f903881a4053e40e2069033d9c29f67097d981cc07603701a00ce04601358429f610a6d842936108fd842236007002000c205e02e01600a16007001840bc05c02c01400416007002000c205e02e01600416007002000c205e02e01400416007002000c205e02c01400410206102c8086040fa06102ee102e813403bf40c205d026fd02e816c09bf40c205d02de102e816c09b5b0a7d681b407a02f01700b604a00d4081e40c2059f20590248067c81840b2019c20590248067c81840b2049c205902b8067c81840b2057c205902b8126ae14fab847eac0d603b01780b0057023005b881840a2011e2051024804708144092011e206102881278814409a011c20510268047881840a204da204d02480470814409a049e205102780470814409e011e2061028813e8813c092011e205102781270814409e049e205102781370814409e04da204f02681269e14da785269e12fa7847e9e111a7842e9e107a703380bc050027812808c00e,0xc070ba30b750b470b190aeb0ad50abf0a5b0a450a2f0a190a0309ed0989092508c1085d07f907ca079b076d073f071106e306b5069f063b060c05de05b005820554052604f804ca04b4049e043a040c03de03b003820354032602f802ca029c026e0240021201e401b60188015a012c00fe00e800d200bc00a60090007a00640000))) else (if page < 5 then (if page < 4 then (0x2040fe07d030c081fc0fa071bf8586fe14fbf84befe11fbf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebf03f80fe07a03b01b80bc03ebe8586f80fc04001f40f406c02e00f3e81ec0ea03dbd8516040fe07d03dde81f407e03e01ec0e405a01d5e81f407e03d81c80d405a01d7f03d816c077fc0f606b01dff03d81ac0b7f40f606b02dff03e81ec0b7fc0fa07b035de42e3790b0de429f79097de01f008003c81d80d005801c4081e40ea039fe07702b80dff81dc0ce037fe077033815fc81dc0ae037f207703380dff81e40ee037b88586e212fb88446e008003881b80d806802800c2e00f004001c40dc06c03400c3c40e2051018f882040e2031f104081c40a3e207103780c7c40e206f028f882040e206ff103881bc0d3e207103781b7f81bc0ce04ffe06f035813ff81c40de02ffe071037813f881bc0ce02fe206f033813ff81c40de067e206f03580bf881bc0d604ffe07103781af881b409a02dfa07103680b7e81c40da04de206d03280b7e81c40da06bb5853ed612f,0xc0a0bdb0bac0b960b800b6a0b540af00a8c0a280a1209ae0980096a093b08d708730845081707e907bb078d075f07490733071d070706a306740646061805ea05bc058e0560054a0534051e04ba0456042703f803c9039a036b033c030d02de02b002820254022601f801ca019c016e0140011200e400b60088005a002c00160000) else (0x1da0ad0528237b417a0ad052f682c415a0a5b1056829411b7a0b10568297b415a0ab052d682ac14a08db105682ac14bd40ae05602ac14408a0157502e81580ab0510228055d60af055822fac1760af055f582ec15a0abeb05782b41575e0ad055822eec15e0ad055f883a41620a9e805c02c01520a605200a3a01700b00548298110028e905c82a414bd20b10548296c41520a5044f482a414e0a5a90538294113620a90538296fc16e0af053f302d81500a7051021804dce0b7057829edc15e0a7043f382bc1520a7e405a02b01500a50510213901680ac0528288108024de05f027c134096047007b701780a004e826811801cdb04f826c117b60bb04e826e7c13a09b045ec02e014009904b02200317e0b704f825ec01400910470230110010d0058024411c08c0440043401600a00488238118010d0058028012208e0440043401600a00488230110010a10488234113620a1048823ec412208f044d8824411e08d9104782341139a0ad04882373413a091046d6827412208dcd04882341175a091046822e7412208d045e482a4122089c904c824411392091044821e64122089043c081e40e20618103e81c40c30207d03c8186040fe079030c081fc0f2071,0xe090dda0dab0d7c0d4d0d1e0cef0cc00c910c3b0be50bb60b870b580b290afa0acb0a9c0a4609f009c1099209630934090508d608a70851082207f307c4076e071806c2066c063d060e05df0589055a050404ae0458040203ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0xee06f034019e0c6047013bbc19e0c7047e7832c18e08ff1076834419bb80d0066832818808c02676034019a0ca0620230099d80dc068033419408c0267603701a00cd0620230099da0cd0628237341960c5046f683341960c5eb06d833c1979e0cd065822fac19e0cd065ed833c19a0cbf10748344193b00d006483181880880247403401920c60620220091d00d806483181880880247403601a00c90630220091d00d8068032418808802473833c18e087cf064831c10fce0cf064831f5c19e0c9063f283341920c5c005f82e816c0ae04f00fbfc17e0b7057df82dc15e09fff05f82ec15f7e0bb05b827efc1760b7057fe030017a0ba05a0270079f80c005e82d015809c01e7e82f415a09dfa05f02f01760aa04d00ebe81780bb05902a813403ac005c82d81680a804c00e3e01800b905b02d0150038f806002e416c0b404c00e3e41720a904cfb82dc166097f705b82cc14f6e0b3053825fdc17e0b7059dc82dc1660a7bf05c82dc167800b105702b01500900187803001620ae05602a0061e20b10548247c41620ad054f882c415e091f105882bc153e20b105782b7c41de0b1057df02c015e0aa053023805ddc0be05802bc1540a60177702c015e0aa053023805ddc0be05802bc15408e0177702f81600af053023805d7e0af053823fb01600ad055029011802cec05e02c015a0aa04600b3b01780b0056829011802c,0x10040fae0f7f0f500f210ecb0e750e1f0dc90d9a0d6b0d3c0d0d0cde0caf0c800c510bfb0ba50b4f0af90aa30a740a450a1609e709b809620933090408d508a60877082107cb079c074606f0069a064405ee05bf059005610532050304d404a5044f03f903ca039b036c033d030e02df0289023301dd01870131010200ac00560000) else (0x8003c41dc0e806802c00e10007883b01d00d005801c3c41a20b1038c041e20b1038c041e20d1038f883a41620718083c41d20b1f107682c40e30107883b40e30107883b41d3e20ef05881c7c41de0d1038c041e20ef038f883bc1d2071f107783b40e3e20ef06782bffc1e20ef057ff83c41de0cff107783ac15ff80f007683a81c80ac0367e03b41d40e406602b00d9e20ed06682b7f41e20ed056fe83c41da0cdf1076839419be20ed0758337f41e20ed075fd03b81d80eb06502a80d5f00f007483981c80a80347c03a41cc0e406402a00d1e20e906482a7e41e20e9054fc83c41d20c9f1074839c153e20e90738327e41e20e9073fb03b81d00e706302980cd0007083781b80d00500182000e106f03601a00a00304001c20dc06c03401400608083841ba0d9e106f83741b3c20dd0668277f41c20dd066f083741b60cde106c8324133f20e106c8327841b20d7064fb03781b00d706302580adc00d106703301900900287883841a2091f10688324123e20e10688327c41a20cd048f883841a20cdf10688334193e20d10678247c41c20d1067f8834419e0c9e1068833c193e20d10678337b81bc0d0067832818c04eee068033c1940c6047013bb81bc0d0067832811c04e,0xe3c0de50d8e0d5f0d2f0cff0cd00ca00c710c410c110be20bb30b830b540b250af60ac70a980a690a1309bd098e095f0930090108d208a3084d07f707a107720743071406e506b60687063105da0583052c04fc04cd049e046f0440041103e203b3035d030702d802a9027a024b021c01ed01be018f01600131010200ac00560000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x3a40d3ce067e1030ef817f740bbb605bd902ceb815f440a39e04fcd026e5812f240938e047bf01fde80f6e407362031af017d680b6ac05752029a7013d080867c03f3a01d9b00dcc80665c02f220118f007c680362c0171200987003c041f20f1070c041fa0f1070c041fe0f1070c041fe0f9070c041fe0f9078c041fe0fd070c041fe0fd078c001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f4041fe0ef05fc041fe0fb077c001fa0fa07a037017807cff07d836c177fe0fb07582effc1fa0fb05dc001f20f607a03a01700788003e41ec0e806c02e00f1fe0f7073835ffc1f20f705bff83e41ee0d7ff07c83dc1cffa0f907a8396000f107703b01d00d00584001e20ee07603a01a00708003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee0760340160070,0xa1a0a0509f009db09c609b1099c09870972095d09480933091e090908f408df08ca08b508a0088b08760861084c08370822080d07f807e307ce07b907a4078f077a07650750073b070b06db06ab067b064b061b05eb0594053d04e6048f045f042f03d803a9037a034b02f4029d026e023f021001e101b2015b010400ad00570000) else (0x4980cc02668833ae5e32489064006001032518d4477928c6f920c6b1d02e80758d8c478d0c43830bf37e0bcb1602b0059790ba3740b76223888144022b745a787813c01eb4c59387013801c860130018ad0555840120010aa853f105d542a0c1408a005540295881e9f14ae06043001a950817f818007e0207e03000f8040f806001e0081e00c0038010380180060020600154081980c00260103201800480206002e808003ac005b010006d800ae02000bb001580400166002a0080028c00428103c41660a503880cc04bf40d90697801b20d27d41e9f503a7c41e1f1038704181b30596cc065a505269404901040ff81fff40fbf607bf703bf781bfb40dbd606b,0x80b07e707cf07aa0786076107490731070d06f506dd06c506ad06890671064c0628061005ec05d405b0058c05740550052b051304ef04ca04b2048e04760447041803e903ba038b0369033a030b02dc02ad027e024f022001fe01b50192016f01590143012d0117010100eb00d500bf00a90093007e00690054003f002a00150000)) else (if page < 10 then (0x1960ab045d5826c1179608f045d5823c1173608f045d582341171e08d045e3823c10f4e08f043cb823c10f1e089043c5821f781ac057bc0d604bf606f035ef033809f7819c08fdc0de067f605b00ddb025806ef816c037740b601bba05b025d902b805ee807401b7404201df404201dba01d00df403600d8403a01bb2019004d9010806790108066100c8026580ac0172c03600bac03600bd80340173f03f80fde48eff3e03f00f9df8ed73c03e00f1da8eaa273eac743ea8741e8472d135f42397cd40ea03572e38c899f961c6666073019b8c1c0c4cbc58e073203900c9c08ddf3003800c12d03680b5b68d8f2b03580adb18d62255d6069d93819c04ed38689,0x80507e307c1079f077d075b0739071706f506d306b1068f067a06590638061705f605d505b40593057205510530050f04ee04cd04ac048c046b044c042c040b03ea03ca03aa0389036803480329030502ed02c902b1028d026802500238021301fb01d701b2019a017601510139011500fd00d900b5009d00790054003c00180000) else (0xe605b02b814e0a20437303381900c70437f02000fe06e03081780b605002680f8076020d980ec06fc00c00508278120020a403200f206802b814009e0490044e4072ea0730390145740b605a02cc145dc0de068033c18c08b0276cc1760b5ee068033c194089043f702f81600af053021810802e8f017804001f00d005801d7c0a004f826812c08ef2627fefe27ded6279eae273a204502181092d095829c06e02f01740b2050027803b660bb05bf203301680a8048023805f4a0b5f80693a01a00cf064831012208702474238b83a81cc07f03881bebc1440910478213801b2072f001479d0cbf5f8ad3f60eb065f683ac157da0eb065fd83b41d7de0ed075fb839c14fee0e7063f7839c18fd20e7053f4839c18fee0e9073f783a41cfd60e7eb072f38397ec1b60cbdf06d832f7c1ba0dbf706b831fdc1be0d7df06b831f641ae0c7db06bf503681980cb045012b981ac0ce063821808dba0a104ede828413bb20b904cec826411372099044d082641133a099,0xba00b570b1b0a840a610a1809a709900961092508cf08ac0863080007a90760074807300718070006d10652062f05da05c405ae054b04f204b60493047d0465044d042b040903e703c503a30381035f033d031b02f902d702b502a0028b027602540232021001ee01cc01aa01880173012a00e100bf009d007b0059003700150000))) else (if page < 13 then (if page < 12 then (0x3e01c00d906b02600b1f80e006e836819805cda06b59210cd68108ff837c19fb1c0fe05f00fff83841bf6809c04c0213f01f00f507202d3e01ea0e405a01d3800738d034bc0011ff82fc1680b3057828bfc1dc0ec07583341760aa045d5400f804401f5504382180880140060029010004401d55025c0ae03700f806002f0070034013c20b4050827c1095500140069381e20ee07083781940c6027554295813c02200ff107503901a00c90620288110087aa852b09701b807c03701800bc054011e8470305a0294144084035019805b3203901680a5051021005bd08e3206a0337d41fa0f9e105a02841220848003c41dc0d006683241600a20385e010007903b01d00b0038ee068033c1940c60477c03dc1cc0d605b7883a81d20c90517883b41cc0ad0514d426603f81bc09fcb8e060e607201e40e2069012ff83bc1c80cf0515e010007903b01a00c204901c69415a0a9da066032c157fe0f10778390145e20ef072033c145880b4053e20ef07202bc145f40e006cbb817c0b705802bc13e0870174f01780a004901f00dc04001f0088038018007a203100c80540240116040427883241600a905302901114c03d81b00b605002781340194803b81a00ae0500278124011a00b005782881400910460042000e106e035c1a00a08d016807401c00d802b401600a0048823010e010d0058028012208b0440042aa14ac25c0ae03701780a004f01f00c005e02000fc001ee0e106b8340141888afe223e006702000dc06102f016c0a004f010006c01d9c0ae04f024011e00e,0x11ca118111381123110b10f310d1109f107d104e10120fd60fc00fa90f930f4a0ee70eb50e350db50d790d540cef0cb00c400bc00b4d0af50ac30aa00a6409f3099c0953091708db089f086107fb07bf075b0738070906cd069106710635061205af051804ce04b7046103fd0399033602ec02a2024c01f6014f010500e000490000) else (0xf107202d01660a80528288108071019e903280a7a11c5c1ca06a03355412d095825e06e02780f804001f0074b425602f813c03fd08e3255409702b80dc03e01800bc05200ee002dc16b6e0a104f8244109f0078833c1600910460222d3155022007102800a40400110076ee358f883901680b105282881220848003f41e20ee07203401600a204201c2000ff07b03b81b60beaa804f017803e48074036018c0c40440123d81dc0e706302c41520a503374238c81c40de02fe406603141092603c41ca0cf064831814408f04201300919e0cb064831c144084cf051024411e084bc03e010007f03c81a00ae03800cdc010007103701b009a04901800a7c41da0e6066828b3c15e0a20478212340e002d0077c80c80628213a01a00c906202c01440a004882201080480086802c01440a004f82441180840086941e20e906482b0144084d283c40e3c20dd06c8334168084aa804f00f803f6381fc0be04fc4422d111f40381cc81c00d97f837c13fb1c0c205f027e22111887fb41980c50425582000e106802800ec05e02b811802d0007083601a00cd064828011a0880244001c20dc06803341920a00460224099fa0e106e83641680848003fc1dc0de065831c17dc20df067f0837c13f880447be0cf04fc001fe0ee06f02f816e09b03f6ef130da610ec001c20de06d83401920b40500212000e106f03341920a0c96241d3a24fd1224dcea249d8e257d8e05a02b6db12dca8054,0x10a4102710060fc70f470f090e7c0e590e1d0dc60d530d3b0cd80c5a0c100bde0b860b230ae40ab50a2909e009a4093308c20886084a081907ea075306e3068c0669062005ee05bc0597057f055b0539050704e204b3043503b7033902f0029902770255023d021b01b7019f0187011600cc00b4009c0084006c0054002f00170000)) else (if page < 14 then (0x11107883381800b705782780e2050020008003000ef106002dc15e09e028813c080029008803ad3008403e011e84719363955029c0ce03701780a004f00755408802400a00300168080032011007780300080031008f4238c81c40de04f8003fc1dc0e406f02f816e0a2aa812e05701b807c03b01800bc05200ec4426411186940530007883b81bc0d006783341920ad05101c0099b1c0c205f00fff839019e0c0047822c0e205102000472518343800b4e106482e01520a004c82580310a027813405401a0088038017b1c15c09e03700f806002f016808003e01d0070030017a506002d015c0a904f02400fe04001f003ba11c64aa812e05701b807c03001780b401d2d093040c0ee06f033c15c09e048023c0e206e01f00c005e02d00f806402200b9804980b4058027412208704201c40a204ffe07803bc19c0ae03771907f83b819e0c0057024011e07102000f805a02500ccfc10007b03b819e0be03f74034018c0c40600220090040ff07b03c41dc0e105f01fb8417c0b404f826812c08400f78834419c0c004881fc0f206e02f010007c00e8b01520310178047c41c80b405882bc14a0a20426002d80fe07002000fe000e106f03601a009d8f017807c01f00d005801d9c08003f81b80c2057028013c07c0200076702000fe06e030816c0a004f01f008001db1c22208003701840bc050027808001dea0b605a02cc14a0a203a8097401600a00488238119b1cb4c07d03081740b32603b01b80d006503100996980c202100ff4238b9b1caa814e07283380dc05e028013c01c00bc442230d283970016c03f01d807fe00ee07202f81600af04746a2230b0038018008003f81840a004d0200083f81c00c004081c7c41920b004c824411c08cd8e5540a701b80a004f026807f201500980448218109d80e106803341920b4058028812208c042748394193b1caa814e06701b80d605e028013c01da00c905a02c015e0ad052028812208c04200b00214803881940b0050026812408d888150028f606e03601780b6050027813401c00ccd05a02881400910468224108010d280b4053698038018a781b80bc03e01800bc03e016007002f3810c06e02f013c09a049013005801c008003f4238185e010007903b01bc0d406102480e2000f907b03a01b00b8,0x1a0d196818de18ac181f179f1763172416c0164016011569153714ba1488142513c1130d128211f510f41068101f0f6b0f130eb00e5a0df70d600d220cbf0c760c2c0bd50b4b0ac10a4109de0995094908f108bf081807e607aa075306ba067e062805c2057904ef04cd044d03a90345032002a40234021101ec016e00d7004a0000) else (0xd8e6b134e9928c6c6353111884b4c55411187001e20e0067030016e0b405702a014409e04882380dc06102f013c08002f0076c72d305801c008003081780a00490104041fe0f50788390169800b705701000236980c2021008e002dc15c04e02078833c1680b005682881400910470213b585801fe0f107703901c00de05f02dc1440610280134092020de05f02dc1680a2050027c11c084e106002dc15c040d8e17e08f03f813c08003f81b80bc03e01d80cc03e00ec4424e0e003c41c20b4054024411c08402777037819e0cd065828811c084f006002dc081a00b405782b41440a00488238109f007f839016e0b0057828811dbc0be05b82d014409f0488238109fe0de05b82d014409f0488238109d08e326c72d3155043c0ae04f01b80bc03e01800bc052020e106f03401800b405002040fe0710206c72d3155043c11e04f017807c02000774238c9b1cb4c55410f02b813c07f01800bc052011c005b8100051b1c25e0fe04001fc0dc05e028013c07c00eff07882dc1600af053023805ddc0d006782f816e0a204f823810804e00f46a16007f03801800710280134080020de05b828013e09a047007b2c1740ac055828a6012609201dc0cf05102381080710288047c41800b7058029808003f017007f63955029c06e028013c09201fff07a83c41c80c005a02c00e0061028813c081dc0de06002380c2051027010002316082812208d01d80bc0575502c012e08803c4120071030817807c030017808003a0110077f83c41c20cf05f023809db20be050027c12c08e00f6002dc11e0408e030017a0ad030810005e02b010007c03a00be066c7311070034a0f1070833816809104201b80a004f01780a403e0190076941e20e10670300168091028810005e02900f806401da507883841800b4054026412208f0288103841a00c905802b41440a004c824411e08499034a0c005a02a40818006f027810005ffe0f1070030016809e04881b80a204f02000bc0520190077f83d41e20e406802d01600ad05102100e16982c00ff07883801a00c005802a40e005e0280100041fe0fd07883901a00b005102100e1fe0f106002d0122071028813c081a507f03001680a9048823c0e204000cd8023c0ff07883b81800b704f01c40de050027810004001900770336395504741c00a7047819c0b704f01b80a004f010007c03200e,0x1ae8195718d7188d1851181f17e317661698162815ec153814ab1448141913a9134512d5126511a4112710a710000fd10f440ee10e570dd80d820d460cba0c4a0be40b4d0add0a8509b70961090b08dc0844074f069d06120588053d0501044303b903050295022501a700db0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<950 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3526 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x80000200002000000000000000000004000060000600000000000000000000000000000040000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000010000000000000000000000000000000000000000000000000002000100004001009041044002400000004002400080010000800000004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3527 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3527 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3527 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3527 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3527 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3527 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3527 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3527 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3527 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3527 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3527 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3527 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3527 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3527 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 54, refAt (896+i.val)<3527 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<950) : refAt i<3527 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_7 : i<448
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3527, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<950) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3527, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<950
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x455002dc198c00b703ed002dc1b9400b7046b002dc11a400b70465002dc118c00b7045f002dc185400b7066b002dc124400b7059b002dc111400b70449002dc114400b70639002dc11dc00b705e9002dc15cc00b7055b002dc129c00b7015b002dc01bc00b70633002dc110c00b706ef002dc106c00b7054f002dc104400b70413002dc1aac00b7068b002dc1bb400b70669002dc090c00b70497002dc082c00b706f9002dc0c6400b70315002dc1b2400b7016f002dc043400b7010b002dc07e400b7014d002dc10d400b70437002dc10fc00b70675002dc1da400b7005b0030c018c00c300610038c07fc00e3007f0038c110400e303d70038c171c00e303530038c109400e304150038c155400e304710038c02ec00e307270038c02f400e302830038c07bc00e302bb0038c165400e304590038c181400e301570038c0fd400e300e500a5401be02b6006f820c801be0852006f823c801be0c1e006f823a801be08de006f82a2801be0bca006f8230801be0c3a006f8236801be08e6006f823d801be0a86006f823e801be0c16006f8339801be0e3e006f839f801be07aa006f83a8801be0eb2006f821d801be0ec2006f83b2801be0b0a006f82a0801be0bee006f8229801be0ed6006f8338801be0c8a006f81e7801be0872006f8300801be0902006f8242801be090e006f8318801be085e006f8388801be08aa006f8331801be07da006f8372801be08d6006f8234801be08ca006f8231801be08be006f8335801be0922006f82cd801be088a006f8224801be08a2006f831c801be08ee006f82f4801be0ae6006f82ad801be094e006f83a4801be0e96006f839a801be0886006f8377801be0466006f8161801be0836006f8238801be0a9e006f8208801be0826006f8355801be0d16006f8376801be0cd2006f8121801be092e006f8105801be0df2006f818c801be0d92006f80b7801be021a006f8085801be0206006f821a801be087e006f833a801be0ed2006f802d801be00c6006f8030801be03fe006f803f801be0882006f81eb801be0e4e006f8037801c600e200dd82e38037606a600dd811880376050600dd82eb80376089a00dd82e480376084a00dd815d80376077600dd806980376000200dd811d8037607fa00dd820b803760bde00dd82be8037601ba02158268808560bf602158153808560a0e031e80adc106402b7042900adc11e402b7060f00adc11d402b7046f00adc151402b705e500adc118402b7061d00adc11b402b7047300adc11ec02b7054300adc11f402b7060b00adc19cc02b7071f00adc1cfc02b703d500adc1d4402b7075900adc10ec02b7076100adc1d9402b7058500adc150402b705f700adc114c02b7076b00adc19c402b7064500adc10e402b7060100adc120402b7048500adc121c02b7063100adc10bc02b7071100adc115402b7066300adc0fb402b7066b00adc124402b7047700adc17a402b7057300adc156c02b704a700adc08dc02b7063300adc110c02b706ef00adc106c02b7054f00adc104402b7041300adc1aac02b706ed00adc19a402b7024300adc125c02b706f900adc043402b7010b00adc07e402b7067500adc016c02b7006300adc018402b7007f00adc082c02b7031900adc1b2402b7043500adc10fc02b7021500adc110402b705c700adc109402b7041500adc155402b7047100adc01bc02b700bd00adc175c02b701f300adc056c045b00d3006e408560c62021580ff8085603e6021580f88085603ae021582ca818120417022d0105c08ac041702150105c0864041705590105c082c0bdd06ef83b081bbe0eb206ef83a881bbe0e7e06ef820c81bbe0c8206ef837781db60846076d82aa810ca0c8b05450322c17940c8b04610322c16140c8b05410322c17dc0c8b04530322c04740c8b041b0322c153c0c8b04130322c1aac0c8b06690322c1db4048502378214808de0832023782a2808de0bca02378230808de08f202378307808de08ea02378237808de0b0a023782a0808de0bee023783b2808de08a6023783b5808de0ce2023781e7808de0eb20237821d808de087202378300808de0c3a02378236808de08e60237823d808de0a860237823e808de090202378242808de090e023783b0808de0c6202378217808de0e220237822a808de0cc6023781f6808de0ea20237839f808de07aa0237838f808de0ce602378372808de08d602378234808de08ca02378231808de08be0237830a808de091602378301808de0cd602378248808de0b3602378222808de089202378228808de0c160237831c808de08ee023782f4808de0ae6023782ad808de094e023783a4808de0e960237839a808de088602378161808de079602378238808de0dde0237820d808de0a9e02378209808de0d5602378376808de0cd202378121808de092e023783b6808de0df202378085808de029a0237833a808de00b60237803f808de0e4e02378037808de0c8a02378226808de062a0237811b81dbe0476076f821b81dbe08b2076f824681dbe099a076f807281dbe03be014a83b6c0fbc0edb011303b6c08b40edb021d023f41bbe088606ef821d81bbe087206ef830081bbe083206ef82a281bbe0bca06ef823081bbe0c3a06ef823681bbe08e606ef823c81bbe08f606ef82a181bbe08fa06ef824081bbe090a06ef824381bbe0c6206ef821781bbe0e2206ef830781bbe08ea06ef823781bbe0b0a06ef82a081bbe08aa06ef833181bbe012a06ef808e81bbe0d4606ef839e81bba0ed7041903b5c15140ed705e503b5c11840ed7047903b5c183c0ed7047503b5c11bc0ed7058503b5c15040ed705f703b5c1d940ed7045303b5c1d640ed7043b03b5c10e40ed7060103b5c18740ed7046d03b5c11cc0ed7047b03b5c150c0ed7047d03b5c12040ed7048503b5c121c0ed7076103b5c18c40ed7042f03b5c1c440ed7045503b5c198c0ed703ed03b5c1d440ed7073f03b5c0f540ed7071f03b5c19cc0ed706e503b5c11ac0ed7046903b5c11940ed7046303b5c117c0ed5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4a5002dc12a400b704ad002dc157c00b7055d002dc10e400b70601002dc121c00b70475002dc11bc00b70585002dc150400b705f7002dc115400b7060b002dc10a400b7055b002dc129c00b7042f002dc1d6400b7043b002dc1d8400b703ed002dc198c00b70711002dc18c400b70765002dc114c00b7076b002dc19c400b70645002dc016c017703e3005dc1d2c01770633005dc110c017700c3005dc10cc01770555005dc108c017705a3005dc18d401770547005dc104c017705e7005dc125c01770243005dc19a4017706f9005dc082c017701cf005dc05bc0177014d005dc0c6401770315005dc10d401770437005dc01c40177006f0352401c60406007180ff801c6087e007182e38110200df06310037c018400df05c70037c12bc00df01550037c059400df04c10037c04ec00df06890037c181400df04c50037c0fd400df00e50037c075c0295006182558018602fa006180a08018602ca0061826680186029e00618344801860c0a0061825f8194a00b70419002dc10a400b70479002dc183c00b70475002dc11bc00b70545002dc179400b70461002dc187400b7046d002dc11cc00b7047b002dc150c00b7047d002dc182c00b70673002dc1c7c00b7073f002dc0f5400b70751002dc1d6400b7043b002dc1d8400b70765002dc161400b70541002dc17dc00b70453002dc1dac00b70671002dc191400b70439002dc180400b70481002dc121400b70487002dc18c400b7042f002dc1c4400b7) (ReplayFast.packedGroup 2 0xb70751002dc1cfc00b703d5002dc1c7c00b70419002dc151400b705e5002dc118400b70479002dc183c00b70673002dc1b9400b7046b002dc11a400b70465002dc118c00b7045f002dc17a400b70573002dc187400b7046d002dc11cc00b7047b002dc150c00b7047d002dc120400b70485002dc19ac00b70491002dc18dc00b7))))
def a0 : List (Nat × Nat) := [(45,0x6002dc15c040), (48,0x36396984f01780b003e01c008003f81840bc0500268124052021), (55,0xd8e5a613e09e03ea1780b005681c008003f81840a004f0268124052021), (56,0x3ea0c004081fc0c2040), (261,0x1a00b405802b41440a00488238108010)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x127834a8049e044e012782e881562024707510091c0c3c0247005b0091c0a640247073f0091c0f540247071f0091c1064024706730091c1514024705e50091c11840247061d0091c11b4024704730091c11e40247047b0091c150c0247047d0091c182c0247060f0091c11d40247046f0091c10a4024701270091c10d40247012d0091c048c02b7041b00adc11fc02b7054f00adc104c02b706ab00adc090c02b7064900adc1d7c02b7021d00adc0d5402b7066f00adc0bc402b7050300adc14340bdd012781b08049e0532012780a08049e061e012783398049e0a8a012781f38049e01ba012783208049e024e015b82118056e08fe015b820a8056e082e015b82aa8056e028e015b834c8056e069e015b81668056e0a9a015b82ac8056e042e015b817380bd2028f030f00a3c0a64028f03c500a3c0d84028f067f00a3c0434028f03d900a3c08740d29014181ed8050605160141812680a32021b07330086c16fc021b02d10086c0b4c021b05710086c09ac0ab100dd81ed803760ce600dd82a2803760bca00dd823080376083600dd82a780376082600dd835580376048600dd835380376049a00dd81468037604ea00dd8132803760b760382805ec1064017b0545005ec1794017b0461005ec1874017b046d005ec11cc017b0479005ec11ec017b0543005ec11f4017b0481005ec1834017b0483005ec10a4017b02ff005ec0c04017b0753005ec195c017b0437005ec048c086900b78187802de053200b781b0802de07b600b78164802de0bea00b7839d802de051600b78180802de048e00b7827f8156201330419004cc1514013305e5004cc118401330479004cc183c01330475004cc11bc0133062f004cc117401330751004cc016c0133061d004cc11b401330473004cc11ec01330543004cc11f401330481004cc183401330483004cc0d84013303db004cc1cfc0133071f004cc19cc013306e5004cc11ac01330469004cc119401330463004cc117c0133045b004cc17e401330615004cc10a40133059b004cc111401330449004cc161401330541004cc115401330451004cc10e401330601004cc121401330487004cc17dc0133060b004cc18e401330453004cc1bec013305df004cc02dc0133043b004cc1ba4013300bd004cc110c013300c3004cc1d0c01330169004cc0124013300dd004cc17740133066d004cc0f74013300990086c0034021b041b0086c119c021b00230086c153c021b04130086c1aac021b06a70086c0934021b028d0086c09d4021b02650086c098c021b05710086c1134021b00150086c11fc021b03070086c0e0c021b03810086c0cec021b040f0086c1da4086900dd83a88037600b600dd81b08037607b600dd839f8037607aa00dd838f80376083200dd8339803760a8a00dd82f28037608c200dd830e8037608da00dd82398037608f200dd823d803760a8600dd823e80376090200dd8242803760cd600dd830b803760c1600dd8304803760c1e00dd823a8037608de00dd82148037607de00dd839880376025e00dd809480376083600dd821a8037608fe00dd82a780376082600dd8355803760d8a00dd8121803760d4e00dd81aa80376049a00dd81c180376051a00dd8132816ea017b043b005ec1d44017b005b005ec1064017b0545005ec1794017b0461005ec1874017b046d005ec11cc017b0479005ec11ec017b0543005ec11f4017b0481005ec1834017b0483005ec0d84017b073f005ec1c7c017b060f005ec19cc017b06e5005ec11ac017b0469005ec1194017b0463005ec117c017b05e9005ec15cc017b0485005ec19ac017b0491005ec18dc017b04a5005ec12a4017b04ad005ec12c4017b0561005ec1574017b0439005ec1804017b0487005ec11d4017b046f005ec1034017b02c9005ec17d4017b0729005ec02f401bb0167006ec0374021b030b0086c0c1c021b04350086c10dc021b075d0086c1da4021b06ab0086c103c021b054f0086c1b44021b041b0086c0e44021b0209025540376083200dd82a2803760bca00dd8230803760c3a00dd82368037608e600dd823c8037608f600dd82a18037608fa00dd8240803760c1a00dd8241803760bea00dd802d80376059200dd821d803760ea200dd81b0803760e3e00dd8307803760ce600dd83728037608d600dd82348037608ca00dd82318037608be00dd821c803760c0200dd824280376090e00dd821480376060200dd817f803760cae00dd831180376086a00dd820781da2017b045b005ec17e4017b0615005ec1514017b05e5005ec1184017b0585005ec1504017b0455005ec1774017b066d005ec0f74017b041b005ec1d34017b06ab02a7402de083200b782a2802de0bca00b78230802de08f200b78307802de08ea00b78237802de0b0a00b782a0802de08aa00b78317802de08ba00b782fb802de08a600b782ef802de0ce600b78372802de08d600b78234802de08ca00b78231802de08be00b7837d802de0ea200b7802d802de0c3a00b78236802de08e600b7823d802de0a8600b7823e802de090200b78306802de090600b781b0802de0e7e00b7838f802de0bd200b782b9802de090a00b78335802de092200b7831b802de094a00b78254802de0aba00b7821c802de0c0200b78243802de0c7200b78214802de0c4200b78186802de060200b7817f802de0ea600b7832b802de086e00b7821a802de024a00b78005802de017600b78221802de0be600b78061802de0e8600b78024802de009600b78011802de017a00b7800c802de002a00b781dc802de0d1200b782eb802de095600b781e4802de005600b780a3802de016e00348061c016c018703db0061c1d440187073f0061c0f540187071f0061c1064018706730061c10a4018705450061c0f8c018700c50061c10cc018705550061c108c018705470061c104c018702430061c1b14018702610145402f608b600bd82fc802f60c2a00bd82ee802f60cda00bd81ee802f6013200bd81bf802f6070200bd8233802f60a5a05b8805dc0b240e45) (ReplayFast.packedGroup 3 0x127820b8049e0aaa012782388049e0c96012780938051e0d32014780968051e08fe014781a78051e059a014782a68051e0ab20147810b8051e05ce02f48096c1064025b05450096c1794025b04610096c1874025b046d0096c11cc025b04790096c11ec025b05430096c11f4025b04810096c1214025b066b0096c1244025b04950096c148c025b05e90096c15cc025b055b0096c129c025b04430096c1494025b054b0096c1a8c025b043b0096c10e4025b06010096c121c025b07370096c15ec025b01fb0096c1814025b01f30096c07c4025b01dd0096c070c0cf5012781878049e0532012781e28049e06c20127833f8049e021a012780a38049e07b2012783af8049e04ca012781318049e0cb6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x127838f8049e00b6012783a88049e06c20127814c8049e0282012781878049e0e7e012781ea8049e0832012783398049e0a8a012782f28049e08c20127830e8049e08da012782398049e08f20127823d8049e0a860127823e8049e0c16012783078049e08ea012782378049e08ee012782148049e07ce0127806e8049e0c82012782118049e082a) (ReplayFast.packedGroup 0 0x127821d8049e0246))))
def a1 : List (Nat × Nat) := [(76,0x1800b704f024009c040), (91,0x1fe0f106782dc15e0a2048823810804e), (93,0x7f83c41c20cf05b82bc11c04e), (94,0xee06f034018008e030814409c040), (97,0x3b81800b703f810007e01f), (110,0x6220e003c41dc0d006482dc1600af0540238108070), (134,0x7703901a00cf06482e815e0ac055828811c084), (145,0x33c1800b704881840a2040), (147,0x3f81c00cf064830016e09102f010007c020), (150,0x23507f03941c00c003881780a004d02000f8076020), (160,0x1dc0b705802bc15408e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x435009dc0f44027705c5009dc0e0402770743009dc10ec0277040f009dc05a40277011703b44049e0872012783008049e0832012782a28049e0bca012782308049e0c3a012782368049e08e60127823c8049e08f6012782a18049e08fa012782408049e090a012782438049e0916012783018049e0c0e0127804c8049e0c1e0127823a8049e08de012783178049e08ba0127833b8049e0b0a012782a08049e08aa0127831e8049e07da0127802d8049e0ea20127839f8049e0ce6012783728049e08d6012782348049e08ca012782318049e08be012782f48049e0ae6012783358049e09220127831b8049e094a012782548049e095a012782588049e0ac20127823b8049e0df60127837e8049e024e013b82a7804ee0846013b820d804ee0aaa013b8336804ee08e2013b80b3804ee0092013b8083804ee0dfe013b83a1804ee0e02013b8062804ee0e0604b28093c016c024f00990093c1064024f05450093c1794024f04610093c11e4024f060f0093c11d4024f046f0093c1614024f05410093c1154024f062f0093c1174024f063d0093c1cfc024f07510093c1bf4024f06730093c1b94024f046b0093c11a4024f04650093c118c024f045f0093c1bec024f04390093c1804024f061d0093c11b4024f04730093c11ec024f05430093c11f4024f04810093c1214024f04870093c122c024f06030093c181c024f06770093c0fb4024f071f0093c19ac024f04910093c10a4024f05e90093c15cc024f055b0093c129c024f04a10093c1bb4024f00b70093c125c024f03e30093c0b24024f049b0093c1274024f07430093c110c024f04a30093c0424024f05b7037c4026600b6009981ed802660ea20099838f80266083200998339802660a8a009982f28026608c20099830e8026608da009982398026608f20099823d802660a860099823e80266090200998306802660c1e0099823a8026608de00998214802660906009981b0802660132012781e78049e0c36012781638049e0e72012780918049e0a8e012783558049e082e012782a78049e0836012781bd8049e0282012782d08049e0512012782ac8049e05520127827e808fa024702c70091c0f6c024700b70091c153c0247041b0091c0dec024701410091c1684024702890091c1564024702490091c09ac0ae100b78209802de0c8200b78362802de083606a6804cc1d440133005b004cc106401330545004cc179401330461004cc18740133046d004cc11cc01330479004cc11ec01330543004cc11f401330481004cc183401330483004cc0d840133073f004cc0f540133071f004cc183c01330673004cc1b940133046b004cc11a401330465004cc118c0133045f004cc12140133066b004cc124401330495004cc10e401330601004cc121c01330475004cc11bc0133062f004cc11dc01330429004cc17a401330573004cc156c013304a7004cc117401330099005bc1d54016f043b005bc1abc016f06e9005bc02dc024704430091c030c024701230093c049c02770435009dc04ec028f052300a3c1494028f054700a3c1aac028f055500a3c153c028f047100a3c106c028f06a300a3c152c028f076900a3c07ec028f01f300a3c07c4028f01dd00a3c077c028f067b00a3c070c0c09013b820c804ee0a8a013b82f2804ee08c2013b830e804ee08da013b8239804ee08f2013b823d804ee0a86013b823e804ee0902013b8306804ee0906013b804c804ee0852013b8307804ee08ea013b8237804ee0ce6013b838f804ee0e7e013b81ea804ee0ea2013b83aa804ee0dca013b8235804ee08d2013b8232804ee08c6013b822f804ee0c5e013b822e804ee0876013b8357804ee0872013b8300804ee090a013b8243804ee0dd2013b802d804ee016e013b81b0804ee0886013b8061804ee024e013b814c804ee0282013b8187804ee0c16013b8324804ee0276014781f58051e028e015b820d8056e0a9e015b82098056e0486015b83af8056e043a015b81aa8056e0cde015b81788056e0a06015b8286817ba028f030f00a3c0f14028f067300a3c1514028f064100a3c108c028f041500a3c105c028f055500a3c19fc028f014700adc0f6402b7075f00adc087402b7035500adc08bc02b7028100adc140c02b7050b02f74051e07d6014781eb8051e061e014783998051e0602014782df8051e0a2e014782fd8051e0a3a014783588051e05ee014781a68051e042e026c809dc1c7c0277005b009dc1d4402770419009dc1514027705e5009dc11840277061d009dc11b402770473009dc11e40277047b009dc150c0277047d009dc12040277060d009dc120c02770361009dc026402770299009dc05040277030f009dc10a40277013b00a3c0994028f026300a3c15c4028f055900a3c0b54028f02ff00a3c0c0c028f051f02d6404ee0872013b8300804ee0832013b82a2804ee0bca013b8230804ee0c3a013b8236804ee08e6013b823c804ee08f6013b82a1804ee08fa013b8240804ee090a013b8243804ee0c1e013b8339804ee0dca013b8235804ee08d2013b8232804ee08c6013b822f804ee0852013b823a804ee08de013b8306804ee0e3e013b839f804ee07aa013b83a8804ee0132013b83aa804ee0876013b8241804ee0c5e013b822e804ee0d5e013b8374804ee00b6013b805b804ee06c2013b8221804ee0186013b8093804ee086a013b8091804ee0532013b80a0804ee028e013b82a7804ee0836013b8351804ee0ed2013b80dd804ee02d6013b80bd804ee0846013b82aa804ee086e013b8187804ee0c0e013b8335804ee0922013b82f4804ee0ae6013b82ad804ee094e013b8216804ee0e66013b82d3804ee031a013b8180804ee0b7e013b80da804ee07ca013b828b804ee032a013b80c7804ee0912013b82e4804ee0276015b824b8056e0d26049280a3c0c3c028f029900a3c0d84028f041300a3c1904028f024300a3c106c028f026500a3c098c028f027300a3c15c4028f055900a3c19bc028f02d500a3c15a4028f02ff00a3c147c0b59) (ReplayFast.packedGroup 3 0x13b808e804ee022a013b8247804ee08fe013b82e2804ee0b26013b8346808aa01bb071f006ec016c01bb0751006ec106401bb0545006ec179401bb0461006ec11e401bb060f006ec11d401bb046f006ec161401bb0541006ec17dc01bb0127006ec114c01bb0299006ec050401bb0439006ec180401bb061d006ec11b401bb0473006ec11ec01bb0543006ec11f401bb0481006ec121401bb0487006ec122c01bb0603006ec181c01bb0099006ec18bc01bb045d006ec19dc01bb0455006ec18f401bb073f006ec0f5401bb0673006ec1b9401bb046b006ec11a401bb0465006ec118c01bb045f006ec10a401bb0413006ec190401bb00b7006ec090c01bb00dd009dc0f8c0277020b009dc09d40277))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x67300b2c10e402cb060100b2c151402cb05e500b2c118402cb061d00b2c11b402cb047300b2c11e402cb047b00b2c150c02cb047d00b2c120402cb048500b2c121c02cb042900b2c0f4402cb05c500b2c10ec02cb06a300b2c1af402cb06bb03024056e0492015b81238056e0ae2015b813581562028f059300a3c08ac028f04f500a3c08340ab1) (ReplayFast.packedGroup 0 0xb2c026402cb044300b2c066c02cb03ed00b2c106402cb))))
def a2 : List (Nat × Nat) := [(76,0x6002dc09c040), (91,0x34a0f1077039017c0b4057828811c084), (110,0xd283b81c80d006002dc13c040), (145,0x3c41dc0e406882dc1680af051027c11c084), (147,0x3b81c80c005b8278080011), (157,0x4c024c06802d01600af051024411c084038814409e010), (163,0x3401920b005782ac1440a00488238108010), (173,0x39016e0af055829c144084), (178,0x1fc0c005b8284122071028010007c00e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47b0061c150c0187047d0061c1204018704850061c121c0187048b0061c180c018706070061c0264018706770061c1614018705410061c11540187063d0061c1cfc018706730061c1b940187046b0061c11a4018704650061c118c0187045f0061c1bec018706fd0061c19b40187004903a1400ae0872002b8300800ae0832002b82a2800ae0bca002b8230800ae0c3a002b8236800ae08e6002b823c800ae08f6002b82a1800ae08fa002b8240800ae090a002b8243800ae0916002b8301800ae0c0e002b804c800ae0c1e002b823a800ae08de002b8317800ae08ba002b833b800ae0b0a002b82a0800ae08aa002b831e800ae00b6002b83a8800ae0e3e002b8339800ae0dca002b8235800ae08d2002b8232800ae08c6002b822f800ae0852002b82cd800ae088a002b8227800ae0896002b82fb800ae08ee002b80158030e07de00c3806e8030e0a8e00c383558030e02d600c3820b8030e0aaa00c382a78030e08a600c382388030e083600c3814c8030e063600c3818c8030e062a00c383258030e06ee00c3821d8030e086a00c3821b8030e0d5e00c380938030e088600c38061804b2024f03ed0093c0f6c024f040d0093c0b24024f073b0093c091c024f02ab0093c111c024f03a90093c1994024f00d30093c1024024f048d0093c00f4024f014f0093c0394024f01010093c0534029500dd80158037607de00dd821c803760c0200dd820c803760a8a00dd82f28037608c200dd830e8037608da00dd82398037608f200dd823d803760a8600dd823e80376090200dd824280376090e00dd8245803760c0600dd830380376013200dd83078037608ea00dd8237803760c5e00dd822e803760cee00dd82c2803760a8200dd822a803760c7a00dd802d8037607b600dd83a8803760e7e00dd838f803760ce600dd83728037608d600dd82348037608ca00dd82318037608be00dd833580376092200dd82fb8037608ee00dd8214803760bd200dd82b9803760ab600dd825380376024e00dd822980376053200dd818d80376063200dd818a80376028200dd821d80376086a00dd821b8037602b600dd8357803760e7600dd8144803760e5e00dd822180376058200dd83a18037608e200dd80b480376021200dd8325803760e6e00dd839680376083600dd80cf80376034200dd82a7803760b9200dd824b81bb2005700990015c1064005705450015c1794005704610015c11e40057060f0015c11d40057046f0015c1614005705410015c11540057062f0015c11740057063d0015c016c005703db0015c1d440057073f0015c0f540057071f0015c19cc0057061d0015c11b4005704730015c11ec005705430015c11f4005704810015c12140057066b0015c185c005705f70015c182c005704290015c0374005705250015c151c005706ab0015c15540057054f0015c106c0057016b0015c114c005702990015c05040057013b0015c0f5c0057002b00a3c02e4028f04e900a3c091c028f026d00a3c1cec028f072f00a3c0594041500b982ac802e609ea00b9835a802e6045e00b9828181a72005704190015c1514005704290015c1794005704610015c18740057046d0015c11cc005704790015c11ec005705430015c11f40057060b0015c1204005704850015c19ac005706170015c19cc0057071f0015c016c005700990015c183c005704750015c11bc005705850015c1504005705f70015c114c005706ab0015c153c0057041b0015c1d44005702990015c04ec005704770015c151c005705550015c11c4005704550015c18bc0057045d0015c18f4005703db0015c1b940057046b0015c11a4005704650015c118c0057045f0015c1244005704950015c10e4005706010015c121c005701470015c00ac0173073b005cc1cbc02c9002b82a2800ae0532002b80a3800ae07a2002b82a3800ae082a002b8245800ae0c06002b8303800ae08ba002b833b800ae0c7a002b822d800ae0bf2002b82cd800ae088a002b8227800ae0896002b82f4800ae0ae6002b82ad800ae094e002b81e9800ae048e002b82ac800ae088e002b827a800ae045e002b8350800ae077a002b822b800ae005600b980bd802e60e8600b9805c8010202f7048b00bdc180c02f7060700bdc19dc02f7063d00bdc0fb402f7004500bdc042402f7000100bdc035c02f7067b00bdc06440d2d016b823c805ae0c1e016b823a805ae08de016b820c805ae0a8a016b82f2805ae08c2016b8355805ae0a9e016b820d805ae0c3a016b8236805ae08ee016b82a3805ae0aaa016b8238805ae0872016b8300805ae08e6016b823d805ae0a86016b823e805ae0902016b8242805ae090e016b8245805ae0c06016b8303805ae0132016b8317805ae08ba016b833b805ae0b0a016b82a0805ae08aa016b831e805ae07da016b802d805ae0ea2016b839f805ae0ce6016b8372805ae08d6016b8234805ae08ca016b8231805ae08be016b82f4805ae0ae6016b8335805ae0922016b831b805ae094a016b8254805ae095a016b8258805ae0ac2016b837d805ae0dfa016b8336805ae02ce016b8024805ae020e016b837f805ae0e86016b8380805ae018a016b8381812ca01bb0099006ec106401bb0545006ec179401bb0461006ec11e401bb060f006ec11d401bb046f006ec161401bb0541006ec115401bb062f006ec117401bb063d006ec016c01bb03db006ec1d4401bb071f006ec19cc01bb061d006ec11b401bb0473006ec11ec01bb0543006ec11f401bb0481006ec121401bb066b006ec185c01bb0429006ec166c01bb0445006ec112401bb0451006ec10e401bb0601006ec121c01bb05f7006ec182c01bb0477006ec049c01bb0453006ec0a6401bb0141006ec0f5c01bb00dd00b5c153c02d7042300b5c106c02d7055500b5c11c402d7013b00b5c056c02d7073b00b5c1cbc02d7044300b5c066c02d7016500b5c164c02d7022b00b5c051c02d703c100b5c13d402d7068d00b5c10d402d7044d00b5c10dc02d7072d00b5c00ec02d700e900b5c0414001d) (ReplayFast.packedGroup 4 0x5700990015c016c005703db0015c1d440057071f0015c1064005706730015c10e4005706010015c1514005705e50015c11840057061d0015c11b4005704730015c11e40057047b0015c150c0057047d0015c1204005704850015c121c0057048b0015c180c005706070015c19ac005706170015c183c005704750015c11bc005705850015c1504005705f70015c11540057060b0015c18bc005704770015c10a40057045d0015c18f4005706770015c00ac018704050061c1694018702930061c0d7c0187035b0061c151c018706ab0061c110c018704150061c105c018705550061c153c018704710061c106c018700c50061c0da4018703670061c0d94018700c300a3c114c028f013b00a3c0594028f074f00a3c164c028f022b00a3c1a34028f043700a3c1a7c028f010900a3c07e4028f075700a3c0804028f01fd00a3c10fc028f044100a3c0e2c028f012700a3c04b4028f029100a3c0f5c028f04f50136404b6054a012d815580e5a024f02a70093c0a8c072d00dd810780376041a00dd82f780376042605588061c1d440187005b0061c00ac0187035f0061c110c018704190061c1514018705e50061c1184018704790061c183c018704750061c11bc0187062f0061c11740187061d0061c11b4018704770061c1694018705470061c1554018704710061c0314018706ab0061c153c0187041b0061c10e4018706010061c11cc0187))
def a3 : List (Nat × Nat) := [(21,0x6002dc13c040), (92,0x3401900b005582a01440910470218108010), (110,0x3241680a20488234112084), (147,0x8003e41e80e805f82dc166078), (150,0x8003e41e80e805b82cc14e078)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4190030c151400c305e50030c118400c306ed0030c1c4c0d21005b820c8016e0a8a005b82f28016e08c2005b823c8016e0c1e005b823a8016e08de005b82c28016e0a82005b82fb8016e08a6005b802d801860dea0061820e801860a9e006182a8801860dca006182358018608d2006182328018608c60061822f80186087a00618217801860786006180158018608620061822a8018600c2009982158026600a60099833680266011200808030c106400c305450030c179400c304610030c11e400c3060f0030c11d400c3046f0030c161400c305410030c17dc00c304530030c016c00c306f50030c107400c3054f0030c154400c306e50030c11ac00c304690030c119400c304630030c117c00c304110030c10f400c3042f0030c0f0c00c3061d0030c11b400c304730030c11ec00c305430030c11f400c304810030c121400c3066b0030c124400c304550030c17a400c305730030c156c00c304a70030c16bc00c307130030c10b400c304970030c1b6c00c306d30030c022400c306890030c005c0041005b82fa8016e07da005b823c8016e0c1e005b823a8016e08de005b820c8016e0a8a005b82f28016e08c2005b820e8016e0a9e005b83558016e087a005b830e8016e08da005b82398016e08f6005b82a18016e08fa005b82408016e090a005b83358016e0c2e005b83058016e0852005b81f78016e0266005b80988016e0256005b83738016e091e005b821a8016e08fe005b82ac8016e09da005b82788016e060a005b81718016e05ca005b82fd8016e0ae2005b81f88016e0726005b819080c7a005704190015c17a4005705730015c1514005705e50015c11840057061d0015c11b4005704730015c11e40057047b0015c150c0057047d0015c1204005704850015c19ac005704910015c18dc005704a50015c12a40057055d0015c1254005706170015c10e4005706010015c121c0057060f0015c11d40057046f0015c1614005705410015c17dc005704550015c182c005704290015c19cc005706e50015c11ac005704690015c1194005704630015c117c0057071f0015c1cfc005707510015c016c005703db0015c02640057002b0030c0b1c00c3009d0030c101400c305a50030c0a4c00c3035f0030c0d6c00c305470030c1aac00c304430030c105c00c305550030c153c00c3063b0030c106c00c303690030c0d9c00c303650030c048c00c304530030c19c400c3074b0030c04ec00c3074f0030c164c00c3022b0030c187c00c3042d0030c1a3400c300dd0030c10ec00c306a30030c169c00c304370030c10d400c3018d0030c194400c301d30030c06ec00c307690030c0184029b014700a6c0a44029b03d700a6c13d404d9014781e78051e054a014781548051e05560147839081a02024703ed0091c19cc0247059b0091c1114024705e90091c15cc0247055b0091c129c024705450091c174c024701470091c04840247066d0091c041c01ad009d802d802760056009d81638027607b6009d83a8802760e3e009d820c802760a8a009d82f28027608c2009d823c802760c1e009d823a8027608de009d82c2802760a82009d82fb802760852009d804e8048e08a60123814c8048e0ce2012380a08048e0b42012381448048e0186012382ac8048e0a8e0123827e8048e082e012381548158a013b005b004ec00ac013b02c7004ec0264013b03ed004ec1d44013b073f004ec1c7c013b0419004ec1514013b05e5004ec1184013b0479004ec183c013b0673004ec1b94013b046b004ec11a4013b0465004ec118c013b045f004ec1874013b046d004ec11cc013b047b004ec150c013b047d004ec1204013b0485004ec19ac013b0491004ec1254013b0617004ec10e4013b0601004ec121c013b0475004ec11bc013b0585004ec1504013b0455004ec10a4013b059b004ec1114013b05e9004ec15cc013b055b004ec129c013b05d3004ec051c013b009d0091c151c024706ab0091c105c0247054f0091c106c024701210091c19b4024701070091c048c029b037900a6c052c029b044300a6c18ec029b019b006bc1ab401af00fd006bc1a5c01af05d7006bc035c0cf5014b81e78052e081a014b83198052e074a014b830c8052e055a023e8091c1cfc024704190091c1514024705e50091c1184024704790091c183c024706730091c1b940247046b0091c11a4024704650091c118c0247045f0091c11d40247046f0091c1614024705410091c1154024700990091c0274024706ab0091c153c0247041b0091c0484024704290091c18740247046d0091c11cc0247047b0091c150c0247047d0091c1204024704850091c19ac024706170091c1c7c0247002b0091c016c024702c70091c051c0247059b0091c1114024705d30091c19b4024705470091c105c024703cf0091c0f6c024704390091c1804024704870091c0504024705a10091c0a24024705590091c0aa4024704fd0091c1b2c0247023f0091c10ec024703f90091c18cc024704430091c1a8c0247019b035c402760832009d82a2802760852009d82f28027608c2009d830e8027608da009d82398027608f2009d823d802760a86009d823e802760902009d8242802760cd6009d830b802760ce6009d8307802760dca009d82358027608d2009d82328027608c6009d822f802760e3e009d80158027600b6009d816380276028e009d82cd80276088a009d804c8027608ea009d8237802760b0a009d82a08027608aa009d82e98027607da009d83a8802760e7e009d8248802760872009d830080276090e009d82f4802760ae6009d82ad80276094e009d809180276016e009d82a7802760836009d809080276013a014b80618052e052a014b81bc8052e085a014b80628052e0886014b831d8052e0336014b83368052e020e014b80db8052e0df2014b824b8052e0926014b833e8052e030e014b80da8052e0d46014b82ec8052e0c3e074480a3c0f44028f076300a3c1d6c028f061f0247403160c6606f08061c0f6c018701410061c056c0511) (ReplayFast.packedGroup 4 0x4cc0f1401330419004cc17a401330573004cc156c013304a7004cc10bc01330545004cc179401330461004cc18740133046d004cc11cc01330479004cc11ec01330543004cc11f401330481004cc12140133066b004cc124401330061004cc125c0133065d004cc183c01330551004cc1b940133046b004cc11a401330465004cc118c0133045f004cc185401330429004cc166c01330445004cc112401330475004cc11bc01330585004cc150401330455004cc1144013305af004cc08440133042d004cc08a40133058b004cc0244013306db004cc062c013303c1004cc086c0133044d004cc023c01330459004cc01ac013304cb003d4016e0832005b82f48016e0ae6005b82ad8016e094e005b821e8016e085e005b82a28016e0bca005b82308016e0c3a005b82368016e08e6005b823c8016e08f6005b82a18016e08fa005b82408016e090a005b83358016e0922005b820e8016e0a9e005b80308016e092e005b832e8016e0c1e005b82a88016e0dca005b82358016e08d2005b82328016e08c6005b822f8016e0056005b82188016e08ea005b82378016e0c5e005b822e8016e018e005b81e18016e0872005b83008016e090e005b82c28016e0a82005b82fb8016e08aa005b82298016e0b02005b837a8016e0df6005b802d8026608860099836e802660e82042a8030c154400c304790030c183c00c304750030c11bc00c3))
def a4 : List (Nat × Nat) := [(21,0x30016e040), (45,0x7803b81800ae04f024011e040), (48,0x1320694180040), (76,0xd2834019a0c906002c015c0a905002440fa07102000f804200e), (97,0xee07202f816e0b0057828811c084), (98,0x8003fc1dc0e405f02dc14409f), (107,0x3a11c5cd8e5540a7039419c06e02f014009e00e), (163,0x2000f907402f816e0b3053828013e08e), (165,0x8003fc1dc0be05b82cc13e08e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14f80f98053e03e2014f80e38053e038a014f83028053e03b605c8801cc0f740073043d001cc106400730545001cc179400730461001cc18740073046d001cc11cc00730479001cc11ec00730543001cc11f400730481001cc183400730483001cc17a400730573001cc156c007304a7001cc183c00730475001cc11bc00730585001cc150400730455001cc10e400730601001cc121400730487001cc122c00730603001cc181c0073062f001cc117400730677001cc19ac00730491001cc10740073054f001cc018400730497001cc1974007303c3001cc1be400730119001cc10d40073060b001cc04540073047f001cc185c00730551001cc1b940073046b001cc11a400730465001cc118c0073045f001cc1abc0073048f001cc0f440073045b001cc17e40073002b001cc10c4007300c7001cc18dc007304a5001cc12a4007304ad001cc157c0073055d001cc17c400730611001cc103c007303b3001cc0ebc007304ab001cc12bc0073003900a7c10ac029f005300a7c02d4029f017900a7c0acc029f01b300a7c0194029f018500a7c12f4029f05c900a7c115c029f01bf00a7c0c94029f023500a7c0f1c015d0039820c800e60bd2003982b9800e60a8a003982f2800e608c20039830e800e608da00398239800e608f20039823d800e60a860039823e800e6090200398242800e60cd600398248800e60c6e00398252800e6095200398256800e60abe0039830b800e60c1e0039820e800e60a9e003982a8800e60dca00398235800e608d200398232800e608c60039822f800e608ea00398237800e60c5e0039822e800e60d5e00398247800e60c160039821e800e60c1a00398241800e60ab600398253800e60b0a003982a0800e608aa0039821c800e60c0200398243800e6091600398301800e60c0e0039833b800e600c20039824b800e60cba003981e1800e60df20039808a800e608fe003981e8800e602320039821a800e60be200398308800e6075e00398257800e60aba003981d9800e6095600398207800e607ba003981f7800e608b6003982fc800e60c2a00398355800e6082600398208800e6005600398218800e6018e00398214800e60b3600398222800e6089200398228800e60942003982d7800e6049e0039812b800e6085a003980c5800e60366003982da800e602ee00398293800e60b92003981ac800e600da003980a7800e6077e0039827d800e60bae00398179800e6005e00398193800e606560039801f800e6091a0039801c81162029f052700a7c0f0c029f05e900a7c1514029f055900a7c1134029f04f100a7c03b4029f02d900a7c0cdc029f00fb00a7c05fc029f03f300a7c0c94029f040700a7c0764029f045700a7c154c029f04bf00a7c00fc029f05c100a7c12d4029f01e9003d40536087a014d820c805360a8a014d82f28053608c2014d830e8053608da014d82398053608f2014d823d805360a86014d823e805360902014d8306805360852014d832a805360906014d82f4805360ae6014d82ad80536094e014d83078053608ea014d8237805360b0a014d82a08053608aa014d821c805360c02014d824280536090e014d8245805360c06014d8303805360cee014d8335805360922014d820e805360a9e014d803080536092e014d8217805360cba014d81e1805360056014d821880536018e014d8091805360216014d837c805360232014d821a805360c16014d808a8053608fe014d830b805360aa2014d83728053608d6014d82348053608ca014d82318053608be014d833c805360d5e014d82478053607de014d81e880536078a014d8355805360826014d804c80536029a014f81218053e0e2a014f810e8053e0bde014f834d8053e0b1a014f81e68053e0656014f813e8053e0ab2014f827b808f2029b043500a6c0f14029b041900a6c1514029b05e500a6c1184029b047900a6c183c029b055100a6c1b94029b046b00a6c11a4029b046500a6c118c029b045f00a6c116c029b05f900a6c104c029b042900a6c1c14029b021100a6c115c029b058b00a6c0c94029b055900a6c13b4029b04f100a6c1b8c029b0259016c4048e0832012382f48048e0ae6012382ad8048e094e0123821e8048e085e012382a28048e0bca012382308048e0c3a012382368048e08e60123823c8048e08f6012382a18048e08fa012382408048e090a012383358048e09220123820e8048e0a9e012380308048e092e0123832e8048e0c1e0123823a8048e08de012382c28048e0a820123822a8048e0c720123804e8048e08ce012382d78048e08560123804a819d2013b065d004ec02440db50099820c802660bd2009982b9802660ab60099825380266087a00998217802660a8a009982f28026608c20099830e8026608da009982398026608f20099823d802660a860099823e80266090200998242802660cd60099824880266083a009982a78026600c20099824b802660cba009982a88026600560099821880266018e0099831b80266094a0099825480266095a009982af802660aba0099821c802660c020099824380266091600998301802660c0e0099830b802660c1e0099823a8026608de009982c2802660a820099822a802660c16009982148026607de0099808e80266022a0099808c80266091e0099823f80266086a009982e2802660be20099830880266081e009981d980266075e0099825580266095e0099804e802660b5e0099804c8048e085a0123833c8048e012206da804ec1064013b05e9004ec15cc013b055b004ec129c013b043d004ec10bc013b0545004ec1794013b0461004ec1874013b046d004ec11cc013b0479004ec11ec013b0543004ec11f4013b0481004ec1214013b066b004ec1244013b041d004ec153c013b0061004ec125c013b065d004ec183c013b0475004ec11bc013b06ab004ec1544013b0413004ec1614013b0541004ec1154013b0429004ec10ac013b0243004ec0254013b0675004ec05e4013b021d004ec06e4013b01b3004ec100c0d35) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x607001cc19ac00730617001cc124400730585001cc150400730455001cc18340073060b001cc10a4007305e9001cc15cc0073055b001cc129c0073041d001cc10f40073054f001cc1544007306e5001cc11ac00730469001cc119400730463001cc117c00730061001cc125c0073065d001cc016c00730655001cc120c00730677001cc048c007301cd001cc022c0073008d001cc023c007300b3001cc042c00730181001cc06e4007301f7001cc19e4007306f9001cc0f44007306af001cc0fbc00730115001cc04640073048f001cc11fc00730435001cc053400730221001cc088c0073003900b2c110c02cb014f00b2c103c02cb020100b2c07f402cb043f00b2c110402cb032300b2c0ca40661) (ReplayFast.packedGroup 2 0x73002b001cc10c400730419001cc1514007305e5001cc118400730479001cc183c00730475001cc11bc0073062f001cc11740073042f001cc031c007303c3001cc10e400730601001cc18740073046d001cc11cc0073047b001cc150c0073047d001cc120400730485001cc121c0073048b001cc180c0073))))
def a5 : List (Nat × Nat) := [(28,0x3c01dc0c0057027811e040), (76,0x3fc1e00c005802b8122051027810003e00e), (78,0xe847192aa04b815c07101f00bc05a00e), (145,0x4b81e00c0057010007c00e), (167,0x1d08e326c70bf03f810007f037017807c037)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14d820b80536082a014d8063805360786014d8214805360b36014d82228053608aa014d8227805360896014d82248053608a2014d830e8053608da014d82398053608f6014d82a18053608fa014d8240805360c1a014d831c80536029a01818215806060cfe01818029806060cda01818013806060112018180428060607ae018180bd8060609d20181827880606089a018182ea8060600d6018180be8060608ce0181832d8060605da0181817580a1202fb04f100bec13ac02fb03e700bec0ed402fb040d00bec00ac02fb041900bec151402fb013300bec174402fb02df00bec0cfc02fb033b00bec0e6c02fb032100bec16f40755017b81f6805ee0ab2017b8223805ee0ada017b8002805ee005e017b81f28000202d701a700b5c06a402d7041900b5c151402d705e500b5c118402d7047900b5c183c02d7064100b5c108c02d7002b00b5c10c402d7057900b5c10cc02d7056b00b5c1b9402d7046b00b5c11a402d7046500b5c118c02d7045f00b5c11d402d7046f00b5c18bc02d7045d00b5c161402d7054100b5c17dc02d7045300b5c1bec02d7009700b5c031c02d7043900b5c180402d7061d00b5c11b402d7047300b5c11ec02d7054300b5c11f402d7048100b5c121402d7048700b5c115402d7043b00b5c1ba402d7074300b5c05a402d7004900b5c022c02d7015d00b5c007c02d7072500b5c130c0d11014d81a18053607ce014d82fa8053607da014d820c805360a8a014d82f28053608c2014d823c805360c1e014d8320805360846014d8015805360862014d82bc805360866014d82b5805360dca014d82358053608d2014d82328053608c6014d822f8053608ea014d8237805360b0a014d82a0805360bee014d8229805360df6014d821780536012e014d820b80536082a014d81e1805360852014d82cd80536088a014d822a80536089e014d8225805360c3a014d82368053608e6014d823d805360a86014d823e805360902014d830680536076a014d80a6805ae0712016b8013805ae02d6017b8278805ee0266017b82ea805ee05d6065a80b5c0fb402d7055900b5c111c02d7056d00b5c00bc02d7005700b5c0f9402d702d100b5c000402d7057f00b5c0ef402d7059900b5c16e402d704270120404ce09d60133827881b3a00b70419002dc151400b705e5002dc118400b70479002dc183c00b70039002dc190400b70423002dc00ac00b70431002dc15e400b70433002dc15ac00b706e5002dc11ac00b70469002dc119400b70463002dc117c00b70475002dc11bc00b7062f002dc117400b70585002dc150400b705f7002dc114c00b706fb002dc10bc00b70097002dc0f0c00b70581002dc105400b700c7002dc115400b70429002dc166c00b70445002dc016c0267013300b5c02cc02d7016500b5c022402d7066d00b5c008402d7069100b5c0a6c02d7042d00b5c1bdc02d700170344404ce06e2013381bd804ce06ea013382fa804ce07da0133820c804ce0a8a013382f2804ce08c20133830e804ce08da01338239804ce08f20133823d804ce0a860133823e804ce090201338242804ce0cd60133830b804ce0c1a01338305804ce085201338099805ae0262016b8095805ae091e016b821a805ae08fe016b80b5805ee0ab2017b8275805ee09e2017b82ea805ee05b2017b8171805ee064205fa8009c1bec002700970009c0f0c002705810009c122c002706030009c004c02f706d900bdc1b7c0d11016b820c805ae0a8a016b82f2805ae08c2016b830e805ae08da016b8239805ae08f2016b823d805ae0a86016b823e805ae0c16016b8095805ae08fe016b8098805ae086a016b8279805ae09f6016b8373805ae059a02f4802dc106400b70545002dc179400b70461002dc11e400b7060f002dc00e400b70641002dc108c00b7002b002dc10c400b70579002dc10cc00b7056b002dc1b9400b7046b002dc11a400b70465002dc118c00b7045f002dc11d400b7046f002dc18bc00b7045d002dc161400b70541002dc17dc00b70453002dc1bec00b7042f002dc025c00b703c3002dc160400b70415002dc031c00b7061d002dc11b400b70473002dc11ec00b70543002dc11f400b70481002dc121400b7066b002dc185c00b70439002dc180400b70487002dc115400b70429002dc166c00b70445002dc016c02d700b300b5c1d0c02d7016500b5c022402d7066d00b5c007c02d7002100b5c1a4402d7000900b5c1ba402d7043500b5c123c02d7030900b5c0ed4029900098004805ae000e016b8344805ae002205d680a6c0d0c029b014d01c440596018e016582e78059601020165802b805960152016582eb80596096e004280a6c1064029b054500a6c1794029b046100a6c11e4029b060f00a6c11d4029b046f00a6c1614029b054100a6c17dc029b045300a6c1154029b001f00a6c0084029b03bd00a6c053402cb035500b2c10b402cb06f700b2c005c0d11014d81f3805360832014d82a2805360bca014d82308053608f2014d83078053608ea014d8237805360c72014d821480536086e014d8316805360036014d83678053608ce014d8168816e2016700490059c022c0167001f0059c176c0041005b82fa8016e07da005b820c8016e0a8a005b82f28016e08c2005b830e8016e08da005b82398016e08f2005b823d8016e0a86005b823e8016e0902005b82428016e0cd6005b830b8016e0c16005b82148016e07de005b80998016e0262005b80958016e091e005b821a8016e08fe005b81da8016e00b600b381c4802ce0d3200b382dd802ce0dce00b38172802ce0ab200b3827880c1200b70419002dc151400b705e5002dc118400b7061d002dc11b400b70473002dc11e400b7047b002dc150c00b7047d002dc182c00b7012b002dc11fc00b70131002dc10d400b70481002dc121400b7066b002dc185c00b70133002dc123c00b703ef002dc17d400b703ed002dc183400b70429002dc0d3c00b7034d002dc193c00b706e7002dc0b4400b70559002dc175400b704eb002dc0bac0ba1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4790065c183c019704750065c11bc019705850065c1504019704550065c11440197061d0065c11b4019704730065c11ec019705430065c11f4019704810065c1834019704370065c032c01bf0187006fc0efc01bf056d006fc175c01bf03e5006fc001c01bd018782ac8061e089a018782788061e002a018782ea8061e07d200f280c0c007c03030009001040536061a014d82fa8053607da014d820c805360a8a014d82f28053608c2014d823c805360c1e014d8320805360846014d8015805360862014d82bc805360866014d82b5805360dca014d82358053608d2014d82328053608c6014d822f8053608ea014d8237805360b0a014d82a0805360bee014d8229805360df6014d821780536012e) (ReplayFast.packedGroup 2 0xc3c0fb4030f055900c3c111c030f056d00c3c00bc030f005700c3c001c030f03e500004037e0bea00df81f68037e09e200df82778037e0baa00df81718037e05ca00df82fd8037e0ae200df81c98037e067a03368065c10d40197030d0065c0fb4019704290065c166c019704450065c1124019704190065c1514019705e50065c11840197))))
def a6 : List (Nat × Nat) := [(4,0xb4c554024804401a009), (9,0xd8e5a612608181dc0de057027812008f03881b807c02f016807c02200b), (45,0x1fe0ee06002b813c09004781c40dc040), (89,0x2aa047c15c090037014007c030017808002200e), (101,0x14c0a403c41dc0e106f033c1980c8060023c0d80680328140080011), (111,0x24e07f83c41dc0e4070833c19a0a9051023c10e066), (153,0x7403401880c0047821c090040), (166,0x7f83c41dc0e4070833c1920c005802b812008f038814008001f), (178,0x1550a5612e08f02b813c06e01b80cc06002f010007c02200e), (181,0x1e20e00600278120071037810005e00e), (189,0x81820c0ee06f034019e0a2043021006e029013007c02200e), (190,0x1fe0f107703901c20de06803241880c005d823c10e040), (192,0xb4c55408802400a0049018008002200e), (195,0x81820c0ee06f034019e0a20430210092037017807c02200e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8100a6c022c029b01f700a6c07cc029b01f100a6c071c029b00ad00a6c1814029b04db001f40386083200e1832080386084600e1801580386086200e182bc80386086600e182b580386085200e182a2803860bca00e18230803860c3a00e182368038608e600e1823c8038608f600e182a18038608fa00e1824080386090a00e18335803860c2e00e18306803860caa00e1824180386023a00e18247803860b8a00e1808c80386086a00e1830580386022a00e1823f8038607de00e181e28038601c2014d80a6806260ab201898279806260b1601898107806260c4e01898195817ba029b011d00a6c123c029b05c500a6c0454029b047f00a6c0464029b03ef00a6c0f14029b04eb00a6c1b5c029b058d00a6c17bc029b0325031440386083200e182a2803860bca00e18230803860c3a00e182368038608e600e1823c8038608f600e182a18038608fa00e18240803860c1a00e18214803860caa00e1824180386023200e1821a803860c1600e1808a8038608fe00e18242803860cd600e1830b80386023a00e1824780386035a00e180d88038607de00e1822180386085e00e18388803860c8200e1821180386005600e18218803860af200e18219803860ad600e181e1803860bd200e182b980386092200e1831b80386094a00e18254803860aba00e182cd80386088a00e18224803860c1e00e1823a8038608de00e182c2803860a8200e1822a8038608a200e181dc8038606de00e18255803860d3600e180de8038609e600e1810e8038603e200e1822680386085a00e180fb8038600d600828065c10e4019706010065c1064019705450065c1794019704610065c18740197046d0065c11cc019704790065c11ec019705430065c11f4019704810065c1214019704870065c122c019706030065c181c0197060f0065c11d40197046f0065c18bc0197045d0065c1834019704830065c19dc0197042f0065c1c44019706410065c108c0197002b0065c10c4019705790065c10cc0197056b0065c1054019705e90065c15cc0197066b0065c1244019706370065c1294019704a90065c12b40197055f0065c10a40197059b0065c1114019705850065c1504019704550065c113c0197044b0065c1124019704510065c1c1c019700970065c0fec019705c50065c0c6c019703b50065c17c40197005b0065c0ccc019703350065c10d4019703f70065c18fc019706250065c1cb4019704370065c12bc0197010f0065c0624019700a30065c0f74015703c50055c02a4015705590055c111c0157058b0055c00bc015700570055c0ef40d0900a981e2802a609d200a982c6802a6089a00a981e0802a601d200f08051c042c014700c70051c0204014700570051c02a40147068702eb4025e0872009783008025e0832009782a28025e0bca009782308025e0c3a009782368025e08e60097823c8025e08f6009782a18025e08fa009782408025e090a009782438025e0916009783018025e0c0e009783078025e08ea009782378025e0c5e0097822e8025e0cee009782178025e0e22009783208025e0846009780158025e0862009782bc8025e0866009782b58025e0dca009782358025e08d2009782328025e08c60097822f8025e018e009782c28025e0a820097822a8025e0852009782cd8025e088a0097821d8025e0d5e0097833c8025e0e86009782c48025e02d2009780848025e035e009780af8025e0aae015c802dc0c6400b703fb002dc171400b703b5002dc17c400b70333002dc184c00b7032102fd4002e0832000b82a28002e0bca000b82308002e08f2000b83078002e0072000b83208002e0846000b80158002e0862000b82bc8002e0866000b82b58002e0dca000b82358002e08d2000b82328002e08c6000b822f8002e082a000b823a8002e08de000b83178002e08ba000b82178002e018e000b81e18002e0872000b83008002e0c3a000b82368002e08e6000b823d8002e0a86000b823e8002e0902000b82428002e090e000b82c28002e0a82000b82fb8002e08aa000b82298002e012e000b837d8002e0016005b82218016e0be6005b80ce8016e0e86005b80458016e03ea005b80598016e0102005b80d68016e015601f08005c0f0c001705810005c0fb40017042f0005c1064001705450005c1794001704610005c11e40017060f0005c11d40017046f0005c1614001705410005c17dc001704530005c025c0017002b0005c10c4001700390005c1904001704230005c15e4001704330005c18bc0017045d0005c18740017046d0005c11cc0017047b0005c150c0017047d0005c1204001704850005c19ac001704910005c12540017060d0005c10a4001705e90005c15cc0017055b0005c129c001705f50005c016c001701a90005c1974001701990005c068c001701a50005c064c001704970005c19ec001704930005c05ac0017030d0005c002c014703e70051c0534014703750051c0dc4014700430051c1564014704eb0051c13c4014701330051c1754014702d90051c196c014702e30051c0c840bf5004382fa8010e07da0043827d8010e09f2004382b68010e05a2004382b88010e073603488005c0c34001705f50005c0fb4001704190005c1514001705e50005c1184001704790005c183c0017002b0005c10c4001705790005c10cc0017056b0005c1b940017046b0005c11a4001704650005c118c0017045f0005c11d40017046f0005c18bc0017045d0005c1614001705410005c17dc001704530005c1bec001704150005c031c001703c30005c10e4001706010005c18740017046d0005c11cc0017047b0005c150c0017047d0005c1204001704850005c121c0017048b0005c180c001704290005c166c001704450005c11540017044f0005c112c0017060d0005c10d4001701810005c03d4001700e10005c0124001700270005c01a4001707430005c032c001701870005c13c4001700df0005c17540017042b0005c0b8c001700530005c002c0087048d0021c0194008704d70021c028c0085) (ReplayFast.packedGroup 4 0x83818d8020e08860083821c8020e0c020083820c8020e0a8a008382f28020e08c20083830e8020e08da008382398020e08f20083823d8020e0a860083823e8020e0902008382428020e090e008382458020e0c06008383038020e0c1a008382148020e0caa008382418020e0cee008382178020e0e22008383208020e0846008380158020e0862008382bc8020e0866008382b58020e082a008380638020e0786008383078020e08ea008382378020e0b0a008382a08020e08aa008383058020e0c72008380488020e01460083834f8020e01fe0083823f8020e01020083839e8020e081e008381008020e03fa0083821f8020e08820083819f8020e06a203888040c020401070083004ac015c012b04bb02eb402460b8a009181e280246012a00918048805360d22014d8233805360422014d838a805360452014d810c817ba01c303c30070c10a401c304190070c151401c306550070c032c01c304430070c10e401c306010070c179401c304610070c187401c3046d0070c11cc01c304790070c11ec01c305430070c11f401c304810070c121401c304870070c122c01c306030070c181c01c3060f0070c11d401c3046f0070c18bc01c3045d0070c183401c304830070c19dc01c3042f0070c1c4401c306410070c108c01c304150070c00ac01c304310070c031c01c301b10070c06b401c300e100a6c0a74029b042b00a6c014c029b))
def a7 : List (Nat × Nat) := [(5,0x77030015c09e048023c0e2040), (33,0x7f83b81d80e4068033c1920bb051023c11606a), (45,0x3fc1e20e106482d0122084), (64,0xaa812e05701b809603e01b80c005e00e), (65,0x1fc0f107703841920c005802b812208f038814008001f), (72,0xc4422c07083401920b4058028812208f04201c406202f), (75,0x1e20e006002b813c071028013c08000e), (81,0x155029e0ae037017806e03301800bc03e00e), (84,0x20a0a603401980b0050024410e06c02e014009e04d), (85,0x82840c14c06803381980b0051028012208403701b00bc05c028013c09a04901b80bc03e00e), (101,0x1fe0f1067030015c09e04881c408000e), (112,0xf106002b813c09104781c40a2040)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e5000ec11ac003b0469000ec1194003b0463000ec117c003b062f000ec1174003b06fb000ec104c003b0039000ec00ac003b0431000ec031c003b05e9000ec15cc003b061d000ec11b4003b0473000ec11ec003b0543000ec11f4003b0481000ec1214003b066b000ec1244003b0637000ec1294003b04a9000ec12b4003b055f000ec1574003b0439000ec1804003b0487000ec122c003b0603000ec181c003b0455000ec182c003b0429000ec0f9c003b001d0094c10ec025306e90094c04a4026b0743009ac11fc026b0169009ac04dc026b0189009ac04d402a306eb00a8c0a8402a3064300a8c095402a3038700a8c193c02a302d100a8c0c1402a302eb0367404d607ce013582fa804d607da01358207804d6075a013581d8804d606e601358257804d609560135809a805460a260151816780546091a015182b68054602a2016182ac8058602c2018d82758063607e602d8809ac0fb4026b05fb009ac1224026b02e3009ac00c4026b013d009ac0704026b0305009ac0f940269018982fa8062608f2018983078062608ea01898237806260832018982a2806260bca01898230806260836018982a7806260d56018982a880626005601898214806260b86018983b38062608420189821280626082e018982b7806260312018d83218063606da018d82dd806360802018d81728063604ce018d81cd80d22031303e700c4c0fb40313042900c4c10640313054500c4c0e0c0313064f00c4c0b440313056d00c4c0c140313055900c4c0bac0265001d81e1800760b02001d82fa8007607de001d81f6800760832001d82a2800760bca001d82308007608f2001d83078007608ea001d8237800760b0a001d82a0800760bee001d8229800760016001d820d800760a9e001d8355800760826001d801c80076085e001d83178007608ba001d8015800760862001d8214800760b36001d82228007608aa001d8227800760896001d81da80076007e001d8049800760cb6001d800e80626000a018980138062602fa018982158062600a6018980bd8062609d6009480bec0f9c02fb03c300bec00ac02fb043100bec10a402fb059b00bec111402fb041900bec151402fb05e500bec118402fb047900bec183c02fb047500bec11bc02fb058500bec150402fb045500bec113c02fb044b00bec097c02fb025500bec04cc02fb02dd00bec111c02fb03e500bec00bc02fb005700004024e0832009382a28024e0852009381da8024e007e009382fa8024e08f2009383078024e08ea009382378024e0bca009382308024e0c72009382178024e0b0a009382a08024e0bee009382298024e004a009381f68024e0836009382a78024e0d560093830e8024e08da009382398024e08f6009382a18024e08fa009382408024e0c1a009381f58024e0dd6009381508024e0c86009381c38024e0c9e009381fe8024e05a20093806f8024e0ada05588012c024c004b06c70348400760832001d82a2800760852001d801c800760016001d81f780076076a001d801f8007607ba001d82f28007608c2001d823c800760c1e001d820d800760a9e001d82a8800760dca001d82358007608d2001d82328007608c6001d822f8007608ea001d8237800760c5e001d822e800760b0a001d82a0800760bee001d8229800760df6001d8355800760786001d821b800760cb6001d800e80096000a002480a6c1b6c029b067500a6c119c029b05af0348400160832000582a28001608520005801c800160016000581da80016007e000581f3800160786000582c0800160bea000581f6800160bca000582308001608f2000583078001608ea00058237800160b0a000582a0800160bee00058229800160836000582a7800160aa2000583728001608d6000582348001608ca000582318001608be0005822d800160bf2000582cd80016088a0005822a80016089e0005822580016077a0005804a80016088e00058002805360006014d83488053608ae014d812f80536064a02d6804ac00e4012b03b5004ac1034012b0479004ac183c012b0475004ac11bc012b0419004ac1514012b05e5004ac1184012b000b004ac106c012b054f004ac1aac012b002b004ac10c4012b062f004ac1174012b042f004ac031c012b061d004ac11b4012b0473004ac11ec012b0543004ac11f4012b0481004ac1834012b04f1004ac1744012b017d004ac1754012b053f004ac0b2c074d008383a18020e0e8e008380458020e0d220083836d8020e0b5e0466801fc106c007f054f001fc0dfc007f0381001fc190c007f033b02dc4002e0072000b80158002e0862000b820c8002e0a8a000b82f28002e08c2000b823c8002e0c1e000b823a8002e08de000b83178002e08ba000b82178002e018e000b81e18002e0872000b83008002e0c3a000b82368002e08e6000b823d8002e0a86000b823e8002e0902000b82428002e090e000b82458002e0c06000b83038002e0b0a000b82a08002e08aa000b83068002e0852000b83208002e0846000b820a8002e0016003f832a800fe0906003f8388800fe0cee003f8065800fe0886003f8070800fe012e003f8041800fe086a003f8396800fe0212003f80fc800fe0146003f80d7800fe03e6003f80f8800fe038e003f8056800fe0c0a003f826d800fa0107031b0041c1064010706410041c108c0107002b0041c10c4010705790041c10cc0107056b0041c10a4010705c50041c10e4010706010041c1514010705e50041c11840107061d0041c11b4010704730041c11e40107047b0041c150c0107047d0041c1204010704850041c121c0107048b0041c180c010706070041c1834010706550041c120c010706770041c10bc010707110041c1054010703c30041c183c010704750041c11bc010705850041c1504010704550041c182c010703e70041c020c012b03dd004ac0dd4012b0379004ac0884012b0223004ac0dc4012b00a3004ac03f4012b069f004ac03fc012b03e5004ac11fc012b03e9004ac0b64012b0611004ac0cb405e5) (ReplayFast.packedGroup 3 0x610043c125c010f049b0043c128c010f002b0043c10c4010f00c70043c0f0c010f059b0043c1114010f05850043c1504010f04550043c113c010f044b0043c1834010f05af0043c097c010f042d0043c0e1c010f034d0043c193c010f049f0043c0ff4010f006d0043c037c010f04470043c061c010f00570043c021c01090129820d804a60a9e012982a8804a60826012981bf804a60702012981aa804a60c9e0129819e8090a003b03c3000ec1604003b05f5000ec0fbc003b0479000ec183c003b0475000ec11bc003b0419000ec1514003b05e5000ec1184003b0639000ec10bc003b0585000ec1504003b05f7000ec114c003b0025000ec0fb4003b000b000ec106c003b054f000ec1544003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4190043c1514010f04290043c11e4010f060f0043c11d4010f046f0043c1794010f04610043c106c010f054f0043c1aac010f03b50043c04a4010f05f50043c18e4010f042f0043c0094010f05e90043c15cc010f055b0043c129c010f061d0043c11b4010f04730043c11ec010f05430043c11f4010f04810043c1214010f066b0043c1244010f) (ReplayFast.packedGroup 0 0x10f))))
def a8 : List (Nat × Nat) := [(2,0xff07703841a00c9062030015c09e048023c080009), (5,0x3b81800ae04f023c0e2040), (14,0x1fe0ee064830015c09e048023c0a2040), (18,0x62211600c405e011), (31,0x10007883b81a00c90580288108070), (65,0xe847193639888b4c554116087834a0ae04f01b80bc03e01800bc04000e), (67,0x7f83c41dc0e1068033c19a0c005702a411e070024810003e011), (73,0x1fe0f107703841a00cf06683241800ae048023c0e0040), (74,0x3fc1dc0e106f03401920c406002b813c08f044021c09c040), (148,0x2000f107703901a00cd0580288108070), (166,0x74238c9888aa822c0d284b815c06e01f00c005e00e), (190,0x20c0f106803241880c005882a414a08f02000bc03e008), (196,0x7f83c41dc0d006783341920c0058023c0e0040)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4750002c11bc000b06ab0002c00e4000b002b0002c10c4000b062f0002c1174000b042f0002c031c000b03c30002c17a4000b05730002c1874000b046d0002c11cc000b047b0002c150c000b047d0002c1204000b04850002c19ac000b04910002c18dc000b04a50002c12a4000b04ad0002c12c4000b05610002c10a4000b059b0002c1114000b05850002c1504000b04550002c113c000b044b0002c185c000b04490002c1144000b04390002c1804000b04870002c17dc000b060d0002c18e4000b04530002c1604000b06fb0002c0fb4000b00250002c037c000b04b30002c17d4000b001d0002c005c000b00f50002c0124000b00270002c00a4000b007d0002c0224000b07430002c1ba4000b048f0002c0c34000b03b50002c001400d704350035c061c00d704e90035c13c400d7044d0035c175400d700930035c021400d700870035c01ac012b0015021b402160832008582f4802160ae6008582ad80216094e0085823c802160c1e0085823a8021608de008582a2802160bca00858230802160c72008582c2802160a820085822a80216085e0085820d802160a9e0085830e8021608da008582398021608f6008582a18021608fa0085824080216090a008583358021609220085803080216092e008582fb8021608a60085801280216029a0085831b80216094a0085825480216095a00858258802160ac200858259802160bea0085824d802160946008583558021608260085801580216086200858215802160542008580298021604f60085804280256070e009582738025607fe009582e480256093e009581fe802560a7e0095817480256068a009581d580256071e05fa8035c10dc00d703e90035c10a400d7059b0035c111400d704490035c106400d705450035c179400d704610035c11e400d7060f0035c11d400d7046f0035c161400d705410035c115400d704510035c113400d705e90035c15cc00d7055b0035c129c00d706390035c10bc00d7002b0035c10c400d700c70035c106c00d7054f0035c187400d7046d0035c11cc00d7047b0035c150c00d7047d0035c120400d704850035c19ac00d704910035c018400d704970035c053400d706ab0035c154400d704130035c104400d705af0035c097c00d7042d0035c0e1c00d7006b004ac100c012b053b004ac0214012b026f004ac003c012b007b004ac03c4012b0571004ac1444012b0357004ac1384012b03cb004ac00ec012b03e1004ac0fdc012b065f004ac1484012b040b004ac0e7c012b0433004ac0e34012b02b7004ac1adc0bd5009381f48024e0252009381bf8024e07020093829d8024e0ae2009382888024e0a560093829080eaa002f0419000bc1514002f05e5000bc1184002f0479000bc183c002f0475000bc11bc002f0585000bc1504002f05f7000bc114c002f0551000bc1b94002f046b000bc11a4002f0465000bc118c002f045f000bc116c002f05f9000bc1854002f0455000bc1774002f0021000bc1a44002f05af000bc10b4002f06f7000bc005c0d11000580158001608620005820c800160a8a000582f28001608c20005823c800160c1e0005823a8001608de000583178001608ba0005821780016018e0005801c800160016000581e1800160b020005820d800160a9e000582a8800160dca000582358001608d2000582328001608c60005822f800160b0a000582a0800160bee00058229800160df6000582f4800160ae60005830e8001608da000582398001608f6000582a18001608fa0005824080016090a000583358001609220005831b80016094a0005825480016095a00058258800160ac20005806f8001609660005800e80016024a00058185800160bea0005831c80016004a000581f6800160d5600058209800160852000582cd80016088a0005822a80016089e000582258001601260005832d80016000a0095800f80256004e009580be802560856009580298025602f60095827580252024b030b0092c1064024b05450092c1794024b04610092c11e4024b060f0092c106c024b054f0092c1544024b06e50092c11ac024b04690092c1194024b04630092c117c024b04750092c11bc024b06ab0092c0f0c024b062f0092c1174024b05e90092c15cc024b061d0092c11b4024b04730092c11ec024b05430092c11f4024b04810092c1214024b066b0092c1244024b06370092c1294024b04a90092c12b4024b055f0092c10e4024b06010092c121c024b05850092c1504024b04550092c10a4024b07090092c00fc024b01890092c12bc024b040f0092c0ed4024b04370092c10ec024b06e90092c0554024b07430092c05a402bd00df823c8037e0c1e00df823a8037e08de00df820c8037e0a8a00df82f28037e08c200df831c8037e085e00df82c28037e0a8200df82fb8037e08a600df80128037e0aa200df83728037e08d600df82348037e08ca00df82318037e08be00df830e8037e08da00df82398037e08f600df82a18037e08fa00df82408037e090a00df83358037e092200df80308037e092e00df80158037e086200df83178037e08ba00df80638037e087200df83008037e090e00df822a8037e0bd200df82b98037e0ab600df82538037e0dba00df83a0810aa003b03ef000ec11e4003b060f000ec11d4003b046f000ec1064003b0545000ec1794003b0461000ec18e4003b042f000ec1614003b0541000ec17dc003b0453000ec0094003b03c3000ec1604003b000b000ec106c003b054f000ec1aac003b0551000ec104c003b0039000ec18bc003b045d000ec1874003b046d000ec11cc003b047b000ec150c003b047d000ec1204003b0485000ec19ac003b0617000ec182c003b0429000ec17d4003b001d006fc10d401bf0649006fc04bc01bf0125006fc123c01bf047f006fc0ed401bf0129006fc021c01bf02a1006fc09ec01bf0279006fc0bd401bf02f1006fc0bec01bf04fb006fc0b8c01bf02e5006fc18fc01bf0559006fc17ec01bf0571006fc13b401bf03f1006fc0e4c063d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4110013c0f0c004f002b0013c10c4004f059b0013c1114004f05850013c1504004f04550013c113c004f044b0013c0f54004f05af0013c0844004f03430013c10b4004f00730013c01fc004f03d30013c015c004f00a10013c096c004f04470013c0ac4004f04f10013c142405b1001d81f7800760832001d82a28007608f2001d83078007608ea001d8237800760bca001d8230800760836001d82a7800760d56001d8209800760aa2001d8214800760cd2001d81da8007600b6001d809480076086a001d8088810da000b04190002c1514000b05e50002c1184000b04790002c183c000b000b0002c106c000b054f0002c1544000b06e50002c11ac000b04690002c1194000b04630002c117c000b) (ReplayFast.packedGroup 2 0x4f04350013c10bc004f04190013c1514004f05e50013c1184004f061d0013c11b4004f04730013c11e4004f047b0013c150c004f047d0013c1204004f060d0013c10a4004f06550013c120c004f07110013c183c004f04750013c11bc004f06ab0013c104c004f05510013c19a4004f))))
def a9 : List (Nat × Nat) := [(2,0x3b81800ae04f024011e040), (11,0x1a5088030012005002000c004000e), (14,0x1fe0f10770384180091038014409e040), (19,0x69425c0f807883401800ae054824411e04802000f8066031), (73,0x2000ff07883b81c80de068032c1600a204502100fc070), (111,0xd2830015c09e04801fc08000e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54f000ec108c003b041b000ec1074003b0579000ec16a4003b0433000ec00740053056b0014c1b940053046b0014c11a4005304650014c118c0053045f0014c1bec005300b303a1400760832001d82a2800760bca001d8230800760c3a001d82368007608e6001d823c8007608f6001d82a18007608fa001d8305800760852001d8098800760256001d832c810d2001705450005c1794001704610005c0d74001705b30005c1074001706ab02a740016005600058218800160832000582a2800160bca000582308001608f2000583078001608ea00058237800160c5e0005822e80016085e00058063800160786000582f4800160ae60005830e8001608da000582398001608f6000582a18001608fa0005824080016090a000583358001609220005831b80016094a0005825480016095a000582af8001608720005830080016090e00058245800160c0600058214800160b3600058222800160b0a000582a08001608aa0005822780016089600058303800160c2e000582248001608a200058306800160ab60005825380016007200058005800160836000582a7800160826000582a8800160d5600058030800160dca0005824b8001608d6000582348001608ca000582318001608be00058002800760caa001d8334800760906001d8388800760cee001d800e800a6088600298014801ae0df2006b8087801ae0212006b80fc801ae0e86006b80a7801ae07a2006b8357801ae081e006b8247801ae0636006b801f801ae0cce006b8094801ae0702006b821a801ae095e006b821b801ae0806006b80f2801ae0156006b80f7801ae02a6006b80e3818120053001d0014c110c005304390014c1804005304190014c1514005305e50014c11840053061d0014c11b4005304730014c11e40053047b0014c150c0053047d0014c1204005304850014c121c0053048b0014c180c005306070014c183c005304750014c11bc0053062f0014c11740053060d0014c10a4005300050014c1954005304830014c19dc0053042f0014c1c440053000b0014c106c0053054f0014c1aac005300390014c104c005305510014c19a40053066b0014c1244005300610014c125c005304110014c00ac005304310014c031c005303c30014c1614005305410014c11540053060b0014c18e4005305e90014c15cc0053055b0014c129c005303ef0014c00a400d704350035c192400d701110035c036400d7047f0035c04a400d7040f0035c053c00d701f70035c07e400d7014d0035c03ec00d703e90035c013400d704670035c0d5400d7021d017a401360bd2004d82b9801360ab6004d8253801360a8a004d80398013600fe004d802b8013600b2004d82eb8013601da05cc8014c0fbc0053001d0014c110c005304390014c1804005304190014c1514005305e50014c11840053061d0014c11b4005304730014c11e40053047b0014c150c0053047d0014c1204005304850014c121c0053048b0014c180c005306070014c183c005304750014c11bc0053062f0014c11740053060d0014c10a4005300050014c1954005304830014c19dc0053042f0014c1c440053000b0014c106c0053054f0014c1aac005300390014c104c005305510014c19a4005306e50014c11ac005304690014c1194005304630014c117c0053045b0014c17e40053066b0014c1244005300610014c125c0053002b0014c10c4005300c70014c0f0c005306170014c1614005305410014c1154005306390014c17a4005305730014c156c005304a70014c0f9c0053003f0014c103c0053014f0014c07d4005301f70014c1d0c0053014d0014c1abc0053048f0014c0ee4005303b70014c17b4005304210014c1094005304150014c009c0053042b0014c1c5c00530719022b400760872001d8300800760832001d82a2800760bca001d8230800760c3a001d82368007608e6001d823c8007608f6001d82a18007608fa001d824080076090a001d8243800760916001d8301800760c0e001d83078007608ea001d8237800760c5e001d822e800760c1a001d821480076000a001d832a800760906001d833b80076085e001d8388800760016001d820d800760a9e001d8355800760072001d8209800760aa2001d8334800760dca001d82358007608d2001d82328007608c6001d822f800760cd6001d82488007600c2001d824b800760056001d821880076018e001d81e1800760b36001d8222800760b0a001d82a08007608aa001d8227800760896001d830b800760892001d8228800760bd2001d82b9800760ab6001d825380076003a0029837c800a6021e00298084800a60e86002981e8800a60d5e00298247800a60636002981da800a60be20029802d800a60252002981c0800a6066a0029821a800a6086e00298201800a607ee00aa800ec10e4003b0601000ec1064003b0545000ec1794003b0461000ec1874003b046d000ec11cc003b0479000ec11ec003b0543000ec11f4003b0481000ec1214003b0487000ec122c003b0603000ec181c003b060f000ec11d4003b046f000ec18bc003b045d000ec1834003b0429000ec0014003b0655000ec120c003b0677000ec10bc003b0711000ec002c003b041b000ec153c003b06ab000ec00e4003b0413000ec1544003b0669000ec1b94003b046b000ec11a4003b0465000ec118c003b045f000ec19ac003b0491000ec0184003b0497000ec00ac003b0431000ec031c003b03c3000ec166c003b0445000ec1124003b0585000ec1504003b0455000ec1144003b060b000ec18e4003b05e9000ec15cc003b055b000ec129c003b03ef000ec00740053043b0014c1abc005301170014c044c0053072b0014c19e4005307430014c020c005304350014c11fc005304210014c01340053003f0014c1094005303b10014c1054005304170014c15bc005300270014c10ac005302430014c014c0053068b0014c1c3c005303550014c08740053007f0014c1a24005303830014c0f5c005305bb0014c0a0c005305e10014c1c740899) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x298307800a6083a002982a7800a60aa200298372800a608d600298234800a608ca00298231800a608be0029822d800a60bf2002982f4800a60ae60029830e800a608da00298239800a608f6002982a1800a608fa00298240800a6090a00298335800a609220029831b800a6094a00298254800a6095a002982af800a6095e00298207800a6086a00298305800a608fe0029823a800a608de00298355800a6082600298208800a607ba0029821e800a6080a00298015800a6086200298063800a6078600298214800a60b3600298222800a60892002982c2800a60a820029822a800a608a2002982ad800a6094e00298250800a60b5e0029812b800a6085a002980c5800a60366002982da800a602ee00298293800a60a62002982e6800a606b20029816c800a600da00298197800a6064a00298190800a605e6002982f7800a608ae002982fd800a609f6002981e6800a6047200298016800a6089a0029811e800a60d7e002981f0800a6096a007a800ec0014003b0405000ec00ac003b0431000ec1064003b0545000ec1794003b0461000ec11e4003b060f000ec11d4003b046f000ec18bc003b045d000ec10bc003b00c7000ec0f0c003b0439000ec1804003b061d000ec11b4003b0473000ec11ec003b0543000ec11f4003b0481000ec1214003b0487000ec1614003b0541000ec17dc003b0455000ec18e4003b0453000ec1604003b0025000ec0bf4003b000b000ec110c003b05f3000ec037c003b) (ReplayFast.packedGroup 0 0xa60832002982a2800a60bca00298230800a608f2))))
def a10 : List (Nat × Nat) := [(2,0x1dc0c0057027811e040), (5,0x6220e003fc1de0cf), (14,0x1800ae04f024011e040), (20,0xb804b023c10107e03c01de0e106803001760b1054828011e08c04401e40bc04c024010005e01f), (38,0xe065540e004b81680ae05282100dc04f02580f806e03101780b404a00e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4750014c11bc005305850014c1504005304550014c17a4005305730014c156c005304a70014c1074005301230014c153c0053010b0014c0184005306f9024b4009e0872002783008009e0832002782a28009e0bca002782308009e0c3a002782368009e08e60027823c8009e08f6002782a18009e08fa002782408009e090a002782438009e0916002783018009e0c0e002783078009e08ea002782378009e0c5e0027822e8009e0c1a002782148009e003a0027832a8009e09060027833b8009e078a002780028009e080a002780158009e0862002782178009e018e002781e18009e0bd2002782b98009e0cd6002782488009e0c6e002782528009e0952002782568009e0abe002782cd8009e088a002782c28009e0a820027822a8009e089e002782258009e0c2e002783058009e0c72002782ad8009e094e002782508009e07de002780148009e01c20027820d8009e0a9e002782088009e0826002782a88009e0d56002780308009e0dca002782d58009e0cd20027824b8009e08d6002782218009e09360027824e8009e08d2002782518009e08ca002782318009e08be0027830a8009e004e0053821a8014e022e005380888014e01b2005382478014e08fe005382e28014e00a6005982d780166085a0059803280166029e005982078016600b2006b80a6801ae00e6006b803b801ae009a006b803f801ae01f6006b802b801ae020a006b8223801ae0bae006b8274801ae0b1a006b8007801ae0436006b801b8116200b30405002cc042c00b30173002cc03ec00b3006b002cc0df400b303ff002cc14a400b30499002cc071400b3005900b8401ae080a006b829b801ae06a2006b824f801ae095e006b80ea801ae01d6006b80f7801ae038e06048032c154400cb04130032c104400cb05450032c179400cb04610032c161400cb05410032c115400cb06390032c17a400cb05730032c156c00cb04a70032c07dc00cb01f90032c053400cb004d007d4009e0832002782a28009e0bca002782308009e08f2002783078009e003a0027823a8009e08de002783178009e08ba002780028009e0052002780708009e0836002782a78009e0aa2002783728009e08d6002782348009e08ca002782318009e08be002783558009e0b56002782218009e0c3a002782368009e08e60027823d8009e0a860027823e8009e0902002782428009e0cd6002782488009e00c20027824b8009e0826002782148009e0cd2002781f78009e0872002783008009e090e002782458009e0c06002783038009e0c1a0027832a8009e09060027833b8009e080a002780158009e0862002782178009e018e002781e18009e0b0a002782a08009e08aa002783058009e0bd2002782b98009e0ab6002782538009e07ce002780138019600ca006b821d801ae0d5e006b8089801ae0e86006b823f801ae03ea006b80a7801ae0406006b80ff801ae087e006b8220801ae067e006b81a880df200cb03e70032c106400cb05450032c106c00cb054f0032c104c00cb05510032c10a400cb04790032c183c00cb04750032c11bc00cb05e50032c118400cb06ab0032c19a400cb03ef0032c0f1400cb05c50032c014c00cb02110032c0d0c00cb00390032c196c0c8d0053820c8014e0a8a005382f28014e08c20053823c8014e0c1e005382a88014e0dca005382358014e08d2005382328014e08c60053822f8014e08b6005382fc8014e08520053832a8014e0786005382158014e0e2e0053838c8115a007303e7001cc0f1400730211001cc0d0c00730229001cc0df4007302ef03234009e0832002782a28009e0bca002782308009e08f2002783078009e003a0027823a8009e08de002783178009e08ba002780028009e0052002780708009e0836002782a78009e0aa2002783728009e08d6002782348009e08ca002782318009e08be0027822d8009e0bf2002783558009e0b56002782218009e0c3a002782368009e08e60027823d8009e0a860027823e8009e0902002782428009e0cd6002782488009e00c20027824b8009e07de0027821c8009e0c02002782438009e0916002783018009e0c0e002783068009e08520027832a8009e09060027833b8009e080a002780158009e0862002782178009e018e002781e18009e0c2e002782c28009e0a820027822a8009e0c72002782f48009e0ae6002782ad8009e094e002782078009e029e002780fa8009e03ee002783a18009e029a002783578009e091e002781dc8009e076e002782f68009e0842002782128009e082a00278013800e608560039838b800e60e3204568014c0fbc005304390014c1804005304190014c1514005305e50014c11840053061d0014c11b4005304730014c11e40053047b0014c150c0053047d0014c1204005304850014c121c0053048b0014c180c005306070014c1834005304290014c1954005304830014c19dc005304050014c00ac005304310014c10bc005300c70014c0f0c005305e90014c15cc0053066b0014c1244005306370014c1294005304a90014c12b40053055f0014c1574005306170014c183c005304750014c11bc005305850014c1504005304550014c182c0053055b0014c129c0053041d0014c10f4005301230014c1b54005300990014c153c0053011d0014c0454005301190014c022c0053008d0014c023c005301b90014c19e4005303dd0014c0884005302250014c088c005304130014c1544005306ab0014c01840053048f0014c11fc005304350014c1b94005304970014c17c4005306110014c11ac0053040f0014c0ecc005303af0014c0e84005303a30014c11a4005304ab0014c17b4005304af0014c1194005304210014c118c005304250014c117c005304170014c15e40053045b0014c15bc005305f90014c00a40073042b001cc0a7c00730053001cc05e4007300b5001cc09dc00730271001cc06cc00730065001cc0ae400730185001cc12f4007304f7001cc172400730457001cc1564007303fd001cc0c94007304f1001cc0d1c05b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x42f0029c031c00a700050029c101400a704290029c007400a706550029c10e400a706010029c187400a7046d0029c11cc00a7047b0029c150c00a7047d0029c120400a704850029c121c00a7048b0029c180c00a706070029c183400a704830029c19dc00a700270029c00a400a705850029c150400a704550029c190400a703690029c0d9c00a703630029c032c00a7036b0029c025c00a704230029c110c00a704150029c014c00b3072d002cc042400b301f9002cc028c00b301af002cc07cc00b301f1002cc071c00b300ad002cc181400b304db035f4014e08520053820c8014e0786005380158014e0862005382178014e018e005382a28014e0caa0053821c8014e0c02005382f28014e08c20053830e8014e08da005382398014e08f20053823d8014e0a860053823e8014e0902005382428014e090e005382458014e0c06005383038014e0c1a005382418014e0cee005380148014e0c82005382118014e0af2005382198014e0ad6005382e28014e082a005383078014e08ea005382378014e0b0a005382a08014e08aa005383058014e0c720053821a8014e0122005380518014e0d3e0053823f8014e0d360053810f8014e0436005383148014e064a05ee8014c1064005305450014c1794005304610014c18740053046d0014c11cc005304790014c11ec005305430014c11f4005304810014c1834005304830014c12140053066b0014c1244005304390014c1804005304870014c183c0053) (ReplayFast.packedGroup 1 0x29c0f0c00a7002b0029c10c400a704190029c151400a705e50029c118400a704790029c183c00a704750029c11bc00a7062f0029c117400a7))))
def a11 : List (Nat × Nat) := [(19,0x1800ae04f023c0a2040), (20,0x1e00ce06002b80dc05e028010007c00e), (28,0x8003c41a00cd06482c01520a20500244108070), (41,0x1800ae04f023c0e2040)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55b0026c129c009b07430026c05a4009b00490026c0424009b01f50026c19b4009b00d70026c1be4009b069f0026c1a44009b04970026c11fc009b03430026c00dc009b03890026c103c009b00270026c10ec009b015f0026c155c02b90037823c800de0c1e0037823a800de08de0037820c800de0a8a003782f2800de08c2003782c2800de0a82003782fb800de08a600378320800de084600378015800de0862003782bc800de0866003782b5800de0dca00378235800de08d200378232800de08c60037822f800de08aa00378336800de0d22003781a1800de08b6003782fc800de0852003781aa800de0c9e00378216800de048a0037804d800de0dee003782e5800de04ba0037822b800de0a0a05988013c00ac004f04310013c1064004f05e90013c15cc004f05450013c1794004f04610013c1874004f046d0013c11cc004f04790013c11ec004f05430013c11f4004f04810013c1214004f066b0013c1244004f06370013c1294004f04a90013c1574004f040f0013c0ed4004f03b90013c110c004f04ab0013c06f403e1001d821c800760c02001d820c800760a8a001d82f28007608c2001d830e8007608da001d82398007608f2001d823d800760a86001d823e800760902001d824280076090e001d8245800760c06001d8303800760c1a001d8241800760cee001d83078007608ea001d8237800760b0a001d82a0800760bee001d8229800760cd6001d82488007608aa001d82f4800760ae6001d82ad80076094e001d820e80076087a001d837a800760a9e001d82a88007600c2001d837280076092e001d8235800760de6001d8234800760df2001d823280076020e001d823180076002e001d822f81bea001f04390007c1804001f04190007c1514001f05e50007c1184001f061d0007c11b4001f04730007c11e4001f047b0007c150c001f047d0007c1204001f04850007c121c001f048b0007c180c001f06070007c183c001f04750007c11bc001f062f0007c1174001f060d0007c10a4001f00050007c1934001f04830007c19dc001f05850007c1504001f05f70007c1524001f04530007c0f0c001f002b0007c10c4001f066b0007c185c001f04910007c1154001f05e90007c15cc001f055b0007c129c001f04a10007c0fbc001f011f0007c0484001f011b0007c123c001f041b0007c10f4001f04350007c153c001f04130007c1544001f06ab0007c0184001f06c50007c1b94001f05a50007c125c001f046b0007c00fc001f049b0007c1274001f04690007c103c001f03b50007c128c001f04650007c110c001f05b70007c118c001f00c90007c117c001f014f0007c1bec001f01f503a14001607860005820c800160a8a000582f28001608c20005823c800160c1e0005823a8001608de000583178001608ba000580158001608620005821c800160c020005830e8001608da000582398001608f6000582a18001608fa0005824080016090a0005824380016091600058301800160c0e00058335800160c2e00058248800160b0a000582a08001608aa00058306800160c7200058214800160bd2000582b9800160ab60005825380016085e0005806380016000a000f82028003e003a000f81e28003e0caa000f82418003e0cee000f80138003e0052000f80298003e0836000f82a78003e0822000f82098003e0aa2000f83558003e00c2000f83728003e0b56000f83348003e092e000f82358003e0886000f837c8003e08d2000f80878003e0212000f80858003e03f2000f80828003e0272000f80ba8003e08ca000f80a68003e029e000f82318003e081e000f822f8003e0c2a000f83a18003e07a2000f83578003e091e000f818d8003e00ca000f81f38003e0c92000f80358003e00aa000f80368003e07d6000f8007800de08ce003781aa800de043a003782c6800de05ea0037827d81562001f03c50007c031c001f059b0007c1114001f044f0007c112c001f00730007c01dc001f004d0007c01fc001f00570007c111c001f05d70007c13a4001f058d0007c003c006f021b001bc00dc08b1006d821c801b60c02006d820c801b60a8a006d82f2801b608c2006d830e801b608da006d8239801b608f2006d823d801b60a86006d823e801b60902006d8242801b6090e006d8245801b60c06006d8303801b60c1a006d8241801b60cee006d8015801b60862006d8214801b60b36006d8222801b60c1e006d823a801b608de006d82c2801b60a82006d822a801b6089e006d8225801b60892006d8228801b601560436802ac106400ab05e9002ac15cc00ab055b002ac129c00ab04a1002ac151400ab05e5002ac118400ab061d002ac11b400ab0473002ac11e400ab047b002ac150c00ab047d002ac120400ab0485002ac19ac00ab0491002ac106c00ab054f002ac018400ab0497002ac127400ab060f002ac11d400ab046f002ac1aac00ab05ab002ac110c00ab0411002ac101400ab002b002ac10c400ab0639002ac100c00ab0079002ac0df400ab0467002ac0ffc00ab0529002ac16bc00ab0499002ac10ac00ab01c5002ac015400db00d100b8401ae07a2006b81fb801ae099a006b82c8801ae0d12006b8244801ae005a006b80e3801ae019e062a8032c0c6c00cb04190032c151400cb041b0032c153c00cb04130032c154400cb04290032c11e400cb060f0032c11d400cb046f0032c179400cb04610032c1aac00cb06690032c10d400cb00650035c00e400d7065b002c4019606360065820c801960a8a006582f28019608c20065823c801960c1e006582a8801960dca006582358019608d2006582328019608c60065822f8019608b6006582fc801960826006582148019608ea00658237801960d5600658334801960c3a006582368019608e60065823d801960a860065823e80196090200658306801960caa0065824180196078600658242801960cd6006582488019608720065830080196090e006582158019604860065838d801960e2a0456802cc0f1400b30211002cc0d0c0c8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5382c38014e0d820053816c8014e0a0605ee8026c1064009b05450026c1794009b04610026c11e4009b060f0026c11d4009b046f0026c1614009b05410026c17dc009b04290026c0014009b05490026c114c009b062f0026c1174009b03c30026c1934009b000f0026c0074009b06410026c108c009b002b0026c10c4009b05790026c10cc009b056b0026c1b94009b046b0026c11a4009b04650026c118c009b045f0026c1bec009b04390026c1804009b061d0026c11b4009b04730026c11ec009b05430026c11f4009b04810026c1214009b04870026c122c009b06030026c181c009b060d0026c120c009b06770026c19ac009b04910026c1254009b04550026c182c009b05e90026c15cc009b) (ReplayFast.packedGroup 2 0x5782458015e0c06005783038015e0cee005782078015e075a005782578015e00aa005780b48015e02de005780208015e01fa0057807f8015e0b060057825c8015e0c0a0057806a8175a00ab015f002ac1acc02b9005381da8014e0be2005383668014e074e005381ce8014e0736005382fd8014e0b76005381908014e0a36))))
def a12 : List (Nat × Nat) := [(2,0xc0057027811e040), (7,0xc004f023c0a2040), (14,0x780338180090028010003e00e), (19,0x17e08083c41c20c0037017808003e), (27,0x13204401e20ed07203341920c005802bc120071028010004000e), (38,0x3b81a00c906002c013c08f03881b808003e), (41,0xff07883b81c20d006482f81760b405102100fc048), (42,0xd8e5a60b0038010007d03081780a0020), (43,0xd8e5a62aa09f02020ff078838019c09e03701840a004f010007c02c00e), (44,0x3c41a00c906202c01520a20500244108048), (53,0xb4c2560ab04001c20d003f81780ba04f02480dc04201f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2180ae8008609920021826a800860d120021809f81812003f001f0010c008400a704b50029c131c00a705d70029c000c0d11004f820c8013e0bd2004f82b98013e0a8a004f82f28013e08c2004f830e8013e08da004f82398013e08f2004f823d8013e0a86004f823e8013e0902004f82428013e0cd6004f82488013e0c6e004f82528013e0952004f82568013e0962004f82b08013e0966004f83078013e0dca004f82358013e08d2004f82328013e08c6004f822f8013e08ea004f82378013e0b0a004f82a08013e0bee004f82298013e08aa004f82148013e02d2004f80248013e0302004f800f8013e0042004f821a8013e009a004f818b8014a009b043b0026c057c009b015d0026c133c009b04c303444001e0832000782a28001e0bca000782308001e08f2000783078001e08ea000782378001e0b0a000782a08001e0bee000782148001e000a000782a48001e08a6000783178001e08ba000781e18001e0c9a000780078001e003a000783208001e0846000780158001e0862000782bc8001e0866000782b58001e0dca000782358001e08d2000782328001e08c60007822f8001e0df60007820a8001e0872000783008001e0c3a000782368001e08e60007823d8001e0a860007823e8001e0902000782428001e090e000782458001e0c06000783038001e0c1a000782418001e0cee000782cd8001e088a0007822a8001e089e000782258001e0c72000780278001e000e004d821a80136009a0065818880196062e0065821b8019608760065834f8019602de0065808480196020e006583a1801960066006580208019600ca006780d78019e003e006780108019e002a0067800c8019e0bae0067800181a2200cb015f0032c057400cb05830032c055c00cb06050032c04fc0d110007822e8001e0df6000782458001e0c06000783038001e0cee000781ed8001e0786000783968001e0212000780838001e0206000783a18001e0302000781f18001e0066000780528001e0136000782338001e04c2000781478001e09de000782238001e01a60007800380002009f04190027c1514009f05e50027c1184009f04790027c183c009f002b0027c10c4009f05790027c10cc009f056b0027c1b94009f046b0027c11a4009f04650027c118c009f045f0027c116c009f05f90027c11d4009f046f0027c1614009f05410027c17dc009f04290027c0014009f05490027c114c009f062f0027c1174009f06fb0027c1854009f04150027c0f0c009f064d0027c003c009f001d0027c10e4009f06010027c1874009f046d0027c11cc009f047b0027c150c009f047d0027c1204009f04850027c121c009f048b0027c180c009f06070027c1834009f04830027c19dc009f066b0027c1244009f04950027c1154009f05e90027c15cc009f055b0027c129c009f03dd0027c0a5c009f02950027c10ac009f042d0027c1774009f00490027c01a4009f01070027c1d0c009f00d70027c1be4009f00a50027c027c009f04970027c124c009f004f0032c19f400cd004d821a801360832004d82a2801360bca004d82308013608f2004d83078013608ea004d8237801360b0a004d82a0801360bee004d821480136000a004d82a48013608a6004d83178013608ba004d81e1801360c9a004d800780136003a004d8320801360846004d8015801360862004d82bc801360866004d82b5801360dca004d82358013608d2004d82328013608c6004d822f801360df6004d821c801360c02004d830e8013608da004d82398013608f6004d82a18013608fa004d824080136090a004d8243801360916004d8301801360c0e004d8306801360906004d833b801360bd2004d82b9801360cd6004d8248801360c6e004d8252801360952004d8256801360962004d82b0801360abe004d822a80136009a006581f180196019200658019801960966006580298019608760065802b8019600ca006d8036801ee02de007b8083801ee0cda007b8348801ee0686007b81c4801ee06a2007b8257801ee040e00548036c106400db05450036c179400db04610036c11e400db060f0036c11d400db046f0036c18bc00db045d0036c00ac00db04310036c013400db00330036c161400db05410036c17dc00db04290036c001400db05490036c114c00db03c30036c193400db000f0036c007400db06410036c108c00db05790036c10cc00db056b0036c1b9400db046b0036c11a400db04650036c118c00db045f0036c1bec00db04390036c180400db061d0036c11b400db04730036c11ec00db05430036c11f400db04810036c121400db04870036c122c00db06030036c181c00db060d0036c120c00db06770036c19ac00db04910036c125400db04550036c17a400db05730036c156c00db04a70036c035c00db06f90036c03f400db00ff0036c125c00db006d003dc012400f70041003dc136400f704b9003dc181400f700d502eb401b60832006d82a2801b60bca006d8230801b608f2006d8307801b60c82006d8211801b60056006d8218801b60af2006d8219801b60ad6006d8372801b608d6006d8234801b608ca006d8231801b608be006d823a801b608de006d82c2801b60a82006d82fb801b608a6006d822a801b60cda006d801b801b60d22006d81a180e2200cb04350032c106400cb05450032c179400cb04610032c11e400cb060f0032c11d400cb046f0032c161400cb05410032c17dc00cb04290032c152400cb04530032c0f0c00cb064d0032c007400cb06410032c108c00cb002b0032c10c400cb05790032c10cc00cb056b0032c1b9400cb046b0032c11a400cb04650032c118c00cb045f0032c1bec00cb061d0032c11b400cb04730032c11ec00cb05430032c11f400cb04810032c183400cb04830032c0f6c00cb04390032c180400cb04850032c121c00cb04550032c10dc00cb069f0032c041c00cb066d0032c1a4400cb03430032c0e2400cb062d0032c04cc00cb05670032c091400cb05b90032c10b400cb009b0032c006c0041) (ReplayFast.packedGroup 3 0x4a50003c12a4000f04ad0003c12c4000f05610003c1254000f04550003c156c000f04a70003c1904000f04230003c105c000f05790003c10cc000f056b0003c1b94000f046b0003c11a4000f04650003c118c000f045f0003c1bec000f00070027c06ac009f01910027c065c009f019b0027c069c009f067b0027c12cc009f05e30027c013c00a707430029c00cc00a700410029c007c00a701670029c008400a703b50029c17c400a706cd0029c0e9c00a7039d0029c0e6c00a705fb0029c0e4c0ae10021821c800860c020021820c800860a8a002182f28008608c20021830e8008608da002182398008608f20021823d800860a860021823e8008609020021824280086090e0021821d8008602be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x64d0003c1524000f000f0003c0074000f04390003c1804000f061d0003c11b4000f04730003c11ec000f05430003c11f4000f04810003c1214000f04870003c122c000f06030003c181c000f060d0003c120c000f06770003c1614000f05410003c17dc000f04530003c00ac000f04310003c17a4000f05730003c19ac000f04910003c18dc000f) (ReplayFast.packedGroup 1 0x3c1064000f05450003c1794000f04610003c11e4000f060f0003c11d4000f046f0003c18bc000f045d0003c0f0c000f04290003c0014000f))))
def a13 : List (Nat × Nat) := [(3,0x1dc0c004f023c0e2040), (15,0xb4c55408802400a0030010006c02200e), (16,0xb4c160070030010005e028010004001b), (38,0x16982c00e006002000bc050020008001a009)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x182308000608f2000183078000608ea00018237800060b0a000182a0800060bee00018229800060c5e0001822e800060aa2000183728000608d6000182348000608ca000182318000608be0001837d80006001e0001822a80006087200018300800060c3a000182368000608e60001823d800060a860001823e8000609020001824280006090e00018245800060c0600018303800060c1a000183268000609060001833b800060e860001802480006002e0001802380006008a000182f4800060ae6000183358000609220001831b80006094a0001825480006095a00018258800060ac2000182ad80006094e000182508000600c20001824b80006093a0001824d80006094600018001800060b6e0001825980006003a0001835580006082600018362800060822000180158000608620001831c8000608ee000181da80006009e000182b78000608e20001820b800060b46000182108000600ae0001818b8000606260001821a80006086e0001801d8000608ce000182d7800060856000180068000600ba0001801180006002a000182eb800060776000180178000601a60000801dc01cc00770077001dc167c007705d7001dc00ec0dc10057820d8015e0a9e005782a88015e0826005783848015e06fe005783868015e0bda005781a08090a009f02c500294000e0832000382a28000e0bca000382308000e08f2000383078000e08ea000382378000e0b0a000382a08000e0bee000382148000e000a000382a48000e08a6000383178000e08ba000380038000e0836000382a78000e0aa2000383728000e08d6000382348000e08ca000382318000e08be0003837d8000e0c3a000382368000e08e60003823d8000e0a860003823e8000e0902000382428000e0cd6000382488000e00c20003824b8000e0786000383268000e001e0003800e8000e0d56000382098000e0d8a000382088000e0872000383008000e090e000382458000e0c06000383038000e0c1a000382418000e0cee000381ed8000e0056000382188000e0bd2000382b98000e0c6e000382528000e0952000382568000e0962000382b08000e0abe0003822a8000e0ab6000382538000e0df2000380848000e020e000383a18000e002e000381f18000e0d86000383548000e0066000382598000e0866000380208000e009e000380298000e0876000382bb8000e00ae000380018019e07ce0067818e8019e05f2006781c28019e00ca006782158019e04860067802e8019e04c2006781478019e09de006782978092a00cb03db0032c0cf400cb02530032c15c400cb026901474000e0832000382a28000e0bca000382308000e08f2000383078000e0836000382a78000e0aa2000383728000e08d6000382348000e08ca000382318000e08be000382f48000e0ae6000382ad8000e094e0003823a8000e08de000382c28000e0a820003822a8000e0872000383008000e0c3a000382368000e08e60003823d8000e0a860003823e8000e0902000382428000e090e000382148000e0c9a000383068000e0906000383358000e0922000380308000e092e000381e18000e0df2000380b78000e0d560003831b8000e094a000382548000e095a000382588000e0ac2000382598000e0866000380298000e00420003821d8000e0796000382a48000e020e0003800b8000e0306000380878000e0c2a0003824d8000e0946000382098000e0d8a000382088000e0bee000382298000e0abe0003821a8000e0622000381708000e070a00038001801960b5e006581308019606a60065813f8019604fa0065821580196095e0065815c80196001a006580ac80196073a00658011801960bfa0065826380196047a04588001c10a40007065b0001c10dc000704330001c1064000705e90001c15cc000705450001c1794000704610001c18740007046d0001c11cc000704790001c11ec000705430001c11f4000704810001c12140007066b0001c1244000706370001c1294000704a90001c12b4000704b10001c1584000704b30001c183c000706e50001c11ac000704690001c1194000704630001c117c0007045b0001c17e4000706c50001c11d40007046f0001c1614000705410001c17dc000705490001c114c0007060d0001c1934000704830001c0f6c000703c30001c166c000704450001c11540007044f0001c112c000704390001c10b4000700730001c01d4000700770001c0144000700230001c01940007053d0001c14e40007034b0001c0ae40007028f0001c0af4000704ef0001c1404000704470001c000c08ad0065820180196093e006581ab8019601ce006580bf801960816006581cc8019601e6006583478019603c6006580f38167200a703b50029c17c400a706cd0029c0e9c00a7039d0029c0e6c00a705fb0029c0e4c0ae1004f820c8013e0a8a004f82f28013e08c2004f823c8013e0c1e004f823a8013e08de004f83178013e08ba004f81e18013e0b0a004f82a08013e0bee004f82148013e000a004f82a48013e08a6004f80038013e0836004f82a78013e0aa2004f83728013e08d6004f82348013e08ca004f82318013e08be004f837d8013e0bd2004f82b98013e0ab6004f82538013e08aa004f821c8013e0c02004f830e8013e08da004f82398013e08f6004f82a18013e08fa004f82408013e090a004f82438013e0916004f83018013e0c0e004f83068013e0c9a004f82418013e0cee004f80078013e0cd6004f82488013e00c2004f824b8013e0df2004f80848013e0056004f82188013e0e86004f80198013e0082004f83548013e0866004f831b8013e094a004f82548013e095a004f82588013e0ac2004f83618013e0966004f81f18013e02de004f800e8013e0d56004f82098013e0d8a004f82af8013e0e12004f82578013e009e0053821d8014e0042005383858014e00ae005381028014e0486005381bf8014e07020053821f8014e067205b88027c0ed4009f05f10027c1b34009f037f0027c0e9c009f052b0027c0e6c0ae1) (ReplayFast.packedGroup 4 0x19e0806006782148019e0cb60067821b8019e08760067820c8019e0bd2006782b98019e0a8a006782f28019e08c20067830e8019e08da006782398019e08f20067823d8019e0a860067823e8019e0902006782428019e0cd6006782488019e0c6e006782528019e0952006782568019e0962006782b08019e0966006783068019e0c9a006782418019e07b6006782af8019e0c12006782578019e06ae006780aa8019e040a006782938019e0a7a0067829c8019e02c6006780788019e087e006781478019e0752006781f98019e01f2006781c78019e09de0067828781982008f015f0023c0574008f01570023c130c0d110045820780116075a0045802a812ba005f043b0017c1064005f05450017c1794005f04610017c11e4005f060f0017c106c005f054f0017c1544005f06e50017c11ac005f04690017c1194005f04630017c117c005f04750017c11bc005f06ab0017c104c005f05e90017c15cc005f061d0017c11b4005f04730017c11ec005f05430017c11f4005f04810017c1214005f066b0017c1244005f06370017c1294005f04a90017c12b4005f055f0017c10e4005f06010017c121c005f04290017c1c24005f070b0017c12bc005f02430017c0154005f040f0017c0814005f037f0017c0e04005f043f0017c0ce40b71000181e180006000e0001820d800060a9e0001820c800060a8a0001821480006000a000182a4800060bca))
def a14 : List (Nat × Nat) := [(0,0x3b81c20c004f023c08003e), (1,0x1dc0c004f023c0dc040), (23,0x16007f83c41dc0e0068030016007002f0140080020), (29,0xaa810a04f01780a004f026812407c03b01b80c405a025010007c02200e), (34,0x36396984f816008083fc1e20e003081780a0020), (35,0xb4c16007002000c205e0280134040009), (39,0xff07883b81c80e105d82bc14407e), (41,0xff07883b81c80e105f02ec14407e), (43,0x4001fe0f507883b81c80d00580288108070), (50,0x3c41dc0e907202f81760b005782a414a0a2), (51,0x2c014c08003f01dc0ed07403901c00cc06002f81600af056023c11008103f01bc0bc050024010004000c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5450023c1794008f04610023c1874008f046d0023c11cc008f04790023c11ec008f05430023c11f4008f04810023c1214008f04870023c17a4008f05730023c19ac008f04910023c18dc008f04a50023c12a4008f04ad0023c157c008f048b0023c180c008f06070023c1834008f04290023c1934008f04830023c19dc008f03c30023c1524008f001d0023c183c008f041b0023c153c008f05510023c1b94008f046b0023c11a4008f04650023c118c008f045f0023c11d4008f046f0023c1614008f05410023c17dc008f04530023c1bec008f04b10023c1584008f055b0023c129c008f04a10023c0184008f04970023c1274008f049b0023c128c008f05b70023c12cc008f043b0023c0114008f06ab0023c104c008f06c50023c00bc008f00170023c1044008f002b0023c0c44008f02e10023c10dc008f03850023c011c00db042b0036c090c00db000d0036c017c00db03530036c16e400db00230036c12bc00db05ed0036c006400db00550036c055400db02050036c0e3400db06890036c058c00db03c90036c0fcc00db02b501ca4011e086e004781f38011e0872004783008011e0832004782a28011e0bca004782308011e0c3a004782368011e08e60047823c8011e08f6004782a18011e08fa004782408011e090a004782438011e0bd2004782b98011e0cd6004782488011e0c6e004782528011e0952004782568011e0abe004782458011e0c06004783038011e0c1a004782148011e0c9a004782418011e0cee004781e18011e0a920047800e8011e0c1e004782a88011e0dca004782358011e08d2004782328011e08c60047822f8011e08ea004782378011e0b0a004782a08011e0bee004782298011e0df6004782588011e0ac2004782ad8011e094e004782508011e00c20047824b8011e093a0047824d8011e0946004782db8011e09660047821d8011e008a0047800b8011e0d56004782098011e0d8a004782088011e07aa004782d78011e085a0047803b8011e0046004781de8011e008e006d8036801ce04b600738143801ce048a00738033801ce069605708036c10a400db065b0036c10dc00db04210036c106400db05450036c179400db04610036c11e400db060f0036c1b9400db046b0036c11a400db04650036c118c00db045f0036c116c00db05f90036c10e400db06010036c187400db046d0036c11cc00db047b0036c150c00db047d0036c120400db04850036c121c00db048b0036c180c00db06070036c183400db04830036c19dc00db002b0036c10c400db03df0036c01b400e705270039c0d2c00e704990039c17b400e704e10039c137400e702af0039c02bc00e7002d022b401b607be006d8201801b607ce006d824f801b606ae006d8073801b60b8e006d8080801b60562006d81f2801b60a1202da8034c10e400d306010034c106400d305450034c179400d304610034c187400d3046d0034c11cc00d304790034c11ec00d305430034c11f400d304810034c121400d304870034c17a400d305730034c19ac00d304910034c18dc00d304a50034c12a400d304ad0034c157c00d3060f0034c106c00d3054f0034c154400d306e50034c11ac00d304690034c119400d304630034c117c00d304b10034c158400d3055b0034c129c00d304a10034c018400d304970034c127400d3049b0034c128c00d3060d0034c10a400d3064d0034c120c00d305b70034c12cc00d3043b0034c011400d304750034c11bc00d306ab0034c104c00d306c50034c00bc00d303c30034c152400d300170034c104400d303db0034c00ac00d302c50034c01a400db03e70036c0c7400db02f90036c0e1400db00650036c10ac00db02430036c017400db02610036c0a3c00db04ef0036c14bc04950069820c801a60bd2006982b9801a60a8a006982f2801a608c20069830e801a608da00698239801a608f20069823d801a60a860069823e801a6090200698242801a60cd600698248801a60c6e00698252801a6095200698256801a60962006982b0801a60ab600698253801a609420069820d801a60a9e00698030801a6092e0069824e801a6093600698251801a60c1a00698214801a60c9a00698241801a60b6e00698259801a6058a0069821c801a60c0200698243801a60abe00698307801a60aa200698372801a608d600698234801a608ca00698231801a608be0069821d801a6008a0069823a801a608de00698355801a6082600698362801a6005e006981e1801a60a920069800b801a60c2a006982c2801a60a82006982fb801a608a6006981ed801a60b3600698222801a608920069822a801a608a20069821a801a6062200698170801a6086e006981c2801a600d2006d8215801b60486006d8006801b604c2006d81a9801b60b72006d813f801b604fa006d8011801b6051e006d8257801b6002a006d800c801b60a6a006d80aa801b6089a006d822c801b60cca006d827b801b60bfa023c8034c10a400d304790034c183c00d304750034c11bc00d304190034c151400d305e50034c118400d306ab0034c196c00d304370034c10d400d305e90034c15cc00d3061d0034c11b400d304730034c11ec00d305430034c11f400d304810034c121400d3066b0034c124400d306370034c129400d304a90034c12b400d304b10034c158400d3055b0034c129c00d304a10034c018400d304970034c127400d3049b0034c128c00d3060d0034c193400d304830034c16dc00d304b30034c0b1400d304390034c180400d304870034c157c00d305510034c1b9400d3046b0034c11a400d304650034c118c00d3045f0034c10ec00d300450034c0f0c00d305490034c005c00d304130034c1b1400d304110034c161400d305410034c17dc00d304530034c157400d303d50034c16bc00d3042d0034c01dc00d300230034c0ef400d300470034c019c00d303990034c0d2c00d303a70034c0ea400d305710034c146400d3038d0034c14cc00d305350034c12ac00d302db0034c096c00d301490034c14240bfd) (ReplayFast.packedGroup 4 0x7430000c05a4000300f70000c038c000300490000c012c000300b10000c0304000301090000c005c000300010008c10ec002305770008c00bc002300450008c01a40023056f0008c105c002305a30008c107c002300470008c10d40023031d0008c1da4002302f90008c0e14002300310008c10ac002302430008c1a2c0023000d0008c01740023005f0008c008c002303c10008c00f4002302830008c13e40023044d0008c0044005b06890016c0f24005b002d001ac050c0069003d81ff800f6086a003d820c800f60056003d82a2800f60ade003d820b800f60b46003d82f2800f608c2003d830e800f608da003d823c800f60c1e003d823b800f608e2003d8372800f608d6003d8234800f608ca003d8231800f608be003d8218800f60bd2003d82b9800f608e6003d823d800f60a86003d823e800f60902003d8242800f60cd6003d8248800f60c6e003d8252800f60952003d82ae800f60872003d8300800f6090e003d81f0800f6007a006d824c801b6068a006d826e801b60b8e006d8057801b6057e006d8016801b6079a0688801ec0ffc007b0527001ec0ce4007b049f001ec12ac007b04e7001ec138c007b0575001ec02fc007b003d0302400c6091600318301800c60c0e0031833b800c6067a003181a0800c6093200318255800c609c20031826e800c609be003180a4800c6039200318057800c60202003180b1800c60062006d826981812008f04210023c10e4008f06010023c1064008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4a90000c12b4000304b10000c15840003055b0000c129c000304a10000c001c0003041b0000c153c000300610000c125c0003049d0000c126c000304a30000c1834000304290000c00140003064d0000c120c000300030000c16dc000304b30000c183c000304750000c11bc000305850000c1504000305f70000c1524000304530000c18bc0003045d0000c1544000306e50000c11ac000304690000c1194000304630000c117c000306fb0000c0f0c0003000f0000c0074000306ab0000c104c000306c50000c1044000304390000c1804000304870000c122c000306030000c181c000306770000c00ac000304310000c157c0003055d0000c166c000304450000c1124000304550000c11440003) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5450000c1794000304610000c18740003046d0000c11cc000304790000c11ec000305430000c11f4000304810000c12140003066b0000c1244000306370000c12940003) (ReplayFast.packedGroup 0 0xc1064000305e90000c15cc0003))))))
def a15 : List (Nat × Nat) := [(0,0x1dc0c004f023c08003e), (24,0x1b1c4f02660b0053826c0f1074838019c0b605482040ea06f030814009e03e01b808003e00e), (30,0x9a84cc14809d04d81e20e907203201800bd05d02d015006f028013c08003e01c009803e008)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48b001ac180c006b0607001ac1834006b0483001ac19dc006b03db001ac157c006b055d001ac1824006b05af001ac10b4006b0075001ac01dc006b0051001ac008c006b03bd001ac0104006b0357001ac14f4006b028f001ac13bc006b0047001ac1564006b0565001ac13dc006b0169001a4011e0806004781ab8011e0a720047829e8011e086e0047821d8011e0832004782f48011e0ae6004782a28011e0bca004782308011e0c3a004782368011e08e60047823c8011e08f6004782a18011e08fa004782408011e090a004783358011e09220047831b8011e094a004782548011e095a004782af8011e095e004780aa8011e08520047832d8011e0866004783078011e0dca004782358011e08d2004782328011e08c60047822f8011e0872004781e58011e006a004780b68011e01e2004780778011e0572004780748011e01ca004782ce8011e057a004780668011e079a058e8020c0f54008300530020c0e640083034b0020c0ea4008303a70020c15c4008305190020c0e34008305330020c0914008304890020c12ac008306610020c096c0083013d0020c14240bfd00358201800d6095e003581ab800d602aa0035829e800d60a72003580b1800d6057200358261800d6057a003581e681a22006700110019c1064006705450019c1794006704610019c11e40067060f0019c11d40067046f0019c18bc0067045d0019c0f0c006704290019c00140067064d0019c15240067000f0019c0074006700070019c106c0067054f0019c1aac006700010019c0f8c006705e90019c15cc0067055b0019c129c006704a10019c18740067046d0019c11cc0067047b0019c150c0067047d0019c1204006704850019c19ac006704910019c0184006704970019c12740067049b0019c128c0067060d0019c120c006700030019c16dc006706370019c1294006704a90019c12b4006704b10019c1584006704b30019c00ac006706a90019c10cc006700530019c10ec006704310019c00cc006b0585001ac1504006b05f7001ac114c006b0551001ac1b94006b046b001ac11a4006b0465001ac118c006b045f001ac1bec006b0413001ac1044006b0439001ac1804006b0487001ac122c006b0603001ac181c006b0677001ac157c006b055d001ac103c006b03ad001ac0ec4006b0767001ac0114006b04ab001ac1084006b01d1001ac059c006b0169001ac05b4006b016f001ac07b4006b0425001ac005c006b0041001ac1054006b00a7001ac027c006b002d001ac1a44006b05af001ac10b4006b0075001ac01dc006b0079001ac0144006b0023001ac00d4008f04350023c1a0c008f05b10023c1394008f00db0080400d60832003582f4800d60ae6003582a2800d60bca00358230800d60c3a00358236800d608e60035823c800d608f6003582a1800d608fa00358240800d6090a00358335800d609220035831b800d6094a00358254800d6095a003582af800d6095e00358214800d60872003581f3800d606220035821b800d60cb6003580aa800d603d600358077800d6081200358271800d60b2e003580f0800d603ce059c8008c1064002305450008c1794002304610008c11e40023060f0008c11d40023046f0008c18bc0023045d0008c0f0c002304290008c00140023064d0008c15240023000f0008c0074002300070008c106c0023054f0008c1aac002300010008c0f8c002305e90008c15cc0023055b0008c129c002304a10008c18740023046d0008c11cc0023047b0008c150c0023047d0008c1204002304850008c19ac002304910008c0184002304970008c12740023049b0008c128c0023060d0008c120c002300030008c16dc002306370008c1294002304a90008c12b4002304b10008c1584002304b30008c00ac002306a90008c10cc002300530008c10ec002304310008c00cc002305850008c1504002305f70008c114c002305510008c1b940023046b0008c11a4002304650008c118c0023045f0008c1bec002304130008c1b14002304390008c1804002304870008c122c002306030008c181c002306770008c0f6c0023002f0008c0744002301670008c05a40023016f0008c010400230011001ac0dfc006b0381001ac0194006b0243001ac0984006b05b9001ac14bc051d001181e1800460836001182a7800460832001182a2800460852001182a480046002e0011823c800460c1e0011823a8004608de001182f28004608c200118355800460aa200118209800460d8a001182f4800460ae60011830e8004608da001182398004608f6001182a18004608fa0011824080046090a001183358004609220011831b80046094a0011825480046095a00118258800460ac2001182ad80046094e001182508004600c20011824b80046093a0011824d80046094600118306800460c9a00118241800460b6e00118259800460e12001181f1800460dca001182358004608d2001182328004608c60011822f800460822001182c2800460a82001182fb8004608a600118015800460862001182ae80046081e001181d8800460ece001182558004608420011821280046082a0011805380046013e00118016800460d22001182d780046002200358216800d6086a0035803b800d60b6200358341800d600460035806d800d609ca01008016c0034005b00630016c008c005b01cb0016c131c005b014503444004607ce001181e1800460836001182a7800460832001182a2800460852001182a480046002e001182a88004608f2001183078004608ea00118237800460bca00118230800460d5600118209800460d8a00118208800460b0a001182a0800460bee00118229800460c9a001181ed800460056001181ea800460b5e001181a180046085a001181c18004600ee0011803c800460046001181de800460022002d8327800b6048a002d812d800b60ace002d8158800b609e2002d828480b62002303e70008c10a40023065b0008c0d5c002301330008c0b74002302d70008c149c002303e50008c14540a1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd82f28003608c2000d8355800360bd2000d82b9800360c3a000d82368003608e6000d823d800360a86000d823e800360902000d8242800360cd6000d8248800360c6e000d8252800360952000d8256800360962000d82b0800360966000d82198003600a6000d821d800360b0a000d82a0800360bee000d8229800360aa2000d83728003608d6000d82348003608ca000d82318003608be000d837d800360c2a000d8209800360d8a000d81ed800360abe000d82cd80036088a000d82248003608aa000d822880036002e000d801a800360856000d812180036001a001581308005606a6001582dc8005604fe0015813e8005600460015814780056095e0015800a8006600320047829a8011e02aa004782268011e08b2004783328011e09ee004782fe808f2006b03c3001ac1064006b0545001ac10a4006b0549001ac1794006b0461001ac11e4006b060f001ac11d4006b046f001ac1614006b0541001ac17dc006b0453001ac1544006b06e5001ac11ac006b0469001ac1194006b0463001ac117c006b06fb001ac005c006b0403001ac1aac006b065b001ac10dc006b064d001ac0074006b05e9001ac15cc006b061d001ac11b4006b0473001ac11ec006b0543001ac11f4006b0481001ac1214006b066b001ac1244006b0637001ac1294006b04a9001ac12b4006b04b1001ac1584006b04b3001ac10cc006b0053001ac10ec006b0413001ac1b14006b0411001ac10e4006b0601001ac121c006b) (ReplayFast.packedGroup 1 0xd821b800360832000d82a2800360786000d8214800360c9a000d82a480036003a000d823c800360c1e000d823a8003608de))))
def a16 : List (Nat × Nat) := [(6,0x69422010007703b41d00cc06002f815e0a004781f80a004802000e803e016), (8,0x1dc0d0060027811e040), (22,0xb4c17808803e012008003c81d80c205001c00c4052025010006c02200e), (25,0x2020ee060027811e040), (32,0x4f025612404001fe0fd07883b81da0e8072031017c0bb05802bc1520a204401f80c2048)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := ReplayFast.packedGroup 2 0x15800a800660082001982758006604a20566800ac1064002b0545000ac1794002b0461000ac11e4002b060f000ac11d4002b046f000ac1614002b0541000ac17dc002b0429000ac1524002b0453000ac10dc002b042d000ac006c002b0403000ac0f6c002b0357000ac019c002b053d000ac0944051d
def a17 : List (Nat × Nat) := [(10,0x13c09584901600a604001fe0f107703b41d00e407003301880c005f02ec1600af05602a414a0a2047821010207e03781840bc050024010005c020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<952 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<952 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<952 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<952 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<952 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<952 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<952 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<952 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<952 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<952 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<952 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<952 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<952 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<952 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<952 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<952 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<952 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<952 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<952 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<952 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<952 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<952 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<952 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<952 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<952 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<952 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<952 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<952 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<952 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<952 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<952 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<952 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<952 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<952 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<952 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<952 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<952 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<952 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<952 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<952 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<952 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<952 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<952 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<952 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<952 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<952 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<952 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<952 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<952 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<952 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<952 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<952 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<952 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<952 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<952 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 31, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<952 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3551) : outRef i%2≠0 → outRef i/2<952 ∧ newAt (outRef i/2)=i := by
  by_cases he0_28 : i<1792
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
      · by_cases he21_24 : i<1536
        · by_cases he21_22 : i<1408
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
  · by_cases he28_42 : i<2688
    · by_cases he28_35 : i<2240
      · by_cases he28_31 : i<1984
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
    · by_cases he42_49 : i<3136
      · by_cases he42_45 : i<2880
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3551 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3551 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3551 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3551 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3551 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3551 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3551 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3551 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3551 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3551 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3551 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3551 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3551 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3551 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 56, newAt (896+i.val)<3551 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<952) : newAt i<3551 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_7 : i<448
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
