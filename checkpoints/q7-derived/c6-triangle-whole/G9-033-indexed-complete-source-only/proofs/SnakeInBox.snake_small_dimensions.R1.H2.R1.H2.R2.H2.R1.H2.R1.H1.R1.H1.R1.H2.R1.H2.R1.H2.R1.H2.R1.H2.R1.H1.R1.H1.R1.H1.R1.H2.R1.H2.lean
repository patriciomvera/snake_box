import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x4b420a2f10bb103a0bd82e28259033c0ce0944250032cbc32e7c0672f5cb89083004508080422ef4ba92e20bb02e7805b017005d039806201780802e1c006001c008028000900f803c00ec0c500dc0c12e18104040c0ff03f80b602d40b402c4b850224088021008300a00270098020 else (if page < 2 then 0x3b00eb0d3810c0d2410a0d20b8e029c0a902a80d90f340d703543c803503c72fb0bc62eccba101a833401b806c0d140910cf808f0cf4b8d005431300580170ddc0500dc004e0dbcbda2e3034f0d183412f64b8b061821c062018707101ca0734bf92facbc52ec8ba004a412a07d8134 else 0x2f7452009a026909ec40309d850a09e44012f282480efc24b0928249098425c2f70b901390220088423d0ecc23613002390ec4c442f241f70d941fa07e41f80cd8bdb2e3c460063418e07a01e710d81e50ea41da3008bfa2f20bb52e884370508363050c14e05181442f1cbb403a4335)) else (if page < 5 then (if page < 4 then 0x7c01eb17181ef1710c632ee0ba61638158056415d056c15a2f34bb72e9457b03b40ee03c40ef03c0be02e50bcc2e905cb15e806f01c007101cc0720264bdf2e4cbde2e48c733198c4630ecc293014bfb2fb4bcb2ed8ba30b8c44c0ba42e80b982e4138445f2e444110a3428a0a242ce else 0xbc42f00bbccb62e606100a482930b542d80b6869632d4be32e5c5ea09a826c09ac27d32a4ca231d8c4a3028bd00930cb42e585ac08902260894ca83218c693024bcf2e9c1fb3270c933200c7c31b8c5a30d0c223068bf62fa4be22f08bbf2eb4b952f845a8065819707d01ee07b41f1) else (if page < 6 then 0x1110446334c3e60f783df101840510307023334cc432b0c893138bba0f00cd232e0b9a0e483870e203bb0ee4ccc32acc883134bd20da0ccb3130c0c3328cc83308cb732ccc9e3250c903204c7d31bcc5c30d4c233070bf72fa8be42eb8b99330ccbe302cbfc2fb8bd12ee46450bb82f3 else 0x32f0be72e7469013d04f213cc50e3380cdc3368cc0322c68013644d713504d61354cd632ecbe619c84ae12a04a93354cba2f94b9c122448c122848b1db8cdf336ccd93314cbf3228c4f2ff4bef2f4cba81154454114c452197046c19686541bd86571c3ccd432e4b9b184c41c105c418))) else (if page < 10 then (if page < 8 then 0x256422920f41b706e01b906f41bb06e815f058016105888e720c40f603dc0f803e40fa02c007601dc07801e486a0074cd832f46b1150053f14f855c1574561157856215985633388cdd331ccc13190bff2fc0bbb1aa852d14b052b14a85293384cc63230bfe1a7451714585151450cd7 else (if page < 9 then 0x29dc931296848d2970456116c45711684591160908242c9fc2800a2510c042810b042b10a43ef0fd43f00fcc3f10fc83c10f143c20f0c3c4227c39c0e8839d0e789d10da436d0da836b279c7fd0ce03390ce83610d8035e0bd02f50be02f623f48fc24049000aa82b50ac42ae0aac26d else 0x17f05f617dc5f917e0afb2bd0af317085ba16ec5bc16f85bd2b14ada2b4cad21548558155c555155055314b853314c853114c052f2630a3c29e8a3b29e4518147051b146451a2a64506141050214005012584a5e13684de13744db13709432824a7d12dc4bd12ec4b812e84b924bc9f2)) else (if page < 12 then (if page < 11 then 0x28d0b0d1bfc6f11bc06ed1bb86ef2838a0c28446e21b406c71b006c41b0c6c21b049a4269c9a226a49a52c6497d2c2897c2c2497b2cf0b081a4494b2bb49492bb0b282bac6731930647192064b1928649245091324589112b90b102448ae52c0863318b062f18b862d23dc8f223e48f5 else 0x1ef07bb2ae4aba2d44abb2d48b532b04b552b08b562decb821edc7b61ed07b31ec87b12ad4ab42ad8ab71e887a11e8079f2d18b452d1cb732d00aa02d04b701e2c78a1e247861e207872a34b362a30b352da4b2e2cbcb651dc0b711c7871d1c6871b291870e1c347091c2870c28c0a2e) else (if page < 13 then 0x33b8cec2df076c2de07452ae055a2954473272833b1f087b91e907961e3c7791c987151c206fd1bb06dc1b3c6b01aa469c1a3c67e197864418385e817505a714f4528144c4ed134049f11b844a10383d60ef03820c3c2de0a10267091c21b07d4184045c0e3026c05a1f007bf1ef87bd else 0x13dc4f613d44f113bc4ee12d04b212c04af108041f107441b1058415104c4120fb03eb0fa43e80f9c3e50f8c3e00f743da0f603d70e603970e4c3910e3c38b0e243860e143840e0c6c518c85c00a6828f0a3828b0a2028606881a1068019f067819d06541940648190063c1c0062c733)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x33cc7c13560d573558d3a1c7cd5534d86f23550d533548d513540d4f34905d934845943538d2014d0d1f1478d4d345c472345845c3530d4b3528d493520d473518cf7058c77a1d887601ca47281c9c6b71ad86b319a8669199866517c45f017b45ec16cc5b216c45af16b85aa13e84f8 else (if page < 16 then 0x17f8d2235ecd7a170cd7735d8d1d35d4d74141cd1b35ccd7212f8d1835c4d701238d1335bcd6e10c8d1035b4d6c0fdcd0d35acd6a0e90d0a35a4d0935a031a340cd673408d6635942b933f8d6433f4d63358826f33eccfa3584d6008b4cf83570d5b0704cf633d4d5a02bccf4356401c else 0x11c03f00e802b00a402f1ee0d4236607a33500d97365878c34f8d9534f4d9434f0d9334ecd92364474434e4d9034e0d8f34dcd8e1c00d3534d0d8d34ccd8c362c6e334c8d313624d881b44d2f361cd861b20d2d3614d841a48d2b360cd8219d0d2a34a4d2735fcd7e18d0d2535f4d7c)) else (if page < 19 then (if page < 18 then 0x2058811203c84320bc80e12107611d7c75e0f505e61c0438016946e90dfc6e40d7035b0d6831909985e409946971a4c21919e45a219a05891990662197c0ab02b8019006c3160c5c3180c8431e0c6c27c042025509500a202900a608f808d0818012004c201005028009080d002e8053 else 0x27e4ae12b7cb61277c9e227849e02d889c62d68b572bf8b3e2598b3d2bf0ade2ca4b2a17685d517585d717605951640591164859327109c327089c125b48b822dc954093424f0938948250093e21a491f07f01fd08001ff25c481424ec8a0223c88d2230889220083920dc833208c818) else (if page < 20 then 0xbdc20e10500751e044c8125875d1e507931e487901e447761dd07731dc477226fc9b411bc47011c454d26bc13a03d04a0019462529b04a2104042200c40410500d44350cd4134fcd451f108b606f0a7b1b74a7233b45b8078c36617e87e02d789c935e4d78357cd5d2890b012dbcb6d else 0xc013f004400f161c582027009d02785800c40312001480d08740030c448562a6856429f84c926545f5234400c06f800e0cdc581007c0a502b02c806d0784028c21e06d81352668d0800d499b04e025a02848e104c056504dc164207c90215444fe13f481e21f854e0a9c2ea1aac25b))) else (if page < 24 then (if page < 22 then 0x1a786a01a7c57d2d2c7f529947671d98cef33c80011df49b0153016c26d47aa1e7089904884ad073007b00402e71e784821204822077440910346e00ef8b830d9c01e1ce083029d490c1ec00db26c481c26f81b50b801b2140c55027f8022270015c28c839a10b819121fc9b233c0427 else (if page < 23 then 0x36287752a8ccf1062418a1f8c423264c78e17fcd01203060016e45f4189c6bc1844b122648d0c0ad07a70acc2b234c0d153448d0f3418d0e3450d043444cff34007fa2660769342cd283498d233478d1c34b067134b86603464d1a1a146821a106811a846a22c98cfc33e4b131a0c57c else 0x15185422018549155822a05f814d1eb07a8076439f1ebc6e11124799151c5441e0080b0ae07e108f0805200462a109863110cc42d02a0821189075104782a902f85f21f7c79d261026e06cc80a06a01c706643f806b071901987f307081a70468131017c8071afc22805e01c60660d07)) else (if page < 26 then (if page < 25 then 0x17f42a80abcd051af47c31f2038e2bb858d0e940e706983a71aec21f03001bf008454f2c1c147089c04a2a144831b7c12f0b9414b02fc13604cc12336047a605302a0152c6b20d64390152054a053c73c1ad47f10d5812419fc0e51ffc3e41b187c92cb051d04a036412c44f91514541 else 0x299811b08ac6be03ec03200cc0e413fc83425c871c02f41181ed406007442a5246c7fe25e878524e0299054c2951f1422c00d0002055c13b074813c0bac02402c800d072c5b50a8407a16fc46105bc1b00c5435d0ad846213809fb163c43119bc82e27e850807f8036018c4240370743) else (if page < 27 then 0x2c6072a05481391bf8120049c11f049415023348ce261477f1e087c706908001f707da18a41aa1f4806418547d31f287d118987ce1f3c717150c2a404f44340e502ac10a87cb0a50151008c2a31f5c2a20ac09ac1f347cc18ac2ad186c7de04643a004c814a01843bd05042dd2a5c91c else 0x366471604b82df055809f0afc44b11340180b841d615647d61d2c7c60db00ca08ec7ec1f9c1d30de861e187061d233c7ba1f542ec18886211ea46b918a08522d28620186861f1e6c70b01a07f00788802298c1a506ac7d023281a904707ab26ac7ad04742f216d872c)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x5b42220464390034c25c0054d4b20f4d4b352cd4b352c0860474034096c014352cd4b00006d8096825900280d500dc07a01ec07c045c08101f4137004c0050018007030c008012c06801080fa0170199004895708087c61a7c204169415903500111df07941d401531f1c7a21264036 else (if page < 2 then 0x4901231fb4d4b054858b352c01903280cb033013d0fc87ef0c8cd4b12a8d4b0220d4b035c039023c38d024c0911e6033522d4788056801800b435500b802f352cd4b0a2c77d352c25e005cd4b352cd4b0974016071025607181c5055820a080c11a021cd4b035803805a416b08b0170 else 0x984baf0af42be064c15b352c8dd0574d4b352c296109429a0a6029713cc15c098001b352c26f09c4a3a059ca531f38d4b352cd4b352c22d0f1823008bc22e0e3c25f0068d4b072c1cc352c2080c9cd4b352c20f352c11b352c0d900e845106143c406181900624187352c0d8048438e)) else (if page < 5 then (if page < 4 then 0x2ea0d4b17480ec060c238037003e174c19b06701a0067819d352c0db00f45c0049412604a412704a0264007cd4b00f017716fc09402540960260097352c26300782620074166352cd4b1f40d4b352c11c0224d4b036803b0cac4b20ccc3310cb832c2eb8082007047d0b942e20b8430d else 0xcf033b0ce868500880ef0ba82eb05d417b133c3361a1026600846210afc2c10b004cd0a8029f0a7829d0a7029b0a6468300805f009cc27509d023508d023308c823103742a11a086811a0067f19f867d19f067b19e867919e025819dc67619d400c09945e807501d517f4d4b193854f) else (if page < 6 then 0x352cd4b0dac454112c44c05e8d4b352c33210a439510a0427109808b009036a1a180230ff83f30fd053c17083cd10ac3cb0f283c90f303930e483910da43680d9c3590d983650d903630d883610d8035f0d7835d0d7035b0d6825712000100a8c23617a811f0228b1303786610ce433d else 0x1a2c68a09a46b8152c549152846f10b03d00f3c239352c6ad14cc53214b853014bc36e1a242681a8050c141c5060db4688099c02613944e813984e724fc42a0f383940a88237352c191047808c352c03f17a41742a78d4b01041151704d4b352c1962a9036c1a1c025352c4891210485))) else (if page < 10 then (if page < 8 then 0x260486009dc85a216c85c234c85f217480a202c80c20342ee073c12e04bc13004c4132228c09b027009d02784522084af5254c6d31614584160c7a31e04d4b009cd4b352c74e2064abf2b385c624d88ee13383701b3457815dc57615d457410b42a4352c1201b10568159c566159436f else (if page < 9 then 0x2800d4b1dd0a65352c9542a7495531acd3c25587321ec0867246c4912a0c917247491a24608d829908d923708da236c42e10c842f10c04312320862298c86521a46ac0f443d50f483d3352ca480e583970e60d4b352cd4b2540951269c9521f202761f641e3241c980243c90b24208d6 else 0x2e908de237c8e32384d4b352cd4b2e8c86c21b486e21c486f0facd4b352cd4b165859c166c59916605972838aeb284ca112840a0f244c7f8352c40528ac9ee2b4c9f127bc9f0352cabd27449ce27309cd352cd4b26a8aa026b89ab26b053a352cd4b2608a8426189832614984352c911)) else (if page < 12 then (if page < 11 then 0x352c1092af8bca2a94aa12a88aa3352cd4b352ca852998c0528c8a3728d8a3428ccd4b352cd4b352cd4b1eb0d32352cd4b352c6d5352cd4b2748d4b148c1db00ccd4b352c9872f20958256495c256c95a24101d618a81e51cf46de0788d4b352cbb524889272498925352cd4b352c0d2 else 0x2e4cb921b507f91d0496f25943372d10d4b2da4d4b1d60d3130e4b892e1cb862e14b84352cd4b352cd4b30c4b762dd0b7334c01a21e40d4b352cd4b352cd4b3078b502d3cb4c1dfcb4d1e4868e352c68c352cd4b352cd4b352c3fc2fecaf12bb8aef1e70bed2b64ad52b58ad8352cd4b) else (if page < 13 then 0x9a81f00b081f1319c7492e5c59e352cd4b352cd4b352cd4b352cd4b1b68d4b352cd4b352cd4b352cd4b352c5fa352cd4b352cd4b352c02921c80d11f68032352cd4b1e54d4b352c0c112fcd4b352cd4b0580d4b352c154235c0c8352cd4b055cd4b352c206352cd4b3100b962e54b94 else 0x352cd4b1ba4326352cd4b352cd4b05f0d4b352cd4b352c6ea352cd4b352cd4b1a34d4b352cd4b352c5fe352cd4b352cd4b352cd4b352cd4b352c62f155cd4b352cd4b352cd4b352c1c814582dc352c3710ca4d4b352cd4b352cd4b352cd4b09e0d4b352cd4b352cd4b352c330156805f)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x17b4d3f13fc37334dc2da2bc037234d89f2145cd3b09ac27934f44eb34d09f40b0c9f334d426c2d7c27a2d74b611c18b5e30a45d415e456912c4d2f34b8d2d11ec47c1c94d4b352cd4b352cd4b352c49734e4461352cd4b352c0df34e8d4b352c3ed352cd4b352cd4b0fb840a352cd4b else (if page < 16 then 0x26c89af207cbb627d489d274cbec22848a2228089f2850494226881320509b1202481c1e6481a2074d4a24a0bdb1d94d491d90766352c72d1be871335206f91c486fc17fcd3e15606fb12584ea13a440911807a0102c45f34e06eb0b6c2c41e246e01b846b935106a1193c65018c0d43 else 0x352c05e016cd4b352c86b20bca2e0334bf3273c85920c08ad16540c900a823a03140c000b002b030839d0e7c03000108c903384d1000839e0d5c358164409f20589902cf0462352caed287c62c352c64d2c50af6033c89e20605cc171cb3b2ce0b392ce85c5352c81730509892f249b0)) else (if page < 19 then (if page < 18 then 0x165084a031082217541c7352cb4b0034d4b352c0c616a8d4b2350d4b352cd4b352cd4b352c90c352c994352cd4b05f81fc05c4d4b24549e624488b81e9c5000f508761fdc7f52e20921243490a352c628352c83f352c9ca2414ad73104d4b352cb66242490e3068d4b352cd4b352cd4b else 0x352c3c7352cd4b352cd4b352cd4b352c870352cd4b352c9141f7cd4b03b4d4b352cd4b1e1c97e25fc18a0cb4a6e1f80784166891e1d442f91fd8d4b352cd4b20ccd4b164c7f31e5c831352cd4b352cd4b26f481220808401eb8873352c832352cd4b352cd4b352cd4b352cd4b352cb81) else (if page < 20 then 0x1f1024812047b41eec7af1e788101e2c1eb24807ab2c881f70a24b701ea4475352c590109019f14888981e14178352cd4b02108ef0cbc52102682fc05cc0350cd080f03e47d82c80a95352c8340434d4b247cd4b2864a1a08601840ef87db26e491927e07e21ecc9c9352cb1c1fc8d4b else 0x7e43c81618158059415507d81fd1ee81951ec41ed07b87c51f0464a1ed40501fd0d4b1d489020be8903090c6c50460d4b05b81921e7455022bcad407b08992620d4b21784df0c906401e587b802802af0a203e216287b904307e827b407f085c3fa1f087b21f5c5921fac04f1fa42b0))) else (if page < 24 then (if page < 22 then 0x29d8a0d163c58e0bc4d4b1634d4b161cb3601747be03ac08d352c209058cd4b123c18f063816105a007e352c162045808501a40ee08143c507c8040081c7c005bc64803807a6352c1761ea850f1c8c080352c0830ca019a060449a06001e41cc02ec352c19429245f81edc18d190c7ad else (if page < 23 then 0x352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b24d417905fc17d05444660ee83b705c8838352c4981624d4b162058c else 0x352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b)) else (if page < 26 then (if page < 25 then 0x352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b else 0x352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b) else (if page < 27 then 0x352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b else 0x352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b352cd4b)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x23c09e02f00f804001f00b003af807c0360178e84463a10b8e02700b803c010007403400c8d845636103b603b00f806ed807c03600bec03e01b005db00f8074037d807c03a01bf807403600b8c8446321078c02600b0038010006402c0088b84562e103ae03700f805f700f805c00fb807c032017f806402e0078a84362a1098a840e2210b88841e20090018008002200e006002220090028008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c004001100700222009002800c004001100600228804401a00987840e1c08e017007802000f005001a1c08e027007802000f005001a1c08e02700b802000f005001a1c08e02700b803c010007802a1c08e02700b803c00f005001a780bc01e0079e01f007801ef00f803c00f7807c01e00bf804401e007f804401e00b86840e8813402200d9a02d00880366807402200db403a011006cd00880340176804401a00be804401a00b85022809402a00d003801800b84840e8812402200992029008802648064022009a4032011004c9008802400f48044012007c804401200783021808c02600b0038010007,0xd4a0ce60cb80ca20c8c0c280c120bfc0bce0ba00b730b450b180aec0ad60ac00a5c0a460a300a0209d509a8097c09660950093a0924090e08aa084607e2077e071a06b606880672060e05aa054604e2047e0450042203f503c8039c0370035a032c02fe02d002a302750248021c01b801a201740146011800eb00bd009000640000) else (if page < 2 then (0x9602b00d803c01800b405400c9602b00d803c01800b404800cda03d0168097d016809401bb405a02b012da02b0128037d01680ac04b2b081ca815406a01700b00560220054a815406a01d00b00560220054a815406a01d00b80560220056b01d80ac017ac07602f015f602f015802fb01680ac017ac05e02d015de02d015802fb01780b40572908cca422329085ca420f2805400e006002901300900112805401a007003001480980492805401a007003001480980112805401a00700300148090011a4072029012f20290128027480a404e025a404e025004f202901380964e10393029806c02e014009c0440069302980cc03601700a004e0229302980cc036014009c0440069302980cc036017009c044006ce037017809f7017809c00f9c05e029013de029013801f701780a404f2508ac942074a0650168096940ca029012d280b40520259084564210390028008002100f00700300109002800c004001080780380189002800c004001080780300109002800c004001080700300108202100c80470808403a0118202100f80463e11d8f84663e1118f842e3e1078f027807c02000f806802c00e8f02780bc02000f806802c00e8f02780bc03e010007c0340168f02780bc03e010007c03400e,0xe7c0e180db40d860d590d2b0cfe0cd10cbb0c570bf30b8f0b610b330b060ad90aab0a7e0a510a3b0a250a0f09f90995093108cd0869083b080e07e007b307860770070c06a8064405e005b205850557052a04fd04e704d104a204730444042e041803b4035002ec0288025a022c01fe01e801d201bc01a60190012c00c800640000) else (0x4f422b0207d02080f6780bc03e00f40740340160072780bc03e010007a0340160073e810407a01dfa04101e80b6080f405a01dfa04101e80ee080f407601d8203d01d80b6761119d02e807c03c01d80c805401a9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401a9d02e80f403e01e00ec05401a9d02e80f403e01d80c805401af603b019806fb01980ac0373908ace42070207902080e6700b802000e406c0340140062700b803c00e406c0340140063c8104072019f204101c80a6080e4052019f204101c80de080e406e0198203901b80a66e12f9b84466c0b601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037019005a6c0b603b00f8070037013005a6c0b603b00f806e032013005a680b403a00f007003501900926611599840e040e2041018cc016004001880b80580280084c016007002000c405c0280087102080c4023c406202f008f102080c405f0406202f008f101880bc053880bc05201197847e5e11d9784465e10b97841f881bc06202f9702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00e9684465a10b9602b007803001680a804800c9602b00d803c01800b4054024,0xf5f0f490f1a0eb60e520e240df60dc80d9a0d6c0d3e0d280cc40c600bfc0b980b340b060ad90ac30aad0a7e0a1a09b60988095a092c08fe08d008a2088c0876081207ae074a06e60682061e060805f205c3055f04fb04cd049f04710443041503e803d203bc03a60390037a034c02e80284022001bc015800f400de00c800640000))) else (if page < 5 then (if page < 4 then (0x30814409a011a204d02480478814409a049a204f02680468813c09a049a784d69e10ba7841e9c0ce03701780a004f025011a9c0ce02f014009e04a023003a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003a9c0ce037017809e04a023003a9a111a6842e9a107a603300d805c0280134094044a603300b8050026812808800ca603300d8050026812808800ca603300d805c028013409400ca603300d805c026812808800ca603300d805c028013408800ca5845696103a4844692107e20690288126900c803401600a00490230112900c802c01400920460220022900c803401400920460220022900c803401600920460220022900c803401600a00490230022900c803401600a00490220022c8144092009a384568e103a284568a103a084ee82137a084be8212da084a68211fa0847682119a084468210ba0841e800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407c03c01c0082800c0040010407c03c0180082800c0040010407c0380180082800c0040010407803801800820408203d01ce0810407e0319f840e7c0be03f010007e03a01b00ba7c0be03f010007e03a01b007a7c0be03f010007e03a017007a7c0be03f00fc074036017007bf80fc07601f,0xefa0ecc0e9e0e700e420e140dfe0de80dd20d6e0d0a0ca60c420bde0b7a0b640b4e0b380ad40a700a0c09a8094408e008ca08b4089e0888085a07f60792072e06ca0666060205d405be05a80592057c05660550053a0524050e04f804e204cc04b604a0048a042603c2035e02fa02960232020301d401be015a00f60092002e0000) else (0x2c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280082be153af840ebc0de03f01800be05a02b013abc0de030017c0b4056027007abc0de03f017c0b4056027007af816c09e01fc205f02b807f0817c0b601ffe06102f816eba153ae8456ba103ae03700f806002e81680a804cae03700c005d02d015009801cae03700f806002e81680a801cae03700f805d02d015009801cba05b0268076b614fad8536b613bad84beb611fad8446b40da03d01780b805b025006ab2153ac840eb00d803c01800b205602a0122b00d803001640ac0540240062b00d803c01800b205602a0062b00d803c01640ac0540240062ae14fab8506ae137ab847eae111ab841eac0d603b01780b0057023005aa614ba9851ea613fa984f6a6139a984cea612ba9849ea6125a9846ea6117a98456a610fa98436a6109a9840ea2115a803400e00600288138098048a803400c00510270130090010a803400e00600288130090010e2061028804788144092011c205102480478814409a011,0xc220bbe0b5a0af60ae00aca0a660a02099e09700942091408e608d008ba08a4084007dc0778071406e606d006ba06a4068e0678066205fe05e805d2056e050a04a60442042c0416040003ea03d403be035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e40180011c00b8008a005c002e0000)) else (if page < 6 then (0x3881bc0ce02fe206f03580beda163b603b00f807003681a80c802cb603b00e006d035019009802cb603b00f806d035019009802cfa06d02680b7881b409a02dfa07103680b7e81c40da06bb58586d615bb5853ed6141b584bed610bb503a80f406e03601ac09402ab4858ed2153b4840ed00e803c01c00d206603200a2d00e803801a40cc06402400a2d00e803c01a40cc06402400a3c81c40d2029e206903380a6ce161b3853ece141b384bece111b303980ec06e034019c08c026b28586ca12fb2847ec615fb18576c6159b1854ec6151b1852ec6147b18516c613fb184f6c6139b184cec612bb1849ec6125b1846ec6117b18456c6109b1840ec215bb0855ec211fb08476c2119b08446c210bb0038010006102f01700b0050b003800c205e02e01600a0020b0038010006102f01700b0020,0x99a096c093e092808c4086007fc07ce07a007720744072e0718070206ec06d606c0065c06460630061a05b6055204ee04c00492047c04660450043a042403c003aa0394037e03680352033c0326031002fa02e402ce02b802a2028c02760260024a0234021e020801f201dc01c601b0019a0184016e01580142012c00c800640000) else (0x2f6153bd8456f6103bd03e80fc07c03d81c80d405abd03e80fc07c03d81c80b403abd03e80f807b03901a80b403abd03e80fc07b03901a80b403afa07b02d80eef216bbc859ef2165bc855ef2141bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038bb858eee153bb8456ec0f603f01e00ee072033015aec0f603f01e00ee07203300daec0f603c01dc0e406602b00daec0f603f01dc0e406602b00daea163ba854eea115ba840ee807c03c01d40e406402a00d2e80f403e01e00ea07202a00d2e80f403c01d40e406402a00d2e80f403e01d40e406402a00d3d40fa07903adc42d7710b3dc42cb710addc42af710a0dc425f7108edc423371088dc420f7007802000e206e03601a00617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061e20810388147c40e206f018c081c40de051e206f0348146040e206f034f103781b40a30207103781b6de163b7854ede103b703b80fc07003781a80cc04eb703b80fc07003781a80cc02eb703b80e006f035019809c02eb703b80fc06f035019809c02e,0xe4a0e340e1e0e080da40d400cdc0c780c4a0c340c1e0c080bf20bdc0b780b140ab00a4c09e80984096e0958094208de087a081607b2079c07860770075a06f60692062e05ca059b0585056f05590543052d0517050104eb04d504bf04a9044503e1037d031902ea02bb028c025e022f020101d201bc01a60190012c00c800640000)))) else (if page < 10 then (if page < 8 then (0x2fc17609f04dec02e014009904b0220031ae09904b821ec01400910470230110010d0050024411c08c0440043401600910470230110010d0058028012208e0460043401600a00488238110010d0058028012208c0440042b813c090047822810c00ece04f024011e08a043003b3815c090047822810c00ece057027811e08a043003b3c15e09f047d7824411e087ac04e024011a08a042003330138090046822810800ccc056024011a08a04200333015809c046822810800ccc056027012008d04200332815409a047023011600aa804c02401120860420023201300900448218108008c805402401120860420023201500980480224108008c905482641138c0a604b02381100870036042c7810a9e0020008103f01f00f007003060020008103f01f00f006002060020008103f01e00e006002060020008103e01e00e00600204081c40c20418103c8184083020790388106040fa061020c081f40e20418103e81e40830207f0388106fe16bbf859efe15bbf855efe135bf8476fe119bf842efc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fafa16bbe856efa141be8476f80fc04001f40f40740360172f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f2f6163,0x10be108f1039100a0fb40f5e0f080eb20e5c0e060db00d5a0d040cae0c7f0c500bfa0ba40b4e0af80aa20a4c09f609a0094a08f408c5086f0859084307df077b071706b306840655062605f705c80599056a0554053e0528051204fc04e604d004ba045603f2038e032a02c60262024c02360220020a01a6014200de007a00160000) else (if page < 9 then (0x7b82fc1720b7bf05c82dc12f7e0b905b82cfd01780b805a82c8148034bf05d82dc167800b105702b01500900187803001620ae05602a0061e00b105702b01500900187803001620ae0560240061e00c005882b81500900187803001620ac0540240061e20b10548247c41620ad048e082c415a0a9f105882bc153820b105782b7b817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bbb817c0af055029811c02ebc05802b41540a404600b3b01780b005682a814802cec05802b41540a404600b3b01780b005682a811802cec05e02b41540a404600b3b01780b0056829011802cba05702b01560a204500aba81740ae05602ac14402aea05702b01560a204500aba81740ac055828811402aea05d02b81560a204500abac1760ab045dc02c01520a60520220051d00b805802a414c0a40147402e01520a60520220051d00b805802a414c0880147482c41520a5b605702a014e0a2043009b9816c0ae054029c144026e605702a014e0a2043009b9816c0a8053828810c026e705b82a414fc80b405602a014a0a20425a02b01500a50510210049c80b405402941440840127202d01580a50510210049ca0ad0528097941520a5012d682a414a025c0050827813809804800838014209e04e0260120020e0060028413c09c04c0083801800a104e0260120020e10508264123820a104c82478414209f048e0828413e091de050027c134096047007b7817c0a004f826812c01ede05f028013e09a047007b7817c0a004f825811c01ede05f027c134096047007b701780a004e826811801c,0x129b126c123d120e11b81189113310dd108710310fdb0f850f560f270ef80ec90e9a0e440dee0d980d420cec0c960c400bea0b940b3e0ae80a920a3c09e60990093a090b08b5085f080907b30784072e06d80682062c05fd05a7055104fb04a504760447041803c2036c031602c0029102620233020401ae0158010200ac00560000) else (0x1d80dc06803341940c40266e034019a0ca0620230099d80d0066832818808c0267603701a00cd0650230099d80dc068033418808c02675836c19e0cbeb0678334197b60cf066832fa01b00d00648318188048d8068032418c0c40440123a01a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e806c03401920c40440123641920c7062f3835c19e0c7e7067832418fae0cf064831f0417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b80500102000c105f02f01600a00204001820be05c02c01400408003041780b80580280081800bf05d02d815c09e01f7f030017e0ba05b02b807dfc0c005f82e816c09e01f7f030017e0ba057027807dfc0c005f82d815c09e01f7f02fc1740b6057027807dfe0bf05b827ffc17e0b7057ff82fc1760b7c105f82dc15f820bf05d82df0017a0ba05a02b013803cfc06002f41740b405600f3f01800bd05d02d013803cfc05e82e81680ac04e00f3f01800bd05a02b013803cff07d82fc177f40be05e02ec1640aa01d7d02f81780bb0590268075f40be05e02ec15409a01d7d02f01760b20550268075f40be05d82c815409a01d5f82ec16609bbf05e82ec167800b905b02d015009801c7c03001720b605a02a0071f00c005c82d816809801c7c02e416c0b40540260071f00c005c82d015009801c7c82e4152099f905c82dc153fe0f705f82def81700b7059029812c036f605f02e016e0b205300dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f605f02dc1640a604b00dafc16e0b304bdf82dc1660a7,0x1279122311cd1177112110cb109c106d103e0fe80f920f3c0ee60e900e3a0e0b0ddc0dad0d7e0d280cd10c7a0c230bcc0b750b1f0ac90a730a1d09c709710942091308e408b50886083007da0784072e06d806a9065305fd05a7055104fb04cc049d044703f1039b034502ef02c002910262020c01b60160010a00b4005e002f0000))) else (if page < 12 then (if page < 11 then (0x1fa0ed07582b7f41da0eb066fd03b81d80eb06502a80d5f00f007483981c80c80347c03c01d20e607202a00d1e00e907303901900a80347c03a41cc0e406402a00d1f00f007483901900a80347c83a41920a9e90738324153f20e907382a7d81dc0e8073831814c066f407603a01ca0c40520192000e106f03701b00d00307083781b80d806802800c10007083781b80d80500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c1010708344143010708364143c20d90688286020e106e8287841ba0d9050f083741b20d1fd070837413bfa0e106e8337f41ba0db04efe83741b60cde106e836c13bfa0e106e836f841ba0db066fd03781b80db06502680b5f20d90648267e41c20d9064ec835c192099f906c835c193f20e106c835f841b20d7064fb03781b00d706302580ade00e006883381980c802870034419c0cc06402400a1e00d106703301900900287803801a20ce06602400a1e00e006883381900900287803801a20cc06402400a1e20d10648247841a20c9048f0834419a091d10668324123e20d10668327c41c20d1067e8833c192091e1068833c193c20d10678337b81bc0d0067832818c04ede068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bb81bc0cf065031811c04eef067832c11f9e0cb063823fbc1a20cf047e8833c19608f,0xfe50fb60f870f310edb0e850e2f0dd90d830d540d250cf60ca00c4a0bf30b9d0b460aef0a980a410a1109e109b209820953092408f508c6089708680839080a07db07850756072706f806c9069a066b061505bf0569051304bd0467041103e203b303840355032602f702c80299026a021401be0168011200bc008d005e002f0000) else (0x8083f81f00f007003001010107e03e01e00e00600202020f10708306020f90708306020f90788386020fd0708306020fd0788386020ff0788386020ff07c8306020ff07c8386020ff07e8306020ff07e8386020ff07e83c6020ff07e83e6000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fdfe0fb07b82fe020ff07782fe020ff07b82fe020ff07d82fe000fd07d03d01d80dc03e4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f2020fd0768377f41f60ed06efe83ec1ea0ddfd07d83d41dbfe0fb075836ffc1fa0fb05dff83f41f60dbff07e83ec1d70007c83d81e80e806c01e2000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f407403601700788083e41b20b98083e41d20d9f907b8364173f20f70748367e41ee0f5074ff83dc1ce0d7ff07c83dc1affe0f907b839ff41f20f503ac041e20ef076ff03c01de0ea07303380ddfc0f007783a81cc0ae0377803bc1d40e606702b80ddfc0ef075039819c0ae0377f83c41de0affc07803b41d40e406601b3f01e00ed075039015806cf007683a81c80cc05601b3f01da0ea072033015806cfc07803b41c80cc05601b3f41da0cd056f683ac19a0ad,0x10000fa90f520f220ef20ec20e920e620e320e020dd20da20d720d420d120cbb0c640c0d0bb60b5f0b090ada0aaa0a7a0a4a09f3099c094508ee08be088f08600831080207d307a40775071e06c70670061a05c3056c053c050c04dd04ae047f0450042103f203c30393033d02e70291023b020c01b60160010a00b4005e002f0000)) else (if page < 13 then (0x7d03641a5e006c8349f507a7d40e9f10787c40e1c1060704081b30596cc065a505269404901040ff81fff40fbf607bf903cfb81dfbc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f440a39e04fcd026e5812f240938e047bf01fde80f6ec07772039b701bda80d6c40635e02fad016d580aea40534e027a1010cf807e7403b3601b9900ccb805e440231e00f8d006c5802e240130e0078083f81f80f807803801010107f03f01f00f00600202020fe07e03e01c00c00404041fc0fc0780380180080,0x66f064c0629061305fd05e705d105bb05a5058f05790563054d05370522050d04f804e304ce04b904a4048f047a04650450043b0426041103fc03e703d203bd03a80393037e03690354033f032a0315030002eb02d602c102ac02970282026d02580243022e0219020401ef01da01c501b0019b01860171015c010500ae00570000) else (0x5d01cc075e00ba03800eb8017406001d5d0154075980ba02600eb2017404801d7e02d80f8036f805b01e006d6c07301b7802d80e0036fc05701f005df00ae03c00bbc015c0700177002b80c002ecc057013005d900ae02400bae815c03a0175b02b806c02efe05601f8059f80ac03e00b3e01580780165601cc059e00ac03800b380158060016560154059980ac02600b3201580480165d02b007402cb605600d80595c0ac01700b3f015007c0147c02a00f0028f005401c0051c00a803000a2a00aa028cc0540130051900a802400a2e815003a0145b02a006c028ae05400b8051580a801600a380146060ce051813b20146048f004f01c003d7409e01d007ad813c03600f57027805c01eac04f00b003d5009e014007bf012007c0087c02400f0010900398043c01200700087002400c00109002a8042e812003a0085b024006c010ae04800b8021580900160042a01200280085182400213c09000f0043c010a070,0xb170af50ac60a970a750a460a1709e809b9099709680939090a08db08ac087d084e081f07f007c1079207630741071206e306c1069206630634060505d605a705780549051a04f804c9049a046b043c040d03de03bc039a03780349031a02eb02bc028d025e022f020001de01af0180015e012f010000d100a20073005100220000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0xa54205a002000809fc4eb9d44d79ac4c39844ad137cdc0ee0374ac24cc9824189a66807401a24111be37116e2d111e2310ce19107e0f102e050fd4497250328095fa0f7c48f23031808def0f2fca1da88fe3e05f00fbb41cf88f63c05e00f39e1c5f14375119c640b20196e835f118c600b00186bc34bd2866f9b0c8f22187e1c2fbbe85cf730b4ed2107c1c08e0077e03e00f8078fc03e01cfe00f0073fc07801f00e1f00f003c01c3c00e6070fc07001f00c1f00e003c0183c01c00700307e01f00abf007802af801c00abc006002aff03300fc04cfc06601f0099e00cc0380133801980600267e03200f8048f806401e0091900730247803200e0048e00640180091980c80260123f017407c01d7c02e80f003a,0x8a80890086c0854083c082407ff07db07c3079e077a0762074a0732071a070206ea06c506a1067d06590642061e05fa05d605b2059b05770553052f050b04f404dd04c604af04980481046a0453042f040003de03bc038d035e033c030d02de02af028d026b0249022701f801c9019a016b013c010d00eb00bc008d005e002f0000) else (if page < 16 then (0x4980cc02668833989274419d74319ce4806401232f192f2e19272518d4477928c6f920c6b1d02e80758d8c42237c6c623c686218d816c036c4460d11ae22307e20306c680b401a60e2fc88bf0717ef0617e62e05700bafd179445b7e8bcf7e0bcb1602b0059798ba2229bcc5d3bc85d18a0150028ba45bd111dd22dfdd02dd888ee816f622051008adf16a443f6f8b576f0b4e21fb785a9b745a787813c01eb5459510edaa2cbda82c98876d41656d3164e1c04e0072cb1604433650afe219b28581b2457f860130018ad4555108d6a2abd682aac200900085562a0882eaa14fc417550a83050228015500a56207a7c52b81810c006,0x7ab07870762074a0732070e06f606de06b906a10689066506400628061005ec05c705af05970573054e0536051e04fa04d504bd04a50481045c0444042c040803e303cb03a6038e036a0345032d030802f002d802b4028f02770252023a022201fe01d901b4019c01840160013b0123010b00e700c2009d00850061003c00240000) else (0x13805c00f1c01e007b803c00f3802400f7004801ec00f3f03f80fde48efa27df2477f9f01f807cefc76913cf7e3b5f7c3b4cf00f803c76a3aa89cfb51d5fb41d4c4e7da0eabd58e82271eac743ea873f138f543a0f5239fce00f003874239689afa11cbfa01cac4d7d00e5bcf8e5226be7c72b9a81d406ae5c719133f2c38b899f961c67951c544cfca8e2fca0e2b3303980cdc60e06265e2c701132f16381f14380cc80e40327023768987811bbf801bb6600700183771b644b7bb8db7bb0db32d03680b5b68d8a257db46c7db06c59581ac056d8c6b112aec43578957581a6c49fac0d3bab8d3727033809da70d0e24dd38689d34687,0x7b507950774075507350716070506e106bc06a40680065b0643062b060705e205ca05a5058d05680550052b051304fb04d704b2049a0475045d0438042003fc03d703b2039a0375035d0345032102fc02d702bf02a70283025e0246022e020a01e501cd01b50191016c0154013c011800f300ce00a9009100790055003000180000))) else (if page < 19 then (if page < 18 then (0x5282163410b12085a3043c5821e1c10bcc067ec0e7dc0e7d40e7bc0d602bde06b025ef03681af7819c04fbc0ce047ee06f033e9033809f781a40cfd40ca025da065012e90328096c407203501980c8022f605b00dfb02d812ef816c037ec0be05bbe05d02ddf02b805fb817c0af7c0ae047ea055aa045ba055b2055a901c80b405602a52819406a02d013009600aa503280d405a027012c0154606301980ac048023801a8c0c6033015809c0470034c80e403a01b00d00660229902c80e403601a00cc0453205901c8074034019808b3011d6023940477407a01df403a00dba01d00dfa01d00dc6813405a00f007003600a8d02680b403a00e006c0151a04d016807401e00d802ac80e4033c8064013c806402f1604b00d803c01800b801a2c09602b007803001700345812c05601b00780300178b02580ac03600c005c00d5403b540335806c017580340171c04e007,0xa7f0a6a0a550a400a2b0a160a0109ed09d909c509b10990096f094e092d090c08eb08ca08a908880867084607fc07db07ba0799077807570736071506f406e006cc06b806a40667061005b90562050b04b4045d040603f303e003cd03ac038c036b034b02f4029d02460225020501e5018e013700e0008900750061004100210000) else (0x3dc1ce0a7f7073831fa41ce0c7f7074839f9418a0a5f50728297b41ca0a5e90728297ac1cfca0a3eb072f38397ec1b60cbfb06f836f741b609bfb06e836f741b60cbf706b831fdc1b20d7db06bf5036819c0cc065812b6819c0cc0658228095d40ce066032c11404aea06d033019608a02575036819c0cb045012b981ac0ce064031c08dac0ce064031c10c046e6067032018e0860237303581900c7043011b981ac0ce063821808d660a3ab051d3828e94147ba0a104ed0827411b3a09b046d082741377409e04e026c11401ada05d027813809b00d6d02e813c09b045006b64172099d90508266e4142099a104c822684132097b604f026012e08600b6b0278130097043005b5816c09e04c025c02dac0b604f025c10c016b504ece821674133960ab045e5823c1175608f045cd823c1179608d045c782341178e08f043d3823c10f2e08f043c7822410f8a085,0xa6e0a4c0a2a0a0809e609c409a20980095e09490934091f090a08e808c608a408820860083e081c080707be0775072c06e3069a0651060805bf0576052d0518050304ee04d904b7049504730451040803bf037603540332031002ee02cc0283023a01f101a80193017e016901470125010300e100bf009d007b0059003700150000)) else (if page < 20 then (0x1c00c00508278120020d2050018008002080f806e030010005ffc1dc0de06082f81740af050826c11c07e02080ba900c803c81a00ae05002781240110007f83e41e80f105c02dc152078bf02000fe076038817809e04101bd982880760359c80e5fc0fc07d83a81b407afe07e03ec1d40ba03d7f03f01f60da05d01ebf01f60ea06d02e80f5fc0fb075036817407afe07c03dc1cc0d603b7f03e01ee0e605b01dbf81f00f706b02d80edf00f7073035816c076fe07b83981ac0b603b7503981c80a2ba05b02d01660a2b605a02cc144032ba05a02cc144032ba05b02cc14403280030417c0b80580274081820bf05a02cc15e0a28883c41800ae038810407c03801800bc05402000753019806c02a8140019a501ad202200c804801a00a004d025812408c0300100044011dc0de068033c18c08b0276cc1760b58002f01700b60580280080036ba05b02cc15c0330177702f81600af053021810802ece04801b80bc05002780c0040017008803800f4808802400d00580280124060020008801eb815806c01f00f006002f01680a804c02400779313ff7f13ef6b13cf57139cff140d1022810c084da04f027013608dd006682c014009f048822c021b305d82df801b2032e9416bf00d274034019e0c9062024410e048b803c010007103701b009a02d008fc039810007903b01b80d006702b8124070026ec070834019a0c404e82440995e0a2048823c109c00d90397800a3ce865fce465db0056bafc569fb07582afec1d60cbfb07783afec1da0eb,0x1179113010b2100e0f9d0f2c0ebb0e8c0e750e2c0de30d9a0d510d080cbf0c760c2d0be40b9b0b6c0b300af40ab80a7c0a2509dc093708ed08d7082507cf07ac074806ff069c0605057a04e304cb04b3049b0483046b043c0400039d037a03570341032b02c8025701c0015d012100fe00e800d000b800a000880066004400220000) else (0x2780bc05002480f806e02000f804401c00c003d3819c07203701780a8050027813409202200753819c07203701780b4054028013c04401b00b803800d02011002800d4406201900a804c022d1018806402a012008b0c04600b0038010006802a1808c026007002000d00543011804c016007001a00aa203100a804c02401164806401a00b005002501149014806401a00a004a02284022009002800c002400d0202122805401a00700310804400a0030010004801a480a401a00b00500250116082d41600ad05482981110007f83f41ec0de06082eff01f00810388106000ff07d03e41bc0c105bde01f008003c81d80d005802080de000c105f02ec16e0b50580283b01d40d0067033418808c0450133c41ce0b005782a815208efe07703901a80c805a02a0088014006d005802bc1440a00488230021c80d40660320088014006b201d00d806803281100494402a0130090045ae037011807c030017809802c00e004001e3405a01d007003600aa501ec0b404c025802a7407f02d80f807803b019007f401600a0048823010e0108003e41ec0f10708324170078f607202b015007401c00d802ad415fc038018d0058028012208b0440043b81b80bc057028013c07c01f00d003a000f7070835c1a00a0c4457f111ee02f014009e03e013808003e00e003c001f60e106d83401417f03701780b605002780f804001f0075f81fc0ba04001b80bc05b01f007c0372c05602380d804401800b802b741b409e04d823e5c0fa05e02ec1680ae05102680dc03e01b80c005e0170077883041740b405982880e2041e006702000dc06102f016c0a004f010006c01d9c0ae04f024011e00ee605b02b814e0a20434001fa0f1070835c19a0a0048c001820bc05b82c0140040be05e02ec1640aa04f027011a03abe05e02ec16408d04580eb9815c0a8053828810dd40ba05702ac14408a80030417c0b305802ac14e0a20500102f816c0a004f826813008e043007bf810007f03701840bc05b028013407c03b0107f03801be0ce04f017afc14007f02000fe05e02080f807603701980c004001b,0x17ee175716bf160d15dd1593154914f2149b144413fa13a3134c12f512de12a1124a11f3119d1146110a10b310420fde0f6e0f180e9c0e390de40d8d0d500cc60c7c0c320bce0b780b140ab20a800a2a09ae0964093f08c3087907fb077d071a06de061f05bc052504dc0493042f03d80368031202c902800202019200fb00b20000)))) else (if page < 24 then (if page < 22 then (0xe006e836819809c02e7e03801ba0cc04e0173f01ba0da06602700b9c80cc0628210089fe0e106fda0270130084fc07c03d41c80b4afe073e001ce340d2e0f0f87000470007c83d81d00d705482640f1fe0bf05a02cc15e0a28003641820be05c02d0160084020554017804401ffe0c105f82d01660a28003fc1fa0f907703781b80db05a02cc14a0a203f4001fe0fd07883ac1b60cb05d82cc0f9fe0ee07603ac19a0bb055022eaa087043011002800c0052020008803b4a0b6035019806d4105b02b80e204101b008003e011aa812e05701b807c030017803801a009aa800a0036cc2800c005d02d407c03a0180082000ff07e83d01c20db05e01f3381740b60598138067980ba05b02cc098033f107503901a00c90620288110087aa852b09701b807c03701800bc054011e8470305a0294144084035019805b3203901680a5051021005bd08e3206a0334b815c07103380f806e03001780abea0fd07cfc039810007903701a00ce06102b813c070026cf064829812c091047021c00d0007883b81a00cd06482c0144070ff06782f816e09f04d023810ff00f7073035816da508003f41c20c105f02b4123fe0fd07b03b81c20cf05f01fa7412e05d02b80f406e01f00f0076030017802fbc1c80cf057828bec1dc0eb06f035819e08e0437f83bc1c80cf0516802c01520a004f824410e010fe07002000fe07603081780b004f02480f805e020c1058027c12208c044021c021fe0fd06082ec15409a01d4001fe0c105b82c01520a002069415a0a99e043017808c037017808003e00e004001ffc1e20ef072028a9c0ce03f81b80c204f026812801da507282b7b81d00c105f02dc1600af054823c108028ee06082ec1600af056823805ddc0ed06802c015e0ad052824411c08701700436819c0cb055822bc41de0e4057828be81c00d97702f816e0b0057827c10e02e,0x1558150f14c6147d1441141f13f013b4139c1386136f1357134112dd1294122311f111a81103108510220fa20f650ef40e740e4f0dde0d7a0d310ce80c780bf80b850b2d0afb0a8a0a6709d0096d08fc0899085d07f9079606fe06c2065f062305c0051c04b9046303ff03dc0352031602a5028201f8019500fe00c2008600630000) else (if page < 23 then (0x3a01c0ff81f00f707782d80ed0007e83e81e80ec05e4c81c00d97082f813e08f04382100fc03a01b0078021c00a2047818003c010cf051027c11e084ff06f03581820be057828413e097047021005dfe0df04ffd03e01ea0be05d82dc13407d03cd7f066013311088c43fda0cc0628213631a1c19804c8003841b00d0066832414008d0440122000e106e034019a0c9050023011204cee06f034019e09b04b823809d0007083781a00a004d825c0c10007703841bc0d0067828011c06002770837c19fc20df04fe20111c001c20d006082f813e08e00f4001fe0ee06f02f816e09b03f4001c20de068030417c09f047007a000ff07702f814009f047007b7789870608befc08b6f208a71108a444774c4537ec45f6e843f79c45b65c43b69843b0007083781b60d006482d01400848003841bc0cd0648283f01ea0e405a01d2df888f4e893f4489373a89271b88ef1188df63895f6381680adb6c4b72a01530788d71008d7e01c00d906b03200b1f00d906b0320130058f807003641ac09802c7003641ac0c804c0163f01c00dd06d02700b9f80e006e836819805cda06b59210cd68108ff837c19ff00e006c8320130058cc0640314108044,0xdc60dae0d650d1b0cf70c6d0c240be80b510b2f0abf0a9a0a750a460a140996091808b5085107d307b1078f0777071306af063e05da05c205aa0592057a0555053d0525050d04f504dd04c50454040a03ce03b6039e0386036e0356033e0326030102e902d202ba02a20259021001c7017e013500ec00d700bf00a70085003c0000) else (0x4001fe0fd07d03e41e20ee06082d01600a204201f80f80408003fc1fa0fb07c83c41820b405102100fc0710204001f20e106f03401820b40424001fe0fa07c83841b20c105f02d014408403f0102000ff07c83041780b705001021807c83841700a004b022003155009e02f007e702b80dc050027812808c03e01800bc05400e8003fc1fa0f907b83b81c20b405982880fd0007f83d81d20e706f03601ae0c005a02cc14409e03f55405702a00dc06802480f807003001780a404c011ef07382e01600a904400a2000ff07e83d81d60de06e02f00fdec0ee07383181620a9052819ba11c640e206f017c001fa0f906e036c1b20c105e02e41680b305101f2000fd07c83901b80c105e02d01600a5051028013a08403e0102000fd07c83601820bd05a02b01520a205002100f80780204001f20e706c02e016e0a903c72033018a084d2839413c01ecf051024411e084bc03e010007f03c81a00ae03800cff83b81d00e705f02dc1600af0427883b41d40d0067833415e0a70510213f81ee0ee073034019e0b6047013bb81820b705802bc11c08701757f067028809d5fc15c02ef1077030416e0af055023805d2a03500b805802b011002bdc1900c70437b83b819e0c805f02ac13e08e045813a000ff07e83d01e20de05f02f0176071aa816104801c40c205e02780bc04001d008803bdc1ae0be05d028013e09c04b022803db80bc050027813405401a0088038017c20d9068033419409904602100994409f048823c109b30d283f41f40ec06e02f016807cc105f82d01660a204ffe83341820a004e826811801cc1054827c12208c0438043901900c50427883341820a2050027c12208c0420042b00c202c0108070023d00d006483101600a205002441100840240042020f0072838418202ce806803341920c105a02c01520a20488210021fc0ef072833815c06ec004c02000b004101e00e006002000c80580114409f04e826c12e084c004c02000b004101f00e005202000c8058023a00b0051028013e091046021002140088030010005002080f806002000c804401d55023c09e02f016c07c02000f806401d3009002c0140070037018007c0320110070023841ba0d906682d0109fe0e106e03401820a00307c83601820a004c825812208700c554027807c01f55023c09e02f00f803e01d00d0046000e106803341920c105a02c0122087042012002188845a223,0x1b631aa419ff199b18f61892182d17fb176416d916271580152a14b914561417137212a611e711831154112410e8107710070f8a0f1a0eb70e850e600dfd0da60d770cfa0c7c0be20b650ae90a790a3d09cc0983092008ca089b081e07d5073e06f4065d0614057d0534049d042d03950315027e023501df016f013d00ca00250000))) else (if page < 26 then (if page < 25 then (0x6941ca0cc0266f035814009f04d026011c08600f6f036413e09a04c823803d5fc4522238003f01c20d8068033014009c0306402a01300890430213b01c20d006683241680b00510244118084ec06803101680a8038814409e028e907283269007103281600a004d024811b1102a0051ec0dc06c02f016c0a004f02680380199a0b4051028012208d0448210021a501680a7fc1e20e1068033c14008e0305a600e00629e06e02f00f806002f00f805801c00bd906803301600ac050026412208d0086702180dc05e027813409202600b003801000780030417c0bc05482941400408003f41e20e106f036019b4e067019c0a004f025009c01df20d70608280132096048821c0314808f02780d005e02c014009203e010007c00f0007c83d81d00d805c7883901680b3054029414408403880cfa11c5c1ca06a0335540a701b80bc057027807c03601700750018007d02080f807003001074238c955025c0ae03700f806002f014803afe0ce04801b80bc05002780c0040011007002ed415501fc09e04e026010007f03701780b603e010007c03600eae04f01c40dc05e02080bc05402000f806801d698aa81100388140052020008803b771ac6000ff07e83d81dc0de06c031812c07efe05702000fe07a037017808202f01680a801d3c08100f4001fa0f907883901820bf05c82d01660a505102100810007e83e01e20e407083401820b905102641080700304001fc0fd07d03e01d80e607203841b80d005d02e016e0b405302941440a004c81f00ec060012c001fa0f107783b41c80e106802f41700b0054828814009903000a2000fd07c83b01820bf05a02cc1600ad051028010807c0204001f20ec06082fc1780b405982c015a0a2048821008155025c0ae037019c07c03001780b401d0007c83c41d00e707083241880b00386cc34a10007e83e41ec0f107603a81d00e4070834019c0c906302c414408403e01e00c1e20e405a02c414a0a20488212000ff07e83e01ec0ee07603901ae0c105d02dc1680b0053029414409d020009700120050026810407c03b01c00b40400110074001f00f107683a01c20de06e035818c0c405882a414a09803001630012005002080f8078038018008002200e0067883901820b40588294144084fc07603741b40cc05802b415405c0164001f80f107603a41c20de06d03601940c405882b414a060f907083701b20d105e02d013408c0424001fe0f907a03a01c20d7fc07d03781b60ca05e82e81680ac01e5702b00d804d01f00f005e02d015009802200eaa80ea05701e80d806b027813407c02f015009a000f9073835c17c0b805b82c41520a503c00db661a507e83e81b60be05e02ec1680b105681f00750007e83e41ec0e406082f816e0b4058029414408403c0102000ff07e83e41e20c105a028810807e03e01e00e2040,0x203320031f931f3d1f181ea71e5e1dd41d641d421cde1cb91c3d1bcd1baa1b471b221aa41a271990192c18d5187118011769171f16a2166315e3157f14f2145a138c12f51282126a11ec1155113310810fcf0e9b0dc20d030c510bd10b530a3909d608d6083f076606cf066c05ef053004b3045c03df034802ae0216017100b20000) else (0x64a3068700169550220090030813c06002d00c804401dc20c905c02a414009904b0062000f1070837819a0a004e81826612604b81c80cf065031c15c09d04602100de05101f00c005e02d012804401c00d9e048014007c030013808003e01a008803800f2f04f02400a003e018008003e01a008803800fe209003881bc07803001680a80400110070033fc1fa0be05d82a813a09a01d7f83d41c80cf05f02ec1700b705a02c01520a204e823c10ffe0fa07b82f81780bb05c82dc13bfc0f0077833815c06eae04801b80a003e01800bc05a019008803801755015c09e04801b80bc03e01800bc05a02500f806402200eff07b03c41dc0e105f01fa20090030813c06001900880380119c09003f81e40e206102780f806002f01000478417c0b404f826812c08400f69417c0bb05b82ac1520a604f826c12de20e405a02c415e0a50510212000e106f03601a009d8003fc1f20f4070835c170078d282701310007f83c41c80e106f035c17c0a2050027c0c001eaa806e035815c0a004f02380f806002f00778834019e0c1057828013e08e027007b601a00cc0648318110084d806483041520a004c8258031b80a004701f00c005e020008803800ff0015809c01a00a004801a5e0ce04001fc0dc05e02d814009e03e0076702000fe06e030815c0a004f01f008001d9c09004001fc0e206102780f806002f01000473810007f03701840b605002780f804000e8003f81b80c205e02d814009603e0106701b80bc05002780f806002f007002400f9c06e02f014009e03e01800bc01c00d005da02b00880140068f02780bc05701f00dc05e02000f8047b81da0e8068033c1920c604702100917c0b9055829c1440a004f823810c08400f5c829c1200890420022bf8320144048f105e02c0140085038810406355009e011007e802c01400850086c605700b8045ea0b605a02cc14a0a203a8097dc1ae0be050027c13401eac05401c4082031b4c0ac05401f408203d01cdd10d282b0151dc0e606d833c13e08b043013808da505702b015002ed282b0150055ee07503781b40cf047022810f7e8afe2230d282b01515fc17403ab6050827812e08600b47816c09e02f00f807602000f803800f820a804801a00a004101f80c00520260088038011dc0be05c02dc1640b0057829810802ea703380dc05e028013c08c00bd283c01ca070,0x1adf1aad1a2d19ca1966185817c117291692162f1571150114b814211360130a12991202119f112110be107410100fed0f480ebb0e3e0de80d850d090cb20c270b9d0b060a7c09ff097508eb08b0083207b5072b06e206b0064d061b05df05ad054a04f404b8045f042d03bd0380035002ed02a1027c023301b50111009400300000)) else (if page < 27 then (0x18883800ff077833e000ff07883b81c80de068032c1600a204502100fc070aa812e05701b809603e01b80c005e00eaa814f05701b80bc03701980c005e01f0077f83b81d80e4068033c1920bb051023c11606a81820c0ee06f034019e0a20430210092037017807c02200eb4c55408802400a0049018008002200e81820c0ee06f034019e0a2043021006e029013007c02200eaa811f05702400dc05001f00c005e020008803ba11c64aa812e05701c407c02f016803a000f907402f816e0b3053828013e08e8003fc1dc0be05b82cc13e08e8003fc1dc0e405f02dc14409f8003e41e80e805b82cc14e0788003e41e80e805f82dc166078c905a028812208d0448213401900b005582a01440910470218108010e405b82bc1560a705102134a0f1077039017c0b4057828811c084ee072034019e0c905d02bc1580ab0510238109fe0f1070833c16e0af047013b401680b005682881400910470210021e20cf05a02c015a0a2050024411c084b4c55408802400c205001800a402200e00478838419e0b4051024411c084038813b841bc0b705a027c13408e0425f02dc15e0ad052828812208e0468213401680af05682881400910470213b81c20cf063024411c04ede05f02dc1680a204f824411c084ff06f02dc1680a204f824411c084f007783901c20cf06582dc1680ae056828813e09104702100ddc20de06803001680a004081fc0e2040ff07082dc1680a204f823810801ed8e5a62aa087823c09e02f00f804000eaa812e07f02b810007f03881b80c205e02780ec066030017f882e01520a6050027c12208703880a3fc16e09f04e825811c01eff07882dc1600af053023805da00b005482941440a004e824411c084ee068033c17c0b7051027c11c084027007a220fe04001fc0dc05e01d80cc06002f00752025c0f106402040e2058028012407c02f007002000fbc0be05b828814009f04e823810801ed283841bc0b705a02bc14409f04702133c16e0a9051027c13a091047021003dbc0b7050027c13408e00f6582e81580ab05170833c1680b0054828813a09104702134019e0b0054828814009d0488238109fe0f1070833c17c08e0276c82f814009f04b023803ddc0de068033c14409b047021009dc20d006482c015a0a2050026412208f04255408802400a003001680800320110077883241700b00548298132028d8e55408f02780bc03e010007c03200eaa812e05701b807c03b01800bc05200eb4c55408802400a0030014807402200e004622132088c34a029e847190b804b81e00ae04001c40a003001780a404a00ed8e06102f807ffc1fa0ee070837817c0bbff07703741b00d0067831816e096,0x1e6d1e2e1d7c1cfc1c6f1bd81b181a9819d8193e18be184017dc1778171416b0165a15d0157a14fc1465140213851308127b11fe119b111e10ae10580fe80f780ead0e300dc00d400c7f0c020bac0b490acc0a4209b709050888080a078d073706fb067e060105ab055504e5045b03db037802f8027801eb01ac00f800c600700000) else (0x3a11c603801a505a029414409004201a80cc0250087f83c01dc0c005f82ec1600ae050027812008f04202000ddb1cb4c24c10f05041f40de06502b813c09a04801c407c030017008002c00eb4c140060020007c03701800b40412f07f83c01bc0c0054028013c09004001c40dc03e01b80c001d6a01800ae04f024010006e01f00dc06002f00800380156a0afe041010807ede05001fe0de06002a014009e04802000e205101f00dc0612f07803001600a9053027812008804001c40dc05001f00c3801a503300bc05a02b0034bc1e00c005802a414c08804001c40dc04801f00dc060020b7809e020808402380040d2837817c0b4051028013e08e0427883201760b405982bc14409f04882100e3900be054028013e09d0470234112084ef05b02a014e0a2044809a980cc03601700a004d007802ef00f804001e40ec06803080dc033a507082f81680a204f8244109dc0e1067828814009f0488212aa058415c090037014007c03001780800237807c02000f206802c00dc066027ee07203781a00cf05802bc14408e042013b4a0ee06782f81680a2050027c11c08402777034019e0a2050027c11c0840276941f60de06d831c17c0b604f823a020ff07c03c01dc0e006f031c1800be05b02034a0de05f02ec1680a2050027c11c084ed616008083fc1e20e0030814009a04901077034019e0be05b028813e0840277883b81c20cf05a028813e0840274001fe0ee07202ec14409f03f4001c20de06803241680a00420183fc1dc0e406f034019e0be051023809de20ea072834019a0c90630288111fe0fa07b03c41dc0e106f7703781a00cf066828811c08402777037819e0c9051024411c0840277703781a00cf064828811c0840274001fa0ec06e02fc1760b303e7803bc1da0e406602b00d955019c08b037017809e04d02480dc04c01f0047202d01620af0528288122084a603300e205c028013409402d008f2033c1960c705382881090107f83d41c80e105a68033c1980c905a02c015a0a2050824411c0880420043401920b405802881400910470210021c80d005a02c014a0a2050024411c084f106803241520a0048823b901a00b405782941440a00488238108010b4c17808803e012008003c81d80c205001c00c4052025010006c02200eff07883b81c80e105d82bc14407ef107703a41c80be05d82c015e0a9052828bfc1e20ee072038417c0bb05101fad3155022009002800c004001b008803b6396982c00e004001f40c205e0280083c41a00c906202c01520a205002441080488003c41a00cd06482c01520a20500244108070,0x1d861cdf1c211b2c1ab919ed193918fa1839177a1723166416251610159f15151498144213de136d130912a6121911a8111e109310230fb20f1a0e9c0e0f0d9f0d2f0ccb0c5a0bdd0b6d0b170aa70a3709c70963090d08730810079f074906ff064e05d1055404fe0474038c031c0292022201a2012200980000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1788 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3481 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x400000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000002000000000000000000000000000000000000000000000000000000000001000240001001000000440000000000000002000010000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3482 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3482 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3482 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3482 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3482 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3482 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3482 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3482 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3482 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3482 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3482 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3482 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3482 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3482 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3482 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3482 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3482 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3482 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3482 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3482 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3482 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3482 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3482 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<3482 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<3482 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<3482 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<3482 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 60, refAt (1728+i.val)<3482 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1788) : refAt i<3482 ∧ rawSeed i=rootMask (refAt i) := by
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

theorem seedOk (f : Nat → Bool) (h : ∀ j<3482, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1788) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3482, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1788
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa418450829060f960a418367829060d3e0a4185a3829060fa20a41858e829060faa0a4183e28290619fe0a4183de829060fea0a4183d782906131e0a4183d1829060ff60a4183cc8290610060a4184c48290610160a4183c88290618760a41840882906159e0a41841382906102e0a41802c8290610660a41858f8290616f20a418415829060cde0a41846b8290611b20a41852082da6034e0b69819782da6010e0b69803f82da6063a0b69846782da61a0a0b69810082da610360b69836882da60d9a0b6982a0814fa1483069f0520c199414830ddf0520c19cc148309910520c064c148301950520c05241483014b0520c3184148306d70520c228c1483089f0520c05dc148300870520c1b641483008d0520c1794148300430520c178c148302070520c2fbc0da108a1848982286121e08a18306822860c6608a1830882286143208a18582822860cca08a184d0822860cd608a18334822860c8208a1833982286132208a18574822860f7208a185aa822860fca08a183f6822860fe608a184c6822860ff208a185778228613e208a184d78228610b208a1805482286158208a1846a82286149208a1841382286053a08a1815d82286070208a1805a82286103e08a1861d82286102e08a1840582286100608a183fd822860ffa08a184c7822860fea08a183f78228619fe08a183f3822860faa08a185168228616d208a183e682286131208a183d6822860f8a08a183c88228600b208a183de822860f5e08a186f882286034e08a180d082286035a08a181c782286010e08a1803f82286022608a18467822861b0e08a180798228601ee08a185208228606e608a1832182286040e08a1810282286040208a18450831be0a220c6f813a831be0fee0c6f85b2831be0c8a0c6f826f831be1aee0c6f8585831be13b60c6f829f831be0afa0c6f82a0831be070a072482d2c377c0b4b067302d2c26440b4b0ae902d2c1ee40b4b067702d2c2bac0b4b07d702d2c1f3c0b4b07c702d2c1f040b4b099f02d2c37dc0b4b0de102d2c18440b4b0a1902d2c2c140b4b09c902d2c26840b4b066b02d2c19a40b4b064102d2c18dc0b4b0b5502d2c1f940b4b07ed02d2c1fcc0b4b098d02d2c1fe40b4b0aef02d2c18240b4b090702d2c24140b4b090902d2c240c0b4b05a50637c0a5c18df0bf50637c069c18df01a10637c06b418df032f0637c0e3c18df0df90637c02bc18df00a70637c044c18df08d50637c292418df08830637c0a6418df00430637c012418df06430637c081c18df02050637c080418df00090637c144418df0c6f06fdc2a3c1bf7082b06fdc20cc1bf7082706fdc207c1bf70c3b06fdc205c1bf7080b06fdc2d941bf7080306fdc13c41bf704f306fdc1ff41bf70b0b06fdc276c1bf707f706fdc19141bf705a106fdc14c41bf7053306fdc14e41bf7071906fdc2bd41bf7061b0531431be13420c6f8335831be08520c6f8365831be18de0dfb84bb813aa1bf30b0506fcc19dc1bf30aeb06fcc1f5c1bf307cf06fcc267c1bf3066906fcc19041bf30c6b06fcc1f0c1bf3069d06fcc1aec1bf306af06fcc1f9c1bf30c7906fcc1f241bf30b1d06fcc2a3c1bf307ef06fcc26241bf307bd06fcc1fd41bf3079106fcc1ebc1bf30b3d06fcc263c1bf307fb06fcc200c1bf3080b06fcc30ec1bf3081106fcc209c1bf3081706fcc34ec1bf3083306fcc2c7c1bf30d0506fcc20ac1bf306bd06fcc235c1bf308d906fcc236c1bf3031d06fcc190c1bf3020506fcc08041bf3051106fcc1adc1bf306b906fcc2ccc1bf304f106fcc17a41bf3081b06fcc1b0c1bf308cb06fcc233407150bf586ef82fd60ce60bf584c882fd615d20bf583dc82fd60f8e0bf583e082fd61bc20bf580c982fd61bd20bf5831882fd602920bf580a382fd602960bf5863582fd60f860bf5834e82fd60d760bf5836082fd60fce0bf5863c82fd60f920bf5858e82fd60fde0bf584c482fd60f7a0bf583fa82fd60f220bf583d782fd6131e0bf5856782fd60f460bf5863082fd60ff60bf5858482fd6002a0bf5840182fd60f2e0bf585fa837e600860df98405837e607fa0df9835e837e605120df98408837e60c8e0df98682809f2052f0c65014b416961bbe05a5833981696132205a58574816960f7205a5833b8169615d605a583eb816960f9e05a583e3816960f8205a584cf816961bee05a586f081696160a05a584d0816960cd605a58334816960c8205a5831b816960c4605a5854b81696083e05a5814b816960f9605a58367816960d3e05a585a3816960fa205a5858e816960faa05a583e28169619fe05a583de816960fea05a583d781696167a05a584c7816960f4605a583fd816960f3205a5858481696100605a584c481696101605a583c881696187605a5840881696104e05a5841981696105605a5846b8169611b205a582d2837e603260df980d3837e6065e0df9869d837e6063a0df98682837e60c860df98102837e604020df98368837e60a220df98365837e60d9a0df98599837e609e60df982e9837e613b60df982b6815a20b4b062302d2c19940b4b063102d2c05240b4b014b02d2c10dc0b4b079702d2c1b5c0b4b03fd02d2c16a40b4b05a502f140a5e13420297833580a5e0cd20297832080a5e0ce6029784c880a5e15d2029783dc80a5e16aa029783f280a5e0fda029783f980a5e131a029783fc80a5e15de029784f880a5e135e0297842c80a5e01520297856080a5e11aa0297852480a5e104e0297814b837e6056a0df9800b837e618760df98405837e610060df98402837e60ff60df984c7837e60fea0df983f7837e619fe0df983f3837e60faa0df985b4837e60f9a0df983d6837e60f8a0df983de837e60f5e0df986f8837e6034e0df980d0837e600920df98021837e6001e0df98321837e604020df98533837e60a220df983ff837e6110e0df9802b837e609e20df9803f837e6010e0df98585837e6119e0df98322822ea1bef09a106fbc19ac1bef066906fbc2bbc1bef09f106fbc26bc1bef085906fbc26441bed) (ReplayFast.packedGroup 4 0x5a58334816960c6e05a586ef8169615de05a584f881696135e05a5842c8169617c605a5817f8169605fa05a586fb816961bc205a582d28290613560a4183068290612160a4184888290614820b7985b482de616f20c6f805a831be113e0c6f80d3831be035a0c6f8197831be071e0c6f8089831be01da0c6f8151831be11aa0c6f8328831be13460c6f846b831be11b20c6f8053831be08520c6f8337831be063a0c6f86fc831be09420c6f8102831be04020c6f8227831be0d6e0c6f835c831be09be0c6f82c08276a113f0ddf044fc19cc113f0991044fc2ba4113f07b9044fc1f1c113f07c1044fc3784113f0193044fc0654113f0de9044fc0524113f0147044fc1f0c113f069d044fc1f24113f0059044fc1ef4113f07af044fc3184113f08a3044fc227c18df00430637c0234010d0b79833582de60cd20b7984c882de615d20b7983dc82de615de0b79856782de614920b7983c882de6014e0b7984c482de618f207c285b4c268416d3066b05b4c2bbc16d309f105b4c26bc16d3085905b4c264416d30c6505b4c2b0416d30c6b05b4c209c16d307e705b4c30ec16d307ef05b4c202c16d307f505b4c200c16d307fb04c74290612260a418487829060c1a0a4186ef829060ce60a4184c88290615d20a4183dc829060cee0a418575829060fae0a4183e7829060f8e0a4183e082906133e0a4186fb829061bc20a4183088290614320a4185828290613420a418335829060cd20a41854b82906083e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5a5830881696143205a58582816960ce605a584c88169615d205a583dc816960cee05a58575816960fae05a583e7816960f8e05a583e081696133e05a584d0816960cd6) (ReplayFast.packedGroup 0 0x16961bea05a58257816960c66))))
def a0 : List (Nat × Nat) := [(331,0x34a0ee06f033c18c0c004f024011008404001c40d406601f00dc06002d010004401c006), (722,0x1fe0f0077030017e0bb05802b814009e048023c10808003880dc06002f), (1103,0x5e60a003fc1bc0c0054028013c09004001c407c037018004401c007), (1104,0xd283fc1f40ee07203001760ae04f024011e08b04202000e206a03300f806e03001780b4040011), (1460,0x70034a0a804201a80cc02d), (1530,0x17982800ff06f03001500a004f025812008804001c407c037018004401c006), (1788,0xe302230be05c023c0ff07803b819e0c6054028013c08003880f806002c014008002200e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf029cc37940d5d011586ef804561bea0115829c80456022a05a58373816960256068a808ac04540b4b0125034a414e61bea05398257814e6097e05398308814e6143205398582814e60ce6053984c8814e615d2053983dc814e60cee05398575814e60fae053983e7814e60f8e053983e0814e6133e053984d0814e614ca053983bf814e60c6e053986ef814e60a7205a5836e816960d4205a585e3816960fa605a58651816960dce05a5834581696131205a585a4816960fb205a586f0816960f2205a5867f816960f9a05a583c4816960fea05a583e2816960f0a05a584c7816960f7a05a583fd816960f5e05a5859e81696165605a582d28227e1356089f83c08227e121e089f84898227e00b2089f86f98227e1be2089f844f8232e152e06c482d2c19cc0b4b099102d2c2ba40b4b07b902d2c2bac0b4b07d302d2c1f640b4b07cd02d2c1f140b4b07bd02d2c2cf40b4b07af02d2c2f1c0b4b098902d2c1e440b4b0ddf02d2c1f5c0b4b07cf02d2c1f1c0b4b07c102d2c1a2c0b4b0de102d2c328c0b4b06a102d2c18440b4b0a1902d2c2c140b4b099f02d2c26840b4b064102d2c18dc0b4b060902d2c24140b4b090902d2c240c0b4b05a50465c1b1411970a970465c1ac411970bf50465c069c119701a10465c34ec11970c3d0465c3414119706430465c0814119702010465c1b94119705110465c1b84119706e30465c36d4119704f10465c174c11970b0b0465c19141197053302984169614ca05a583bf816960f0605a585e381696131205a583c8816960f1605a5847b816960f0e05a58484816960ce605a5857481696194605a5840b81696163e05a58345816960c2205a5850c81696160a05a58320816961bbe05a586f881696002e05a580d381696034205a581c781696008605a5869d816960c8605a5810381696040a05a5810081696062205a58288816960dca05a58370816960dc605a586da8169609e205a582f481696103605a5837581696119605a584668169602ea0384829cc37d40a7304bf029cc19dc0a73099f029cc14e40b4b06ed02d2c0bfc0b4b02fd056a414e61bea0539825f814e60c220539850c814e6160a05398339814e6132205398574814e60f720539833b814e615d6053983eb814e60f9e053983e3814e60f82053984cf814e6134205398532814e60efe0539831b814e61bbe05398577814e613e2053984d7814e60b4a05398428814e60d2a05398353814e610b6053986f0814e616fe05398413814e6187605398405814e61006053983fd814e6131e053983fa814e60fde0539867f814e60fce053983ea814e6145a053983e6814e61312053983e2814e60f22053983de814e60f12053983d7814e60f0a053983d1814e6166e05398584814e60a72092d83c0824b6016a092d8001824b60d7e092d80a3824b60326092d80d0824b6033a092d856b824b60c860d708001c1a9c00070a650001c1dfc000706730001c264400070ae90001c1ee400070aef0001c27c4000709af0001c21440007085b0001c2dfc000708270001c30ec0007080b0001c200c000707fb0001c263c000707f50001c1fbc000707e70001c28b4000709890001c1e44000707890001c1e14000707810001c0164000700b50001c19dc0007099f0001c268400070cff0001c1f54000707cd0001c1f14000707bd0001c1ebc000707a30001c2c2400070b550001c1f94000707ed0001c1fcc0007098d0001c1fe4000708010001c20240007071b0001c2c740007080f0001c207c000708190001c2054000708210001c377c00070aeb0001c1f5c000707cf0001c1f1c000707c10001c1a5400070de10001c19a4000706110001c286400070a970001c1b4c00070df10001c069c000701a10001c06b40007019d0001c06bc000700870001c01fc000701130001c361c000708cf0001c03d4000706430001c206c000700490001c35d4000709590001c000c125b07090496c204c125b091d0496c1e5c125b026d0496c231c125b07210496c04ec125b0631067d414e60ce6053984c8814e615d2053983dc814e60cee053984cf814e6134205398577814e613e2053984d7814e610a20539842d814e616fe05398413814e6187605398405814e61006053983fd814e6131e053983fa814e619fe053983ea814e60f9a053983e2814e60f7a053983d7814e60f4605398584814e6166e05398532814e60efe053983c1814e60fde053983f3814e6145a053984c4814e60f22053983c5814e616aa053983f2814e60fda053983f9814e6131a053983fc814e6100205398404814e60e360539858e814e6101e0539840a814e6103a05398412814e60d2a05398640814e6160a05398320814e60c220539831b814e61bbe0539847b814e6120e05398484814e61206053983c3814e6125a0539835f814e6028e05398057814e61a12053980c9814e61062053980d0814e6035a0539841c814e615ae05398089814e6109605398321814e611d605398441814e60a2205398421814e6009205398279814e609ea05398007814e60012053985ec814e6161605398384814e60f2e0539829c813b2125b06730496c2644125b0ae90496c1ee4125b06770496c267c125b09a10496c2bbc125b09f10496c26bc125b08510496c216c125b0b7f0496c209c125b0c3b0496c202c125b08030496c1fec125b098f0496c1fd4125b0cff0496c1f54125b07cd0496c1f14125b07bd0496c1ebc125b0b550496c1f94125b07ed0496c1fcc125b098d0496c1fe4125b08010496c2024125b071b0496c2c74125b080f0496c2054125b081d0496c2094125b08490496c1a54125b0c810496c19ac125b06370496c188c125b0a970496c1b4c125b0abf0496c37c4125b00df0496c005c125b08310496c0684125b01ad0496c010c125b00490496c20fc125b01130496c190c125b000f0496c02dc125b07090496c20d4125b056d0496c10dc125b05690496c139c125b04eb0496c174c125b059d0496c1684125b06470496c24b414830bd90520c2ccc1625) (ReplayFast.packedGroup 3 0xac30496c046c0085089f83208227e113e05108465c2c14119706410465c190c119702010465c14441197089f0465c1c44119707230465c13c41197059f05854227e145e089f82af8227e12be0b0a82d2c1fec0b4b0b2902d2c200c0b4b07f702d2c202c0b4b0db502d2c30ec0b4b0b4b0411414e60cca053984d0814e60d360539834c814e60d260539855c814e617de05398337819fa022b04bf008ac1844022b0a19008ac2c14022b0677008ac267c022b066b008ac19a4022b0637008ac377c022b0673008ac2644022b0115029cc196c0a730d7f029cc2a8c0a730b25029cc2a3c0a730c81029cc107c0a7307e3029cc32540a730c9d029cc37bc0a73010b029cc04340a7300b5029cc02dc0a73))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9090517c232c145f092d0517c1f2c145f0a970517c31ac145f00af0517c30f4145f011b00854257e0cca095f84d08257e15de095f84f88257e1322095f84138257e1696095f85bf8257e1046095f842a8257e10c6095f84348257e1362095f84d98257e10ca095f84368257e17de095f855c8257e0cde067e8496c2b3c125b00df0496c005c125b) (ReplayFast.packedGroup 0 0x145f06110517c1824145f))))
def a1 : List (Nat × Nat) := [(1,0x3c01dc0de06002d815c0a9050027812008f043021010007001f00dc06002f), (138,0xff078030017e0bb05802b814009e048023c108080), (668,0x6942000ff07b83b814409003e01e00c0010), (722,0x67508003781a00b405002100c0048), (1103,0x2000f707703841bc0d00678318140060), (1125,0x8003fc1ee0ee067831814007803881800a2011), (1174,0xaa852b04801b80a003e01b80c005e02d010004401c006), (1199,0xdde1c00d284001fe0f707701f00f0060), (1303,0xc445a62aa14ac4581a508003fc1ee0ee06782b8140090047821c0f0071037018007c03701800bc040011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x317013ac2ba404eb07b9013ac268404eb0aef013ac27c404eb09af013ac214404eb085b013ac2dfc04eb0827013ac30ec04eb080b013ac200c04eb07fb013ac263c04eb07f5013ac33fc04eb07d5013ac1f3404eb07c5013ac1ef404eb07af013ac1fbc04eb07e7013ac28b404eb0989013ac1e4404eb0b55013ac1f9404eb07ed013ac1fcc04eb098d013ac1fe404eb0801013ac202404eb071b013ac2c7404eb080f013ac205404eb081d013ac209404eb081f013ac206404eb065d013ac212404eb0ddf013ac049404eb06ed013ac1c8404eb0275044fc1454113f0513044fc1c24113f0713044fc35cc113f0019044fc078c113f00d9044fc041c113f011b044fc050c113f0719044fc2a5c113f06bf044fc051c113f00af044fc3424113f000d044fc04ec113f0831044fc033c113f005b044fc20fc113f08dd044fc204c113f05a1041a41c660e260719833981c6613220719857481c660f72071985aa81c660fca071983f681c660fe6071984c681c660ff20719840081c6610120719838d81c66163a0719840781c66102a0719840e81c66104a0719857781c6613e2071984d781c6610a20719842d81c6610920719833b81c66133e0719864081c660cce071984d081c660cd6071986ef81c660da60719855f81c6601be0719841881c6602260719841c81c66107e0719805b81c6610960719841a81c6612de071982ce81c6610860719839481c6611ce0719847481c6607660719807f81c660b12071980eb81c660e560719831a81c660c9605c882a2c1a540a8b067702a2c267c0a8b092d02a2c1b4c0a8b0a9702a2c1afc0a8b00af02a2c2b5c0a8b011b008540c5e0ce6031784c880c5e0cee031784cf80c5e19020317855180c5e0cce0317858280c5e0c82031786ef80c5e0c860317828880c5e04ea031781dd80c5e03fe0317839480c5e0e26031782ce80c5e09e609da813ac227c0e41006f8333801be095e006f825f801be133e006f8335801be0cd2006f8308801be1432006f831b801be1bbe006f8339801be1322006f81da801be00de02758551809d6132602758547809d6083e027584b9809d612ea02758337809d60942027585bd809d60db20275863281b0a00df0ddf0037c0ef400df03b50037c04c400df03b90037c30d400df06670037c184400df0a190037c2c1400df06650037c19cc00df09910037c2ba400df07b90037c2bac00df07d70037c1f3c00df07c70037c1f0400df099f0037c268400df0a650037c1dfc00df0b550037c1f9400df07ed0037c1fcc00df098d0037c1fe400df05e30037c197400df05390037c378400df095f0037c30ec00df080b0037c200c00df08050037c1fec00df07fd0037c263c00df07f50037c1fbc00df0cff0037c1f9c00df07e90037c1f5400df0a2d0037c2e0400df07e30037c1f3400df09890037c1f1400df07910037c1ef400df07890037c1ebc00df07850037c232c00df03170037c0c4c00df030f0037c0bfc00df02fd0037c01bc04eb09ab013ac1e0404eb0913013ac02d404eb0059013ac09d40a8b07cb02a2c2a5c0a8b0c6b02a2c051c0a8b0c3d02a2c050c027502758532809d60efe027583c4809d60f0a027583c0809d6186a02758333809d6160a027584d0809d60cd602758334809d60c82027584c8809d615d2027583dc809d616aa027583f2809d60fda027583f9809d6131a027583fc809d6100202758404809d615de027584f8809d6135e0275842c809d6015202758560809d611aa0275815d809d60a020275813a815160a22054586da82f020a0307190280c208c0a030b1d0280c20a40a03080f0280c207410290275802c809d6160a02758332809d60c820275828a809d60a26027583fb809d60ffe027586b9809d6000e0275800f809d6011a02758025809d600020275853f809d6010e02758462809d6119e02748037c19cc00df09910037c2ba400df07b90037c268400df0c3b0037c202c00df08030037c1fec00df098f0037c1fd400df0cff0037c1f5400df07cd0037c1f1400df07bd0037c1ebc00df07a30037c2c2400df0a650037c1dfc00df07830037c1fbc00df07e70037c28b400df09890037c1e4400df078b0037c2d5400df07e90037c1f8c00df06110037c286400df0b050037c199400df05e30037c197400df066b0037c19a400df06410037c377c00df0aef0037c23dc00df09050037c240c00df07870037c01bc0a030a970280c31ac0a0301470280c02bc0a0300a70280c30f40a0308d50280c02340a0300d90280c046c0a0301430280c0aec0a0300cf0280c044c0a03013b0280c00240a0308850280c016c0a0307970280c02040a0302750280c19240a030b0b0280c256c0a03059f0280c127407f9006f8532801be0efe006f83c1801be0ce6006f84c8801be15d2006f83dc801be1876006f8405801be1006006f83fd801be131e006f83fa801be0fde006f83f3801be145a006f84c4801be0f22006f83c5801be11ee006f83c3801be1212006f84d0801be19fe006f83ea801be0f9a006f83e2801be0f7a006f83d7801be166e006f85c0801be0cd6006f8308801be1bbe006f85aa801be0fca006f83f6801be0fe6006f84c6801be0ff2006f8400801be1012006f8577801be13e2006f84d7801be10b2006f83e5801be01be006f800b801be1582006f8021801be011a006f8083801be01fe006f80b9801be18c2006f83d0801be110e006f802b801be163a006f8043801be101e006f830c801be00de0501840a81406103a050184108140610520501840d814061046050182a281406113e05018280814fa11970a650465c1dfc119707890465c1e14119706110465c286411970b050465c1994119705e30465c14e4119709a10465c28bc119709ab0465c1e041197090f0465c244c119700b50465c01641197010b0465c047c1197011b0465c021c1197007f0465c361c119708cf0465c190c119702050465c0804119708cb0520c1fdc148307ff0520c257414830db50520c2c2c148307250520c151c0a7d) (ReplayFast.packedGroup 3 0x27583fc809d6100202758404809d60e360275858e809d6101e0275840f809d6103202758308809d6143202758582809d60cce02758332809d6190202758551809d60bc6027586ef809d615d6027583eb809d60f9e027583e3809d60f820275834a809d61bc202758092809d60dda0275861a809d60cd60275847b809d60c1202758484809d60f0e0275818b809d60a8a0275813a8151e0776054781db8151e0e52054783958151e0b3e0547855c8151e1616054784098151e0cfe054781368151e0cde054786598151e15ba054780468151e0a8e089f80218227e00320712813ac1a5404eb0b05013ac199c04eb0665013ac19cc04eb0991013ac19dc04eb099f013ac320404eb0aa3013ac178c04eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x275842d809d616fe02758413809d6187602758405809d61006027583fd809d6131e027583fa809d619fe027583ea809d60f9a027583e2809d60f7a027583d7809d60f4602758584809d6166e02758532809d60efe027583c1809d60fde027583f3809d6145a027584c4809d60f22027583c5809d616aa027583f2809d60fda027583f9809d6131a) (ReplayFast.packedGroup 1 0x9d60ce6027584c8809d615d2027583dc809d60cee027584cf809d6134202758577809d613e2027584d7809d610a2))))
def a2 : List (Nat × Nat) := [(55,0x3e00ff06002fc1760ae050027812008f04202040e202f), (314,0x7f83e81e00c005b02b814009e048023c10e08404081c007c02f), (395,0x3fc1ee0f006783181800a004081c00a2011), (640,0x3811abc1c0060), (908,0x53025c12c07f83e81ee0f0066030015c0ac04202040e006f02800f806e030017803801800b)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4302bec0c9c0639054986ef81526024e0549833b815260ce6054985778152613e2054984c88152615d2054983dc815260a92057d8567815f60f22057d84c4815f6145a057d8646815f60fce057d83f7815f60fea057d84c7815f60ff6057d8401815f61016057d861d815f6104e057d85a5815f616fe057d8411815f610aa057d82f4815f610c6057d8434815f61366057d8436815f602e2057d80ca815f60342057d80d6815f60082057d8021815f6021a057d86628042a0a930ddf02a4c049c0a93067702a4c267c0a93067302a4c26440a930ae902a4c1ee40a93053d02a4c1fac0a9306fb02a4c2c9c0a9305ed02a4c17a40a9307e702a4c1c040a93070302a4c2e040a93026d02a4c1f2c0a930a9702a4c1ad40a9302d102a4c053c0a93031f02a4c0cbc03250307858280c1e0c820307833980c1e13220307857480c1e0f72030785aa80c1e0fca030783f680c1e0fe6030784c680c1e0c860307810280c1e04020307828880c1e060e054982a3815260a92057d8567815f60f22057d84c4815f6145a057d8655815f616d6057d83f3815f609e2057d83f7815f61616057d83fa815f60c8a057d84c7815f60a62057d83fd815f60a66057d8401815f61046057d8405815f616960c3a82a4c19cc0a930aef02a4c27c40a930b7f02a4c21540a93086302a4c21a40a9309b302a4c20bc0a930ddf02a4c26440a930ae902a4c1ee40a93067702a4c2bac0a9307d702a4c1f3c0a9307c702a4c1f040a930de102a4c049c0a93099f02a4c26840a93066b02a4c19a40a9309af02a4c21640a9300e502a4c14f40a9302ff02a4c0bf40a930be302a4c0c440a930ac102a4c20cc0a930c4b02a4c20ac0a9300a702a4c057c0a9303cd02a4c21b40a930a9702a4c17a40d79015f86ef8057e0ce6015f84c88057e15d2015f83dc8057e0cee015f85758057e0fae015f83e78057e0f8e015f83e08057e1bc2015f80938057e133e015f80b88057e032a015f80d38057e035a015f81978057e071e015f80898057e02be0df882a3c1fe40a8f080102a3c20240a8f082702a3c14040a8f081f02a3c30ec0a8f081702a3c202c0a8f0b6502a3c200c0a8f04f102a3c1ff40a8f0b0b02a3c1fdc0a8f064502a3c14cc0a61015f83318057e0cd6015f83348057e15de015f85748057e0c46015f854b8057e0176015f81508057e0442015f846a8057e1346015f846d8057e0152015f83368057e0712015f834f8057e0d9e015f80af8151e06e2054780408151e010e05478464822ea0a7b00e5029ec377c0a7b0275029ec04340a7b01ad029ec064c0a7b0195029ec05b40a7b03cd029ec2a5c0a7b0495029ec1c940a7b06bd029ec17940a7b014f0391412560bda049582f4812560e62049580a781b0a079b06d101e6c17a40db10307837d80c1e0dea0307837b80c1e09e20307858580c1e0c8a03078299814c204eb0ddf013ac039404eb0171013ac043404eb01ad00ca409b61bbe026d806f809b602ea026d8086809b6035a019480ffc19cc03ff099100ffc2ba403ff07b900ffc2bac03ff07d700ffc1f3c03ff07c700ffc1f0403ff07b100ffc1e9403ff079b00ffc262c03ff099f00ffc377c03ff069100ffc1e3c03ff068f00ffc1a0c03ff0b1d00ffc2c1c03ff079500ffc262403ff0acf00ffc28b403ff0c7900ffc37ac03ff006d00ffc039403ff07e700ffc1fbc03ff07f500ffc263c03ff07fb00ffc200c03ff080b00ffc204403ff011500ffc05b403ff016f00ffc05c403ff068900ffc28d403ff069b00ffc2a5c03ff05e500ffc17a403ff07c300ffc1a6403ff069300ffc053c03ff0d0500ffc064c03ff01a70687404561bbe011580ca80456034e011580d8804560102011580438045602c60115846480456119a0b208037c184400df0a190037c2c1400df06770037c267c00df066b0037c19a400df0ddf0037c19cc00df0ae90037c264400df04af0037c045400df06670037c01bc03ff0ca300ffc1b9c03ff081700ffc0ee403ff03b500ffc0ef403ff081f00ffc07fc04db0aa30136c2a3c04db041f064a407fe0cca01ff84af8178a00df0c350037c199c00df04af0037c12fc00df06110037c286400df0b050037c199400df06730037c264400df0ae90037c1ee400df06770037c2bac00df07d70037c1f3c00df07c70037c1f0400df099f0037c268400df066b0037c190400df0a650037c1dfc00df06370037c377c00df0b550037c1f9400df07ed0037c1fcc00df098d0037c1fe400df08010037c202400df0aef0037c27c400df09af0037c01bc03ff085100ffc320403ff071b00ffc1bb403ff069500ffc216c03ff0aa300ffc2c7403ff012500ffc378403ff0b7f00ffc178c03ff080f00ffc209c03ff081f00ffc30ec03ff081900ffc202c03ff080300ffc1fec03ff098f00ffc1fd403ff07ef00ffc33fc03ff07e700ffc1f5403ff0a2d00ffc1f3403ff098900ffc1f1403ff079100ffc1ef403ff078900ffc1ebc03ff078500ffc09d403ff09ab00ffc1e0403ff091100ffc243c03ff091300ffc02d403ff005900ffc07fc04db03170136c042c04db01130136c23ac04db03070136c1c2404db05450136c0eec04db03b70136c1ca404db072b0136c167404db059f0136c276c04db0b0b0136c247404db08130136c15ec04db06490136c14fc04db026d01e6c15fc079b054901e6c32cc079b042901e6c1b4c079b0af501e6c0234079b0d1301e6c0f34092b053d024ac125407f90545833b81516133e054584d0815160e420545828a836d2060f00070183c35cc060f008d0183c012c060f007f0183c021c060f00010183c233c060f08c50183c238c060f08bb0183c0c2c060d0317808d80c5e1b0e0cf280ffc2c1403ff066700ffc199403ff067300ffc264403ff067700ffc267c03ff0c8100ffc2a8c03ff05e300ffc268403ff0ddf00ffc190c03ff031700ffc257403ff097d00ffc2f0403ff0b0b00ffc276c03ff0b3500ffc195c03ff072100ffc15ec03ff01ff02a2c0edc0a8b071302a2c15f40e55) (ReplayFast.packedGroup 4 0x2bf066300afc2b3c02bf0ddf00afc19cc02bf099100afc2ba402bf07b900afc19dc02bf0aeb00afc1f5c02bf07cf00afc1f1c02bf07c100afc378402bf012700afc18dc02bf006f00afc133c02bf062f00afc267c02bf09c900afc268402bf066b00afc19a402bf061100afc286402bf0aef00afc057c11c70b690471c227c11c70a8f0471c2bcc11c7067b0471c19fc11c7066d0471c232c11c700a70471c235411c702a50471c22c411c700e50471c05c411c701950471c068411c701ad0471c010411c700c500894232e1bbe08cb83398232e132208cb85748232e0f7208cb833b8232e15d608cb83eb8232e0f9e08cb83e38232e0f8208cb86f08232e0d6a08cb80b88232e032a08cb80d38232e065e08cb81c7837e2113f0ddf044fc19cc113f0991044fc2ba4113f07b9044fc3264113f06af044fc1b5c113f07bd044fc053c113f07af044fc064c113f01a1061e4057e0cc6015f86ef8057e0ce6015f84c88057e15d2015f83dc8057e0cee015f85758057e0fae015f83e78057e0f8e015f83e08057e1bc2015f80938057e0c6e015f82678057e0c5e015f84cf8057e1392015f84d08057e0cd6015f83348057e0c22015f850c8057e15de015f83118057e152e015f820f8057e15e6015f833d8057e0cfe015f83378057e08f6015f821b8057e0caa015f82be8057e0d92015f80728057e02be089f846c8227e14d6089f814f823520afb001702bec0bbc0afb))
def a3 : List (Nat × Nat) := [(55,0x7f83c01800bf05d82c015c0a004f024011e084), (138,0xd8e0c005d027810003e01e00ec06002a010007c03400e), (175,0x1c60aa80ff07c03c01dc0c606002fc1600ae053028013c090047822010808003e81c40d406602800bc022006), (255,0x3e010107f830017409e048020007c030017804001c006), (310,0x6002b810007d03700f806002f016808001c00b), (314,0x6002b810007d03700f8076030017808001c00b), (387,0x10107f83d81e00ee06783181800ba057029814009e04b0210100071030014407c036017804401c006), (395,0x5a62aa04bc13c09002800f806002000f804401c007), (486,0x2020ff05601f00c002c), (586,0x4041fe0e105401f0082039), (670,0x6942020ff06002b810006e03000f8076030017808001c00b), (674,0x100078037819e0c905002100e0060), (675,0x1c08ce60f606f033c1960c604b0180098048), (676,0x2020ff07803001740ae04802000e206e030014007c02f010004401c006), (702,0xf004802000fa071034014006002d010004401c00b), (1103,0x155034a0f806002b0150080038814007c030016008002200e), (1125,0x38c03fc1e00ee06783181800ba054028013c08003e81c407c03001600a002200e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadd83ea82b7601ca0add83e682b760f8a0add83de82b760f5e0add861e82b7602360add80d082b7602260add80618064a0d770ddf035dc19cc0d770991035dc2ba40d7707b9035dc1f1c0d7707c1035dc37840d7706b5035dc1f0c0d770c6b035dc1a740d7706bb056ec039415bb07c9056ec1f9c15bb006d056ec2c7415bb07bd056ec1fbc15bb07af056ec2cf415bb07f5056ec263c15bb07fb056ec200c15bb080b056ec204415bb0d05056ec045415bb0d3b056ec05bc15bb008d056ec069c15bb0b93063042b0e1bbe0ac3809382b0e0cee0ac3857582b0e0fae0ac383e782b0e133e0ac3833482b0e13460ac3851782b0e14820ac3868682b0e02360ac380d682b0e00820ac380648064a148307030520c17940e010a2f86ef828be05a20a2f80a7828be063e0a2f81978064a13470ddf04d1c19cc1347099104d1c2ba4134707b904d1c1ad4134707c304d1c0394134707c904d1c0434134707bd04d1c046c134701ad04d1c1ebc1347004304d1c2e4c134700150630425f60db2097d82f28227a12bf00df04afc005c12bf010d04afc046c0085092d8567824b6040e092d86ef824b60ce6092d84c8824b615d2092d83dc824b60cee092d8575824b60fae092d83e7824b60f8e092d83e0824b61bc2092d8093824b6133e092d84d0824b60c46092d854b824b60afa092d8465824b605fe092d817e824b611c6092d83e5824b60d92092d834f824b60d9e092d85a3824b60fa2092d8036824b6163a092d83ea824b60f8a092d867f824b60f7a092d83fa824b60f5e092d859e824b6131e092d83fd824b61006092d8405824b61022092d8682824b6022a092d869d824b602de092d8046824b6034e092d85c98318211c7066b0471c19a411c70aef0471c2ba411c700a90471c005c11c708d50471c010c11c702a10471c046c11c700bb00894232e1bbe08cb80938232e1bce010c82bec03940afb00df036440c1e040e0307832780c1e1bbe0307833980c1e13220307857480c1e0f720307833b80c1e15d6030783eb80c1e0f9e030783e380c1e0f82030786f080c1e024e030784cf80c1e15da030784d080c1e0cd60307833480c1e0c220307850c80c1e15de030784f880c1e135e0307842c80c1e16aa030783f280c1e0cc6030782fe80c1e060e057d82be8232e11c608cb85f18232e1196092d8053824b611d2092d8547824b61056092d8419824b6104e092d861d824b61016092d8401824b60ff6092d84c7824b60fea092d83f8824b619fe092d83f5824b60faa092d80b8824b60f9a092d80ca824b60f8a092d80d0824b60f7a092d83d7830f211d30ddf0474c19cc11d309910474c2ba411d307b90474c326411d306c90474c1ef411d301710474c1ebc11d301950474c0684187908e383278238e0ce608e384c88238e15d208e383dc8238e16aa08e383f28238e1b9a08e3813a8238e0df208e383f58238e0d4a08e3858e8238e164e08e383f88238e0fce08e383fa8238e0fc208e384c78238e0faa08e383fd8238e0f9a08e384018238e0f8a08e384058238e0f7a08e384088238e0f5e08e38682836120afb0ddf02bec005c0afb017502bec010c0afb01a100ca40c1e0cee0307857580c1e0fae030784cf80c1e1bbe0307833980c1e13220307857480c1e0f720307831180c1e152e0307824980c1e086e0307832a80c1e0ade030782be80c1e0d96030783e580c1e0d92030783e880c1e02e2030783e280c1e032a030783de80c1e0342030783d7835ca02bf0ddf00afc19cc02bf099100afc2ba402bf07b900afc19dc02bf0aeb00afc1f5c02bf07cf00afc1f1c02bf07c100afc18dc02bf061100afc01bc02bf012700afc182402bf01ff00afc378402bf090900afc241402bf090700afc133c02bf049100afc18bc02bf099f00afc268402bf066b00afc19a402bf0a1900afc2bbc02bf09f100afc26bc02bf085900afc0c1c02bf054900afc0bfc02bf02fd00afc2f8c02bf015f0471c1e4411c709890471c1e6411c70a2d0471c31e411c707a30471c1f9c11c707af0471c1fbc11c707bd0471c1fd411c707c50471c263c11c707d10471c1fec11c708030471c202c11c70c3b0471c209c11c7082f0471c2b0411c708330471c312c11c707cb0471c20ac11c70a970471c029c0f85015f83398057e15de015f84f88057e135e015f842c8057e0c6e015f83088057e00de015f83048057e0cee015f86ef8057e024e015f80ff8057e1322015f85748057e0f72015f85758057e0fae015f83e78057e0f8e015f83e08057e1bc2015f850c8057e099e015f83178057e0922015f84838057e120a015f84848057e060e015f82a48057e17c6015f817e8057e05fe015f84cf8057e0cd6015f83348057e16aa015f83f28057e0fda015f83f98057e131a015f83fc8057e1002015f84048057e159e015f80af8238e11c608e985b4823a6079a08e98547823a611d2092d8280824b60d7a092d8419824b6014e082a8474c377c11d305e90474c125411d307030474c1b0c11d301930474c039411d301a10474c06b411d300410474c0314022508e383358238e0cd208e385778238e15d208e383118238e152e08e381e68238e015208e3806f8238e002e08e3846a8238e008608e381508238e023608e3805d8044a02bf067300afc2bbc02bf09f100afc26bc02bf085900afc18dc02bf061100afc01bc02bf060900afc19dc02bf0ddf00afc049c02bf01ff00afc264402bf0ae900afc1ee402bf0aeb00afc1f5c02bf07cf00afc1f1c02bf07c100afc378402bf0a1900afc133c02bf062f00afc124402bf090700afc241402bf090900afc0c1c02bf054900afc2f8c02bf02fd00afc0bfc02bf090300afc267c02bf09a100afc19ac02bf066900afc2d5402bf07e500afc1fb402bf07f300afc263402bf07f900afc200402bf080900afc057c11c705ed0471c1bec11c705010471c05c411c7082f0471c2b0411c708330471c065411c70c4b0471c1b4411c7082b0471c069c11c7032f0471c0e3c11c70a970471c029c1bf1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x15f83358057e0cd2015f83088057e15de015f84f88057e135e015f842c8057e0c12015f84838057e1212015f84818057e03fe015f86f08057e02be0307810380c1e060e08cb83c88232e131208cb83cc8232e145a08cb863c8232e191a08cb83d18232e0fce08cb83d78232e0fde08cb83de8232e0fea08cb83e28232e131e08cb83e88232e0ff608cb84018232e101608cb861d8232e104e08cb85bf8232e10aa08cb84318232e10d208cb84d88232e136608cb846582b0e191e0ac383e182b0e151e0ac3805382b0e10560ac3841982b0e17c60ac3851782b0e10ca0ac382f282b0e10da0ac380b882b0e032a0ac380d682b0e065e0d068465c19dc1197099f0465c26841197066b0465c19a4119706730465c2bbc119709f10465c26bc119708590465c264411970a970465c107c119707cb0465c2afc119700dd0465c20cc11970be3046540c1e0c220307833b80c1e1bbe0307809380c1e03fe0307810380c1e0ce6030784c880c1e15d2030783dc80c1e15d6030783eb80c1e0f9e030783e380c1e0f82030786f080c1e0c5e030784cf80c1e13420307833580c1e0cd20307857780c1e13e2030784d780c1e10b2030785aa80c1e0fca0307856780c1e060e0ac3849682b0e15860add817f82b7605fa0add85f182b7616d20add84be82b76151e0add835d82b76014e0add841582b7610660add841382b7618760add840582b7610060add83fd82b76131e0add83fa82b760fe20add867f82b760fd6) (ReplayFast.packedGroup 1 0x15f86ef8057e024e015f831b8057e00de015f82678057e0ce6015f84c88057e15d2015f83dc8057e0cee015f85758057e0fae015f83e78057e0f8e015f83e08057e133e))))
def a4 : List (Nat × Nat) := [(175,0x10107f83c01dc0c005f82c015c0a004f024011e08704202000e202f), (702,0xba05600bc05600b), (861,0x2f315501800ba054027810006102800f806002f014004401c00b), (1137,0xe0069415c0a604801a80cc05001f00d806002f01680a80500200088038016006), (1140,0x5540d283001740ac05402000fa07102800f806002c014808002200e), (1174,0x2aa03c01800ba05802b81520a604f0240110080038818407c036017804401c006), (1199,0x5702400dc05001f00c005e02d010004401c00b), (1214,0x5540d284041fe0c005602a010007c038814007c030016008002200e), (1233,0x5e606002e815c0a804802000dc05001f00c005e028010004401c00b), (1303,0x3c018008003c81c40dc05001f00c0052020), (1312,0x2020ff05d01f00f003a)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c7826e8171e161605c783248171e0a82053e8147c377c051f06730147c2644051f0ae90147c1ee4051f06770147c2bac051f07d70147c1f3c051f07c70147c1f04051f06110147c07fc051f0de10147c049c051f099f0147c19a4051f0a190147c2b3c051f028f02e3c0c1c0b8f071102e3c2bcc0b8f08e902e3c2c840b8f019302e3c06540b8f063502e3c05bc0b8f017102e3c113c0b8f065902e3c171c166700050599c032c166700410599c0c9c063905c783e18171e0d8605c783e48171e0b8e0b3383de82cce08020b3383d782cce166e07a08590c069c164301a10590c0104164300050590c21dc164307c30590c1a74164300870590c1f2416430d870590c1ef40f5d097d86ef825f60326097d80ca825f602e2097d824a825f60d7a097d8392825f6029e097d82f281c8a11d306af0474c23a412f90af3833582bce0cd20af3857782bce15d20af3835a82bce014e0af3800282bce01620af3802082bce02360af3808582bce02260af3817f82bce05fa0af3807682bce054608d48388c31940e230add035a40c1e1bbe0307809380c1e160a0307833580c1e0cd20307832080c1e0ce6030784c880c1e15d2030783dc80c1e16aa030783f280c1e0fda030783f980c1e131a0307857780c1e13e2030784d780c1e10b20307832180c1e040e0307810280c1e04020307828880c1e060e0711856181c4616fe0711842a81c4610c60711843481c461366071181b881c46114a0711854781c460e220af380d682bce15e60b21817e82c8617c60b21841982c8610560b21805382c860d6e0b21835c82c8609be0b2184ed82c860b02057a8579c343415e7010d0579c1adc15e706b90579c039c15e704df0579c276c15e7058102bd41c461bbe071180c981c46032a0711831a81c4602e20711822781c46092a0711843681c460b0607108452c0dc4114b09a10452c19ac114b04290452c1b34114b09730452c25dc09f5037184d080dc60cd60371831380dc618ca0371821480dc60d72037184b980dc612ee04fa8147c377c051f06730147c2644051f0ae90147c1ee4051f0aeb0147c1f5c051f07cf0147c1f1c051f07c10147c1844051f01ff0147c3784051f01270147c267c051f09a10147c19ac051f06690147c2864051f0a970147c107c051f03710147c0574051f064f0147c1a94051f0add0147c1f2c051f069f0147c1b3c051f0b470147c1f44051f0b1d0147c1f54051f07c50147c33fc051f07bd0147c1fd4051f07af0147c2cf4051f098f0147c1fec051f08030147c202c051f08110147c3414051f0d3b0147c0a3c114b008d0452c069c114b027f0452c0654114b0b930452c229418c10add86ef82b7601ba0add80b682b76032a0add80d082b76035a0add802082b7610f201128352c2bb40d4b09a10352c19ac0d4b0aef0352c27c40d4b09af0352c21640d4b09910352c2ba40d4b07b90352c2d540d4b07e50352c1fac0d4b06a5056ec1b2415bb0b27056ec1fc415bb0abf056ec1f9c15bb07f5056ec1f8415bb098f056ec1f5415bb07fb056ec1f3415bb0803056ec1f1415bb080b056ec1ef415bb0c3b056ec1ebc15bb0827056ec0c5c15bb0d6d0419405761342015d86ef8057615ba015d834180576032a015d80d3805760342015d80d6805760082015d843b8057610f2015d80898057601ba015d8368805760d3e015d86cd80576010e015d833d8057602ba0af38336819fa15bb09c9056ec268415bb0ddf056ec19cc15bb0aef056ec2ba415bb06f9056ec1bec15bb06c9056ec17a415bb0d9b056ec1c0c15bb067b056ec05d415bb067f056ec065415bb066d056ec068415bb08b1056ec010c15bb0d13056ec04d415bb001b053140dc60cd60371833480dc6083e0371854b80dc61bbe0371809380dc6160a037184d080dc60c820371833980dc613220371857480dc60f72037185aa80dc60fca037183f680dc60fe6037184c680dc615de037184f880dc6135e0371842c80dc60c860371810380dc6040a0371810080dc60a220371818380dc60d06037180ca80dc6034e037180d680dc6071e0371846580dc605fe0371817e80dc617c60371818880dc615860371841980dc615820371841580dc60da2037181e680dc60d960371846d80dc60bd20371826e80dc60706037181c480dc616160371832580dc606e2053e8561c1fe4158708010561c2024158708270561c14041587081f0561c30ec158708170561c202c15870b650561c200c158707fd0561c1fdc158704dd0561c2c2c158706490561c15040a7d08cb83358232e0cd208cb820f8232e152e08cb84d08232e021a08cb80858232e01ba08cb843f8232e0da208cb834f8232e010e08cb86cd8232e02ba08cb833d8232e0cda067e8341c05b40d07017101e640c1e0df60307837a80c1e0dee0307826e80c1e16160307832480c1e0a82053e80ffc377c03ff012700ffc19cc03ff099100ffc2ba403ff07b900ffc2bac03ff07d700ffc1f3c03ff07c700ffc1f0403ff07b100ffc267c03ff078f00ffc1a3c03ff068300ffc2c1c03ff098900ffc37ac03ff01ff0183c06b4060f01930183c0654060f016d0183c05bc060f06890183c28d4060f0a970183c05340d0d01ff84c8807fe15d201ff83dc807fe0f1e01ff8583807fe131201ff8516807fe0fce01ff83f7807fe0fea01ff84c7807fe0ff601ff8401807fe101601ff861d807fe104e01ff8575807fe0fae01ff83e7807fe0f8e01ff83e0807fe0f6201ff83d2807fe0f3601ff84c5807fe0f2a01ff84cf807fe0cd601ff8334807fe15de01ff84f8807fe135e01ff842c807fe03fe0307834380c1e191e0307805380c1e1a1a0307854780c1e1056030785f1820ca03ff099100ffc2ba403ff07b900ffc1e3c03ff0b0700ffc262403ff0a2d00ffc1f9c03ff07ef00ffc1fd403ff098f00ffc1fec03ff080300ffc202c03ff0c3b00ffc209c03ff09a100ffc19ac03ff066900ffc2bbc03ff09f100ffc26bc03ff085900ffc2a5c03ff041f00ffc1a2403ff0abf00ffc35b41065) (ReplayFast.packedGroup 3 0x5c783e28171e131e05c783e88171e0ff605c784018171e165605c784058171e187605c784138171e169605c785bf8171e10aa05c784318171e10d205c784d88171e136605c782e3817960e2205e58647817960f8605e5854781796014e05e5841581796106605e585f181796145e05e58432817960bca08e98436823a602e208e980ca823a6035a08e981978341a0e230ddf0388c049c0e2309a10388c19ac0e2306690388c19cc0e230aef0388c27c40e2309af0388c21640e2309910388c2a5c0e23041f0388c1f2c0e230abf0388c03740e23016d0388c20cc0e2301950388c2f8c0e2301ad00864171e0c8205c783218171e040e05c781028171e040205c782888171e104605c786558171e0ffe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15f83178057e1432015f85828057e0cca015f84cf8057e0cd6015f83348057e15de015f84f88057e135e015f842c8057e0bc6015f80af80a3e1356028f830680a3e1216028f848880a3e121e028f848980a3e051e05c783c88171e131205c783cc8171e145a05c7863c8171e191a05c783d18171e0fce05c783d78171e0fde05c783de8171e0fea) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15f85748057e0f72015f833b8057e15d6015f83eb8057e0f9e015f83e38057e0f82015f831b8057e0c22015f80378057e03fe015f86f08057e024e015f82678057e0922) (ReplayFast.packedGroup 0 0x57e1bbe015f83398057e1322))))))
def a5 : List (Nat × Nat) := [(174,0xaa81a508083fc1c80c005d02b815809e04802000c005001f00d806002f010004401c007), (175,0x7f83e81e00ee06002fc1600ae050027812008f04202000e202f), (255,0x1f006002e815c09e048021010007101f00bc02000e), (387,0x5540d284041fe0fa077033c1940c005d02c015c0aa054026811808404001c40a203e017808002200e), (440,0x1a506803281500a2046021009802d), (833,0x4041fe0ac030010407a03b), (850,0x2aa070034a0e405d02b815809e04802100e205001f00e806002f010004401c007), (904,0xe0622c0d2830015c0a904202000e203e01d80bc04000e), (1106,0x1a506803281580a8051023010804c), (1125,0x1a509704782020ff05702a413c06e03000f8076030017808001c007), (1214,0x5002020ff06002a010006001f00ec060020), (1377,0x1c08ce60fa06f033c1940c704d0180098048), (1390,0x1800ae04802000a003e01d80c005e02d010004401c007), (1424,0xbcc554111850415009e048014007c030010004401c007)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc985778032613e200c984d78032610b200c980938032603fe00c986f08032602be00c982e8803260b8e00c9814480326019202cf83c880b3e131202cf851680b3e18f202cf864680b3e191e02cf83f380b3e0f8602cf854780b3e0fde02cf805380b3e0fea02cf841580b3e131e02cf83fd80b3e100602cf840580b3e187602cf841380b3e106602cf85f180b3e0a9a02cf807380b3e157a02cf816780c7e0166031f818f81716065a010a82a6c377c0a9b00c302a6c04340a9b01ad00c9403260c6e00c9803780326099e00c983178032602be00c982e880326051200c98308803260cee00c984cf80326143200c985828032603fe00c986ef803260ce600c984c88032615d200c983dc8032615d600c983eb803260f9e00c983e3803260f8200c986f0803260b8e00c9809380326092200c983348032614ca00c983bf803260f0600c983c4803260f1600c983c2803260a9a00c98352803260bca00c98547803260d7600c983c380326159e00c9848580326122200c9848780326164200c980c980326032a00c9831a8032602de00c980b880326089e00c9832c803260b8a00c9806481c1601960705802081c16064e031c82e2c1f0c0b8b06c302e2c1f240b8b05c50382c1ef40e0b04010382c1ebc0e0b0b3703d041aee0c2206bb86ef81aee024e06bb833981aee132206bb857481aee0f7206bb833b81aee15d606bb83eb81aee0f9e06bb83e381aee0f8206bb86f081aee0a9a06bb835281aee143206bb858281aee133e06bb833481aee15de06bb84f881aee135e06bb842c81aee10ea06bb807281aee0f0206bb848381aee120a06bb848481aee0d76070580d381c160342070580d681c16065e070581c781c1600820705808981c16021a0705806281c1617c60df8835dc19cc0d770ddf035dc049c0d770991035dc2ba40d7707b9035dc19dc0d770aeb035dc1f5c0d7707cf035dc1f1c0d7707c1035dc37840d77054d035dc03940d77099f035dc19a40d770193035dc06540d770171035dc030c0d7706bb03824030e01860711806481c4602260711808d801020e0b0ddf0382c049c0e0b06650382c19dc0e0b0aeb0382c1f5c0e0b07cf0382c19cc0e0b09910382c1af40e0b09a30382c1b0c0e0b02ff0382c16ec0e0b05b90382c30e40e0b0b0b0382c276c0e0b05330382c14d40e0b05690382c19540ae105e584d0817960cd605e5831b817960ce605e584c881796085205e5844f81796132605e584ba8179612e205e5832f817961ac6066e82a6c19dc0a9b099f02a6c2bb40a9b066902a6c2bbc0a9b09f102a6c26bc0a9b085902a6c26440a9b0ae902a6c1ee40a9b0b5502a6c1f940a9b07eb02a6c1ad40a9b0b2702a6c1fc40a9b07e702a6c1fd40a9b07e102a6c34240a9b098f02a6c1f540a9b07fb02a6c1f340a9b080302a6c1f140a9b080b02a6c1ef40a9b0c3b02a6c1ebc0a9b082702a6c30f40a9b083302a6c046c0a9b0327068340a261bbe0289833980a2613220289857480a260f720289833b80a2615d6028983eb80a260f9e028983e380a260f820289830880a2603fe028986f080a26133e02898144815360f22054d84c4815360f32054d851681536191a054d83d1815360fce054d83d7815360fde054d83de815360fea054d83e281536131e054d83e8815360ff6054d8388815361006054d8413815361876080a8144c19dc0513099f0144c2a5c051306110144c286405130b050144c07fc05130ddf0144c19cc051309910144c2ba4051307b90144c2bac051307d70144c1f3c051307c70144c1f0405130de10144c171c051301270144c268405130a650144c1dfc051307830144c1e2c051305e50144c1a94051307cb0144c1a7c05130b470144c1f44051307d50144c1f1405130cff0144c1ef4051307f50144c1ebc0513098f0144c1fec051308030144c202c05130c3b0144c2d2c051307050144c1e1c05130acf0144c242c0513090f0144c0a240a9b01a702a6c06840a9b004102a6c361c0a9b0877004340a26166e028986ef80a260326028980ca80a260c6a028980b780a2602e2028983d080a2618c20289820080a260db2028985c980a26112e0289832580a260a9a028981448238e04f608228382c19dc0e0b099f0382c2a5c0e0b06110382c377c0e0b01270382c07fc0e0b06730382c26440e0b0ae90382c1ee40e0b0aeb0382c1f5c0e0b07cf0382c1f1c0e0b07c10382c37840e0b0a190382c2c140e0b05c70382c17940e0b06a50382c1b3c0e0b0b1d0382c26840e0b07cb0382c2d1c0e0b07d50382c33fc0e0b07f50382c263c0e0b07fb0382c200c0e0b080b0382c20440e0b07d10382c1f140e0b07bd0382c1ebc0e0b0b370382c1a7c0e0b0a650382c1dfc0e0b07890382c1e140e0b08750382c18340e0b00e50382c01b40e0b07810382c04540e0b09070382c240c0e0b06350382c05bc0e0b01710382c24b40e0b07a10382c1b640e0b06d10382c15340e0b05bb0382c157c0e0b092f0382c144c0e0b04010382c183c07b906a586ef81a9615ba06a580b681a96159e06a580ca81a96002e06a580d08010a0bcb0a6502f2c1dfc0bcb078902f2c1e140bcb066b02f2c19a40bcb041f02f2c2a5c0bcb062302f2c18440bcb06c902f2c1a940bcb078102f2c2b3c0bcb090702f2c15f40bcb095f02f2c0bfc0bcb02fd04714171e1bbe05c780938171e134205c783398171e132205c785748171e0f7205c785aa8171e0fca05c783f68171e0fe605c784c68171e0ff205c784008171e101205c785778171e13e205c784d78171e10b205c783218171e040e05c781028171e040205c782d28171e131e05c783fa8171e0fde05c783f88171e19fe05c783f38171e0fd605c783ea8171e145a05c785a18171e170205c783e68171e131205c783e28171e0f2205c783de8171e0f5e05c781478171e0a0205c783888171e0f8605c786848171e106605c785f18171e1a1a05c780d68171e032605c780ca8171e029a05c780b783182051f0db50147c1574051f055f0147c2e340e09) (ReplayFast.packedGroup 3 0x791003ec377c00fb068b003ec04ac00fb06a1003ec1b7c00fb0611003ec286400fb0b05003ec18dc00fb016d003ec065400fb01a7003ec068400fb0d3b003ec341400fb06e5003ec038c00fb0acf003ec1e1c00fb090f003ec244c00fb007d007ac37cc01eb0087007ac174401eb0071007ac361c01eb081b007ac190c1451007d86ef801f602da007d80ca801f60342007d843b801f600fa00f58024803d601ea01148071c377c01c7016d0071c038c02bf006d008a403260c6e00c9803780326099e00c98317803260c2200c9850c80326160a00c9833980326132200c98574803260f7200c9833b8032615d600c983eb803260f9e00c983e3803260f8200c984cf803260cd600c98334803261bbe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1a90071c1ba401c706eb0071c053c01c702d10071c05c401c700e30074c2b3c01d307870074c001401d3090f0074c244c01d300cf0074c21fc1be500e383208038e0c2200e3843a8038e00da00e383c08038e022a00e384848038e01d200e382888038e09e60842803ec19cc00fb0ae9003ec328c00fb0817003ec2c7c00fb0bc7003ec262400fb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6730071c2ba401c70ca30071c1a8401c706df0071c184401c70a190071c2c1401c706430071c081c01c702010071c1b9401c7097d0071c1b8c01c705ed0071c17a401c7) (ReplayFast.packedGroup 0 0x71c1ac401c70bc70071c262401c707910071c377c01c7068b0071c04ac01c7))))))
def a6 : List (Nat × Nat) := [(62,0x169849821e10503fc1800bf05d02b814009e048023c10007101700b404a020), (97,0xae048014007c03901800bc054029012808002200e), (100,0x3fc1e00ee06002fc1600ae050027812008f04202000e202f), (113,0x16984d424c10f082840c10107f83e81dc0c005d02b815009e048023c10007102880f805c020), (327,0x2000e106f03401680a00420180098048), (754,0x5540d284001800bf05b82b015008404001c40a0030016008002200e), (850,0xaa80c0057024010005001f00ec06002f016808002200e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2183e7800860f8e002183e080086133e002184d08008614ca002183bf800860f060021831b800861bbe002185778008613e2002184d78008600fa002184288008619020021837e800860d2a002183738008610b60021855180086024a002186f08008616fe0021841380086187600218405800861006002183fd80086131e002183fa800860fde0021867f800860fce002183ea80086145a002183e6800861312002183e2800860f22002183de800860f12002183c5800860f5e002183c2800860f460021859b8008616120021806480086152e0021835f8008601c6002180d3800860342002180d680086033a002180d88008615ae002183398008615de002184f880086135e002184288008610b6002184c88008615d2002183dc8008616aa002183f2800860fda002183f980086131a002183fc80086100200218404800860e360021858e80086101e0021840a80086103a002184128008616fe0021841380086187600218405800861006002183fd80086131e002183fa800860fde002183f3800860cee002184cf80086152e0021835f800861a1200218418800861072002184258008610920021841f800860c4e002184d08008619fe002183ea800860f9a002183e2800860f7a002183d780086145a002184c4800860f22002186ef8008615d6002183eb800860f9e002183e3800860f820021834a800861bc20021837380086024a002183088008614320021864080086154600218353800860dfa0021831b80086099e0021824880086160a00218332800860c8200218321800860042005582f180156018e00558567801560f0e0055830480156000a005580588015612160055848880156138a00558089801560c7200558073801560002005584218015600aa00e982dc803a6130200e98630803a6089e00e9830d803a602de04b48063c1984018f06770063c267c018f0a970063c1afc018f06270063c1b9c018f0ddf0063c1a54018f01250063c1bf4018f06690063c1904018f06110063c19cc018f09910063c21d4018f060d0063c0394018f006d0063c1e04018f01130063c058c018f09090063c0314018f06350063c05c4018f05110063c0124018f072b0063c18f4018f09850063c259c018f060f0063c282c018f09510063c160c089d00218373800860cee002184cf80086152e0021835f800860c6e00218308800861a1a002183fc80086100200218404800860e360021858e80086101e0021841380086103e0021840c80086102a00218410800860d4e0021834a8008619020021850c80086160a002182e880086018e00218567800860f0e00218002800860162002184888008612260021802480086022600218010803a601ce00e98389803a6108600e982c0815ea018f06430063c19dc018f099f0063c19a4018f06110063c2864018f06410063c21d4018f00e50063c01b4018f07810063c044c018f00810063c021c018f09070063c2414018f09090063c2394018f00c50063c031c01d308c90074c144401d308350074c012401d308130074c15a401d300210074c256401d305310074c206c01d305a90074c09ac01d305710074c18ec0a8d00e386ef8038e032600e380ca8038e029a00e380b783182019306730064c264401930ae90064c1ee4019306770064c267c019309a10064c2bbc019309f10064c26bc019308510064c216c01930b7f0064c209c01930c3b0064c202c019308030064c1fec0193098f0064c1fd401930cff0064c1f54019307cd0064c1f14019307bd0064c1ebc01930b370064c29940193077f0064c1e0c019307ef0064c1f9c01930a2d0064c2624019307910064c1e2c01930b550064c1f94019307ed0064c1fcc0193098d0064c1fe4019308050064c2004019308090064c1c6c01930b1d0064c203c019308150064c2074019308250064c2124019306e70064c377c019306950064c049401930c810064c19ac019306690064c1904019306110064c1b4c019300dd0064c05b401930abf0064c1a94019301950064c20c4019306430064c06b4019301ab0064c20e40193083f0064c0434019301130064c212c019308e50064c20d40193096f0064c210c019308e70064c03fc0193060f0064c005c0193001b0064c1e1c019307a10064c244c01930cf704e2401f60c6e007d8037801f6099e007d8308801f61432007d8582801f60ce6007d84c8801f615d2007d83dc801f60cee007d8575801f60fae007d83e7801f60f8e007d83e0801f6133e007d84d0801f60cd6007d8334801f61bbe007d803e803261afe00c98551803260baa00c983f380326151e00c9820f803260fde00c9859380326191e00c9864a80326193a00c983fa803260fd600c984c48032603fe00c984c7803260f2200c986f08032601d200c983528179200fb006f003ec184400fb0a19003ec2c1400fb0673003ec264400fb0ae9003ec1ee400fb0677003ec2bac00fb07d7003ec1f3c00fb07c7003ec1f0400fb099f003ec268400fb066b003ec19a400fb0a65003ec1dfc00fb0783003ec18dc00fb0ddf003ec2bbc00fb09f1003ec26bc00fb0859003ec032400fb06df003ec2f1c00fb07d3003ec328c00fb068b003ec262400fb0b49003ec1f6400fb0817003ec04ac00fb0de1003ec1e4400fb0cff003ec1f3400fb081f003ec1e2400fb078b003ec1fd400fb07c5003ec209c00fb0785003ec263c00fb07bd003ec1fec00fb07af003ec2cf400fb0b2b003ec1e8c00fb0b37003ec2c2400fb007d0071c1b1401c70a970071c2a3c01c706b10071c029c01c7082b0071c20cc01c7083d0071c213c01c700e3007ac03a401eb0ad7007ac068401eb0193007ac065401eb014d007ac05bc18c100e98321803a6040e00e981028169201c706b10071c1e8c01c70b090071c2cdc01c70bc70071c262401c707910071c377c01c7068b0071c04ac01c706730071c2ba401c70ca30071c1a8401c706df0071c184401c706370071c174401c700e30074c2b5c01d3008d0074c068401d30d3b0074c341412f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x80100ffc202403ff0aef00ffc27c403ff09af00ffc216403ff080300ffc201403ff07fb00ffc263c03ff07f500ffc33fc03ff07d500ffc1f3403ff07c500ffc1ef403ff07af00ffc0c5c03ff0d6d00ffc043403ff011300ffc20cc03ff030f00ffc0bfc03ff02fd00ffc33d403ff050100ffc235403ff007100ffc01a403ff0d8700ffc0ad403ff0c6100ffc041c03ff088700ffc03fc03ff08bb00ffc007c03ff064500ffc1ffc03ff0b0b00ffc144c1451015f84138057e1696015f85bf8057e1046015f842a8057e10c6015f84348057e1362015f84d98057e10ca015f802a821b201eb006d007a404560dae0115836c804560da2011582498015201eb016d007ac005c01eb0163007ac05ac008500e98321803a6040a00e98100803a6051e00e98392803a60e4600e98383803a60b7600e98249803a60ade00e98585803a60a6e05ae8063c1c04018f07030063c1bec018f0ab90063c0154018f067f0063c11ec0cdd007d8248801f6160a007d8332801f60cd6007d8334801f61322007d8574801f60f72007d83c7801f60d32007d834d801f60d26007d8583801f61572007d84c4801f60cfe007d83cc801f60cde007d83d1801f608f6007d83d7801f60f7a007d802a801f60bc6007d8551801f6151e007d820f8326200ab05bb002ac2c2c00ab0cd5002ac14d400ab05c302b04008600de0021830880086143200218582800860ce6002184c88008615d2002183dc800860cee00218575800860fae) (ReplayFast.packedGroup 1 0x3ff00dd00ffc30d403ff066700ffc184403ff0a1900ffc264403ff0ae900ffc1ee403ff0b5500ffc1f9403ff07ed00ffc1fcc03ff098d00ffc1fe403ff))))
def a7 : List (Nat × Nat) := [(16,0x7f83c01800bf05802b814009e048023c108080), (42,0x4001fe0fd07d83e41c20de05c02800f0060), (62,0x1c00d284001fe0cf05f82dc14009003e01e00c0010), (99,0x1a508003fc1f60de05f82e816e0a003e01e00c003a), (100,0x3c01dc0de067830015c0ac048023c10808003800f8076020), (113,0x5a60a0030010003e01d80c0052020), (116,0x8003fc1f60f606f02dc1680a905002100f807803881800a2011), (122,0x2e812007a028010407c03b01800b405402000f804401c00b), (138,0x8003fc1f60de05b82b01520a003e01e00c002c), (175,0x1bbc4e610007f83ec1bc0b805001f00f0060), (255,0xd3855413287001f60b405702b014009e048023c10207103201800a003e01e00ec06002f0168080022007)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc784108031e0cc200c7834a8031e160a00c783088031e0a8a00c783848031e00fa00c7807a8031e1ae600c783c38031e02d600c784858031e121e00c780b18031e00e200c780348031e103600c783d08031e12c200c782008031e0b7604b6803ec1c8400fb0677003ec267c00fb09a1003ec190c00fb01fd003ec157c00fb055d003ec2e340e25001d8010800760cce001d831b8007600de001d8267800760922001d8308800761432001d8582800760cca001d833b80076133e001d86ef800760ce6001d84c8800760772001d81da80076077a001d803e800761546001d82f180076003a00c783748031e0dd600c783728031e00aa00c7855c8031e08f600c78337819fa00fb066b003ec19a400fb0a8f003ec107c040d001d86ef800760ce6001d84c88007615d2001d83dc800760cee001d8575800760fae001d83e7800760f8e001d83e0800760c22001d850c80076133e001d831b8007600de001d8267800760042001d8333800760772001d81da80076077a001d803e800761bc2001d824880076160a001d83328007614ca001d83bf8007615de001d84f8800760bc6001d80638007601d2001d80ff80076040e001d854780076003a015f83c88057e1312015f85168057e0fce015f83f78057e0fea015f84c78057e0ff6015f84018057e1016015f861d8057e104e015f80af8063e16fe018f823d8063e10aa018f83378063e10c6018f85418063e10d2018f84d88063e0cf6018f833c8063e1366018f84328063e0b36086c800ec199c003b0611000ec2864003b0b05000ec1244003b0665000ec178c003b0ddf000ec19cc003b0991000ec2ba4003b07b9000ec19dc003b0aeb000ec1f5c003b07cf000ec1f1c003b07c1000ec267c003b03b9000ec0ed4003b03bd000ec01f4003b0de1000ec04c4003b0c35000ec2724003b066b000ec19a4003b0641000ec1e0c003b0637000ec2d54003b07e5000ec1fb4003b07f3000ec2634003b07f9000ec2004003b0809000ec2bbc003b09f1000ec26bc003b0859000ec1e24003b078b000ec1e14003b02cf000ec2b3c003b0787000ec0c5c003b05bb000ec16e4003b0b0b000ec276c003b0645000ec194c003b04e1000ec2714003b0289000ec029c003b0005000ec02c4003b082b000ec0104003b007b000ec0364003b011b000ec3434003b0313000ec0bf4003b0be3000ec033c003b08d5000ec20cc003b0631000ec063c003b014d000ec0a64003b02b5000ec209c003b0501000ec0154003b081f000ec144c003b071d000ec205c003b0b65000ec298c003b08bb000ec186c003b0069000ec007404b30259003b40a2609220289833280a260bc60289836080a260d7a0289814480c7e08fa0054818bc19ac062f0669018bc2644062f0ae9018bc1ee4062f0b55018bc1f94062f07ed018bc1fcc062f098d018bc1fe4062f0801018bc2024062f0aef018bc27c4062f086d018bc1c7c062f06c3018bc26cc062f0b1d018bc029c062f0005018bc21a4062f080f018bc20ac062f0041018bc218c062f0815018bc046c062f0855018bc2074062f0d0d018bc2124062f0825018bc0bfc062f02fd018bc20c4062f0839018bc20fc062f084b018bc20d4062f096f042140b3e0cce02cf830880b3e143202cf858280b3e0cca02cf82f180b3e1bbe02cf833980b3e132202cf857480b3e0f7202cf833b80b3e15d602cf83eb80b3e0f9e02cf83e380b3e0f8202cf86f080b3e077a02cf81da80b3e026202cf81dc80b3e186a02cf84cf80b3e134202cf833580b3e0cd202cf85aa80b3e0fca02cf83f680b3e0fe602cf84c680b3e0ff202cf840080b3e101202cf857780b3e13e202cf84d780b3e10b202cf843a80b3e00da02cf83c080b3e120e02cf848280b3e121202cf814480b3e014e02cf841580b3e059e031782dd80c5e0b720317861c80c5e1616031784ed80c5e0ca6031782b480c5e061e0317828080c5e0e460317841980c5e0a6e031785f180c5e188a0317838380c5e02360317800680102061f06550187c14d4061f053302b840b3e1bbe02cf81de80b3e076a02cf861a80b3e0ce602cf84c880b3e15d202cf83dc80b3e16aa02cf83f280b3e0fda02cf83f980b3e131a02cf83fc80b3e100202cf840480b3e15de02cf84f880b3e14b202cf843680b3e0e3e02cf839280b3e136602cf858e80b3e10d202cf840780b3e10c602cf842a80b3e16fe02cf841380b3e103e02cf861d80b3e103202cf840580b3e100602cf83fd80b3e131e02cf83fa80b3e19fe02cf83ea80b3e0f9a02cf83e280b3e0f7a02cf83d780b3e187a02cf804680b3e010202cf804380b3e119202cf840980b3e0a6a05308144c1994051305e30144c1b04051306c30144c1af4051305bb0144c30e40513053505854081e1342020783358081e1322020782148081e1326020784ba8081e12e2020783378081e1ac60207836b8081e18ca06c080ffc124403ff0b0500ffc268403ff064300ffc081403ff020100ffc0a3c03ff072500ffc1c8c03ff070700ffc16ec03ff0ab900ffc2c2c03ff067f00ffc191403ff053700ffc137403ff066f00ffc120c0a6100e98330803a61bbe00e981de803a6076a00e98098803a6077200e9861a803a60cce00e98308803a6143200e98582803a6134200e98335803a60cd200e98339803a615de00e984f8803a6135e00e9842c803a6132200e98574803a60f7200e9854b803a6083e00e98074807fe022a01ff8054807fe01ba01ff80b6807fe157e01ff807a807fe03fe020783c88081e1312020785168081e0fce020783f78081e0fea020784c78081e0ff6020784018081e10160207861d8081e104e020780af8081e1066020783188081e17c6020780cd8081e035a010c80ffc377c03ff016d00ffc0ef403ff03b500ffc04c403ff03b900ffc199c03ff061100ffc286403ff0b0500ffc19cc03ff0aef00ffc27c403ff09af00ffc216403ff0acf00ffc07fc040f080b0103c30ec040f08270103c057c040f08330103c18c4040f0d6d0103c06b40335) (ReplayFast.packedGroup 3 0x3bb0074c0edc01d307290074c1cac01d305bb0074c16e401d30b0b0074c276c01d304e10074c194c01d3042b0074c15ac0ad100c786ef8031e0dfa00c783698031e02da00c783398031e132200c785748031e0f7200c7833b8031e133e00c784d08031e15de00c784f88031e135e00c784288031e10b600c785bf8031e104e00c7861d8031e101600c784018031e0ff600c784c78031e0fea00c7867f8031e0faa00c783e68031e0f8a00c783de8031e0f5e00c7859b8031e14ca00c783bf8031e0f0600c783f78031e0fce00c785168031e131200c783c88031e0f1600c785aa8031e0fca00c783f68031e0fe600c784c68031e0ff200c784008031e101200c7838d8031e163a00c784078031e102a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe98623803a6018600e980a6803a60c4a00e98072803a601ce00e983cb803a60f0e00e98421803a6122e00e98485803a6130200e9825a8113a018f06670063c2c14018f06650063c19cc018f09910063c19dc018f099f0063c3204018f0aa30063c178c018f0ddf0063c1a54018f01250063c1bf4018f0a970063c1b4c018f00dd0063c031c01d3) (ReplayFast.packedGroup 0 0xe98632803a61bbe00e98092803a6134200e98334803a60c2200e98331803a602fa))))
def a8 : List (Nat × Nat) := [(14,0x7f83c01800bf05802b814009e048023c108071), (62,0x2000f006f02801080700300144092011), (99,0x1fe0f6078033c1800ba05b82a4140090047821010207001f00bc04001f), (116,0x4d421810506942800fb06002e81600ae056824011e08103e814007c03b01780a4040011), (391,0x3c01d20e407083641ae0a8)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77503dc41e5e0f2e07b88354c1aa40f71077183b881ee20d4b06a503dc41de60ef207b883bac1dd40f59079783cc81eb20d5306a903d641d9e0ece07a083aac1d540f41067f833f81e820cf7067b03d041d6e0eb607a083cac2cdc0f41076783b381e5a0ecb076503cb41d560eaa0796833fc19fc0f2d0693834981e5a0ea3075103cb416be0b5e079483ecc21bc0f2907d782d7821a20fab086f043441f4e135e085a83e8c218410b107cf84d7821620f9b0863042b41f2e10c6085483e4c217410a907c7842f8214a0dcb084f037241f16109e083e83e1c2124107d07c18425820ea0f7f0845041d41ef61096083883ddc2114107107b78423820da0f6b0831041241e2e105a082483c4c207c0f1106db83c581b6a0f1b078d040a41e06103a081483bfc1e040efd07b3840181dfa0d7b0781035e41ec6100606bc83c1c1e0c0ff1077d840081fe20ef7077d03bd41aae0d56077a83d7c1df40fcd0763835581f9a0d7706bb03f2411b608da07e4839bc1d8c0e6d07ab83ef81cda0f53076303eb41da60fbe07d6839ac1da40e6907a783b481f520e2f07dd03ea41c460e2e071083d2c1f3c0e2107a3838b81f1a0e4707cf03e341c1e0e46070683cfc1f340e0d079d839181f120f3707cd03e241e66165e07b683bcc2cbc0f69077783df81ed20eeb07c103d941dc60f8207b083b7c1eec0f61076783d581e720ecb07a503ce419ee0f56067a83afc1e940cf5075b83d381e620eaf07a303cc41d560f4e0b0883a8c1e8c161103bd81de81de20e9b077703ba41d2e0ee2076e82f2c17940ecd05c783b28171a0e8f075f03ad41d0e0eae075483a0c1d440e99073f83a581d1a0e7b074303a041cee0e7e073c839cc1cec0e710677833b8267a0ceb067504cf41e5610d6086483c9c26c410c9079184148208a0f1f0b4b041141e361042081a83c5c2c7c103505a582d28204a0f130819040941e1e101a080683c2c2cb4100d0783840281ffa0f030b2b03ff41dfe0ffa07f68368c1b440fed06bb835d81faa0efb0b2703f541dee0fd207e283b5c2c940fc5076983f081f6a0ec70b1b03ed41d86163207da839bc1f640fa5073585a481f4a0e4b0b3f03e941c8e0fa207ca8390c2d1c0f950717859d81f2a0e2307c903e141c1e168a07c28382c2d040f85067d83ca81e3a0cf3067903c7419ce0ce6067c8338c19c40cf905c382e18219a0df7084d037dc2104106506e5841e820ca0b4b0b2302d241b6e102e05a482d4c16a4101106d185948263a0d7b07fb04c741aee0fea07f08355c1fd40fdd046d823681fb20d5307bd059e41a960f7a07ae833fc2ce40cfd069383d4819fe0f3e098a833dc1e6c1315067984c482c1a0a9b098903c840ede0f2603b782a680eda0a6f078901db414060a6e067881dbc1404076d067983c180eda077b03bd03bd417960ed6076882e3c1d8c0ec105c5839b81cd20b8708710436416be1366086c82d4c203c163905a5840882c720a9b078d03c3414de0f1607868280c1e140f01047b833c819fa08df067b033f411b6131a07f281dec26b40ef903bb84da821ca076f077f053240c7e0f32031f83d180c7e0f5e031f833480c7e114e031f833580c7e127a031f83dc80c7e193207bc818bc2404160102cf848082be20513094304ec409ae128609d2812cc250c13ad02078354832aa040706ab05e4407fe12020ba880c7c240417b1017d848082d9a02bf094304f9403a60e2e00e9800f81b6a018f06330063c2444018f090f0253401be0c5e006f8483801be120a04888010c19dc0043099f0010c18ac0043046f0010c2a5c08d9001d8308800761432001d8582800760cca001d8339800761322001d8574800760f72001d833b8007615d6001d83eb800760f9e001d83e3800760f82001d84cf800761342001d831b800761bbe001d85aa800760fca001d83f6800760fe6001d84c6800760ff2001d8400800761012001d85778007613e2001d84d78007600de001d8267800760922001d8010800760cce001d861a80076003a00c784288031e190200c7838d8031e0dfa00c7834a8031e0dce00c7842d8031e154600c7858e8031e024a00c786f08031e16fe00c782f18031e101e00c784138031e102a00c7861d8031e104200c784058031e100600c783fd8031e131e00c783fa8031e0fde00c7867f8031e0fce00c783ea8031e145a00c783e68031e131200c783e28031e0f2200c783de8031e0f5e00c783d18031e166e00c785848031e018e00e9835f803a601d2015f81dd8057e076e015f83948057e0e56015f855c8057e0b76015f82dc8057e0cfe015f85858057e1036015f84ed8057e0cde015f82708057e04d6015f80388057e0906015f80408057e1872015f80468057e0a6e015f856b8057e040607088074c19cc01d30aef0074c27c401d309af0074c214401d3085b0074c264401d30ae90074c1ee401d30b550074c1f9401d307ed0074c1fcc01d3098d0074c1fe401d308010074c202401d3071b0074c2c7401d3080f0074c205401d3081d0074c209401d30b7f0074c209c01d30c3b0074c202c01d308030074c1fec01d3098f0074c1fd401d307ef0074c1f9c01d306770074c267c01d306bf0074c342401d308310074c20e401d3084b0074c268401d3066b0074c320401d304290074c33fc01d307d50074c1f3401d307c50074c1ef401d307af0074c1e8c01d30b090074c299401d3077f0074c1e0c01d30a2d0074c262401d307910074c1e2c01d308210074c199c01d306110074c286401d30b050074c199401d30aa30074c178c01d30ddf0074c2bac01d307d70074c1f3c01d307c70074c1f0401d306950074c378401d306e70074c049401d306fd0074c30d401d307210074c151401d307090074c003401d3007d0074c010401d3008d0074c046c01d301a10074c343401d300e900afc1cac02bf05bb00afc16e402bf0b0b00afc206c02bf09db00afc210c02bf04e100afc01c402bf065300afc23ac02bf008700afc044c02bf061500afc188402bf0c3900afc0c3c0ad1) (ReplayFast.packedGroup 3 0x181198000203e301f100004035601aa00008031c018c00010325819280002033b019d00004045e022e00008025c012c00010089804480002039701cb00004077e03be000083a2c1d740e8b074703ac41d0e0e86075283a0c1d040e9d073f83a481cfe0e7e074483a5c1d2c0ed9073383a681dca0b8b05c5039941f0e0f8609f083e0c1f0413e107cb83e5827c20f8f07c704f841f160f9e09f083e1c1f3410a107c183e9821420f7f07bf042141ee60f7208428372c1b94108507bd83de8210a0f6f07b7042141bee0df6083483dfc1f14106907b983e0820d20f6b07c3041a41eb60f7e083481ddc0eec0fb105c381dd8170a0f4303bb03ea41b960dca082a837dc1bec1055079983da820aa0eeb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x10500094035e01ae0012803cc01e4002501f380f98004a050f03a100094067e033e0012808cc04640025004d80268004a0117008b00094078603c200128119c0a1c0025) (ReplayFast.packedGroup 0 0x1a380d18018200cb006500304023e011e00608145c0a2c00c1001381708004a020b))))
def a9 : List (Nat × Nat) := [(0,0xab821808c02600b0038010007), (9,0xb5822809402a00d003801800b), (14,0x3fc1e00c005f82c015c0a004f024011e084), (16,0xf006002c415c090), (37,0x88821808c02600b0038010007), (38,0x88822809402a00d003801800b), (49,0x8c821808c02600b0038010007), (50,0x8882600b0038010006402c008), (55,0x1ec0b805b82c811e087), (60,0x8e822809402a00d003801800b), (68,0x8f821808c02600b0038010007), (69,0x8f822809402a00d003801800b), (71,0x8f82600b0038010006402c008), (99,0x1f40bc05d82c811e08b), (106,0x94821808c02600b0038010007), (107,0x94822809402a00d003801800b), (116,0x1fc0cc05601f802200d), (130,0x96822809402a00d003801800b), (139,0x97821808c02600b0038010007), (140,0x97822809402a00d003801800b), (175,0x2cc076035), (190,0x3b41980c5), (199,0x3901980c5), (206,0xa0821808c02600b0038010007), (207,0xa0822809402a00d003801800b), (209,0xa082600b0038010006402c008), (229,0xa4821808c02600b0038010007), (239,0xa6821808c02600b0038010007), (240,0xa6822809402a00d003801800b), (248,0xa7821808c02600b0038010007), (249,0xa7822809402a00d003801800b), (255,0x3901900c5), (257,0x15fc19c04e), (259,0x15fc190048), (281,0xb0822809402a00d003801800b), (300,0x5b02d0166032), (309,0x5d02d8166032), (323,0xbf822809402a00d003801800b), (324,0x5d02d81680b3), (325,0xb082600b0038010006402c008), (359,0x72033018a044), (395,0x66032018a044), (399,0x2bf86941580a8), (402,0xb8821808c02600b0038010007), (475,0xad408a0430210014006), (477,0x76907f03e00fc078), (478,0x135c200080), (566,0xce4621), (567,0x6c834a0f4), (573,0x6c834a074), (640,0x2aa022810800a), (667,0x2aa0218108006), (678,0xafc555), (722,0x35883580ac054), (724,0x1b10d36054), (727,0x76907e03e00f8078), (737,0x76907f03f00fc07c), (738,0xb9811c00e), (739,0x88c40b), (754,0x904447), (824,0x6c8348040), (825,0x6c83480c0), (826,0x348070), (827,0x3480f0), (828,0x15f8120010), (829,0x2d515ac13801c), (830,0x2b51554120010), (831,0x56b04e0260038018), (841,0x2d515ac130018), (850,0x2e8169c144022), (852,0x5d0051027804401e), (853,0x32f188416c036), (861,0x32f188417403a), (862,0x197c19804c), (872,0x197c190048), (877,0x35883680b4054), (882,0xe8470307503900d4064), (893,0xe8470307303900cc064), (898,0x174c150028), (899,0x5fa05602a0058028), (904,0x5d105602a0058028), (907,0xc405f9), (912,0x17e015802c), (913,0xbf45d3), (914,0x17ec15c02e), (921,0x26b12b41dc06e), (922,0x62205a02b806802e), (923,0x5f905a02b806802e), (924,0x61c2e7), (925,0x66c30f), (926,0x6bc337), (927,0x71435f05902c0064030), (928,0x1da0e2c17803c), (929,0x1ef0ed417c03e), (930,0x8143df0650318094046), (933,0x256120c1d0068), (936,0x1698130018), (938,0x5a804e0260038018), (939,0xb4c57f), (941,0x2d415fc13801c), (943,0xb5056b), (944,0x1880168034), (945,0xcbc623), (946,0x2d415fc130018), (947,0xb5457f04e0260038018), (948,0xc445fb), (949,0x188c16c036), (951,0xba05a9), (952,0x2e916a4144022), (954,0xba45a7051027804401e), (955,0xba45ab), (956,0x16ac144022), (957,0x62105d02d8074036), (958,0xd34673), (959,0x6730660320098048), (960,0xdd86c5), (961,0x34e19cc19804c), (962,0x1a7419c04e), (963,0x3581a6c19c04e), (964,0x3771b141ac056), (965,0xe286ed), (966,0x3771b141b405a), (967,0x1bbc1c0060), (968,0x3811bb41c0060), (969,0x1dac1f0078), (970,0x169813801c), (971,0x5a9051027804401e), (972,0x38b1bb41c8064), (973,0xbf05d1), (974,0x2fd174415802c), (975,0x17e0150028), (976,0x1dac1fc07e), (977,0x174c15802c), (978,0x2fd1744150028), (979,0x31117e4168034), (980,0x17ec168034), (981,0x31117e415c02e), (982,0x39f1c541cc066), (983,0x188c17403a), (984,0xd3865f), (985,0x34e19cc190048), (986,0x3a01c5c1cc066), (987,0x39f1c541d406a), (988,0xe8071507503980d4066), (989,0xe7c717), (990,0x3a01c5c1d406a), (991,0xe8471707503980d4066), (992,0x3a083c00e4070), (993,0x76a39f83c00e4070), (994,0xe86072), (995,0x1da0e7e072), (996,0xed0741), (997,0x1da8e82072), (1000,0xed4743), (1003,0x1dac1f807c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x406822dc18a408b5045783148115a08bb0629022e410be127e042e81eac23ec07a903e9830880fa207db061101f640f9e0c2203e681f5c184407d50843830582982079f08fb01e740f4e11f603d28292c190c0a49052f8321814ba07a308fb01e8415ce0caa057282bcc19540af10575832a815d20a4f06430293413960c7604e4827ec18fc09f904f9831f813e209ef063f027b40fce0c2603f281fbc184c07ed03f5830980fd20893094102244109e11fe04268214c23fc0851044384a08110a0883094102204111e128204468222c250408890417830f8105a0a5b064302964164e0cb6059282c8c196c0b21084184538297a0b0b065902c2416260cb2058881ecc23f407b103db847e80f6a07bb08fd01ee414a60c8605288300c199c0c010423847f8108a0b5b065f02d6415a60ca6056882c3c19640b0d045983148116208bf0629022f417860cca05e082edc19940bb50409830e810220807061d0201410160c3a04048243c18bc090d04378311810da090b062f0242420fe11e608ae841ec23cc115903fd830b80ff20ac7064f02b14156e0c9e055a82b0c193c0ac1055d8327815720b63065f02d8416ce0cbe05b282dac197c0b6905c98331817220acb064f02b24157e0c9e055e8200c186c080104a783198129a0bbf066502ef417360cc605cc82e5c198c0b9505cf83318173a107709d106ef410660c3e0418820dc187c08350415830f810520b6f065f02db4159e0ca205668263c18dc098d04cf831b8133a085b093f0216410ce127e04328262c18dc09890431849f810c2084b08ff0212412960c6604a48256c18cc095904d182688377a09af04d706ef4136609b20dde826ac13541bbd044b83138112a08ab0627022a411360c4e044c8229c189c08a5049b83188126a092f0631024b415de0caa057682b8c19540ae105fd8333817f20c0b066703024180e0cce06028303c199c0c0d05ff8333817fa093b0631024e412660c620498824fc18c4093d058d832c816320b17065902c5420e611f60cac841bc1854191506ad835682dd2106b091905cc40256012a0ba48419c197416f9083182fd82e82105b065b05ce420ae12860bae8414c2b1c04d508258564809aa10470943056f4208612860ae4840fc2344147d081d84a08282a1037093f05064206611820a76840bc230414e90815832e8278a1027065d04ef420460cba09dc8407c197413c1080d8460829b210130615048e4201e0cba09e48402c1854123d0803832382c5a10030647058a41ffe0c8e0b1283fec191c162107fb831c825120ff3063904a641fde0c960b0e83fac1864125d07f3830c824c20fe3064b058641fbe0c7a095083f6c18f4129d07eb831e8254a0fd3063d04aa41f9e0c9a0a0283f2c26fc04d507e3830c824ca0fc30615049141f7e0c2a092083eec191c160507db847d831d20fb3063904a441f560c72094a83e9c18e4128d07cf8308828620f9b063d04ab41dce0cb60ce883b6c192c15fd075d832582bf20eb3064b057d41d4e0cc209ea83a7c198413d1074d8330827b20e93066104f341d1e0cc209ee81e4c250c139d03c7830f827fa075f093f050b40eb612820d2081d5c2454150d03a9846082912074f0963051040e96126e09a881d1c250c13a902b5815a8235205330299046a40a56052a08d481d0c0f2411a9038181c08235206b30359046a40d2e069608d48186c0c3411a902fb817d8235205bb02dd046a40aee057608d4815cc0ae411a902b7815b82352056702b3046a40ab6055a08d48155c0aac11a902a9815482352054b02a5046a40a8e054608d48150c0a8411a9029d814e823520537029b046a40abe055e08d4814fc0a7c11a902b1815882352054f02a7046a40866043208ba8108c08441175037f81e3822ea06930349045d40c2e061608ba813cc09e4117502678133822ea04930249045d408ae045608ba8112c0894117502238111822ea04430221045d40876043a08ba810dc086c11750217810b822ea06af0357045d408a6045208ba81bec0dfc11750215810a822ea05b702db045d40ad6056a08ba8116c08b4117502138109822ea043f021f045d408be045e08ba8113c089c1175004f80278298a068f034705314099604ca0a62810cc086414c5020f81078298a036b01b50531404d6026a0a628051c028c14c50075803a8298a00bf005f053140d5606aa0a6280bfc05fc14c5037b81be8298a00a70053053140a6605320a6280dcc06e414c5005180288298a015b00ad05314074603a20a6280adc056c14c5034581bd829e206130345053c40b7e06120a78816cc0b6414f10295814a829e204ef0277053c4098e04c60a788123c091c14f102118108829e2039f01cf053c406de036e0a7880d9c06cc14f1018b80c5829e202b30159053c404ce02660a788078c03c414f100c18060829e2015700ab053c4028601420a788039c01cc14f1005d802e829e2009f004f053c400ee00760a788011c008c14f100118008829e20497024b016f4004e002602de8173c0b9c05bd039381d780b7a06730339016f40dbe072602de8172c0b9405bd02e3817180b7a05d702eb016f40b2e06de02de8161c0b2c0585036d81d680b0a066f0337016140b26059202c28163c0b1c058502c5816280b0a059b02cd016140dae06da02c2819ac0cd4148d02bf815f8291a057b02bd052340b0605820a468174c0dac148d024b81748092a04af025701254094e04a6024a81c8c0eac0495033381998092a0527039101254094604a2024a8126c09340495024f81278092a04ab02550125408c60526024a8000c000404610239811c808c2047b023d011840da6075202308198c0cc40461023b811d808c2046b02350118408de046e02308148c0a44046101f581b4808c2026f01f5009b401e6074e0136803bc01e400ed038d81d2801da0657032b003b40a36071a007680d2c069400ed011d808e801da00f7007b003b40246012200768031c0a3400ed006180318018201b700db003040ca6074600608170c0ca400c1) (ReplayFast.packedGroup 3 0x3f1830980fc207df061301f7412360c5e048c8265c18dc099504c9831b81322099b06370266411d60c5604748239c18ac08e504718315811c208d7062b0235414ae0c86052a825cc18d4097104798316811e209b704db06ef4134e09a60dde821ec188c087904398311810e208770623021d4215e0c2a088a842ac1854111d08538307829ba0a7f0649029f413ee0c7e04fa827fc18fc09fd08518453829aa109f08a70534418e60c7208b28426c18e41169063d831e822da1097060b0533413b60c7604ec8274c18ec09d1050b83208142a09d7063b0275421260c8209c48423c18f41171044f83138113a07bf08fd01ef40f8611fa03e08422c22ac116103f9830980fe20797060901e54101e0c3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6330254416560cb6059482cbc196c0b2d04b5831a812d2096f0635025b412ce0c6a04b28247c18bc091d04898317812220917062f0245412ae0c6604aa8258c18d40961) (ReplayFast.packedGroup 0 0x62d8307829c208a3062702284178e0cca05e282ecc19940bb105dd8332817720953))))
def a10 : List (Nat × Nat) := [(0,0x6b02180ec05e02c015c08c02600b0038010007), (8,0x848088014006), (9,0x7502280f406e03601ac09402a00d003801800b), (17,0x868088014006), (29,0x878088014006), (39,0x15006802200e0060014006), (40,0x10902a00d0038018), (41,0x10d02a00d0038018), (46,0x8b8088014006), (47,0x11702a00d0038018), (48,0x4c02180b004601c009804001900b0038010007), (49,0xb082700b803c010007403400c), (57,0x8d8088014006), (58,0x11b02a00d0038018), (59,0x4e02280b804a01e00a804001d00d003801800b), (60,0xbf82d00e803c01c00d4064024), (61,0x8882700b803c010007403400c), (72,0x8f82700b803c010007403400c), (74,0xac03080b0042011), (80,0x908088014006), (81,0x12102a00d0038018), (85,0x928088014006), (86,0x12502a00d0038018), (96,0x938088014006), (109,0x9482600b0038010006402c008), (120,0x958088014006), (142,0x9782700b803c010007403400c), (153,0x998088014006), (154,0x13302a00d0038018), (155,0xa782d00e803c01c00d4064024), (172,0x9c8088014006), (173,0x13902a00d0038018), (191,0x13d02a00d0038018), (197,0x9f8088014006), (210,0xa082700b803c010007403400c), (217,0xa28088014006), (218,0x14502a00d0038018), (219,0xa38088014006), (220,0x14702a00d0038018), (231,0xa58088014006), (232,0x14b02a00d0038018), (250,0xbc83580ec05e02c015c08c016), (263,0x15102a00d0038018), (264,0x1c80b405602a0088014006), (265,0x10903901680ac054), (266,0x10d03901680ac054), (267,0x10f03901680ac054), (268,0x1c80b405602a00d0038018), (269,0x11703901680ac054), (270,0x11b03901680ac054), (271,0x12503901680ac054), (272,0x12703901680ac054), (273,0x12b03901680ac054), (274,0x13303901680ac054), (275,0x13903901680ac054), (276,0x13d03901680ac054), (277,0x13f03901680ac054), (278,0x14703901680ac054), (279,0x14b03901680ac054), (280,0xb083680f405e02e016c09401a), (282,0x8883580ec05e02c015c08c016), (283,0x8f83580ec05e02c015c08c016), (284,0x9b83580ec05e02c015c08c016), (285,0xa083580ec05e02c015c08c016), (286,0xa783580ec05e02c015c08c016), (291,0xac8088014006), (292,0x15903901680ac054), (293,0x7503680f406e03601ac0bc05c02d812805401a), (294,0x8883680f405e02e016c09401a), (295,0x8f83680f405e02e016c09401a), (296,0x9783680f405e02e016c09401a), (297,0x9d83680f405e02e016c09401a), (298,0xa683680f405e02e016c09401a), (299,0xa783680f405e02e016c09401a), (305,0xae8088014006), (306,0x15d02a00d0038018), (307,0x15d03901680ac054), (315,0xaf8088014006), (316,0x15f03901680ac054), (326,0xbe82700b803c010007403400c), (328,0xb083580ec05e02c015c08c016), (329,0xbe83680f405e02e016c09401a), (330,0x1c80d40660320088014006), (332,0x7203501980c805401a0088038018), (333,0x22e07203501980c8022), (334,0x23607203501980c8022), (335,0x24a07203501980c8022), (336,0x24e07203501980c8022), (337,0x25607203501980c8022), (338,0x26607203501980c8022), (339,0x27207203501980c8022), (340,0x27a07203501980c8022), (341,0x27e07203501980c8022), (342,0x28a07203501980c8022), (343,0x28e07203501980c8022), (344,0x29607203501980c8022), (345,0x2a207203501980c8022), (346,0x3901a80cc06402d01580a8022), (347,0x2b207203501980c8022), (348,0x2ba07203501980c8022), (349,0x2be07203501980c8022), (350,0x47c0e806c0340194088024), (351,0x4bc0e806c0340194088024), (352,0x5840e806c0340194088024), (353,0xa783980ec06e034019c08c026), (354,0x8883980ec06e034019c08c026), (355,0x9783980ec06e034019c08c026), (356,0xa083980ec06e034019c08c026), (357,0xbc83a80f406e03601ac09402a), (358,0xb083980ec06e034019c08c026), (364,0xb48088014006), (365,0x16903901680ac054), (366,0x2d207203501980c8022), (367,0xb78088014006), (368,0xb882600b0038010006402c008), (369,0x9783a80f406e03601ac09402a), (370,0xa083a80f406e03601ac09402a), (371,0xa783a80f406e03601ac09402a), (372,0x5e40e806c0340194088024), (373,0xb083a80f406e03601ac09402a), (381,0x2da07203501980c8022), (388,0xba8088014006), (389,0x16f03901680ac054), (390,0x2de07203501980c8022), (404,0xbf82600b0038010006402c008), (405,0xb882700b803c010007403400c), (408,0xb883580ec05e02c015c08c016), (409,0xb883680f405e02e016c09401a), (410,0x5c40e806c0340194088024), (411,0xb883980ec06e034019c08c026), (412,0xb883a80f406e03601ac09402a), (418,0xbd8088014006), (419,0x17502a00d0038018), (420,0x17503901680ac054), (421,0x2ea07203501980c8022), (426,0x17702a00d0038018), (427,0x17703901680ac054), (428,0x2ee07203501980c8022), (436,0xbf83580ec05e02c015c08c016), (437,0xbc83980ec06e034019c08c026), (438,0xbf83980ec06e034019c08c026), (439,0xbe83a80f406e03601ac09402a), (445,0x17b02a00d0038018), (446,0x17b03901680ac054), (447,0x18103901680ac054), (448,0x2f607203501980c8022), (454,0xbf82700b803c010007403400c), (456,0xbf83680f405e02e016c09401a), (457,0xbf83a80f406e03601ac09402a), (464,0x30207203501980c8022), (465,0x5d02d0166032), (466,0x6d027813608d), (467,0x6e827813608f), (468,0xa20130090045), (469,0x6d03381960ab), (470,0x6582e81580ab), (471,0xe605b02b814e086), (483,0xe0060028413c090), (484,0xc105f82d01660af), (485,0x18c0a604b0238110087), (487,0x1900a804c0240112008), (488,0x1900a8048022410c008), (489,0x190098048022410c008), (490,0x150098048022410c008), (492,0x1980ac04e024011a00c), (493,0x1980ac04e023411400c), (494,0x1980ac048023411400c), (495,0x19809c048023411400c), (496,0x15809c048023411400c), (499,0x19c0ae04f023c114086), (500,0x19c0ae048023c114086), (501,0x19c09e048023c114086), (502,0x15c09e048023c114086), (503,0x1a00b00500244118088), (504,0x1a00b0050024411c088), (505,0x1a00b0050024411c08c), (506,0x1a00b00488238118088), (507,0x1a00a00488238118088), (508,0x1600a00488238118088), (510,0x1b00b8050026412c088), (512,0x1b80bc050027413408c), (513,0x1bc0be04f826812c08e), (514,0x1bc0be050027c12c08e), (515,0x1bc0be050027c13408e), (516,0x1bc0be050027c134096), (522,0x1c00c00508270130090), (523,0x1c00c00508278138098), (524,0x1c00a104f0270130090), (525,0x1800a104f0270130090), (529,0x1c80b40560294144024), (530,0x1c80b40540294144024), (531,0x1680ac0540294144024), (532,0x1c80b405602a014a0a2), (534,0x1cc0b6054029c10c026), (535,0x1cc0ae054029c10c026), (536,0x1cc0b605702a014e026), (537,0x16c0ae054029c10c026), (539,0x1d00b805802a414c088), (540,0x1d00b80548298148088), (541,0x1d00b805802a414c0a4), (542,0x1700b00548298148088), (544,0x1d40ba05702ac11402a), (545,0x1d40ba05602ac11402a), (546,0x1d40ae05602ac11402a), (547,0x1d40ba05702b015602a), (548,0x1740ae05602ac11402a), (549,0x1d80bc05802b414808c), (550,0x1d80bc05682a814808c), (551,0x1d80bc05802b415408c), (552,0x1d80b005682a814808c), (553,0x1d80bc05802b41540a4), (554,0x1780b005682a814808c), (555,0x1dc0be05782a814c08e), (556,0x1dc0be05802bc14c08e), (557,0x1dc0be05802bc15408e), (558,0x1dc0b005782a814c08e), (559,0x1dc0be05802bc1540a6), (565,0x1e00c005882b0150090), (568,0x1e00b105702b0150090), (569,0x1e00c005882b81580a8), (570,0x1800b105702b0150090), (572,0x1e80bc05c02d41640a4), (578,0x1ec0be05b82c814c096), (579,0x1ec0be05c02dc14c096), (580,0x1ec0b805b82c814c096), (581,0x1ec0be05c02dc164096), (582,0x1ec0be05c02dc1640a6), (583,0x17c0b805b82c814c096), (587,0x1f00c005c82d0150098), (588,0x1f00b905b02d0150098), (589,0x1f00c005c82d8168098), (590,0x1f00c005c82d81680a8), (591,0x1800b905b02d0150098), (594,0x1f40be05d82c815409a), (595,0x1f40bc05d82c815409a), (596,0x1f40be05e02ec15409a), (597,0x1f40be05e02ec16409a), (598,0x1f40be05e02ec1640aa), (600,0x1f80c005e82d015809c), (601,0x1f80bd05d02d015809c), (602,0x1f80c005e82e816809c), (603,0x1f80c005e82e81680ac), (604,0x1800bd05d02d015809c), (610,0x1fc0bf05d02d815c09e), (611,0x1fc0c005f82d815c09e), (612,0x1fc0c005f82e815c09e), (613,0x1fc0c005f82e816c09e), (614,0x1fc0c005f82e816c0ae), (615,0x1800bf05d02d815c09e), (616,0x2000bc05c02c0140040), (617,0x2000be05c02c0140040), (618,0x2000be05e02c0140040), (619,0x2000be05e02e0140040), (620,0x2000be05e02e0160040), (621,0x17c0bc05c02c0140040), (626,0x1d00d80680324188088), (628,0x1d00d80648318188088), (629,0x1d00d00648318188088), (630,0x1b00d00648318188088), (635,0x1d80dc068033418808c), (636,0x1d80dc068033419408c), (637,0x1d80d0066832818808c), (638,0x1b80d0066832818808c), (639,0x1d80dc06803341940c4), (645,0x1dc0de068033c18c08e), (658,0x1e00e00688330190090), (659,0x1e00e00688338190090), (660,0x1e00e00688338198090), (661,0x1e00d10670330190090), (662,0x1c00d10670330190090), (663,0x1e00e006883381980c8), (671,0x1f40de06e036c19409a), (685,0x2000e106e03601a00a0), (686,0x2000e106f03601a00a0), (687,0x2000e106f03701a00a0), (688,0x2000e106f03701b00a0), (689,0x1c20de06e03601a00a0), (690,0x2000e106f03701b00d0), (691,0x1e80ec07403941880a4), (692,0x1ec0ee074039c18c0a6), (696,0x1f00f007483901900a8), (697,0x1f00e907303901900a8), (698,0x1e00e907303901900a8), (699,0x1f00f007483981c80a8), (700,0x1f00f007483981c80c8), (706,0x1f80f007683901980ac), (707,0x1f80ed07503901980ac), (708,0x1e00ed07503901980ac), (709,0x1f80f007683a81c80ac), (710,0x1f80f007683a81c80cc), (712,0x1fc0ef075039819c0ae), (713,0x1e00ef075039819c0ae), (714,0x1fc0f007783a81cc0ae), (715,0x1fc0f007783a81cc0ce), (726,0x2000f907a03a01b00b8), (728,0x1f20f607a03a01b00b8), (729,0x2000f907b03d01b00b8), (730,0x2000f907b03d01d00b8), (731,0x2000f907b03d01d00d8), (740,0x2000fd07d03b01b80bc), (741,0x2000fd07d03d01b80bc), (742,0x2000fd07d03d01d80bc), (743,0x2000fd07d03d01d80dc), (748,0x1fe0fa07b03b81bc0be), (749,0x2000ff07b03b81bc0be), (750,0x2000ff07d03b81bc0be), (751,0x2000ff07d03d81bc0be), (752,0x2000ff07d03d81dc0be), (753,0x2000ff07d03d81dc0de), (766,0x2020fc07c03c01c00c0), (767,0x2020fe07c03c01c00c0), (768,0x2020fe07e03c01c00c0), (769,0x2020fe07e03e01c00c0), (770,0x2020fe07e03e01e00c0), (771,0x2020fe07e03e01e00e0), (790,0x21804c00e004001a00a), (796,0x28c06602b013808e006), (798,0x29406a02d013809600a), (854,0xe0047818003c010), (931,0xfe07e03ec1d40da), (932,0xfe07d83a81b40ba), (934,0xfe07e03ec1d40ba), (935,0xfc07d83a81b40ba), (937,0xfe07e03ec1b40ba), (940,0xfc06e836819809c), (942,0xfc070037419809c), (950,0xe006e836819809c), (953,0xfe07803bc19c0ae), (998,0xea06d03381980cb), (999,0xce057027812008f), (1001,0xe606b032018e086), (1002,0xd6067032018e086), (1004,0xe6067032018e086), (1005,0xc80540260112086), (1006,0xf80700364190098), (1007,0xd604f026012e086), (1008,0xb604f026012e086), (1009,0xba04f027013608a), (1010,0xba05b02cc15c02e), (1011,0xfe070037c19c09e), (1012,0xda067033019608a), (1013,0xea067033019608a), (1014,0xea06d033819608a), (1015,0xea06d033019608a), (1016,0xfc07003741b40cc), (1017,0xda05d027813809b), (1018,0xda05d027813608a), (1019,0xfc07003741b409c), (1020,0xe606b03381900c7), (1021,0xe606b033818e086), (1022,0xe006c8358190098), (1023,0xf807003641ac098), (1024,0xf806c8358190098), (1025,0xf807003641ac0c8), (1026,0xd605b0278130097), (1027,0xfe07c03dc1cc0d6), (1028,0xd605b027812e086), (1030,0x1440620130090045), (1031,0xfe07c03dc1ac0b6), (1032,0xfe07b83981ac0b6), (1033,0xf807b83981ac0b6), (1034,0xfe07c03dc1cc0b6), (1035,0x1440620190090045), (1036,0x1440620190098045), (1037,0xe605702a014e086), (1038,0xea05d02b815608a), (1039,0x14a03d813009600a), (1040,0xff05f82d01660af), (1041,0xff06082fc1680b3), (1042,0xce05d02d816604e), (1044,0xcc05d02d816604c), (1045,0xc105f82d016609f), (1046,0xfe077839419c0ae), (1048,0x101072838418202c), (1049,0xfe07c03dc1de0b6), (1050,0xa204f8274136097), (1051,0xb6050827812e086), (1052,0xb90538240112008), (1053,0x2000be05c02c013a040), (1054,0x2640b201d00d0066022), (1055,0x2640b201b00d0066022), (1056,0x2480a401a00b0050025), (1057,0x21002800c0040012006), (1058,0x26407201d00d8068033), (1059,0x29406a02d013009600a), (1060,0x1dc0de068033c18c08b), (1061,0x2100480140060012006), (1062,0x28c06602b012008e006), (1063,0x2480a403200d0050025), (1064,0x24806401a00b0050025), (1065,0x21804c016007001a00a), (1066,0x22c05600f006002e006), (1067,0x22c05601b006002e006)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2682a7c153c18210a3f832082efa147b06350606400a600520c5e851dc24ac18b90a39830e82ee2127f093f05e7428de0cca0c388518c24f4189905f782fb83092145705e7056d4289e0c520ad08137c09bc144d0a25846782892118f08c70518423be11de0a4c8016c00b414550a33831d82d8a0c7f063f05b0428b616b20b5a8504c28241bbd09fd84fe8377a0a8b068102a2428a613420ddc8511c197c1ba50a21832f8372a143b064106e24259612ca0dc284b6c25b41b610a198320836e2142f064f063b4163e0b1e0d8c850ac184c19c10a1381008367a1423064306384283e0c820da88506c19041b550a0b85d983512140f064f06da4280e0c820dba84ffc19041b5909f983208345a132b099506a4427de0c3a0d3c84fac2dbc1a8509f385498362213e3061d063e411fe08fe0cea847bc23dc192d04c1826082f4213df065f05b6427b6194a0b9484f5c1904179909e9831f82ed20823041105c440fee07f60c5284f3c198c176109e5830e82e1213c7065f05e9427860cca0be684efc184c18cd08f9847c82b1213bb093d05604276615c60dde84e1c270c15990093804982b4a13af0629055d427560c820a90828dc146c156509d3832f8295213a3063f05284273e092609f684e2c18cc142109c181d8827d2137f063b04fc426f616ae0b4e84dac1874140d099b81788266a1367063f06ea426c613420dd08207c103c1b9d09af83318369a135b065f06b2426a611ee0c908315c18ac195109a783208320a1347064106ab4130e09860d6884cfc130c1acd099d8332836da132f094306504264e0c460d1084c8c18a41a65098f8327833e2131b061d066e4262e16ae0d4c84c4c18cc19dd0985832f8358a1307093d066c4258e127a0da084abc17b419a90955830b833ea12a706170664417e60bf20bfa828cc146418c50951832083152129f0c4706ef4186e0c360bac84a6c194c17c9094b849e830821293049305ed4251e17ee0dde84a2c18a417890937831482f2a03f701fb0636424ce18b20dde8498c24f4182d092f82f482b2a125b0609055a4248e0cbe0ae6821fc10fc15b1092184c182a92123f0613054e424760c260aa0848ac130c15610901833282aaa11ff0a9906ef417d60bea0aac8230c1184151508fd831482a0211f706150511423c60cbe0a3880c0c0604147908e98478828da097704bb05294239e12860a1c8471c184c149508d5832082d7a11a3064f05ae417ce0be60a148461c187416a508c1833282d42117f061d05a6407b60c8201ec8326c145c1339025f845f8097a006306110018400ce0c2200328138c193404e102738326809ca006f0611001b404be0c56012e801ac1844006900cf83118033a008b06130022422f60c2609a68104c190c0411015583188055202cf063300b3405a60c66016880a9c18c402a50383833180e0a06cb065f01b240d860cbe036081aec197c06b90363832f80d8a0327019306ef4026e0c3e009a804ec187c0139020b83218082a05af0655016b402660c3e0098804fc187c013d00eb8312803aa01db06250076403be0c4a00ee8096c18ac02590189831b80622041b0643010640c160cb603048121c22f404850241845e80902048b08bd012240d0e1186034281a0c230c068100b98310802e2017f0621005f402f60c4200bc801cc184400710179831a805e206f308f101bc40dce11e2037281bac23c406e90377847880dda032b019506ef4065e032e0dde80c8c06441bbd019980cc8377a020706270081404060c4e0100807ec189c01f9038b833180e2a070b066301c240e260cc6038881c3c198c070d039f833280e7a027b062f009e4066e03360dde8089c18a40225010d8314804320223062900884043e0c52010e807fc189c01fd051f828f8265a021706290085405060c5e014081a8c197406a1034d832e80d3205a706550169402ee0c4200ba80f3c190403cd01ef8320807ba073b066501ce407960c8201e480f5c190403d501e98320807a20603065b018040be60cb202f8817bc196405ed0303832d80c0a03bb063f00ee40e560cca03948084c18a40211016383198058a02cb063300b2405860c66016080c3c18dc030d0185831b806120307063700c1405ee0c6a017a8040c187401010087830e8021a008f06130023401060c2600408024c184c009101c7831d8071a038b063b00e2407060c7601c080dec18ec037901c3831d8070a037f063b00df402160c3a0084803fc187400fd0083830e8020a072f066501cb40e660cca039881cdc19940735027f8327809fa050b064f014240a060c9e0280813ec193c04f90283832780a0a03af063f00eb407660c7e01d880eac18fc03a901db831f8076a008706130021400fe0c26003e813dc193c04f501d3831f8074a05ab0655016a422ee0c5209bc809dc18bc0275013f8317804fa0273062f009c40d4e0cba035281a7c23bc069d023f845e808fa04b708bf012d40bd60cb202f481e1c199c0785033d846180cf204bb08bf012e40986117e02608068c188c01a100d383118034a019b0623006640cfe1186033e845cc218c138103c5833380f120783066701e040efe0cce03be81afc197c06bd035b832f80d6a116f093f06eb422d611f60d608459c24fc1b3908b184a083572115f06650671422b60c820d1a8455c187418f508a9830e83462113b061d064f4226e0c820d46844cc19641b490897857b836ba11230af706814223e0c3a0d348446c18741a45052382918364a111705ed0607421d60c460be88439c184c17550871832782e2a10df08a905e1421b60be60c568435c18cc153508698309828ca0bdf05ef052b4118e08c60a4e82f5c17ac14b508678309828ea08cb0465052e421960c660a0e8431c284c1bbd05318322814c20a1f06410287414260c8205088288c19040a21050d8320814320c330619044d40f5e0c1a03d68277c18ec09dd04e7831d8139a0af7065702bd421860c320898842fc18541121085d830a8223210b70619044e4102e0c3a040a842cc183c14e5) (ReplayFast.packedGroup 3 0x7d8340801f2051f064f01474246612320dd88543c26841b7d0a8583148343215070bd506a74120609020d6a81d8c0ec41a7d0a81849e8352a10fb087d06634119e08ce0d52853cc184c1b0d0a778309835ca14eb06130689429ce194e0cfc8538c187419650a6f85ab8349a04d30269065d429b60c520d7a8535c24f41b290a6986528355214cf0ca506cb40f9607ca0ccc8532c18ec19610a6385428356a14c30b0506d94297e0c3a0d28852ec187419110a5b83148321214af0623069b4295612320d308529c2dcc1a490a51848c834721237091b068f40ffe07fe0cda8527c2e1c189105e782f382ef203f301f905db429360c4e0c148206c1034174d0a4b8466831a2148f061d05c8429160c52))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x93d06c842a461a5e0a028546c19941a59063b831d8360a1517097106c5423d611ea0b768521c17b417dd002b801582a52097b04bd0546426e60c520a428340c184c1371) (ReplayFast.packedGroup 0 0x2f8017832e2153b0641066142a6e0c820cbc854cc2fcc199d0a97832083302152b))))
def a11 : List (Nat × Nat) := [(20,0x14f037017807c030017807c02c00b), (21,0x13c08602f011806e02f010007c010007), (22,0x6e02f014009e03e013808003e007), (23,0x19c06e02f014009e03e01800bc012007), (24,0x43809c02e00f003c014006), (25,0x43809c02e00f004001e00a), (26,0x43809c02e008003c014006), (27,0x43809c01e008003c014006), (28,0x43805c01e008003c014006), (31,0x4400a00300100044018008), (32,0x4400a0030010004401c008), (33,0x4400a0030010004401c00c), (34,0x4400a00300088038018008), (35,0x4400a00200088038018008), (36,0x4400600200088038018008), (62,0x10007803781400700300144092011), (63,0x4780bc03e010007c02c00e), (64,0x4780bc03e010007c03400e), (65,0x4780bc03e010007c034016), (66,0x4780bc02000f806802c00e), (67,0x47807c02000f806802c00e), (73,0xa082d815c07102080d803e011), (76,0x4800c00400108070030010), (77,0x4800c00400108078030010), (78,0x4800c00400108078038018), (79,0x48008002100f0070030010), (92,0x4980cc036017009c044006), (93,0x4980cc036014009c044006), (94,0x4980cc03601700a004e022), (95,0x49806c02e014009c044006), (102,0x4a00d003801800a4048008), (103,0x4a00d003801800a404c008), (104,0x4a00d003801800a404c024), (105,0x4a00700300148098048008), (117,0x4a80d403a01700ac04400a), (118,0x4a80d403a01600ac04400a), (119,0x4a80d402e01600ac04400a), (126,0x4b00d803c01800b404800c), (127,0x4b00d803c01800b405400c), (128,0x4b00d803c01800b4054024), (129,0x4b007803001680a804800c), (132,0x4b80dc03e01780a804c00e), (133,0x4b80dc03e01800bc04c00e), (134,0x4b80dc03e01800bc05400e), (135,0x4b80dc03001780a804c00e), (136,0x4b80dc03e01800bc054026), (137,0x4b807c03001780a804c00e), (150,0x4c00e004001880b8050010), (151,0x4c008003101700b0050010), (156,0x4d80ec03e01b80c804c016), (157,0x4d80ec03e01c00dc04c016), (158,0x4d80ec03e01c00dc064016), (159,0x4d80ec03e01c00dc064026), (160,0x4d807c03801b80c804c016), (169,0x4e00f003901b00d0050018), (170,0x4e008003901b00d0050018), (176,0x4e80f403e01d80c805401a), (177,0x4e80f403e01e00ec05401a), (178,0x4e80f403e01e00ec06401a), (179,0x4e80f403e01e00ec06402a), (180,0x4e807c03c01d80c805401a), (188,0x4f00f804001e80d005801c), (189,0x4f00f803d01d00d005801c), (192,0x4e80fe05b01e00ec06401f), (193,0x4f80fc03f01d00d805c01e), (194,0x4f80fc04001f80e805c01e), (195,0x4f80fc04001f80e806c01e), (196,0x4f80fc04001f80e806c02e), (200,0x50018008001e00e0060020), (201,0x50018008001f00e0060020), (202,0x50018008001f00f0060020), (203,0x50018008001f00f0070020), (204,0x50018008001f00f0070030), (205,0x50018003e01e00e0060020), (222,0x5200d00580280124088008), (223,0x5200d0058028012408c008), (224,0x5200d00580248118088008), (225,0x5200d00500248118088008), (226,0x5200b00500248118088008), (227,0x5200d0058028012408c044), (233,0x5300d805c028013408800c), (234,0x5300d805c026812808800c), (235,0x5300d805c028013409400c), (236,0x5300d8050026812808800c), (237,0x5300b8050026812808800c), (238,0x5300d805c0280134094044), (242,0x5380dc05e027812808c00e), (243,0x5380dc05e028013c08c00e), (244,0x5380dc05e028013c09400e), (245,0x5380dc050027812808c00e), (246,0x5380bc050027812808c00e), (247,0x5380dc05e028013c094046), (252,0x6e02f013c09a02a00d004401c00b), (253,0x5200e206502c0134092046), (260,0x5400e00600288130090010), (261,0x5400c00510270130090010), (262,0x5400e00600288138098048), (287,0x5601b007802c8158090018), (288,0x5601b007803001640ac018), (289,0x5601b006002c8158090018), (290,0x5601b007803001640ac048), (301,0x5701b807c02e816809801c), (302,0x5701b807c03001740b401c), (303,0x5701b806002e816809801c), (304,0x5701b807c03001740b404c), (308,0x8003f81b80c205b028012c07c020), (311,0x17f037016c0a004f01f008003e00e), (312,0x5780fc05f02d015809c01e), (313,0x5780c005f02d015809c01e), (317,0x58010006102e01600a0020), (318,0x58010006102f01600a0020), (319,0x58010006102f01700a0020), (320,0x58010006102f01700b0020), (321,0x5800c205e02e01600a0020), (322,0x58010006102f01700b0050), (327,0x10007083781a00b40500210098048), (361,0x5a00f00690330190090028), (362,0x5a00e00690330190090028), (363,0x5a00f007003481980c8028), (378,0x5b00f806d035019009802c), (379,0x5b00e006d035019009802c), (380,0x5b00f807003681a80c802c), (384,0x5b80fc06f035019809c02e), (385,0x5b80e006f035019809c02e), (386,0x5b80fc07003781a80cc02e), (414,0x5d01e807c03a81c80c8034), (415,0x5d01e807803a81c80c8034), (416,0x5d01e807c03c01d40e4034), (417,0x5d00f807803a81c80c8034), (422,0x5d80fc07703901980ac036), (423,0x5d81ec07803b81980ac036), (424,0x5d80fc07803b81c80cc036), (425,0x5d80fc07803b81c80cc056), (429,0x5e010007903a01a00b0038), (430,0x5e010007903b01a00b0038), (431,0x5e00f207603a01a00b0038), (432,0x5e010007903b01d00b0038), (433,0x5e010007903b01d00d0038), (434,0x5e010007903b01d00d0058), (441,0x5e81f407e03d81a80b403a), (442,0x5e81f407c03d81a80b403a), (443,0x5e81f407e03e01ec0b403a), (444,0x5e81f407e03e01ec0d405a), (449,0x5f010007d03a01b00b803c), (450,0x5f010007d03d01b00b803c), (451,0x5f010007d03d01d00b803c), (452,0x5f010007d03d01d00d803c), (453,0x5f010007d03d01d00d805c), (458,0x5f80fe07a03b01b80bc03e), (459,0x5f810007f03b01b80bc03e), (460,0x5f810007f03d01b80bc03e), (461,0x5f810007f03d01d80bc03e), (462,0x5f810007f03d01d80dc03e), (463,0x5f810007f03d01d80dc05e), (472,0xe106f03401800b405002040fe071), (479,0x60010207c03c01c00c0040), (480,0x60010207e03c01c00c0040), (481,0x60010207e03e01e00c0040), (482,0x60010207e03e01e00e0060), (491,0x1940aa04d023811808b), (498,0xf1068033c1820af050027c09c01e), (509,0x7c835c1820a004c824410e018), (511,0x1a505d82dc1560a9053027c136096), (517,0x1bc0a004f826812c08e), (518,0xf1066830414409f0488230108010), (519,0x3b81c20cf051027c122084), (520,0x7c836018209904b024410e018), (543,0x3fc1dc0ec075833417608b), (560,0x3b81820bb05782b411c02e), (561,0x1e20e705782a815208e), (562,0x1820b505682a414c088), (563,0xf106782d015a0a2050024411c084), (575,0x7f83e81ee0bc05d82e416e09d), (576,0x10007c83a016e0b3053828013e08e), (605,0x4001820bb05b82d41600a0), (606,0x1dc0e806082dc1600af054823c108028), (608,0x7f83b81d00e705b82c015e084), (609,0x4001fe0ee05b82cc13e08e), (627,0x1d00d8068032418c088), (631,0x1d00d8068032418c0c4), (644,0x1dc0de067832818c08e), (646,0x1dc0de068033c19408e), (647,0x1bc0d0067832818c08e), (648,0x1dc0de068033c1940c6), (652,0x3fc1e20e1067828011c060), (653,0x8003c41dc0cd06482c0144070), (655,0x3b01c20cd062027412204c), (657,0x1e20c9054828012208e), (664,0x1ec0de06c035c18c096), (674,0x8003c01bc0cf06482800e0060), (679,0xf907083641a20bc05a0268118084), (701,0x1f40ee07603ac1940aa), (711,0x7f83c41c80e105d82bc14407e), (755,0xff07e83d01e20de05f02f0176071), (757,0x1fe0fd07b03781820bb), (759,0x1fe0fa07c83781820b7), (761,0x3f41e20e106b8334140091), (762,0x6941fa0e106082f815a091), (763,0xf907883a01ce0e10648310160070), (764,0x3e41c20de0680304168084), (780,0x23405a01d007003600a), (781,0x3f419a0c1050027413408c), (789,0x3c41780a004281c4082031), (797,0x1e20d006483101600a90510280122084), (799,0x10007083701a00cd0648280118089), (806,0x3a019e0c9062024410e048), (832,0x29011003401600a00490180080022007), (1068,0x21802c00e004001a00a), (1069,0x23405a00f007003600a), (1070,0x22c05601b0078030017), (1071,0x22c03600f006002e006), (1072,0x23405a01d007803600a), (1073,0x2000bc05b82c0140040), (1074,0x17c0bc05d82c811a08b), (1075,0x1a00b00500244118087), (1076,0x1a00b00500244116088), (1077,0x1fe0fd06082ec15409a), (1078,0x1fa0f107083781b00cd), (1079,0x25406a01700b005600a), (1080,0x1fe0e106e03401820a0), (1081,0x1820a904f8244118087), (1082,0x1de0e705c02c0152088), (1086,0x6e028011c07c0300178080022007), (1093,0x1fe0f907a03a01c20d7), (1094,0x1bc0b7050027c13408e), (1095,0x1fe0b704f827412c08e), (1096,0x1fe0fd077038417c0bb), (1099,0x1fe0fa07b03c41dc0e1), (1100,0x1e00ef07683901980ac), (1101,0x1dc0e1067831812208e), (1102,0x1ee0d705f028013e09a), (1108,0x1b20be050027c12c08e), (1109,0x1bc0d904f826813208e), (1110,0x1fe0f1070833c17c08e), (1111,0x1fe0f607883b81c20be), (1112,0x1c80b705782ac14e084), (1113,0x1c80cf065831c14e084), (1114,0x1920b4051024411a089), (1115,0x1de0b6054029c112026), (1116,0x4001780b80580280080036), (1117,0x3b817c0b0057829810c084), (1118,0x34019a0b0050027c12208b), (1119,0x4001fe0ee05f028013e08e), (1120,0x4001fe0ee06f02f816e09b), (1121,0x4001c20d006082f813e08e), (1123,0x77037015c0a004f01f007c03400e), (1128,0x4001c20de0680280136097), (1130,0x3b81bc0d0067826c12e08e), (1137,0x3401600af051028012208c), (1139,0x3c41820ba05a02cc0e2041), (1140,0x1ec0ac05401d007003600a), (1143,0x7f03b81a80c805a02a0088014006), (1144,0x4001f20f607883841920b8), (1146,0x1c20be04f823c10e07e01d00d803c010), (1147,0x7703981b60cf04f822c09c046), (1148,0x7883a81c80d00648310110087), (1149,0x15808e036011006002e00a), (1150,0x3b817c0b705802bc13e087), (1151,0x4001fe0b705802a4140040), (1152,0x3fc1fa0f6077038419e0be), (1162,0x3fc19e0b704f826811c087), (1164,0xc805f02a014009f04e823811a089), (1165,0xe106782c01520a204e824411c084), (1166,0x3401600a9050027c122087), (1167,0x30416009f0488230110087), (1168,0x3ec1d60de06b033c11c086), (1169,0x4001f20f6074035c152099), (1174,0x33c1920a604b024411c087), (1175,0x3fc1fa0f4070836c17807c), (1176,0x3c41c80c105a02c414a084), (1177,0x40017c0bc0548294140040), (1179,0x3b81820b705802bc11c087), (1183,0xf107683a81a00cf06682bc14e084), (1186,0x3c41dc0c105b82bc15408e), (1187,0x4001fe0f905e02dc140040), (1188,0x4001f20e706c02dc152078), (1189,0x3c41c80b40588294122084), (1190,0x3d81dc0e706302c41520a5), (1191,0x50018007d01f00e0060020), (1192,0x5380ce050027812804e00e), (1193,0x3601920c10548280132096), (1194,0x3841920b80548280132096), (1195,0x3fc1f20f4070835c170078), (1201,0x3901680b10578294122084), (1202,0xd283ec1b60c705f02d813e08e), (1206,0x7883a81ca0d0066832418c088), (1217,0x3c41c80b405882bc14a084), (1218,0x4001f20f407402fc16e0b3), (1220,0x3fc1fa0be05d82a813a09a), (1221,0x38416e0b404f826811c084), (1222,0x38417c0b404f826812c084), (1223,0x4001e20e106f033414009d), (1224,0x3fc1e20b705802bc14c08e), (1225,0x3c41920b805802a414c099), (1226,0x6802d015e0ad0510280122084), (1227,0x3d416c0b405982940ea025), (1229,0xb803c0100071037013405a011), (1230,0x4001fe0ee07202ec14409f), (1231,0x4001fe0ee07202dc14409f), (1233,0x3fc1e20e106782dc15e08e), (1235,0x5380dc05e028013c08c00b), (1236,0x3b81d40de06d033c11c087), (1238,0x4001f20f407402dc1660a7), (1239,0x4001fa0ec06e02fc1760b3), (1240,0x6941c20be051027c122084), (1241,0x5300d805c028013401e00b), (1242,0x5f02d814009f04d026011c086), (1244,0xdc04601f00c005e02600b0038010007), (1246,0x8003841a00c105f027c11c01e), (1247,0xa401e40d0057028013c092008), (1248,0xbf01fc0ec07102f013c082037), (1249,0xd985001800b501f00e8060020), (1250,0x5f02f01760b2055027813808d), (1255,0x8003fc1f20f407882dc152078), (1256,0x7603a81a00ce066831011808a), (1257,0xbc02000f20760340160082037), (1258,0xa701fc0dc061027813409400e), (1259,0x9701c40ce03e01b80c005e02a), (1260,0x80036417c0b805a02c0108040), (1262,0x3a11c0c1680a504201a80cc02d), (1263,0x6682d01440a00488234112084), (1264,0x8003fc1fa0f607583781b80bc), (1265,0xbc02000fe079034015c070019), (1266,0x2aa04780bc03e00f8074034011), (1267,0xd986941fa0fa07603701780b4), (1268,0x7083641a00cd0650264118084), (1269,0x7f03dc1dc0e6068033c16c08e), (1270,0x6802c01440a004f8244118010), (1271,0x7d03d417c0bb05b82680fa079), (1272,0x6f035814009f04d026011c086), (1273,0x7f83c41c80e105f02ec14407e), (1274,0x7f82dc1680a204f824411c084), (1275,0x7f838416e0b4051027c11c084), (1276,0x7703781a00cf051026c11c084), (1278,0x1a40a0030010003e01b80c0040017), (1279,0x7703781a00cf066828811c084), (1281,0x77034019e0be05b028813e084), (1283,0x8003841bc0d006482d0140084), (1284,0x10005f02cc1600ab0538288140040), (1285,0x6f02f816e0b4051027c122084), (1286,0x77037819e0c9051024411c084), (1287,0x7703781a00cf064828811c084), (1288,0x7603101680a8038814409e028), (1289,0xa603300e205c026812805a011), (1290,0x88018409e03000c804401c008), (1291,0x8003f01c20d8068033014009c), (1292,0x7883b81c20cf05a028813e084), (1294,0x77034019e0a2050027c11c084), (1296,0xbc02000f206802c00dc066027), (1297,0xbc02000f2076034018406e019), (1298,0x17e07f02e810006e02d80f803e01b), (1299,0x55409701b807c030017803801a009), (1300,0xd2837817c0a2050027c11c084), (1301,0xff07e83c41d60db06582ec16607c), (1302,0x10007703841a00cf05002380c004e), (1304,0xf107202d01660a805282100e2033), (1305,0x10007083601a00cd064828011a088), (1307,0x10007f83f41ec0ee06f036018c096), (1308,0xf706b82f81740a004f827012c08a), (1309,0xd906803301600ac04c824411a010), (1310,0xfc07d03781b60ca05e82e81680ac), (1311,0xf7077033c1900be055827c11c08b), (1313,0x1fe0fd07c83dc1dc0e105a02cc14407e), (1314,0x55409701b80ce03e01800bc05a00e), (1315,0x55408f01780b603e010007c03200e), (1317,0x7b03701b00b6050027813401c00c), (1318,0xfc07603741b40cc05802b415405c), (1319,0x5540a701b80bc057027807c036017), (1320,0xd006782c01520a2050027412208e), (1321,0xcf05b82a414409f04e824410801e), (1322,0xd005802a414a0a2050027412208e), (1323,0xf105c02a414c0a004f824410e071), (1325,0xee05f02e016e0b205802bc14c084), (1326,0x11e05b017807c03b010007c01c007), (1327,0xde05f02dc1440a004f827411c084), (1328,0xff07703901a00cf05f028811c04e), (1329,0x1a5078839017c0b4057828811c084), (1330,0xee07683a01a00cf064831811c084), (1331,0xd006482d01600a2050024411c010), (1332,0xd005a02c015a0a2050024411c010), (1333,0xe406802d01600a5050024411c084), (1334,0x55409701b809603e01b80c005e00e), (1335,0x1a507082dc1680af051027c11c084), (1336,0x11e02f015c07c037017808003e011), (1337,0x55408802400c204f01800b4032011), (1338,0x554088014006002d010006402200e), (1339,0x5a62aa04400a0049018008002200e), (1340,0x5a62aa04400a0030010006c02200e), (1344,0xbe05b82bc15a0a5048823811a084), (1345,0xf1070833c1680a204882100e204e), (1346,0x55409701b807c03b01800bc05200e), (1347,0x1a506f02f81760a2050027c11c084), (1349,0x1e20ee07482f81760b005782a414a0a2), (1350,0x22208003f81b80bc03b01980c005e00e), (1352,0x1dc0d006782f814409f047021009c01e), (1354,0x1c80d005a02bc14a0a00488238108010), (1355,0x10007f03701840ae05002780f804000e), (1356,0xaa806e035815c0a004f02380f806002f), (1357,0x10007f03701840b605002780f804000e), (1358,0x25e08003f81b80bc05b028013c07c00e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90f80958243e0dd6090f83628243e178e090f839a8243e0e6e090f80ba8243e0a9a090f83b18243e0f36090f80ca8243e120a090f83528243e03420ad48251c24d40947090f0251c128c0fc50ad5853a82b5600860ad5800d83182120b02010482c0814120b06e30482c1b44120b08a10482c26ac120b08490482c244c120b04dd0482c14fc1615015d86ef805760c22015d831b805760cee015d801080576003a015d830f805760cd2015d833580576083a015d81e3805760bd2015d820f805761342015d86cd8057608de015d83368057611e6015d83e280576162e015d8095805760cde015d82ac805760ba6015d82ab805760ba2015d82a9805760f9e015d849e805761546015d8311805760c9e015d8582805761392015d83d480576114e015d856a805760512015d8317805761586015d836c805760d92015d83ce8057602e2015d835280576032a015d83ab805760342015d82a680576163e015d84828057602ba0b21853b82c8600820b21829b82c860d960b21830582c8612120b2184508332a163f0935058fc243c0fc508cb86ef8232e02e208cb80ca8232e035a08cb80d38232e04ea08cb846582b3a15870ddf0561c04ac158708f30561c1f14158706770561c2684158709c90561c1d841587046d0561c19ac1587093d0561c19a4158708a70561c1844158700a90561c2c7c158702fd0561c0bfc15870b150561c0a84158702a50561c2114158700dd0561c05b4158701950561c06b4158701130561c02ec158706090561c2b74158709ab0561c0804158702050561c2124158709130561c243c15850b1f86ef82c7e163a0b1f838182c7e01ba0b1f80b682c7e021a0b1f80d680652163b0677058ec19ac163b0669058ec02a4163b08f3058ec229c163b09c9058ec377c163b02ef058ec05d4163b0195058ec06b4163b032f058ec0434163b010b058ec0c8c163b00e1058ec0374163b08df058ec0a9410890ad586ef82b560c220ad5831b82b560cee0ad5801082b56003a0ad5830f82b560cd20ad5833582b56083a0ad581e382b560bd20ad5820f82b5613420ad586cd82b5608de0ad5833682b5611e60ad583e282b56162e0ad5809582b560cde0ad582ac82b560ba60ad582ab82b560bda0ad582e882b560aa60ad583e782b56127a0ad5855182b56160a0ad584e482b560f520ad5845382b56134a0ad5825182b5609420ad5858d82b5605fa0ad5817f82b5615aa0b1d814b82c760d3e0b1d83ce82c760dae0b1d835282c7602960b1d83ab82c7603260b1d82a682c76034e0b1d80d082c76120a0b1d853c82c7600820b1d802182c76010e0b1d802b82c7610ee0b1d863082c76002a0ace8482c0804120b02050482c1b34120b06cb0482c2284120b09ab0482c2124120b09130482c1374120b053f058542286121208a18482822860a2208a182988228609e20b0a814bc377c052f012b014bc1f3c052f066b014bc24f4052f0aa3014bc2c14052f0611014bc2284052f09ab014bc1824052f0903014bc2424052d0b1b833b82c6e0cd20b1b845382c6e0cd60b1b86ef82c6e16360b1d805482c7616320b1d837982c760e620b1d80a582c7603260b1d80d682c76021a0b1d808582c7601c20b1d806f82c76016e0b1d805a82922163709a1058dc2724163707a9058dc19ac1637093d058dc19a4163708a7058dc377c1637069f058dc1b1c1637079d058dc1b5c163706a5058dc052c16370757058dc064c1637054d058dc069c163701ad058dc04341637010b058dc18a4163700b5058dc021c16370885056742c660cee0b19833482c66114e0b19833582c661bbe0b19805482c6605de0b1980ba82c6604da0b1980ca82c66035a0b19819782c66021a0b19808582c6606460b19807082c6611be0b19856a82c66016a0a48858bc19ac162f093d058bc19a4162f08a7058bc2684162f09c9058bc1ea4162f0723058bc1dc4162f075f058bc377c162f069b058bc1a2c162f0679058bc19f4162f0689058bc05d4162f0127058bc1d5c162f0195058bc1a94162f01ad058bc1e6c162f07a7058bc1d8c162f07b1058bc202c162f0c3b058bc209c162f0b15058bc0434162f0a45058bc038413b90b1584d082c560cd60b15817e82c5605fe09dc8589c24f4185d065f832f8308a16230c1f06ef4184e0c260d8e821ac10d41835059982cc830b2154f0aa706a042c3e0cca0c40807ac2f7c1bbd00258012803d20c3b061d067242c36097e0cec8584c19941a710b0786018377a16070bdd06ef42c0618560dde857fc193c18250a1f85ff8377a0c530629050f40c6e06360d2a8549c2a4c1af90517828b8366215fb066505f6417ee0bf60c30857dc30cc1bbd0af986148377a14f70c0106ef428060cca0a008320c190414f509c783098271a01870629006142bde16de0cd080c6c0634190d06338319830120b5705ab05f04048602420bea8579c2fe41bbd0aef85fe8377a0a43052105c142a7e0cca0a9e84fdc199413f509cd84e68377a022b03cd008a4257e0c52095e8576c199c1b81012980948337a004f0027067a42bae004e0cf2818cc0c6419e10ae985538356215cf0613067342b960c820da28571c2a8c1aed0ae18094832fa15bf062906b7411a608d20d80856dc2dbc16e10ad9831482fc215af0665061b42b4e0c520c0a8568c185c171d0acd860e8377a012f009705c942b2e18320dde8564c2e6c1bbd0ac7830e83142158b0613062142b060c520c08855fc2e5c1bbd0abd83048316a156f0629061f42aa609260c068544c184c17450a7f857082eea0a3b051d05cf429f60ca60ab6850dc18cc15510a058013829fa07c703e30544426ee0c9e0a1a80fbc07dc14f909b783328281210f7087b04dd426660c5209b684bec197c13310055857b801520d0b066704be414e60d0a053884a1c250c1bb50abb8309837321573064106e442ad616e60dc68559c1904196d041382098345212830941065742ac60c260d5e8556c18a41af10aab8290831ca154b0613068542a860c260d5082f8c17c41b79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2100aec007402bb03c700aec187c02bb0b0500aec268402bb09c900aec1d8402bb046d00aec1df402bb08a700aec377c02bb063700aec184402bb055300aec17a402bb05d100aec155c02bb0d9b00aec174c02bb055900aec11bc02bb066d00aec19bc02bb08f300aec128c02bb015d0179c1b9c05e7072b0179c1a9c05e706950179c1c6c05e706d30179c032405e707c10179c05d405e701250179c16a405e706fd0179c2dfc05e701950179c269405e708270179c069c05e701ab0179c1bb405e70c3b0179c202c05e707b10179c1d8c05e707a70179c1e6c05e706a50179c1d5c05e7054d0179c0bcc0c1b060d0467c244c119f0acf0467c14fc119f00590467c1e34119f007f0467c233c010d02f3833580bce127a02f3833480bce114e02f384d080bce139202f383d880bce0ec602f383d380bce0f3602f3835280bce0eae02f382a680bce0ec202f3823680bce135602f3828080bce114202f3806f80bce002e02f383c180bce05e600fe8136c377c04db01750136c065404db01ad0136c09b4121f010b0487c02d4159d015d801080576003a015d833b80576078e015d8335805760cd2015d820f805761342015d86cd8057608de015d8337805760946015d83368057611e6015d83e2805760ab2015d82e9805760aae015d82e8805760bd2015d82a9805760f9e015d849e805761546015d820e805760c3e015d858280576114e015d84e4805761bbe015d831b805760c22015d858b8057602ba) (ReplayFast.packedGroup 1 0x2bb07cf00aec19dc02bb066b00aec24f402bb066900aec107c02bb0aa300aec107402bb))))
def a12 : List (Nat × Nat) := [(18,0x17409003d014008203e01d80c005a02a010007c02200b), (19,0x27812005001f00c004e02000f8068022007), (42,0x2000ff07e83ec1f20e105c02800f0060), (75,0x5002200c0040014008203e018006402200e), (97,0x48014007c03901800bc054029012808002200e), (122,0x4001fa0f907203701780b405802941440a004e82100f8040), (138,0x3fc1f60de05b82b01520a003e01e00c002c), (144,0x2aa02b815006e034012407c03801780a404c011), (148,0x33812007f03c81c40c204f01f00bc040011), (174,0x8083fc1e00c005f82b815209e048023c108080), (198,0x6082a0120068028010407e029013004401c008), (251,0x53819c07203701780a804f026812404400e), (310,0x55406002b810007d03700f806e03001780b404000e), (331,0x1a507f83e81c80c005d82b813c0900478210100071035019807c03701780b4040011), (396,0x3c412007103780f005a02a010004401c00c), (397,0x14809703c4190081038816009203e0178038010007), (497,0x3b81da0d005802bc15a0a5048821c05c010), (521,0x1c20d006482c015a0a204c824411e084), (538,0x8003e01e20ed07083781b80d606303101620a905282600c0058), (564,0x4001e20d006683241520a20500244108070), (593,0x17e0b3050827813608f), (651,0xcf06603241680b005682881420910470220108010), (654,0x3a019a0c906082d01600a90510244108010), (656,0x80038419a0c906082d01600910438210090010), (668,0x34a10007f83dc1dc09003e01e00c0010), (716,0x7e83c41de0ed07203841a00bd05c02c01520a205002640c0028), (725,0x7e83e41b80db06c83041780b905a02cc14407c), (760,0xed616008083fc1e20610280134092020), (765,0xfd07c03c41c80e106803041720a204c82100e0060), (777,0x5a60bc04401f008003c81d80c205001c00c4052025010006c02200e), (782,0xaa80ae04801b80bc03e01800bc05a02500f806402200e), (788,0x25c0fa05e02ec1680a204d01b807c03701800bc02e00e), (793,0xd986941fa0fa06d82f81780bb05a02c415a07c), (800,0x14e03901b80bc05a02a014009e02200d805c01c006), (815,0x1b30d284001fa0f907b03c41d80ea07403901c20d0067032418c0b105102100f8060), (834,0x28010107f830015006001f00ec060020), (1085,0x33812006e02f014009e030010005c022007), (1104,0xf607703781b00d0067833411e087), (1125,0xaa81a508083fc1800ae054827810007d037018007c03b01800bc04000e), (1154,0xcbe0fa07b03b81bc0dc06c034019e0ae051026811e084038814405c011), (1184,0x17c0b9055829c14009f047021810801e), (1185,0x1e20c805d82d01660af04f8244108071), (1199,0x2400dc05001f00c005e02d010004401c00b), (1214,0x39810007903b01b80d006702b8124070026), (1228,0x2b00d803e01e00c005e02d015009804800e), (1243,0x2000fe06e03081780b605002680f8076020), (1245,0x33810006e03081780b6050027808003600e), (1251,0x14808803200d0050026812c0920460180080022008), (1254,0x8883c41800ae03880f807003001780a804000e), (1277,0x7f83b81bc0c105f02e815e0a104d823808202e), (1280,0x17e0a002000fe05e02080f807603701980c004001b), (1282,0x2780bc05002480f806e02000f8044018007), (1293,0x4e825c0ae03d01b807c03c01d80c005e00b), (1295,0x2000ff07e83e81f20f107702d01600a204201f80f8040), (1341,0x10007f83f41f20f105a028810807e03e01e00e2040), (1342,0x3e010007903701a00ce06102b813c070026), (1343,0x15502c209003881840bc04f017808003a011), (1348,0x3a01a00c906202c01440a00488220108048), (1353,0x10007f83c41c80de068032c1600a204502100fc070), (1359,0x7002000fe07603081780b004f02480f805e020), (1360,0xb4c55408801840a0030014804401c008), (1362,0xb4c554088014006002900e804401c008), (1363,0x3c01de0e4070833c1960b705a02b414409f048823810806e), (1364,0x4001f20e706b82f816e0b105482940f0036), (1365,0x1d80e106683241680b00510244118084), (1366,0xaa814f037017806e03301800bc03e00e), (1368,0x1a00c805802ac1500a2048823810c084), (1369,0xdc05e028013c07c030017803801a00b), (1370,0x34a0ee06782f81680a2050027c10804e), (1371,0x2780e206e02f010405e02a010007c03400e), (1372,0x1dc0e406f034019e0b0057828811c084), (1373,0xaa816105701b80a003e01800bc040011), (1374,0x3380dc05e027813409202600b0038010007), (1375,0x30013008002c00f8070029010006402c011), (1376,0x15501d407a03601ac09e04d01f00bc054026), (1377,0x7e03e81e00ee06f034019e0c005d02b812008f04202000e206001f00d806602f01680a0040011), (1378,0x5fc19c06e02f014009e030010004401c00b), (1379,0x52023c06802f01600a004901f008003e007), (1380,0x30013008002c00f0070030010006402c008), (1381,0x30012005001f00f0070030010004401c00c), (1382,0x30012005002680f8076038016808002200e), (1384,0x2400b005001c00dc06001f00c804401c008), (1385,0x2b00d804d01f00f005e02d015009802200e), (1386,0x5a62aa04400a0030016808002200e), (1387,0x2b810007f03d01b80bc04101780b405400e), (1388,0x3380dc050027812808c03e01800bc05400e), (1389,0x3fc1ac0c105f02bc14209f04b823810802e), (1391,0x155023e090037014007c030017808002200e), (1392,0x33812008003f81c40c204f01f00bc040011), (1393,0x3fc1d80e4068033c1920bb051023c11606a), (1394,0x155011606e02f013c09a04901b809803e008), (1395,0x2b80dc05001f00c005e02d00c804401c00b), (1396,0x3901a00cf06482e815e0ac055828811c084), (1397,0x4bc13c09002800f806002000f8068022007), (1398,0x4041fe0f807803b81c00de063830017c0b6), (1399,0x8003fc1fa0fb07c83c41680a204201f80e2040), (1401,0x8003fc1f40f9070836417c0b405102100fc040), (1403,0x8003fc1e20e4070835c17c0a2050027c0c001e), (1404,0x10007c83b017e0bc05a02cc1600ad0510244108040), (1405,0x10007e83e41e20e405f82e41680b30528288108040), (1406,0x10007f83d81d20e706f03601ae0c005a02cc14409e), (1407,0x2000fc07883b01d20e106f03681b00ca06202c415a0a5), (1408,0x2000fd07c83b017e0b405982c015a0a205002100f8040), (1409,0x2000fd07c836017a0b405602a41440a004201f00f0040), (1411,0x2000fd07c83d81c80be05b82d01600a505102100f0040), (1412,0xaa812e05702000fe07103701840bc04f01d80cc06002f), (1414,0x1fe0f5072033c1760b805b82d01600a9051027411e087), (1415,0x16a0aa809e04e026010007f03701780b603e010007c03600e), (1416,0x4001fe0fd07c03d81dc0ec072035c1740b705a02c014c0a50510274080025), (1417,0x4001fc0fd07d03e01d80e607203841b80d005d02e016e0b4053029414009903e01d80c0025), (1418,0x3a11c0c34a08403881bc05e02d), (1419,0xe841a507e030015c0ac048021010007101f008002000e), (1420,0x3c01800b605702000fa07203881b807c03001780b404000e), (1421,0xfc07d03e01e00c005e02ec16c0ae056027813408003901c40dc03e01800bc04000e), (1422,0x1e00c004001f40e206e01f00d806603001780b404000e), (1423,0xba050827813608f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b014bc2684052f09c9014bc1d84052f08a7014bc18dc052f05bd014bc12fc052f05e3014bc0cec052f02970377c1bbc0e3f076b038fc1aac0e3f0689038fc1f140e3f07a7038fc1ec40e3f0195038fc064c0e3f079b038fc202c0e3f00f9038fc03cc0e3f0173038fc1a940e3f0c3b038fc31840e3f0827038fc22540e3f0b15038fc01240e3f011b008640a5e0cee0297833580a5e0cd20297820f80a5e0e3e0297817e80a5e05fe0296838fc377c0e3f012b038fc19dc0e3f066b038fc19a40e3f041f038fc00840e3f0611038fc188c0e3f0195038fc06b40e3f010d038fc042c0e3f00e1038fc02dc052d062386ef8188e02560623833b8188e0cd20623807c8188e01e6062380868188e0236062380218188e0092062381028188e0c160de2819dc25fc0677090701d740c861bbe0321830880c860cee032183e780c86160a0321801080c86003a0321830f80c86078e0321832780c860cd20321833580c86083a0321849e80c86083e0321855180c8602ba0321806f80c8602560321831180c861342032184e480c860f520321845380c860c6e0321843b80c86099e0321831780c860922032182f180c860cc20321819080cee0db2033b836a80cee0d3e033b836480cee0e42033b83ce80cee02e2033b83d380cee0d4a033b80ca80cee0ec6033b80d380cee0342033b80d680cee0362033b81c780cee0f62033b840580cee0676071f817e81c7e05fe071f827181c7e11b6071f846c80e2209c706690271c229c09c709c90271c0a7c10a1033b83ab80cee0a9a033b836780cee0cc2033b830880cee0216033b850d80cee0a02033b856780cee1226033b848580cee10fe033b843c80cee010e033b802080cee00e2033b803480cee0c86033b810080cee040a033b836d80cee0f2a033b842480cee0d9a033b836580cee12c2033b866b80cee09c604fc8190c377c0643012b0190c19dc0643066b0190c19a40643041f0190c188c064309a10190c2724064307610190c11b40643077d0190c02a4064301750190c1cbc0643071f0190c1f5c064307030190c16a4064307cb0190c03740643016d0190c1e04064301950190c1e64064301ad0190c0434064302fd0190c0bfc064307bd0190c25bc0f690175833b805d60cd601758334805d60152017586ef805d60256017584d0805d61392017583b0805d6127a01758453805d605de017580ba80c86032a032180d580c860362032181c780c86070a032181c480c860c960321847680c860f8a032180e480c8605fa0321817f80c86162a0321815c80c86104e0321861d80c861016032183d880c860ec60321835d80c860f4e0321806e80c860f360321807f80c8602c60321835480c86003e0321800d80c8600e2025e80e4c23b403930ddf00e4c05d40393019500e4c0cbc039301ad00e4c0bbc0393067700e4c19ac0393066900e4c02a4039308a700e4c2c740393010d00e4c042c0393032300e4c0c840393066d00e4c0384039308df00e4c07240677046f019dc0b740677033b0169421de1bbe08778308821de0cee087783e7821de160a08778010821de003a0877830f821de078e08778327821de0cd208778335821de083a0877849e821de083e08778551821de02ba0877806f821de0256087784d0821de1392087783d4821de114e0877831b821de095e0877825f821de0bc60877832e821de0c1a0877836c821de0d3e08778363821de0e42087783ce821de0f4e08778352821de0ec6087783ab821de0f62087782a6821de101608778351821de06ce087780d3821de0342087780d6821de071e08778464821de002a08778321821de0daa0877861d821de104e087785bf821de0f9608778102821de0d960877818a821de0a7608778466821de02ee0877866b81e52002b0757000ac1534002b0041000ac010c002b0a79000ac021c002b0057000ac21dc002b0c61000ac0054159d08cd836a82336187608cd84138233616fe08cd83e5823360d9e08cd810082336040a08cd818882336062a08cd8366823360d9608cd829d823360aca08cd8325823360a8208cd81c2823360db608cd846982336119a0080829dc191c0a77053b0467c274c0f2508c9836782326154608c98582823260c2208c9808682326021608c9805a823260a6e08c9856782326121208c9844182326110a08c9802182326010208c98043823260c8608c9810082326119208cf82888233e0d9a08cf82d28233e09e608cf82d08276a0d470ddf0351c06540d4701930351c05dc0d4701490630418361bbe060d8095818360cee060d833581836127a060d833481836114e060d84e4818361342060d809381836035a060d8344818360c1a06a3839781a8e0fae06a383e581a8e16fe06a3841381a8e187606a3840581a8e0f6206a383b181a8e0f4e06a383cd81a8e0d4a06a383ab81a8e0a9a06a383518233e05fa08cf817f80a5a0d470ddf0351c04ac0d4706110351c04340d470a450351c0384052d0689804981a8a0c1b0ddf0306c04ac0c1b06770306c18440c1b02f30306c0bf40c1b02ff014b40bce163202f3813680bce15e2054c8093c19ac024f093d0093c19a4024f08a70093c2724024f09a10093c377c024f01950093c05d4024f072f0093c1f5c024f06f30093c1f2c024f0df10093c2dfc024f06a50093c209c024f079b0093c30ec024f07a70093c202c024f07b103b14037e0cd600df849e8037e0cd200df84538037e139200df84d08037e1bbe00df831b8037e0d1600df833c8037e0d2e00df83448037e024e00df83ab8037e0f8a00df83528037e162e00df83cd8037e0f4e00df83b18037e0f6200df84058037e187600df84138037e162a00df806f80bce0d1e02f3806e80bce02da02f3808680bce035a0194806fc198c01bf068b006fc19ac01bf093d006fc19a401bf08a7006fc268401bf09c9006fc1ea401bf0723006fc1dc401bf0ddf006fc18dc01bf05bd006fc12fc01bf05e3006fc1a3401bf0539006fc37b401bf014b006fc037c05e701930179c06b40219) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x93d037fc19a40dff08a7037fc1a940dff0775037fc1e6c0dff07a7037fc1d8c0dff07af037fc1b440dff0163037fc08140dff0071037fc01b40dff0add065a41be60cd606f9833481be6015206f9845381be6139206f986ef81be6032a06f980c981be602e606f980b681be60df206ff837f81c7e0e02071f80a880a620ddf06770377c19a40ddf032d0377c06540ddf01ad0377c0cbc0ddf010d0377c03dc0645032d833b80cb60cd2032d807d80cb601e6032d819180cb6065a010c814bc0c84052f0ddf014bc1844052f0677014bc1f3c052f0b05014bc0084052f001d014bc187c052f03c7014bc193c052f0669014bc19ac052f041d014bc24f4052f041f014bc2a8c052f015d014bc037c052f) (ReplayFast.packedGroup 2 0x7bc19dc01ef0669007bc03dc0dff00dd037fc0c740dff0205037a40c461bbe0311809580c460dfe031183ab80c460a9a0311856a80c460c860311818881c7e1092071f807f81c7e002e0500837fc377c0dff012b037fc26840dff09c9037fc1ea40dff0723037fc19ac0dff))))
def a13 : List (Nat × Nat) := [(10,0x169823c11002800f806e030010007c02200e), (111,0x34a10007f83b81bc0c005f82b815809e0480210100071030008002000e), (123,0xb803c01900ba04001c40d003001780b4056011), (147,0x34a14007e030016c08001f00c005a020), (186,0x1e00c005d027810808003e81e80e206001f00d805e02d014008002200e), (228,0x3c018008003e81d40e206e01f00d806002f01680a004000e), (331,0x3fc1e00c005f82ec15c0a904f024011e08404001c405e02d), (377,0x3c01800b605702000fa07103700f806e03001780b404000e), (392,0xd284e8258110077037819e0c806303001740ae04f024010808003d01c40de05601f00f005e02d015008002200e), (400,0x1fe0fc078030017e0ae054827812008f04202000e202f), (406,0x3c010007103701a007c03d01800bc05a00e), (413,0xf705b02b814e08f), (625,0x6940e406a0330190058028), (669,0xed6178070836419208003b01a0082037), (774,0x7f83f01f40f007203001760b6057027812008f04202000e203e01780b4040011), (785,0x7803001600a905302000e206e01f00f406e02f016808002200e), (836,0xa082d815c09e038810406c011), (849,0x5a60a0030010007d01f00dc060020), (887,0x78030010007103701a007c03001780b404000e), (892,0xd285001f00c005d02000d406601f00c005a020), (1124,0x1ac4aa812e08f04401fe0f7072033c1580a204782100e206e01f00dc06002f016008003e011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x311805380c46015e031183b180c460216031183d880c4601be0311840580c46104e0c3a8177c17b405df064f0177c377c05df06370177c064c05df06850177c125405df02ed0177c11dc05df06b50177c053c0e0102ed86ef80bb6032a02ed80bb80bb6032602ed833580bb6127a02ed833480bb6114e02ed816880bb60d4a02ed835180bb618c202ed80a681aca05a309a10168c272405a307a90168c1e6c05a307a50168c1e9c05a3014703b5405761bbe015d8095805760bda015d8582805760cd6015d849e805760cd2015d8453805761342015d8308805760852015d864c80576063e015d84b98057612ee015d8352805760a9a015d80ae80b46034202d180d580b4618fe02d1810080b4615aa089e80d5c2284035704f700d5c13fc0357090d04d5405761bbe015d80ca805760326015d864d8125201ef05ed007bc17a401ef0677007bc19ac01ef093d007bc19a401ef08a7007bc268401ef09c9007bc1ea401ef0723007bc1dc401ef075f007bc377c01ef0687007bc1a2c01ef0679007bc19f401ef0697007bc1a6c01ef0699007bc0b4401ef014f007bc048c01ef00a7007bc1d5c01ef031f007bc1f1401ef0193007bc1a9401ef0421007bc06b401ef032f007bc1e6c01ef0d9b007bc1e9c01ef046f007bc1d8c01ef066d007bc1ec401ef080b007bc30ec01ef0827007bc037c01ef010b007bc0c8c01ef0a85007bc02bc01ef00b3007bc0bb401ef02a504224037e05fa00df817f8037e0dca00df84b781bea00d700210035c007400d703c70035c187c00d707cf0035c2c1400d706770035c268400d709c90035c1d8400d7046d0035c1df400d7066b0035c24f400d706690035c229c00d70ddf0035c18dc00d706110035c107c00d7041d0035c2a8c00d7015d0035c037c00d707270035c1b9c00d706a70035c1a5400d7071b0035c1b4c00d700c90035c1f0400d701250035c16a400d700a90035c1bf400d70b7f0035c1e0400d704af0035c12fc00d708270035c1e6400d705e30035c1bb400d70c3b0035c1eec00d7065d0035c0cec00d7080b0035c1f0c00d707b10035c1d8c00d707a70035c1e6c00d706a50035c37c400d703670035c069c00d701a10035c005400d706430035c00f400d700fb0035c012400d7060b0035c003c00d704370035c1c2400d706550035c25e400d7056f0035c14ec00d70aaf0035c335c00d705650035c256400d707950035c192c00d7078d0035c05cc00d7006b00d24037e02ba00df83e78037e0cee00df83358037e127a00df83348037e083e00df85518037e083a00df80108037e003a00df81e38037e0c9e00df830f8037e160a00df84538037e139200df84d08037e1bbe00df831b8037e0c2200df806f803de025600f7807b806ae0d4201ab8362806ae178e01ab839a806ae0e6e01ab82a6806ae0ec601ab83cd806ae0d4a01ab80d580bbe099e02ef836f80bbe092202ef80b680bbe0bc602ef80ca80bbe034202ef81c780bbe15aa02ef832180bbe040202ef810280bbe0dc602ef836880a5e052e02ef82a580bbe0b7602ef82b280bbe0a660b0a814bc1984052f06c5014bc19dc052f09a1014bc1bac052f02ef014bc0e14052f064b014bc1594052f092b014bc14cc052f0af5014bc2c2c052f0939014bc16fc052f0967014bc162c09f101ab8335806ae127a01ab8334806ae114e01ab84d0806ae139201ab839b806ae0f3601ab8352806ae0e6a01ab83b1806ae083a01ab8362806ae1bbe01ab8095806ae083e01ab8551806ae0c3e01ab8582806ae0c6e01ab8308806ae095e01ab825f806ae0bc601ab836e806ae067601ab86f8806ae034e01ab80d0806ae002a01ab8321806ae040201ab8102806ae0dc601ab8368806ae01f601ab801e806ae009201ab8305806ae086e01ab84bc806ae0ade01ab84ed806ae155e01ab8279806ae12ba0510801ec03e4007900fb8494803ee093600fb857a803ee0b4e0cd6801ec190c007b0ddf001ec006c007b003d007dc318401f70795007dc185c01f70149007dc015c01f70cd7007dc191c159100f786ef803de0c2200f7833b803de0f9e00f78582803de004200f7800e803de0c3e00f781e3803de0c9e00f78334803de0cd600f7820e803de127a00f7820f803de154600f780ae803de01be00f78095803de134200f784e4803de0f5200f78453803de0c6e00f78190803de01ee00fb8367803ee0d3e00fb8390803ee0f3a00fb83d3803ee0d4a00fb83b1803ee0eae00fb83d8803ee0a9a00fb8405803ee01f601ab8267806ae0d9201ab8248806ae0bc601ab82dd806ae0b7201ab8585806ae0db601ab84ed806ae00e201ab8270806ae085601ab82b4806ae0ada01ab8365806ae040a01ab853b806ae011a01ab80d0806ae010e01ab80ca806ae032601ab8449806ae02de0c60807dc1b5401f70c3b007dc209c01f70b7f007dc1f2c01f70757007dc153401f70ddf007dc04ac01f70aa3007dc187c01f70b05007dc18dc01f70611007dc16f401f704bf007dc178c01f706c7007dc197401f7033b007dc03ec0357036700d5c069c035701a100d5c06b4035708c900d5c00540357064300d5c08040357020500d5c0c54035706cd00d5c1b2c0357053b00d5c152c0ac900fb8331803ee0c3e00fb86ef803ee032a00fb80c9803ee0c6a00fb8318803ee029600fb80a4803ee0dae00fb83a8803ee0b3e00fb8493803ee161600fb821b803ee0b46092e807bc0c8401ef0ddf007bc184401ef0677007bc1f3c01ef0b05007bc008401ef001d007bc187c01ef03c7007bc193c01ef0669007bc19ac01ef041d007bc24f401ef041f007bc2a8c01ef015d007bc037c01ef012b007bc18dc01ef0297007bc133c01ef0491007bc178c01ef0661007bc16ec01ef05b9007bc2c2c01ef09db007bc191401ef0653007bc138401ef042b007bc15a401ef0655007bc15ac01ef056d007bc1bbc01ef02fd007bc1be401ef01a1007bc06ac01ef01b1007bc0cbc01ef00f7007dc0c4401f700fb037fc05b40dff031d037fc08140de9) (ReplayFast.packedGroup 3 0x6370004c1844001304bf0004c1284001306890004c0c44001306a50004c1aa4001307570004c00540013054d0004c0804001302050004c0c84001302fd0004c0bfc001303150004c0c8c001307630004c31ac001301470004c029c001300af0004c033c001300df0004c0024071f000501c7c1d44071f053701c7c2494071f090901c7c151c0a210323858280c8e0f620323835e80c8e0da20323840580c8e11420323861d80c8e13560323841380c8e10920323857180c8e105e0323826f80c8e0b0207be8190c19ac0643093d0190c26840643010d0190c042c064306290190c02d4064300870190c2214159d031184d080c461392031183d480c460cd60311833480c460f36031183d280c460f4e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb38053802ce0ec600b383d7802ce0f6200b38405802ce187600b38413802ce01be00b38086802ce021600b3829e802ce01ce00b38058802ce01660a488004c06a4001301ad0004c0684001301a70004c128c0013066b0004c19a4001304210004c04ac0013061f0004c2c14001309a10004c2724001307610004c11b40013093d0004c229c0013) (ReplayFast.packedGroup 1 0xb383e2802ce134200b384e4802ce0f5200b38334802ce114e00b38335802ce0f3600b383d2802ce0f4e))))
def a14 : List (Nat × Nat) := [(4,0x7420d285041fe0fa07b03b81b00d006782fc1760b305702b41500a104f023c108071030010405e011), (30,0x16982000e106f030010005101b80c005a025010007c02200d), (53,0x3fc1e00c005f82b815209e048023c108080), (89,0x174434a12e08083fc1c80c005d02b815008003901c40c003e01800bc04000e), (111,0x1d08e060e403881bc0c802f), (123,0x2020ff07803841800ae054024010007101f008002000e), (125,0x4001ee0e106f03401800b905b02d0142084), (174,0xd284041fe0f607703841b80d8068033c1800ac054023c10808003880f8040011), (213,0xf607703b01bc0dc06c034019e0cd062028811e084), (331,0x5f02000ff07d83c01c80e106f034019a0c905702b014208404001c407802e), (360,0xba21a505b02a0082039), (374,0x34a14006002d815008003e80f8060020), (375,0xd285002020ff070830017e0b30540200060020), (392,0x3a1174434a12e07202a00e203e01b80c005e00e), (400,0x2aa069425c11e07d02f017609a03700f806e030017808003e00e), (401,0xe8465f07f83d81dc0e406c034019e0bb056828811e0840350198098048)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a50073c039c0247014f0091c0534024700e30091c3184024707510091c1c04024701770091c24ac024709250091c1c0c02470c4f0091c28dc024705b90091c25ec13b500e783188039e0c6a00e7835a8039e02e200e780b78039e0d8600e786308039e0f2a00e782dd8039e0b7200e780a88039e127200e785858039e0d8200e784ab8039e0b8200e782278039e0c4a00e784888110201cb04910072c2c1401cb05e30072c18c401cb09a10072c272401cb07a90072c19ac01cb093d0072c1e6c01cb07a50072c1e9c01cb014f0072c1d8c01cb07af0072c1ec401cb01710072c202c01cb0c3b0072c209c01cb0b7f0072c031401cb00cb0072c16ec01cb05b90072c2c2c01cb09db0072c255c01cb04e10072c14d401cb059b0072c28dc01cb047b0072c120c0cdd00cb83eb8032e0e5e07ca8062c1e4c018b072d03e5402c60c3e00b186ef802c6025600b1831b802c6032a00b1831a802c6032600b18582802c60cee00b18335802c6127a00b18334802c6114e00b18257802c6097e00b18176802c605a200b18352802c6016200c5821080316154600c582f180316016600c58630803160ea200c5845180316125600c580628032e0aca00cb83218032e008600cb81938032e01ca00cb80a38032e019600e783798039e063a00e7832c8172201cb06c30072c1acc01cb05c90072c052c01cb057f0072c1b0401cb059d04ed40316018a00e580a380396029e00e58379803960de200e582a1803960b3e0b0a8062c1b0c018b06b30062c150c018b014b0062c2c2c018b059f0360402ce029200b380a681aca016302ed0058c0654016306350058c19ac0163093d0058c2684016304290058c25cc016309750058c173401630127036c400260cd60009849e800260cd200098453800261342000984e4800260f5200098391800260ee2000983af800260c6e00098343800260d160009833c800260cfa0009834b80026024600098053800260eae0009818f800260f8a00098352800260842000983cd800260f4e000983b1800260f6200098405800261876000984138002601be00098004802c6035a00b18188802c6150a00b18346802c6097e068e8004c19ac0013093d0004c19a4001308a70004c19e4001307570004c1a94001306870004c2684001309c90004c1ea4001307230004c1dc400130ddf0004c18dc001301950004c064c001302d10004c0534001304bf0004c28d40013016f03474001600d60005801080016003a000581e3800160c3e000583e780016160a0005833b800161342000584e4800160ec200058236800160efa0005833580016127a0005833480016114e000586ef800160c6e00058308800160ba2000582ea800160bda000582ab800160ba6000582ac80016001200058393800160dce00058353800160d2a00058640800160e360005835f800160f820005839480016024a000586cd800160b52000580538001616fe000580a78001608de000583c080016104e000580c9800160cde000583cc800161876000581b380016034e000580d080016035a000580d480016035e00058251800161016000583d8800160ec6000583d3800160f3600058352800160eae000582a68001601660005837e80016150a0005800c800160226000584758001601ca000583de80016159e000584b780016000a00b183da802c611ba00ce800cc19dc0033066b000cc24f400330669000cc229c003309a1000cc272400330727000cc1f0400330b7f000cc209c00330c3b000cc202c003307b1000cc1d8c003307a7000cc1e6c003306a5000cc1d5c0033054d000cc1844003300b1000cc031400330537000cc2b3c00330049000cc2284003300190389402ce0cee00b38335802ce127a00b38334802ce114e00b384d0802ce139200b38393802ce0f8200b385bf802ce104e00b3861d802ce101600b383d8802ce0ec600b383d3802ce0f3600b38352802ce0eae00b382a6802ce190200b38053802ce0ec200b38236802ce0efa00b3838d802ce0b5200b383c0802ce0f3200b38582802ce0c6e00b3825f802ce094200b38376802ce015e00b38190802ce002a00b38089802ce11d600b383de802ce12de00b383da802ce11c200b3846e802ce027600b381ae802ce019e00b3830a802ce00b600b380dd802ce0f1200b38384802ce09ba05308004c00840013001d0004c0f1c001305590004c174c001305570004c1754001305d10004c154c0013006b0004c187c001307cf0004c2c14001306770004c19ac0013093d0004c19a4001308a70004c2724001309a10004c377c001306370004c1844001300f70004c04ac0013015d0004c108400130d9b0004c11bc0013066f0004c128c001302ef0004c0684001300090059c1ac401670bc70059c1cd4016707370059c1534016707630059c1e6c016709050059c1a9418790009833b8002600420009800e800260c3e000981e38002600d6000986ef800260c220009831b8002601ee0009809580026134200098335800260cd2000983e7800260aa6000982ea800260aae000982e9800260ab2000980ae800260842000986cd8002608de000983378002605de0009819780026035a000980d0800260cda00098479800260f8a00098251800260c4e000982e8800260c9e0009849e80026114e00098004802ce016600e783528039e0d5200e783ab8039e0a9a00e781838039e05fa00e7817f8039e01ce038f861e80e3e09c6038f846b80e3e11b2031c8073c2c1401cf09a10073c272401cf07610073c11b401cf066b0073c24f401cf02010073c081401cf00e701c7c26ac071f090301c7c2424071f08a101c7c332c0efd00e784888039a060f07570183c1534060f0ddf0183c04ac060f07cf0183c0084060f06770183c1844060f010d0183c042c060f06250183c0c1c071f0a7901c7c009c0a91030786ef80c1e02560307858280c1e0cd60307849e80c1e0c220307810080c1e01ce030784d580c1e0a020307845080c1e0a7a06f68073c184401cf09130073c242c060d) (ReplayFast.packedGroup 3 0x12380728048e19ae012382b28048e19a6012382a08048e124e012385858048e12ba012382cf8048e0b42012382bb8139a01cb092b0072c154401cb095b0072c2bd401cb0b0b0072c24d401cb04f1029f402c61bbe00b18095802c60c3e00b1833b802c60cd600b1849e802c60c6e00b18308802c6032a00b180c9802c6016200e5826780396092200e5809180396154600e48091c18c40247066b0091c19a402470a8f0091c25c4024709750091c16d4024700e70091c02940247014f036b4039e0d5e00e780b681ad201cb04910072c2c1401cb05e30072c187c01cb06370072c064c01cb06310072c065401cb066b0072c24f401cb06690072c229c01cb09a10072c377c01cb04290072c039401cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x93500a5c14fc0297091300a5c1414029704f500a5c26ac029709db00a5c240c0297059d00a5c25e4029704eb04004048e0c3e012385828048e0cee012384d08048e1392012383d48048e0cd60123849e8048e0cd2012384538048e18d6012383d28048e0d3a012383b18048e0d4a0123800a8048e0c86012381008048e040a0123835c8048e0da2) (ReplayFast.packedGroup 1 0x2970b0500a5c19ac0297093d00a5c26840297092b00a5c15440297055500a5c256c029700e500a5c2bd402970b0b00a5c063c0297))))
def a15 : List (Nat × Nat) := [(2,0x4041fe0f006002fc15c09e048023c108080), (4,0xd283fc1800bf05702a0120080038808002000e), (12,0x11007b03c01dc0de06c034019e08f04201c006002f014809c040011), (88,0x14008003fc1e00e1067830017e0b005702a014209e04782000e2011), (89,0xb60540104072019), (98,0x1d041f0078), (101,0x1d041f807c), (114,0x1f40f707083781b20cf06682d0142084), (115,0x1740ac054010407a028), (145,0x11e08804001fe0fa07b83c01c80e106782a014209e04201c407c03701800a002200e), (165,0x6941fe0fa07b83901c20d9067828411e084)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x123835f8048e0f82012380928048e0852012385518048e16fe012384138048e1876012384058048e0f62012383b18048e0f4e012383cd8048e0d4a012383ab8048e0a9a01238091805de034e017780d0805de035a017780d7805de025601778267805de0922017782f1805de02a201778384805de03fe01778006805de14ee01778024805de0c86017780fe805de0c1e01778389805de02e20177849d805de12c2017782a5805de0e9e0177825a805de1302017784c38113a02e304f700b8c13f402e3058300b8c260402e3096703a7404ae0cee012b8335804ae127a012b8334804ae114e012b84d0804ae1392012b8393804ae0f82012b85bf804ae104e012b861d804ae1016012b83d8804ae0ec6012b83d3804ae0f36012b8352804ae0eae012b82a6804ae0ec2012b8236804ae0efa012b838d804ae0b52012b8640804ae1546012b8092804ae0d7e012b830f804ae160a012b831b804ae0c22012b8257804ae097e012b82f1804ae0dda012b832e804ae0296012b8057804ae028e012b800a804ae0276012b8089804ae0c86012b802b804ae00b6012b802c804ae0ea2012b83c4804ae159e012b8493804ae12ba012b82cf804ae0b42012b8441804ae0aee012b8024804ae09ce012b800681c22024706770091c19ac0247093d0091c19a4024708a70091c2684024709c90091c1c9c024707c10091c2dfc024708270091c30ec0247080b0091c1ec4024707630091c1e9c0247079b0091c1a9402470ddf0091c18dc024701930091c038c024701470091c1bf4024704bf0376402c6000a00b18035802c6004200b1800e802c6078e00b1830f802c60f9e00b1833b802c60cd600b1849e802c61bbe00b1831b802c60c2200b18004802c6025600b180588048e0342012380d68048e036201238091805c6099e01718248805c602e20177832d805de0a0601778283805de154601778547805de192a0177818f805de021601778086805de0a9a017782be805de0a0201778567805de12160177843c805de114a017781008010202e3062f00b8c377c02e3012b00b8c193c02e3061f00b8c2c1402e3067700b8c272402e309a100b8c19ac02e3066900b8c178c02e3017100bbc2a3c02ef0bd700bbc25d402ef0c9500bbc0c7c02ef046f00bbc153402ef066d00bbc23cc02ef07c500bbc05dc035300a500d4c1c84035306c900d4c1e9c03530a8500d4c1d8c035302fd00d4c0bfc035307b100d4c312c0353080b00d4c20bc03530827061d405de0cee01778649805de0cc2017786ef805de0d5e01778635805de0d6a01778073805de02ea017783b1805de01ba01778361805de0f62017780b1805de0b7601778405805de00e206da80b8c187c02e309a100b8c272402e3076100b8c11b402e3066b00b8c19a402e3015100b8c057402e300a700b8c05bc02e306f500b8c081c02e306e100b8c1c2c02e307b300b8c153402e307c500b8c202c02e30a8500b8c30ec02e300df0413405be040a016f80068010202bb09a100aec272402bb07a900aec19ac02bb093d00aec19a402bb08a700aec1e9402bb06b700aec1a94029d01518582805460cd60151849e805460a2a015180a68054619ae015182b28054619a6015184b080546124a015185858054609ba0d0080a7c1d5c029f054d00a7c081414ed014d8582805360a66014d8585805360b7e014d84b38053613b6014d826f81442024700210091c1f3c0247001d0091c0f1c0247006b0091c0014024706110091c19dc0247061f0091c0024024700b10091c06b4024701a70091c377c0247012b0091c2c140247066b0091c24f4024706370091c12bc024704bf0091c1a240247012300a6c178c029b065b00a6c2a8c029b0a8f00a6c2f5c029b097500a6c3254029b031f00a6c11bc029b054d00a6c19bc029b04a300a6c12840641012386ef8048e0c220123833b8048e00420123800e8048e0c3e012380358048e0012012383e78048e078e012380028048e01620123825f8048e0d12012382578048e035a012380d08048e034e012381b38048e0256012383278048e160a012384d08048e1392012383b08048e08da012383be8048e0cd60123849e8048e0cd2012384538048e0c6e0123832e8048e0246014d84b48053612d6014d832880536151e014d85eb8053612e2014d84ba805361932014d864980536192a014d818f8053608de014d8352805360b52014d82a6805360cda014d833780536002a014d83c08053611e6014d8251805360942014d8321805360402014d8102805360f16014d81908053601f6014d863f8053605fa014d817f80536062a014d8072805360f72014d815b805360b5a014d866b80536018a014d85578053619a6014d84e9805360c8a014d830b8090a0247065d0091c06bc024701ad0091c0684024701a70091c0d9c0247012b0091c187c02470b050091c19dc0247066b0091c24f4024706690091c229c024706110091c048c029b00a700a6c051c029b014b00a6c0534029f06a500a7c1aa4029f001500a7c190c029f020100a7c0814029f0cd700a7c1594029f0cd300a7c1e54029f064b00a7c185c029f092700a7c2224029f015100a7c167c029f0b0b00a7c150c029f054100a7c1b8c029f071500a7c05dc029d0151833b805460cd60151833480546014e015184d0805461392015183b08054608da015183be805460b52015183c0805460f320151832180546028e0151832e805460c9e015184538054602a2015d805780576027e015d8085805760276015d84798057605fa015d817f80576062a015d802d80576056e015d815a805760486015d83248057613a6015d858580576018a015d82d081ed202a306e300a8c1b8402a3054100a8c2c2c02a3095d00a8c168402a3057702734053e035e014f80d68053e015e014f809f8053e0226014f80858053e0276014f84798053e05fa014f817f8053e00b2014f85248053e1106014f844280692029b09c900a6c2684029b079b00a6c1cdc029b00af00a6c0c44029b013f00a6c23cc0f89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5a900d4c25e40353078100d4c1ed40f310177817f82912024706430091c0804024705650091c1e0c024705410091c152c02470b0b0091c167c0e6100b18335802c6127a00b184d0802c60cca00b18062802c6019600b18521802c60cde00b18237802c60b36047a8035c19ac00d706690035c107c00d7064f0035c24f400d706990035c14e400d7069b0035c178c00d705bb0035c16e400d705bd0035c2c2c00d709db0035c133c00d7053504a44001600420005800e80016078e0005830f800160f9e00058582800160cee0005833580016127a0005833480016114e000584e4800161342000586ef800160c220005803580016000a00b180588048e0e4e012383738048e0d4e0123834a8048e1902) (ReplayFast.packedGroup 2 0xd4c19ac0353066900d4c1074035309a100d4c272403530b7f00d4c209c03530c3b00d4c202c035307b100d4c1d8c035307a700d4c1c84035300a900d4c24f4035308a700d4c1e6c035306a500d4c107c0353076100d4c11b40353077d00d4c03ec03530cd700d4c334c0353079500d4c249c0353088900d4c10dc0353))))
def a16 : List (Nat × Nat) := [(2,0x1fe0f006002fc15c09e048023c108080), (53,0x6942000ff07703841bc0c005f82b815209e04801f00f0010), (88,0x3a086941fe0f707703840f8078), (145,0x69c33984001fe0f707083781b007c03c01c40a2011), (149,0x9b04b823c11008003fc1e00e106782fc1760a8050823c10807002080bc03e011), (166,0x1fe0fb07703901c20d9068033c1920a2), (167,0x2d304400e2049018008002200e), (168,0x6942000ff07d83b81c80e1067832416e0a1), (174,0x34a11006402a00e2030014008002200e), (183,0x8801c4092030014808002200e), (184,0x7d83701a00cd06202e815a08c), (187,0x55409701c40ce03e01800bc05a00e), (212,0x3a006942000f707083781b00d006002d81600a90530284108066)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c70003c187c000f07cf0003c19dc000f09a10003c2724000f07610003c11b4000f077d0003c19ac000f093d0003c19a4000f08a70003c377c000f06370003c1844000f041f0003c1074000f0aa30003c002c000f07270003c1b9c000f06950003c1c6c000f07c10003c1b4c000f01250003c16a4000f0b7f0003c02a4000f07810003c209c000f07990003c30ec000f080b0003c1ec4000f07630003c1e9c000f079b0003c1a94000f07570003c1534000f00070007c1984001f04af0007c133c001f06fd0007c0544001f00dd0007c05b4001f07090007c07fc001f000f000bc046c002f016b000bc0684002f0113000bc0434002f0163000bc066c002f0621000bc2394002f006d000bc01a4002f0631000bc055c002f07b5000bc2b3c002f0795000bc1ca4002f056b000bc1824002f0879000bc245c002f03d3021b4003e0cee000f83358003e127a000f83348003e114e000f84d08003e1392000f83938003e0f82000f85bf8003e104e000f861d8003e1016000f83d88003e0ec6000f83d38003e0f36000f83528003e0eae000f82a68003e0c3e000f83088003e15aa000f83218003e001e001780fe8005e0092001783898005e0c1e0017800d8005e002e001f83ca8007e0a02001f849d8007e122604fc8003c19dc000f066b0003c24f4000f06690003c229c000f09a10003c2724000f07270003c1f04000f0b7f0003c209c000f0c3b0003c202c000f07b10003c1d8c000f07a70003c1e6c000f06a50003c1d5c000f054d0003c107c000f041d0003c1b4c000f00a90003c1d84000f046d0003c1df4000f071b0003c16a4000f07810003c1e64000f0ddf0003c1b9c000f01250003c2a8c000f06670003c187c000f0b050003c18dc000f06110003c178c000f04910003c0cec000f014b0003c1bb4000f001f0003c078c000f008d0003c041c000f011b0003c0684000f00250003c066c000f06310003c055c000f01490003c1ca4000f0c610003c1d44000f059f0003c1674000f09270003c1e24000f07b50003c10dc000f005b0003c29c4000f00b70003c15bc000f00870003c2314000f07090003c019c000f0acf0003c1824000f00070025400960cee0025833580096127a0025833480096114e002584d080096139200258393800960f82002585bf80096104e0025861d800961016002583d8800960ec6002583d3800960f3600258352800960eae002582a6800960da600258373800960cce00258582800961bbe002580798009601f2002580b980096022600258086800960f2a0025805a8009619ae00258567800960c860025828981c62003f0677000fc19ac003f093d000fc19a4003f08a7000fc2684003f09c9000fc1c9c003f07c1000fc2dfc003f0827000fc30ec003f080b000fc1ec4003f0763000fc1e9c003f079b000fc1a94003f0757000fc1534003f041d000fc1b4c003f0667000fc187c003f0ddf000fc2b54003f0643000fc03ec003f0cd7000fc1594003f01a9000fc334c003f0795000fc194c003f0927000fc006c003f0437000fc0124003f000f000fc1c24003f056f000fc1ca4003f0aaf000fc0ecc003f095d000fc1cac003f054b06654002e0f9e000b83358002e127a000b83348002e083e000b85518002e083a000b861a8002e0cce000b81e38002e0c3e000b85828002e114e000b86ef8002e0c6e000b83088002e0772000b80988002e076a000b80358002e003e000b82678002e0922000b82f18002e0cc2000b80a88002e01c2000b80d88002e0236000b80b58002e0376000b83528002e001600258374800960dd6002582dd800960b72002585858009613b60025829a82522001707570005c15340017061f0005c19a40017066b0005c1074001701310005c06c40017016b0005c046c001701cd0005c0ed4001703b90005c107c001706670005c24f40017000b0012c0094040b06d70102c1b64040b09490102c16e413b50025833580096127a0025833480096083e00258012808160cc2020584d0808161392020583b08081608da020583be80816114e020580548081602ee0205810280bbe092602ef84a480bbe0b6602ef84ed80bbe0cae02ef82dc80bbe0e5e02ef859880bbe069603428102c0314040b071d0102c1c04040b0b7f0102c16a4040b00dd0102c05b4040b08270102c058c040b007103c6400960b7e002582dd8009613b6002584a481cc2001707570005c1534001706610005c0ed4001703b90005c187c001706470005c24ac001707510005c002c004b02010012c0094040b06d70102c1b64040b05350102c16ec161502018380808060e060201829a808060b760b0a8012c0814004b01310012c0374004b00250100c044c0403010d0100c2b3c040303130100c2204037d01bb84d0806ee139201bb83d4806ee0cd601bb83cd806ee0f3a01bb83d3806ee0e6e01bb83b1806ee0f5e01bb83d8806ee01ba01bb80b6806ee101601bb8089806ee021a01bb80b3806ee187601bb8472806ee05fa01bb8479806ee104e01bb83e2827720363020500d8c19ac0363093d00d8c19a4036308a700d8c2684036309c900d8c1ea40363072300d8c1dc40363014f00d8c01040363004300d8c1a940363000700d8c002c0363079d00d8c006c0363001700d8c28d40363054d0567403860e1a00e18387803860b7600e182dc80386161600e184ed803860a6a0948800fc19ac003f093d000fc19a4003f041f000fc2a8c003f041d000fc187c003f0b05000fc2684003f09c9000fc1d84003f046d000fc1df4003f08a7000fc18dc003f0611000fc12bc003f04bf000fc178c003f033b000fc052c003f00b1000fc2dfc003f0827000fc30ec003f080b000fc1ec4003f0763000fc1e9c003f0735000fc1e6c003f0721000fc1a94003f00a9000fc1d5c003f054d000fc048c003f0ad5000fc078c003f011b000fc05dc003f01a9000fc144c003f0783000fc0bc4003f001f0070c272c01c305a90070c1e0401c307990070c1ed401c3096f0070c1ef401c302fd0070c03840219) (ReplayFast.packedGroup 4 0x1b03b50006c04c4001b03b90006c199c001b061f0006c2c14001b06770006c2684001b09c90006c1d84001b046d0006c1df4001b066b0006c24f4001b06690006c229c001b06370006c1844001b05e30006c1974001b04910006c052c001b00b10006c2dfc001b08270006c30ec001b080b0006c1ec4001b01230006c1d8c001b06ab0006c31ac001b07a70006c1cd4001b00af0006c051c001b079b0006c1a94001b07570006c1534001b0c3d0006c0364001b011b0006c050c001b010b0006c04ec001b03130006c015c001b005b0006c0164001b00cf0006c3184001b05370006c182c001b000d0007c2224001f09090007c1ecc001f05a90007c1454001f04e70007c1e24001f09790007c167c0aed000b83278002e160a000b83358002e127a000b83348002e114e000b84d08002e1392000b83d48002e0e46000b83b88002e0ebe000b831b8002e0d0e000b83458002e0cf2000b833e8002e0d22000b834b8002e0d32000b834d8002e014e000b83ab8002e063e000b83e28002e0d4a000b82108002e0f36000b85518002e0f4e000b829c8002e0ec6000b82f18002e0f62000b82578002e0b76000b82dc8002e1016000b83478002e1616000b84ed8002e1876000b836d8002e0a6a000b82708002e104e000b80388002e146e000b806f8002e0c2a000b85428002e023e00868003c0014000f0c350003c199c000f00210003c0074000f))
def a17 : List (Nat × Nat) := [(3,0x1fe0f006002fc15c0a904f024011e084), (5,0x1a508003fc1c20cf05f82b815009003e01e00e2030010007c02000e), (6,0x1fe0fa07803b81c80e106782fc15c0a8050823c108081038810403e011), (18,0x14c09704b01fe0fa07b83c01c20d8067830015c0ac04202040e003e01e80dc06000e), (216,0x1a508802b00e2049018008002200e), (256,0x7f83ec1c20d905d01f00f003a)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1af00954002e000e000b80028002e0cce000b80108002e003a000b83e78002e0cee000b83358002e127a000b86ef8002e0772000b81da8002e003e000b85518002a003f09a1000fc19ac003f0669000fc25cc003f0a8f000fc25c4003f0975000fc11bc003f066f000fc0034003f001f002cc12bc00b304cf002cc261400b306c1002cc02940dad001f82e78007e0b9a001f849d8007e094204b88006c19ac001b06690006c1b0c001b00a5036c4002e0c22000b833b8002e0f9e000b80108002e003a000b830f8002e078e000b80028002e0cce000b861a8002e000e000b86ef8002e0772000b80988002e076a000b8005800361342000d84e4800360ec2000d8236800360efa000d833580036127a000d833480036114e000d831b80036001a001f82578007e099e001f80a88007e001e001f85bf8007e104e001f861d8007e1016001f83d88007e0f66001f83b18007e0d76001f86358007e0f4e001f839a8007e014e001f80b78007e0f36001f808d8007e0d4a001f83ab8007e0a9a001f85428007e05fa001f817f8007e0036001f82d48007e0f02001f83cc8007e0f7a001f84b781ed200370887000dc222418c1001781dc8005e14b20017838e8005e0b72001782d48005e0f7a001783cc81e02001f05d70007c2c14001f066b0007c24f4001f00c50007c032c001f05bb0007c16e4001f0b0b0007c276c001f05350007c1384001f0a370007c120c001f047d0007c19bc001f05b30007c166c08f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5784058015e0f62005783b18015e0f4e005783cd8015e0d4a005783b08015e08da005783be8015e0e36005782d48015e0c3e0057808f8015e028a0057800a8015e0276005783218015e00ae0059802d801660aca005983a8801660f12005982a580166124e005984ae801660e26005986658016603fa0708800fc069c003f01a1000fc06b4003f) (ReplayFast.packedGroup 0 0x5783e08015e16fe005784138015e1876))))
def a18 : List (Nat × Nat) := [(5,0x1fe0f006002fc15c09e048023c108071), (6,0x1a507e02b015007c), (7,0x7410d284001fe0fb07703901c20cf05f82dc0f8078), (11,0x1d00d360ff07d83e01c808103881a80c8041), (13,0xb4c055), (15,0x14108003fc1e00e106782fc1760a8050823c10807002080bc03e011), (43,0x25e11008003f41ee0f007083781b00b4051028410807603901c007c03801b80d0060026011007c02200e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s19 := by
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
  exact h19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1790 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1790 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1790 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1790 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1790 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1790 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1790 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1790 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1790 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1790 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1790 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1790 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1790 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1790 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1790 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1790 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1790 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1790 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1790 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1790 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1790 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1790 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1790 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1790 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1790 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1790 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1790 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1790 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1790 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1790 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1790 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1790 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1790 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1790 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1790 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1790 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1790 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1790 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1790 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1790 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1790 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1790 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1790 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1790 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1790 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1790 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1790 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1790 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1790 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1790 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1790 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1790 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1790 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 11, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1790 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3403) : outRef i%2≠0 → outRef i/2<1790 ∧ newAt (outRef i/2)=i := by
  by_cases he0_27 : i<1728
  · by_cases he0_13 : i<832
    · by_cases he0_6 : i<384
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
        · by_cases he3_4 : i<256
          · have h := routePg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
    · by_cases he13_20 : i<1280
      · by_cases he13_16 : i<1024
        · by_cases he13_14 : i<896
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
      · by_cases he20_23 : i<1472
        · by_cases he20_21 : i<1344
          · have h := routePg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · by_cases he21_22 : i<1408
            · have h := routePg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := routePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
        · by_cases he23_25 : i<1600
          · by_cases he23_24 : i<1536
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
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
  · by_cases he27_40 : i<2560
    · by_cases he27_33 : i<2112
      · by_cases he27_30 : i<1920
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
        · by_cases he30_31 : i<1984
          · have h := routePg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := routePg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := routePg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
      · by_cases he33_36 : i<2304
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
    · by_cases he40_47 : i<3008
      · by_cases he40_43 : i<2752
        · by_cases he40_41 : i<2624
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
      · by_cases he47_50 : i<3200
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
            · have h := routePg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3403 → wantedMask (newAt (0+i.val))=get4 s19 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3403 → wantedMask (newAt (64+i.val))=get4 s19 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3403 → wantedMask (newAt (128+i.val))=get4 s19 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3403 → wantedMask (newAt (192+i.val))=get4 s19 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3403 → wantedMask (newAt (256+i.val))=get4 s19 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3403 → wantedMask (newAt (320+i.val))=get4 s19 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3403 → wantedMask (newAt (384+i.val))=get4 s19 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3403 → wantedMask (newAt (448+i.val))=get4 s19 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3403 → wantedMask (newAt (512+i.val))=get4 s19 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3403 → wantedMask (newAt (576+i.val))=get4 s19 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3403 → wantedMask (newAt (640+i.val))=get4 s19 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3403 → wantedMask (newAt (704+i.val))=get4 s19 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3403 → wantedMask (newAt (768+i.val))=get4 s19 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3403 → wantedMask (newAt (832+i.val))=get4 s19 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3403 → wantedMask (newAt (896+i.val))=get4 s19 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3403 → wantedMask (newAt (960+i.val))=get4 s19 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3403 → wantedMask (newAt (1024+i.val))=get4 s19 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3403 → wantedMask (newAt (1088+i.val))=get4 s19 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3403 → wantedMask (newAt (1152+i.val))=get4 s19 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3403 → wantedMask (newAt (1216+i.val))=get4 s19 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3403 → wantedMask (newAt (1280+i.val))=get4 s19 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3403 → wantedMask (newAt (1344+i.val))=get4 s19 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<3403 → wantedMask (newAt (1408+i.val))=get4 s19 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<3403 → wantedMask (newAt (1472+i.val))=get4 s19 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<3403 → wantedMask (newAt (1536+i.val))=get4 s19 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<3403 → wantedMask (newAt (1600+i.val))=get4 s19 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<3403 → wantedMask (newAt (1664+i.val))=get4 s19 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 62, newAt (1728+i.val)<3403 → wantedMask (newAt (1728+i.val))=get4 s19 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1790) : newAt i<3403 → wantedMask (newAt i)=get4 s19 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
