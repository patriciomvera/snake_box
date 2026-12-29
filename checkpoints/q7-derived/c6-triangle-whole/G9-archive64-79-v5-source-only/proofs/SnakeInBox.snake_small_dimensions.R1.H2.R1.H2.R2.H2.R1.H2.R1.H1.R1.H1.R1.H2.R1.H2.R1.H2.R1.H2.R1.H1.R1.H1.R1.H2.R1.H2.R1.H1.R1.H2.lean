import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x78433a0cf04430cec1c50c243fc2d1cb090464b0803680d803e4b452c1c05c0b1c05f02082d8020c3000b842d90b502d3061425506081812c1810a04200bc02ec03c2bb4ada01540d3015c05600d803402d00b200c40af02b80ef03ac0ea02a40a4028c0a2028007801cc021008001c else (if page < 2 then 0x15341a106805b5153c54e162c58a152cbef2f3cb872dd0b0f146011c048811f047858e037c0cf03380ca1594564019004e0134528148c04a14845202e10b712d28b0c09d027509e827809dc27612a8260096425a097844c125c26111184ab0e183841260494082c4030d5c401079833d else 0x2f9cbd42e64b892ddcb532c503ce0f4c3cf0f483d10f405db17686a20f003c10f085c10f105bd19ac3c616fc6871a503880e345950e2c5931a1434819f03400cfc34415683410d0c34215606680be0c052fe0bd12e20b1217102820a0459108a81ee155455417d8553068c19c067c58d)) else (if page < 5 then (if page < 4 then 0x229424b09287c21d8c17005c877e1d7475a1ef07b91f880e303987e01ed07af1eb879b019c7891d2c74a139c4e813b064b13a44ed19304f119386ba30d4bfe2f5cb1718b04b712d84b1127461a1268619127868a30cc6011170c2510b045417f045311545fe19b8c2e30a8c1d2fecbf2 else 0x251c833251891b256c3b30eb43aa0ea081624283740ddc8f91fac8f71fa88f61fb48f51fa48f424d034b1f3093b1f2c93824d87c824d492c0ca88f11e588ef1e548ee1e6079423a49030bec76d244076c24209051da490423c82cb0b302cd0bcc2f223b42840a1428620b48a420ac82a) else (if page < 6 then 0x283084328e883c283ca2c28e05a8161857d15fc580286c7d12874a131dec548150454315109fa13884e113804df13d48c123084fc231096b12904a5129894e253494c26e848824fc98524f445f118092b24a499c24a099d10ec914260491220c892320d494920d0837256892120c0920 else 0x25c46cb1b1c974292c6c51b306c81b2896325909691a4068d1a38952254495728dc95328d0a922558a362554a352a9868219c892f24b89332868930285ca8f24b493228649312860a9919906541920646190c8cc2924a8018c462e22d08b828fc5c7211083e20f4a12210484028bc83b))) else (if page < 10 then (if page < 8 then 0x11c84570e3835e0d143120a7c27008441a40520103022c7241c8c9e227809e32794a8a27909e72a30abe1c7871c1c6c71a2a04a822a10a851c4c7101c3470e2730abf27089c1270caab1be06f31bc06f126d09a826a4a9e25a86b51ad06b31ac86be1b086c61afc6c325c06c91b006c4 else (if page < 9 then 0x3300c4d0860c490764cb132c0c4332bccae0278c4132b4019310071f1c486f71b5c6b619245b11620549138c48d10fc3b40de833023882c600001790b8cc3f30f4c3b2ae0ab41ae09dd139497b0fd88e70b3872b1c887151c0c6fb1ba06a61a60681194c5dc170c59715c055c14c04b3 else 0x15b46861a1031014b852d19a468c19c06620aa866a15b05f7177422517b80b502cc0a100dc03500a00d201480293408c8c33fc6833220c8733ec6653210cf71954cf533d0c80184cc7d17d0cec33accea33a4ce73398ce4338ccde3374cdb3368cd8335cc69103ccd13334cc931682ac)) else (if page < 12 then (if page < 11 then 0xbdc6a127a072d1c082ef3384ce032d0cb32508a2b2510a2a250caa72a949172468a0a2464a092460a082a68a9824008ff2a6ca912a38a5827d0a562950a55294c560146c51c264874222748711f387c41ef47bb1ee07b51ecc7b01eb076f1d9c7651d7875c1d4474f1d2075315bc688 else 0x61819202945401e947ab1f5c0ab29641a200883ac2358c3e0ec40960448737140c0e1017404105dc0d709484dc271044821d4a5b060c3ab11386ce1bf86fc1bf46e51b846e2236c8d824a842301403a209586cd041800d1fe07442014c931cb07e31e9c7f91ea017533e09a030f053e) else (if page < 13 then 0x19406521ca811004444d304bc11b274c6ef09f444b119c70c09e470b18d87fa0e943cd23541321bd46f60ea48d729706600bb475406209881c6412d0994537295ca5a0fc47be261c91f2288941161070a237058320e878416dc042054491e15183af032400f02d849210880d41ea422e else 0xd080560706059c1691af07051ab8707))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x3478d1e34786b73478d1e25a4706347872d03fcd1e0d00d1e3478d1e34781203478d1e3478584347868d347878d1cfc7240cf0d1e042cd1e347857c3478d1e3478d1e0ee00aa34780000e5c0480e7439905003bd165c13120903b615245940eac733045817e02a039217a83a5168c3bc else (if page < 2 then 0x3478d1e15dcd1e347858e3478d1e2124d1e0e88d1e3478d1e3478d1e3478d1e17a46a43478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e0604d1e347868009d8d1e3478d1e3478d1e1a38915347858a1a94d1e347884d3478d1e3478d1e3478d1e1accd1e09dcd1e else 0x3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e34788f13478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e1eecd1e152c27b3478d1e3478d1e19f4d1e3478d1e3478d1e3478d1e0a20d1e3478d1e1b0cd1e19d85d13478d1e0a04d1e20c0d1e3478d1e)) else (if page < 5 then (if page < 4 then 0x3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e34789053478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e else 0x3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e34788eb3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e1b18d1e3478d1e3478d1e3478d1e3478d1e3478d1e) else (if page < 6 then 0x3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e else 0x3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e))) else (if page < 10 then (if page < 8 then 0x3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e else (if page < 9 then 0x3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e else 0x3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e)) else (if page < 12 then (if page < 11 then 0x3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e34789003478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e else 0x3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e) else (if page < 13 then 0x3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e3478d1e else 0xd1e3478d1e3478d1e3478d1e3478d1e3478d1e))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x2080e4052019f203901a80a7c80e406e029f204101c80de080e406e029e406e03300bf2037019809ff01c80dc0672f08fcbc2232e05701b807c030017809801d2d088cb015806c01e00c005a02a0064b015806c01e00c005a0240066d016809401b2908fca42232805400e006002901300900112805401a007003001480980492805401a00700300148098011a4052025004e901c80a404bc80a404e009ce037014809e940ca02d012d28194052025a501680a404b9405a029012e102080840238408202100fe1010807c0230404201f008c7c2231e04f017807c02000f806801d1e04f017807c02000f805801d6c03e01b005f601f00d802f700f805c00f11085c4420f10048014006001100700300111004801400600200088038019100480140060020008803801110048014006002000880300113c05e00f003cf00f803c00f3c05e00f005cf00f803c0173c02200f003cf008803c0177804401e00b9a02d00880366807402200db403a011006cd01680340173402200d005da011006802fa011006802e1408a02500a803400e006002e480a4022009a4032011004c9008802400f4804401200783021808c02600b0038010007,0xdaa0d7c0d4e0d200cf20cc40c970c6a0c3d0c270c110bad0b970b330acf0aa10a8b0a750a1109ad0949091b08ed08c0089208630834080507d707a9077b074d071f070906a50641061305e605b905a3058d052904c5046103fd03cf03a103730345031702e902bc028e02600233020501d701aa017e011a00ec00bf009100640000) else (if page < 2 then (0x710288134093c40a204f008e1028813c023c40c2051027f1028813c093840a204f024f1028813c09b840a204f026d102781340934f0a6d3c2834f096d3c2534f088d3819c06e02f014009e04a02353819c05e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e04600753819c06e02f013c09404600771036814409b4c06601b00b80500268128019ac09e04b005db027812c0173c09a04b005eb02781340976c09e04d025d2019006802c014009204600467027811c00f5c09e047003e702b813c08f9c0ae049023cf024811c00f9c09e049023d7027812408f41096d042534108fd0422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e004140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c00418204101f80f7f80fc06e01ffc06e02f00ffe03b017807ff01d80dc03ffc08203f01bff02080fc0770407e03b00fc101f80ec06f0207d02080f7e810407a02d8203d01d80b7f81ec07e03bfa07b01e80efd80ec06601bf603f01d80cff01d80cc057f80f4076033f204101c8067c8104072029,0xd630d350d070cd90cab0c7d0c4f0c210bf30bc50baf0b990b830b6d0b570af30a8f0a2b09c70963093508d108a308750847081907eb07870759072b06fd06cf06a106730645062f0619060305ed0589052504c1045d03f9039503660338030b02de02b102830255022701f901ca019c016e0140011200e400b60089005c002e0000) else (0x5c4293710a0dc425f71096dc42537108fdc42237004001c40dc06c03401400617007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061e20810388147c40e206f028f882040e206fde06702780bf781ac09e02fe206f02780bff81c40de04fe206f03380bf881bc0ce04ffe071037819f881bc0d602fe206f035813ff81c40de06b8103e81c40dbc40da04d016fd03881b405bf40e206d026f103681ac05bc40da06b026fd03881b40d76a07501e80dc06c03581280550207903881a7c81a4092029e206902480a7c81c40d2029f20710348127881a40ca029f206903380a7881a40ce029e20690338127c81c40d2067b303980ec06e034019c08c026b1854ec214fb08506c212db08446c00e004001840bc05c02c0142c00e004001840bc05c0280082c00e004001840bc0580280083e81840ba04dc205d02d8077c81840b2019f206102c8127c81640ae049f206102c815f081640ae049e2061028804788144092011e20510268047881840a204d,0xcb70ca10c8b0c750c5f0c490c330c1d0bb90b550af10a8d0a2909c5099609670938090a08dc08ae08800852082407f607c8079a076c073d070f06e106b306850657062905c505960568053a050c04de04b004820454042603f80394037e03680352033c032602c2025e01fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x70837c14209fde05f028013e09a047007b7817c0a004f825811c01ebb04f826c1176e09f04b821ec01400910470230110010d0058024411c08c04400428412208d044e782bc11e087af04f823c10f9e0af047822ebc13e08f045e8833412208dac04e024011a08a04200333015809c046822810800ccd056824411b9a0ad046822f3412208d045d6824411a08be906482a411350098048022410c0840046482a4122089c9048822410f52091044821e040e2061020c081e40c20418103c81c4083020790388186040fa061020c081f40e20418103e81c40c30207d03c8106040fa079030c081f40f2071bf85c6fe14fbf8506fe111bf03f810007f03d01d80dc05ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efa07b03a80f7f81ec0d603bfe07b035816fe81ec0b603bfa07b035816ff81f40f603bfe07d03d81aef2171bc03e010007903b01d00d0058bc03e010007903b01a00b0038bb858eec0f603c01dc0e406602b00dbf81dc0ce037fe077033815fc81dc0ce037fe07903b80dff81e40ee057fe07903b819ee216bb8859ee2161b8853ee214d,0xcef0cc00c6a0c140be50bb60b600b0a0adb0aac0a7d0a4e0a1f09f0099a0944091508e608b708880859080307d407a507760747071806e906ba068b065c062d05fe05cf05a0058a0574055e054804e40480041c03ee03c0039203640336030802da02c4026001fc01e601820154012600f800ca009c006e00580042002c00160000) else (0x1e20b105782b6c415e0ad048e082c415e0adb105782b4153e20ef05882bfb817c0b005782a814c02eee05f02c015e0aa04700bbb817c0b0057829811c02eee05f02bc1540a604700bac415e0ab047d882bc1560a7ec05802b41540a404600b3b01780b005682a811802ced05e82b414b7a0ad0528237b41620ad052d882b414a08dbd05882b414b7a0ad0558237b415a0ab052d682ac14a08dbd05682ac14b620af05682afa81740ac055828811402aeb05782ac117d60bb05782aeec15e0ab045f582ec15a0abeb05782b41575e0ad055822eec15e0ad055fc83a41720a9e805802a414c0a404400a3a41720a9052dc82a414a089e905882a414b620a90528226e41620a9052dc82a414e089a90538294113720a90538296c415e0a9053f302d81500a7051021804dce0af053821f9c16e0af053db82bc14e087e705b82a414fce0af054829ebc1520a7043db82bc1520a7e907282a414b680ac05402941440840127202d01500a50510210049c80b405602941440840127282b414a025e5054829404bca0ad05482970014209e04e0260120020e005082781380980480083801800a104e0260120020e10608284123c20c1050827f8414209f048e0828413e091,0xe090dda0dab0d7c0d4d0d1e0cc80c720c1c0bc60b970b680b120abc0a8d0a5e0a2f0a0009d109a209730944091508e6089008610832080307d407a507760747071806c2069306640635060605d705a80579054a051b04c5049604670438040903da03ab037c034d02f702a1024b021c01ed01be0168011200bc008d005e002f0000)) else (if page < 6 then (0x70834419a0c9f1068833c123e20e1068833f4419e0c9048f8834419e0c9e1068833c19bc20df068833fb81a00cf065031811c04eec06e034019a0ca0620133701a00cd065031011804cec06e03341940c40460133b01b80d0066831011804cd10678334197d60cd065822fac19e0cd065f883a41a20c9e806c03401920c60620223a01b00d00648318188048d8068032418c0c40440123a01b00c90630310110048e806c03401920c404401239c19e0c9063c001820be05e02e016004080030417c0bc05c02800810006082f81780b00500102000c105f02e01600a00206082e4142041c105c82c4143820bd05882870417a0b9020e082f41720a1c105e82e4163800bd05d02d015809c01e7e02f41740b40560270079f80c005e82d015809c01e7e830417a0adfd05e82ec15b820bd05d82b7f41f60bd05dfd02f81780bb0550268075f60bb05982afec17a0bb059de82ec1660abc005c82d81680a804c00e3e01720b605a02a0130038f906082e4153f20b905b82a7e41820b905be082e416e0a9f907b82e416fec0be05c02dc14c09601b7b82dc1660a7f705c82dc167720b7059829fc41620a9048f883041620a9f105882b4123e20c105882b7041620ad048f882c415e091f106082c415fe20b105782a6c415e0a9048e082c415e0a9,0xef70ec80e990e6a0e3b0e0c0ddd0dae0d580d020cac0c560c000bd10ba20b730b440aee0a980a4209ec09960967091008b90862080b07dc07ad077e074f072006f1069b064505ef05c005910562053304dd04ae047f045003fa03a403750346031702e802b902630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3c41da0d1058c041e20ed038f883b41d2071f107683a4163e20ed0748347c41de0d1038c041e20ef038f883bc1d2071f107783b40e3de0eb06782bfc41de0cf057ff83c41de0affc07803b41d40e405601b3c01da0ea072033015806cfc07683a81c80cc05601b3f41da0cd056f883b419a0adfd07883b415bfa0f10768337c41da0e5056f883b41ca0cdfd07883b41cbfa0ed07582b7f41da0eb066f883b41d60adf107683ac19bfa0f107683afe81dc0ec075832815406af807483981c80c805401a3e41d20c9054f883a41920a9f907883a4153f20f10748327c41d20e5054f883a41ca0c9f907883a41cbd20e706482a7e41d20e7054fc83a41ce0c9f1074839c153e20e90738327e41e20e9073fb03b81d00e706302980cde80ec07403941880a40324001c20de06e03601a00608003841bc0dc06c02800c10007083701b00d00500183841be0d1050c041c20df068c041fe0e106fff03801be0da06b03380bdfc0df06d035819c09e02f7f837c19e09fff070837c13ffe0e106f833fc01a20ce0660320120050f10708344123e20d10648247841a20c9048f883841a20c9f10688334123c20d10668247c41c20d1066e88334192091,0xdc20d930d630d340d050cd60ca70c770c480c190bea0bbb0b8c0b360ae00a8a0a5b0a2c09fd09ce099f09700941091208e308b408850856080007aa077b074c071d06ee06bf069006610632060305d405a50576054704f1049b044403ed039603670337030702b1025b022c01fd01ce01780149011a00eb00bc008d005e002f0000)))) else (if page < 10 then (if page < 8 then (0x172039b701bd680b6ac05752029a7013d080867c03f3601b91008c7803e3401b120098083f81f00f007003001010107e03e01e00e00600202020f90788306020fd0708306020fd0788306020fd07c8306020fd07c8386020ff0788306020ff07e8306020ff07e8386020ff07e83e6000ff07d03d81dc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83dc1de0dfff07d83bc1bffe0fb07b837e020ff07b837e000fd07d03d01d80dc03e4001fa0fa07a037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e7e83ec1da0bd8083fc1fa0fbff07d83ac177fa0fb07582effc1fa0fb05dff83f41f60eb8003e41ec0f407403600f10007c83d81e80d805c01e3e41ec0f407403601700788003e41e80e806c02e00f1f20f707482e7fc1ee0e705bff83e41ee0b7ff07c83dc1cf0007883b81d80e806802c2000f107703b01d00d00384001e20ee07603a01600708003c41dc0ec06802c00e10007883b81d00d005801c3c41a20b1038c041e20b1038c041e20d1038f883a4162071f107483440e3e20e906882c6020f107481c7c41da0b1038f883b41a2071,0xd710d5c0d470d320d1d0d080cf30cde0cc90cb40c9f0c8a0c750c600c090bb20b820b520b220af20ac20a920a620a320a0209ab095408fd08a708780849081a07ea0793073c06e6068f06600630060105d205a30574051d04c60470041903ea03bb038c035d030602af0258020101aa017b014b011b00ec00bd008e005e002f0000) else (if page < 9 then (0xb785a9b5059310ec3809c00e5922be88661804c0062b41556b3154eaa14fc417550a83548a7f050228015500a56207a7c52b81810c006a54205fe06a81fbf01aa07cf806a81e3540e7e00d50387003540c1aa0ce0276a8330099aa0c80246a8300081aa0ba01d6a82d806daa0ae0176a82b0059aa0a80146a828f54047aa09e00f6a8240021e20b305281c4066025f80707e81b20d2f003641a4fa83d3e20f0f881c3820c0e08103660b2d980cb4a0a4d2809202081ff03ffe81f7ec0f7f2079f703bf781bfb40dbd2069e1030e881473c09f9a04dcb025e481271c08f7a03d,0x6fc06e406bf069b06760652063a062205fd05e505cd05a90584056c05480530050e04ec04ca04b504930471044f042d040b03e903c703a503830361033f032a031502f302d102880272024f022c0216020001ea01d401be01a80192017c01660150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1b40d604bf606d035ef03681af7819c04fbc0ce047d2067023f7034819fac0d7ce067e5032d880e406a0330190045ac0cfec0b604bee05902bd480e405a02b0152e80f403baa0559600f005d600f005f80340171c01e0079c01e0078e009003c5802e1c00f6007eac743e8472d135f42397cd40ea03572e38c899f961c5c4cfcb0e333303980cdc60e06265e2c7039901c8064e086f1e046efde06db12dcb40da02d6da362895e5606b015b631acf621ac7591a7f581a774f1a2f4e1a274519df4419d73019372f192f2618e72518df1c18971b188f12183c46b1a02d0069838bf77e8bcf798ba7748b7a223888144022,0x7810760073f071e06fd06dc06bb069a06850670065b061105fd05dc05bb057e055d05480527050704e904c804a804870472045d044c0434040f03f703d303ae03890371034d0328031002ec02d402bc02970273024e022a021201fa01e201ca01b2019a0182016a0152013a0122010a00f200da00b5009100790061004900240000))) else (if page < 12 then (if page < 11 then (0x7c039810007903b01b80d006702b8124070026e8471707503980fe071037f403601a00c90630312bc1440910478213a11b6c1d40da03f81f40f7aa0ac054029404b9d8cc39d0cbf5f8ad35f0acfd60cb055fd83ac197de0eb055f783ac197da0eb055fd83b41d7de0ed075f3831c14fee0e7053fb839c18fde0e7053f7839c18fd20e7053f4839c18fee0e9073f783a41cfda0e5052f4839414bd60e7eb072f38397d41abaa0c5dd06aec83576c1abae0d5ea06d033819608a0257303581900c7043011b981ac0ce063821808daa0b5d5042ea827754133960ab045d5826c1179608f045d5823c1173608f045e582341175608d045cd82341171e08d045e3829c10f8e097043d3825c10f8e08f043d3823c10f8e089043d3822410f1e089043c5821fd81ac097ec0de06b,0x95308bc0863081a07de0785074907310719070106e906c706a506830661063f061d05fb05d905b7059505730551052f050d04eb04c904a704850470045b04460431041c040703f203dd03c8037f033602ed02d802c302ae0299027702550233021101ef01cd01ab0189016701450123010100df00bd009b00790057004200210000) else (0x16a01aa0410108047b81aa0be05982c01520a501800b8023aa0ca0558294118011006802f9c1aa0c60548220091aa0ab052824011a08ada067032c15608aec06a833419408c8503ac1aa0ca05782ac11808a027807c02200e005d7f06aea83281180510278047a01cc0d5067022010c011004801fb81aa0be05982c015208e0177883bc1c80af0517d03801b2ee06a82f816e0b0056827c05da508003c41dc0d506882e81600ad04f024008002e010002a9c0ce03901b80bc054028013c09a049011003a04042694182041a601ec0d805b028013c09a00c9401a006002901300900114e03701780a004f024807c00fa00b0057828814009104600425806c01800b405402400655429584b815c06e02f014009e03e01800bc04001f8003041780b705802800810007e83d01d80dc05e6cc076037cb04f0270137b1c1ab6a0afa09c04c008403e011ee06a82f81600a604700bafc08003f81d80e205e027810406f3901cbf81f80fb06d02e80f5f80fb075036817407afe07d83a81b40ba03d7f03e01ee0e606b01dbe01ee0e606b02d80edfc0f7073035816c076ea0730390145740b605a02cc1450007c83d01e20d805c02a74a035a701b80bc050027812800fdc0be05802bc14c08604200bad415f4138098020808403ff40d283c40e31e02f008003e01a00b003aaa14ac014006be050027c1340960476b02d81300970436b0278130097047f57139d1022810c084da04f027013608dda04f027013608abe05802bc1540a60476d02e813809b0456803341600a004f8244116010e84705d982ec16ff00d274034019e0c9062024410e048,0x128d124e11d1116e112510dc10a010640fbf0fa70f5e0eee0e8b0e4f0e2c0dc90d0a0c720c5b0c380bd40b7d0b190ab60a5f09b80961091708f408c508ad085407fe078d0776072d06e4069b0652060905c00591055504fe04e80491042e03d503a5034e031c02d30297025b0243021401d8019c0153011700b4009c007900630000)) else (if page < 13 then (0x78835415a08103c8187c41da0e406a834415a081030ff03541036a01aa0ce04801b80a004d024808001d6a02200d5048014009a0200074001fc0f007083541820b803e01e00dc0408003841aa0c105c0294080025008803f8c84b81aa06e01f00ec05e00ed505fc001ec0d505c01e34a14006a830010003e01d8082fc0fe078035410007701f00dff81aa0c005b00f40730007d035417807ca003fc1f40d506002f010003e01b8083fc1f40f906a82f00f9aa05fee06a82f815e0ad053023a000fd07703ac1aa0be05982b414a08e0175c01e008003f81c40d605002680c3bc1c80cf057828b5405e011007c001de0e706a81e2000f607403540f1dc0d505f02a814c08e0177f83bc1c80af0516ee06ae941aa065e5c70307303900f20710348096020ff07203781aa0cf05f02ec16c08e043da806a8184042011ff07e83ec1ee0e406a82ce000f907703901bc0d505f02cc0fdaa01f008803f5418003f00fea834012207903881a4091a5072835711035754063820be04f826812c091045ff83ec1f20f70720354167a505682a7fc1e20e706a830416e0a904f6d03301960abf106a82b412204cf106a830415a07cff07883bc1c80a2ec06a834015a0910267883841aa0c1048ea82bc15008f044f40354110071028813e9c0e806a833811006e02f014003e007f1077835417c0bb05802bc14c08e0140043c41ca0d505682a7c41aa0a90488123b81aa0be05982c015a08e0174b01aa0ac038813408203b018002e3508f03540f603e01b008003e01a007001b5418003b010007c02200b80035419a0ad02080f4077b306a80d6200d5050027810e030010004401c00cd505982ac13608ad506002f8134096048023804001e,0x1397134e12eb12c9124911e3115810da1074105f10220fbe0f5a0f110ed40e560e0d0df80da20d170ca60c6a0c3b0bfe0bc10b6b0b2f0b170af40a8e0a0309c4096e08fd08ce089f08490826080e07f907a3074d072a06c70698065c062005e4059b055f052304da045c03d20396035a02f7028601fa01a4014d012a00ac00700000) else (0x16a0afa0f0075035419c0cc060027813809803d01c40d806b034012408203b01c00cc061c20d50408100021aa0c105d82040f9aa08103e8043c41aa0810087c83c41d20d504081f00e3e20e907203541a20a904081f2000fd07883b81c80d005802a4144070ec075835410207c,0x3650249020d01d101a20173011d00ba003c0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<841 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3336 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x100000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001040000205001000000005100000004021900000002020909000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3337 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3337 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3337 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3337 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3337 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3337 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3337 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3337 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3337 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3337 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3337 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3337 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3337 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 9, refAt (832+i.val)<3337 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<841) : refAt i<3337 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3337, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<841) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3337, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<841
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24100dfc1504037f043300dfc10ac037f05e500dfc10a4037f044f00dfc110c037f052f00dfc06fc0b47067f02d1c1a340b47057502d1c0a7c0b59024182a080906086602418215809060bca0241821480906089e0241833d80906083e02418210809060cde02418221809060a5e024181208168e085e05a3822c8168e0b0605a382118168e084a05a3831b8168e0c4605a3819a8168e037e05a3833f8168e08be05a383468168e0aea05a382d68168e052205a381698168e0d0605a383428168e072e05a381a58168e076e05a382d78168e074203ce819ac1504066b0433019ac10ac066b05e5019ac10a4066b044f019ac19ec066b0421019ac19bc066b0443019ac14ec066b052f019ac1174066b066d019ac16ac066b039f019ac15d4066b05ad019ac0a34066b02b50169409060a8202418219809060856024182f280906085202418227809060cf60241821080906088602418297809060392024180e18090608ba02418336809060d1a024181cf816b200e7067b0039c108400e705410039c10cc00e704430039c14ec00e7052f0039c1a2400e704310039c116400e704390039c179400e704290039c1a2c00e700730120c115c048301c90120c073c0483045d0120c113c0483068d0120c16b4048302a10120c0e7c075100738345801ce08be00738221801ce088200738240801ce0b8a00738254801ce094a00738250801ce093a007382b9801ce09320073824a801ce092200738297801ce0d1200738218801ce0b06007382d4801ce091600738246801ce091200738243801ce090a00738241801ce08fe0073822d801ce0b7a007382ca801ce099600738263801ce0c9600738259801ce0c6e00738324801ce096e0073825d801ce0986007382a0801ce08660073821c801ce0bca00738214801ce084e00738212801ce08460073822c801ce0cf60073820f801ce084200738337801ce0c6600738296801ce0bba00738231801ce08ce00738236801ce08e6007382b6801ce0a7a0073829d801ce0a5600738294801ce0d1e007382ed801ce03960073822e801ce0d2200738200801ce0d26007382c2801ce075e0073815b801ce0896007381df801ce0aea00738209801ce0482007381d2801ce075200738208801ce066a007381a2801ce082e007382d7801ce097a00738228801ce06a2007382af801ce08a60073831f801ce01fe0073818a801ce06260073821f801ce08aa0073831d801ce0b46007380aa801ce017e007380b6801ce02fa007380c3801ce0162007380398049a048304210120c15040483053d0120c1a2c0483045f0120c19ec048306930120c0ebc048303bf0120c104c048306890120c10c4048305830120c108c048304250120c1a44048302b70120c15d4048304010120c11640483068f0120c072c0483045d0120c176c048304430120c1104048304810120c1714048304a90120c1294048304a10120c1274048305730120c1264048304950120c12440483052f0120c16a40483048b0120c1234048304890120c121c048304850120c120c0483047f0120c116c048305bd0120c1654048304cb0120c131c0483064b0120c12cc048306370120c1924048304b70120c12ec048304c30120c10cc048304390120c1794048304290120c107c0483066f0120c197c048306330120c17bc0483056f0120c11d40483052d0120c1774048304630120c119c0483046d0120c11cc0483056d0120c14ac048305290120c0ffc04830241034ac08ec0d2b0651034ac0e740d2b05af034ac12f40d2b0351034ac157c0d2b0453034ac18fc0d2b0315034ac0c4c0d2b043f034ac11540d2b063b034ac168c0d2b061b034ac05540d2b00b1034ac03ac0d2b017d034ac18640d2b016d034ac16740d2b04f5034ac00840d2b00d1006d41a4e0d220693820081a4e0d120693822c81a4e0d1e069380e581a4e08ba0693821881a4e0b06069382ed81a4e0d160693822181a4e08820693824081a4e0b8a0693825481a4e094a0693825081a4e093a069382b981a4e09320693824a81a4e09220693829781a4e0b520693824581a4e091a0693824481a4e090e0693824281a4e09060693823f81a4e08b6069382de81a4e0b2a0693826581a4e0c960693825981a4e0c6e0693832481a4e096e0693825d81a4e097e0693826481a4e0a820693821981a4e0872069382f281a4e08520693821281a4e0cf60693820f81a4e08420693833781a4e0cbe0693831981a4e0bde069382b781a4e08ea0693829681a4e0bba0693823181a4e08ce0693823681a4e08e6069382b681a4e0a560693829481a4e0b5a0693815f81a4e073e0693813281a4e0cda0693832881a4e0d02069381ff81a4e0822069382d781a4e098a0693832981a4e06660693831f81a4e08a20693818a81a4e06260693821f81a4e08aa0693831d81a4e0b46069380a781a4e01ee0693805881a4e01d6069380be81a4e0baa069380b681a4e0b3a0693827f81a4e004200de8348c1a240d2304590348c1a3c0d2301cb0348c11740d2304310348c160c0d2305db0348c1a2c0d23045f0348c110c0d2304410348c12040d2305c50348c12a40d2304a50348c12840d23049d0348c15cc0d2304990348c12540d2304910348c14bc0d2305a90348c122c0d23048d0348c12240d2304870348c12140d2304830348c11fc0d23045b0348c16f40d2305950348c132c0d23064b0348c12cc0d2306370348c19240d2304b70348c12ec0d2304bf0348c13240d2305410348c10cc0d2304390348c17940d2304290348c109c0d2304250348c108c0d23067b0348c107c0d2304210348c19bc0d2306330348c14b40d2305dd0348c118c0d2304670348c11b40d2304730348c15b40d23053d0348c14ac0d2305290348c0ef40d2305cb0348c106c0d2303ad0348c0ebc0d23062f0348c104c0d2305af0348c13140d23044d0348c19b40d2306510348c194c0d2303330348c0ffc0d2302410348c10440d23063f0348c11440d2305750348c0c540d2303130348c0d840d21) (ReplayFast.packedGroup 4 0x1c980b08072602ca01c980df8072608ae01c9822180726088201c98240807260b8a01c9825480726094a01c9825080726093a01c982b980726093201c9824a80726092201c98297807260a8201c9821980726085601c982f2807260c0e01c9824580726091a01c9824480726090e01c9824280726090601c9823f80726085201c9821380726089e01c980398072607da01c9833d80726084201c98337807260a7a01c9829d807260a5a01c9821d80726043201c9810b80726051a01c9815a807260a9601c982a480726059e01c983288072607e601c9810280726087e01c9831e80726038601c9819380726078e039a80e1c0c240387030300e1c0bec0387045100e1c19e408a501bf82a0806fe086601bf8215806fe0bca01bf8214806fe089e01bf8221806fe0a5e01bf8120806fe037e01c380e48070e038605a3822e8168e0d1a05a38150816b2037f024100dfc1504037f043300dfc10ac037f05e500dfc10a4037f044f00dfc19ec037f041f00dfc1084037f066f00dfc110c037f052f00dfc10bc037f045900dfc160c037f042300dfc1094037f063700dfc188c037f01bf02d1c11740b4702a102d1c0a940b4705ad02d1c15d40b47028d02d1c168c0cfb032d033ec0e8c0cfb05af033ec0ecc079d05a382218168e08b205a3833d8168e085e05a382c18168e0c6e05a383118168e084205a381c98168e0cfa039680dfc10bc037f058300dfc1094037f042300dfc1164037f))
def a0 : List (Nat × Nat) := [(57,0x354102010), (223,0x6a82040c2040), (225,0xb500f107083541a2090037014004000e), (228,0xf106a82ec1500a504081e00e2040), (410,0x7883541700a504081e0080025)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4550160c100c058300e5006e4085e037e0217822b8085e0886021782208085e0902021782e28085e0952021782528085e09420217824e8085e0ae60217824c8085e092a021782488085e0a5e021782a08085e0866021782158085e0bca021783038085e0916021782468085e0912021782438085e090a021782418085e08fe021782278085e00e6021781f68085e0cf6021782108085e0a5a021782ee8085e08c6021782338085e08da021782398085e0ada0217829e8085e0a76021782958085e0a52021781918085e064a021782e68085e081a0217818a8085e05720217821f8085e0c7a021782e18085e0392021782128085e0b06021782188085e02c201c280e4c110c0393052f00e4c14b403930575010c4018608ae006182a0801860a7a0061829d80186059200618160801860646006182e580186072200618218801860b060061821180186084a00618130815d2009701bf0025c115c009704430025c1104009704810025c1714009704a90025c1294009704a10025c1274009705730025c1264009704950025c12440097052f0025c1504009704330025c10ac009705e50025c181c0097048b0025c1234009704890025c121c009704850025c120c0097047f0025c10a40097044f0025c01cc0097067b0025c10840097065f0025c18cc009705ef0025c15bc009704750025c14b4009705dd0025c118c009704670025c11b4009704730025c15b40097053d0025c14ec0097052b0025c14a4009704190025c0a84009702a50025c112c009705ad0025c1114009705c90025c1a340097014b0025c0724009704310025c160c009704230025c1094009705750025c0184009706510025c10440097004b010bc09ec042f02c9010bc1124042f0323010bc0c94042f040d010bc0bcc042f0315010bc1154042f043f010bc056c042f05c3010bc028c042f016d010bc05ec0b9d004b82108012e0832004b83288012e0822004b822d8012e0b7a004b82ca8012e0996004b83258012e0966004b82188012e0b06004b831b8012e0c92004b825b8012e0976004b825f8012e0992004b82278012e056a004b82118012e084a004b80258085e0d1a021780a58085e037e0217822b8085e0a82021782198085e0856021782f28085e0852021780398085e07da0217833d8085e083e021783378085e0c66021782218085e059e021781f98085e040a0217821f8085e0c7a0217810b80e8e0b5e03a3826280e8e0ca603a3819980e8e0c7e03a3822880e8e062603a3808280e8e001203a3822a80e8e005603a380a780e8e02e6016c810bc19ec042f041f010bc1084042f066f010bc14e4042f052b010bc0ecc042f0249010bc0f3c042f02b1010bc157c042f059101334018608b6006182de801860b2a0061826580186098e00618325801860966006180e4801860862006182c1801860c6e0061832480186096e0061825d80186098600618221801860a5e006182a080186086600618215801860bca0061821480186089e00618150801860b5a0061821180186054a00618212801860aea0061815a801860896006182e480186088a006181ff80186037e0061822b8018600e60061833d80186084200618337801860cbe00618319801860bde006182b78018608ea00618296801860bba00618231801860a720061829580186073a00618317801860b5e0061825e801860492006180968018600a2006181588018607de0061810b80186059e006181f980186040a0061821f801860b1e0061831e8018609a2006182ce80186006a00618001801860b3e0061803080162042f04f1010bc06fc042f0457010bc113c042f067b010bc1084042f053d010bc14ec042f052b010bc0b24042f0261010bc0c94042f0315010bc0f1c042f05c701a440726088601c98297807260a8201c9821980726085601c982f280726085201c9822780726054201c982d680726037e01c9822b80726084201c9829e807260a7601c9810b80726039203a3816480e8e07220322810bc19ec042f041f010bc1084042f066f010bc110c042f032d010bc0ce4042f03a3010bc0dc4042f05af010bc0ecc079d01c9820c80726089e01c9815280726088601c98297807260a8201c9821980726085601c982f280726085201c98150807260b5a01c980e48085e02c2021780b28085e037e0217822b8085e0882021782408085e0b8a021782548085e094a021782508085e093a021782b98085e09320217824a8085e0922021783038085e0916021782468085e0912021782438085e090a021782418085e08fe021780398085e07da0217833d8085e083e021782108085e0cde021782968085e0bba021782318085e08ce021782368085e08e6021782b68085e0a56021782948085e0ca2021781ce8085e042e03c381e18168e070205a382a48168e0c7e05a3818a8168e087e05a3831e8168e0b8601c282a4c15040a93053f02a4c13b4065103c382a080f0e086603c3821580f0e0bca03c3822580f0e0b9203c3822180f0e0a5e03c3821480f0e0b5a03c380df80f0e08ae03c3822080f0e090203c382e280f0e095203c3825280f0e094203c3824e80f0e0ae603c3824c80f0e092a03c3824880f0e0c0e03c3824580f0e091a03c3824480f0e090e03c3824280f0e090603c3823f80f0e089e03c3803980f0e07da03c3833d80f0e084203c3832f80f0e0a7e03c3829e80f0e0a7603c3819380f0e064603c381cd80f0e062a03c3818980f0e0786054981f98152605860549821f8152608aa0549831e815260a9205a382d78168e06ae05a382298168e0cee05a3833c8168e01ca05a382288168e01ba05a38201815ea0a93043f02a4c19bc0a93065f02a4c17bc0a93056f02a4c11d40a93052d02a4c17740a93046302a4c14e40a93052b02a4c158c0a93034d02a4c0ac40a93045302a4c0fbc0a93058f02a4c19dc0a9304d102a4c00fc0a93059d02a4c00d40b3d024181a78090606b205ae810bc115c042f067b010bc1084042f053d010bc14ec042f03c7010bc0dd4064d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4b82528012e0942004b824e8012e0ae6004b824c8012e092a004b82488012e0a5e004b82a08012e0866004b82158012e0bca004b83038012e0916004b82468012e0912004b82438012e090a004b82418012e08fe004b82148012e089e004b80398012e07da004b833d8012e0842004b83378012e0c96004b82598012e0c66004b822d8012e0b7a004b82ca8012e0996004b829e8012e00960061822e80186037a0061809d8018608be00618346801860b5a0061814f80186052a0061814b8018600c20217810b80b0607e602c1816180b06040a02c181de80b060b9602c1821f80b06075a02c1820980b060c7a02c1816080b26086202c982c180b26084602c9821280b260c6e02c9832480b260aea02c9825b80b2606c202c9812c80b26097602c9822980b26097e02c9808180b260cee02c9826480b2602e602c9826280b2602da02c9820a80b2602a202c9813a81122058301bf0160c115c058304430160c1104058304810160c1714058304a90160c1294058304a10160c1274058305730160c1264058304950160c12440583052f0160c1504058304330160c10ac058305e50160c181c0583048b0160c1234058304890160c121c058304850160c120c0583047f0160c01cc058303ed0160c19ec058304210160c197c0583053d0160c14ec058301650160c0584058303810160c0dec0583036f0160c0d540583035b0160c0c9c058305af0160c114c058303130160c13bc0583032b0160c19dc0583) (ReplayFast.packedGroup 0 0x12e037e004b822b8012e0886004b82208012e0902004b82e28012e0952))))
def a1 : List (Nat × Nat) := [(37,0xd505c82040e2040), (228,0x6a82b01500a5), (288,0xf1076839815a0a2), (676,0xec07403941aa0a4)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20500a5c10fc0297063d00a5c0fcc0297006100a5c1174029701bd00a5c117c0297054100a5c10cc0297042b00a5c17940297005100a5c16140297044d00a5c10840297053d00a5c04140297006b00a5c01b40297017300a5c01bc0297028100a5c0b1c0297044900a5c0ef4029705cb00a5c02840297056100a5c19c4029701510262401be08b6006f82de801be0b2a006f8265801be0c96006f8259801be0392006f8108801be088e006f8027801be096e006f825d801be097e006f8264801be098e006f8261801be0a82006f8219801be0856006f82f2801be084e006f8214801be0876006f8030801be08ba006f809d801be00a2006f82c2801be07fa006f8025801be089e006f8210801be0cde006f8319801be0886006f829b801be0a5e006f8295801be0a52006f8169801be0802006f815e801be00de014b80518052e0b5e014b82628052e0446014b80a18052e0536014b80b68052e0b2e014b820a8052e02a205e88051c10740147067b0051c107c014704210051c19bc014706810051c0eb40147055f01e7401be083a006f8030801be08ba006f809d801be00a2006f82a0801be0866006f8215801be0bca006f8214801be00e6006f833d801be0842006f8337801be0c66006f8221801be0a7a006f81d0801be0c82006f82d7801be097a006f81df801be0826006f82af801be02da006f80ab817f200c300510030c012c00c3067b0030c108400c305410030c14ec00c304190030c0e7c07510051802580146037e0051822b801460a8200518219801460856005182f2801460852005182278014600e60051833d80146084200518337801460c9600518259801460c660051822d801460b7a005182ca801460996005182638014608860051829d801460a5e00518225801460b5a005183468014600c2005180a580146037a0051822e80146074a00518336801460822005182a78014602ca00518218801460b060051821180146084a0051831b801460c9200518339801460c5e005182d780146096e0051825d8014609860051825e8014600a2006f8316801be0472006f81a2801be088e006f8166801be08a2006f81f9801be020a006f8035801be02e6006f80b6801be082a006f80ab817f200d703ed0035c18cc00d705ef0035c15bc00d704750035c14b400d705dd0035c118c00d7002d0035c00ac00d7000f0035c00140b39005182a080146086600518215801460bca005182e480146089e00518337801460cbe0051831980146088a005180e48014600a2006b815a801ae0492006b8169801ae05a2006b8158801ae04f6006b81f9801ae040a006b81f7801ae0892006b821f801ae0146006b80ab801ae00d6006f8037800f202cb042100b2c012c02cb044f00b2c110c02cb052f00b2c150402cb043300b2c10ac02cb05e500b2c10a402cb05ad00b2c1a3402cb006100b2c06f402cb066d00b2c117402cb053b00b2c0e9402cb054f00b2c06fc02cb045700b2c01cc02cb03ed00b2c19ec02cb041f00b2c19bc02cb065f00b2c18cc02cb053d00b2c05940323016100c8c16ac0323033f00c8c0ce40323037100c8c0e240323037b00c8c0e2c0323044500c8c11440323062f00c8c16bc0323063f00c8c0c8c032302d300c8c0024032304f100c8c0c540323031300c8c0fcc032302ab00c8c10fc0323045500c8c0d240323063d00c8c101c0323002b00c8c039401bd00618221801860a5e006182a080186086600618215801860bca00618214801860b5a0061802580186089e00618210801860cde006182178018608b2006182c1801860846006182128018600c2019182ba80646051a0191815a80b4a00c3004b0030c116400c3042f0030c160c00c304230030c109400c303350030c106400c304430030c19ec00c306370030c188c00c3052f0030c150400c304330030c10ac00c305e50030c10a400c305ad0030c06fc00c304570030c113c00c3041f0030c108400c3066f0030c14dc00c302910030c0b4c00c302cd0030c0ab400c303cf0030c0f3400c304170030c0c8400c305b30030c0cc40725004b80df8012e08ae004b82a08012e0866004b82158012e0bca004b82148012e089e004b833d8012e083e004b82108012e0cde004b83258012e0966004b822d8012e0b7a004b82ca8012e0996004b82638012e0886004b829b8012e0a5e004b802580186085e0061822c801860b060061821180186084a0061831b801860c920061831180186096e0061825d80186098600618030806460896019182d6806460d1a0191820e80646052a0191820980646025e0191831680646054a0191814880646047a0191822e806460726019181818064606c6019182a38064607660191825e80646079e019180c8816ca025f03ff0097c19ec025f04210097c110c025f052f0097c14a4025f02a70097c15d4025f02410097c0e74025d0295822180a560a5e029582a080a5608660295821580a560bca0295821480a5600c2029582d680a5600960295822c80a560cf60295821780a560b060295831b80a560c460295821280a560846029581ff80a56037e0295822b80a56089e0295820f80a5608420295833780a560a520295810b80a56054e029582ba80a560c7e0295814680a56056a029581ca80a56064202ce810bc10bc042f0583010bc1094042f0291010bc08f4072d012f82a0804be0a76012f820c804be065a03aa8030c116c00c305bd0030c165400c304cb0030c131c00c3064b0030c12cc00c3004b0030c10bc00c305830030c18dc00c306490030c12dc00c304bb0030c130c00c304430030c116400c3067b0030c188c00c304250030c108c00c301bf0030c115c00c305410030c10cc00c3042b0030c179400c304290030c113c00c3041f0030c108400c3066f0030c14e400c305850030c0a8400c3029f0030c0a5c00c3045d0030c111400c305750030c0f3c00c306250030c0a3400c3041b0030c107400c305b90030c151c00c3034f0030c12f400c303950030c0e5c00c3012f0030c0c24068d) (ReplayFast.packedGroup 3 0x5dd0037c118c00df04670037c17bc00df056f0037c11d400df04710037c14fc00df053d0037c14ec00df05370037c01bc02cb017300b2c19dc02cb002d00b2c00ac02cb045300b2c003c02cb03e700b2c0bfc02cb046b00b2c167402cb02db00b2c0c9c02cb02d700b2c141402cb04d300b2c0c4c02cb055102984055e08a2015780e48055e08be015782a08055e0a7e0157829e8055e0a760157811c8055e046e015781638055e05ae015781de8055e0b960157817f8055e0ac20157820980d920297045b00a5c16f40297059500a5c132c0297064b00a5c12cc029701c900a5c08440297044700a5c013c029704b700a5c12ec029704bf00a5c13240297007300a5c06fc0297045700a5c113c0297))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4510037c111c00df00730037c081400df043f0037c18f400df03f30037c110c00df04410037c120400df05c50037c12a400df04a50037c128400df049d0037c15cc00df04990037c125400df04910037c14bc00df06070037c122c00df048d0037c122400df04870037c121400df04830037c11fc00df03ed0037c19ec00df06330037c14b400df) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1bf0037c115c00df00610037c117400df01bd0037c072400df02110037c150400df04330037c10ac00df05e50037c109c00df04290037c10ec00df014b0037c055c00df) (ReplayFast.packedGroup 0 0xdf04210037c113c00df))))))
def a2 : List (Nat × Nat) := [(37,0x6a82e4102040), (40,0x6a82d8102040), (48,0x7c8354102040), (53,0x8803540a0049016808002200e), (55,0xd505602941420810388140080025), (81,0xfd07b03ac1aa081), (151,0xf107683541720b60540294102025), (267,0x8003c41dc0ec06082e4152070)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4850028c120c00a3047f0028c17fc00a3006d0028c071c00a301cd0028401b600e6006d81f6801b60cf6006d8210801b60a7a006d829d801b60a56006d8294801b608ae006d8193801b60646006d818a8083200a300610028c10bc00a305830028c18dc00a300510036c110c00db045d0036c01b400df03790037c0cb400df068102d7401b608ba006d8221801b60cf6006d8030801b6085e006d82c1801b60c6e006d8311801b6084a006d8211801b600a2006d8210801b60a82006d829d801b60ca2006d81d2801b60732006d814e801b6046a012e8030c012c00c300730030c0fb400c3067b0030c108400c305410030c14f400c3053b0030c14ac00c305290030c073c00c301cb0030c071400c304570030c0c9c00c3045d0030c0c8c00c303150030c1a1c00c303f30030c083400c302cb01d24014600960051833d8014608420051822180146085e005182c180146084a0051831b801460c46005181ca80146072600518028801860392006181a0801860d060061822e801860382045e8028c012c00a304430028c0d7400a302410028c117c00a3032d0028c070408b9004b833d8012e0842004b83378012e0a82004b82198012e0886004b82978012e0a56004b82158012e089e004b82f28012e009600518028801860b0a0061803680186085e0061822c801860b0600618212801860c6e006183118018600de0061820e801860142006181698018600c201398200804e6072a0139813280af2014302910050c0a340391006180368018608b2006180df8018608ae006181848018608a20061803780186083a00618221801860cf600618217801860b060061831b801860c46006182128018600c200a1822e802860a8200a1821980286085600a182f28028600a200a182c280286009600a1822780286083e00a18210802860cde00a18297802860a5600a1816980286059a00a1820080286064200a1815e80286079600a183168028604ca00a181d080286088a00a181cb80286027203468037c116c00df05bd0037c165400df04cb0037c131c00df064b0037c12cc00df006d0037c10bc00df05830037c18dc00df06490037c12dc00df04bb0037c130c00df04430037c116400df067b0037c188c00df04210037c113c00df04230037c012c00df01bf0037c115c00df00730037c109400df06730037c014400df04410037c120400df05c50037c12a400df04a50037c128400df049d0037c15cc00df04990037c125400df04910037c14bc00df05410037c10cc00df042b0037c179400df06070037c122c00df048d0037c122400df04870037c121400df04830037c11fc00df04290037c0fb400df066f0037c18cc00df045f0037c189400df01c90037c0a4400df05fd0037c0b3400df06830037c0fcc00df02050037c103400df02fb0037c070c00df062b0037c115400df015f025e401b600c2006d822e801b60a82006d8219801b60856006d82f2801b600a2006d82c2801b6089a006d8025801b6037e006d822b801b60886006d8220801b60902006d82e2801b60952006d8252801b60942006d824e801b60ae6006d824c801b6092a006d8248801b60a5e006d8303801b60916006d8246801b60912006d8243801b6090a006d8241801b608fe006d8227801b600e6006d81f6801b60cf6006d8210801b60cde006d832f801b60c66006d82f7801b60ade006d823a801b60a5a006d82ee801b608c6006d8233801b608da006d8239801b60ada006d829e801b60a76006d8295801b60a52006d809d801b6037a006d822f801b60296006d8037801b6059a006d8191801b6064a006d8168801b60722006d818a801b60626006d815c801b60862006d821f801b608aa006d8223801b60b06006d831e801b60b86006d8211801b6084a006d80e4801b60502006d8224801b60142006d80ad801b60b9e006d80368055e02f6015780168055e00c6016c8037c06fc00df014b0037c018400df045d0037c06f400df045f0037c014400df004b0037c115c00df04430037c110400df04810037c171400df04a90037c129400df04a10037c127400df05730037c126400df04950037c124400df052f0037c150400df04330037c10ac00df05e50037c181c00df048b0037c123400df04890037c121c00df04850037c120c00df047f0037c113c00df00730037c0fb400df067b0037c107c00df04210037c19bc00df053d0037c14ec00df03f30037c081400df043f0037c18f400df006f00abc109402af058300abc10c402af016100abc189402af01c300abc0c9c02af031300abc055c032302d300c8c0644042b034b010ac0dbc042b0355010ac0edc042b05af010ac0e84079d0191822f8064600e6019181f6806460cf601918210806460886019182a0806460a7e0191829e806460a5a0191829580646077e0191834080646078a019181cd8064602ca01918228806460cf2019182298064605d2019181778064607d20191828e8079202cb033b00b2c0cbc0b5d015782a08055e0a7a015781c18055e058e05ca8037c018400df045d0037c06f400df045f0037c012c00df044f0037c108400df066f0037c150400df053d0037c01bc02af02b900abc172c02af02610169401be00e6006f80df801be08ae006f8227801be040a006f821f801be0c7a006f81f9801be0296006f8030801be08ba006f80de801be08be006f8221801be0882006f8240801be0b8a006f8254801be094a006f8250801be093a006f82b9801be0932006f824a801be0922006f8297801be0a82006f8219801be0856006f82f2801be0c0e006f8245801be091a006f8244801be090e006f8242801be0906006f823f801be07da006f833d801be0842006f829e801be0a76006f8296801be0392006f80378055e08460157810a8055e0b060157810d8055e0a96015782188055e077e015780b08055e0522015780e18055e064e015781e280e6a0297045700a5c01cc0297067b00a5c10840297053d00a5c14ec0297040d00a5c03f40297032700a5c0c4c08a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6180e380186085e0061822f801860b060061831b8018600c2012f8037804be06ee012f8196804be0d0205ae8037c110c00df067b0037c10bc00df05830037c18dc00df06230037c117400df04210037c194400df03970037c0e7400df034b02d7401860096006180e780186085e006182c1801860c6e006180e38018608be00618028801860cf600618210801860a820061829e80186070e006181bf801860ca20061832080efa00a3004b0028c01cc00a305c50028c12a400a304a50028c128400a3049d0028c15cc00a304990028c125400a304910028c110c00a304410028c120400a3052f0028c018400a3042f0028c160c00a305a90028c176c00a3048b0028c123400a304890028c121c00a3) (ReplayFast.packedGroup 2 0x1be08ba006f8028801be0cf6006f8210801be0886006f82a0801be0a7a006f829d801be0a5e006f822f801be025e006f8328801be074a006f814e801be0b5a006f81d7801be077e006f81c0801be06fe006e8097c0144025f04430097c0ddc025f03390097c0cb4025f068102d74018608ba006180288018600960061822180186039e))))
def a3 : List (Nat × Nat) := [(37,0x354102040), (40,0x7883541a0081), (48,0x1e20d505982040f0061), (54,0x1aa0d006002040c0020), (55,0x1e20d505982040f8078), (80,0xf106a83041620a5), (165,0xd504081c40c0051), (178,0xf107503a41920a2)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x518226801460b5a0051821f8014608aa005180a78014600c2005180e48014600a2006d8191801b6041a006d815c801b60b96006d8209801b606c2006d80b5801b608a6006d80b9819da00c3045b0030c16f400c305950030c132c00c3064b0030c12cc00c304310030c160c00c306370030c192400c304b70030c12ec00c304bf0030c132400c304c50030c116400c304550030c053c00c304430030c16bc00c303ed0030c012c00c3065f0030c18cc00c3062d0030c111c00c301430030c05ac00c301730030c060c00c3002b0030c01ac00c300dd0030c0f9c00c3040302fc4014608aa005181f680146088600518220801460902005182e2801460952005182528014609420051824e801460ae60051824c80146092a00518248801460a5e00518218801460b06005182d4801460916005182468014609120051824380146090a005182418014608fe005182128014608b200518025801460cbe0051831980146088a005180e48014600a20061809a8018602d2006180b98018603060061833b80186005a0061806f8018608a6006181f480186080e006181b0817ca00a304590028c012c00a306330028c117400a3066d0028c194400a303330028c0ffc00a302a10028c104400a303110028c113c00a3063b0028c05a400a306090028c05f4015d004b83378012e0c66004b82e28012e0952004b82528012e0942004b824e8012e0ae6004b824c8012e092a004b82488012e0886004b82208012e0902004b82a08012e0866004b829d8012e0a5e004b82948012e0842004b833d8012e083e004b80398012e07da004b80258014600a2006182188018608b20061821c801860b06006180e7801860396006180e2801860bca00618212801860b520061831b801860bb60061822b8018602960061822e8018608be00618214801860916006182468018609120061824380186090a006182418018608fe006182ff8018600da00618030801be0cda006f81d5801be0146006f81ff801be047a006f82d7801be088a006f8154801be0392006f8329801be0666006f82c2801be0c7e006f8228801be089a006f8179801be062a006f8004801be0622006f821f801be0c12006f831e801be0c76006f8015801be016a00b08030c012c00c300510030c116400c301cf0030c10c400c305830030c176c00c300730030c110c00c304410030c120400c305c50030c12a400c304a50030c128400c3049d0030c15cc00c304990030c125400c304910030c14bc00c305a90030c122c00c3048d0030c122400c304870030c121400c304830030c11fc00c305ff0030c01b400c305410030c10cc00c304390030c179400c304290030c071400c3045f0030c072c00c3045d0030c052c00c304570030c18dc00c304250030c0fb400c3067b0030c107c00c304210030c19bc00c306330030c14f400c3053b0030c0e7400c3039f0030c190400c305af0030c16b400c306650030c0efc00c303510030c157c00c302b70030c100400c304530030c18fc00c301c90030c0bcc00c303150030c0c4400c3043f0030c0d1400c3063d0030c18ec00c303a50030c19dc00c303ff0030c02d40161005180258014600e6005181f6801460cf60051820f80146084200518337801460c9600518259801460c66005182e2801460952005182528014609420051824e801460ae60051824c80146092a005182488014608b6005182de801460b2a0051826580146088600518220801460902005182a08014608660051829e801460a5e0051802880186081a00618030801be0396006f80e0801be039a006f8217801be08be006f822b801be0872006f82c1801be05f6006f82f2801be084a006f82d4801be0c6e006f8324801be08aa006f8214801be0916006f8311801be096e006f8246801be0976006f8244801be097e006f8243801be0992006f8242801be0906006f823f801be0bfe006f8037801d60c8200758332801d6077e007581e6801d604ca007581bf801d606960075818a801d6039200758262801d6087e007582fe801d60c7a007580ae8070a00df004b0037c01cc00df04430037c110400df04810037c171400df04a90037c129400df04a10037c127400df05730037c126400df04950037c124400df052f0037c018400df01cb0037c10bc00df05830037c16a400df048b0037c123400df04890037c121c00df04850037c120c00df047f0037c17fc00df045b0037c16f400df05950037c132c00df064b0037c12cc00df06370037c192400df04b70037c12ec00df04bf0037c132400df067b0037c188c00df00510037c073400df04570037c0bec00df04550037c0c0c00df04530037c0c2400df04510037c176c00df01c10037c117c00df040d0037c0fb400df041f0037c108400df066f0037c197c00df05ef0037c15bc00df04750037c14b400df05dd0037c118c00df00a30037c0f3c00df03cb0037c131400df03af0037c0c5400df00cf0037c113400df043f0037c18f400df060b0037c19dc00df059d0037c039400df00c100704018600a200618025801860842006182a0801860a7a0061829d8018608ba00618030801be0bb6006f82c1801be085e006f80e2801be0702006f81c4801be08be006f82e5801be058a03a48030c117400c300510030c103400c3004b0030c01cc00c303ed0030c19ec00c3041f0030c108400c3066f0030c197c00c306330030c171400c304a90030c129400c304a10030c127400c305730030c126400c304950030c124400c304430030c110400c304810030c150400c304330030c14bc00c3042d0030c179400c304270030c10a400c306070030c122c00c3048d0030c122400c304870030c121400c304830030c11fc00c305ff0030c018400df04570037c0c0c00df04530037c01bc00eb01c5003ac025400eb042f003ac160c00eb0637003ac188c00eb063f003ac0c5400eb043f003ac18f400eb063b003ac19dc00eb003f003ac02d400eb003b003ac02c400eb03ff003ac01d4025f066d0097c0e7c0895) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4130036c0d8400db016b0036c114c00db0173033b4014608b6005182de801460b2a00518265801460c9600518259801460862005182c1801460c6e0051832480146096e0051825d80146097e0051826480146098a00518221801460b5e005182078014607da00518220801460902005182e2801460952005182528014609420051824e801460ae60051824c80146092a00518248801460a5e005182d4801460916005182468014609120051824380146090a005182418014608fe005182a08014608660051821c801460bca0051821480146084a0051822c80146009600518337801460c660051829e801460a7600518295801460a520051820f80146079e005181e580146075e0051818a801460626) (ReplayFast.packedGroup 2 0xdb04430036c110400db04810036c171400db04a90036c129400db04a10036c127400db05730036c126400db04950036c124400db052f0036c10c400db05830036c16a400db048b0036c123400db04890036c121c00db04850036c120c00db047f0036c116400db004b0036c18cc00db05410036c14f400db02b90036c172c00db))))
def a4 : List (Nat × Nat) := [(37,0x1aa081), (40,0x10007f83f41ec0f007703a81c20d5028008002200e), (48,0xf0075035419c0a9028008002200e), (54,0x4001fa0f006a830415a090037014004000e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51822180146088200518240801460b8a0051825480146094a0051825080146093a005182b98014609320051824a80146092200518297801460862005182c1801460b520051824580146091a0051824480146090e005182428014609060051823f8014608b6005182de801460b2a0051826580146098e005183258014609660051831b801460c920051825b801460976005182618014608460051822c80146009600518319801460a7e0051829e8014600a2006f82a3801be097a006f8037802560c5a009582238025600e60095804a8028e014600af8057802c607b200b1822e802c60c8e00b180b4802c602e600b1833b802c6005a00b18035802c608a600b181f4802c608a200b1817f80ba2015f041f0057c10c4015f05830057c18b4015f045b0057c16f4015f05950057c132c015f04c70057c192c015f04b30057c18dc015f06490057c12dc015f04bb0057c130c015f05470057c12f4015f041d0057c1504015f04330057c10e4015f05e50057c10a4015f04230057c1164015f004b0057c197c015f06330057c110c015f053d0057c14bc015f052b0057c0efc015f05cb0057c106c015f03b10057c1004015f05ad0057c0afc015f029f0057c176c015f06750057c191c015f018b0057c05a4015f01bb00d94028e088600a382208028e090200a382e28028e095200a382528028e094200a3824e8028e0ae600a3824c8028e092a00a382488028e0a5e00a382188028e0b0600a382d48028e091600a382468028e091200a382438028e090a00a382418028e08fe00a3822c8028e009600a383198028e082600a381a88028e02d600a382298028e02e60676804ac19bc012b0461004ac0f4c012b03ad01e7401ce0cde007380a9801ce02aa00738230801ce08aa007381e9801ce062603ca8037c116c00df05bd0037c165400df04cb0037c131c00df064b0037c12cc00df04310037c160c00df06370037c192400df04b70037c12ec00df04c30037c151c00df04bd0037c107400df04250037c116400df05410037c14f400df01c90037c0d4c00df006f0039c054c00e704610039c0f4c00e703ad01df401be0862006f82c1801be084a006f80e4801be06a6006f822d801be0b7a006f82ca801be0996006f8263801be0c96006f8259801be0c6e006f8324801be096e006f825d801be0986006f82a3801be097a006f822c801be088a006f8096801be07da006f8221801be0882006f8240801be0b8a006f8254801be094a006f8250801be093a006f82b9801be0932006f824a801be0922006f8297801be0b52006f8245801be091a006f8244801be090e006f8242801be0906006f823f801be0096006f8319801be0a7e006f829e801be02d2006f80b9801be00de0073833b801ce08a60073817a801ce05c602ee8028c0fb400a304430028c110400a304810028c171400a304a90028c129400a304a10028c127400a305730028c126400a304950028c124400a3052f0028c10c400a305830028c16a400a3048b0028c123400a304890028c121c00a304850028c120c00a3047f0028c116c00a305bd0028c165400a304cb0028c192c00a304b30028c18dc00a306490028c12dc00a304bb0028c12fc00a304c90028c109400a304590028c012c00a306330028c14fc00a3053d0028c131400a300510039c0f4c00e703d90039c118400e7045d0039c053400e70073004ac1114012b01c9004ac04d4012b0169004ac05cc012b006f004ac19dc012b002d004ac114c012b03e9004ac0d84012b02f50174401ce08b6007382de801ce0b2a00738265801ce0c9600738259801ce0862007382c1801ce0c6e00738324801ce096e0073825d801ce097e00738264801ce098a00738221801ce0b5e007381f6801ce088200738240801ce0b8a00738254801ce094a00738250801ce093a007382b9801ce09320073824a801ce092200738297801ce0b5200738245801ce091a00738244801ce090e00738242801ce09060073823f801ce08b200738025801ce0c660073829f801ce0a7600738316801ce00c200738223801ce0286007380b5801ce02e60073833b801ce005600738035801ce08a6007381f3801ce08a20073817a801ce066e02d68028c116c00a305bd0028c165400a304cb0028c192c00a304b30028c10c400a305830028c18dc00a306490028c12dc00a304bb0028c12fc00a304c90028c131400a304430028c16bc00a303ed0028c110400a304810028c171400a304a90028c129400a304a10028c127400a305730028c126400a304950028c124400a3052f0028c16a400a3048b0028c123400a304890028c121c00a304850028c120c00a3047f0028c116400a3004b0028c18cc00a3053f0028c14ec00a300510039c118400e7014d0039c01cc012b00950051c18b4014704470051c050c0147016b0051c05cc014706770051c00ac0147006b0051c114c014703e70051c1144014702f50051c0cdc05ad009581f680256088600958220802560902009582e2802560952009582528025609420095824e802560ae60095824c80256092a00958248802560a5e00958218802560b06009582d4802560916009582468025609120095824380256090a009582418025608fe009582128025608b200958025802560c660095829f802560a7a009582228025603920095803a8025602d2009580b9802560cee009580168025608a6009581f48025606c20095817a80ba200eb0411003ac04d40ca100738221801ce088200738240801ce0b8a00738254801ce094a00738250801ce093a007382b9801ce09320073824a801ce092200738297801ce0862007382c1801ce0b5200738245801ce091a00738244801ce090e00738242801ce09060073823f801ce084a0073822c801ce009600738319801ce00c200738222801ce039200738037801ce02d200738208801ce026a06508037c115400df03ed0037c197c00df06330037c05cc00df01830037c19dc00df002d0037c037c00df04530037c0fa400df04070037c0d840be5) (ReplayFast.packedGroup 3 0x9d80a680276097a009d82a381312012b0541004ac10cc012b0431004ac10e4012b05e5004ac113c012b0461004ac01bc012b004b004ac197c012b0633004ac0254013b044d004ec1614013b044b004ec063c013b0079004ec06bc013b01b70055402560a82009582198025608620095821c802560bca009582278025608c2009580378025608b6009582de802560b2a00958265802560c9600958259802560b060095831b802560c920095825b8025609760095825f802560992009582118025608b200958025802560cbe0095831980256098e009583358025602fa009580db8025602d2009580d8802560c8e009580d5802560a8e04c48037c027400df009b0037c112c00df058502264014607da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9d831b802760c92009d825b802760976009d825f802760992009d8263802760986009d822c8027607be009d81e98027607b2009d82308027608ba009d804a8027602a6) (ReplayFast.packedGroup 0 0x9d822d802760b7a009d82ca802760996009d8325802760966009d8218802760b06))))
def a5 : List (Nat × Nat) := [(40,0x1fa0f607803b81c20d5028008002200e), (55,0x1b306a81fc08203f), (57,0x7e83d81dc0e106a81c40de067), (58,0x2000f606a81c40d2029), (74,0x7f03c01aa0c003c81b80a0020), (78,0x4041fa0f007083540a0020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1582b98005609320015824a80056092200158297800560862001582c1800560b520015824580056091a0015824480056090e001582428005609060015823f800560a8200158219800560872001582f280056084e00158025800560cde00158319800560a5a001582ee8005608c6001582338005608da00158239800560ada0015829e800560a560015829480056083e001581e880056076a0015822e8005607920015808580056023e0015809080056030a001580888005600f2001580408005601060015822580056088a0015823b800560b0a001583168005608f20015822680056088e0015823e800560122001583358005608f60015815f80056010e0015800a8044e0776011382098019a0223044f0088c10740223045b0088c16f4022305950088c132c0223064b0088c12cc022304310088c160c022306370088c1924022304b70088c12ec022304bf0088c1324022304230088c11640223004b0088c18cc022304c70088c15040223053d0088c02ac022300a90088c18ec022304010088c10fc022303bb0088c0c5c022304130088c1154022301670088c053c022306470088c151c0989010b822b8042e0096010b832f8042e0c6a010b82478042e0926010b824b8042e0ae2010b824d8042e093e010b82518042e094e010b82968042e0bba010b82318042e08ce010b82368042e08e6010b82b68042e08b6010b82de8042e0b2a010b82658042e0b0e010b825a8042e0a72010b829b8042e0a56010b82948042e022e010b808c8042e0216011180888044e09560113823b8044e095a0113823c8044e09620113823e8044e095e01138089811ea0163044f0058c1164016304570058c041c0163045b0058c16f4016305950058c132c0163064b0058c12cc016304310058c160c016306370058c1924016304b70058c12ec016304bf0058c1324016304230058c012c016306330058c131c016300b10097c1184025f03d10097c0ed4025f045d0097c04bc02770139009dc02a40277017d009dc05a40277016b009dc191c02770135009dc151c02770445009dc13140277062d009dc050c088d0139822b804e6083a01398221804e6088201398240804e60b8a01398254804e6094a01398250804e6093a013982b9804e609320139824a804e6092201398297804e60862013982c1804e60b5201398245804e6091a01398244804e6090e01398242804e609060139823f804e608b201398025804e60cbe01398319804e60a5a013982ee804e608c601398233804e608da01398239804e60ada013982a0804e60a7a01398295804e60a5201398200804e6077601398209804e602d6013980c2804e6022e0139808c804e6022201398270804e608ee0139823d804e608fa04788097c113c025f041d0097c110c025f04410097c1204025f05c50097c12a4025f04a50097c1284025f049d0097c15cc025f04990097c1254025f04910097c14bc025f04310097c160c025f05a90097c122c025f048d0097c1224025f04870097c1214025f04830097c11fc025f05410097c10cc025f04390097c1794025f04270097c1164025f004b0097c18cc025f052d0097c1774025f04630097c119c025f046d0097c11cc025f056d0097c14f4025f052b0097c14a4025f00790097c0204025f00830097c112c025f04450097c11dc025f05850097c18b4025f04790097c1134025f04470097c11f4025f00910097c11ec025f02bf0097c0054025f03bb0097c104c025f016b0097c05e4025f017d0097c019c025f00870335402c6089e00b182a0802c6086600b18218802c6087200b182f2802c60b0600b1822c802c6009600b18319802c60a7600b1820f802c600de00b181f2802c6012a00b18051802c607fe00b181d3802c6082200b180b4802c602fa00b18335802c6015a00b18226802c60b0a06668051c107c014700950051c1504014704330051c10c4014704390051c17940147044f0051c01bc014704570051c160c014706490051c11640147004b0051c197c014706330051c116c014704410051c02bc014700ab0051c04840147017d0051c06dc014701170051c05a40147016b0051c06bc014704e50051c13f4014706690051c13cc014701970051c066409d5005181f680146083a0051822d801460b7a005182ca8014609960051832580146096600518218801460b060051831b801460c920051825b8014609760051825f80146099200518212801460a8200518219801460872005182f28014608b20051829f801460a7a005180288028e081a00a3807e8028e020a00a380818028e08aa00a382288028e08a600a38051802c60c5a00b181b0802c6088a00b18174802c605de00b18131802c605c600b182e5802c6077600b18262802c607be00b181ec802c6083600b18227802c608ba00b18040802c607a600b18230802c6029a00af8227802be009600af832f802be0c6600af820f802be00de00af80d8802be036e00aa8051c114c014706370051c1094014704430051c14fc0147053b0051c07240147009d0051c0d44014705af0051c0b540147033702bd4027608a6009d829f802760a7a009d8296802760a56009d81748027605de009d81f4802760a3a01e48039c150400e7053d0039c0d8400e702b902e5401460a82005182198014608620051821c801460bca00518214801460b0600518212801460cde0051829e8014600a2007381f5801ce0c7a0073832a801ce087e0073804e801ce01460073820f801ce00e600af8057802c6039200b18308802c604c200b1812e8172a015f04490057c1504015f04330057c10c4015f04390057c1794015f04290057c160c015f04250057c19bc015f06330057c17f4015f02350057c0a04015f00950336401ce08b6007382de801ce0b2a00738265801ce0c9600738259801ce0862007382c1801ce0c6e00738324801ce096e0073825d801ce097e00738264801ce098e00738261801ce08b200738039802be029a00af825e802be0a8e04c48051c19bc014704610051c0c540795) (ReplayFast.packedGroup 3 0x4b000ac18cc002b00150041c0f54010703db0041c11840107045d0041c042c010701850041c01e4010701690041c05ac010706470041c04d4010705470041c1114010704c50041c18b4010701430223401e602a6007980a6801e6097a007982a381312002b0051000ac116c002b05bd000ac1654002b04cb000ac192c002b04b3000ac10c4002b0583000ac18dc002b0649000ac12dc002b04bb000ac12fc002b04c9000ac131c002b04c3000ac1164002b00b1000ac005400f30461003cc054c00f3014d003cc12f400f3054702624005600a20015805880056089e0015822c8005608ae0015808380056083a0015822180056088200158240800560b8a0015825480056094a0015825080056093a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4a1000ac1274002b0573000ac1264002b0495000ac1244002b052f000ac10c4002b0583000ac16a4002b048b000ac1234002b0489000ac121c002b0485000ac120c002b047f000ac116c002b05bd000ac1654002b04cb000ac192c002b04b3000ac18dc002b0649000ac12dc002b04bb000ac12fc002b04c9000ac131c002b04c3000ac108c002b) (ReplayFast.packedGroup 1 0x2b0459000ac0144002b0457000ac041c002b0443000ac1104002b0481000ac1714002b04a9000ac1294002b))))
def a6 : List (Nat × Nat) := [(10,0x8083f41ec0f00770354040011), (40,0x7e83d81e00ee0708354040011), (57,0x2000fd06a83341820ad), (60,0x26a13301fc0e206f), (78,0x1d80d506802b012004c), (81,0x1ec0f0070035418007f0370140070020), (87,0xd9835418007f03d01b8070020), (133,0x16a02c00e006a81e40a0020), (156,0x1fa0fa07803801aa079037014007a020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bd0043c1654010f04cb0043c131c010f064b0043c12cc010f05830043c18dc010f06490043c12dc010f04bb0043c130c010f05470043c12f4010f004b0043c197c010f05410043c14f4010f041d0043c172c010f03bf0043c0acc010f041b0043c0eb4010f044d0043c1184010f01b30043c06c4010f04170043c062c010f009b0043c021c089d00d982098036608b600d982de803660b2a00d98265803660c9600d9825980366086200d982c1803660c6e00d9832480366096e00d9825d80366097e00d9826480366084a00d9822c803660cbe00d98296803660bba00d98231803660bde00d982b78036608ea00d982378036608d200d982a0803660a7e00d9829e803660a7200d9826280366028200d980a18036609fe00d9809f8036608a600d982238036608be00d981dc8036604c600d98174803660be600d982068036605ce00d9822a803660a6a00d982d3803660a0a04648058c116c016305bd0058c1654016304cb0058c192c016304b30058c10c4016305830058c18dc016306490058c12dc016304bb0058c12fc016304c90058c1094016304590058c012c016306330058c15040163053f0058c14f40163016f0058c05a4016304130058c03640163040d0058c114c016302e90058c02c4022304c50088c050c0223013f0088c111c0223045f0088c098c077100b18025802c60c6600b1822c802c602d200b180b7802c601b200b1829f802c60a7a00b18209802c6081a00b18229802c605de00b18088802c605c600b1822f802c608aa00b180a3802c601fa00b18223802c60162043c8089c104402270129032840446081a0111820e804460a820111829f804460a7a011182098044601b2011181df8044608a6011182b480bba020f04430083c14b4020f01ef0083c07ac0b25008582a080216086600858216802160bca0085821380216089e00858025802160c660085833580216010a00a88058c11640163004b0058c18cc016301690058c05bc0163040d0058c104c016300d903104028e026600a3831c8028e06160450804ac176c012b0207004ac0a2c012b02b901674020e0096008383198020e089e00838037802aa00db03d30036c0c4c079500518099801460c720051817c81142002b0443000ac1104002b0481000ac1714002b04a9000ac1294002b04a1000ac1274002b0573000ac1264002b0495000ac1244002b052f000ac10c4002b0583000ac16a4002b048b000ac1234002b0489000ac121c002b0485000ac120c002b047f000ac116c002b05bd000ac1654002b04cb000ac192c002b04b3000ac18dc002b0649000ac12dc002b04bb000ac12fc002b04c9000ac131c002b04c3000ac1504002b0433000ac10e4002b05e5000ac10a4002b0459000ac012c002b066f000ac18cc002b0051000ac115c002b0107000ac005400db006d0041c01e4010704610041c0f2c010703cf0041c0ebc010703ad0041c16b4010705af0041c1314010704ef0041c053c010704fb0041c0544010704550041c1124010703170041c089c0107043f0041c020c012b010b004ac0614012b0167004ac1044012b0133004ac0cac012b02d502284020e08b2008380258020e0c660083822e8020e0cda008383288020e0542008381ff8020e0822008382278020e0c76008380b38020e02fa00aa8036c005400db04590036c014400db04570036c041c00db045b0036c16f400db05950036c132c00db064b0036c12cc00db04310036c160c00db06370036c192400db04b70036c12ec00db04bf0036c132400db05410036c10cc00db04390036c179400db04290036c109c00db004b0036c19bc00db06330036c110c00db052f0036c01b40107041f0041c0f3c010703af0041c0eb40107044d0041c16b4010704c50041c020c012b045d004ac19b4012b0651004ac0a84012b03ff004ac1044012b044f004ac05a4012b017d004ac19ac012b008500544020e0886008382208020e0902008382e28020e0952008382528020e09420083824e8020e0ae60083824c8020e092a008382488020e0a5e008382188020e0b06008382d48020e0916008382468020e0912008382438020e090a008382418020e08fe0083822c8020e0096008383198020e0216008380c28020e02d2008380b58020e026a008380a18020e088a008383168111a00db00150036c116400db00510036c115c00db01070036c110c00db04410036c120400db05c50036c12a400db04a50036c128400db049d0036c15cc00db04990036c125400db04910036c14bc00db04310036c160c00db05a90036c122c00db048d0036c122400db04870036c121400db04830036c11fc00db045b0036c16f400db05950036c132c00db064b0036c12cc00db06370036c192400db04b70036c12ec00db04bf0036c132400db04230036c012c00db06330036c131c00db04610036c020c00db006d004ac1314012b0547004ac021c012b010b004ac191c012b018500b44021e083a008782a08021e08660087821c8021e0bca008782148021e0b06008782128021e08860087829e8021e0a5e0087822e8021e0cda008781528021e0542008780e48021e0b5a008781a98021e076203be8041c1184010700950041c028c010703ff0336401b608b6006d82de801b60b2a006d8265801b6098e006d8325801b60966006d8218801b60b06006d831b801b60c92006d825b801b60976006d8261801b609d2006d825e801b6002a006d822c801b600a2006d822b801b6020e006d81f6801b60886006d8220801b60902006d82e2801b60952006d8252801b60942006d824e801b60ae6006d824c801b6092a006d8248801b60a5e006d82d4801b60916006d8246801b60912006d8243801b6090a006d8241801b608fe006d8212801b60cde006d8041801b6030a006d8085801b608ba006d8336801b60ca2006d8152801b60aa6006d80e4801b600da008781f58021e0caa0087832e81122010704590041c012c010706330041c05ac010706590041c050c010704530041c01cc088d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4c7000dc192c003704b3000dc160c00370637000dc1924003704b7000dc12ec003704c3000dc151c003704bd000dc05cc00370443000dc110400370481000dc1714003704a9000dc1294003704a1000dc127400370573000dc126400370495000dc12440037052f000dc16a40037048b000dc123400370489000dc121c00370485000dc120c0037047f000dc150400370433000dc10e4003705e5000dc10a400370425000dc19bc00370633000dc14b4003705dd000dc118c00370467000dc17bc0037056f000dc11d400370471000dc14fc0037053d000dc0444003702eb000dc0fa4003701e7000dc097c003701df000dc10f40037046b000dc045c0037002d000dc0fac0037001d000dc006c023f0455008fc1124023f036d03084045e0cde011781f98045e0bfe011781678113a0223065f0088c14b4022305dd0088c118c022304670088c17bc0223056f0088c11d4022304710088c101c022302e70088c0b94022304550088c11ac022300df0088c038c0223001d0088c02fc0223043d0088c0c0408a1009b82298026e0a82009b82198026e0872009b82f28026e0852009b82c18026e084a009b83378026e0cbe009b82968026e0bba009b82318026e08ce009b82f78026e0ade009b823a8026e08e2009b829f8026e0a7a009b81318026e04ba009b81748026e0be6009b82068026e080e009b81738026e0aca009b81728026e08aa009b82358026e01be009b81f58026e004606108043c116c010f) (ReplayFast.packedGroup 0 0xdc060c0037009b000dc114c0037045b000dc16f400370595000dc132c0037))))
def a7 : List (Nat × Nat) := [(10,0x3f41ec0f00770354040011), (13,0x7c02e210007603ac1aa0d105681b80a004c), (40,0x1aa0cf04881e40e2069), (54,0x7f83f41ec0ee070833c17c07e), (65,0x6cc2800d506001fc070020), (66,0x6942800d506000ec070020), (67,0xf805f82000fd07603ac1aa06e), (74,0xd284001fa0e106082f815a091), (81,0x1c20d504881e40e2069), (88,0x2e010007803540dc068), (108,0x5382000f007503540dc06d), (131,0x6a833c15e08f), (136,0x14e07583541a20cd06581b80ce050), (137,0x2000f606a81c40d2067)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf1803b803c601e2013f81f6804fe01ea013f8204804fe0026013f8307804fe03c6013f805d804fe03ea013f81f9802ca01eb053f007ac14f401eb0453007ac0c1c05dd00f18223803c6012200f18025803c60c6600f18296803c60a5600f1821e803c6016e00f18007803c6016600f180f2803c6017600f182f9803c60c1e04528022c03bc008b04450022c0fd4008b004b0022c18cc008b052d0022c1774008b04630022c17bc008b056f0022c11d4008b046f0022c11a4008b04430022c14dc008b05290022c164c008b04650022c0914008b024f0022c092c008b05270022c1494008b04470022c0724008b05af0022c1134008b04250022c089c008b055b0022c1574008b05830022c112c008b05990022c10bc008b04310022c1724008b04350022c10ac008b042d0022c0244008b00970022c01dc008b00450078c10f401e300030078c02dc01e300b30078c02e401e300590078c04d401e300750078c0f8408b900b78337802de07e600b78020802de0b36043e8022c012c008b066f0022c197c008b06330022c187c008b06310022c115c008b043f0022c0114016f0035005bc02cc016f00b70078c00ec01e300250078c115401e302fd0178403be088600ef8296803be044200ef810f803be0b5e00ef81278164a01d7066f0075c110c01d7052f0075c14b401d704270075c10a401d7043b0075c184401d705e9010c4009e0892002781448009e0886002782968009e0af2002783378009e004e00eb82c9803ae03a200eb8284803ae0b8200eb82c6803ae06de00eb82f3803ae06e200eb82a4803ae04ae01c88013c1124004f02890013c110c004f052d0013c15e4004f066f0013c076c004f051b0013c09cc004f058d0013c0dbc004f05e70013c0dc4004f05490013c08c40391002382f78008e0ade0023823a8008e0a5a002382ee8008e08c6002380118009e004e059c806dc115401b7065f006dc110c01b7053d006dc14ec01b70539006dc14dc01b7040d006dc036c01d7042f0075c160c01d704250075c18dc01d700eb0077c151c01df00ef0078c184c01e301c90078c090401e306270078c0a3c01e303950078c03c401eb0623007ac115c01eb0327007ac0c8c01eb01ff018c403be01d600ef806d803be085e00ef82c1803be0c6e00ef8206803be08aa00ef832f803be088600ef829e803be0a7600ef829c803be0a6e00ef807a803be01de013f822b804fe064e013f8191804fe08a6013f8313804fe03fe013f81a6804fe0632013f83118045a0277053f009dc14ec02770537009dc1144027702dd009dc0b5c02770403009dc074c0a6100eb806d803ae085e00eb82c1803ae0c6e00eb8212803ae081a00eb822a803ae0cbe00eb8221803ae0a7a00eb829d803ae0a7200eb829b803ae0b5e00eb8075804ee0392013b8313804ee051e013b8078804ee01de013b822b804ee064e013b8191804ee08a2013b80ff804ee02ca013b818c804ee0c4603928075c036c01d7042f0075c160c01d706370075c103401d704550075c197c01d704430075c14f401d7053b0075c14e401d705370075c0a4c01d706130075c0cc401d700f50075c0e4c01d704570075c0c9c01d703230075c188c01d701ff018c4036e081a00db822a8036e009600db832f8036e0c6600db82968036e0bba00db82318036e0bde00db82b78036e08ea00db82378036e08d200db82218036e0a7e00db829e8036e0a7600db829b8036e02c600db80798036e01f200db807b8036e08a600db822b8036e064e00db81918036e08a200db83098036e0c3e00db81f98036e03fe00db82228036e089e00db821f8036e0c7600db809d8036e02ca00db830d8036e05ba00db80e98036e03e200db82018036e08ca00db82988036e05da00db80128036e0ab200db82038036e0ca200db806d803ae010200eb8075802aa027700f9009dc115c0277061f009dc10340277053d009dc14ec02770327009dc0c8c027701ff009dc10fc0277063b009dc113c027700f7009dc184c02770445009dc0fcc02770451009dc03cc02770453009dc058c0277004b009dc18cc0277053f009dc0d34027700fb009dc0ba4027700eb009dc07c4027700ab009dc186c02770081009dc0cfc08b9012f82a0804be0866012f8218804be0872012f82f2804be08b2012f8025804be0cbe012f829e804be0a76012f8207804be064e012f8191804be0626012f81f9804be040e012f8230804be089e012f8037804be00f2012f808f804be02fa012f80db804be0162012f8279806ba023f0541008fc10cc023f0439008fc1794023f044f008fc1184023f006f008fc160c023f004b008fc18cc023f066b008fc02ac023f00ad008fc1134023f05850333403ee081a00fb8296803ee0bba00fb8231803ee08ce00fb82f7803ee0ade00fb823a803ee08e200fb829f803ee0a7a00fb8229803ee05de00fb8174803ee080e00fb82b2803ee05c600fb8172803ee08aa00fb8235803ee01f6011f83108047e023e012f808b81162023f0455008fc1034023f065f008fc14fc023f053d008fc14ec023f00f9008fc03dc023f0457008fc0c9c023f0323008fc1144023f01ff008fc07c4023f043f008fc0b6c023f0021008fc100c01b5011782178045e072a011782c18045e0526011780e48109201f7040d007dc14f401f7053b007dc14ac01f70529007dc10f401f7009d007dc03f401f700fb008bc1164022f0395008bc115c022f0327008bc0c8c022f028d008bc0fcc022f01ff01064026e0376009b80c18026e08b2009b82188026e0a7e009b829e8026e0826009b806c8026e010e009b822f8026e028a009b80a38026e08a6009b82238026e0036009b82068026e05de009b83108026e05c6009b821e8026e01fa0454800dc114c00370183000dc197c0037052d000dc177400370463000dc119c003705ef000dc15bc00370475000dc11c40037053f000dc14f40037001b004dc0bbc01370621004dc101c013702e3004dc0b940137043d004dc11540137046b004dc007401bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x67009fc059c027f0079009fc024c027f0133009fc1184027f0661022e403c6087a00f18319803c60a5600f18294803c607e200f1831e803c6041a06048077c0a2401df02830077c10c401df01c90077c10940b050045822480116009600458337801160c66004582f7801160ade0045823a801160a5a004582ee8011608c600458221801160a72004582958011604e2004581398011601de0045822280116008a00f18267803c60a0a00f18114803c60a1200f18112803c60a2200f182ce803c60b5e00f18225803c6048e00f182b1803c6049a00f182b5803c6088e00f180e4803c6089a00f182c5803c6084a00f182e4803c60b0600f1821a803c6085e00f18218803c6085600f18048803c6012e) (ReplayFast.packedGroup 2 0x20b044f0082c1164020b043d0082c111c020b03f90082c012c020b066f0082c18cc020b04430082c14bc020b00b50082c02ec020b017d0082c03c4020b043f0082c1804020b05130082c07dc020b05ad0082c0abc020b024d0082c0aac020b05af0082c1314020b05f90082c050c020b0105009fc05ac027f))))
def a8 : List (Nat × Nat) := [(13,0x3e017108003b01d60d505681b80a004c), (17,0x6a813c05e00f), (19,0x3c41aa09104682240e202e), (34,0x1dc0e406a82c011c02e), (77,0x2e210007803540dc06d), (91,0x3541340960470104042011), (109,0x2000f106a8338122051), (117,0x1b307883b81aa0b005282380e202e), (119,0xd505882bc158091), (120,0x880354180090043808003e00c), (122,0x1e20ec06a832812204c), (125,0xa704001d80eb06a81b80a204c), (130,0x9a84cc14107803901aa0c005982bc1580ab054826812008e044021c04000c), (139,0x10007883b81d80d506802b0122070), (143,0x3e014007f0354180020), (151,0x4d426608003c01c20d5068033c122067), (157,0x3a01cc0d50680338122048)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x443000dc14fc0037053d000dc14bc00370593000dc11ac00370071000dc09bc003703f5000dc08b400370229000dc142400370515000dc089400370445000dc16bc0037044b000dc011c0037027f000dc09f40037027b000dc10c400370459000dc10f40037042d000dc113c00370583000dc179400370077000dc109400370649000dc10a400370261000dc09740037025f000dc12dc003705ad000dc12ec003704c3000dc12f40037012d000dc006c01e300f10082c0044020b04530082c0ba4020b02eb0082c1034020b02e70082c1154020b01550082c05a4020b01830088403c6089e00f1821e803c6088600f18220803c6090200f182e2803c6095200f18252803c6094200f1824e803c60ae600f1824c803c6092a00f18248803c60a5e00f18218803c60b0600f182d4803c6091600f18246803c6091200f18243803c6090a00f18241803c608fe00f182ff803c608b200f18025803c60c6600f1829f803c60a7a00f180788041608a6010581748041605d6010582068041605ce0105822a80416003a010580aa80416005a010580b9805a201e3045b0078c16f401e305950078c132c01e3064b0078c12cc01e304310078c160c01e306490078c12dc01e304bb0078c12fc01e304c90078c131c01e304c30078c10f401e304590078c012c01e306330078c150401e3053d0078c040c01e300f10082c059c020b01690082c0514020b00790082c117c020b04610082c0eb4077500f18227803c6087a00f18221803c6088200f18240803c60b8a00f18254803c6094a00f18250803c6093a00f182b9803c6093200f1824a803c6092200f18297803c60b0600f182d4803c6091600f18246803c6091200f18243803c6090a00f18241803c608fe00f182ff803c60a8200f18219803c6085a00f182f2803c6085200f182d6803c60cde00f180b9803c602fa00f1833b803c601e20105808f80416003a0105821f8041608aa0105818b8191200370541000dc10cc0037042d000dc179400370429000dc10c400370583000dc10940037043d000dc19bc0037065b000dc117c0037001b0082c00440209001b822c8006e0862001b80258006e0c66001b829f8006e0a7a001b82298006e05d2001b81758006e081a001b81738006e08aa001b80aa8006e003601688082c113c020b043d0082c110c020b04410082c1204020b05c50082c12a4020b04a50082c1284020b049d0082c15cc020b04990082c1254020b04910082c14bc020b04310082c160c020b05a90082c122c020b048d0082c1224020b04870082c1214020b04830082c11fc020b05ff0082c1504020b04330082c10b4020b05e50082c1164020b004b0082c19bc020b06330082c0514020b01030082c059c020b01730082c05f4020b06770082c03c4020b011f0082c020c020b001d0082c10fc020b03b30082c0f34020b0317022a4011e088a004783198011e0a7e0047829e8011e0a76004782238011e01de004780e48011e087a004782128011e001e004782c18011e085e004782188011e0716004781c78011e0706004781c88011e050e0047804e8011e05be004782278011e0206004782288011e00ee004780048011e026e0047802c8011e00be004780148011e07e60047802380416064604568038c14b400e305dd0038c118c00e304670038c17bc00e3056f0038c11d400e304710038c11ac00e306330038c171400e304a90038c129400e304a10038c127400e305730038c126400e304950038c124400e304430038c110400e304810038c150400e304330038c14bc00e303f90038c094c00e304470038c03bc00e3043d0038c003c00e300710082c10bc020b04310082c0e3c020b03830082c0e44020b02850082c0a1c020b009d0082c1114020b042d0082c113c020b01490082c1794020b04290082c181c020b06030082c122c020b048d0082c1224020b04870082c1214020b04830082c11fc020b05ff0082c04fc020b05ad0082c0414028f02af00a3c0aac028f00bb00a3c1994028f00930033404fe089e013f821e804fe0886013f8220804fe0902013f82e2804fe0952013f8252804fe0942013f824e804fe0ae6013f824c804fe092a013f8248804fe0a5e013f82a0804fe0866013f8216804fe0bca013f8303804fe0916013f8246804fe0912013f8243804fe090a013f8241804fe08fe013f82ff804fe0a5a013f82ee804fe08c6013f8233804fe0bde013f82b7804fe08ea013f8238804fe08d6013f82c9804fe0cde013f82c2804fe089a013f8305804fe087e013f80fb81802020b05410082c10cc020b042d0082c1794020b04290082c113c020b004b0082c18cc020b04430082c14bc020b044b0082c16b4020b00770082c0abc020b02ab0082c02a4020b00930332401c604a600718223801c60a5a007182ee801c608c600718233801c60bde007182b7801c608ea00718238801c608d600718077801c6087a00718007801c604d600718221801c60b2600718025801c60cde00718325801c6096600718319801c60b8a00718254801c6094a00718250801c6093a007182b9801c609320071824a801c609220071822d801c60b7a007182ca801c6099600718263801c6088200718240801c60a8200718219801c60a5e00718295801c60a520071821c801c60b06007182f2801c6084a007182d4801c60c9200718213801c60852007180e4801c609160071825b801c60c060071811c801c6050a0071811b801c6050200718246801c6097600718227801c609120071825f801c6098600718243801c6099200718242801c609060071823f801c60bfe00718082801c6023e0071809f801c60c760071821f801c60c0200718289801c603ee00718225801c60b5a007180388051e055e014781268051e0556014780548051e0b5e014780498051e09de0147822f8051e0cca014781958051e07a6014781e08051e041201fc809fc113c027f0429009fc012c027f0633009fc19ac027f00ad009fc1134027f0401009fc1614027f02af009fc198c0895) (ReplayFast.packedGroup 3 0xf182d7803c6098a00f18113803c60aa600f182ad803c6028200f18154803c600e200f1809a803c600b200f180bb8059a00e305410038c14ec00e303a7022e4011e087a004782968011e0bba004782318011e0bde004782b78011e08ea004782688011e0b3a0047832f8011e0c660047829f8011e0a7a004782298011e05d2004781758011e081a004782038011e05ce004781728011e08aa004782628011e003e004780a78011e0056004780728169a00370045000dc11240037004b000dc19bc0037064b000dc12cc00370633000dc14b4003705dd000dc118c00370467000dc17bc0037056f000dc11d400370471000dc116c003705bd000dc1654003704cb000dc131c00370541000dc10cc0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6330042c110c010b00f10042c151c010b022b0042c12f4010b05850042c04b4010b044d0042c0164010b00b90042403c608b600f182de803c60b2a00f18265803c60c9600f18259803c6086200f182c1803c60c9200f1825b803c6097600f1825f803c6099200f18222803c607ea00f1822c803c6009600f18319803c6088600f18297803c60a52) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4c70042c192c010b04b30042c10c4010b05830042c1924010b04b70042c12ec010b04c30042c1504010b04330042c10b4010b05e50042c1114010b03f50042c1164010b) (ReplayFast.packedGroup 0 0x10b045b0042c16f4010b05950042c132c010b))))))
def a9 : List (Nat × Nat) := [(13,0x1dc0e406a823811402e), (35,0x4d40ec06a824011808b0388130040008), (56,0xf60740354170078), (66,0xf007203541800af054029c10c05002680e0040008), (159,0x3541800b704d024011c08a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53d002ac114c00ab035f0175401160a7200458083801160bea004581fc801160a5a004582ee8011608c600458233801160bde004582b78011608ea004582388011608d60045822a801160886004582bc80116087a004581f5801160392004582fb801160bf6004581218011604b200458226801160be60045801b8011608a6004580688002a002f0449000bc0054002f0107000bc1154002f0443000bc14b4002f0579000bc10f4002f03eb000bc19bc002f064b000bc12cc002f0633000bc1774002f0463000bc119c002f05ef000bc15bc002f0475000bc11c4002f05c5000bc12a4002f04a5000bc1284002f049d000bc15cc002f0499000bc1254002f0491000bc11b4002f0473000bc15b4002f045b000bc16f4002f0595000bc132c002f0441000bc1204002f0541000bc10cc002f0539000bc14bc002f052b000bc14a4002f042f000bc10e4002f0583000bc1794002f0425000bc16a4002f0649000bc10a4002f048b000bc12dc002f048d000bc12ec002f0489000bc12fc002f0487000bc1324002f0485000bc120c002f047f000bc005c008b05fd0022c0724008b0045002ac164c00ab046b002ac07b400ab050d002ac10fc00ab0275002ac170c00ab03f9002ac17d400ab05f7002ac091c00ab0243002ac17ec00ab05ed002ac131400ab044d002ac00b400ab00d5002ac00dc00ab003300054011608920045800a801160a820045821980116085e0045821c801160bca00458214801160c66004582c180116084a0045833780116088600458296801160af20045821e80116002e004582fe801160c3a004580e480116088a00458220801160902004582e2801160952004582528011609420045824e801160ae60045824c80116092a00458248801160a5e004582d4801160916004582468011609120045824380116090a004582418011608fe0045822c80116020e0045822a8011607d6004582f7801160ade0045823a801160bba004582318011608ce004582368011608e6004582b6801160a7200458295801160a5200458268801160a0a004582918011603d20045828b801160a42004582ce801160b4a0045821f801160bda00458001801160b86004580158011600620045805a801160036004582ed801160c4a0045820e801160002004582c280116044e004582d7801160482004582788011606920045820d801160b76004581eb801160bc203948000c0fd4000304430000c14fc0003053b0000c112c0003022b0000c00d4000305530000c1574000300010022c0304008b02d902284006e0096001b83198006e089e001b831d8006e0cd6001b80558006e089a001b803b8006e0b0a044a800bc10bc002f0583000bc1094002f0459000bc0a14002f027f00e4400560892001580228005600360015800b80056002a005582178015608b2005582c180156050a005580e481092002b0449000ac0114002b001b000ac005c002b00ef000ac10f4002b0447000ac14b4002b05dd000ac118c002b05ef000ac15bc002b0475000ac1344002b059d000ac012c002b066f000ac1714002b04a9000ac1294002b04a1000ac1274002b0573000ac1264002b0495000ac1244002b0443000ac1104002b0481000ac1504002b0433000ac14e4002b052f000ac00a4002b0445000ac0a14002b022d000ac0a04002b0431000ac193c002b042d000ac113c002b0583000ac0fe4002b051b000ac093c002b024b000ac149c002b05e5000ac1094002b05a9000ac16bc002b044d000ac109c002b0429000ac08e4002b0235000ac122c002b0091000ac16b4002b048d000ac1224002b0487000ac1214002b0483000ac11fc002b05ff000ac0154002b011f000ac19ac002b041f000ac0e84002b0089000ac005400cf00710033c16e400cf04190033c0f2400cf03cf0033c0c7407c5005582238015608b6005582de801560b2a00558265801560c9600558259801560862005582c1801560c920055825b8015609760055825f8015609920055826280156028600558221801560b5e00558025801560c660055829f801560a7a0055805d8015602fa00558033801560032005582298015605d6005581768015606ce0055820680156002a005580b5801560742005580a681182005300ef0014c10f4005304470014c012c005306330014c1714005304a90014c1294005304a10014c1274005305730014c1264005304950014c1244005304430014c1104005304810014c1504005304330014c14f40053052f0014c0fdc005300030014c0724005304250014c160c005304310014c0e3c005303830014c0e44005302870014c0e2c0053009d0014c10b40053044f0014c040c005300190014c1794005306070014c122c0053048d0014c1224005304870014c1214005304830014c11fc005305ff0014c00a400ab00b5002ac011c00ab00a9002ac100400ab0093002ac172c08bd004782a08011e0a76004781ff8011e0102004781d281172002f052d000bc1774002f0463000bc17bc002f056f000bc11d4002f04d1000bc1674002f0505000bc012c002f066f000bc192c002f04b3000bc18cc002f05c5000bc12a4002f04a5000bc1284002f049d000bc15cc002f0499000bc1254002f0491000bc119c002f046d000bc11cc002f056d000bc116c002f05bd000bc1654002f04cb000bc110c002f0441000bc1204002f0541000bc10cc002f052f000bc14ac002f0529000bc09fc002f065d000bc09f4002f027b000bc09e4002f0431000bc1164002f043d000bc10b4002f044f000bc1114002f0583000bc000c002f05e5000bc108c002f0425000bc16a4002f0649000bc10a4002f0261000bc097c002f048b000bc12dc002f048d000bc12ec002f0489000bc12fc002f0487000bc1324002f0485000bc120c002f047f000bc17fc002f0047000bc040c002f0085000bc0154002f0077000bc01fc002f044b000bc11dc002f0299000bc11e4002f0015000bc11f4002f045f000bc11ec002f0145000bc005c01e301670078c05cc0051) (ReplayFast.packedGroup 3 0x67806f8019e0092006780a78019e096e006782628019e097600678264812fa007b053f001ec14f4007b0453001ec0bac007b03810176400de07f200378296800de0bba00378231800de08ce003782f7800de0ade0037823a800de08e200378235800de087e0037801f800de00660037821e800de088600378295800de089a0037801b800f60016003d801e8019e088e006781288019e001e006780f2817c2007b0453001ec10fc007b0037001ec10f4007b066f001ec197c007b053f001ec14f4007b052b001ec14a4007b0055001ec0d7c007b02ef001ec096c007b038d001ec0c0c007b0457001ec010c007b060b001ec00f400cf020b0033c0264059d000b80088002e01a2000a802ac14fc00ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4582318011608ce004582f7801160ade0045823a8011608e20045822d801160b7a004582ca8011609960045829c801160a56004582c98011608d6004582868011604ea004581fc801160bea004580228019e084a006782c18019e08620067801b8019e0486006781268019e088e006780078019e03ca0067801e8019e0292006780688019e0ba2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4582968011608920045800a801160af20045821e80116020e0045822a80116002e0045807e8011607d600458337801160cbe0045832580116096600458319801160bba) (ReplayFast.packedGroup 0 0x45821f8011601ca0045803480116006600458222801160886))))))
def a10 : List (Nat × Nat) := [(0,0x83035416c0a8053822010c04f00f8038010007), (5,0x10a045013c09a02a00d004401c00b), (10,0xee072035411c02e), (11,0xee07203540e002e), (13,0xd986942800d506000a404001f), (20,0x3541620af05601c4052007), (27,0x2220f106a83281740b005782ac13c09004501c409e00e), (30,0x1e20d506502300e204c), (34,0x11107703901aa0b0054027811402e), (35,0x2000e806a8104072029), (42,0x1e20d506502b411804c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4182a380106046e0041811c8010609860041825e8010602aa06188003c110c000f052d0003c1124000f00150003c15e4000f043d0003c006c000f043f0003c0034000f01070003c1154000f00170003c03f4000f03eb0003c19bc000f06330003c17bc000f056f0003c11d4000f05dd0003c118c000f05410003c10cc000f002b0003c0f9c000f00410003c10c4000f04390003c160c000f05e50003c1094000f04290003c001c009304d10024c14140093059d0024c000c009304450024c0184009305fd0024c08e40093054702f54001e0082000782188001e0b060007800a8001e07d6000782218001e0a5a000782248001e0af20007821e8001e00360007821f8001e001a000780838001e08aa0007800b8001e01fa000783198001e005a000782ee8001e08c6000782338001e0bde000782b78001e08ea000782388001e08d60007800380126001e004983168111a008304430020c14b4008304490020c0054008305790020c10f40083001b0020c10fc0083000d0020c0fac008301070020c1154008300170020c03f4008304410020c1204008305c50020c12a4008304a50020c12840083049d0020c15cc008304990020c1254008304910020c14bc008300410024c122c0093048d0024c1224009304870024c1214009304830024c11fc009306770024c18cc0093002d0024c0fa40093066f0024c14e40093003d0024c148c009305f50024c164c009300070024c143400930285013a4010607d600418221801060a5a00418224801060af20041821e8010600360041821f80106001a004180838010608aa0041807e801060c660041801680106005600418337801060bba004182318010608ce004182f7801060ade0041823a8010608e20041829c801060b5200418303801060b060041821a8010608620041821680106050e00418020801260b2600498235801260a1a00498022801260bea02748020c16a4008306070020c10d40083042d0020c1124008305830020c10c4008302870020c0f9c0083066f0020c17bc0083056f0020c11d40083052d0020c1774008304630020c1344008305050020c1674008305a50020c000c008300050020c1114008304510020c08840083034302f5400360b8a000d825480036094a000d825080036093a000d82b9800360932000d824a800360922000d8296800360bba000d82318003608ce000d82368003608e6000d82b6800360886000d8220800360902000d82a0800360866000d8297800360a56000d8294800360082000d82e1800360856000d823f800360bca000d8241800360c0e000d8242800360916000d824380036091a04888003c1124000f00150003c006c000f00010003c1114000f043f0003c110c000f052d0003c15e4000f043d0003c041c000f04550003c005c000f00fd0003c0fac000f06330003c1774000f04630003c119c000f05ef0003c15bc000f04750003c11c4000f05c50003c12a4000f04a50003c1284000f049d0003c15cc000f04990003c1254000f04910003c11b4000f04730003c15b4000f04410003c1204000f052f0003c14ac000f05290003c11ac000f00490003c10c4000f05830003c16a4000f048b0003c1234000f04890003c121c000f04850003c120c000f047f0003c170c000f002b0003c00b4000f00070006c0034009b04770026c11ec009b047d023c40126002a004981f580126088600498296801260892004982bc80126087a004980838012608aa0049800b8012601fa0049830e80126003600498000801260bba004982318012608ce004982f7801260ade0049823a8012608e200498235801260b26004982878012600620049828680126088a0049821f801260cde00498319801260a7e0049829d801260a720049813f8012604ea004982fa80126048e004982d78012600860049802280126005e004980048012605b204508022c0fa4008b0011001e4010e087a004383198010e0a7a0043829d8010e0712004381978010e070a004382288010e0012004380158010e07e60043802180116064604568018c11140063043d0018c18cc0063053f0018c14ec006304470018c07240063000f0018c10940063002f0018c160c006300090018c10c4006304510018c0b64006302e1016d4006e0886001b82968006e03d2001b80f68164a000300b50000c1114000300170000c110c0003052d0000c1124000300150000c15e40003043d0000c012c000306330000c10fc00030001000dc006c006301c90018c1094006305830018c10c40063038f0018c0e2c006302870018c113c0063063b0018c01040063004700554006e0a82001b82198006e04fe001b813d8006e0862001b82168006e089e001b82c18006e0bca001b80208006a0003043f0000c06d4000300310000c1124000300150000c1874000304450000c110c0003052d0000c15e40003043d0000c041c000304550000c005c000300fd0000c0fac0003066f0000c17bc0003056f0000c11d4000305dd0000c118c000300450000c1344000305050000c148c000305170000c14840003059d0000c1694000300030000c0fd4000300010024c089c009305af0024c13c4009300490026c0fec009b004d002fc104c00bf0349002fc099c00bf005f003fc17cc00ff045f003fc051408a5005f820d8017e0096005f832f8017e075a005f815c8017e08c2005f831d8017e02b201b08026c0fec009b01730026c017c009b004b0026c192c009b04b30026c18cc009b045b0026c16f4009b05950026c132c009b04c70026c110c009b00670026c12f4009b04c30026c12ec009b04b70026c04c4009b01670026c175c009b02410026c013404d1004980b98012600be00498222801260c9600498259801260c660049822d801260b7a004982ca8012609960049826380126088e004980e480126084a004982c18012608620049801e8012602920049803380126097a004982618012609760049825b801260262004980248175a00cf004b0033c18cc00cf012d0033c055402e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x410024c160c009304310024c0a14009302750024c08840093021d0024c16bc0093044b0024c13c4009300350024c00ec0093063b0024c027c009300a50024c1134009304610024c0ecc009303d70024c0d24009303cf0024c0dec009304170024c16cc009304190024c0a9407490041822480106002a0041800d80106000e004180008010601ca00418221801060a5a004182bc80106087a0041821f80106001a004180838010608aa0041800b8010601fa004181f5801060cde0041832f801060c9600418259801060c660041822d801060b7a004182ca80106099600418263801060a820041821980106084a0041821b801060c92004182d08010608520041825b8010600c2004182fe801060976) (ReplayFast.packedGroup 2 0x8304490020c00540083001b0020c001c008300010020c00fc008304430020c14b4008305790020c10f40083043f0020c0034008300170020c0fac0083066f0020c197c008305ef0020c15bc008304750020c1774008304630020c15040083053b0020c14dc008304d10020c148c008305210020c16740083))))
def a11 : List (Nat × Nat) := [(0,0x4441dc0e406a82a013c02e), (3,0x11007703901aa02e), (6,0x6a808403e011), (13,0x6a82bc13e08f), (24,0x2200d506302b0150090044014001c00b), (32,0xee072035411602e), (33,0x4401e20e9073835412007102800a403e00e), (34,0x3c41aa0ca038804401a00b), (51,0xb803540e206c033814009e029)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62d000bc111c002f045b000bc16f4002f0595000bc132c002f064b000bc12cc002f0649000bc12dc002f04bb000bc12fc002f04c9000bc195c002f0455000bc1164002f064d000bc1054002f03eb000bc007c002f0025000bc10f4002f043f000bc0a0c002f0015000bc003c002f040d000bc03cc002f00f9000bc114c002f0457000bc080c0b11000f822a8003e08b2000f80258003e0cbe000f83198003e001e001780b58005e030605a6800ac14fc002b053d000ac104c002b0143000ac0524002b04c5000ac114c002b0565000ac077405d5000f82188003e0b06000f83168003e088e000f822d8003e0b7a000f82ca8003e0996000f83258003e0966000f83248003e096e000f825d8003e097e000f82648003e098e000f82618003e0a82000f82198003e0872000f82f28003e08b2000f80258003e0c66000f829f8003e0a7a000f82038003e001e001580dd8005602d600158209800560292001582298005603ba02ea8007c0a0c001f043f0007c1414001f04290007c1184001f04550007c012c001f066f0007c197c001f04430007c14dc001f052f0007c14a4001f000f000ac151c002b024f000ac12f4002b058d000ac0874002b044b000ac1664002b05ad000ac0654002b01f9000ac16fc002b063102274003e080e000f81418003e087e000f82308003e08aa000f80258003e0cde000f832f8003e0886000f829f8003e0a7a000f829c8003e0a6e000f82d78003e098a000f81108003e019e000f82818003e0b1a000f82298003e0362000f828d8003e0a4a000f81768003e00de000f81828003e089e000f818d8003e040201fc8003c110c000f05e70003c10c4000f05830003c18b4000f04470003c116c000f05bd0003c1654000f04cb0003c192c000f04b30003c1924000f04b70003c12ec000f04bf0003c1324000f064d0003c1184000f06570003c1154000f04590003c1054000f004b0003c19bc000f065f0003c18d4000f048f0003c124c000f04970003c15c4000f049b0003c127c000f04a30003c129c000f06330003c14b4000f05dd0003c118c000f05ef0003c15bc000f04750003c11bc000f04690003c161c000f04b50003c14e4000f05370003c1334000f04650003c087c000f00070007c003c002b03eb000ac0074002b04db000ac1374002b058d000ac10f4002b0567000ac0744002b05af000ac1314002b0555000ac1534002b0143000ac17e4002b061b000ac05ac002b0183000ac0624002b00e3000ac04f4002b00bd000ac06a4002b04ab000ac12bc002b04b102564003e0886000f83268003e0bce000f82188003e08b2000f832b8003e08aa000f80038003e0a5a000f82ee8003e08c6000f82f78003e0ade000f823a8003e08de000f82348003e099a000f82328003e043e000f82c18003e0c5a000f82238003e08b6000f82de8003e0b2a000f82658003e0c96000f82598003e0c92000f825b8003e0976000f825f8003e0992000f820a8003e0096000f83378003e0cbe000f83198003e001e0015821e800560af2001580e8800560b1a001582b3800560b5e00158262800560a9a001580a18005601aa0015830d8005602d6001580c18037a001f052d0007c1774001f04630007c17bc001f056f0007c11d4001f046f0007c11a4001f04cd0007c1194001f04d10007c111c001f04430007c1104001f04810007c1714001f04a90007c1294001f04a10007c1274001f05730007c1264001f04950007c1244001f052f0007c10c4001f05830007c16a4001f048b0007c1234001f04890007c121c001f04850007c120c001f047f0007c1154001f04590007c1054001f004b0007c19bc001f065f0007c18cc001f04670007c11b4001f04730007c15b4001f052b0007c14a4001f03ed0007c03f4001f000f000ac0794002b0015000bc00b4002f05c3000bc10fc002f01ed000bc1634002f0567000bc1314002f0143000bc0354002f016b000bc060c01bd0015822a8005608b200158025800560cbe00158319800560a7e0015829e8005601ca001580b98005601be001580b580056080e00158068800560826001581758114a000f05830003c18b4000f04470003c110c000f04410003c1204000f05c50003c12a4000f04a50003c1284000f049d0003c15cc000f04990003c1254000f04910003c14bc000f05a90003c122c000f048d0003c1224000f04870003c1214000f04830003c11fc000f04250003c18cc000f02810003c08dc000f02390003c0a0c000f044f0003c186c000f043d0003c17fc000f001d0003c003c000f011f0003c02d400590001822480006009600018337800060c6600018296800060bba000182318000608ce000182f7800060ade0001823a8000608e2000182a080006086600018221800060a720001829580006002a000181f5800060af20001808380006087a0001822a80006002e0001807e8000600360001821f80006001a0001800380006016a00018000800ce008200338235800ce0b1e00338019800e6086200398030800e60872003982c1800e60bca00398212800e60852003982fe800e604da00398140800e6089e0039831d800e60c160039808f800e6015a00398226800e607660039820080ac2006700150019c110c0067052d0019c0104006705930019c1434006705070019c143c006705dd0019c118c006704670019c17bc0067056f0019c11d4006704710019c11ac006704490019c006c006700070019c0004006703f70019c0394006700690019c00cc0073043f001cc15e40073043d001cc041c00730455001cc005c007300fd001cc0fac0073066f001cc197c00730633001cc116c00730441001cc14e40073052b001cc137c00730285001cc09d4007303f9001cc17d400730037001cc011400730243001cc0934007301e5001cc111c007305af001cc00f400730149001cc13bc00730331001cc17e4007300d1001cc002c007305d1001cc08fc007305df001cc0384007300390024c013c0093014f0024c02f4009304eb0024c049409c5) (ReplayFast.packedGroup 3 0x4310007c160c001f062d0007c111c001f045b0007c16f4001f05950007c132c001f064b0007c12cc001f06490007c12dc001f04bb0007c12fc001f04c90007c131c001f04c30007c195c001f04550007c1164001f064d0007c1054001f004b0007c197c001f06330007c10f4001f05790007c0a0c001f00150007c0094001f016b0007c003c006701830019c1754006700dd0019c1144006704030019c0324006701d50019c17e409790025821e80096081a002580798009601ee002582298009608a2002580ee8009603aa01f2800bc14b4002f05dd000bc118c002f05ef000bc15bc002f0475000bc001c002f059d000bc119c002f0471000bc11ac002f0443000bc179c002f0431000bc160c002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b000ac197c002b0633000ac14fc002b053b000ac14dc002b0451000ac0054004b00dd0012c060c004b01690012c1044004b02d90012c15540a6100158201800560192001582fc812f2001f00170007c14b4001f05dd0007c118c001f05ef0007c15bc001f04750007c001c001f059d0007c119c001f04710007c11ac001f04430007c179c001f) (ReplayFast.packedGroup 0 0xac1154002b0459000ac1054002b))))
def a12 : List (Nat × Nat) := [(0,0x7703901aa02e), (3,0x1de0e406a82bc15200b), (7,0x1de0e406a82bc152010), (10,0x13303c01de0d506702a4110086028012001c007), (11,0x1de0e406a82bc15200f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3eb000fc0074003f043d000fc09f4003f001f0010c151c004305570010c13140043002502c64007e0886001f832b8007e08aa001f82f38007e0c9a001f82308007e08b6001f82de8007e0b2a001f82658007e098e001f83258007e0966001f82188007e0b06001f83248007e096e001f825d8007e0986001f825f8007e0992001f80038007e002a001f800f8008600420033821f800ce0a5a003382ee800ce08c6003382f7800ce0ade0033823a800ce08de00338234800ce099a00338232800ce09ba00338212800ce03920033800e800ce087a0033813e800ce07d600338222800ce08b20033820a800ce009600338337800ce0cbe00338319800ce0a7e0033829d800ce0a720033829b800ce0b5e0033825e800ce0ace00338096800ce0b1a003380b4800ce0a120033828a800ce044a00338288800ce0306003380dd800ce089600338071800ce032a0033805f800ce0b7e00338228800ce089e0033816d800ce040200338185800ce063601fa800fc110c003f05e7000fc10c4003f0583000fc1094003f0007000fc0724003f0657000fc1154003f064d000fc1184003f045b000fc16f4003f0595000fc132c003f04c7000fc192c003f04b3000fc1924003f04b7000fc12ec003f04c3000fc12fc003f04c9000fc0054003f001d000fc10f4003f027d000fc0fac003f0445000fc1164003f0415000fc012c003f066f000fc197c003f0635000fc123c003f0493000fc125c003f0571000fc126c003f049f000fc128c003f04a7000fc18cc003f052d000fc1774003f0463000fc119c003f05ef000fc15bc003f0475000fc11c4003f0587000fc12d4003f0539000fc14dc003f046b000fc1674003f0245000fc076c003f04d5000fc135c003f058d000fc155c003f05af000fc12f4003f0565000fc157c003f012d000fc17cc003f0169000fc114c003f0183000fc061c003f00e3000fc049c003f00cd000fc064c003f04af000fc12ac003f04b10256400760bde001d82b78007608ea001d8296800760bba001d823180076003a001f800f81672004b04310012c160c004b04250012c1154004b04590012c012c004b06330012c14b4004b05dd0012c118c004b04670012c17bc004b056f0012c11d4004b04710012c14e4004b03f90012c0914004b05f50012c095c004b02430012c0964004b046b0012c17cc004b044d0012c0354004b04530012c06ac004b06590012c0504004b0189009e400560862001582c180056084a001580e480056088a0015822a8005608b20015820a80056009600158337800560cbe00158319800560a5a001582ee8005608c600158233800560bde001582b78005608ea001582388005608860015829c80056001e0015825e800560a8e001582aa800560a9a001582ab80056098a0015800a80096087a002582bc8009604fa002582c680096048a002582fa8009604ae0025812c8009608d6002582f98009601aa002582298009601be002580c181962002b0445000ac1154002b0459000ac012c002b065f000ac18cc002b052d000ac14a4002b03ed000ac0054004b04cf0012c000c004b01d70012c005c004b01370012c0304004b01690012c060c01b90017829f8005e0a760017816c81142002b03ed000ac10c4002b0583000ac108c002b0455000ac1164002b004b000ac197c002b0633000ac14b4002b05dd000ac118c002b05ef000ac15bc002b0475000ac11bc002b0469000ac14fc002b053d000ac14e4002b0465000ac1674002b0505000ac0354002b00df000ac14d4002b00e5000ac060c002b0169000ac05ac002b0659000ac015c002b0413000ac114c002b002f000ac0fa405d5000f822a8003e08b2000f80258003e0cbe000f831a8003e091e000f82498003e092e000f82b88003e0936000f824f8003e0946000f82538003e0c66000f82f78003e0ade000f823a8003e08b6000f82de8003e0b2a000f82658003e0b0e000f825a8003e0a5a000f82ee8003e08c6000f829c8003e0a6e000f80968003e02d2000f80c18003e01be000f806e8003e0192000f80628003e0b3a000f82558003e01a6000f82568003e096204ae8003c116c000f05bd0003c1654000f04cb0003c131c000f064b0003c12cc000f04430003c179c000f04310003c160c000f06490003c12dc000f04bb0003c130c000f04250003c195c000f04550003c1164000f04150003c197c000f06330003c14b4000f05dd0003c118c000f04670003c17bc000f056f0003c11d4000f04710003c18b4000f04470003c001c001f046b0007c1674001f05050007c005c001f000f000ac0fb4002b00fd000ac0094002b00150019c0f9c006702370019c00cc0073001b001cc10fc0073000d001cc01840073002b001cc151c007300e5001cc12f4007300c9006e400ce0886003382f3800ce0862003382c1800ce084a0033832b800ce08b6003382de800ce0b2a00338265800ce098e00338325800ce096600338324800ce096e0033825d800ce098600338296800ce0bba00338231800ce0bde003382b7800ce08ea00338003800ce0b3a00338233800ce08e200338235800ce0a0a0033800b800ce08b20033822a800ce001e0033807e800ce082a00338316800ce088e00338012800ce002a0033811d800ce08a2003380ec800ce046200338220800ce0902003382e2800ce095200338252800ce09420033824e800ce0ae60033824c800ce092a00338248800ce0a5e003382d4800ce091600338246800ce091200338243800ce090a00338241800ce08fe00338337800ce08da00338239800ce0ada0033829f800ce0a7600338295800ce0a52003382c6800ce0ace00338292800ce0b5e00338030800ce0aaa003381f9800ce0b8600338321800ce0bfe003382bd800ce087e0033822b800ce089e003380fe800ce063e02cc8012c1164004b04550012c03f4004b03ed0012c10c4004b05830012c108c004b004b0012c197c004b06330012c0014004b00c10012c0374004b00e50012c060c004b002f0012c018c02d5) (ReplayFast.packedGroup 3 0x4550003c10c4000f042f0003c036c000f00fd021e400060892000183378000608860001829f800060a7a00018296800060002000782f38001e0cae000782188001e08b20007822a8001e0b06000782128001e000e001580e480056002a001f82068007e01e6001f807e8007e08a6001f821e8007e03c2001f81768007e0af2001f813e8007e0c42001f82b28007e04b2001f82d78007e0aae058c800ac110c002b05e7000ac10c4002b0583000ac1094002b0007000ac0724002b045b000ac16f4002b0595000ac132c002b064b000ac12cc002b0649000ac12dc002b04bb000ac12fc002b04c9000ac131c002b04c3000ac1934002b0461000ac195c002b0455000ac1054002b066f000ac0054003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x382688000e0a0a000382ce8000e0006002180eb80086003e002180728008601ce002180158008600ba002181f98008607fe0021802380086059a044e800fc1154003f065f000fc116c003f0441000fc137c003f00dd000fc177c003f0403000b400560a7e0015829e800560a72001582298005605de0015817480056080e0015828e814d2000f) (ReplayFast.packedGroup 1 0xe088a0003822a8000e087a0003800e8000e0cde000383198000e0bde000382b78000e08ea000382968000e0bba000382318000e0a52))))
def a13 : List (Nat × Nat) := [(0,0x3901aa02e), (1,0x100074035419c0b0054024011606e028013404c024), (3,0x1f1080035419c051), (7,0x78035419c06e033814005200e), (10,0x1d80ea06a834019c04c), (11,0xe806a8318110048), (14,0x6a813c02200f), (15,0x14e074035419c088037014009a00e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3382c1800ce086200338224800ce0cde00338221800ce0a5a0033813f800ce048600338139800ce04ea003382bc800ce020e00028010c0004004306370010c160c004304310010c10bc004305450010c150c004304490010c012c0043066f0010c192c004304b30010c12e4004306350010c123c004304930010c125c004305710010c126c0043049f0010c128c004304a70010c18cc0043045b0010c16f4004305950010c132c004304430010c14e4004305370010c14b4004304150010c0da4004303750010c0dac004302770010c0dbc004303710010c0dcc004304610010c1154004305490010c001c004300150010c0084006705790019c04ec00670033001cc1114007301c9001cc04dc007300390020c0104009b041b0026c0124009b01450026c0684009b01a30026c15dc009b01710026c1314009b044d0026c12b4009b01870026c1324009b02430026c12ac009b04c10026c1634009b00bd0026c12f4009b03f50093401260a820049829e80126077e045e8020c1184008306370020c160c0083042f0020c15140083004b0020c197c008306330020c15040083053d0020c14e4008301b30020c06ec008301710020c05140083045f0020c0ee4008303bf0020c0acc0b6d0039831b800e60b0600398003800e608aa00398217800e60a8a003982a1800e600960039832f800e60c9600398259800e609720039831a800e6091e00398249800e6092e003982b8800e609360039824f800e6094600398253800e60c66003982f7800e60ade0039823a800e608b6003982de800e60b2a00398265800e60b0e0039825a800e60a5a003982ee800e608c600398220800e60a720039829b800e609be0039820b800e60ca2003980c5800e6031a0039825e800e6095600398260800e6095a00398264800e6096200398262800e6095e00398067800e60282003980d4800e602e2003980c1800e60312003982ef800e60b4e0039809e800e609b6059c8019c0004006706370019c160c006704310019c11240067036b0019c10bc006703750019c150c006703710019c00840067013b0019c110c0067052d0019c15e4006703ed0019c15140067036f0019c0054006703730019c001c006704550019c0da4006704610019c09dc006704150019c012c0067066f0019c192c006704b30019c12e4006706330019c116c006705bd0019c1654006704cb0019c0fdc006706150019c111c006701490019c0094006701330019c05c4006701890019c00cc0073018b001cc063c007304bd001cc112c007304c1001cc0874007304c9001cc163400730617001cc1314007303f9001cc1134007300cf001cc06ac027900338319800ce082a00338025800ce00020033831b800ce0b0600338218800ce0892003381b5800ce085e003381b9800ce000e003382a2800ce06ea003381b7800ce002a0033830a800ce088e003380a4800ce0a86003381b8800ce00420033809d800ce06d200338012800ce0266003380b8800ce0376003380c1800ce07ee00338221800ce0a5a003382bc800ce07da003382a4800ce08aa00338230800ce04ee00338337800ce0cbe003382ee800ce08c6003382f7800ce0ade0033823a800ce08de00338234800ce0a6e00338294800ce0366003380d7800ce011e00338226800ce0c2e0033810f800ce043a00338118800ce0b2600338232800ce0896003382cc800ce03e60033830c800ce0a32003382df800ce087e003383188113a004b06370012c160c004b04310012c150c004b05410012c14ec004b05370012c1174004b06510012c16ac004b02a30012c105c0b6100218000800860a8a0021831b800860b0600218217800860862002181ba800860892002181b58008606de0021800a8008606e6002180038008608aa002181b88008604ee0021820a800860cde0021832f800860c660021822d8008608820021829f800860a760021826f80086087a0021800e80086004200258012800ce0b1a0033800d800ce087e00338006800ce003e0033830a800ce088e0033800c800ce005a00338072800ce01ba003382ef800ce0806003382bd81142003f043d000fc006c003f043f000fc0034003f0455000fc0074003f0633000fc14fc003f053b000fc1114003f061d000fc007c006700e50019c00ac006700090019c0b5c08a100258000800960c6e002582c1800960862002582248009606d60025822a80096087a0025800e800960a8a002582178009606ea002581b780096002a002581b980096000e002581b8800960a92002581b48009608c20025820a8009600960025832f800960c6600258296800960bba002582318009608ce002582f7800960ade0025823a8009608e2002582a0800960a7a002581fc80096004a00338222800ce039200338122800ce04aa00338121800ce08d6003382e5800ce089a00338068800ce08be003380d1800ce01be003380a2800ce0306003380dc800ce02e2003380d9800ce082e00748012c1154004b043d0012c0074004b06370012c160c004b04310012c10bc004b06330012c0844004b06150012c111c004b01490012c0064004b05d10012c01a4004b00e90012c00bc004b03e7000f4008600020021831b800860b0600218218800860892002181b58008608aa0021821e80086003a002182a280086085e002181ba8008606de0021800a8008606e6002180038008606e2002182a48008604ee0021820a800860a8600218319800860a5a002182ee8008608c6002182f7800860ade0021823a8008608de00218234800860006002182238008603920021800c80086043e002181188008608ca0021800f800860bd600218072800ba000703f50001c11540007043d0001c0074000706370001c160c000700070001c18cc0007052d0001c1774000704630001c119c000705ef0001c15bc000704750001c11c4000704430001c083c000702130001c1114000700030010c164c0043046b0010c1424004305150010c00440043001f0010c005c004300e50010c0024005d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2582538009608b6002582de800960b2a00258265800960a720025829b8009608c2002582be800960342002580d1800960aee0025826280096089a00258256800960992002582558009609820025825e800960066002582238009603920025810880096050a002580128010607360041809480106081a004180108010600020041831b801060b060041821880106085e0041822480106009600418337801060c66004180b88010602f2004180c180106030e0041801c8010605fa0041808380106087a00418139801060032004181fc8174200730021001cc000400730543001cc19bc0073065f001cc1154007300c5001cc037400730127001cc0fac007303f502e0400ce004200338000800ce0c6e) (ReplayFast.packedGroup 2 0x2582a080096000200258276800960a7e00258194800960836002580248009600420025831b800960b060025821880096085e002582a2800960a8600258224800960c96002582598009609720025831a80096091e0025824980096092e002582b88009609360025824f800960946))))
def a14 : List (Nat × Nat) := [(1,0x8003a01ca0d506702c015a0a705282400dc04d), (15,0x3a01aa0d006702bc15009004781b80a004d), (16,0x3bc1aa02e), (18,0x2000fe07603a01aa07b03b01b009a02e), (25,0x10007403541760ad05281b809a02e), (28,0xb305381aa0ce05801d80dc068033815c0a002e), (36,0x10007d03b01aa07c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f8224800be0096002f8337800be0a82002f8219800be0a5e002f8296800be0a56002f80ba800be033e002f80cd800be033a002f81ff800be0102002f803e800be035a002f8215800be089e002f8169800be0916002f82f2800be059a002f8213800be0852002f82c2800be07e6002f814c800be089a002f815e800be0b4a002f832e800be0116002f8044800be0bc6002f8267800be07d6002f8306810fa005704510015c1174005706370015c160c0057042f0015c1514005705430015c012c0057064b0015c12cc005704b90015c18d40057048f0015c124c005704970015c15c40057049b0015c127c005704a30015c129c005706330015c116c005705bd0015c1654005704cb0015c14e4005705370015c15f4005701a10015c15dc005701710015c1314005704ad0015c05fc005701870015c067c005704c90015c12ac005704c10015c0434005704bd0015c066c005700c30015c049c00570053006540096083600258010800960002002582a2800960c6a002582478009609260025824b800960ae20025824d80096093e0025825180096094e0025822d800960b7a002582ca8009609960025829c800960a6e0025820b800960022002582bb80096031a00258256812aa000b041b0002c0124000b00210002c0004000b05450002c18d4000b048f0002c124c000b04970002c15c4000b049b0002c127c000b04a30002c129c000b045b0002c16f4000b05950002c132c000b05390002c14dc000b00050012c105c004b06510012c0044004b05770012c0634004b04ad0255400460cde001181e781182000b00010002c18dc000b05830002c10c4000b00210002c1504000b04ed0002c14fc000b03290002c00cc000b039b0002c1034000b041b0002c0124000b042f0002c1514000b05430002c19bc000b064b0002c12cc000b04b90002c18cc000b05ef0002c15bc000b04750002c116c000b05bd0002c1654000b04cb0002c14b4000b05dd0002c118c000b00250002c107c000b03cd0002c00bc000b05010002c1314000b04c90002c1304000b04bd0002c0554000b04550002c0bf4000b02f70002c0c5c000b00410002c10f4000b04510002c10fc000b011d0002c18f4000b000d0002c00ac000b002d0002c00140023001102ce400ce00020033831b800ce0b0600338218800ce089200338142800ce04fe01c88017c19bc005f00210017c106c005f00250017c107c005f03cd0017c1504005f00010017c13b4005f053f0017c0ca4005f00490017c18dc005f05830017c10c4005f042f0017c1124005f053b0017c0e6c005f004f0017c00bc006702f70019c041c006704510019c1704006701370019c04cc006704450019c11740067022f02d5400be081a002f8337800be0042002f820d800be083e002f81e6800be0002002f831b800be0b06002f8218800be085e002f831a800be091e002f8249800be092e002f82b8800be0936002f824f800be0946002f8253800be08b6002f82de800be0b2a002f8265800be0b0e002f825a800be0a82002f829d800be0a72002f829b800be08aa002f8019800be095e002f8258800be095a002f8255800be005e005780918015e00ba005781f58015e003a005782e08015e087a005781868015e08a20057809b8015e0266005782228015e08ba00578117816aa006704550019c0004006706370019c160c006704310019c10bc006705450019c150c0067065f0019c192c006704b30019c12e40067045b0019c16f4006705950019c132c006704e70019c0694006701a70019c13140067044d0019c132400670033002bc130400af0447002bc072400af04bd002bc04ac00af04f5002bc184c00af00e3002bc10f400af00ed002bc00640bb1002f822a800be081a002f8204800be0002002f831b800be0b06002f8218800be0c66002f82f7800be0ade002f823a800be0a5a002f82ee800be08c6002f802b800be087a002f800e800be00ba002f8072800be01da002f802f800be005e006182ce8018600220061806b80186005a0061808a80186001a0061822b80186062a043e8017c1154005f043d0017c0074005f00210017c0004005f05430017c1124005f066f0017c18cc005f052d0017c133c005f05a50017c000c005f04470017c0724005f00190017c08c4005f05eb00174017e08aa005f80108017e0002005f831b8017e0b06005f82178017e0a8a005f82a18017e0892005f83378017e0c96005f82598017e0972005f82968017e0bba005f82318017e08ce005f82f78017e0ade005f823a8017e08e2005f822d8017e0b7a005f82ca8017e0996005f829b8017e019e005f80688017e098a005f82358017e0b3a005f82648017e0a0a005f80638017e0982005f82988017e0b4a005f825e8017e0006005f80958017e0392005f81188005a00bb0455002ec197c00bb05ef002ec15bc00bb0475002ec14b400bb05dd002ec118c00bb00df002ec037400bb00d1002ec031c0b39005782068015e00960057832f8015e061e005781868015e08ae005782288015e022a005780848046a009f040d0027c0004009f06370027c160c009f04310027c10bc009f05450027c150c009f004b0027c197c009f064b0027c12cc009f04b90027c18d4009f048f0027c124c009f04970027c15c4009f049b0027c127c009f04a30027c129c009f06330027c116c009f05bd0027c1654009f04cb0027c161c009f04b50027c14e4009f05370027c05c4009f01810027c060c009f01850027c061c009f00410027c1154009f004d0027c12bc009f04b10027c12b4009f04ab0027c00e4009f04bd0027c1304009f04c90027c1314009f00cf0027c038c009f00df0027c02f4009f001d0027c1144009f030d021e4013608aa004d832f801360bde004d82b78013608ea004d8296801360bba004d82318013609ce004d82ec801360b4e004d806f8013609b2059c8020c10340083004b0020c197c008302fd0020c0bec008303170020c10f4008304570020c10fc008301150020c00340231) (ReplayFast.packedGroup 3 0x2b8228800ae088a002b807f800ae004a002b80158013e08c2004f80088013e079a004f82d98013e0082004f80b88013e0302004f80c18013e005e004f80878013e021a004f822b8013e0956004f81898013e095a004f80268013e096204ae8020c0084008300010020c18dc008305830020c10bc008305450020c150c008304490020c19bc0083064b0020c12cc008304b90020c116c008305bd0020c1654008304cb0020c14e4008305370020c1404008304c50020c1324008304c10020c12f4008301550020c13dc008304550020c041c008305c10020c09cc008302250020c18a4008305330178400be0002002f82a1800be08ba002f8012800be0a6e002f82d9800be07fa002f820e800be0042))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x582a2800160a8600058025800160cde0005831a80016091e0005824980016092e000582b88001609360005824f80016094600058253800160c660005822d800160b7a000582ca800160996000582c380016096a00058221800160a720005829b80016009200058002800ae0822002b819c800ae0712002b80b2800ae0716002b819e800ae08ba) (ReplayFast.packedGroup 0 0x58204800160836000580108001600020005831b800160b060005821880016085e))))
def a15 : List (Nat × Nat) := [(2,0x4001d80d503d81b009a02e), (8,0x2000fa07b03b81aa07e), (18,0x4001aa07d03d81e40ee02e), (23,0xb884001f00f706a82c00fa07b034016005c029), (25,0x6a82c414a02e), (32,0xd506803301900b705801ec0de02e), (38,0x29c14c06a83380f606e036016c0a004d), (46,0xa7035419c06e02b814009a00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50013c0d54004f045f0013c00ac004f045d0013c0094004d002b8002800ae0072002b8000800ae0c6e002b82c1800ae0862002b81ac800ae088e002b8217800ae0706002b82a5800ae06f6002b81c0800ae0812002b820d800ae0042002b8224800ae0cde002b82f7800ae0ade002b823a800ae0a5a002b82ee800ae08c6002b8221800ae0a82002b829d800ae0a56002b820c800ae074a002b8328800ae07fe002b814e800ae0056002f80178010608a2004180208013e099e004f82828013e0b3a004f80098013e03c6004f80048013e04e2004f82bc8013e020e004f82838013e003e004d81fb808fa001300010004c18dc001305830004c10bc001304490004c012c001306330004c0fd40013050d0004c087c001305090004c1114001301370004c05c4001301770004c0164001300090026c07cc0879004182258010600020041831b801060b06004182188010606b2004182238010606aa0041822f80106085e004181c1801060042004182a180106089200418337801060a820041821980106088600418297801060a5a00418295801060b26004182d28010607ea0041811580106054a0041821680106089e004182f280106012600418214801060b920041815d801060b5a004182f48010604960041828f80ac2005f00010017c18dc005f05830017c10bc005f04310017c0e0c005f037b0017c0e04005f00210017c150c005f04490017c19bc005f04430017c14fc005f053b0017c14b4005f04050017c0b74005f02d70017c142c005f05a50017c0fd4005f02330115400ae0002002b831b800ae0b06002b8217800ae0862002b81c1800ae06f6002b81c0800ae0042002b82a2800ae0a86002b8224800ae0cde002b8325800ae0966002b825c800ae08b6002b82de800ae0b2a002b8265800ae0886002b829f800ae0a76002b829c800ae0a6e002b8280800ae098a002b8264800ae0982002b825e800ae02aa002b827c800ae09ee002b822a800ae020e002b82e0800ae04e6002b8314800ae05e2002b828a800ae0a66002b8115800ae080a002b811980b5a004f00050013c00e4004f00010013c18dc004f05830013c10c4004f03590013c111c004f03550013c117c004f042f0013c0e0c004f037b0013c0e04004f04090013c106c004f00210013c1514004f05430013c1124004f004b0013c19bc004f065f0013c192c004f04b30013c12e4004f06330013c116c004f05bd0013c1654004f04cb0013c110c004f053f0013c14ec004f05370013c14b4004f05290013c1174004f002f0013c00ac004f057d0013c1184004f00110013c0f34004f05b30013c0104004f04050013c0b74004f02d70013c100c004f03e70013c142c004f05930013c1694004f05310013c0874004f02990013c041c004f03130013c0c5c004f04450013c075c004f04290013c09cc004f04570013c10fc004f03ed0013c009c009b04350026c092c009b01150026c174c009b042b0026c1134009b03f30026c0204009b00930026c0264009b01190026c0484016500398000800e60c6e003982c1800e60862003981aa800e608be00398217800e60706003981bd800e6070200398010800e6089200398337800e608860039829f800e60a7a0039829d800e60a5a00398080800e602060039807f800e6000e0039822b800e6087a00398228800e6020e00398193800e60b0200398139800e60626003982c9800e6049600398230800e60346044c8017c1174005f00010017c18dc005f05830017c10c4005f03550017c117c005f042f0017c0e0c005f037b0017c0e04005f041b0017c0084005f05450017c150c005f04490017c19bc005f064b0017c12cc005f04b90017c116c005f05bd0017c1654005f04cb0017c14fc005f053b0017c14dc005f052d0017c04d4005f01290017c04cc005f04450017c12f4005f04510017c1304005f02dd0017c0b5c005f04c90017c142c005f04c50017c1694005f01a10017c0874005f05b30008400ae0002002b831b800ae0b06002b8218800ae000a002b81aa800ae08be002b8217800ae0706002b81c0800ae0812002b820d800ae0042002b82a2800ae0a86002b8224800ae0096002b8337800ae0c96002b8259800ae0972002b831a800ae091e002b8249800ae092e002b82b8800ae0936002b824f800ae0946002b8253800ae0c66002b822d800ae0b7a002b82ca800ae0996002b829c800ae0a6e002b80b8800ae0306002b80c3800ae0056002f8008800be0342002f82bb800be098a002f8256800be0992002f8255800be0982002f825e800be0072002f8205800be020e002f82e0800be04e6002f81fa800be0c52002f8093800be080602f08015c18cc0057004b0015c0004005706370015c160c0057042f0015c05c4005701770015c10c4005700050015c0e0c0057037b0015c0e04005700210015c150c005704490015c19bc0057053f0015c14ec005705370015c14b4005705b50015c16cc0057002b0017c1144005f02dd0017c0b5c005f03e70017c142c005f05a50017c0fd4005f02990017c0874005f04290017c1114005f04350017c0164005f00470215400ae0cde002b8010800ae0836002b820f800ae079a002b8319800ae0096002b8000800ae0c6e002b82c1800ae085e002b80b8800ae030a002b822e800ae0862002b8002800ae06aa002b822f800ae0cbe002b8015800be0626002f822b800be022a002f80878046a005706330015c012c005700010015c18dc005705830015c10bc005701710015c060c005701810015c1174005704310015c0014005703550015c117c005703830015c0084005704490015c19bc0057065f0015c18d40057048f0015c124c005704970015c15c40057049b0015c127c005704a30015c129c0057045b0015c16f4005705950015c132c005705870015c12d4005704410015c14e4005705370015c137c005704550015c177c0057004d0015c0fac005704af0015c1704005704b10015c0874005704ad0015c1114005704ab0015c0434005d) (ReplayFast.packedGroup 3 0x2b80d1800ae011a002b8215800ae0022002b803b800ae016e002b804b800ae082e002b82d9800ae0166002b819c800ae0172002b8194800ae002e002b8109800ae026e005a8013c10f4004f00010013c18dc004f05830013c10c4004f04490013c09fc004f00210013c10bc004f066f0013c18cc004f05ef0013c15bc004f04750013c14b4004f05dd0013c118c004f05390013c1694004f065d0013c09d4004f04cf0013c1414004f03eb0013c041c004f001b0013c090c004f05f50013c1674004f04550013c10fc004f00370013c0114004f000d001640016083600058000800160c6e000582c180016085e000580028009e0826002780a280122000b00010002c18dc000b05830002c10c4000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b8224800ae0cde002b8010800ae04e6002b8225800ae0836002b8000800ae0c6e002b82c1800ae0862002b8002800ae08a6002b81ab800ae0092002b8217800ae0a86002b8276800ae0096002b8319800ae0a82002b829f800ae0a72002b829b800ae0a56002b8313800ae0c22002b8121800ae087a002b8214800ae089a002b82c5800ae086a) (ReplayFast.packedGroup 0 0xae088a))))
def a16 : List (Nat × Nat) := [(2,0x10006a81ec09a02e), (4,0x6a83401600a7046021c0dc06c028012407002e), (19,0x1aa0ad05302400a002e), (21,0x2000d506302d81600ad054025811c08a04401ec05c026), (38,0x1d00b00548298148088)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x198231800660bde001982b78006608ea001982378006608d200198232800660886001982c98006604220019801280066088e001980a4800660cbe001983198006607d6001982bc80066020e0019800d800660a2e0019829180066087a0019822a80066087e001982f6800660bfa0019800c800b6006a002d8006800b6005a002f8214800be007e002f8034800be086a002f801d800be00ca002f8215800be014e042c8009c1504002700010009c13b40027053f0009c18dc002705830009c10c40027042f0009c0df4002703850009c0ca4002701c90009c0844002700250009c111c002701490009c10240027038f0009c0084002704490009c19bc002706330009c17bc0027056f0009c11d40027052d0009c1774002704630009c110c002705390009c14ac002704cf0009c14140027021f0009c1674002702710009c09d4002700130017c0fac005f05790017c041c005f001b0017c141c005f050f0017c0fe4005f06290017c078c005f05d10017c10f4005f04550017c10fc005f00170017c17b4005f00690017c003400d5002582a080096000200258276800960a7e0025831b800960b060025821880096085e002581be80096070a0025819480096071e002581c6800960042002582a2800960892002583378009608860025829e800960a5a0025822980096002a002580158009605d200258083800960b26002582e08009604e60025810f8009604ae01c88002c0004000b06370002c160c000b04310002c10bc000b04490002c0014004b04530012c0d5c004b00250017c0e44005f027f0017c03bc01390025800280096004200258000800960c6e002582c18009608620025821780096089200258337800960a5a002582ee8009608c600258233800960bde002582b78009608ea002582388009608860025829c800960a5600258015800960b260025823580096004a002f8138800be04ea002f82bc800be020e002f821e800be000e002f82fa800be004e002f801e800be008a01e48015c0004005706370015c160c005704310015c114c005703570015c0084005704490015c19bc0057002b0017c09cc005f05170017c148c0be5002b8218800ae085e002b8293800ae0a36003c8012c0fd4004b041b0012c0004004b06370012c160c004b04310012c0014004b04530012c0d5c004b00490012c0084004b042f0012c1514004b05430012c1124004b004b0012c192c004b04b30012c12e4004b06350012c123c004b04930012c125c004b05710012c126c004b049f0012c128c004b04a70012c116c004b05bd0012c1654004b04cb0012c110c004b05390012c14dc004b05050012c0894004b050d0012c1454004b05090012c1444004b021f0012c112c004b04450012c00ac004b01c90012c1524004b04110012c0ce4004b01650012c1174004b04510012c0094005f007b0017c16cc005f00110017c15f4005f01a10017c15dc005f04c50017c12b4005f04c90017c12ac005f04c10017c15fc0979) (ReplayFast.packedGroup 2 0x2730016c03ac005b024b0016c10d4005b044d0016c10b4005b03dd0016c0f5c005b045f0016c068c08c1001982a080066000200198276800660a7e0019831b800660b060019821880066085e001981be80066070a0019819480066039200198224800660a5a0019801080066071e00198337800660026001982d280066043a00198225800660bba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5830016c10c4005b042f0016c0014005b037d0016c0e14005b03290016c0e3c005b00210016c1124005b066f0016c110c005b052d0016c004c005b05930016c0064005b) (ReplayFast.packedGroup 0 0x16c18dc005b))))
def a17 : List (Nat × Nat) := [(2,0x8003540f602e), (9,0x10106a82b010e02e), (12,0x10106a82b011e02e), (18,0x80835409802e), (21,0xd5058022c09802e), (22,0x7a03941aa0c405601ec0c802e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<843 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<843 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<843 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<843 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<843 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<843 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<843 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<843 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<843 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<843 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<843 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<843 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<843 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<843 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<843 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<843 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<843 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<843 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<843 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<843 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<843 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<843 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<843 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<843 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<843 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<843 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<843 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<843 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<843 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<843 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<843 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<843 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<843 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<843 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<843 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<843 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<843 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<843 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<843 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<843 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<843 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<843 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<843 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<843 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<843 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<843 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<843 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<843 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<843 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<843 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<843 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<843 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 30, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<843 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3358) : outRef i%2≠0 → outRef i/2<843 ∧ newAt (outRef i/2)=i := by
  by_cases he0_26 : i<1664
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
    · by_cases he13_19 : i<1216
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
        · by_cases he16_17 : i<1088
          · have h := routePg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases he17_18 : i<1152
            · have h := routePg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := routePg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
      · by_cases he19_22 : i<1408
        · by_cases he19_20 : i<1280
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
            · have h := routePg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
  · by_cases he26_39 : i<2496
    · by_cases he26_32 : i<2048
      · by_cases he26_29 : i<1856
        · by_cases he26_27 : i<1728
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
      · by_cases he32_35 : i<2240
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
            · have h := routePg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
    · by_cases he39_46 : i<2944
      · by_cases he39_42 : i<2688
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
      · by_cases he46_49 : i<3136
        · by_cases he46_47 : i<3008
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
        · by_cases he49_51 : i<3264
          · by_cases he49_50 : i<3200
            · have h := routePg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := routePg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
          · by_cases he51_52 : i<3328
            · have h := routePg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · have h := routePg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3358 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3358 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3358 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3358 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3358 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3358 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3358 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3358 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3358 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3358 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3358 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3358 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3358 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 11, newAt (832+i.val)<3358 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<843) : newAt i<3358 → wantedMask (newAt i)=get4 s18 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
