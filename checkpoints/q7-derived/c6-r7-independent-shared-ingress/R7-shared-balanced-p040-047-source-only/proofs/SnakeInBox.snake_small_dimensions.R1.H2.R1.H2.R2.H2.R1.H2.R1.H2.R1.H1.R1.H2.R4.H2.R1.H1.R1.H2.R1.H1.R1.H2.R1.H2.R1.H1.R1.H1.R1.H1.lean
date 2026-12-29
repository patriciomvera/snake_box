import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  | (i, v) :: t => (get4 s i == mkLits 128 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 128 v)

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
namespace C6SharedPacket
open Replay ReplayFast
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xd630fc47ba8fa20fa3c45f28b617d8c3c60635d527a5751b8358113258c44021f10f25652ae21d4a9254443895047d81600b411c08d23d822e8eb08b04551d08e708a23911c61134711c40e223553719538b764d110087f0b801f5024012409455d07b03c8aa00ed else 0x3deb199dc4e536eb1e0d6e6f0d3c32e01ba6dd23c12dc96f8dc977037214f0ebf387a9d14acdc3729299dca0db0d6496012725952c096192dc5cd4b6a5b1aa85cb4b43548b94967d642330a4451428cb53f5464d926db535a96d4a6a4eb1c8b447523312e0966960) else (if page < 3 then 0x2b413909c7b13d7f6b360ea48e247927892c4c2260c25f5fbaf6d6ceb3207c3fb2048ff480843321910c485d18a8c346162fb17c8bdc5446c91528a0415212218113509980cbaf4d766b875afaca400a03100c85b3d41ef98d0c673dd3d58f80c826409eedcc4e60 else 0x8fc47d174b1f6a662a4d5234a654952c362db01d67a1150cb2869c84e464c47c69b8495e4ab2599b5c94a8092603e2c97a4b11f13c847923c73d78f647a63d1b09d834e50c66728399c53ce5f14997a1cca29b3659754d9cb425d99b442966c90a097b14be0c72f3)) else (if page < 6 then (if page < 5 then 0xd68bab1d8739d7604e6e7433999cd4e8a73daa670b3a05cf55a073fd2cdcf757e6fcd625beb4ababe6cc3657b1ed8bec0b5f1af0d736b735a0d0168a343da0cd059462f8d93327464bb2524d2c9593649c592cca4937aeaa3f8b9ca552e923eaba78fcae6e9e4ba6 else 0x803d59e0115ccd9c6ccf643b1ad82ebef5a73ee7a33d09e7ef3e7adbd79eb8f5f7b1502aa19b37d9aeccb641b19d826bcb5d1aded694f31df2ef8778bbd5e20f14788bc55e333dda7a6baf54eed97744f1abceee79e2d37eb01b34d98ecb364fb1fd8c6c0f5f3af1) else (if page < 7 then 0xc62aad9570adac842b655b190656be4172097624fbaabb1df8c4c5f251528e97d4be2606e628d748bdba922d6e9b742456dcf6e6b729db8d4a6a635a1ab703b7fc2d71780bbf820b905c7cbbd81cc0ddc78a7c572c0095b2da16cf2b85ffad9c18e039c0320035ce else (if page < 8 then 0x75ae111d9d84ac21bb3708f841c23612709184571e60a71c7971ca93649b28d96700b80319ce046ffe335c07961ca73511a8cd62ca9b585ac1950be8b09984ec3e61a32bafbecac656df7afbb7da59d2ced698b465dbaed2f7cbb3c64aebef81907bdfaecb18d7bc else 0xbe948d2fc79d0bf147023831c6bb1c43622b111cd8c2b6e730b3b9c6726165737ce367160d36ef837dbbb36b06eb76e6c9f8efcf809c05a02393d80c4053309015cc2e60de9cf4c7b4e4b725f975c95bdc9ed79307833c15e08f0379261770bcf25c8bbcab235964)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xcf263e33cd883a3151934ab3f7a09e83b481416c3cd043423412c3b690741ba4ed1fcf4a7a33e5c31e1927d1865d0067ff405a349d3cd7268b34e9be60c3069382c17e75b06582dce9e0c73a52e1965cb5659b30c987605b0259c0c086053379a27d12ca97449a23 else 0xb3ad9cf4b9a5dd456626bc15eaaf6e642be75d5aec5776bad5dbaebd692b4d5a9cbdd69f2f3a45ac2d6132d155babbe50aaf1575ca069eaaeda7bd41e9e6a09935a88e4caa2f938d0be4db42b4e9a7453969f54fba7f647f24591ec92681a9774d4c7d63e73d18f7) else (if page < 12 then 0xcf644cb389086cd8411734cfd6ccebd4b328f0875b65c1c9595c6d6e529a91928629644d6bf90355de3ad4378d54a662f11b46d9c0c96c6ff4544d9d6cf367bb3ed9fed1b695b4cda6ed3b69fb50b42da12d059a7cd4698ad1b9aacd6e9934cd99cb3d59e2cef676 else (if page < 13 then 0x644ad89598acb54629f94f6a604b823cce6e7243911c84e4071f38f1c74e3871938c1c58e2a70137b9bc8dd06e62ea1740acb688d4f59f3539a9ad4c6a5eb39a96ac3ea2eacba86a836a0a9d7a78a5ee9868fda5a9ff4f5748fa3c9b0e8be5cfa2294b68273f51d9 else 0x45822be6ae8ae96f22b51588a9454369114e8a5452285d1444fcb0713ec9f143927bccec9ed2c527a93cc9e04ef6c713b89d84eb50a13aafe03c5b068f107854381e0cce87812c31df8ef877a3b91dc363076e3b61daa84c7671557f83f81fbcfdb7ecbf61eb4c92))) else (if page < 16 then (if page < 15 then 0x7bbb891c46e1b70d385dc2ae14709382dc14d826c0b5f1af0d776bab5c9ae2d6d6b5b599812c066012fd57e0bed5f52f897b6bd75e1aef5640b1e58c2c45616b0a583ac095faaf9574ab855be9da4ec27453929c34e0a70137a9ab4d4a68933c9954c6a2cec2a8b2 else 0xe304741de0d5064831c4e814b10a87a439e10c06f83380edb74db9eda36c7b5fdaed7d2a3f51ea13d08e83f3279934c826372b995c4ad255f2ab90c485a429210905c81e35b1ac8d3c69234319f8cdc0e206f03581a40ce0650307d13e85f38f957c53e25f0af80) else (if page < 17 then 0x512b1898c2a374502178dc27783bb1ee4f707c325592a48304169e4bba4f9a7943df9e44f0a4f4276939a522d3f435b4c50c48541b40d786ae438216906c6a44c825d92b06a641526712e49541e80f290f085041920b83647783b41d883283942280f387903961c9 else (if page < 18 then 0xb61db06d7f7a7bb55cd2e4b723b8cdc56dd76d5b69db0ad7d72cb8ddc32dc96ccb5d5a76548d5c5672b4e3254de8c8d3712f2978485c199225582a7152d295918e951462e78318d94447823bf250927c76e06302e81640adaaeee36ab3b85dbed2552829396dab6c else 0xcc6e55b31790bcaae62b27d8f1c78645b22b8ecc9564a71dd914c1f60f706d83abec60930477d4c315eeb00f806bdb5e1b31d7a8bfa5fcb0f1871bd35fbf0cf861bd2dfbb0b37f3bf8dfb2fd7743c9fe22b10b7c9be1deeefd17e1becded6fc17d5b8d5c62f857b7))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x353925c90ac3635ca8293b8e267bf1388b213a4c80101eaacc480ba048470f3d67571aad3f70d435500519f8cf2678aa7e111958cade8bb2b3a92d4867df4fd8e6cebe9cb4e18d2d36e343383a6ad34ea034eda73d3769373e9a29d25e77b3bb9dbcee64372af90a else 0x40e96d1e8eb143419dc000e3831bfd53acf2e8e7a1d1adc226b300e24b287d43a4903984da4a796ee2e186e83174339d6050d78b16a8b4e650c0c90d50ba68eb5920326303232ba8d8360d86a78aba8c821f46b2226c2216f1eaf87e45d008ce3ce1f4121a5b2881) else (if page < 22 then 0xdabed5b6aa03bb43cf51bd828b5bf2e1eaa6c7d3f7006d4328c364f30a8fbca623fb28f4000aebaa121f1122eaa42458d8a2edb5537bbcdfd8587405c7dd5bcc203f1a04c03d12a18f005af1490540151ca7b14ad0330bfae8a193985ad11b4cd855a11446d46cff else (if page < 23 then 0xc80611a08d2221111c8883d10ca0a4450e29214986ac3401aa0d3868c34c1ac0d6869010327e783b45d29484ea75150c94a39d272811c2b557aa6cd291c0c89d44da268f667733b93b75b56daa5aeceee8fb67bb196dc36dbb6bdb56d9f6cdb64db16d7b6b9b59 else 0x95636dce72a5f290c3c1720eeca2fdbcc94849371ac3661c0b4334088f8b6a3971dd1e12598182bc038709f248abce9a5adf4192c2b964a21f41b43f1b113f9113ba69ffdc84b8d190d7dec8694f2ed574a9ac151448221d10c8820a800f472638d1c40e1804401f))) else (if page < 26 then (if page < 25 then 0x4b880156faf97b50af2620f1b35c7accad4d6e11945a8008aeee0044c7ad8c2e16000afa3f4dbda1a31c191d78db63d0318eac6c1fbb3eaae2490d10add656d23a6dc5e0573e010301982cbe45fe9f9cb6ef629d3ae7ba72f6015480db7c42b32b56f935f6de8057 else 0xa9bc442a4aaf49693f09d1e58a19559b81241997e265212defa926d21a473efce7c7be4289f637a1e225e0fca01501444ab1163491947146154487d40d428b13df1f3b2ac4a174979dabc67c000f107dc0d4451e746c50de1e29e67c09bb1f5745b114b3798f56dd) else (if page < 27 then 0x1bc95f11892c60208c8e5a31230534495e9ae55a235d292d53f8418809d8f8d3e69db4acd70d29a150fd686742b58217e98716642205ded850dae725d9325c8b2c1b9313a80431235fc428221564b6696bd25646344fbb9199975a29f9b7e8b8cd31d3b4bd4c8c01 else (if page < 28 then 0x619b0c8924aee15852d449544b36a9b5802400e1e3059a8853cd78e91a8708759d47c42c1ef757a288c18246b55dba8902df87e02cbd7354582b101ab23da6132e96831089033936708b89020ea91420da9014b541858dd460e5201844fec50214c1f7cf851702ad else 0x9978bbc0db3ff8e7cb1094014f0054cfa6305473a4447b16325bc56c775ef6f7944abdea055028bce45da2ef295c575a42f43082b54daa2d710bf11c061e1d959e8600a9e6563f22bdc3d26c10ee876b200e87023bb85ae4f2b6a45d4ae80458c7f8e59d39360751)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x3ee85608f40725952db8ebb2bdb5dc6d5a5022f11b0cc59e824b10187682eef73127894585f6df10d1a2037a68501b85f431815749a1ab04366a80c4db2c9fb33c13c93a46680346498f9401a0711ee0c60d3261b1552b742646a2769a7763bd66f15982b6ba806b else 0x4ac62a4486a4581e4de9210198aa69d2c8148cb53544307e61286fda304a1949ba4ca2d2477039351cd00f844a13a049c21ff4d26ef36fc05a95c6e1440d54f12413e8dea20835f28fb0c48f868b1966249a1af8d031511ceb432957011c40d4b1002e94100d806e) else (if page < 32 then 0x1341a2633d54c65d2a542d2b096e05b66dbd896402c2adcde75059205a2d932b1bfb4ac8e8c66c1138948c768e0b551ab85ac6827ac8bd60cf6acb27a53856a1ba5809900c8c22543e8e561e749a6f25ab4fa02733a9c36ee9064286fc1cc314a63b652950474a7d else (if page < 33 then 0x4cba4ca63b8175dda644634c446bd1d9cd9ad65998b1817335a1c4c3a017308529454a1e880dc6875c48903150f7b2ccb6e28038635cc96d26a235df00c40bc17601721ccf5d2564aa2f41a84c855f7115666532492439a26f6b8c7c62a5cd0e1785121979368256 else 0x5844a069a6d8bbf69b293396954d8af30c4c210ba59910d96c4c306c68031b8583261a7712a6d818ebf9533ad795de3d60c1ed1a4d2b0e5c8a2b4b7c5c498748604298a627e8b511901e9981cc2e6488e70d647e976f36b1c0e410539aa61b44f411788555a4e310))) else (if page < 36 then (if page < 35 then 0x8a5881cd246203113a6824b20a3f898686d7392755cd519702583350920b261ec5f6094db6ca47994a88047ea460ddc3421b141e8394e5a33ac6a498a299b0c2704cb60e51741fdbfa9f884172834f21df43d41d2b6c05f8311121597a7665136d66c24d35332245 else 0x679e51ca1111c19b98480746d72f101340be5e832e02ddd512b33fe851cc2e2f39484a08482d7323d87084781790bd38c19ba67f23eb3599aefff30c9860c8a82133b402db6842c2ff990c4d82336cb82745bee5d05f987cfca13494732d68344b676d21c80c02e0) else (if page < 37 then 0x6ee8779980d6c2cdb2edd2addb57317e5df61d12c198b0bf13a667229114bc6b532d98584a86230f798e0c3a61c728be4cbf860a2fe97d9d2e64133ec0003a621312321d836541d74b3a519d28ca3fc95e21df07d65c88d4464ce031a90ea5090f234519fa1b54d8 else (if page < 38 then 0x5bc3a4d18a44972610f5d5e0744d511488a262a2c71854890b85581875889c6286af2bec9924b525887408f2b3f23800ad71044b2269128c5c4c4265075130a44f5728760c52dd9315ba2d62d5201b632f88981dd0efad99fd6cbd9d03421982b8b683b2ff1476d7 else 0x6ddc002b7a))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 4 then (if page < 2 then (if page < 1 then 0xc50be40767759c0ec16c09514c0a728d3324502020550bf11b05442800902619133d6970cf33f4cf0e10d200408e0860b013705801f0351220391080290e20ff0e604305f01b09112011f09408d0f301701402e0240c007e0ca44c082071083 else 0xfa69a0f50da13110f0ac44a0eb1110d50930780d109008029b20f1322380db0774850a204010e08922d4563e534572632d76b0d30de00d0082121953950df1ea3403471e50d72a669f18f09e0360f412b03e05025b26950014503b0fd41c007) else (if page < 3 then 0x211e30572530f71b274325602a3000322df1bc0510fc01510d1183eb15213a1060a12075402665f05507961140b41000750991362ad04218010b13406006614d1230d866844842d42a0f203a34802c1651ad0460ad9820a60b30a516d15b048 else 0x3410250314140c30a001809a3d20680a829d03008b0ea0670ee33716f40105a1eb01d0c132c33418211d0531071fe2001041611621669850560ba0c97c169b08a08708805c0e304d08f2aa00f0dc07308c1262212d93350620342d400b00a05e)) else (if page < 6 then (if page < 5 then 0x9c36d04c21f02d0dd0cb25907c10c3310b928f05d41b61b22b16e1601332d001e30b1a66a628853e59a1030c80440380e013559b1f001632b0a445d0050280616fc0fe01357176029f5616362f11020a363c1492cf6ad1cb3430116760ed181 else 0xd610a10100e03702b2c91090e911006406f06e4ed1ef0bd04a0c41b40ef0191192c53222dc55e02316b04104b0101214c853306c1a017e06323d05208509f0e807d01278e1240ae0650f110541113d4e311c61835919f0961fa0cc20b12d0b6) else (if page < 7 then 0x12501c00001a33011509b09d1b11f503c0b50971e93290493396797210c61aa0d00e70590920270f07b325811e20904e0c202009800c23907f02f0b207633a77b00303d1d206d32521c0720af23b3240f90f80bb0d40d90bc03f26805b04506b else 0xab04f4e50b717c32721b32e1510e514a0790fb6a27676d00740220060f61f21e20330cd0e42c01a132804707b28b5f52051af34427111a06a0ce06908428907007a1300810020010c7)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xc212727b521a343320bd93036c4ed2d5faf3cc822768bbd2dc2f16d30adfc07b2f7d7f9e0e4a9d3be08ef2d6f90546d60098954e076166df0b79c61304585a2077a2e22ca70b83bd else 0xcd016a937e9f17ca733565d3fe065e3803c6ba5cf235dc072f92f67825a9f75ad3162a970930264d2c13af501d5eb68622e71d616448f7e81a13db15bf6080ea223032109a6ec667) else (if page < 3 then 0x180fae185c436669f1f6d0368a142663e21fc6d410e79f87c7e2f51b2150719851a152faab137713fdcbe13d9dd9d14700d3a69c20716788418ca79354cad36a082afc80000b8670 else 0xac4c84b1f21ff15895df74fa4b05a3a9da5b63be023a3bbc6ef55d4853cfd868858491f2b17274cc359f30c9328dfceb872e88ce5aa13f2bb3439c811b122e06b07f6e7de7dd006)) else (if page < 6 then (if page < 5 then 0xf8fc697f1f8aafe3f10f2763c98961b4f7c4f8fc683f1257c7e3f1f8b277f514a06ac00f07689c94917f32d4aef8fc774a2f8fc4ed763d1995f364cdfaf018712aa9adf91c2efaa0 else 0xf8d6fe3ecf8fc7e3f1f8fc7e3f1f8fc7e3f176cb90439b27c7e3f1f8b7115f1f8b75bd2df8fc7e3f140fc7e3f1f8fc7e3f1f8ab3d1f1f8fc52a37f8f9a11f1f8fc489f1f8fc7e3f1) else (if page < 7 then 0xf8fc7e2b3f8fc7e3f1f8fc7e36df8aeb6ff1e7fc513f1f8eafe3f1f8ca3e3f1f8fc7ad5ca37c7e3f1f8fc7e3f1f8fc4b1f1f8fc455f1277c7e3f1f8fc7e3f1f8fc7e3f1f8b96009a else (if page < 8 then 0xf8b87e3f1f8d13e3f1f8fc76df1f8f73e31cb8fc7e3f17515765f1f8fc4a5f15f76fe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8e4be3f1f8fc7e3f182fc7e3f1f8fc7e3f1f8fc7e3f1 else 0xf8fc6b3f1c67c7366cf8fc7e3f1f8fc7e3f1f8fc4c9f197fc7e3f1f8fc7e3f1f8fc591f19e7c7e38ff57c7e3f1f8fc7e3f1f8967e3f1377c7e3f1a17c743f1547c7a1f1f88cbe2e0)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc79bf1f8fc7e3f1f8fc48d83f8a9be3f1f8fc7e3f1f8fc7e3f123fc671a3f8ae3e3f15e7c7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1 else 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc539f1f8b3be3f1f8943e3f1f8fc7e3f187fc5e9f137fc7e3f1f8fc7e3f1f8fc7e3f199fc46bf1e97c78f26f8fc7e3f1f8fc7e3f1) else (if page < 12 then 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc619f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f15a7c7e367f8fc58ff1f8fc7e2c3f8fc7e32b83fc7e3f1f8fc6f3f1f8fc6d3f1f8fc7e3d7 else (if page < 13 then 0x137c453f1f8e5b5ff1777c58ce6f88d26bbbf8fa4bee78d7c763d5f5fc7218bf8da3e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f194fc7e3f1f8fc7e3f1f8fc7e2b6 else 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc67df1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc68ff1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e28c29fc4c3ce827c5fe54))) else (if page < 16 then (if page < 15 then 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc4aff1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1 else 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f156fc7e3f1f8fc4c5f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8bdfe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1) else (if page < 17 then 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc521f1f8a3fe22df8fc7e3f1f8fc7e3f1f8fc7e24198fc7e3f1f8fc7e2fcf8fc699f1f8fc7e3f1f8fc7e3f11efc7e3f1f8fc5d9f1 else (if page < 18 then 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc631f1f8fc7e3f1f898fe3f1f8fc7e233f8fc7e203f89e3e291f8fc7e3f1f8fc7e3f1 else 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc4d3f1f8fc7e3f1))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc6e5f1f8fc7e3f1f8fc7ddf1a57c7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f112fc7e3f1f8fc7e35ff8fc7e3f1f8fc7e3f1 else 0xf8c97e3f1f8fc7e3f1f8fc7e3f1af7c7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e245) else (if page < 22 then 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc623f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc61df1f8d9be3f1f8fc7e3f1f8fc7e3f1f8fc7e2a4f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e2a7 else (if page < 23 then 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e23b8ec93e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1 else 0xf8fc7e3f1f8fc7e3f1f8fc7a3f1f8fc7e2a5f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1))) else (if page < 26 then (if page < 25 then 0xf8fc7e309f8fc7e3f1f8c37e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1987c7e348f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1 else 0xf8fc7e3f1f8fc75df11e40be3f1f8fc7e3f1f8fc7e3f1f8fc7e292f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1) else (if page < 27 then 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc60df1f8fc7e3f1f8c9fe3f1f8f8fe3f127fc7e3f16b1fbe3f1147c7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1 else (if page < 28 then 0xf8fc7e314f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3e1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1 else 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8983e3f1f8fc75bf1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0xf8fc7e3f1cafc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f12f7c7e3f1f17c7e3f1f8fc7e310f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f15cfc7e3f1 else 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1d27c7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8a8fe3f1f8fc7e3f1f8d4be3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1) else (if page < 32 then 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc5aff1 else (if page < 33 then 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1 else 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1))) else (if page < 36 then (if page < 35 then 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1 else 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1) else (if page < 37 then 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1 else (if page < 38 then 0xf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1 else 0x1b7f1f8a1be3f1))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x9684a6580ac03600f006002d0150032580ac03600f006002d0120032b40da02d012ed016809401bb405a02b012ca015003801800a404c0240044a015006801c00c00520260124a015006801c00a404c0240044a015006801c00c00520260044a015006801c00c00520240045481a4052009a903480c405352069014809f480a404e025a404e025004d380dc04e007ce037017809f7017809c00f4e029013801f380a404e007a701b80a404f9c06e029013ee029013801e9c05e029013e701780a404f780a404e007dc05e029013d6829405a0259202900c803401400940440049202900c80340160094044004a501a809400b9406a025002e501a80b404ba80b404a005a503280a404b4a0290128017280a404a005a501a80a404b9406a029012ea02901280169405a029012e501680a404b680a404a005d405a029012f902c80e40333205901c8066640b2019004cc81640420199902c806402b3205900c805e2c09602b00d803c01800b804a5c0ae017003cb80dc02e0079701b807c02fb807c02e0078a025006801c00c00540240048a02500a801c00c00540240048a02500a803400c00540240049502a80d402b2a05500a80165406a015002d501a807402ba807402a005,0xe340e1e0dba0d560d270cf90ccb0c670c030b9f0b3b0ad70aa80a790a4a0a1c09ef09c0099209650936090808d908ab087e084f082107f407c70798073406d006a106730645061805e905ba058c055d052f050204d304a50478044b041d03ee03bf03900361033202ce029f02700241021401b0014c00e800b9008a005b002d0000) else (0x10407e03700fc101f80dc05ffc08203f01dc101f80ec06f7a07d01e80d7e80f406a01dfa03d01a80b6f40fa04101efd02080f403bf408203d016de810407a035fa04101e80d6080f406a01d8203d01a80b7e80f407602dfa03d01d80d7e810407a03b8203d01d80d6e40f2039014dc81e4082039f204101c8067c8104072029f203901a80a7c8104072035b903c80e406fe4072037014f902080e406fe407203701acdc2533605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d8070037019009802d3605b01d807c03801b809802d6e07701b809fb80fc06e017b701f80dc04fdc07e037013db81dc06e033ee037019805fb80dc066027ee03f01b80cff01b80cc02ff80dc0660279a84a6680b403a00f00700350190092680b403a00f00700350190052680b403a00e006a0320120052680b403a00f00700350120052d407a035019ccc22b3205901c807403401980880253205901c807403601980880256603b01a80cecc06e035019f301b80d4067d80dc06a0339784a65c06e01f00c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003abc07e02f007fe02f015803f780bc056027,0xe1d0def0dc10d930d650d360d080cda0cab0c7d0c4f0c200bf20bc40b960b680b3a0b0c0ade0aaf0a800a520a2409f609c80999096b093d090f08f90895083107cd0769070506d606a80679064b061c05ee05c0059205650538052204be045a03f603920363034d02e902850256022701f901cc01b6015200ee008a005b002e0000)) else (if page < 3 then (0x2e81640aa015a903480e405a02b01500a6012a903480e405a02b014c084012a785369e141a784a69c0ce03701780a004f025011a9c0ce02f014009e04a023003a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b7813c09600fbe04f025803f7813c096047a685069a137a684b69a129a603300d805c0280134094044a603300b8050026812808800ca603300d805c028013409400ca603300d805c026812808800ca603300d805c028013408800ccd026812c01bb409a04b006dd026812c01b34096045006e7832c09e04bcb02d813c097ac0b604f025e5813c09a04bd604f026812ed813c09a04bf206902c8127240b2049004e481a40b2049c902c8144093920590248117240b2049023d1818c06602b012008e04200363815c08e007ce04f023801e880c40320150090045021001282137a084d68212fa084b682129a0020008203e01e00e0060020a0030010004101f00e0060020a0030010004101e00e0060020c102080f40433e05f01f808003f01d00b803dfc07e03700fdf80fc06e02ffe03f01b80bff01b80bc03f7e07f02080fff810407e01fbf02080fc05ffc08203f017c101f80bc03f7e04101f80dff810407e037,0xe3a0e0c0da80d440d2e0d180d020c9e0c3a0bd60b720b0e0ae00ab20a840a6e0a580a420a2c09c809640900089c0838080907db07ad077f0750072106f306c406960668063a060b05dc05ad057e054f04eb04bc048e042a041403fe03e803d203bc035802f40290026101fd01cf01a001720145011600e800b9008b005d002e0000) else (0xfa0710368137881b40ca04dfa06d03580b7e81b40d604de903c81c40d3e40e2069014f90348194053e40e2069032f9034819c053e40e2069033d8429b610a0d842536007002000c205e02e0140041c206102c8087840c2059028f081840ba059e1030817c0b3be07f02f813ff817c09e01fdf03f817c0afbe05f02b813ff817c0ae04ffe05f02d813ff817c0b6057be05b02b813f7c0fe06102fef81840be04fc205f027807ff81840be04fc205f02d813f740fa05d026fd02e815403bba05d02a8137e81740aa04ddd03e81840bbf40c205d026fd02e816c09b840ba05b026d6428f590a2c081e40c2059ac03600c005902b0150090018f20590248067c81840b2019f206102c8127c81640aa019f205902a8127c81840b2055f205902b8067c81640ae049f206102c815fc81640ae055f207702c815eac0d603b01780ae052023005b5c0b205700beb81dc0b2057d702c815c08fae05f02c815ec815c0a6047f207502c8156a80d403a01700aa0520220053540b2055022ea81740b2055,0xbf40bc60b980b6a0b3c0b0d0adf0ab10a830a550a270a1109fb09e509810952092308f408c5089608680839080a07dc07ae07800752072306f406c60698066a063b060d05de05b005810553052504f704e104cb049c0438040a03dc03ae03800352032402f602c8029a026c023e01da01ab017c014d011e00f000c2005e002f0000))) else (if page < 6 then (if page < 5 then (0x5e42537807c02000f207603a01a0071f207902c80e7e40f206902cf90348164073020790348167e40f207502cf903a81a40b3e40ee06902cc081e40ee059f207703a8166ee115bb03d80fc07703901980ac036f703c81dc06fe40ee06701bfb81fc0f2077fe07903b80dff81e40ee067f207703980dff81e40ee073f503c81d406bea07d03c81d7e81e40ea035fa07903a8197e81e40ea073b88586e2157b8853ee214db88506e2137b884d6e212fb884b6e2129b802000e206e03601a00a0030b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030f103881bc0a36e07701c00de06a033013805dde06f02780bfbc0fe06f027ff037813c05fbc0ce04f017ff037819c09fbc0d604f017ff03781ac09fde071037813f881bc09e02ffe07103780bff81c40de04fed03e81b405bda07d0368137e81b409a02ded03e81b40cbf40da065016fd036819409bda07103680b7b40e206d026f1036813405bda07d03881b7e81c40da02d,0xc230c0d0ba90b7a0b4b0b1d0aee0abf0a910a630a340a0609f0098c095d092f090008d208a408760848081907ea07bc078e0760074a0734071e070806f206dc06c606b0069a0684062005bc055804f40490046103fd03ce039f03710343031502e702b9028a025c022e020001d101a201740145011700e900ba008b005d002e0000) else (0x10207d03c8106040fa079038c081fc0f20418103f81f40f37f0bcdfc2c37f0a7dfc29b7f0a0dfc26f7f094df81fc08003f81e80ec06e02f5f81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f7f03b817c07ffc0ee06f01fff03d817c07ffc0f606f01fff03d81dc07ffc0f607702fff03d81dc0df7d0bcdf42e37d0b0df429f7d0a6df42837d09adf425f7d096df42537c07e02000fa07a03a01b00b97c07e02000fa07a03a01700797c07e02000fa07a03601700797c07e01f40f407403601700797c07e02000fa0740360170079f40ea05d01efd03a81b407bf40f605d01efd03d81b407bf40f607501efd03d81d40bbf40f6075036dec2677b08ade81f407e03d81c80d405a01d7d81f40f603bfb03e81ec0b7f607f03e81eff81f40f603bfe07d03d816ff81f40f606bfe07d03d81cef2171bc8586f2157bc8556f214fbc8536f2141bc84def2135,0xb390b0a0adb0aac0a7d0a670a510a3b0a250a0f09f909e3097f091b08b7085307ef07c1079307650737070906db06ad06970681066b0655063f0629061305fd05e705d1056d050904a5044103dd03af03810353032502f702c9029b0285026f020b01dc01ad017e0150012200f400c600b0009a0084006e00580042002c00160000)) else (if page < 7 then (0x2f415a0ab052f502b81580ab0510228055d40ba05702ac14408a0155d82bc15602beb05d82bc157d60ad05580aeec15a0ab015f582ec15a0abaf05682ac057d60af05682aeec15e0ad055f402e01600a90530290111700b005482981480880147482e4152029e905c82c4153d20b90548297a41520a7052f302d81500a7051021804dcc0b6057029c1440860135b829c10e027af053821c04f6e0af053809edc15e0a7043f202d01580a805282880496a0a504280979416a0a5042d6829410a025e5056829410b6a0ad0528216a414a085012f282a414a085b5054829410b5a0a90528217701780a004e825011801cd8050026412c09404400636017009904b0250110018d805c02801320960440063601700a004c8250110018b9050826412f7209904b82575816c09e04b824810c016d704c825c02f6e09904b805f5c16e09904beb826412e087b704c825c10f3e09904b805f5c13e09904bdb827c1320979f04c825c10fa80b404e025412408400a6a826412a015d505a826412b32095042805754132095042da826412a0859d04c825402baa09d04c825674132095042e3029812c08e044021c00d880a404a0230110085002404102079020c081e40e20418082040fa079,0xe320e030dad0d570d280cf90cca0c9b0c6c0c3d0c0e0bdf0b890b330b040ad50aa60a770a2109cb099c096d093e090f08b9088a085b082c07fd07ce079f07700741071206bc0666061005ba05640535050604b004810452042303f403c5039603670338030902b302840255022601f701c80199016a013b00e5008f005f00300000) else (if page < 8 then (0xf806002e416c0b405400e3e41720a904ce082e4132039f906082e4133820b90548266e416a09901cfc82e416a099b905a82a4133820b905a8267e41720b704ce082e416e099b905b82d4133ec0be05b82c814c09601b5f82dc166097f705c82dc14fee0bf05c82dfdc1720b7059fa02e016a0b20520250069e80bc05a82c814809401a7a02f01700b50520250069ea0b505280d6f416a0a501afa82f416a0a5f505c82d406b720b505280d7d41720b5052de82e416a035f505e82e416b7a0b905a82cee816c0b40598288124032f205d02d01660a204900caec16e0b3019f982ec16e0b3f305a82cc067760b505980cfcc1760b5059f702f81600af055029811d7c0b005782a814c08e0177702c015e0aa053023805ddc0be05802bc15408e0177702f81600af053023805d7e0af04780bfbc17e0af047d7829c11e02faf055823c05fde0af055823efc15e0ab047d782ac14e08fbc05802b41540a404600b3b01600ad055029011802cec05e02c015a0aa04600b3b01780b0056829011802ced05e82b405bda0ad05280b7b415a0a5046de82b414a02ded05e82b414b5a0ab04680b7b415a0ab046f682f415a0abbd05682ac11b5a0ab05280b7b415a0ab052d682ac14a08d,0xe300dda0dab0d7c0d4d0d1e0cef0cc00c910c620c330c040bd50b7f0b500b210af20ac30a6d0a1709c1099209630934090508d608a708780849081a07c4076e073f071006e106b20683062d05d70581052b04d504a604770448041903ea03bb038c033602e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3b81bc0d0067832818c08eee06f034019e0c6047013b7c19e0c7047f7837c19e0c7cf065831c11fb80d0066832818808c02676034019a0ca0620230099d80dc068033418808c0267403601a00c90630310111b00d006483181880880247403601a00c90630220091d00d8068032418808802474832418e0c5c9063821c08fce0c9063821f5c1920c7023eb832418e087e706b832418f9e0c9063811f3c1920c7043f3833c1920c7d7067832418f920c50428117941920c5042ea832418a045d5064831410bca0d50648317341920c5022e6832418a085d5066832418b820be05e02e01600a00204001820be05e02c0140040808304162041808304172041c105c82c40830106082e41630106082f4083820bd05c8106020c105e82e70417e0b9020c041820bf05ce082fc17a0b9fe06002fc1740b604f00fbf81800bf05d02b813c03ebf05b82bc07ffe0bf05b82bffc17e0bb057ff82fc1760b7bf05d82dc15ffe0c105f80ff0417e0af01fff830417e0affc06002f41740b405600f3f01800bd05d02d013803cfc06002f41740ac04e00f3f017a0ba05a02b013803cbd05a82b407b7a0b505682770417a0ad04ede82ec15a03dbd05d82d415b820bd05d80f70417a0bb056e082f41760b5,0xe5e0e080db20d830d540d250ccf0c790c230bcd0b770b210acb0a9c0a6d0a3e0a0f09e009b109820953092408f508c6089708680839080a07db07ac077d072706d006a006700641061105e105b205820553052304f4049e0448041903ea03bb038c035d032e02ff02d0027a022401ce01780149011a00eb00bc008d005e002f0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x3c41d20e5064f4839c1920a9f1074839c1930007083781b80d80680283841bc0dc06c03401400608003841b80d806802800c101070837c1bbfc0df06d035819c09e02f7f837c1ae05fff06f835c19ffe0df06d835ffc1c20df02fff83841be09fe106f833c0bffe0e106f833f841be0d702ff0837c1ae09fff070837c1afc20df06b833ffc1c20df06df0837c1b60d7fc07003741b40cc04e0173f01ba0da06a033013805cdd06a83340bbba0d50668277841ba0cd04ef083741aa05de106e835413bc20dd06a8337741b60d5066f083741b60cde106e836c1abb20c904c8167d81bc0d806b834818c056de06c035c1a40c604b015bd81bc0d806b834812c056d7063825c0afee0d7063825fdc1be0d704bef835c18e057df06b831c12fee0df06b831fdc1ae0d304beb834c18e097f706b834c18fbe0d7069825f7c1ae0d3063fa03701b00d506903100a9b80d806a834818809402a7a03701b00d506902500a9e80d806a834818809402a6a831412a055dd06a82540abea0dd06a8257741aa0c504afa83741aa0c5d5069831412bba0d50698257741aa0d3062f9836c1ae0d3f306d83541a7ae0d5069814fcc1ae0d5069ed835c1aa0d3,0xdbe0d8f0d600d310cda0c840c2d0bfd0ba70b780b490b1a0aeb0abc0a8d0a5e0a2f0a0009d109a20973094408ee08980869083a080b07dc07ad077e074f072006f106c2066c061605c0059105620533050404d504a604770448041903ea03bb0365030f02b902630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x4001fe0f6077037817c07eff07d03d81dc0de05f01fbfc1ee0ef06fff83ec1de0df8083fc1f60effe07e03ec1e40ea06d02ebf01f60f2075036817407afb07582ec0f7fe0fb05d81effc1f60eb05dff83ec1e607bf907482e40f30107c82e40f30107c83a40f3f20f505c81e7e41ea0e903cfc83dc172079f706b82dc0effe0f705b81dffc1ee0d703bff83dc1ae0b7f7079835c0efee0f306b82dffc1ee0f306bfe03e01ea0f207202d00e9f80f807a83901a80b403a7a83cc1aa0b58003c41dc0ec06802c00e10107883a40e30107883a41630107883b40e3e20ed07481c7c41da0e9058c041e20ed074f883bc1d20718083c41de0e98083c41de0edf107783b41d3e00ef075039819c0ae0377f83bc1ce0aff107782bc0dfe20ef06782bffc1e20ef037ff83c41de0afff07883bc19fe20ef07582bfc41de0eb067fe03c01da0ea07203300d9f80f007683a81c80ac0367e03b41d40e406602b00d9da0cd05681b7c41da0ad036f883b419a06df1076833415be20ed07282b7b41d60cd056f883b41d60adf107683ac19bf00f007483981c80a8034748324152069f90748324153e20e906482a7e41e20e9064f483941920a9,0xd9f0d480cf20cc30c940c640c0e0bb80b890b5a0b2b0afc0acd0a9d0a6d0a3e0a0f09e009b109820953092408f508c60897084107eb07bc07650735070506d506a606770647061805e805b805890533050404d504a604770448041903ea03bb0365030f02b9028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000)) else (if page < 12 then (0xe5832b92048e3831b8e046e283138a044e0830382040df82fb7e03ede82f37a03cdc80e36e0b6db80db6a0b4da80d3660b2d980cb5e0aed780bb5a0acd680b3560aad580ab520a8d480a34e0a6d3809b4a0a4d2809332018cb825b2e016ca82532a0148003f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e6072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e207003781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a60d2066032c1948083f81f80f807803001010107f03f01f00e00600202020fc07c03c01c00c00404041e20e1060c041f20e1060c041f20f1070c041fe0e1040c041fe0e1060c041fe0f1060c041fe0f1070c041fe0f9070c001fe0fa07b03b81bc0be8003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e,0x1ef01eda1ec41eae1e981e821e6c1e561e401e2a1e141dfe1de81dd21dbc1da61d901d7a1d641d4e1d381d221d0c1cf61ce01cca1cb41c9e1c881c721c5c1c461c301c1a1c041bee1bd819e017e815f013f8120010080e100c180a2008280630043803e1038a0333030302d302a302730243021301e301b3015c010500ae00570000) else (if page < 13 then (0x3c41820af038810405f920af056812405e02dd306382ac0a6047015f0830415606102080afe41920a903c8124053da0c105481b4082029c906082a4092041014fc82d415207901a80a7c41820a7038810404f660ab05280cc056025f906f82640f205f00cfc83041320790208067d418209903a8104033e20c104c81c4082019ef06082640de04100cf6830413206d0208067a41820990348104033be0c104c817c082019dd06082640ba04100ce983041320530208067341820990268104033920c104c8124082019c7060826408e04100ce082d413204101a80670415609902080ac033820a904c8104052019c1053826408202700ce0829413204101280677c18e09702f811c02f8e0c104b811c082017f906482540f204900ac02080ff83fbfe07efe83f3f60fafc83e3ee0f6fb81dbea0f4fa81d3e20f0f881c3de0eef781bbda0ecf681b3d20e8f481a3c20e0f08183be0deef817bba05cec8363ae0d6eb815baa0d4ea8153a60d2e9814b9e0cee683339a04c,0xbae0b650b1c0ad30a8a0a4109f809af0966091d08d4088b084207f907b00767071e06d5068c064305fa05b10568051f04d6048d044403fb03b20369032002d702c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x3c00e0023e0030008f58146056d602b008f50146054d402a008f3809c023c0020008ed806c023b405180d2d0068023ae017008eb0058023a805180a2a0050023fe03f004ff012607cfc03e004fc00e0013e00498183800c0013d6049815b580ac013d40498153500a8013ce027004f00080013b601b004ed0126034b401a004eb805c013ac016004ea0126028a8014004e8c127fc07e005fe022c0f9f807c005f801c0017c008b030700180017ac08b02b6b0158017a808b02a6a01500179c04e005e6013001780040005db00d80176808b01a5a00d00175c02e005d600b00175008b0145400a0017e20dd06481c40ba049f906f83040f205f020fc83241820790248107d41920c103a8124083da0c906081b4092041f906383040f2047020f0831c1820610238107e41920bf03c812407fda0c905781b409202f,0x9d209b0098e096c094a0928090608e408c208a0087e085c083a081807f607d407b20790076e074c072a070806e606c406a20680065e063c061a05f805d605b405920570054e0539051704f504d304b1048f046d044b0429040703e503c303a1037f035d033b031902f702d502b30291024801ff01b6016d012400db009200490000)))) else (if page < 16 then (if page < 15 then (0x60010c081fc0b603f00dbf016c07c01b7802d80e0036e005b018006dac0b602b00db5016c05401b6702d809c036cc05b013006d6c04301b6002d8080036fe05a01f8069f80b403e00d3c016807001a7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034b402180d30016804001a5b02d006c034fe05701f805df80ae03e00bbc015c0700177002b80c002ed6057015805da80ae02a00bb3815c04e0176602b809802eae02180bb0015c0400175b02b806c02eb405700d005dfc0ac03f00b3f015807c0167802b00e002ce00560180059ac0ac02b00b3501580540166702b009c02ccc0560130059580430166002b008002cb605600d8059680ac01a00b2b815802e0167f02a00fc028fc05401f0051e00a803800a3801500600146b02a00ac028d405401500519c0a802700a33015004c01454010c051800a802000a2d81500360145a02a0068028ae05400b8051580a801600a3f80fc023fc05181f3f00f8023,0xb4b0b290afa0acb0a9c0a6d0a3e0a0f09e009b1098f09600931090208d308a408750846081707e807c6079707680739070a06db06ac067d064e061f05f005ce059f05700541051204e304b404850456042703f803c903a703780349031a02eb02bc028d025e022f020001d101a201730151012200f300c400950066004400220000) else (0x5c0120078a025002ca015002ca00d002ca009002d401200587003c280163003cc00f60078c00b3002d801780178b1c0f811bbf121846fd179ed3164ebe15a7f81f807e03e7f03c00fc070fc07801f00e1fc0e003f0183f01c007c0307803800e0060fe06b01f80adf80d603e015bc01ac07002b7003580c0056fe06a01f80a9f80d403e0153c01a807002a7003500c0054d606a01580a9fc0ce03f013bf019c07c0277803380e004ee0067018009dac0ce02b013b5019c0540277f03300fc04cfc06601f0099e00cc0380133801980600266b03300ac04cd406601500999c0cc0270133f80fc043fc03e010fc00e0043e0030010f580ac043d402a010f3809c043fe06001f8081f80c003e0103c01800700207003000c0040d60600158081a80c002a01033818004e020660300098040,0x97f0960093f091f08ff08df08c008ab0896088308710860084d083b082a081a080207ea07d207ba07a2078a075b072c06fd06ce069f06700641061205e305b405850556052704f804c9049a046b043c040d03de03af03800351032202f302c40295026602440222020001de01bc019a01780149011a00eb00bc008d005e002f0000)) else (if page < 17 then (0x1880b4053c406202f82031017e202f014ca023c2041010c101080670808403b0404201dc202100fc1010807ef80fc03f7c03e00ffc03e00ff403a00de805401bb605bbb01dcf807e7403bd807ed8077b00ed3009e6013a804f440a362031a1010d1018d1010e2021a2009c401308026880371006c200dd004d1007e200f8401fe009f006c7803e780bc01f3c03e00f9e00f003de00f003c68036680b401b3403a00db403a00d9a00d002cb005d600bf005d2009002d2009003c7013801e3803c00f3803c00f1c0120079c012007,0x66906490628060705e705d405b3059205710550052f050e04ed04cc04ac048c046d04580443042e0419040603f203df03cb03b803a60391037c03670353033f032c0318030502f202de02cb02b802a702930280026d025c024b0236021501f401d301b3019e017d015c013c011b010700f400e300c300a300820061004100200000) else (if page < 18 then (0xcd0468216b411a0859d0468216ac11792099044e3829c10f8e097043d3825c10f8e08f043cb823c10f8a0a5042e2825410b4a095042e2823410b2a08d042d1821e4c10f16087a3042c982162c10b0e085f6073029f703980cf5812c057ec0d602bde06b025fb03781af681ac097ec0da06bee067013ef033809f2811404bd40ca045da065012f981cfac0d7ce067e5032fb02d812fd816c0a76c0a604bf605f02ddf02d812f881840a3c40a204dc2051026f1028813f0814409f4409e04da6043960438e0438a043f603b019fb01f80eff01d80cfd80f4077f80f4077c4082031e2031014c101880a7880c405b0406202d,0x788076607440722070d06eb06c906a7068506630641061f05fd05db05b905970582056d05580543052e0519050404e304c204a10480045f043e041d03fc03db03ba0399037803570342032d0318030302e202c102a0027f025e023d021c01fb01da01b9019801840170015c01480127010600e600c500a500840063004200210000) else (0x7d82fc1777e0bb059fd82f41777a0bb055de82ec1677e0bd05df88304163e20b1054e082c4153e20b1056e082c415b620ad054f882c415f820b1057d882bc153620af056f08284133820a104cd082741334209f04cef827c11fbe09f04bdf827c12f3e097047ee82f413bba09d046ee827412b7a09d04ace825411bb40ba04f027012408adb05ddd822f6c12776093db04fdd827e7c1173e093db04edd8276741173a0939f04ee9824ecc1272e09395049e802c014008e046022344163a20a1b1050e88236c411b4208dd1047d8823e8411f1e08dcf057823ebc13e08fcf047821ebc11e087cd0568236b413a08d,0x76f074d072b070906e706c506a30681065f063d061b05f905d705b505930571054f052d050b04e904c704a504830461043f041d03fb03d903b70395034c03370322030d02f802e302ce02b902a4028f027a02650250023b0226021101fc01e7019e01890174015f014a01350120010b00f600e100cc00aa00880066004400220000)))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then (0x70832413209604a02200316106701b80bc050027811801dfc0ce04001fc0ec06e02f014009e04601f003bfc1dc0c105802bc14c08e0176a83241700b504c8258110018f907882e01520a604400a2a010c0840145b0218108036ec06e03401880c004601300815206d83540e405a02a014c084012fe05b02000fe07602f013c07003701780a402d4105182000f2059fa05f02f01760b205553019807d03601840a004d0220033fc1e20ec0740340160070ff078828c14202ea303180ac048023810804e0069402a00d003801a80c00520058b816807401e00e0048015c20d806b83541a00a0030017c0bb7807c03dc1ae0b704001e40e806801c6c02dc14009904a0220031e20c905482981480880147c83c41c20d806b834019209904b8180091b00b505482801320940440063901a80cc064021008802400a0030012e00f004001fc0e206802780c2e00f004001f40e206802680c2e00f004001f40e206802801340610007883b01a00b003c81a4053b00d70680324188088024011fcc1a60b3fb07982cfec1e60d3f507982cfec1ea0f3f707a83cfb41d60cbfb07683afa41ce0a7e9073831fdc1d20e7ef074839fd41ca0a5f50768397a41ca0a5e90728317d41d20e5ed0748397cc1d7e60e7eb073f98397ec1ba0dbdd06d832f741b60d3df06e836fc41a20c9e106883274419a0c9d10678327ec1760abfb05d82ceec1660ab,0x100f0fb90f550ebe0e5b0df80da20d730d440ce10c700bd90b9c0b530ae20a8c0a5009ec0988093108c1084307ed0797070d06aa062e05ca056604f50491042e040c03ea03c803a6038403620340031e02fc02da02b80296027402520230020e01ec01ca01b501a0018b017601540132011000ee00cc00aa00880066004400220000) else (0x14003f81c408203e01e00e0041f20d705c028013208800c005ff817e0b6055829c13c03efc07803901980bc05802b414808c03600b3601aa0b8050026411008500c6e030415a0a004e82500396808403a01100780380120050018009fc0fa07b033019008402200f007002400ae406a03301900b404201d008803c01c009002bc41dc0e807083041600708003fc1e60ee06d835c0fd40060020008203e01e00e2fc0f1077837c15e08003f81d80bc03eff07883841b00d70500182d811a08602600db541700a004c8258110018a381080440120050018009e00ae04001c40d805002780f806002f0134001c20de06803241400990304001c20d806a834018a0a004a8182500a80340144070030014809bc414604101f80df5c1920b70548280132018a001e40c204101f00f00537c07a837410007d0388134082035be03f010007d03a017009a041016d501a80b403a01600ac04401e00e0048015580a803e81a009a03c01c00d405a0290045be2c98278138061010dbe2c9827813801e00e4a40a00300100038018008da06082fc16e09c049022ad015007403400f007003501800b40520140045a02a00e806801e00e006a0300148090028008d604302100ad5c08604200bb3810c084027700218108060ff06c035c1a40c604b015bb019a0bc05802b414802ca603300fa07102e014009a0440067602f01600a80520230058028cf064829812c088043801b5010c08402a66021810804cb40430210069fe0f105f02c015e0a604700bbf01800b401e80774019a0ad054828011c088c9063821c0ac04ec004302100815808604200b2c80e406a033019008403a01a00cc0440129981c80d40660320108045fe0da06082fc1380920457603001780b0052023008002cff06082f01700b00500103401600a00458222820ae03700f806002f013003a8209c02e00f004001d00a0032980cc05401b00b805002200a0019fc0ce04001fc0ec07102f014009e04601f003bd01e60dc06d83601aa09402a45c0e406a0330190084022,0x173516d1166e1618158e152b14d5145913d0133a12e4128d123611b81162112610d010790fef0f8b0f1a0eb60e7a0e240dcd0d5c0ceb0c610bd70b8b0b3f0ae80a9209fb09640935090608d708a8085207fc078b072806d206a30674064505e205a60550051404e504b6042c03d5037f031c02c6028a022601c2015100ba00570000)) else (if page < 22 then (0x8b84358103e1f807735a010c0840030012758400101f80e006e835019805cd405a027012a08402a80d682050018008001c00c0045f01f808003e81d00c204d01e00b6f80fc04001f40e8061026810405b0007f83c41d80cf05801c3f819c08003f81d80bc050027811807c02fa0030010007f02080e005e020a281080440120050018009e20c905c02a414c0289602b00fa04d01e00c005a024bf03f810007f03d01d80bc02fbb05b82c015e0ad053023805d40060020008203801a80b4041c80b4054029414408401a80a7f018008003e81e40d805c02080d4060020e605702a014e0a204300bc0532805401a007003501680a4011f80ec06002d01600ad052027011803c0164001e20ec074034015a070fa03f01ec0e406a03301900b404201d008af607203501980c80420115041f008003c81d80e806801c5041c00df04001fc0c205c0280083f607f03efe02d010007d03a01b00b803c01c00d4048014a001fc0fa071030810406e035e605b02a014e0a204300dc0537107e02000fa07403601700797007802000e206c03401400834105b01d807c03801b809802d4006001f408203e01c00c0041fe0f1074034016007d03801b409bdc0be05e02c015e0ad055029005c02cee05f02c015e0aa04680ba800c004001f408203801680828007f03e81c408203801b80d404153021008802400a0030013a01b00c906303100912805401a007003701780a401115021008802400a0030013681820bf057827012408abe03f016a08003e81b00b8035012de410004101f00f00700300107883841bc0d80608183741aa06102ef1707903a81cc065a2035419206402a012008a0420026002a010004101e00e006e03001780a4048008d006082bc13e08c04464831815e0a604b021c00df80e006e83681a809c03e8156020f107482f01600ad0520230059aa0bc05c02d41640a401a5e02d41640a9052026410a034ec05d82c015a0a404600b2680b403e81e407803501480900299a0c90520250110085b803c010007103581a00a0030,0x175017381720170916ca16a5165c160615af153e14cd147613ec1388133112e81284122011bd115910f6106c10090fa50f1b0ec40e3a0de30d7f0d0e0ceb0c540bf00b8d0b290ac50a6109fd098d091008ba085607e5078e074506e1068a063405c3055f051604e704a8043703a003570301029e022d01d70174011e00ad00640000) else (if page < 23 then (0x998108044012005001800925021008802400a0030012520e403a01b00d00650220092f20e403a01b00d006502200925209e02f00f804001f00b003af209e02f00f804001f00b003a8209e02f00f804001f00b003af209c02e00f004001d00a0032180a004601800980400160070030010007b8814006002000700300112d02800c004000e0060022f2050018008001c00c0045f40a00300100038018008b8821808c02600b003801000794821808c02600b0038010007b0821808c02600b0038010007a7821808c02600b00380100079b821808c02600b0038010007a6821808c02600b0038010007bc821808c02600b0038010007be821808c02600b0038010007a0821808c02600b003801000794821008802400a003001000586840906903400a4050ee071e0bc01e71c36505800c36419d829804d9d0c4414002098449907601b310169825002969023801d5f012408a009002ac915a4124012ad008a04200280095a0114086005001bb51d041e4072e8071707501ab8b1bb41c8064c9862105d02d8074036bd05bf051008af316f4144022ba05a7051008ade169c13c01eb7859304e0072d315f413801cc9862305d00eb1217ec168034c445f905a00d2fd174415802cd8e0da02d6ef0700183b583f80fddac1f807cd8c69fd3c677c98625c94623c445fbc405f9c205e9bf05d1b4857d9d44c393045d,0xfcc0f750f1e0eba0e560df20d8e0d2a0cc60c3c0be50b8e0b370ae00a7c0a1809b4095008ec0888082407c0075c06f806ac067b064a061905e805b605850561052204f004b104720440040e03dc0390035e032c02fa02c8029602640232020001ce019c01770152012d010800f000d800c000a80090007800600048003000180000) else (0x3841ba0d403e81740a97807c02000fe07903a01a006e035bc03e010007903b01d00d0019bc03e010007d03c81d80d0035014cd016807d03c80f006a02d0148053941b00d006482a41100850245301ba0cc03e81b00a004d02200b6f80fc06e82000fa0740388134079c20db06c035c1aa0d005001836819c0c105f827012408f045021b3817e0ae047822810c00ea703380fe06e02b814009e0460075f02f41700b705a829812c09501b7c03c01b00d0064831016a0a8052822010a0680247c03c01c80d806803241880a804401a0091d20e505e02c015a0a404600b3601820b5050026411008500c4a015006801c00dc060029003f0835c1920b804c8220030017fa07203501980c805a02100f406a02200f00480154e06701b80a0046005df01f808003e81d00d805c01a8077a41ca0d806a834818809402a5181ae0c90330158090047021001b681660ab04f027012408afc05b02d00f207501b7e02d00f2075009d3819c06e028011808600ee106e83541820bf0578248115ae0c905c028013208804380635c1920b70530238110087d7063029813e088043801ade164c13c09c9b02d80fe07601c00dc05e02900b6c035c19e0c90620220091c008d04281c40da060c985bd05d0288074022d806b830416e09904400630416e0b005782a41480880146c035419a0c90630220091a00b0056828013a08e04450018008002080f006e0300107f83d81760b805b82d412c036a603300d805c028013408802d9402a00d004101b80bc052008fc04302100f9fc08604201fa9c108028013cc825c108017808304102079f107481a6380e406a033019009c042017008803c00f005001ade07203501980c80420115140e406a03301900840229f81c80d406603201080452503901a80cc064021008a380b404e01d00b803c01c009003c0140068c02d013007402c00f007002400d0050012f605a01d007803801200551c0b403a00f007002400a92816807401e00e00480151502d00e803c01c009002af60420110048014006002564084022009002800c004,0x178e174516d4167015ff158e152b14ba144913e61376132012af123f119b111110ae104b0fe70f840ee10e970e260dc30d520cfc0cb30c770c200bbd0b5a0b040aae0a7c0a0b09b5096c092008ca0867081107bb075706f40690062c05fd05ce059f05700540051e047a042303cc0375031e0294020a01b3015c010500ae00570000)))) else (if page < 26 then (if page < 25 then (0x51819208702b012008e042013cf026812c08403a011007803801200500180097c07e02000fe07d036017007602ded06002b40e206d0206a8324148099046022010bfc0ee06002d81600af053027811c07f01b80bb7c1b00d706803241880970440123b01b80d0066832410a04ca603300e205c028013408802dec06d02c015a0a404f027012408c04500b3541920ad0548250110085dc05e02d414009d042ca015a0a504281a007003001480231015a0a904a0230110085b24092045021002400a0025f01f808003f81f40e805b02a80f3f81f40f604201d008803c01c009002800c004fc06b03300e206d02b6803241600ad050023810b6c0a803f81d80d003801b80bc0520160047803b817c0b005302380e002eae05401fc0dc06801c00dc06002f0148038011780b0056829011807d03681376603701af083601a00c105e82e415a09204782280c17e07f037c10007f03b013c06e02fa703380fe05e028013c08c02fe106f833c17409c049022b4019a0c9058028011c085e106f81fc0bf7e07f03bc10007f03b017806e02fbf03f810007f03b017809e037017d3019807d03a81b00a004d02200f40197007801fc0f2071034013c061f80f804081fc0e34e06701fc0a004f025011801d0007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea07383981c80e307103801be0de06e036c1b40d906b83581aa0d406983481980cb06501a57c07e02000fa079036017006a02dd806a834818809403e81e40ea054ee070835c19e0c9047013af00f804001fc0fa07903400dc06bb40c105e82b413c09c049022ae00f004001f40e206802800b7180cc04e024011c084022009002800c004d606082e40ac03400c6b030417205601b0063041720ae01a00b8031820b901b00d0031fc0df06d035811e08702f7a03841b00d506202d413a054e106a830416a09d0467e035015007903a80a3f01e008103f81e6f00f804001e40e806802b80e3841aa0bc05a828013a08ce406a033010805a029012808802400a0035101aa08503201500900450215e01f00b903f81f40f207603400d6c90248114086009002800df80f807203701b00d506202d012807402a5e01f00b904001f40f207603400d7f01f00e406a02f01700b505202500e8034ce05f829c11e08a0436202900c805402401140840340140094044004,0x1ac71a6319cd195c191318bd182617b6176016fc1672161c15d31562150c14b3144213ac1363130d12831220118911261103107910080fa40f4e0ef80ec90e580de70d690d050cc90c650a6d09fc098c093608c5086207fe0774072b06e20699065d060705a4055b051204d60472041c0393032f02be026501db016a00e000970000) else (0x10007883ac1a00b005782b40e1d00d706803241880880244001e20ec05802bc15608f0387883b41d20c105e02c015e0ad052028011e08c02000b3cc1b80d806a8310128054ff07883041700af0500102f20c0040010407c03c01c4d816c07f03c8104070037013005a500b7057829c0d003801800a40110007f83e41dc0e106b82f80fd29042011006a02900a0030010005b604301d808c03e01c00dc04c016007002000f0007f83041780af0500103e81ec0f407983481654e08401b809e000ff06d03041780b0050027012408a0205901c80d4066032010807403601980880257007801f40e206e0340086b404a015008a03400e005e02d0148084015e20e106082f81780b00500103e41c20d806803041520a004902280c00408003841b00d006082e01600a004902280c0040ff070836019e0c10500183f01c20dd06d035019809c03efc83841bc0d00608280132060b260e00428180045cc0df063825c11e0850237403041700a90520220051e20c905c02a41480880147c83c41b00c90620220091a80b403e81e40ebfc0fc07d837c1740ab03f81f7b81b60d0067831811c04eec06d834019a0c40460132500a803400d40600290130022000f907083701a00990304001b40c105e02bc14009c04902280815a01140290050026000e106c035419a0a00307e037419a07d02ef802b010007d03881a00a00410168090019d40ba05782b01560a204500be6c0b603b015c07c03801b80bc00f9e0c905802bc14008c0445f81fc07f03e81d80dc05e01f4001fc0e106c032418a0c105c82bc15a08804281800bc0400167083741a807d02ee201900a8048022810804401200500180092805401a006e030014806400fae0c905b82bc110087bc05a02c015a0aa054028812a08c01a80b0053c502a8137a41680ac05402941440248003841b00d706802f41740a004902280c1b00d0066832418c0880428123f01ba0da064831415009c04280a2000fc06e83681a80cc06082f81600a002a81340812805401a006e02f0148066000dd06d03041700af05002481140408003841b00d706782800c14e06701b80bc050027809c00ff00f004001e40e807103601a00ae05001c00c2fc0fe04001fc0fa06e02f00ec05faa0c90588290132085,0x19c1195d190718a317f2179c174616ef167e160d15a9153814a1144a140113d2134712bd126611d9117610ec10540ffe0f9b0f380ef90ea30e4d0df70da10d650d020cac0c560bf20b9b0b1d0ade0a870a4b09c1095e08ed089708330767072b06a1063d05f4055d053a04e4045903f6038602e1028a020c01b5015100ba00490000)) else (if page < 27 then (0x1c80d4066032013c09a04b02100e804401e00e00480153605b00ec07003701a80bc04c016be82b00fa04d01e00c005a024f406c035c1aa0c7062025c1280549402d015007401e00e006002a0120050012500a803c81a006e02f0148023d01b60d806a8310128054d706a833c19a0c904c81228208402681100480140040017a01ae0cf0648264091fc0c005f82f415c09e01f5f81fc08003f81f40e605e01f00de000e106f035c1a00990306783241820af05002301117807c02e410007d03c81a007e03701a809ff81be0dd06b033813c05eb0038010007f030817009e020e406a03301900840330050018009d40ae055828811403b017d702b0150031f1077830015007e018d301e20ed056817009a044018fc838415209904b0220031e00c90600104063f80f807803841b80d806b83401800a00400183f019808003e81d00d805c028013408803c0067083601ae0d506802e815e09c049023c114060fc07c03c01c20dc06c03401800a00400183f01e00e406602f01600ad05202300fa04d0164d01b00b4050026412c08804281d007803801a80c8031d60cb05802bc14c08e0174001fe0fa07b037815e07ebc82780fe04f01f008003e0160076d02e8142099049022bfc1600af055029811c02ea0030010004101d80e006e035a0030010004101e00ec0700378003fc1ec0ee05f02ac13c09c04902280fd64c1a8054ec05e02d41600ad04280b2580b405601d00d803c01c00c005c02400af106782f815e0a601777034019e0c604701fc0c205f9403c41d20c901c00c00520260045922be83601700a004b0220031e20d806483101520880244d016807902a80f007003501200178183c00e1a20c4052025010bac0b604b824811e016ce05701b80bc050027811807c030017809a5c0ae03580f806002f013003a680b403a00f0070024011e7506d03580ac03ba001f40c204101f00f0070030e106482e013209604a0223741a80b404a8248108014a003000fa04101b80c005e02000cff83c41c20d806782800c14006001e40c204101f00e00615a02500a805282280d003801b80c005200acc02600c7141680a8052828806a0298003c41dc0d005f02f41600af05682380e002e,0x19251875180417a0173016a6164215ec1596153214e91493142213cb137512ea1294123011c1116b113c10f3108f10390ffd0f660ecf0e380dae0d170c650c0f0bb80b470afe0aa80a4409e00955093008da0850080707a4073306cd0677060605e105a5055c04d2046e041703d80374031e02c802570201019d011000ee00980000) else (if page < 28 then (0x3fc1e20bb05802bc14c08e0177f83b81760b0057829811c02ea703380c205b028013c09a0460077602c015a0a404601f408203d0167802000e206c034013406002d014808001c008b803c010007103701b00d12805401a0082037014801ffc1e20e106b82640c1c20d505a82a4132018e106b82dc15209900c7f03901bc0c804f021008802400a0030012c80e404201d00d0066022009002800c00486042002e2c0b704c80d803c01800b801a000e106a8334132060b883f01820bd04001f40e806c02e6082f40fa03d9703fc1e20ef05700f806002f013003b7715f41b40a204f027012408a02d008803c01c009002ade15f41b601e00e7a41e3e20d806483181520880247f026412a07e00a8017c41a00cd056828011c0888003841ae0cf06482800c12805401e409204101480900112805401e40d003501800a400be20eb05e02c015e0ad05200b3b51c0ef20a803400e006e030014801f5c1aa0b80500264128088043d0010007f02080f007003701680826c0b603f81d807603801b80d402de00e004081f40f3f00f003e81e40ec071034014006a02d014dc40a004d01680a404000e00460010000c004a703380fe061028013c08c02fa603300fa06b02e013c09a031f606f035c1aa0c904b021c0ade80dc06b835418809402a7f83ac17c0b005782b411c02efc06702000fa07403701b00bc05c028013c08c03c0075181800b3f80f004001f40f407103601a00b805001e00c2d815007f03c81a007003701780a402c008a0040417a08003e81040700300104a41f008003c81d80e806801c50409e04d018008001c00c00478828c013fc0c004001fc0ec06e02f010407c0380180083b01780ad05502900597105401a006a0300148098011a80cc06402d010807403701a80cc04401e00e00480152803400e006a02d01480980113405a01f40e803801a80b40520149402a007003501680a404c008fe06f83581a60ce05f817b300d805c028013408803001000380180089e04d025810807402200f004801a00a0034b015807d03600d405a0290067083740fa05dbc04d01f00b404001f40f207403400f007003701a80a404e0249481840a0030016807401c008,0x18ee188b182817b7174716b01659160215b915701527149e141413f2138e134412d312a4122611721133111d10c7107e10280fd10f6d0f090ea60e8e0e2a0dc70d560ce50ca90c1f0bbb0b8c0b280ac40a610a0b09a808f708d5083e07b4074306df067b065905c205790515046504010390032c02d6024c01c3015f013000640000) else (0x3fc1bc0d706482dc13208702b6002a010006802080e006a02d0148080011a808702a0013f81be07e030817eb4833012404cad20d404901529c0ce03701840b6050027813401d6c05a0268108074036011007801a00a0036102f816809e04201d00880380120050018009fe0f306b835418c09904b015bfc1ec0d706a831812c05f02b6b8300140088043810006a01800aeee2be82880b404201d008803c01ce806c035c1aa0c9051028412408a0247f83c81e20ef072028ba81b40ce06582280b604fff07d83981c80db0516d03381980cb045013c09bfc0f807803040d00600280120081fc0f807803040d006002b0140090040ddc5930510108045fc0f807802c00d006002801200819d8c9a042ce864b0217402e01600a905302901440920457503681980cb045012ba81b40ce0658228095e40da06b034c124052f207503981c80a2a2049022810c084ea06d03381980cb04573035819c0c7043011b5c1aa0c105c026412c088042eb83541700a004c8258110085e806b83541a00cf064828812408a042f403581a00a204381580a804e0244a015006801c00bc052007cc049022810c04c00374035c1a00c906082e016e0990440214091fc0f706b81f80f2077e806b03541a0088043815809c048ac05401b00d003c01c00b40520240060023d81bc0d706a831814e096043815a980fe06601f80fa05c028011005a00c9b01d807c03801b808c02dd00d706a834019208804281232683580ade20e806a83241320880428123a01aa0d006482641100850245f81fc08003f81f40d605e01f00bec982b014409c016008803c01cc460da05d01fc0fa07b0216803041600a204c824811c08c0456a833416a0a9051022810b69c1500a202d00e805002200f6a83341480940440216000f1074034016007d03680b6f80fc04001f40f407402e00b7a01ae0d506202a009e047014001efc0fe03f81f40f206702f00f805fd80d5068033419408c0266ee2be82880fe07d03d810804401e00e7402a013205402601200515007203501980c805a01d00a003c01c,0x1796173316a9167a163e160c15da156914df144913e61383131312a0122311da1184113b10e510750ff80fb90f490f240eff0e8f0e460dfd0db40d780d3c0cf30caa0c470be40b670af70aa00a5709cd09840914088a081a079c074506e206bd065a05f70586052004c704570401039b035202ee028a021a01a9015300d3007d0000))))) else (if page < 34 then (if page < 31 then (if page < 30 then (0xf006002000e2068028013408203801a80b4041da81440920450218084022009002800d9c08003881ac0d0050027813408c0300077f02100fc004ec05e02b41520850164d019a0c405a022010a07402a80f007003501900b77715f414406102f813c08403a0110073d01b80d5064826410a054da06802e8160099047023010bd80dc066832410a04cf00560104063de0c105c02d81520a4047822010a028003ca415c06e01f00c005e029003ca01ac0a805281a00ac03801a80c00117007f83c01de08003881a00a004e0185c415006802080dc052007c105b02c015c0a904f026410a02800c001e5c0ae03700f806e030017803800f50085014001afd836818005a0210102500c005401e40d004001a80bc00f2806002a00d004001c00bc00fdc0be05782b414c08e0177f836817e0b704e0217a01600a9052022006e028013801f541920b7050026410a018bc821808c0370178058010007d706a82801320960428063380e406a033019009c0420030012e816c09e04e021406c006f004281c000dc081440920450218084022009002800de00ae04001c40d005002780f805e026d705c02801320940440063fc1e20b705802bc11c02e014809c00fae0d5050027c13209404400635010a0540036702fc15c08f042c30210027ec0de06c035c126056a081400600200058022680b403a00e006a024009ca01ac0ac05401a00ac03801a8022b00e406a03301900580060025c01e008003881a00a004f017f802b010007103601a00a003c01680900195c07203501980c802e01100480140060027f021c10807e0024b015806b01e00c005a0240067802a0100071034014009a03801a80b4052008d706482801320940438063e01b00c005a02a014009904a0220070018ac05401b00d004101c00d405a0290060023b817c0b0056029811c02e0167202d01500a5051021006a005d8050026412608800c62306d02e80b404201d7302d815c0a80538288108028ea067033019608a0278136000ff07d03b81ae0be03f6002000a004d02080e006a030016808001c008bc82a0108079034011006a02900a002000bf00f707903981ac0b603ce6021c098004,0x18b8182117a1171716e8169f15fa157a152414c11478144913bf135b12dd125f1208117e110d10de109210210fbd0f670f1e0eae0e580df40d9e0d2e0cd80ca90c290bac0b560ad90a760a470a0b09e909a0095608ff088e082b07c7073d06b306770613057c0526049c041203af034c030302b7025401fe01a701100085002f0000) else (0x7f83b81820af04700dc052027ff07b83a81cc0e406b828a500b605702a00d003801800a400f2806b030416c0b105401a00ac03501800a6980cc03781b00b8050027813408e044d605b027812e08502bd602a014a035012d4021808c03801800a404c02400b0038010007ff07883a01c20af0386ee2be836c14404201d008803c01cb883300d805c028013409400c96038015807103001340780300124b82000ff07883b01c00d005801c00c004101b80a7941b00d50680324152088024780330100071035814009e04d02200c00193405a01e40aa04101c00d405a005d405a027012a08401acb015807d02680d406002d0126002d010007402080e006a02d0148080029c0c0e406a03301938183900e406a033019218108023ff077035c19e0c9047013a18108043d805c026412608800c7b03cc1bc0d706a826412c056b6057010407e01fa703380e206b02f014009e04d0075a52be82e81500a204f016807402801100780397c0b0057829811c071037813fa01aa0cf064822010e048e906482a00f206994035015008403c81a00a804101aca01980a804381a009803801ad6016807402c01100780380060026b02d815c056014809fe01800bd05c82d815003801aeb83401920c404c821c091cc0b605702a014e0a204200a7a01aa0cd064826409180080028010407003501800b404000e0060023901980c804f026812c08403a011007803801200574035c1a00c904c821c09140060020008203c01c0026520b403e81d007003501680a4029dc0bb05802bc14c08e0177f83c01de0ce04001c40d005e028013c08c0300077083541700990428062500c105b02c415006801c00d4052008f207303901760af055828ae00ff07803bc10007103401400610007083241820b805802641240880300103001080400024001fe0e106b8340132060ddc57d051016808404101d008804201ca082b414a08503400e00600290047882c405c02ca703fc1e20ef05401780a0046014003b3010804c0027603801780b005202300c002ca804200a00090007083501a00c904c8258124088042018006a01800a6a02100a8004e005102100c0004,0x1887182417ce175d16d21654160b15cf153814ef147c141813a71302129f121511a4115b10f7106d102e0fe20fc00f6a0f480eff0e9c0e600def0d550cf20c9c0c600bef0b8b0b1b0ad20a6f0a1909b6096d08d6083307dd0786071506bf061b05d2055404fe048d040203d3037c02fc028b025c01de01af014c011d006b003c0000)) else (if page < 32 then (0x1c00d8064831011006002b811c00faa0c905c028013208500c6a032418a08502a0132000ff07883b01a00af03850018008003f810407603801a80c3c41aa0c9054026410a07903480a6b010a03a0160078038006f006482a41320850380150059fe0f007403801ac0d506483001600a904c82140f207103481800a003801ac001b40c105e02dc16009c04c8217c41c20d706482dc152099042f903c41de0e607202bc14529060020008203c01c00c0041d00d806b8340192088034811efc0fe04001fc0f206e02f010406f980a804e021409e04b01d00a003c01cec06803381920bc05d82c015a0a004f02140595809c04280b004401e00e001b381760ad055827811e085f106482a013208503c81c40d2054d7064830416e09904a70835c1920c104c82140f207103481537715f414407b025810807402200f0073a01ae0d006482dc15209904281e40d2018a703380fe07702f014009e03f013801e500f005401c00d003801b80c000f0007f83c41d00d706483041320850380120031c00d5064826411008503000d4058029012ea832415a0a404c822010bb00d705b82a41320940440062d0150074034010407003501800b40520140046c03141700a004c822010a018ff05f810407fa80c005602a00f206803081500700350100023a01ae0d0064822010a069022eb83541820b704c822010b0007f83e81ec0de06d030413809204501fb5014e08502a00a004fe008003881a00a004d01800b404000e00450410c04f023009802c008003e60324152099042815009802cdf06c035c1a00c905c02801320880428120031d00e106f835c1920990428120031700b00548290110037013801f76169414409d02100e8045c80d406603201840be05a027810807402200e0048015d00d706683241100850246ef03901a80cc064de810406b9e0c905782b4140088042e002b0100071026810407003501800b4048020d605b027812e085003f802140e005a01d0078039f00f006c03541a00c9054026411808503401233c1920af0568280118088e806c03401920b7050026410a04800c7c03c01d20d806803241880a805282200d0048d806b034019c0c9062022010c0480237002140c0006e905a02b01500a505100d40539c0ae04f023c10b2806a02d81580a80428150070035014ca015c0ac05401a007003501800a400f2806a02d81500850340150082029,0x1b391ac91a731a2a19d3196218f2189c1839174716d61673161d15b9155614e5146813d1136e131812a8125f11e2116210d8105a0fe90f510ec70e710e0e0d770d140ce50c4e0beb0b950b0a0ac10a3709d3097008d90869080607ad06fd06a70668064505ef0558050f04b9042203cc034f02b8023b020c01a9016d00ef00710000) else (if page < 33 then (0xb9054026406c0340145fc1800ae04001b808203e01c00bc04da00c9054026410e07903881a40adaa0c905c02d414009904b67832416809904380d806802ec6054026411008701b00b8051800a803c81a00c204101b80c005e0290047702f81760af056823805de00b405401e40d2034ddc6212be830014405a0200073841920b504c8258031b00a8050026411008703c810407203601a7b03841ae0cf064826410e056b803fc1e00de068033c18c08e04001c40d005001800bef20f004001c40d004d016ff035816c07903bfd03d81e80ea07303901a40b20517f03580f207701bdc01e008003881a009a02dddc57d051016808404101d00880439c0cc03081478019c0cc0300147fc1e20e10678324132060c005401e4072035f106c03501a00cc06483181100840246a83341920c604c8122800c005b02b810007f02080e006c020f107781fc0df820bf05b01fc07fec0d806b8348192096043815b5c1920a604c823810f9c07203501980c804e0030013f819c08003f81d80bc050027811806e02ffe07c03981bc0d806b832416c09904381fc0f2056ad20a20490218109d80c505802b41540a8051023006a02c014f7033817c0b0043813806c02eae053019806c02e013808800c004da05d82b013c09c04380b0009920c6057825810e02700356016807402c00f007000c004c485bd0560288058022e106b82f816e0a004f821c03d0007083601a00a002f815c09f4e08701b00a404fae0c906002dc11008702000ba6c09904b821c0ec03e01c00dc065fc0ce04001fc0ec05e028013c08c041017f0837c15c07e02b00bb7715f429c0ce05101fc0a004f026811808403a011007803800ef606f035c192099043815bf81f00e606f032418c0b604c82580fc07902b7f835c19e0c9057813afc0fe07782000fe057027810406fac0bf05b025c10a057f006602000e206802e014009a044016c001c20d806803041520990428180081e20d8068032418808803c81a4053c20df06d032416009f04c8214031b40bb0560278138085016001ae00f006b032414008804282000fe07903401580a002c014f0837c1ac0c904c825010a05700c7403841920c1054826410a0480146b02d812e092047815c06e007,0x1968191f18a1183117db17781715168b163515ec1586153d14b31450139e1347130b129b125f120811951166112a10d41098101b0fd20f540f250ee90e860e3d0dda0d500cac0c6d0be30b800b100aad0a5709f409a8094508e108a5084207d1074706fe063005da054304fa0489044003c3034502d502650202014300d300630000) else (0xce06602b00a202cd406703300a8051f007483240f2069b260da05a028813c09c0490228069c20c905c0264127ae0c905b82d413209400c5c82dc1320340147083241700b0051026410c084e8068032415009904281800980480147f03c41c20df067830016c0af05301fc06e02ee8070837c1920c005b02d413208603c81a40800189b02d80ec03e01c00dc052019003f8833c1920af0500230111d00e106803241700990428120031c20c905c0264128018ee05f02bc1540a601770837c1ac0c905b026412808501b0063581920a404a022010a0560267f028811408603f001b6396f0b2609f04e7403541a00c905a828013208702400635c1920b5050026410e018fb07903981c80ab0516a83241820b504c8063c015008003881a009e03801b80bc052008f006b02d815c0a804001c40d005602781070417209901a00a3c01820b904c81e40d2034ff07882dc1680a604380d005dfc0bf02080fffc1be0d706482dc16a09904380d80318c0a804c822010e04101b00c7f818c0a804c822010e04101f80a3fc1e20bb057829811c02eb260da05d82d814409e04e00da8204f02680c005a0200070023c41a00af0500230110087cc056027011a087ff07882f815e0a604700bb6016a09904b0220082021e106482d415009904381d80d004101c00dc05e029010d401a00a004f01c00dc06002f0148080018008fe06f836819c09904b821c0bdd80bc056829014202cf005402000e2068027810406e02f01480237716941500a202d00e805001eff07083681a00af056829813c08e044021c05dfe0bb05782b414c08e017780338100071034017809e046017dbc06a02d013c09c04a821c0aa0120056c02d414009904b0220031fc0c004001fc0ec05e027810407002f01062505d00eb0882d006988c1740b601d00db741980ac046821c019b00c0050026411008703c8100072029f106c03401920c604401e40d2029f405e02d41640a404c80d2f20fe04001fc0f407602f00fbc41d20c9060029c10007f02080e005e0290100022d01580720350198068029012808802400a0035602a0082031a082a00d003801800a404c008,0x1874183817fc17c0174d171116bb167f161c159f1508146413f3139d132d12e4129b121e11bb1172113310b6106010170fce0f440eba0e7e0e280dc50d960d190cb60c460bf00b8a0b260ad00a940a3e09e8093708a0083d07f4076a0704066d061705a7052704d10447042203fd03be037502f80288023201ce012a009300640000)))) else (if page < 36 then (if page < 35 then (0xd606a01e40b2056024fc03601ac0c005b02d015009e04c825011008501c006000fb00b705a82641280880438063601ac0d5064826410a07902b0104072018d606a832413208703c815808203900c5c41fe0c005f82000e206102080e3601a00c905a02a014a0a204402100900350148017b81b60d6068031811c05602778030010007d03881a00a004d02080e006a0300107483601800b6054028013209604401e4070018ad00a804501a00a004f01c00dc06002f014808001800ae006b03500f206002cdc41f008003c81d80e806801c59306b02700ad28054024810c08403c81a008203701a80c3c41ae0c906082a4132085020801f601920c1054826410a07903881a4031e00e0054025c10c08003881a00c204f026810406e029003ff03c01c00a8051022810c07903881a00c204f026810406e02900b78038015008604001c40d006102e013c082037014805800ffe0d706a028013e09902a00bbc01820b904c81fc0f207403801a008203701a801ef00f803f81e40e806802080dc06bfc0f806602d015008504001e40e806802600e006e030014ef83681ac0b604e025c10a056fe07803b01b40ce05d82c01500a404f027011808503c81c40d003801b80c0058029b882a00d003801b80c0052007fe07803381980a804281e40e206802600e006e030014ca41e20d806b834019a0c9060826410a0480130058010007f807803801b00d706803341920a804a022010a0680300123e01e00e906c034019a0c906202a012808804281a0091a20c903801837c1b00d6068032418e0c4047822010c04802364830416e09903c81840b3c00c906281800a804ca003000f206102080dc05f800ae03c81840be04f025810407c038017809a500a803400e0060023f405e02d415209904280d29c14c06c03381980c904281e40e206903081700b6050027813400fd00d406002d413208503c81c40c2054027810406e0300147f835c15e0a004f826700150079034018408203701800bc052024e106482d413203700b801f5c1920b805b8280132094a003000fa07902080e005a020e106b032416a09e04c8214030007d606703300ac051f106482d415209904280a2800c0040010406e0300168077c010c08003881a00a004f02300bc052016003db82bc14e0860340118070030014805801c007ff06f036819e0ba05b8280138099042ed02ec16c09e04e021406c006da06702ec13c09c042813800dae0cf0648310132048f107602f016a0ad04280b3f81e20c905a826410a07e01474035c19209904281840a3c20c905b82d4132096042d9306d03401680b005782801320950440214069ec0e106c035c19e0c904b015b841920b7054026412c08501a00a2d015c0a803f81a009e04101c00d0052007,0x1f541f0b1e4d1dea1d601ce31c721bce1b6b1ac71a30197c193318cf189d181217a217251667158f14d1146e13ca1359129b1238112c10c810170f580e9a0de90dba0d230ccd0c840c2d0b960b4c0af60a1d095f0916088c083607e0077c070c06d0067a0616057f04e8046b040803a5035c030602a3024d01f7015d00fa008a0000) else (0x2e00ff078035c19e0c904702000e20680280138061fe0fa07a03cc1ae0d205950413805c02680f004001d00a78839c1b00d70648220091fc0f107003001740b6054027810c08403c81a00c205c02080e0011e20d806803001500a2050026411008604201e40d006102080dc0314409e04e02181080060026b83541920b705a8264031e20c906002a014009904b021810808003c81640a00380180080031f00e607203601ae0d506483141800b7053026410e08403c81a00c205602080e006001800257027813808704200b8009b00d706a832418a0c005b82a014c09904382000c205602080e0050018d806b83541920c505b829c1400990438158031b00d706a83381980c9062830016e099047821c10808003081580820380148060010005d7064830015009904381e40d206102c80e3c01a80a803c81a40a94006001fc0f204101c00dc060020d7068032418a099043811400bb00d706a834c1a00c906002d81500a004c821c0f203800c70035c1920c005b82a014e08804382000fe06803001040700300100023c019c0cc028f8035019c054028ea02d815009703f81e40d005402080e0060029003e7033016805101a6702000fe07103601a00bc050027811806000e9403d81dc0be05d82dc15e0a804b01a007003601800a4010007b6054025c0fe079034010407003701800a400fb40ce06002b815009e04e024810a08003f81a00bc050027811808203801800b400db40ae04f0270124085017001bd81e20ef07303901760b7057828812c08f01b568078035019c0a804281fc0f206802f01500a00380186b82d41520a004c822010a018f006701fc0f2071034017809e046018003bf81a80ce06002d80fe07903881780a804602080e0061fc0f006d03381760b6054028813c09204502180fe07903881a00bc04f02080e0061e00b6054025c10a07f03c81c00d0041e906c035c1800b4054028013209404401e4070018e906c03001720b4054028013209404401e4070018e106f83601ae0d5064826410a04800c6a03001680ae05402100fe07903401500820380106c035c1a80b705002701320880430210031fc0f004081e4083fc0f804001fc0f207403701a00bc04101b80d6800c004001fc0820380178037601ac0a004f02641100860420150068018f907083241520990428120031b00d606803381920c404402180ac048003f802a010007f03881a00a003801800bc052007f407982f01760b50520250069580a803e81a009a04101c00b405200c0040016d815007603400f807003701780a402c008ff078838014c08e030010407e037b405402540e806801e00e006a0300148090010005d8050026411008703c815008203900c780300100071034013c08203801b80c005e0209403801680a80340180082038002e703300e2051afa0fe07003381800a204001e40ec071030015c0a004d02080e006e0350187803801500790348182800c00400104070035016803f0882e8075840ad20ac0510278138092016008ad814409e04e024811408401b0012d8150076034010407003701780a402c008,0x2322227d222721c3216d20951fbd1f671f111e391d131cbd1bd81b411a28199e195518e4188117c316de16af167315cf159314fc14301399128d122a119310df107c0ff20f410e350db80d140c700bf30b4f0ac50a8909f2098e090408a108170780071d068605fc058c04e8046b03d403630334023f01f60192016d00fa008a0000)) else (if page < 37 then (0x7e03c01c20dd06b83501a00cc064830015208804281e40e807102a0140082035b883e018008604001f40f2074034011808203701a803800f7007e03c01ba0c005a02c015a0a404602000fa07103401400820350187e03c01c80dd06602d01600a904282000e807103401700a004d02080d3e01e00e406e83501980c906002d81680b0054826412e08503c81c40d005902a814009a04101c00d402df80f007203741980c005a02c015208504001f00e206802e014009a04402080e006a030fc07803901ba0cc06483141800b4058021410007403881a00b80500268104071f80f006e82000fa07403881a00a004d02080d7f01d80dd06002d01600ad05202300820350167e03801ae0ce06603241800a9050026410a07903a01c40c00550280104060018fc06e83501980c005e82d013805c01e7e030010c08003e81e40e806c02e011808203c01a80c004c016007001f0016c08003f81f40f204101c00dc06a02600b6b83501a20ce064830013208503c81800b204100c7e03801ae0cc06483001520a004c821410007903a01b00c005c028013c08203000c7e832413207902cff02000fe07603881b80d806802f014007c030d606a82a01320950490228108079034015809a04401a80c00537807c01f40f207603881a006a029f906c030414009904b0220031f20e906c035c1aa0c9062826410e07902b0063601ae0d5064830016c0a8050026410e07902b0120070018f807803601ac0d5068032415009904282000d005602400e006e007c906082d015009904281e40a803900c7003441920a804301e40c004601c00dc02c007e106f83681b00d6064830416c0a8050027013208503f81e40ac04800c6b83241800a804c82140f205402000e4031800a804c82140f206002a0100072018b405401e4072037a104c8180081ae0d4064826410a05401b00d0031ae0c905c02a4140099042815006c018e006b832413208503000d8068018e806b83501a00c905702a014009904281e40b2054024010407003000c7883801ae0c906002c413208503c81640aa04101c7403601ae0d006482c015c0a004c8214090018d806b834019c0b00570280132094046022010a0189403f81e20c905b02d415009904281f80d0041a804301a008c04101b80a402c00e003e002a00fe0790340104070037014808000ff00a803f81e40e806802080dc06a029003eee2be85302800cc0600288100055027813408804202080f8070033018008a520e806c035c1a00c9050026410a048013006001c008003c001e20e8070034015e07e0380183c01ae0d4064830016c0ae047021410007903401840a804101c7803601ae0d406803241800b605802bc15008e044021410007903881a00c20540240104071a80c005b02b815008503c81a00c205402080c3c019c0c005401e40e2068030810406e0300178093c018007f03c81c40d004f02080e006e0300106002d80fe07902080e006e030013008002db00d706783241600af050022010a048ff07d03b81cc0d706382f812e08f04281f808df00f004001fc0f207403881a009e03701a80c2e20a803400e006002f014801fc015008003881a00a004f01c00c005e029003f8035019c0a804281fc0f20680308150070030f006c035c1920a804c825810a0790348150090018d506482901320880428037801b00d7064822010a07103001640a3b00d7067833419208804281235c1920b705a826410a018d806802dc1600a004c823811008500c7803601aa0d006482e416e0a804c823010a0680247d03b81d80eb06502bc15a06a,0x287b277c26bd25d724f223a5228c218d20f6205f1f601ee31dfe1d671cc31bb71b7b1ae41a1919a8194518ae17f01718169b1604151f1495141813dc13ad133d12c01250116b10c710300f8c0ef40e770ded0d630c6e0baf0b3e0a73094d08b60812077b06f1067405dd054604e2044b03b4031002ba023d01da0184010700630000) else (if page < 38 then (0x17c0bc05001f80f806002000fe07d03c81d00d005c02080f007002dbc03e010007f03d81e40e806801f80e3f015808003e81d00b804d02080c005a024fe07c030015008504001e40e80680230104078037014805801df00c004001fc0f2074034010407803801bff03f01f00ec06e83601880c005b02c01500a004c825c11008503e81e40e8068023010405801800b003be01880c005c82d815a0a804c825c11008501c6202d415a094046022010a004fe07c03b01800b605802a010a07d03c81d00d00410147483801b00d706002d81500a004c822010a079034018008c04100c003bc41d20d706a03401920c0054028013208503e01e40c0059023010403000eeb03c41d00d706a032418e0c0054028013208503c81800b20480208063f81e20ce06002d81620ac04001e408203801b80b0052016fe07083601a80c9054026412808503c81a00a804101c0063f81f80f807883b019c0c005b02a014808c04281f40f2074034017009a04602080e006e02900b003bf019808003e81d00b8050026811008202d8003fc1fc0fd07e03ec1f40f807b83d81e00ef07703b01d60ea07483901c60e207003701b60da06a03301960ca03c41da0ce06602f01600af056829011e08c045013c09a02cfc07403601ae0d006482a014009904282000fa07603a01b00cc06402e014009a04802300e006e03401800b0052018007001f8016c0a804281a00c0046020805801de00d706a032418e0c0050026410a07903001640ac04802080636816e0b304f027012408a019df01f80f007203301600ad052023010007d03a01b00b80410166a033810a054007f6036819c0a404f0270118085016003f38150085014003ea010c06802300e0060029013005801c007fe07e03c01d80da06702a014809e04e023010a07d03c81d00e206802f01700a004602080e006000eec05d82bc15a0a404600b3f81e00ce05401e40e206802f011806002800745c16804201a004800c004fc07802000fa07403881a00b805002080b76816c0b40540278138085034011808203400b003b3016c0a804281a0098046020805801dfe0fc07d03e01e00dd06702d81680a804281f40f207403881a00b805a028013408c041018005801dd20e106c03241800b6054028013209603c81040319c0cc042813001fc00ce042818001fa80b605402180d00540230104052016007001fc019c0b605882a010a08003881b00a004101800b0051e00e005b02a010a07903001180820160077e03b01800b405802b414809c046010406a02cd7054026412e0860340118082037014803800fae0d4064831c1800a904c82140f206002c815809004100c7e03b41980c9062830010a07d03c81d00aa050026810406be20d706a032418e0c0054828013208503c81800b20480208063f018008003e81d00d805c02080f8078038f107603a01a00b005782b414808f04601c0059f80f807883b01d00e0068030016008003856805b025c10a07f03c8118082037014805801c00afc06603000fa07903a01c40b805002681100820350187e03c41d00cc06002bc1520a404402140fa07903a01c40d205c028011808804101a805801d79060021810004602080f0070037019803800f3507c030010c08003c81d00d004602080f006e00e003fe03e01980c005a01f40f207403401640aa050026810406e03501800b7f01e00dd066032418a0c005a02a410a07903a01c00b8050020fe033018007d03c81d00d805c028013408804101a80c3f01a80b403c81d40b37007f03c019c0ac04001f40e206802800c3f81f80f8078033816c08003e01e40e807103400d40617c07e02000fa074038817008202db803c019c0ae05602000fa0710340140061f80f006e83001680b005682a411808504001f40e807103401700a004101a80c3fc1f60e607202ec145fe0da06b82bc15a0ab0500270132085,0x2bcd2af42a7629ec29212897274a26b32650259f24ba23c822e22224216620261f9c1d701be21b651a9a1a37196b192f18b2187617ec16ac165615bf156814de143a13bd127d11d9119d116110ca10190f8f0ef80e610da30ce50c1a0b900af90a6f09c8091707f1075906a705c204f7044603fd037202c1025001c500c6007d0000) else (0x9403001680a804001d00d004101c00d405a02900a6002d010007402080e006a02d01480500132907e03e018007f03e81e40e806802e010407002d,0x1d4012f00a50000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2435 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (7032+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7032 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7032 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7032 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7032 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7032 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7032 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7032 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7032 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7032 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7032 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7032 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7032 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7032 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7032 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7032 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7032 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7032 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7032 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7032 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7032 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7032 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7032 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7032 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7032 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7032 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7032 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7032 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7032 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7032 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7032 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7032 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7032 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7032 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7032 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 7032 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 7032 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 7032 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 7032 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 3, refAt (2432+i.val) < 7032 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2435) : refAt (i) < 7032 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_19 : i < 1216
  · by_cases hp0_9 : i < 576
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases hp9_14 : i < 896
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · by_cases hp12_13 : i < 832
            · have h := seedPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases hp14_16 : i < 1024
        · by_cases hp14_15 : i < 960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases hp16_17 : i < 1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases hp19_29 : i < 1856
    · by_cases hp19_24 : i < 1536
      · by_cases hp19_21 : i < 1344
        · by_cases hp19_20 : i < 1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases hp21_22 : i < 1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases hp22_23 : i < 1472
            · have h := seedPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := seedPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
      · by_cases hp24_26 : i < 1664
        · by_cases hp24_25 : i < 1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases hp26_27 : i < 1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · by_cases hp27_28 : i < 1792
            · have h := seedPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases hp29_34 : i < 2176
      · by_cases hp29_31 : i < 1984
        · by_cases hp29_30 : i < 1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases hp31_32 : i < 2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hp32_33 : i < 2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases hp34_36 : i < 2304
        · by_cases hp34_35 : i < 2240
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
        · by_cases hp36_37 : i < 2368
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7032, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2435) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7032, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2435
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4df027084b4419a2076903ae844042391007584078235411b208d7046d81ed40e0206dd058b81e6c10420efc800cc3d0408aa126502308235424c212eb000c8061c19860253060c83adc0f7612430894848ca00330461022a8499425d602ff0233813fc0a060f4102fc8117411aa08d9046b8236c24c204bf047b84bb40652120704ea80cdc11ce0315047180c2c01b20f2d06f880064110a01470076833440ed206c5034d81d7425ee0075026b812b409be04e104a2843e4167e0b3b08808259c240a11c505008048404fe0175053480b7402350075817f82754062a0329019b8036419a2069b03ac81b141be207690375803b40c7e05b9047381714061608e306eb817040c1e060d030d8235411b208d7046d8184c0c320d67027b814f40a72054702a28328c0c561205003a82cec167e07d9059682c1c164200790261843e4220e0939039e83864020e0e0d01efc0b1c14d10079817f8134c0eb609910526812e405a209d6803ac03642602061503148189405fe00ed097b8178c158a075d02f4822140bce05e102df818bc0c8205f7031b817340c0a05f3046c8235c0c76080b071b8440400da006b02eb8242419de05c900fd8084400ea0079030081d6c197a05cf02ea825141402041f02ae80f7c094e05ef031981774186d01fb817f84a94056a02c7016580b440236027d0421807ea19a30885098183f0a028f08f704ea80c2c11c608e709038051c0e4a096d045d831b40a7a051506688296a18db0df90568422ee12da08d9046b813d409ee053d026b80f8609be0c6c80a3c481c11ee09d504738238c061601470442837c406520337006c80bfc08ce05f7027f8140c1e8204550302811840bf2045d046c8235c01d20b6906518276c19e603e1026b812b409be04e102798134c128a08bb07438402412da12ae8743c2214066e00d9071b83c3c240a11ab07c3814ec140108bb846c8235c13aa030b04a2814fc0a6a051509028402414020f8681f0c0bfc06520337006c803a419e60ca304ed83e7c158a05d30442837c40c7e09d5018a816e411ce05c501858238c0bc2062f0320818dc1bae05c102f98186c0fe20d67029e814e40a8e05450312849bc0c56120501f0834bc024e02850163809f4056a02bb012c80974118a0ea9045d8027a1a5f0a69008d83fdc0216086f07f940f860c5205e302f38173411b208d7046d8202c1c6e0f8306778175c121205c901f08130c128a0a01020f8154c1e3a10e081f0c18640c2a05bf0307818340c76061303018134c132209930304812e40bfe055d01ef80f840c6605dd02f78168a19e711530080833ca16d300e90903823dc13aa08e7047180c2c028e0885019480cdc01b2050307a08115411b208d7027a813dc0a7a053902a28135c095a04df0957848141f0e0945039884024245e0a0104ed806ec15870eed0396428061016041f08e64276e05fe0121015f809fc14d212fd015d4051e1be207c103b481cec12da12af028a814f40f560a5b027a806ec09ae04d2800cc37c411ee12ed019480cdc01b209d501858238c062a08e709038119c09fe050307a08115408c208d9046b8440c0e2e0715039084bd425f2130702a284814003204f7026b812b409be0f8704a28051c037602df877681c4a028f041f046a80bfc1db600e90984822041d0e009f0051800f4078203e701aa80b7c028e1268816fc235405fe0edb007484c240e2a0711035e81b8c0ffe0fe10561831c2003308d5017f83b6c01d21309044081c540e2e0ca307438027c0146003d000c8051c254a02b5056b80b2c05a2083b0421809f416ae01fb816f83f3a028f08d7046c81af40d260b41007483b6c05fe08d5046d8084403f6071302398051c107e0843056d80a14058e0b55013e8276c1186025907d04051e110208d7046c81af40d260b41007481c541db60711037180bfc11aa08db016c809f404b2025d07ac81f7c13b602c701658046c1fee0c3900a38416213b70b05038881b8c1c1a0c61044980b5405ae10a5082c829a405b7085b05b940b66050a02d10144829a41e520e0d05ac801de05b602d9064340066007a0881007481c541db60693038881af40dc602ff03ff83f8409860077095280ad415ae010b007d80b2c106a084304378006418720a0100a2c051413b50077801e803a405fe08d9046b807ec00ee0a01042182b6c141202850163809f41c1a0259012e8224c14e20a15004b8216c25ad0a01844080bfc16d2027d012c8097414020019043583cba16d300e9014280b4416d20ff70630821ac10de0d2e8743c0bfc024e02c5014084bfa15870881007480bfc113a0a4d010883a1c058a02cb016882b0c10d600a3061c809f4007a00190468805042617025d050043f8611020713044e8293410360211074380b1c059201570435821bc1fee0fe08984c4a5c22a61299005144c1e110203290881803a41be20721022a81c5411ee0337006c8275406160315090380bfc08c2045d046c8235c14b604f5026b812b409be04e1065182514260a11ab04b381c24044e01070952829a4024a01270044801d4013d11ab846d848141f0e054908e2814bc23551305845080804239d12f98440803a405fe0503029e8085414b604f502708328c254a02b5056b80b2c05a202dd8421805ac05ba027c897ac1c1c12da12af029e8145414b604f50668c135c19a10f2d817f8236c24c206fd036b81abc0f2e0f8b03dd81ec40e3607630405848ec110a00e9051e83f0c006207350957814540a1e0519082a81e941c8e01bb045c84a94056a0ad7015f80b14059208350435821bc197600a300ab8015c111e0f2c8976c0bfc08ce050307a08118411aa08f70976837c42576032d0190812bc1ace04f7029e814e40a8a0ca309778221401aa12f5007684be40efa1301098280c44260e090d047d823fc14c604d301088250c254a0ec500868041c259a005901d783dea260f069f03648221411b208d703f88236c060e034f01a3801ac25f60cb503b7832f4167e04cd085d82512260b0e9903aa80c542609) (ReplayFast.packedGroup 3 0xc0312a506748047401be001100b180b1c02b60fd3015e4178e05fe121d08ef80044058e05bf870280af20b7307a503e6806ec05fe0453097081cd411d607630954831b20a7f073503d281f3405fe07cb08c58051e03fe0abb016784b52003312ab022a8499408c2045d02fe8183c24c204bf047b84b6425d20f4102818119c0032082d041384adc259e12d306f880354030e0075017f801e40622106b087a83af4064204af09798359c09ee053902a28328c188e12b900a38129e224a02dd816382932028f12cf04138235411b6072f039d81c9c104a0abf063a81c8a00f312b706f884b3c1062082f04138140c11b208f7074c8239c062a08e301858248412ce0545029f8296c09ae))
def a0 : List (Nat × Nat) := [(12,0x35c1a80c9063830014009904281e40c005902b0120082018), (58,0xfc06702140f800f), (59,0x14e06701fc0f605002780fc04e007), (60,0x1e20e906c035c1a00ce06483001680a8050026410a08003a01a00c004602080e003000f), (162,0x117035813c09603a00f007002400a), (163,0x1f80f007203301600ad052023010007d03a01c40d005c028013408202c), (253,0x1f80f806703000fe07d03c81d00d806802e013c08203c01c00c004e007), (364,0xbc83f019c0c004302000fe07d03a01700a004f0230104078038016805801c007), (365,0x5040bc03e010007c02c00e), (366,0x14107e02000fa07402e013408202d), (367,0x3b01b80c90540214098028), (495,0x5f418008002080f8078038), (496,0xec070837c1b40d705802b414809c049023011402c), (595,0x7e030010007d03c81d00b804d02080e005a020), (671,0x7e03c01c80e006602c01500a404601e40e806002e014008202c), (732,0xfc07003301920c506002d016009c04602140f207403001540a0041), (735,0x1bb8afa17c07e028810007f03e81d00d805c021008803c01c), (753,0xddc57d07e030016c0a203f81f40f2074036017008404101c00dc0600260110080038007), (768,0x1bb8afa0fc066030016c0a204302000fa07603a01b00b8050026811808804202080f8070037018009804402000e0038010007), (1117,0x3c41d20e106e03601ae0d0056829014009c04602140c002c), (1261,0x12907e03e018007f03e81e40e806802e0104078038), (1280,0x2500f607702ec16e0af05402580d003801b00c0052007), (1377,0x3b01b80c9056021409802c), (1460,0x1f80f107483841b80d806b83501a00c9063830016e0a8050026410a07d03c81d00c004101a80b0052018), (1590,0x7e03b01800b405802b414809c04601f408202c), (1640,0x6002d015008003a01a008203801a80b4052014), (1687,0x14006002b010a08003f810407803801a80c0058006), (1942,0xf107303901c00d706a03381920c005a02a014809c04c823010a07d03c81d00d006002c8104070014), (2422,0x1f80f107483601ae0d4068032418e0c005b02a014009904281f40f2074030010403000e), (2434,0x6702000fe07d03881a00bc04f02300c005a00e), (2437,0x11703f81e40ee0720350190084022)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55587a08242c0c5608f70490818540ba6060506f8818fc05fe064102b4818dc01b203ff02f380cb40b7a05e5030f817340c0605c502fa817ec0be6060f03068186c11b6063b0309818bc0b5204b30255818641ace0609029e814e40c4a0d3101ce818a41e6e040d01e38103c074203a301b680dbc074e05df0269817740bd205c902f78391c0b9e05d704ca8264c0aaa063902ff818cc0b6505a982fd8183c0c1a0613031a816a4081a04d304c88263c097905a98317823dc1242061502e9818141be2063f017f81904065a05bd0301817140bea05f3030d8235c11b6063b02f580e6418a6039f06e4814f40a6a0623094880e840746036f01d38391c14b6062902ef817240bde05cf02eb8135c09c204a507218185c0c1205ff02da816a40bba09bf031c4242e1be202ff02a08151c03fe0a5b026b8138409a6094f01cc81cbc0e4e073b00808097c0d670217092f4164e05fe07f1027a814f402921083039881c1c0d2e06e7036081cac0e4e073b00c384b8c2396025f052f809f413be028306784052609ea053d045d810341a6100c5800c833bc1e5a08f7025f811b411d6044702288203c11d209d5019d83af401b2056901ff8114c11ca0c6900fe80bfc1e8208d70930835440a160d4f04cc826b413560ca300628136c097a099102698253c0292091104858164c01da06b303d081e9c0ede074500c3808040db700fd095241ace01da02ff03598210c114a011b076181c7402420f7a8359c0bfc25c2101100c381ef20b27045104728111c11d6059303d381cb414f2020306984164e08a208e50223823ac1a8e0df902c94052609b60c31023f805241c99059386a88114411ca044704758114c24360d47039881c1c0e6e0187060c40316097e1261017f83cb41a9e0ca306a880cb423ae00c502c981e840f4e018709614164e23ae02ff093081acc25c100c5825f8498405fe0f2d06a78328c065a08d9046b8164c018a06a303d381dbc0e26079f073b81cb4196a0961085381d12018b11d706a880bfc0fe21261059c81acc0db6073704b0803120db702ff00ff8306415760961012280b3c048e023b037381c9c17e202bd00ad8054c17ba00df0077822c4166906b380c384b4c150100c5846c8235c11b606ff036d81e640d660ec3069081ef40f66077903a782d0400a20f7b03ef803f40242015d0063848b401890c19817f807fc15760245016780a44048e023b05f880af404fa015b00a9844d41ef600df04098226411620833041a801b4156e00b507a5839c21673071d00ff84aca0b270ca306a880bfc1e5a08d5046c8235c24c204bf047b82484104e059303d081e9c0ede07130396838d4030e114905ee81374057e04bd096a82644040604d3059bc10340731059388eb8328c1aa202ff019683cb40fe2126105408164c0e0e0737039781b9c0e4e01ff055d80914059e0247011d82fc402b6015305ee8037c01de013f059ac20d41e7600ff055b42a0623ae02ff046a84984030e0253060c83adc0f5a07bd092183e042466015d011d83cba0b2711d7017f8236411ae08db00a381bfc0db60799035983b0c1a42071d03d981de423720b4105ee81f7c0fa60121015f805741e2a12d507bb8368c18a50207816782aea03fb0f41046a8236411ae08db0930812fc0e3e0701036e82c5c0f3606b503df81dec0f52088505a08371c030e0b0503ef8395c167e0b3b08e582f740faa027f011d829941e2a04dd02c9809f40a160d4f03e8833cc0ab2025b04cd82664037a0a8101188416c097a0b3900fe8081c0e720991059b8134c166a040d07d3834c41b32096106ad81d4218d308f7075e815a4097e09d5006c80ffc06760f410796849841f1607bb03e681c6c0f4a077700c380bfc110a01bb08e582f7415ea07cf009080afc04fe015d011d8293404fa073502ac8271c24760c69090d81d3401fa0a69008e83e0e01e208350421834d618a601528634c1cd40f9e08d7046c81abc0dae0b4104ea81ddc0f4a0797037e82c6c06760321046d81ec4246e1055029483ddc02360ab700788040c18d20d3101cf814f41a690f77841a8054c02b20c53009f8103c1a6f0d37082c43cbe03fe023987bb808e2138f07cb09058271a1e5b09870932433be097e08f70235835b424c9080f8930812fc11ee0dd508e08294c1aa2128f04078262c234a046d023582fd411d604470472823a40a12033b075e8036406c60cef04218475c09b60c89027b80c1419e60ca3078e803a415ae011b016383cb404020a4d03d343cb61e3a0cf3042183a1c1bf10f1d83b2822940eb50e87856b849bc0406021303d3437e60e6e08a50396433ce0fa208a503d4433be11ca044704c584984251e0d51025f833bc05fe0d4f065184a4c2586127303ad84a140e590cef81968262c24c204bf03df81f440ece07a90181849dc1a9d080f8930823dc2382128f025f837541aa207bb03e681f2c0ec6120b040782eec08a6044703d28324e0376129c8407c23dc097e0dd503e58482c0f76126108e084a3c1aa212650649849b20b7308f707d1835b424d900198930823dc08ba0461022a849942556001904238243c122a091b04ad8257c1f1607bb03e681ec40e36080b017f8221401aa05b907a08119c13ae04ff040781cd4224a0e7d009082f74247d080f83f8823dc101e071b006a8221424c207cd017f81eec030e0f8b040581fc411ee076300748046c02420c67018380c541e5909d7806a81f3405fe07cb04508275c224a0c378122830aa13af07f1039a81804101f03110978418060e6a07cb044283e2c101607cd03b1803a40236012101228319c046205e38101831b20b73071b006a8221424c207cd017f8061c256e0f8b046a8236c097e08f707d1811a420aa07a50229823ac08a208e900dd84b840a7e05b9087a81ddc157e05e3091882f740f9e012108cc82ada0bc70f8b03bb801440f4a07cd017f84b840e6a00d504428202c11ae08d9035781b5c16820797037e82c6c11aa08db013c809bc03ea12a1028c8362c103205e303e7846640c01) (ReplayFast.packedGroup 3 0x555867783cb411ee04bf0236823ac088e04510407823a413aa033b075e803640ad203ff02298239418d201fd07a0803141be212e502c9806ec05fe032d02aa825b40e0e12e703934164e11aa08d9046b834140ede0713071a8472c0f550555847b83cb4097e0019023682394124208270474848dc101e0cef07a083af401b2045304758111c18d200c506f884b94030e11f90228827540676056901ff807f405fe032d02dd817040bfa126102c9816a40aaa0843044e81dc40f6e025f05648477a0b5302ff04428420c0e1a072109778097c1aaa0287013e4155611ee09210413837c405fe0569006c80c84065a0f4102aa81c1c0e5e0727039d8472c25ee0101012f8037c01de027d07f9821ac1a7d))
def a1 : List (Nat × Nat) := [(12,0x1ae0d4064831c18009904281e40c005902b0120082018), (98,0x3c01ae0d4064830014009904281e40c005902b0120082018), (164,0x7883a41c20dc06c035c1a00b505802b41480a004602140c002c), (254,0x1f00e907203841ae0d406803301920c606002d816a0a8052028013209704281f00f206002c8158082038), (259,0xbe83c010007103601a00a0041), (284,0x2e014c06602000e206c03401700a004f026811c088030), (682,0xd706a03381920c6060028013208503c81800b20560240104058018), (713,0x3f81980b6054025c10a0790340130082038), (724,0x1fc0f8078830016c0b005402140fa07903a01a00b804d0220104070031), (732,0x7e03a01c00d706483001520a004c82140f207403881800aa0500240104060018), (753,0xfc06002d01600ad052027011807d03881b408202c), (768,0x1f80f007003001680b004e023010a08003401800a004101c00b0052020), (857,0x7f02000fe07603881b00d005e028013c07c030), (877,0x7e030010007d03a01b00b804101e00e006e02f), (1031,0x35c1a80c906303001520a004c82140f206002c8120082018), (1157,0x7e03c41d20e106e835c1a80d006703301920b6058029014009904601f40f207103401800b8050026810406002c), (1251,0x5c01e00e006c035c19208804282000fa068030016409a030), (1259,0x1f80f007003101800b004e026411808804281e40d00600278104052020), (1435,0x7602d41600ad052027411802c), (1548,0x1f80f807803741980c005b02b815007d03c81d00e206802e014009a04402080e0060029), (1563,0xa083c010007d03881a00a002d), (1588,0xe9070035c1a80cc06483001500a4050026412808c04281e40c00590240110082018), (1609,0x1f80cc06001f40f207403881540a004d022010406a030), (1655,0x1d00d706a032418c0c004c82140f206002c8120082018), (1657,0xfc07803300f8051), (1690,0x14c06602f01600ad05202300fa05c028013408800c), (1691,0xddc57d0a0030014408002d010808203c01c00dc044021), (1788,0xf006602b00a202c), (1859,0x3f01e00dd06603001680b0056829011808003e81e40b804101a80c0058020), (1934,0xf006602d00a2034), (1942,0x6b83501a20c9060026410a0790300164082018), (1943,0x2e014c06602000fa07103401700a004f026811c088030), (1985,0x14c06602c015a0a404601f40b804d022010407a021)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76b01fa80fcc17ba023b04e481e04088e114307d1410260f16033f0387807d4110e078d017e81e241316078503f8836dc248a08f703ab8414408120447047f83e8c2222078304508484c0e82051306518130c0a22072904b0824841212059f0473846da0b3f072904b0823fc0eae078b03878221c0f1a08d9046b8236c11ee0a830185825142592036b063c8326c046200f7055e4144e09ea056506a74102620a2078b0387807d4110e07f106db8202c0f1a02fd03c0806ec03fe08a5053e808c40e5202cf011d823f418ce02b5076b82f7401ee074103b5825841f220be1053c40cfe0f1a078b017e81e2413161245047b8470414a611a505fa81d5c0ed60d4f06518144c166a044707d18133409861111027e81e0c11420511039480cfc08110511817e830ac0402059e8204c1e2c0f0608a1047f81d5c0f1a02fd03c48491411b208d7046d81ca412d20a1f072a8137419da0c7902888391c0aa20beb043e81d04225a128104a280e7c0812097504bd80ad4059e02d106fa830bc1c87021d02be42fae0aa2072903c581e0c114207f106db820840f1a02fd046a8235c04621217016780ad4057a00f702b580e7c2502074105f58086c0a66057c8676c25a415a200f7077b42cd60eae078b03c681e0404660a7d059a81ca215c708fd00fe429f603fe02fd082d8167e059e0c348289c1d5c11ee0bf503c681e2c05fa050907dd83e8c1ada046903c08475c11d608e500ff808cc0a260c6f0164830d20a27078d03c581e0403fe072904b4829e20467094f007b849aa003308d9046b8236c24c204bf047b80064026a01a9009e80684026e013b079683adc0f7e07bb04af808cc1be207c102cf81c5c110a00d50972823a4062208e7018a8238c0616128f03af83f0c0e62096d062d84abc0a2605150287814640f42129106c2813d409ee08bb02ca8135c09be04db0237848bc0a9a094507c381174094604ad03b980dac1c8e0c9b01df8272e12f60ce482cfc4984034207bf017f83adc027a01a9047b8470414a6128f03af81dcc01a200e9097b819dc07fa0a7d05718017c24cd023380d081eec12be126103df80bfc1d6e01a90796804dc027a0133046a81fc4097e08f703de82b240e2e00d506a981e8411fe023302238136c08aa0c890237813dc0aca0ca302cf8272c0622106b087a83af4060e032d03b984bcc069e12330398820a4195d09cb838b803540f7a0d51093081efc05fe0eb7025f823dc251e075f074c84b0c11ce073107c981a0c0e920911090a84192046701a10099806a4027a0137056481c5c0f760eb7046a84b4c046603110835843d4065a12b48119c0684027a0137075b849840f7e02ff06a881ef4026601a9056481c5c01aa07ad090981d241aa607a1047f81eec12be0f2d009d812fc11ee128f03af803a40466032904ea80cdc11ce031501f683f0c1a9e07310651825840d0700e90937849ec04060abc8119c4b4c0f5a0717006a81ef41aa20eb7046a823dc0ee60f8109198048404760bdb0534808cc139603ff0341808740f82056706764354e0e2e00d503de835440f76095f093081efc05fe0eb70796812fc11ee01ff055d808ec1f020bdd01948481c248603370947849c407da0d4e8564c1ef41aa207bb04af83cb424c204bf047b8470414a6075f006882b2409ee04dd02708136c237a07c08564c1d7c251e07bd06a881efc1946127f047f830c21503095f027b8353c095e0d52800cc4984097e08f7000c80074004a0873000d8008403460eb703df81eec05fe098b04af82a040e2e08850564811b408d604470472823a41e8207a106d1837c40f820cef019484424251e075f07ad803a40e62011b04b68048412420d29071b8209c10120749090d834fa1b470717044281ef4114a01ff08b782aec0ebe023b07c08368607d211268564c1c5c110a126103df80bfc0f760eb7047b8118408aa12d30564837c40f820cef019484424251e075f07ad803a40e62011b047e825b4024e009f0019834fc1506051506adc0c2c15a10d3f80bb81eb40f7e02ff03d0843f415e20c3900a68053c15ad0cef844281dcc16730051090e42b2608aa12d303d6811840e2e088504c5849840f7e02ff075b8235423c207bd08ea848cc2236077303a480ca42212128f03af83d6c01d2116f051e81cc4023607a10019823f412c202450118849ec04060c708540c1eec12be098b0930812fc11ee0bf50564811b41baa08eb0223823940f7a07a1045282a02159307bb04c5823dc097e0bf504af849840f7e02ff03f88115425a60ac90233814140a12050706a8847541a9e0ca3059c823fc18620c69818880d04060d0c3183de81efc05fe128f03af84b0c0e620969094242ce60f7a07bf017f81eec0f420fb3006281cc401e20b35847e80cfc03f90ac9822a84b4c08c207bb04c5823dc097e0bf504af83adc11aa126107d1811a421fa08eb047282a0412e20df107f581f040ee60101012f833a400a20ece8540c1e840f76098b03df835440f7a00c50076803c40a7f073100fec25a41a8d00c580ff80bfc023602450163808c404f2027105f88353a00331261025f823dc00320cef0796811b408a608eb02238239408a200c504238243c1236095b04af81eec0f9a07a500c380bfc037601fd07a081c6c110a00d5030b81cd40a7e11f902aa8481c0ec60c6d02d4c146415ad0555838d80354110a0f8b046a8236c0eee0bdd055f848c4024207cf08cc804720a7f07cb0905814fa03fb07a503e6837540a120d5103e58271c241601ff016784b8425aa07348062c23dc097e00190796811b411d2045104728111c11d60453067784984101e0f4104ea80cec1d7a032d0190803640ad203ff0634807f405fe00c506f884b94030e059300dd8185c0aaa04db06448439c09ee053d02a284bbc0b520a81039381c8c0e76004906d2820ec24390a81897780bfc1a620a8702068103c09a60991025e82a041d8a077d04ed83dea150312f701328368424690617897082934110200ed0421816ce058e011a82aac00640aa9) (ReplayFast.packedGroup 3 0x204c18fc0bfa062f02e08262c0f0a124503068186c0c760613047b8470414a611a50282825c41a4a0dd502f081d5c0bca076b031b83e8c1ada0fab091c8114c11d608e50474811840192025f03c081e0c0c320d67027b817d4124205bb019d817e40bce063300dd822740466032d0254818540b7a0609062882cd40e520409077b8150c0c550b3580798168610360537810883532081305eb02e281e0c0c0a07810301825c41bae05f3046b8174c0e520dc9062983bdc073e0e8b0311814dc074203a301b780e9c0bfe062902e4817bc0b9e05d702d040cfe0f12098b03f8836dc248a078d047b81e2c05fa033f03878221c03ea04090188843d41d7a))
def a2 : List (Nat × Nat) := [(12,0x35c1a80c9060026410a07903001640ac041), (98,0x7e03c01c20d806b83401800a003e81e40e206002c814009a04101e00e0060020), (254,0x7e03c01c80cc05e02b41520a404601f409a02c), (281,0x1f80dd06a03301800bd05a01f40b8035), (415,0x3f01e00d806b83501920c004c82140f20740300120080018), (516,0x10007e83ac0fe07e03c41c20d806b83501920c0054826410a08003f81f40f20740300120080018), (648,0x1f80f003e81e40e206802e014006a02d), (649,0xfc07803a41c20dc06c035c1a00c005002000f2060), (667,0x7e033010007d03a01700a004d02200f005a00c), (671,0xfc07803901a80cc05e02a414808c03e815009a02c), (682,0x1e20e6070030016c0a804702141000790340180082020), (719,0x7e03c01b40cd06483001680af054029013c09904282000e806802e014008002c), (720,0x3f019808003e81d00b8050026811007802d), (724,0xfc07883b41800ad04001f40f205c02080d4060020), (729,0xbe830010004101e00e0060020), (779,0x7e033018008003e81d00b804d022010407002d), (833,0x7e03c01ba0c005a02c015a0a404602000fa07403881a00b805002080d406002c), (1253,0x3d81e80f306902f41760b2), (1342,0x1f80f003e81e40e206802e013406a02d), (1344,0x3f01e00e106e03601ae0d0063830015209904402000c0018), (1380,0xf006b83501920c0054826410a07903401800b20540280118082018), (1393,0x7e03c01c80cc05e02b41520a404281f409a02c), (1434,0x3f019808003e81d00b8050026811006a02d), (1436,0x6002d80fe07902080e006e030014808002c007), (1560,0xfc07803741a80c005a02a411808503c81a00b805902a0140082030), (1588,0x6202d4152099046022010a004), (1654,0xfc07603001680ad054829013808c04281f406a02c), (1655,0x6a030016c07f03c8150082038014808002c007), (1695,0xa083f01a80ce06603000fe07902a0118082035018008001c008), (1705,0xf006b83501920c0054026410a07903401800b20540280134082018), (1709,0xfc07603001680b00568290132095046021407802c), (1744,0x35c1920b705a8280132094), (1745,0x1e00d706a03241800a8050026412808504001f40d00540268104070020), (1825,0xff07d03d81bc0be03f01c40de04f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77908aa81f4a158b00d107a0823dc176a09d108d68257417be08d9046b8236c11120abd077a823a4062a08e30185811b417c60e1702308267c104e12c70965820fc11420fc3056281dc21deb08f7019d82a0c0b250ac587a08236411ae08db047b823a411c6030b023682f8c1c2e094502308267c104e114d096342a86131610e507d5810f41acd09d184ae82f7c11aa08d9046b8236c0e3e0701036e82c5c0f3606b503b381dec0fa207d50442803541b8e01f503ef8395c167e0b3b08e584964245d068982c883c520ce7095d025f823dc07ee03350474819cc22c20d2500d083ada0ce7040904c58235c12de08db046c8257411ee04bf01fb80cd411c60e17041380cdc064208e705ed8498417be128f05da8235413a20133009e80684026e013b033983adc0f7e077303de83b7c06ce0fa9017f80e8416ca0abb061581a24073a073084e8c262c11ae096f046d8236412ba08f701fb80cd411c60e17019b80c84061608e7047482f6c17be0bb508d282fd421ca11110236815340a1204fd07c3812d4095204af06b3813dc0b220b9d021b819d419460aa10261825141d9e09d103b281d540eba076904448032c187a025f08b34274613a20ac503b8822842586039f039342b1611120c99056243b3e06ee0d4584c08261420bd0c998074803442512051101638210c11420dc103db42b16073e072f090b81cea157b08a5093842a860cea11d7055081d9424f2075a8550c475c13a20889093881dbc0f3e121703d54274601a20ec303bc81f4c1f520cf104c8c0a0c22a5067583b381f441112128a8204c4984097e08f704ae82f7c251e0bb507c581eec0f9a077703b18068405fe00cb0074810240e3608850405801440cea098d04c881e94088e0fa30806833141a52027f00538451c04fa032d0058835121323097304c683e2c11ee0bb503bb81c6c00a20885006581f3405fe095d05ef81d8c11aa01bb05508316c13a208270473823ac1322033b023680cb408c212cc8550c22140f9a0735051fc009c25f509d184b9826341f1608f705da81ddc0e360051040581f3412ba0bdf03b1803a405fe08fd062d8209c13220df3015f80234245602b50281807fc04260c530917810dc1ece07ce84c8c25cc131a071b036b823640dfa0ccd059f823dc176a07770357825741e82100d00fa83f94247208e9019d83af4065a043d094f848a20ceb0f8b038d80144110a00cb093081f3405fe07bb00d082354097e08f703e58462c241603f506f981e94047609890223823fc1576046d08888080c08c212b7065e83bb4259a0a8f01968103e0616033a8204c49840f9a04bf047b8257417be0763007482ed40eee00cb017f806841f1608d504b780fdc22c20335019b81f2c11d208e7019680c841112120b08af844441f5207b1095b80fd40f4a098907d18311c08da050707c381184096a04af090b810241856024501488090416ca027d077a820ec015a011e8204c1f3c0832096f07c581ddc1f5207cb0444823540e6a0409040582d9415760f1b033a815fc086e0ef68204c106412de0367077480e840752057f021b82aca07eb01bb019fc07fc025b0abd04e4400660c1e08d503f884984097e08f7000c849141b6e078903c28262c0346018700d080cfc0812070f0405804b4088e11110236840340f06046104108103c0622106b087a83af41506032d03b580fd4069e00510306c2d8c00dd040f847b81e241316070f0223840340fe20db70405849140f1a07570828839c41eb60315018580a4c079700f301e3c21fc147d029383ab823fc0f1a072904b68145415a200f7063c404b6097e126103c28068c030e01a1020481e340f12033f06f881e3c05f2098b0922823dc0f0201bb076780c4420d610f5075e80cb413a2076b01fa8097c0526072901a3804b2052707f106db81c3c00a20781040d8084410fe029306e2809f20527078103f8836dc0e1e080b046a823dc1e820fbb06b683f940f060821044e82d6c02a5012d847b849140f12098b019f837c40f1e040903c081e340f0a01bb0188843d41d7a106b01968274407ea03cb02ef81fc41b6e070f03b58014404be0c99040580be40efe06f10306823540c760729047e825b418b612f304138114415420ac504a780f1c081e03c9026982644132a099307a58369404fa07410168809fc16b210e7015a80aec00de078300fc8082c05260043009682e421e97096d062d8209c065a080b047b847e411aa08db07a08423424720fe5025a82d5c19ca02b507238084c03f20beb829284802158b08f7092280c441d7a078904c5841ac13a210f501fa81ca425e6045304b6823f41be2078f03b58097c0c660637030a81e040e1e02f9032082b140c7e062f03f8836dc0c360c79062982fac0c46062b07a5809f404fe028706aa82f721e970729047e825b4073e0c7904c58316c11ee0311075e80fd40bce106b0196816f421ea05e502dd81e040e1e05cd02fe817040be608d5046b8184c1e82108d0875835b424720fe50254818640f0603a502fc818240c5212de8550c25b411fa098b027b805241f5503cb83f8836dc0e1e076b00288202c0f1a02f901e582a840e520d8f01088353215430051012f8202c05f208d5047e825b418b60c5304138027408c2108d061780b4404fe0aa100374027616ba0b57005f8027405690ecf893081e340f0a078100dd81fc41b6e070f040581e24097e01a300c380684067e0df103c780be41316124503ab841441ce20ecf011983cec1eb60f4b076b831e21eb7098b047b80cec13a20e9887a5c262c11ee08e90185833f409a6053d04c78296a1e7704bf047b809e4201a0f2d847483a621d9f124503ab841441ce207f106db81c3c1016078d03c4837c40f1e02f904c5823dc09ea04f702ca83eac1d320f41047180c2c1d9e0ed78108839321d9f0789045d81ca21ce308f70473823ac198a0e988726c2b4c1a9b02bf061a431e60e5208fd04b680e6217d7098b02a18150417c30fab052d410260f1a0789019f837c40f1e02f9032082b140811) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8d5046c8235c11b60aa107a082b14087e076503aa81da4111200cb012f8326404fa03f902b28333c066a0dcf026b81a3c09be030b03ae846ec12890c99838581d9411aa08d9046b809fc05220bdd04e4830f41c6a120903ae42b1612ba08f70473823ac134a0ebd01fc82f8a087f0aa107a0823dc176a098b03448274412ba0ac5019a80cdc11d208e3018580c842222046d02578333c1ace04f705f1810fc1946099f064c83bde237207d2864cc0344235a08d9046b82af40b260cbd04a2832640ee208a1096182a1c0e4d0c99846c8235c128a08890068846b419320a8708a681c1a158b0aa107a0823dc176a098b03448274412ba043b01fc810f414b604f506e78135c09be04e1065182b141d86) (ReplayFast.packedGroup 0 0x87f08f705da8262c0d1209d108d68257417be))))
def a3 : List (Nat × Nat) := [(12,0x1ae0d4064830013208503c81800b2056), (78,0x3f016c0b504302000fa07603a01b00b804601c00dc06a02600b0038010007), (150,0x7e03c010007d03a01c40d806802e0134078030), (329,0x1f80f106683001680a404e021408002c), (415,0x3f01e008003e81d00e206802e0134078030), (483,0x2d015007403400f007003501680a4028008), (485,0x2d015007d03a01a007003501680a4028008), (506,0x3f01e008003e81d00e206802a8134078030), (516,0x70035c1a80c9060826410a0790300164082018), (519,0x6c028013a09904b022010a018), (543,0xfc07803841b00d706a03241820a804c82140f20740300120082018), (774,0x5402180d004601c00a404c02400b0038010007), (825,0x6b83501920c1054826410a0790300164082018), (826,0xfe07e03e01e00ce05b02d010007c03c81d00d0041), (836,0x3fc1c20d70680304132060), (1224,0x13707c01fc0f2074034010406e035), (1311,0x7e02b010007d03a017009a04101a80c005a029), (1360,0x3a01c20d706483041320850300120082018), (1374,0x3f01e00dd04001f40e80710340134082035), (1378,0x1e00e906c035c1a00c906082a014a09904281a0090018), (1520,0x8003a01c20d706803241400990428180090018), (1525,0x7d03c41d80eb06502bc15a06a), (1596,0x7883b01800bc052021408002c), (1612,0x5e41e00d806b83241680a8044021410007f03e81e40d004801c00dc068030), (1698,0xf607a03a81cc0e406902ec1560a2), (1702,0x12907e02000fa079036017006a02d), (1830,0xfc05402000fa07903601a00b803801a80b4052008), (1848,0xf106c03241800b405402941400990428120070018), (1895,0xf607a03981c80d205d82bc1560a2), (1899,0xfc05402000fa079034017009a03801a80b4052008), (1914,0x7f03601920b6054029014009904a02140f20680260104070018), (1915,0x1fc0f005b02a012e08503c81c00d0041), (1942,0x7c036018a0c005a02a01400990440214070018), (1949,0x3c41a00c906002d01500a004c82140f206902c80e0052018), (1957,0x3f01f40f407883901b00d706903401940c905902b41500a004c825c10a08003e81e40e806902e013409003c0148098030007)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x503027f8163c23f2097307c581c6c00a2076300648257411aa08d9046b8236c17ba12cd013f8029c04fa0d91021b802c40e6a053502878028c1c8e00f70535833820287058f04b982634097e08f705da81ddc1f16071b00288202c12ba0bdf03b1803240342126103e680bf42416088705ee809fc02ba01430281815040a760bfd013e80994087e0bbb02768114c11d604470472823a40afe07a5075e810b403760c6f0784410fe12ba0f8b038d8202c11ee0bb503bb80144131a088705ee8050c0a82023b00ae825cc17be08d503d884adc086e033b019682d8c228e046103d2811b4037604530797410de1f16071b05ee8029c00a20763046a823dc11d208e7018a8238c08da0d91023081cd4259a0399005880a6e1bbe00a280a1c3e2c1ada12b709154024e074a098d025f823dc176a077707c581c6c00a2080b04ae82f7c0ec600c903dd8068424c207cd03cb81abc0dae06fd09478235404ea0279013783d041f76108d0806807d403e601ef07d1835b41fca0451047481e9420aa07b1095b81534067601bb0196812a4166a0ce905ae82d7c16ae0735005f8024c0122040903e7830e4022a0141009f8050c17b20f4b014d80aea0813058f07e540e96097e08f705da81ddc1f16071b00288202c12ba0bdf03b1803240f7601a1093081f340f96118b06de8482c110e006d011d8271c046207a505dc8080c1312044707d1832f41dda0ac5054780e5e06160a8281b4c23dc12ba0bdf03b182ed40eee07cd07c58235412de03f7019a80cdc11d208e7047180c2c065a03210888834941f5207b1095b81f2c1b7a08a108af80da413120fa3062382fd408da0507027e83e1c08c20e59050780e5c074a0bfd090b820f416b1039784c481444040201bb0658811d418e209b501cb8147a074b041903e5825bc0eee0f8b07d48235411b208d7046d81cd408060945072f84864074a0ee901ce8202c110e020305b2808c206d307cd06de81f2c12de077707d481e9403760a7d039a80a6401ee0a0f06a38110c073e07cf02808411c14f60368814cc07fc037608a101fa80ad4106e083d016480b3c16ae015700b2c05941be9009584ae84984097e0095000e800940036002100d181efc0f76098b034481f040532040902cc82a7409ea0dcf032e8135c09be065b021b84a3c087e075e821bc1c5c131608f701f780c44086e0d11025784232087f059904b981c5c110a07bf075b819a411b208d70328803a4087e122f07e181dcc0e620fd70185830b41fd9043f83d684b4c0b32097303328262c0f7e02ff032a823dc0cbe09c507d183f9414da0661087e8198c1b5502cb8165805aa081304bf004a80094003601a3093081efc053207bb04c581a240f820021000e84784086e128f020481d7a086f0717044283adc11ee03ef018883f5c23a60d108204c47840e2e088503dd8262c0d1207c1075b819a40caa095d046c8235c11ee06510917803a4147a0fc303b9819240e620fd701f5838cc12d608fd047482f8c133e0a8701cc810dc1929029983dd8262c0d1207c1017f83adc0cd2065504ae8236411ae08f704b780fdc0c9a1161080181ef40cbe029902048199c198602530899810dc08020c948204c1dcc04be02ff075b821cc02320bfb03af80a0c06820fa9067840a661d6e116103de8193407ee096f032a823dc1fae08e90473844441766036708ea81eb40e92064b0107c041c1d7d0119817f82ab4050a0bfc804ac257411aa08d9046b81fc411b61261025f823dc176a0bdf09478102413160673034481a341542043f07a0813ec0a06097302cc82a7409ea0dcf026b8137c09c20f5b021880364012a0767037581d540e1606c503ac81a6c0ed2075d017f8328c110a0abf012f8040404fa02d1017b809fc1fc60c4d06b480b9417ba08c901148085c04460c2301d780a64052e0b3b04e681524104e0b3f0107843e4220e02b5042c80cec02320a73019682dd2012b095d04c5810fc153a03c502708137c09ae059906e7813d415420503027d813fc1e820689047b82ed40d1e066f065180252078b08f70473831ca012b08f705da81a3c01d202ff0068825741eb6043505ef8153412e608d9046d827440d92069f03b681bbc0e1a077103be822140cfe033b054183bd4095e04a502598134c113a046d04988216411f60453091b84b840e4e039f067f8314c19820e47015a822e419ca02c7015f80b2405a203c500a98056c181a00950419820d40282013f012e801ac023e00310485c042c14dd067f83868221411b208d7046d823dc11d20315047180c2c08da0e1704a28128c095a0f8707678445410160fc3064d81c9a0cdf095d04c5810fc153a0f5b02188137c09ae059906e7823dc17be0aa10281813fc0a9a04fb05da814ec0cde090b033f831ce11d60c73019d43d6e11ee0fac84e8c23dc176a068f007480bfc01a2097304ae82f7c13a2033b054183bd4095e04d30236823ec08a61237053381c84110a0f5a8533c03a405fe025f05fe8040405a202f7015a8299c1ecf021302a443d6e11aa08d7046d81c8421b607b705ee82274057e12e1015a83b0618a6073a84e8c03440a9a0973046c8235c11b608f7047480c5411c6030b02368385c128a04d30251812b41f0e0ecf076081c84110a09d08760c03a405fe025f05fe8040405a202f7015a8299c0a2f051702a44274611c608d5046b8236c0e4210db040583f0c1936073a8485c10fc153a04df026b825740b320dcf04c5813d411ee0bdf05508140c09fe054d04b9813ec0d120bb5046c8235c11b6053b03378242c11c6030b033f8385c15460eb48485c22241e8205030347803a4194602ff00688135c131608f7019d82a0c1dea04af08c78134c03fe0bf10236823ec0592045305d48242a0cff0973046c8235c11b608f704748238c0616046d070b82514094604ad07c383b3c0cfe10e08337c235411b6066f01ae41a3e11aa08d9046b8236c0e3e0701036e82c5c0f3606b503bd81f541b8e122f076041a360d1a013d00d083adc0ee6075f03e0848bc0e2d) (ReplayFast.packedGroup 3 0x2b7891b8192c08320ff906ef8084c056a0ba9017c80adc0e6900ab895b823dc176a077707c58257417be0763006481c6c131a08db00288235423f2035d029d82f74014e008d015f8102409fe058f04b981f3411b208d7047480c5411c6046d06c88385c08c20735096680cb4066e0437017c8192c1bbe042d0051802ac0cba0515015b81986037607a4832ec3fe40a920ddd03a640ade0a6a0519028783a24056e065182b58391a0c970441067383ad2086f0f8b03b1803240e360bdd013f8140c17fa0436829dc163c10f2087f03a681cd40a3f0529020c8339c09670ff9021fc0e2421c10437847b8263411d2046d023080c2c062a))
def a4 : List (Nat × Nat) := [(73,0xe006b83501920c1054026410a07903481800b2018), (74,0x1ae0d4064830413208503c81800b2041), (85,0x1fe0fc07883801b00d706703241820a804c825410a07903a01c00d006002a8120080018), (140,0x7c01fc0fa07903a01c40d004101c00dc06a020), (161,0xff07883801ae0c906082a013208503c81d00e206803001640aa018), (178,0x17007802000e206c034013c096047), (263,0x3c015c08003f81c40d0050027810405e026), (332,0xfc078033010c08003e81d00e206802a813c09a03c013005801c007), (333,0x2680c105e82d00fa07401c00d4064014), (347,0xbe05302000ff07e03c41d20e607203801b00d706803381980c1058028814009904a023c11808804281f40f207403801800b80500268110080018), (357,0xbe83380dc05e028013c08c00e), (436,0xfc07003601ae0c906082a413208503c81d00c005602a8120080018), (459,0x3341920a404e8264110085), (466,0xf0070035c1a80c906082a013208503c81800b2018), (482,0x37c1b00d7068032414a0a004c8214090018), (516,0x3fc1e20e806b832418209904281c0090018), (543,0x7703b417c0bd05782b414c02e), (601,0x8003fc1e20ee06802f817a0af05682980e002e), (651,0x8003c41dc0d006682c00e006d), (655,0x8003fc1e20d006082bc15a0a605001c008002e), (669,0x7f83c41c00d006082981400700300100062029), (805,0x2000ff06703041780b0050023c10a040), (808,0x3fc1f60ea073039014407b), (816,0x1c00cc03e81800ba055), (1157,0xfe07203501980c805a021010407e03a011007002400a), (1331,0x8003f01f00f106f83401600af03f81f40f207403801a00bc05c026810406e035), (1888,0x1fc0bc058029011807e03e81b409a02c), (1965,0x37c1b00d706803241700a004c8214090018), (1971,0x10007883b81a00b003e81c00da04d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d706e7813d408721261047b82f7c251e0bb5046d80e940122026d061d80be40e3e0701036e81efc0ef6099f040580144078e033b054180cb4095e07a906d2811b4037a075102298239409a60e1704a781104208e03ab005e8152402c200c7069482b4c1aaa073881e3c403c0e3e0701036e8267c101608d7046c8257419aa03fb046a8236c062a08e301858385c17da0945022081014189e03c7039c40246074a08f704ae82f7c11b20973021c82a741f5604ff02a68262c078a04df026b816641b9e0bb50048819fc0ee2077b044e820dc1506076e833fc2114107e0a9d07d5813fc12ba098b01e28235c11b2097302cc8335407f604e106e78403c08720689047b82f7c176a025f05fe80bdc04fe0281033f80cec150604af0346811b4113a08e5038a848dc15a60ca5087f4024612ba098b054e80f1409c204df026b816641b9e04f5046b8236412e60cd50344823dc17be0bb5004881dec19460837019d82a0c095e076f0269811b411f60453091b82cd4194a0726841bc403c0e1a08d7046c8257419aa03fb046a8236c062a08e301858385c17da0945022084454189e080b0347c0f2c0e4d009181d2823dc12ba0bdf046c825cc08720a9d07d5813fc0a9a098b01e28235c0b320cd501fd8138409ae0dcf027a8403c0d120bb5046a81fc411b6025f05fe80bdc04fe02810141819fc06760a830196812bc08da045304728385c246e068f041b83adc1c6a01bd02698253c08821047071380b84017a00c101728014c109e009104648267c166a0ca50754800c404160b7884cfc235411b208d7046d82c5c0f3606b5077e420de131604f5046b8236419aa080b002882f7415a600bd06828329408360c8f07c241a3e11ca0453038f832440e260ca304a782cd4037e0706833fc23dc23f2098b046b8236412e6095d02cc8335407f60a9d026f8135c1b9e100f03448235411b608e9018a8238c0616046d070b82fb4128a04a3025683e1c0882040504bd825e412ee0c4f004f833941c8e0525033f82afc004e10e1071b840220cff08d5046d83b6c0e2a0c4d087080d7600be035c81d2c257413160a9d01e283eac11ae08d904b98166419aa03fb026b8373c09ea100f0344823dc17be0bb5046a8236c0faa0721086d81edc0efa0ca3040580144074a033b0541812bc0f5604d3023682274126208fb04a78114c1dde1237033f8363c1036015d0714419fe037e073a81d2c403c0e4208db046a8235c21b6080b046c8257419aa03fb018a8238c06160e1705f681104189e073b07938363a04eb013907a083eaa0287098b034484984097e08f704ae82f7c251e0bb5004a82364074a027500a180684026e013b075b81efc24a2077303af81f040f7a0717002880be404be088700368468404fe0749092d825940871014384c581a2411ee095d05ef82ed40cfe0e5b042281a3c0126036900a18305c04be124703b38326404f9068f8422820fc0cfe098b0344823dc12ba0bdf05da82eec191204470472823a4173a0d65019d83af4065a03fb033981a34114a071d03bc836940e9d068d83b7845440e25067383e9822940f55014384c581a240cfe0e5b047b82ed401260c1703398050a0cff098b04ae80fe41eb60cce8339c396c107e0369006482ff404fe0f1f038e819be1142071480a1c262c0d1208f705da8257411b20439072d8475c0126044707d18311c17c60ac504cf82a0c0616036900648211417fa027f00a183f341d85014388eb823fc108a083f045282284197a071505ee82a9c02860663848481d1a087308f701fc8165c1e31027581d28262c24c204bf047b8257417be128f009c809d41e820fbb083783e8c1ada10e507d5811a423ae0d67027b823ac11ca04510219810e408160ca30331807d40f4e0b3506a381cda0cc710ef059a8351c0e0d040b838f807d40fa103a584c581a24097e08f704ae82f7c012a08d9046b80fdc19ae033504748023c074a076503af806841cb61111045081d72074b03f700478262c11ae096f046d8236412ba08f7025f80cd411c60e1704138239c012a100f05ce82f6c19ae0689093082f7c251e0bb5046a80e94026601a1009d83adc0ee6017f03e040e96131608d704b78236c11b2095d047b80fdc066a08e3070b8209c066e032101858239c11d2100f05ce82f6c19ae068905da823541cb60f5b0888811b4107e11d7027b811840986009300a1805fc06d30771045081de202ff00ab05fe4050e11b208d704a283b0c114211128055c3ea416b1009383e9822840f6d008f84c5804e40a1210e48001c4984003204bf047b8257417be128f05da802541f1607bb03bb81d8c034200c901b481c6c101603a504b98024c015607cf000182eec243608e903a680cec065a0da48001c12fc11ee0bb503bb8097c24c207cd017c825cc131a0f8b038d801441016095d05ef81d8c019201a1046b823640d5e06d705a081e5c0dfa0b1b046d81ec4256e0143028182ff405a2027f05ee82a9c15a6006f041b821040e9a07350019823f418b60a9300df8377c081601d90047805fc00060e05015d40766002201d9015bc045416e901bf84b9833e40731008f814080b4418c200a3015b8023c037e0e66815bc0b4405760b7107024050e12ba08d5047b811ac08d20461047480cec1d7a032d01fc82d64180d00ab8049812fc11ee0bb5046d81ddc1f16071b0028823540f7601a101d2847e406ba097304c68202c12ba0bdf03b18032424c207cd0947802540b1e01430204813fc0a06053b05ee80afc04fe00c7005582eec09da121b05758149c088e08e5047481d340f4a033b00dd8084c065a0af506d280adc04da00bd0089816060afe0581032ec1544086f09b3072340ade019208d9046b8236c04fa02b50132803dc01ea057f02c380cf41cbe0a128055c23dc176a077707c58257417be0763006481c6c131a08db00288235423f2035d029d82f7402ba02bf0204813fc0b1e0973040581f3411b208d7095b802ac0676032d05b18451c08c207a5082a811b403760453047280adc1c2d) (ReplayFast.packedGroup 2 0xa830196812bc094a04d3023682164129e045302208411c017a0d69017280144052e0aab0552805ec001e018480dec23dc23f2097304ae8235411b208d7046d823a411c6030b02368385c17da0945065b8128c095a097b04bc825dc19ca0fe9087040246097e095d04c58050c153a03c507d5802540b32100f013a8235c11b20973066a80fec09be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbb5046a81fc411b611f907d580f1409fe054d004881d9c0ebe06eb03aa81c2c0d8a0759034d81da40eba02f906518097c157e027d017b80a2c05060c410611806f40676) (ReplayFast.packedGroup 0 0x1f03fb02708137c09ae0dcf027a810e40d121261047b82f7c251e))))
def a5 : List (Nat × Nat) := [(1,0x3801ae0d4064826410a07903001640ac018), (7,0x10007883841be0d806b83501a00c906082e41600a8050026412408503c81a00c005902b0120080018), (71,0xe106482e015209904281a40b2018), (72,0xe106b83501920c104c82140f206002c812006a018), (73,0xfe07803380fc051), (85,0x17905c02c01520a4044021808c03700b0038010007), (161,0x7803841ae0d4064830413208503c81800b2018), (191,0x3e01700b0054829011008604001fc0f2074034011806e03500b0038010007), (223,0x7883a41820bc05782b41480a0047823008002c), (236,0x17904f01fc09e037010007c01c007), (314,0x3841be0d706482a013208503c81a40b2018), (347,0x17904f01fc0bc037010007c02c00e), (430,0x7302d81500a7051021806e007), (436,0xf006702d80a2036), (517,0x1f80f005401f00f2069), (539,0x1f60f207683981c80a2), (540,0xf907083241820b004c82480c0040), (704,0x4001fe0ee07683981c80de06b82f814407e), (814,0x7f83ec1ee0ed07303901ae0a2), (817,0xce04f823c09c02e), (823,0xce05401c40a2028), (825,0xfe07803300fc051), (838,0x1fc0f806602d81680a804282000f20740340130070030), (839,0xb605a02b015007d03a01a007003601a80a4028008), (1231,0x1f808503e0088024006)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f50443823dc12be0bdf03b08034c0f8e02fd04c581aac0da608d5046c8235c11b600e901fa81e8c088e08ff0234808dc19a60d6503e481d2c04320107014582cec167e1165042c80c2c099a0a7504ea83e241de9028b8773838da046f08f70223811b408d207c5038c807d40d5606d3046a8236411ae11a307c682cec0d0e0b3f05f184594134a039680dec1f1c0f8a02fd047b8257c17be076104c581aac0da608d5046c8235c11b6096f01fb8469422be0335019b823a411c6030b02368385c22ca0951059f82cec23460f990669832a408f6047703e481d2c09ee087d010c8328c037a0e55045281e8c08e604c3010182904046e0de10221406f60f8a07c7007482af40f460473010180ad4059e0236800cc000c0f7201a100c38068c22d2095f04c5849840f8e04bf047b81e1c05fe0019008481c64110a00d50145806f420a607c901d280c4413aa033503ba8418407e60101013e84bdc050a027f007682adc0e66083b047e83e4c1aea074a81d2c1e1c1316095f008481c6401aa07c7017f823dc074a04530223823a40f460335074c806ec0a060567030b811ac14b60733023d80f1612da0c5a81d2c257c13160109073881d840e320787047b8331408d2046d074c80c5411c6030b066881ccc12da0c5b0957811ec0a7a0a5a80dec1e1c1316095f008481c6401aa07c7017f8388c0d5606d3037c81ee411aa08d9046b8236c11ee03a503b080c4420d609d5019a81dd4078a045304758111c11ca07a30890806ec25c201bc81e2c0fcc0eea031103c381c6401aa088503e380bfc12be098b035581b4c11aa08d9046b81fc411ee11a3097982cec0e660b3f00768459425ee08fb03e480c1c0b1a034f027a8328c099a12fb03d140e960f0e098b04af804240e3200d503e380bfc0fe208f7007480e940622106b013682754066a07a3089081dd407e603cf079b806ec25ee07c902c68296c09b2114f047d80c1c08a612a909708443c0e6503a583c3804240e3200d5044281f1c05fe08f701d28114c088e08e903d184484066a0e9900dd84b842552050302b384a74159e073281d2c04240d5606d3046a8236411ae08f708d18331416760e99059f80c2c22c9028b83c3812fc1316095f00d18068402120719006a849840f8e02ff00c38388c0d5606d3037c8235411b208d7046d823dc1e820f3b080683e4420d6045304758111c11ca077503d1806ec0c2e01bd8399825b418b60d1d04a8844a400260b3b059f81f6422ca0b2b049881034165e0c5303ed82c34164a00f9006f84a9202130e23035581b4c0f2a06f9046a8236411ae08db047b825c40a0a0d2507c88239411d20775049080cec1a3a0951000a8004c16760b3f03ec845941656093104998023e165e07db058682c3c164a0d1507284006624c2000303e381e1c05fe07b900d08061c0346116904af8262c097e08f703e2800640e3200d500fa8023c021207610188841ac13aa033501f983524194601bd045281e8c088e0be50541406f607e6031103e281c6403ea0787006a835440f8e02ff047b84b0c0e6608fd01a383e4c25e60a830229830640f45010983e381e1c05fe0719006a81f1403ea008f06a88257c131606ab036981ee411aa08d9046b823dc01d203f503d18111c11fe04690236826bc08b601bd0490809b40212083f0421839f40236073300908258418ce006d03a582a0c0096030b059d84594167d026d847b80c44066a03cf0541404260f0e0719006a8257c11ee01090114c46d40669010983d1823fc088e0787007481f140e3201f5006a8354405fe095f04c581aac0da608d5046c8235c11b6031501858334422ca0733059f8258416760cb503a5838dc103e0ad508d08012c0242027f0053808ec16c607c905348028c157604e3007e804240a360a5b03ba832f40b16111701958496c0782009582ad80f9a011f07c503c38257c131607b903e3823dc0f5e08a1004781d840622106b04ea80cd4219a03f306a48328c25860733047e80d1c12c212f3054181144028e07a28047c1f140f0e0d5104af8262c0d5606d303e38235411b208d7047b803a407ea07a30223823fc23460b3b059f8459412620859018581334067a0a83063880e3c011d0019800181f140f0e0d51093081f1c05fe07b900d08061c0346116904af8262c097e08f708d28050c0ec200e9004a8006407ea07a30223823fc08da01bd050f81ccc04020d4906518081e15ae08430288406f601d202ff023d811dc09ee047306518080c15ae02b504218081a003307c500d08262c097e08f702848006408d208a500c2c111c0f450095847b812fc12be01a300a181d840f8a126103e381e1c05fe01a100c381ebc012a08a1000c4050e062209ce804ac1f140f0e0d5104af8262c0d5606d303e38235411b208d7047b803a407ea07a30223823fc23460b3b059f8459412620859018581334067a0c6505418023e07aa0416800cc1f140f0e0d5100d08061c0346098b093081f1c097e08f702848023c08d203f102298111c0ec20c9303d14000e11aa08d9046b84984097e08f7000c82574012a00030012806a40036002100d183adc0f7e07bb04c581a240f8202f900a1825cc0b320a9d021c8403c19aa0dcf027081c5c07d603ef096981eb40ee6128f03af8097c00a209eb03a4805ec17fa027f05ac82b4c1f0a04610652811b202f707ad0969825cc13160eb7046a823dc1e820fd907f2829b41f460b5f0114843f402d5014383dd8262c0d1207c1046c839d412ba08d7047b81ef41faa000f072c8335c0b2e0ccf021c8373c0cd6084908e14003e0f7a11d5045283fec17750003800c8025412ba08d5046c8235c24c204bf047b82ed417be000304c581a240286097302cc82a740872100f066a8373c09ae04e101fd809d4001e013300d0804dc02760eb703df81dcc0ebe07c1038b84b4c0f5a0051017c830bc04be0b59081f809fc065a074907c280cec18b60c4f0185832da001f0003000c812fc02860a9d04c5802540b32100f013a8235c11b2097304ae8003c19a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x30b06b2845940e960b3f010c82cec196a081f002583154259a0c2503ba80cac066d00f783e281c6403ea088703e380bf411ee0bdf03b0823ac088e08e50228823a40f4609d500dd8272407ea0a7d011d803dc0e660f7906a340e5e0d5606d3046a8236411ae07f1047b811a423460b3b059f84594061608fb019a80c1c07f20f8e811bc1f140e32) (ReplayFast.packedGroup 1 0x1bb823680e5c19a6045b03e4806ec066a03f905f18396c134a08a5086e406ee0e320887035581b4c11aa08d9046b823dc11c6))))
def a6 : List (Nat × Nat) := [(1,0xd706a032413208503c81800b2056), (7,0x1e00d806b835019208804281500a2048), (12,0xd4064830013208503c81800b2056), (71,0x64c2de83681ac0ba0510158084022), (74,0x7f82f816e0b205302580ee036), (123,0x7e03c01b00d606483141820a8050026410a07903a01580aa018), (132,0x7883601ac0d006482a41400990428158090018), (161,0x6c02d41520a004c822010a018), (189,0x7883841b00d706a03381920c1054026410a07f03c81a40bc054024009802c008), (194,0x1ac0c906282140ac04c), (221,0x1e00e907083601ac0d006483101820a8050026411008503881a00c00560240100070018), (222,0xfc07803841b00d606a03241820a904c82140f20740300158090018), (259,0x1f80f006002000fa07903881b00d005c02080d406002d), (276,0x7483601800b4054028013209404401e4070018), (283,0x1f80f007083601ac0c906082a013208503c81d00c005602a8120082018), (310,0xd8066832416a0a004c821406a018), (325,0x15c0a803701a007c03801800bc052007), (459,0x7803601ac0d006703241880c105402801320850340158090018), (482,0x3c41a00c9056828011c085)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x873000d80084033a07c3090584444256e0091038d8462c0432046d023084ac4224e03e901f681d8c228a116f03d2408660f960989068f81e94138e01ff06fb808ec037b0c67039a402460f96078906a880c4c11ee0c6b039a80804155e0245057882aec10360509079881e92003307cb03c48354424c207cd017f83e2c0006031302268235411b208db025f823dc1d9a033b019a81ddc01b20015000c81f0c20260d1d00ca8066c1ffe0091038d8462c2562124f08e582f74105a0831095b82084103e046d03e78048404760457077181d34224a0abf076981cd2012307c303c480c4c11ee0335006c83b340eee07cb06a880bfc02860c6b01fe81d8c0e6a0253010080244182a0191864280a1410860ada8048c1f0c0f96078906a88235c11b206d7035782d0411b608f7028483cc41c3e07a504258247c130e0fef08c64006611ee04bf000180c4c06760f8b076681ddc002a0789019a803640f960d51093081f3405fe120b000c804cc027a0091038d84ac423960bdd041384adc104207cf011d847fa01230789006c83b340eee07cb017f83e2c062608d5047b8470418d603fd03b181cd404a60c2b01228462424f90019847b812fc0f96120b000c8000c0626033b07c583b340eee001503c480cd401b20d51093081f3405fe044d088884adc0122044d088884adc0f620ecd03bb80c4c11ee033503e581e241aa207cd017f83e2c11aa11c1063580ff40ec6073501298080403220e2502368142408c2127d0615406460f9a08f708e081d8c04a60313019a80ff40f1202ff0226826241a3e07a5093180d0c03820c08800cc23dc097e0003018980cec1f160ecd03bb800540f120335006c81f2c1aa2126103e680bfc089a019700c3806840f861111090584adc00320091838d8462c25620bdd0230808ec209a09c703d2400660f96078906a8823dc24da05b901b082a0a000708d5046c8235c11b61261025f823dc0006019d00ca8065c03360eb703dd8262c12be0019004882f7c251e019104b982a74200a08e90471811b41c2e012f089f4064611ee07bb04af82f7c0ebe098b03df81ef405fa0191038b84784110e01bd0223823a40f421005019a82724199e02910603406f6037a07bd038b8221c11ee07bb04af82f7c24a211e1017e81d7c13160eb7046a8236408d2046d009783e340316074904b2835941f3a0439047f81cc417f2106303d0406f60f7a07170443823dc0f76095f05ef8494423c202fd04c583adc11aa01bb0234811b4025e0f8d00c58334c0e9212e5047183592032307bf03de80bf411ee07bb04af82f7c0ebe098b075b8235411b208d7046d825bc07ee11a508af80cd4066e10e504748238c06160017027e811b41c2e012f068e8332c1f1a04f70669832a408ee0bff03e081d2404320191072d822940f4204c30239829040406044306f0837d203230219017e8034401d20107060a80a1405220cdd053f402460032000300cb81eec12be098b00cd80674097e07850048806440e2e00d500de808dc11d2100509728163414b5023780de8000c032e0785025f80674033607bb04c58257c0032009100c881c5c01aa0885093081efc05fe0eb7046a823dc08d2046d027d804bc1c821053097280c4411c6128f08738062c0e9101bd80018065c0f0a04bf00ce8066c0f76098b04af8006401220191038b8035424c207bf075b823dc1e76100d01888448c088e10050495824ec09ee0bff0269406461d6e08d9047b825c40a0a0d2507c88239411d207730490840040675009189308000c032e07bf03c280bfc003207bb04af8262c1d6e019b00ce812fc11ee0d510048847840376046900c88042404e60cc305ff82f8c0622112304d2824ac12760a830269406ee0e2e07bd047b8111c11d207a104ea8272404760f8080c8c1e140e2e00d508f081ef41aa207bf017f81eec12be098b075b8235411ee04690236826bc025e0e41008482ffc0316074900c883e740ebe0731018884a2413aa02bf07c0406460e2e00d5075b8202c23c207bd03df80bfc157a07a1047f83e4c0e62020107264062e1c6e081f0025809fc259a0c15000b815a4066d0109827a8034e0aca0d488048c000c032e07bd03c28354424c207bf017f81eec12be098b00cd80674097e08f708d28050c1a92128f03af82ffc01a200e9003c811a40a120c15055e80a140f42011b047f8210c1861007983de81e141aa207bf02298111c0f4208a5094e400660006019703dd8257c0336019d025f823dc00320bdf004881d7a0033000300c68065c0f76095f04c5849840f7e019b00ce812fc11ee0785017f800641be200d3038b80354021212e5047480c4411ce03150471833f408da128f02588359c0a7a111103af8334400f212ed05b48151424de07308084c257c1316019d025f823dc1e76108d025b841aa01a7001900018065c0f0a07bb04af8066c033a12a704074006624c2000300cb81efc0f0a02ff00c88062c031a07bb04af8262c0336019d025f823dc1aa2000f000c847841aa607a1022383e8c0a2604c3088881c5c01aa11e103de83adc11aa08d9046b84b4c0f5a12130919846fc259a074903b981f0406aa112d0194827540aae0425079180c2c07ce0bcf08704006611ee04bf00018066c032e000f03de849840f7e0785017f806340f76095f04c5806742382080f056484a3c0ebe0a81028483e8c24fd0003846c8235c11b61261025f823dc0006116903dc8262c12be01a300c380684003200d304b981664153a0109027a8263c201601bb0236803dc19a6047b03e48385c240a08fb0926406ee0f8e0ca304c78402c12be098b071181aac0da60795037c8235411b208d7046d823dc088e08e504748134c1c2e09d5019d8437c12620d1d07cc8004c16760b3f03ec8023e011e0b2a807bc263c0d5606d3046a8236411ae08db047b811b423460f8d059d82cfc22ca030b047d8253c13aa033b070b80cbc1f0e064503238339c09e100d3847b8257c17be076104c581ee40f8a01bd038c8034c03ea0237007b806ec08d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x32b80748094c01b202ff010081a4425120237895280b441ac60b568048c3e2c0eee001503c480364131a02ff02268235411b208db047b838841a4a0cc5023683d0409f6071b097982afc110a11cb05ee81cd40f9e012100768449414d2082d08cc84b6c08c20d1c800cc49840f9a0789017f8000c0626044d025f823dc1aa207cb000c800940352) (ReplayFast.packedGroup 1 0x65703fd03b1838ec08de07350129803a4256e04a9094b8127c0936032b095080854134e054f04ce81474150604d101a2830d4254a00a50054c02a416ad))))
def a7 : List (Nat × Nat) := [(1,0x35019209904281e40c0059), (12,0x1e00e0064830014009904281e40c0059), (60,0x7e03c01a80c9062830010a07903a01700a8035), (71,0x1930b4e0da06b02e814409e02b010804401e), (72,0x3c41c00d806a83241800b905b026412e08503e81e40c0048), (84,0x2fa08602300fc06e03300b0038010007), (105,0x10107e03c01d20e106e03601a00c005002000f2060), (123,0x2000df06e83601ac0d006703241880c1058028013c0990428158090018), (132,0x7e03c01d20e106e03601a00c005002000f2060), (197,0x3a41b00a8050026411008604001e40e806802b811807003001780a4030007), (200,0xbc83e01e00c004001e40e807103601a00ae04101c00d406002d), (221,0x7803601a80c906282a014009904282000fa06802a0104060018), (222,0x4a01c00a504281a00c003801800b0052008), (268,0xf007003601ae0d1064831012808804282000fa0680300164070030014808001c008), (283,0x5f41f80f806002e410c08003e81e40e806c034017008c04101e00e006e03500b0038010007), (405,0x3f01e20e807003601ae0d506803241880c005c82d01600ac054828813209704a0248114088043021410007d03c81a00c0054024811808203801b8058010007)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33b03bd8472c0faa0a6502c681f1c099b1005052d409ee000608f7000c8262c1c3e003d07a08257c0fe21261025f813340f1a0db703c581c3c101602fd044380424098e04cb03c082724114a0247011d809ec0e520c6f00c18156c004a001f0036820141b71055b838781fc41b6e0ecd09248134e17ba076a813dc23dc1c3e0f41025f823f418ee0f95013d8319a099b0003047b8006413160e1f001e83d04089a04bf02368257c0626126106a88035c099a02ff00848131c099604c10022821cc033a04d3089280484048a04ad076181c7406ca07c5064f836840ef104d3800180064007a04cd025f849841316095f047b8387c05fe010902638132c0982004500108007401ae0d5107a08134c0e3a0737047e831dc1f2a034701a5809cc0eca054d8074828f209a70003000c800f4099a04bf09308262c12be08f7070f80bfc021204c7026581304008a019d0010821cc099200d706a883d04089a07f102a68110c1bf2070703968272403fe0247011d801ac069e0c77040e811cc02a61109045f8134a0a9b04c7047b8262c1c3e0f410226811b412be0313047e831dc1f2a034702b481594074a0d110271c12bc14b50045817f8257c01ae0d51047b8262c1c3e0f410226812fc08da09af01898235411b207f1046d849841d9a033b019a815a417c60f95074c84bcc1166099704d282074122e090d0269803b4008a0ec3038e846e40f4e0779089482afc0fa6021106f980484057e007f0557829a4149a007d0416803f40496123303a7834ec0952067b0724401160fe2044d06a880bfc09a60313046a8236411ae1261025f8138c008a08430452844940e260e3503b78048417b9004581038080401da02ff046c81fc4195e12c306d3830ac10ee024f0125809140476023d072482abc1e520a69003e82144113608af0435821bc11220811046682e1c14e60a6f00228146e00ae006c8271c0bfc24c204bf0888812a423ae024b09614134e0dce06c106fc81cdc0e0e0697039581cb40e4e09c900ff8091c0476015306f98060c194104cd86a88000c11ee001904c58387c007a0f410226812fc08da095f01898235424c2071f038081b740fa2099f01818202c021204c7067981ea409860873000d806740f8e11110230801d424660fb303bd81ce4224e08fd09014130e0fa20303038081b74133e071f006b835441e8203130226823dc1d9a033b019a81dec0ad20bdd0979808ec0963105b039c400f6000608f7000c8262c1c3e095f0189811340fe21261025f8141418d605090283800f40f1a0db703c581ca405fa088306a48131c099607810452829f40eae0def000f80084033a0fb303c38208422220782801ec000c11ee001904c58387c0a0e05090189831ac0a0a044d025f811b412be126106a88035c00f602ff06a48131c099204cb0260800f410e6002100ce8110c07e203410688831dc103a0473089280914058e04ad03e281e9c0952024b0526412b6185609c908eb811540f450473846c8235c0e660df9039b81cb42222032104e481cbc128a0b6d041084022088702ff010284494048a0365010383c7418550365817f81d940f4e0211056b400f600060019025f8498411ee098b070f8141c12be05050226811b40a12007b017f83524099604c7006b8354406260c6b03f883b340676033506f780d8406ca0c77040e80814007a044303e281d940f4e019501298301c08af02d105264110e040a02ff01d28065c040e06eb03ac83c740eb612c306578404404a20c008103c080405fe0206820bc210c15ad03a5817f81d8401b207a2801ec0bfc1aa21261025f84444095204b708eb8092c2586079903bc81d940f4e1295030b84bec0356003d00d7804aa0497018706194081605fe0725039b81cb401b30253055e401ee0006001904af8035c062608f706358262c24c204bf03e881ce406060d4902638132c19e607a9082d8206c040a007b07b54035e01b200d707fe401ee062608f70635849840e7207d101818416c04960245010281c040dba099f06a88257c097e03a5022a8116c0f8e019d00ca832141d9a033b06f7801ec179a00150456822a4032503a5812280c4c11ee0c6b039c8206c00ea07b5009f801ec10e6002105b6401ee162e0dc703ef8235c11b206dd035a82d04062608f7063581ce40f36070104af8236c1d9a0def03bd81d9c223a0adb069c83c4a00330003046c8235c24c204bf047b81e240dfa06d70357833340f9a02ff059f80064108e0915048e831dc00f603a50099806a4027a019b009d81f0c082e071b006a82214084a0763091f80d1c1a0e03c7039a41096110a00d5017f803a40066011b009083732082f03a503c480bfc1f160313046a8236411ae08db047b8141418d6034101a283f141c76073503b181ddc256e00ed01298034415b60127014280294080a027d01fe80ce4065a0b55033b8017c13e904058057802c416a903a583c480bfc1f16044d047b838841a4a0b9b038d8202c01aa088501d2401ee11ee0003000c8245418ee095b048e8246c108e126103e681e240626044d025f810141c3e046f009e8066c00f607c3038d8115413ae07b08202c1e241aa202ff07c5843ec00f6071b040580354074b03a501a380d3c0e6a03d5803580f1e02420aae81d2c3e2c0e36080b03c48236c0ec600e907c480cae1e22011a803dc1f2c0f120d51017f831ac06820345039a81d8c01da0201006882b6c02460245003d8024610720230800cc49840f9a0789017f8000c0626044d025f823dc0032098d004880074004a01a904398006c0042019d07108349408da07c307a081c6c08aa0461044284adc25b6112701f481d8c04a600e9073e83f2414790091800c849840f9a0f8b03c48000c062604bf047b83b340676033503bb80364002a00910099804f4033601a1009d81f0c0656071b096d8221423960827095b820840f9e0355829383d4a065707cd0766823dc0626033b019a802441f160777000a81e2401b2098d017f8113411aa08d9046b8236c238209710282831ac0655) (ReplayFast.packedGroup 3 0x335c13dc0b1a11b3086f82554200a07c9039981be40f2a06d303558448c01da0b81097b8061c0355064780018006412be00d7047b8262c1c3e027b027f81134097e0cc5001e83d0408da0313046a849840e3e0701036e8267c0aca0873000d80674034607c70888837c408c2007503ea848cc0ef6112701f481d9c0c8a04c703d480bec01cf07b5044e801d4162e0dc703ef81c7c0e0206dd04cf8202c11ae08d9035a82d04110a079b046d823dc1cfa0739047e831dc18ce012100ba8046c023a0ff700738042c203906458189816e6089a0ef102c5c095c18110565838081b74133e071f04428257c01ae098b0189823dc1d9a))
def a8 : List (Nat × Nat) := [(12,0x70032418009904281e40c0059), (30,0xc906002a413208503c81800b2048), (34,0xf007083681aa0cc064830015009904281f40f205c02c8120082018), (61,0x1f00f0064831c1800a904c82140f807903401800b2041), (72,0xb803c010007103601a006000d), (107,0x6a832414009904281e4082039), (108,0x3f01e00dd04001f40f20710340134082035), (115,0x1f80d506703241800a804c821410007f03e01a009a04602080e006a020), (258,0x3f01e00dd06602d015807d03c81a008202c), (259,0x7e03c018007d03c81c40d005c02080d406002d), (293,0xd806a834818809403e81e40ea059), (317,0xf0064830013208503c81800b2048), (405,0xc0056829410a080034010407803801800a4040008), (426,0x3fc1e20d7067832411c04e), (434,0xfc07803301800b403e81e40e005c02080c005a020), (466,0x7e03c01ba0d606602d00fa07903881a00ac041), (483,0x94830010007d02080e005a020), (490,0xc005402000fa06802080e006002d0148090040008), (514,0x14104301dc08c0370198038010007), (523,0x3f018008003e81e40d805c028810406a030), (530,0x3001500a503e81e409204101a80a4040008), (545,0x3f01e00dd06603001680ac03e81e40d005c02080e0060020), (555,0x17907e02000fa07402e013408202d), (569,0x7803681980c906202b013809904b821410007d03401580900300160080018008), (598,0xb803c01980c906382000fa071034015806002d), (600,0x17007e03c015808003e01c40d004d), (609,0x7e03c01d20d806a83241800a8050026410a07c03c8134082018), (614,0x8003841ac0d0064828013209404281800ae018), (617,0x2500c005b02a00d004001c00c0052007), (625,0x2000e106b83401920c7050026412e060), (653,0x12805401a00ce03801800a4010007), (678,0xb405401f40e806802080e006a0300148090028008), (685,0x4a01aa0c906002a014009904281e40d006002a0100060018), (690,0x3f01e20e106c03541920a804c82140f80790340180082018), (709,0xfc07c03d41c80dc06c03541880b404a01e40a8035), (732,0x1f80f807203701b00d506482d013209404281e40a8035), (802,0xfc07c03901b80d806a832416809904281e40a8035), (803,0x1920c004c82140f80790300164090041), (821,0x10107c03c41c20dc06c03541a00c906002d816a0ac050026412e09404282000fa07903401800b204802080e0030004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b03b380c0c08de0d4f028080d8c098e04cb093a81ea200470739039381c9405fe0253007484bdc0e760a6506a78131c04090017800c8257c00060313025f823dc007a002b03878005c004600db019a4005e007a002b038781fc41b6e0003047b8006413160e1f013d813fc089a04bf066283d0408da09af04af8235411b208d7046d84984002e0461002382124105e0879043f81d040e5208fd062d831dc068e034b073881d5c003601a30322813241a96036b00a78014400b2076b01948107c21c2052508e280a560aa60e4680a7c202c0c190017801e800ac0e1e07f106db8202c11ee00030226812fc04f60cc5000c8262c1c3e0f410236826bc12be0313046a8236c0f0e019d00ca840141d9a033b074c8448c14b6076b08098005c12a2058d029c81514157e078f062c80ebc0e81004780158011c0e52003d038781fc41b6e080b093081e3404f60003047b8006413160e1f07a081134097e046d04af80c4c11aa111106f8811840f06078f041080be40296001b00d184b34025e005102638132c0ed6078108938084407d20e4d03ab4052e0e1e07f106db80c4c11aa08f7076680cec0ed6032d0095c014425990047801e800ac0e1e07f106db8202c11ae08d9035081b2c168206f1093081e34000608f7000c8262c1c3e027b027f81134097e0cc507a0811b412be08d5046d823f412da0c5b063b8209c068e034b0633839c40eae027f00ba8029c003a001b000f8067403460253032282a140f0e04c70264803d422220df1023081e04164e078303c784b34165a089d017c8015c160e0c39052182fe41616014b00a0804fc029e0259083682dec1f41002b813d8000c11ee001904c58387c007a0f4104af8113411aa1261025f8035c0c8e02ff00958007410e6002100ce80c8c110200ed055780484008e002b038c83aac00d6006d03b0800b419020c770486823ec10a211a3064f838dc00b2077503a580fa42212052d069683c9407ca04130545400ae0006003d047b8006413160e1f07a08257c01ae064700958007410e6002101918011c110202ff055780484226a02c700b1803b40346001b013d81134097e046d018981fc424c2111106f88118417de012f0263813240996072b073e801ac005a0c77040e828240056112701f481b140eb2069b03ad847440ed2075d010882bc402ae0c7b04108208c18f9002b840e8220405fe0aaf03958048400d6002b0036844d4058e016300948048c01da08d5046c8235c0fe208db0450838d421b602110526831ec00fa02b901358093c10220297014a82cec163a07d7058a82c9c16260b2d058382c2c112a0e53044c82ccc12721114844cc040400a60d5d0060422561132089500aa42286103a012100368203c100a0a6306cf81dc20e570713038a84b3c21710047817f82abc02420881047b823f418ee004701a38319c1122070a8191c04ac033a0873000e8191c0006001904af8035c007a08f7019181ccc0e3208fd0442831dc068e034b044881d820647012b00d18008410e6001d032380bfc0006001904af8035c11ee044d025f809ec198a098b070f800f41e82046d01898236c22220df105f7804bc098e04c9026580c8c210606e7038381cbc21fe072b089380fa40e4a00e907c48046c18ee081d0578828241042082307ee41cae0e76072b034b81c1c0d8206e70841821cc05fe07f1039381a1c04be123108ef838f416fa0121014280ffc00d60c0705fd80d3c04a200428191c000c003204bf022680c4c1316095f047b811b4025601a300978132c099204c70230809ec1be2111100108006c10e6001d032380bfc01ae0cc5070f800f41e821261047e831dc068e034b01918449c11420885038581c8404a600e9004f8049c058a0281053480aec05af02d70603422860696034704c5825b418b60827017f83d0411aa08d9046b81fc4112206eb038581b140eb2069b03ad847440ed2075d06338048402ea0a43008d8047415ce0c39040c803c401be10c5008581cf4027e090906a5829cc1fbe036b088c8226e0a6a10e08448c0bfc04a6085b807482156013e066b80938046a064708f70001823f418ee034b01a38006412be098b013d825b418b60827025f811340626046d00958068c025e04c905f7811841be20021000d800740c8e00d706628387c007a0f4101ff83444095e04a901908296c049612c1029e84bbc035f00e90442828f2025f04f702518127a02570647017f8000c0032095f006b823dc089a04bf013d8331413160e1f001e83d0408da09af01898235411b208d703f88236c24c20ecd019d80cd425e6108303358131c099204cb0260819dc14b6058d029e814e40a8a068702c9803b410360211009584184035e012f086d82144032e0f750809824e410b6032304a8821540d92069f03b681bbc16760ae5055282cfc11220aaf056b80b1c00160c7b015c8282418bd0891837781db40422081b00768236c107608430437838b41652002b05978303c0fb60bf3058680b2418f61092842ac03b4210602ff046a81fc411b60abf008084bdc14d20251012780484024601290163844d400fa0cf1006082ef40572081100298213c075e029507514214611aa08d9046b845940da606ab0605404be135e01af07a08235410160f9901918254c096e012f07208203c10720d29034884b321073004b002c820de1a5a073e8407c37cc246606918090820b4023504b783ba8472c0f9101af8830823540e320edb038681c84025e1013000b804041c820a690094833c41956005f00c1c34b40e11012b82c98420c05fe07f1025b812a4049612fb030b84bbc0056089500c1804ac035e01aa8343c420c11aa08d9046b8236c0e4e06e7036081c1c0d2e072b039d8472c16760b3f03ec82cb4163e0b0d033fc19ec1272085b070d8215410a60e8e833dc236411ae100904a2419de11ee095f018980cec1d9a11b308028453a0cd708f7001e8000c0626001904af812fc066a0ecd0226809ec198a00d7019d84bcc1d320647017f8262c1c3e0f4103f8819ac09e9) (ReplayFast.packedGroup 2 0x7aa803dc1dec0ece07d500728095c25ed002b825f849840006001904c58257c002e013d00d483b3401ae0313047b831ac1bde033501fe8008c026e0135001580bfc1a9e04c70265800f404a607650023c40440eb5003d89618185c0f4d002b800180c4c0032095f047b812fc002e01a9019a80ff41bde00d7009b804f4026a098b0226849840fa2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x33501fe837bc18d600d7019d83b340342013d009a8262c089a12610011800ac0a0a0df10237804bc095e04a902638132c14b6049b0182801ec01da024b030b81dbc25ee) (ReplayFast.packedGroup 0 0x15c005c0352))))
def a9 : List (Nat × Nat) := [(11,0x64830013208503c81800b2048), (17,0x1f80f807083601ae0d5068030016c0b405602800f2068030010407002c), (21,0xe106c035c1aa0c906002a414009904a022010a0790300164082030), (30,0x1f80f0066030010007d03a01a00b8050022010407002d), (35,0x3c01980b404001c40d005c028011006802d), (149,0x2a010c06802300e006e030014805801c007), (151,0x7083701b00d706a834018e0c405002500c0054), (165,0x6c035c1aa0c906002a014009904281a008c04001c00c003000e), (167,0x2a010c06802300e0052026012005801c007), (193,0x3c419e0be054029805c028), (215,0x5a02a00fa07403401040700350148090028008), (330,0x3dc1d40e6072035c16e0a2), (363,0x5e01f00b904001fc0fa07b03c81a007e035), (603,0xfe06b02d815009703c81a00ac04101c00c0052007), (821,0x9a830010004101e00e0060020), (827,0x3841be0da06c035419209c04c8214090018), (829,0x36815809e04e0214058006), (831,0x188cb260da056028813808502100b0044006), (835,0xfe06d02d81580a804e025c10a079034010407002c), (840,0x94830010004101e00e006000f), (917,0x2820ce06602a010a03001680a0040008), (1031,0x1800a804302000d004602080f007003701800a402c007), (1051,0x3c419e0be05b029806c02e), (1052,0x78833c17c0b601b00a404e007), (1064,0xd604e02140ac006), (1066,0x6002d010007402080f00700350180090040014), (1069,0x6002d010007d03a01040700350180090040014), (1096,0x30016807d03c81040700350180090040014), (1098,0x53019806c02e013408600c), (1100,0x13605b01fc0ec072035019008404101c00dc05202700b002800c004), (1101,0x7883b41d20be05782a814c02e), (1104,0x50419c0c005b02a011a08604001a008c04101e00e00600290100058010007)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3130226812fc11ee084b04c68261c13121141068f836f4256e07a5004180094003e0021020081c6c23160887010c4100618d6034101a281cd40ec60883018fc206c04af0b6b07ae4020e131207a5093081f34131a0dbd08a0823dc0006001707dc81ddc1f16095d018982354097e10d1019d80cd40ec6032d01fb80fec249e071b08c5820241006088706cb8271a0033001704ae8000c0626044d046a8236411ae1261025f823dc01ae001904c58095c01060477032a821cc0036066900108067403460e1f023681f1c0e32065f032980bfc1f1a0cd30256834440aa6031f02b281ccc0c8e0be304b981664153a0cb3027a8263c0f4604c9032d825141fda02110726810040ec1064784cb826841ae6049b032c839220acb08f704c58387c089a046d04d78257412d608fd062d83e5419960a9c82a9c1c64110a08d5046c80cbc096e092b0428412b60f920885017f80fac07de0775083081d8402020bf9007482a7a08ef098b04ae80c4c11ee0ecd019d80cd4087a0a5b027a809d6131e100501bc4020e04ae001904c58000c002e095d006b80c4c089a08d50930812fc11ee096f01fb831ac1ffa0d11032a821cc0036002100ce8387c08da0d2503e381ccc0cbe04fd032983bac05fe0e41066981f2404ea0083047f8195c08270c470263808f608ee04748041c1ccc0f8a0201007683bac0c9a087304b7823dc0f4604ad040d82294048a023d05b683a9414fe007d0041819241766074a813ac03b40f8a08d903ba834741b820c470122812b204af001904c58005c000603130226812fc11ee0257013a819540cd201a3070f811b40cbe0413071f812bc09520a9d024d811ce13420be28209c498411ee0003000b83ee404ae0275000d811340caa1111000c8262c1c3e065f025f811b40ca60301017f80c4c12ba01a300978196c099204c7033481a2417de00d7046c8235c11b6043b01f7810f408620435052d8137c09c204a304a28126c049609a102a782f8c133a09bb04dc8199413ce064f01f28420c06fa04130346803b40422081b05268107e0582007c8209c1c9c0e760725053381cb207cb0fdb062d40c0611aa071f038081b740ef6007509198267a04eb0257000b8006413160689025f8257400060bef047b83ee401ae031302268236411ae1261086880cec066a0eb9021d80fe4087a0431021a832cc14b604f506e7809d4236604af02528132409960593009a80684026e046f024d825140d1609a102a78266c137609b902858279c0aca02ff097081a1c11fa036b091b4095e002e001904c581a24097e095d000182fbc0626044d0930823dc07ee0c6b07fe838fc0caa087300108067403461111070f811b41a4a03d3032f812a41dd611ad0263813240cb6049b08eb8199c04ae0301096183b0c0f4e07b3040d8293410420b668180c0c4c11ee0c6b077581134040a047301a08483204af11d703e881ce400ea0fb303d4400660006001704ae8035c0626044d046a84984097e08f707c581f34003207c300ce8066c1ffe0ecd086880cec066a077707ba81d8c002a03f7021d824e412760951092781c6c1dde0c47062d8387c1016081d03d281cd41e82013d810883a5a0033126103e683e2c002e095d000180c4c097e08f707dc81ddc00320257009e80cec0caa001b0180404f61f16126103e6823dc0006001707dc81ddc00320257038d8221412ba00d7046a812fc065a03010099804f4246611cb095b82084103e07cf080b81d320603071b07c58113411aa08f708888387c08da12b707a08118424650257838d80bfc1096098d04c484504231607a500ff83b8415750019893081f3405fe0f8b000b82574000603130226812fc11ee03f708b0831ac1ffa0e3f03e583bac0e6a065500108068c0402120b007684444256e0019070f811b40cbe04a9055d8127c049602cf0015c196c25110019843981cd413120d1f03d28192410360b6b07b44005e00060313022684984097e08f7000c8262c12be0017009a806a4027a019b00d0804dc1d9a033b019a800ac0f1a078703b58095c07a600cf02638132c0f02015f018081c3c25e60729040d8084410fe015300ae8156a0603078103c680c4c11ee0c6b06f781ca40eae0253059a4057e05f203010072c3c540f1d002b800180c4c0032095f047b812fc002e01a9019a80cec1d9a01a100cd804f40266098b02268498401ae002b007281f1c05fe015f02b18159c1de20d73052d80de60992114e80afc1c64110a095f076681dd4062608f7019a80cec089a08d5074c84bcc067a07330428803b4002a080e8072c00ac0006001904af8035c062608f7025f8005c03520335019d83b34089a025709798420c00060019025f811340626098b04af8005c034208f700d480cec07a604cb026383ae411b208d705f7800ac01ae0335012b83a64067a0945076684bcc065a0137009e804d4026612610072815941be202ff0343803b40b26081b010884b8402a6024b00b18057402be04a90252829a4246a0ae1003e811bc14b610c5008380404069e0545029c81cfc18ee0379055840f4e09ee036382528127a067b095f01898113411ee0859047d830740992033d01e9831da01cb098b05f78235401ca02ff06a48131c099204cb0181803b4060a0323040781de42022076e8191c235411b208d70761840441c6903058389840440e390303839381c1c0e6e072d033d837cc04f7023b04e44095e12be098b047b815a40ace04e302374039611aa071f038081b740fa2077b04cf80c0c23960df3091981f5404760827003a8208423fd002b80018006412be00d70189823dc097e001700d480cd41d9a019b009e8262c24c20c6b06f780ff400560881001181cca0057000301898006412be08f7025f8005c0352033501fe837bc18d600d70766804dc0336013d009a8262c24c2002b03e381ccc0eea0761017f803b404a612f703e48036c0a0a097102c6832cc09ea0e0f03d18132c252100db83e380bfc0f8a0d49003dc131c0749002b800180c4c0032095f047b812fc0055) (ReplayFast.packedGroup 3 0x323c21fc0ec6073501a783f1a0aa700030226811dc03521111095b823dc097e008302368387c03460021000f849840f9a0019000b825740626096f01fb831ac1a4a05070284838fc0e6a07cb06de812a41106120b0615808040496049f072d83ecc059e0a0f03d28377c09a304d1015a411de010608f700018005c1f720777093081f341f16095d01898113411aa04bf086880cec066a0763019680fdc07f6071b040580144043204010037801fc08ee013300a7820a4104e12b7040f81d3412ca0f9d062381cd40f4a021106c3411de0e360f8b046a823dc2222046d095b81184029d0401847b8009c1f910219838d83fd423150083893081f340006))
def a10 : List (Nat × Nat) := [(11,0x32418009904281e40c0059), (12,0x32413208503c81800b2041), (21,0xbe03f01ba0c104c82000fa074038810405a019), (61,0xfc07803841ba0d606a82d00fa07903881a00ac041), (65,0xe006b834419209904281e40c0059), (109,0x7e03e01e00e106c03581aa0d006002d014007903401800ac041), (114,0x100070835c1a00c004c81f80c0040), (158,0x5602a00fa068026810407003501680a4018008), (175,0x1c20d7068030013208103e81e40c0040), (268,0xe006a832415009904281e40d2060), (286,0xdc068033c19a0c7062023c11804c), (299,0x5601f40a004d01a80c005a0240100038018008), (314,0x70837c1ba0d606a832416c09904b825010a018), (317,0x9483c010007d03881a009a030), (384,0x1f80ce05b02a010a07c0340118082016), (385,0x3c01b40cc05b02b015009e04e021410007d034010406002c), (386,0x1e00cc05402000d005c028011005a028), (399,0x2b00fa05002680d406002d012008001c008), (401,0x1e00cc04282000d005c028011005a006), (414,0xe106c03541920b504e826410a054), (433,0xdf06e03601ae0d5062025c128054), (444,0x1c20df06e83681ac0d505b025c10a056), (489,0x7083701b00d706a83401880a004b82500c0054), (498,0x1a00ce06482ec1600ad055828013c085), (512,0xe006a832413208503000d4052025), (521,0xe106a834019e0cd064831c1880b0050023010a04c), (527,0xbe82b00d803c01800b405400c), (569,0x7c03d41e00e906c03401920c405402200d0048), (571,0xe006b832413208503c81800b2018), (598,0x1fc0f806b030417209903e81e40d005602080e0052020), (616,0x2f80fc06e835419a08003e81d00d803c), (681,0xe006b832415209904281e40c0059), (690,0x3e01c20d806a83241820ad054026412e0850340180090046), (803,0x3801aa0c904c822010a06001a00c4052025)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf785aa8046a010707c10294818a40c7a04a90304812d40c6a073102e9811841996061902fc81eb40c0a07a103018171412e2060b046a8235c11b605cb04e983ed4180603a101d48171c0bde121902bf81744073a05d7072f8150c0a320e5d03158188c0bfe05b48023c1efc0f0a075f0074821d41aa207bd00078046c22de024503d082aec18560447047f8080c0e62047104b4806e42509002589308000c033e07bf03c2823dc097e01a700a181d7c01d2128f00d68006410ea01a5013c814241f760fe50885811a41f460d6d0475823a40f4212d3019d806dc166a032d003c81cc412e21239094d84a84003f0519056b80ad405920d54800cc1e1410ea07bf047b82474131a098900a1835440f7a07a103af8005e03fe001580db82b5a000708d5046c8235c11b61261025f823dc0006044d000b8257400320047000a8262c01060647007b800940352001b000f80084033a0e1f023681f1c0e3209af00c48214423460cd303e480be403ee097302cc82a7419aa047b023c8312407d60775055f8369404330f2503a5407de12ba08f7046a8113413160e1f00c48214423460cd3038c823640f8a088700fb8165c08720cb304b2825ac0f460c5d03a581ccc103e0df680fbc1f141f2a0e5b047f822940f450189838c82574062608db047b8216411f60c1b0264831dc0ec20a7507c4403de0006001504c58020c0c8e0047000c8005c12ba03130930812fc11ee0ecd019d80cd407f603f9007b8066c026e013b061381f1c0e3201f703e28062405fa07af0669841840f920dbb060680a44200d01f782cc82a7409ea098f01bc4062604a60775038c8262c12ba07c5017e8221c242e10cf03e481d2c0b220ce7052d813d4129e098f08a7403de002e000301898257411ee04bf019a80fe406760ecd000a8262c01060647002380064089a12610236803dc19a6045b08308159403120599054e813d4131e04c9033b406260626095d047b80cd407f203fb086883b341f2a0e5b047f820fc108a0df90679819cc1e3a0c0d017c8094c04fe068d0569822940e3900f7847b8005c12ba04bf000180c4c0676001504c58011c089a018904b981664153a04f504aa8401401ed0189847b8000c089a001504c58011c11aa04bf07c68387c002e031304ae80cd407f2008303238236417c6039704cb82684032e018906b98392409350083800a8262c008e0019000b82574000608d9046b8236c24c204bf047b80fdc19ae100f07fe816440b3201a900ce8068c0f8a0e1f07b2807dc1cb608a503d183854098e064503b040056008e001704ae8000c0626044d046a8236c24c204bf047b83e2c0f9a07c300ce8065403360fff0766843440676033503bb81d8c002a101301fb80fec07f2071b0927808641016005102008387c08da0f8d00a7801bc135e081f013f82afc0e9a0bf90696836f2008f0019000b82574000603130226812fc11ee008304c581a240aa606470023806a4034611110236804bc098e03ef071f812bc199e0a9d023b40fbe24c20003000b8006411ee0fb90041812fc12ba098b05f781a240aa606470023800940352001b0010811342222031300d1811b4025e0461032a8132c099204c7046a8236411ae08db01fc80fbc0cbe0477054e8137c0946024b033381f5c10fe007f087c81b140d36075503b482cfc05f2025f059d8371417f507d781fc8432c0e26070d03908084405f2025f061a80b4417f5065f81fc8262c12ba08d5046c8235c12d608fd062d83e54189e0bed066c41956098e095d046c8235c0e3e077b03ea81ed40f52064d06d28227407de075104b28322c0872064982cc83952008f000300418262c0aa60647000b81a2411ee0fb9000c825740626044d0930812fc21a2033b019a80cb407f603f90324804cc026a01a1009b804ec07a604c702658195419120b9d02cc8197c0fae0803045681d94008e07248456c094c0cb60727039d81cb40e6e0bfd0414c221c1047029104e44200e060a070683ebc0fe407f6095d047b823f41f260c77034081e9418ce023b03e581d941392075a83e5c319c04760253034681a2c1392077883d2c221c10f2074e8345c319c04fe023b0617827240fa5068181fc823541db610cb038681c840e120ecb06174197e0e3e077b03ea81ea40ece07d106d283a740ea20f9d039c4195600060083025f81134062608f7000b825740676098b000c8154c0c8e064900d080f4c099604c90263804ec026e0135009980cd407f203fb019683ae421a2068905f783ee411aa08d9046b8236c24c2064d032a8197c153a04a501258199c0cd2087f003f8308421f206c5034d81d6c167e0211059d82ea402ba0bdc803fc21fc11aa08d9046b82b4c004e00f3003f82b8425720e3503b7819f600a2014e8334c432c0e260721017c82cd20ccf08d5039381c1c0cf6073b039281cbc00a202f905fe8199610420b58832fc0fe407f60657032c8196c0eca075b017e840420cb7087f05698009c0a22007f07ae81e9a0cb310cb0389829f40e390657839381c1c0e760725039781cdc05f2025304438485a0cab12610001823dc002e0fb902a98020c13160647086882574097e0313019d80cb4066a03fb000c819240266064d075c8236411ae0bef02268068407a604c904a28131c07f208d504b5823f418b6040301f2831dc246e0bed022080d240b3206530254811bc0a16099904d5826c421c20655033e80e6a0cab068102904194e0936024b02a7826ec0c9f09b904f34193611aa08f7038f81c040dba077b003a81d9c133e005100a78009c00660fc7039c419260626095d047b80cd407f2098b034481134222211b3054e813dc1cb604c708eb4191e11ee013907a08387a0aa7001700418262c0d12001904ae8000c0626044d046c8235c097e08f701fb8335c201e0ffd071f81664035201a301e9844441c3e04c70284811de23ae0e5a8041c23dc0006001707dc8113411aa04bf07c581ddc010604770012806a400361111023684adc08c20553038d8086400a2014f0966810040c8d) (ReplayFast.packedGroup 3 0xcb046907d1835b40ee608eb047481e8425a607ad00db8185c0e62008300dc81d7c223e03f100328019c00d20339060280cb401e200f680dcc007c25420189844484a72003f00e9000f4020e0f0a0d5103de801e403ea112f03af40096000601a5047b812fc24c201a700cf806b400320bf503c2821d40f7e0eb7030e817cc0c8205fd00cc8183c0b8208d5031d8184c14a6014302f281dcc0bc2128f03af8032c18a2062f07cf803a40bce0025030f8011c1a4a050504b8847e41baa045304758111c11ca08e90885835b4247209210230817d40f4205bb019d80cd425a601b7059a80cb407fa061502de818dc25ee008304428202c00a2))
def a11 : List (Nat × Nat) := [(1,0x19209904281e40c0059), (10,0x7e030010007d03c81b00c204d02080d4060020), (11,0x7e030010007d03c81c40c204d02080d4060020), (12,0x1f80d806a03441920c0054826410a08003c81840a8018), (15,0x3f01e20ed06002b410007d03c81d00b804d022010406a020), (18,0x3801ae0d406483001520a004c82140f2059), (35,0x3f01e00d806b83501a00c906002d015208804282000e80680308150090038), (50,0x1f80f807403901c00d806b83501a00c906002d81600a904c822010c08504001f40f207403481840a8050024011808804101c0080030007), (63,0x3381980b605602a010a07d034011807003501680a402c008), (196,0xfc06603000fa07903a01c40b80500268110082035), (220,0xfc07c03c41d00e006803301800b005682000fa07903a01700a004d022010406a020), (268,0x7703581760b005302380ac02e), (571,0x1fc0f807803381980c10340180090040), (803,0xd5068032415009904281e40d2059), (804,0x4041fc0f807083041600680300140090040), (806,0x1f80d5067032416c0b4054026410a07c0340118070016), (807,0x3d41e60be05e02ec1640aa), (809,0xfc07c03901b00d5069031017c0bc05d82d015409403e81e40b2054), (811,0x7f03e01e00ce05b02d01580a803e81e40d002c), (812,0xfc07803301820b905402640fa079034017005a028), (813,0x3f01e00cc05602a00fa07903401700a003801a80b4052008), (818,0xbc821809e0460130058010007), (820,0x3f81f80cc06082e415009903e81e40e805c028011005a028), (830,0x2a010c06802300e006e029012005801c007), (832,0x7f03041720b605702a013208504001f40f206802300a002c008), (837,0xfe07c03c015a0a504282000fa079034013407003701a80c0052008), (978,0x7802b8062029), (997,0x3f81f00f006602d81680ad054029410a08003e81e40d003801a80c0052008), (1003,0x7f03f01980c105c82d815009903e81e40e806802e00b4050019), (1025,0x1e00cc05602a010006802e0140088028), (1041,0xbc83c010007d03881a009a030), (1044,0xbc83c010007d03881a009a029), (1110,0x1fc0fc07c03c01980b605602a010007d03c81a00b805001c00d4052008)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2630057801c40e220713010582b2a069b0875046c8235c11b6071f038081b74162e079b035a801d40f6a07670442800cc133e0b4106e38227c0c8a080b03ef82a6c00d6012100f38290c1a12011b00f28218c11160ef281a2c1134222207f101a283b34069a078d06db81e0c0f16076b03878492c1042088705ee8052c0476046104e4841340f01034d81a283b2411ee0a7701898113401ae021501f980d3407df0e1f023682f8c07d704a905e940d3611ee0345053b83b34089a0ec9006b8085407e612f306a8821d4065a111101898235411ae08db04258244c123e0989068f80f34069e034d024d812a41552050b04d5826c407d603ef007682abc024602450570830ac0f4d03ef839381c1c0e6e072f03968488422b609c90391845d4075d03eb826181ea207b308f7053b80c4c089a03cf013680f4418ee0daf06b9823ec06bf0a9b026a40d160626044d046c8235c11b608f7048a824741cca046d07ca815a40ac2034386bc80ce2042b03130226823dc14ee0ec9074c815a40ac60d7905544019600860019018981134000601a500cf8069c11b208d7046d812fc11ee0277013c83d040c8e0e210554839941a3e120f053b83a64079a0d788021c000c034a0019022684444062601ad00cf8069c24c204bf047b8349418d60fc500418083400ca078d03c181e2c0e52076b03ab8094c113e00c90021814441c3e0bf5054d8141c0c890065847b81134041a031307e2831ac1a4a0875003281d9c0eca075503928229c185600cb012282aba041b11c1048a8019a00cb08f70226834941aa20875018983f1418d61111046b80344041200e901298046c024e0245014280b1c00860e1f05fa811b40a0e059b013e80d0c122a0c77003380d1406c2064500528345c06720a9b0468812bc096a04a9022182b5c0576049b026280194112608c502a7826e4133a035f010080834042a079903bc81ecc1c0e12f70131839841599035f81298034410ea0727039b80464114e128d06a084a1a0687050700688354410ea0313047b831ac14ee014301b0819141c220a9b02214010e062608f7063581134123a0989068f829dc0286034501a180ff400860a9b03224082601a20d51043a80c4c11ee0c6b02268444411b208d703bd81ed40e7207d108c98227c243e0adb077f81d440faa024503d48258c1e360abb04c4823fc1f460e11010480d7c06c20cbd07fe834f40377090f07924020e062608f706358000c034a04bf022683494035a019f00d38236411ae08db0930809dc04f2027102848387c1f460e65068f8050c068a0343060482a6c0087004303c681e2c0e52078103ab803cc0402088306bd830d20087087506a88010c0ece075b097d81c9200870d51002182b5c00ca0faf010081e9a00cb01ff097d83fc2008707a9039c83e6c0fa100198001806b4034a019f00d38235411b61261025f823dc1d6e0785043a800640e2e00d504428202c0106090f048a8246c12b600430032847e40376075f092180c4421ea0df30839848c424460abf009081f040753052906848040c075d01bb875b81c5c1016078504428035410ea07bf0074839f41f7a011b009083e0418ce120700dd401960f7e0785043a801940e2e00d5047b81ef4001e03a903af80c4421ea1225091340ea60f7a0eb7038b8202c0f0a0885006a821d40f7e00e9073e83ef402360121012283e0418ce0abb090380e5e04060ad08021c020c1236000300cf806b424c207bf03c2821d400320065075b81c5c10160885006a8235c11b206cf035382d040f2606f500d28069c11aa07f1046d812fc11ee0279013883d0423c20fbb07f2807d403e601ef0885811a41f460d6d08fc84a8411d6045103d084b4c0f5a01b701098185c25220d8b03988490c1032050f00288391c1172015b07ac82e440fbe004300398048402ea0b6305d6837ec00220379806f8399a02b7014100ad80b2402f202bd01adc232402dd008380018067c035a126103df81e1410ea0019003283adc0e2e080b044280354034a01a7046d812fc11ee0083007b847e405f2075f092180c4421ea0df30028848c42446012103e08259c24360bad0684844940a5212d300788040c0e62122b069880d1c09fe053d028783a241c8e034184dc80bf6137e03da817cc3adc0e2e080b03c28221401aa087503df823dc01d20e7d07de8046c11fa096d009083e0418ce09d5090380c2c03770ad1028a81464002a07a0807bc1efc0f0a0875003281c5c110a00d5075b8235411ee07bd0007806ec2222046d096981eb408c2121303a4803dc0ebe124309568426a01ef07bd075b81c5c1016078504428035410ea07bf0074845bc1f7a011b03d0823f412c201210122809b418ce0abb093d8027604060eec8041c000c033e01ad093081efc0f0a0875000c801941d6e071704058221401aa01a500d382354097e08f7013c809bc04e20f4108f083eec1fca01f500f9807bc22160f9107d1835b4247a0f3b03b981e8425a60967084d80144036e12a101968185c0426009d096e401960f0a0717044280354123a084b04c6826240f7a11e103d08368c22de0025818881d7a0033000300cf81e1410ea126103df83adc035a01a500d38235411b208d7046d812fc11ee001905fa80094122a091b04ad8019401060d250282847e41baa045304758111c11d2110b06b6811840f420fc50969806dc0ee600f703af8447c07e2088504058014406720e4f019680d6c16de0b55040d82eb40e6200f101ec83724151201f784dd8391a01ef07a1028281e140f7e08f7012982cd40e6201b9000f80ff4255e067106634020e000601a5047b812fc24c201a700cf806b400320bf503c2821d40f7e0d5103de8003c008e031101a0843d400ce0a8303b98114c0f4201b704e484044048a073106a3801a601e20bac8023c067c0f0a01ad00d284a3c0ebe00d100234019e0fe20c688032c00941236000300d2823dc097e126100d38067c035a001905fa81e1410ea07bf075b8235404ee02790138814241f760fd107f28442c00c9) (ReplayFast.packedGroup 3 0x54b049b02a7826e41376099d04db80a84054a009700598098c015a00af01ff801c406720711038a84bbc095e0acb01058381c1c96047102948108c0af90471889b81c2208b708ab016a8234410ba048302548391c0672057101ff80a84078200b301528025a07e30a9b00748094c062608d5082b8135410be048104ca8263c1ae6054f04dd822e4136e04b9019480fc4107a082f044283b6c0e1a12f7094b8355c0e4200a502be84a641f7e027d0202829a207e300e90129821d402360ad700908049c03d2028501638079404fa02bb016a80fc207fb034b07b940fc6118a1135012983ab4014a0893015080a94012e))
def a12 : List (Nat × Nat) := [(12,0xe006b83501920c004c82140f2059), (18,0x1a809904a82140a8034), (33,0xe006b83241800a904c82140f2059), (35,0x7e03c01b00d706a03401920c005a02a411008503c81a00c2059), (50,0xe006b832418009904281e40d2059), (51,0x31016a0a904c8230110085), (52,0x14006002f410007d02080dc060020), (65,0x1ae0d5064830015209904281e40d2059), (78,0x6e033419208503e81c40da04c), (123,0x1f80f006c035c1a80c906002a014009904282000f20680308150090018), (173,0x3f019c0cc04001f40e806c03581700a004f026811808800e), (221,0x3b81760b0057829814202e), (251,0x1ea0ea07303901660a2), (260,0x3f01e00d706a83241800b6054826410a08003e01e40d0061024010406a018), (262,0x6b831016a0a904c822010a018), (266,0x3601ae0d506483001680a8050026410a07902a0120070018), (338,0x2500fc07c03c41d80e406d03601ae0d5069034019c0cd06383101800bb05a02c015009904a023011408804281f80fa07b03c81dc0e807203681a80d006102f81680a804101d00e00660300120088030012), (380,0x1f80f106c035c1a80c906002a014009904282000f2068030815006a018), (382,0x7d83d01e60bc05a8290128034), (416,0x3ec1e60bc05a8290128034), (417,0x7a03601ae0d5063831017009904a02200a8018), (418,0x1f80f007003601ae0d5064830015009904282000f20680308150090018), (422,0x1f80f807203801b00d506703241800b4054029413208504001f00f20680308150082038), (429,0x14e06701ec0d6050027812808c00e), (431,0x7e03801ba0da06a8330138061), (444,0x1bb8afa0a203e816808404101e808803c01c), (459,0xfc06002d01600ad052027011807d03881b407802c), (468,0x5001fe0f106002c015e0a604701e40c204101c00dc06002e), (492,0x1f80e006c035c1aa0c905a8280132085030815006a018), (501,0x1d20e506c035c1aa0c7062025c128054), (503,0xf807803601ae0d506803241880a804c825c12808804281a00a8048), (504,0x1f80f807883901c00dd06c035c1aa0ce06603101800b4054027013208504001f40f206803081580a804602080e006a024), (510,0xa8052821406a025), (557,0xf807303901b00d706a834c18e0c005d82d01500a204c825011007b03b81a80be0380198088030012)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bf04af8262c11b608f7007b83e04244611f902c68048412ce121b029483424224a011b09698040c0e6200f10915815fc068e0dc9027f83df2008b001900018069c00220311087180fcc20d6032d0190843d403c201df00f18262c035a01a500cf8235411b61261025f823dc089a0e1f032380cf42222046d0979826bc08c204a901808127c0936024b0263813041342054b01e6801141c8e0c81063b822dc121a0065004d802d4224a067b039781c9c042b08210919402d606020065040e8236411ae09450841823540fe2012100b180a14058e027d01d4844540e4e080b007682282013708d9046b825142106026b0090801ac1056080b095f84bec2011006581eb81c1c008702c70557400660022095f04c58000c035a01a500cf8069c24c204bf010a81c5c0ebe0019079d84782003302f9007b40046000601ad00d28067c033201a703f884984097e08f7000c8113422220043003280d14131a046d02308026c1b6e078303878492c104200b50008831dc122a08fd00e4c052c02a3087f0394400460fe20db7038780c4c21ea076b00288227c10160821046b823640d4206cb05a081dfc0de2044d046a8236c11ee034f01a3801bc029e072900f380cb40022087f06c080cec13ee084704ac8256c079a0b2706d7835cc16560a9b0597807940fb601c3076c402d6089a111103c181fc41b6e0821092581c3c0f1a08f701a28263408da04610710813fc198a11f901898235411b6021503ab80dc4122a0253054d831dc07fa0f89005a80ca402a20d7304c78153c136e0f4c80a8c256c1236090f042381c3c0fe20db704058236411ae0d3d00a883b5400de0741002c82b7202a30329044f8236c04fe01e705fc807941abe055d00e481e3c1e9a0e6307688391c0ada057c805ac1c3c101603ff03b580ce400a2032d03064026e0086001901898000c034e009b0068803540196070b087a81c3201370003043a80064089a08f7025f8069424c201a700cf806b40086006501a28263408da04610710813fc198a11f9088880c4c11b208d7046d8054421ea009b053b83ae41d9212f30196812a421060301024f8126c04960a9b02a580f341c8e0c770708822dc103a08fb026a8250c016a0d0908928046c111606e7036081a5c0e4e00ef01a1402d620ae0301043a8235411b208d703f88048402c601e9014280b1c03ca027d01eb802d40752076f057681c9a075303d706f98096c04c60e35057683aa4117e020b00a9402d621061135018081fc40169009b800c80c4c000601a700a8843d410ea08f7025f8069424c2019f00d68010c00ca034508fc8235411b6090f048a8246c18ee034f01a38420c0136071f038081b740ef6099f055f844ac24620df303a881f54024203a8804dc010c02a208f7000c8245418ee0347084180d3c12b60959048d8243c0626000300d3843d4097e01a509308067c035a006501a2847e411b208d701e780f640242009b00db81a8c0e260e77068381dba07b31083043a8236411ae08db0684844940236026b044581b9c0d8206970393803bc12860343884b82d0401fe102d06ec4026e000601a5000c81134222203cf082b8010c02a208f7048a831dc068e108301a78256c12b204bf09308069c033e01ad003280d14131a046d01a180c4c21ea087502308388409fe0cc508fc81fc411b6012100f480a14058e113500f28026c1286048106b98092c0a9603cd013e8391c067208b7019680f5c016b006b0038820ac101608c3095f83b1425f6025b005a81cbc1d5201c7010583f7401de12a481ebc1c1c149a0712804dc256c12b2091b04878236411ae009b069e40f3e02a208f7000c8245418ee034701a78256c12b2091b0487812fc24c2000300d38067c089a01a500d68010c00ca034504c6811b406860313087a8388409fe0cc508fc8444411b208d7046d808ac1a7a026b004d82a6c036e0cf7023a83bb4054709b50723409ae21060875046a8236c1a1211250383819ec0e4e1231055f844ac0206073b051181c8a013710830001821d4035a08d5046c8236c024201e9004d801ac107e080b00f28444c222a01c5055f844ac246a0dff08e34026e21060121089a807a402520123042e8000c10ea01ad00cf8069c11b208d703f88236c24c206bd034983b6c0e0e0715096781c34168200ed044f8357c03ca110d00e18071c1c260b27040b8282415e20e9f000581ffc1002009b015180d3404d6024f005f80eec0131034d816380a1410ba027d07068096c0ade02a081a1c0c4c089a08f701ec8245418ee03d701e780d0a054b04a9019c4054600060875000c8113411ee04bf00d284984034e019f00d68010c00ca034504c6811b408c20e21027f8331423f2111101898066411aa08db010a8243c122a095904ad831dc069a02a5038581d74110a0371054d8054409aa048104c7835cc0496054f04db812e406520755055f811e41a121125089c8477c02060725039e83b4c08f7052903b4411e60dd608db084a82c241662089f0385822140d3607590362821d411b208d703f88048403d20d0706f98116c03ca0b3f0552820cc038e000b0522811c614420a0880a8c0c4c0456015081b8c0c4c089a0ef1012a830220457048102628127a02a3075d044f81c2c110a069b03628256c12b2091b048a821d411aa08d9046b81fc411b60d3d087c82174167e0b3b065a8208408b6012100ba8079c14860d0908928046c03ca0d5f043481c9401e200ef00e48070c0ed2051501cd82e341f7e037101b58261402a20e47039e805bc0aa2022b02be4116e0e16006b063380fc6005a07248152c13fc11ee0915063b80d3412b6091b0487821d408c2098d02268236411ae08db032282a6c07fa0c9701f881454098a0d3d0152820bc108a0885043d822040e2a070901b580e6c12ea03b106ab814bc1abe01c504fe40a9601d20253043a8046c15ae089100908049c03d20285016382134014a027d015d80a9403ca083f044f801ac0e2902a5846282344226a085d01898235c11b602d504558116c0549) (ReplayFast.packedGroup 2 0x31307908387c1d92008302368349418d603610254835441c22049f0221808240ecd004580688032c01ae1242800cc000c002201e304af8262c035a01a500cf8069c24c204bf000c80c4420d610f50196801141d6e07170442833bc0f82009b07a08478403ea0f6f091e4026e20d6032d0188843d41d6e0717067781f0409ba07730028822141016))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1ad002384bdc1a4a050504b881f0408a60447091c83dbc031207a0804dc23dc097e001104af8000c034e019f00228006402860ded00ef8078c131601ad00d284984089a) (ReplayFast.packedGroup 0 0x4780f08077c1316))))
def a13 : List (Nat × Nat) := [(8,0x70035c1920c004c82140f2059), (12,0x1ae0c906002a013208503c8164082038), (33,0xbe830010007d02080e005a020), (34,0x1ae0c9050026410a07902a0104072018), (35,0x7e03e01c20d806b83501920c005a02a414009904402140fa07903a01a00c205902a012008203c01c00dc06a018), (50,0xfc06603001580a804001f40e805c02080e0050020), (77,0xd706a832418009904281e40b2041), (168,0xc00560100062029), (228,0xd806b83541920c005602a014009904281a008c04001c00a403000e), (266,0x150086034013c08c04101b80a402c007), (277,0x6d83601ae0d50668310128054), (337,0x1e40ed07303901960a2), (338,0xd806b834c18e0b804c8250110018), (422,0x2f414107f83f01f00bb04001f80fa07903a01a80d005c02d00e006e02d), (440,0xfc07c03901b80d806a832416809904281f40f2054), (491,0x5f01f80cc05602a010007d03a0170082028), (492,0xa003c41cc0c005b02c01580a804f027011c08504001f40f20680308104070024), (504,0x1680ac05280d0052025), (557,0x2500b4054029410a06801c00d0060008), (568,0x2820fc06002d013805c010007402800c), (573,0x1e20ef05a02bc0fc034)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0503464017e089a000300cf80c4c097e01a70008825741d9208f700d28263408da04a9024d8388409fe0bdf01258498414ee03f902a7826ec137204b5025780dc412e61111075c844f4035a08d9046b8432c0e1a005f02cc8131c099204c10389800640e0e00f3057780b4417fa0fb703904006611b208d704a28235418b6040305f68006200bf00030008844f40e1a01a5022684444259e095d00d3823dc097e0a77086583b6c033e031307648263408da04a9024d8388409fe0bdf01258498407f2054f04dc80dc4153604b502578025c035a005f0383803cc03be0c770708823ec0e2604d505778250c058602d1020882ff40e42058f06738161c0b060d590384814ac083a0edc80efc236c07fa0c96802fc1874000601a50226844440e2a089f0008844f40e1a12cf04ae8069c11ee04bf053b8432c1db6019f018983b24131a046d02548126c1c4204ff05ef8092c24c203f902a7826ec0bba09b9031c826741172062f01b882a6c0c2a04b5031a81824095e06190230817e412e6061f004b817c4065a05bd031b818140b7605f7075c849440bce05cd02f081794035a064102fe8182c0332060f02e08235411ae063b0309823f418ee123701fe8170c03920603038983a2c0bfe01df00418097c185e01c5014180a24051e016b00b8836fc1bf60db500f28232c0a5e021701118175c1076086d0438838040c52062b02a482d640416038f01c180e5400be062302f58339c0ba205d302e4818fc0b5501df846b823640d2606bd05a082c140e2a089f038684b3c0dc6097304c68236c0b1e0433021781c840032025f061780714050602890147836fc1bf601e50436821c41e8d01c982268236411ae022b0267801e41546040301f28194a012f000300d38004412ba0ec90196823dc097e0a7701fc80694089a111101898067c17be1251089e806b411aa1261021e810c4012e027107a08191c1c420fa305548347c2192040b0230812bc095204b501fe8127c093609a902a7826e40392088500fa83b0c0ef207b304058014410420f7080e4c1c740e1a0713052780b1c158200cf82c181c82012f001104ae8000c034e08f7025f829dc086a0431021e810ec10ea0ec9019680fe4034a044d088880c4c1d72019f05ef84944227a01ad046c8235c11b61261004b8262c03be11b3070f811b4023e04f90342812a4096a04ff02638132409820301024d8092c128a054f0329826741372067901f280df4210600cf00e481c940eb600ed01088206c083e0aec8067c10f407f210cb038680f5c010602d106174025e0022095d00018069c11ee04bf053b80fe41d920313022682f7c227a01ad00d28067c033208db09308025c019e011f068f808540e3e01c303b340856089a031301fc8047c1a3e098904258236c01a201c303b281c940eb602010076800b40413081b07524070e1f120f73055480d44095209a9024d4047e0626044d047b80fba01a303f9086581c740e0e08a7028882a6c036e0ef10322826841c0500cf84ae823dc14ee03f90226844441d9208d5047e83e54131200cf038f81c040dba07b503e881dec0f52115d04cf4033e12ba08f7053b80fe411fa0f9504c48244c10960c7701a480d2c0862043d021d821d41d92032d02268444406260bdf09288235411b208d703f88236c06e20a9b005a82214019e0c2103b281bac0d8a0759034d81d740eb609c900ff8456422b602cf01238093404760a5f057282cec03ca045b003882cfc0386083304158014c00920055072b8054c17a2073d03ef8303c1b5a03af03f0822f40a6212bd015e815ac153100cf84428094c01d200d900678047c01fa00d105548142c135609b1062b80ebc157a07448068c221408c204af0254812d4093600d1007bc26e40a9d00d983bc82af40edd00b5886581c7401b20712804bc004412ba000300d3823dc097e0a770218810f408760875076480cb407f201a502268444406260eb900cf82f7c24a2113d00d68066424c2098d0710813fc08da04610257812a4096a0301024f8126c04960a9b02a7822e4137209bb004b802d403920c2103ae81c9401ee00ed07c381cf4188e00fd03ad80b7414a101c9884180c0411aa08d7046d803a41f120e11006881c9c147e076e8068c072401a2011f0080835040f6e0215086d403460242028506f982ff401a101c980e48047c01fa010102c181d4a03930121014283dec17fa0583086d402d62106043b04ae8432c0e1a00b5007483e1c0e120c47007e80f5c058e0d12804bc2a6c12ba0ec9019680c04131a08f7053b810d40862043d021d821d407f20313075c8113417be1251046c8235c11fa0c5b063b848dc104e0019003c84afc016a105700f08025c1842075d007bc029404be0d5f0147809f2014b0d4103b44025e110a034b0180821d411aa08d703f88236c01d200f7015a81b240d3e076d037781dc4058e02c500e48047c014a0b7f04478025a03c3051900ff833ec0422039a80e4c0d2c11aa07f100a78202c00ae0c67051e809fc03ce0a4304308003417f20d5f00c4c09a404cd00f7807482214246600cf008f8040401a30d41086d4033e0242012701428360c00e100b5821e821d407f210cb038a81c3401060c2f004dc0a3c1abd008386a081c8200f3022b0022c133c1289001981f28279a0023000300d28067c034e1261025f823dc0022095f00ef807840032078d03c2811340626004500a18020c1a4a0c6b03ab81e2c008f05110394401160fe2001906db8000c034a019f03c28113422220783041080044034e0f2104af83b340ed600cf04c5823dc097e046d02308387c0ad20ec903878191c25e601c8800cc000c002201e100ef8078c12be098b00d680694033e01a70930812fc11ee0045000c8050c013607bf094781d7c008e050907dd83f9408d20fa306b6823ac11ca08e9003c81e8425a609ff04b884b84065a1239049081cc42536001f09514011e24c2000300cf8026c0f7e08f7025f8004412be01a70022800640286075f0074837b40ee6128f00d284694008d) (ReplayFast.packedGroup 3 0xc4605a2028305f882ef40c5605d702d740be60a5205888162c235411b208d70682804ac1c6902c383018209c11fa062f030a817e412e6061f02de818dc0bce05cd02f0817940c8208d5046b8236c0c76042d020c80eac083603a301d6818fc042a062902f68175c03c206230135821fc186a012b016882ff421b5026b82e8817ac0ba6039b02d6815040c550269830180d2c0b8608fd0317825cc0c3e063702f3817340bc205e50320818ec0b1e04330217814e40a7a0547031f817ac0c4a062b010a8085c074e0879002480e6c00e200f30133c0afc15dd02178314817bc0b9205d7087080e1406de05d302e7816b2042b))
def a14 : List (Nat × Nat) := [(8,0x35c1920c004c82140f2059), (12,0xfa06d034019c0c906082c81600ad0500278138085), (34,0x6e83681aa0cd05d027812408a), (35,0x7e03c01800ac03e81e40e206802e0140080035), (47,0x78835c1aa0c9054026410a07d03c81a00b2028), (60,0x6e83601ae0d5066831017409e04a0248114054), (65,0x8003e81ec0de05782a00fc028), (75,0xd706a832415009904281e40b2041), (77,0xbc838010007f030817009e020), (82,0x8003e81ec0de05a02bc0fc034), (90,0x1f80f006e83301820b9054026410007d03c81a0082028), (103,0x8003e81ec0de05f02a00fc028), (104,0x3f01e00d806a83241820b905a02b015009904281f40f20680308150090028), (108,0x7e03c01ba0cc05b02000fa074034010406c035), (123,0x3f01f60f807a8390168074), (143,0x1f00f006c035c1aa0d006482a013209704281a00a8048), (196,0x8a83d80fc07703901980ac036), (225,0x6c035c1aa0c906202d01580a8052828812e09402a012006a029), (228,0xfc07c03901ba0d806b83541a40d006703341920c105a02c015e0ad050027812808503e81e40b2054), (239,0x3a41680ac054029410a035), (240,0x4001e20bc05802bc15a08f04601f40da04d), (260,0x3c015808003881b00d005002680f005a024), (266,0xfe07c033016c0b4054021410007903a01a0098038), (267,0x10007f83f81fa0fc07d83e81f00f607a03c01de0ee07603ac1d40e907383981c80e307103801bc0dc06d83681b20d406903301960ca03b817c0af056829814a02e), (307,0x12907e02000fa074030813407802d), (308,0x1fa0fb07803bc1dc0ec07583a81d20e7072038c1c40e006c83301960ca04041f80f807883a41980c105c82d81680af05682a014c0a5047821410007d03c81d00d006101c00dc06a029), (309,0x8003fc1fc0fd07e03ec1f40f707b03d01e00ef07703b01d60ea074839c1cc0e407183881c00df06e036c1b40d906b83501a60d2066032c19407883a41780b005682a811802c), (353,0x1fa0fb07803bc1d80eb07503a41ce0e407103801b20d3069033019408003f01f00f107483301820bf05c82d81680af05682a011e08504001f40f2074034017008c03801b80d4052016), (354,0x330150085034013008c03801b80a402c00e), (380,0x8003fc1f40f6078837817c0af), (392,0x10007f83f81fa0fc07d83e81ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b03541a80d306903301960ca05e41f80dd05b02000fe07d03b01d009a03c01c00dc052016)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xec300ff82724059e024701248093404760241015a844d418ce007107568038401ea08330415820ec0092089506fd807940d320e6e800cc257411ee0a7701fc82f7c089a031307648047c1a3e034901b882a6c0696098904c58247c12320913042580cb40b7a1111092881fc40d7a0693076d8432c0e3a0715096781c340cb207130129807fc003200270705820240a16099b04cc826b4135609b102a7814841ae6049b026a812941262085904a780e6c06de0243039080774083209f902b980a741e8a0ea7043e80a7c0522023f01208301c011600ad0087835dc014102438129830bc242e01c501478078e108201e480eec1c840393041902be4009e0e26071d00ff8188c0ba60253038684b3c0e2a0edb034981af41536061501a58170c06920603030e816ec089a05f702f3817840bca05fd03058170411ae07f1031d8184c004e0481024181214095204a50255813541cba06070554824c410b2094f02ff8142c0bd6099904d5826c40a42039b01b78173c0392057502b980a74083209f9014f83d141d4e087d002d8427c0522023f01208071c180e008b05c2802b4001b000d0050407260b920629031a818640bf2062f062881c540e3a062d030f818dc0c0a05cd0320818e4010605ef07698169c10fa1217031e4009e0bf20713038e807fc0c460253031781c3418a212cf038a81854069605c301a48180c0c5a061f031b818140b76044d02fb817340bc205e50320817f40c1608d7031d8184c0c12049b02a7822e41336099d04dc826dc0a160e8b031c818d4155205ff02578186400fe0027043e8175c010603b5002fc0dfc06de05eb02e78017a0107071502178106408360083012f8071414090027838e807fc04a60231001380b3c17a9007f838683b6c11aa08db01ae4017e0bde05c907a28189c0b6d0027838e807fc04a60715034981af404621217077d80b3c04920721015a80af41bf60419007080a840afa0b8b00e383c8a0033071d00ff8094c0e1a0715034981af40e120ea7043e8016c043602cf01488090c04920241052e80ad4180e0d7d00568043c01ea00a10006839cc1709000b804b8000c034e001104ae83b24065a08f7025f829dc07f201a50226844440bee0313075c8067c17be1251089e817f4035a0199046c8235c11b6126103098263412e60e2108fc813fc08da03710230812bc095204b5054d8126c0496054f045c82674137209bb002f8006400960c77070882074121a08fb00058078c03ba059902608251400fe0bc7065b80be412f201c9061081c9c10fe002680e4c235411b60abf01da821e4004e075d00528097c13d5007f882b8236411ae08db06ac8009c184206c5034d81d7421f2073d059f845aa004f08d9046b82514004e0727003f84452004f021700e4803cc004e02cd816083d72039308d9046b8251411aa072f0804805f61042012a8005c415c0c0608db0025817140baa05dd031c818bc0c2a0635030c825cc0be2063703028179411aa08d9046b81fc40c76061d026a8250c10be099302ff80d0c059a0c21037581b140eb2069b03ae81c940eb60abf043f808440a3a000b0188802940882025f0823809f405a2027f0141831ec17ba00e386f480302001706eb084a82c24166205c9043f81a6c0eb206c50610818240bf20973030f816f40b7605e702e6817840c82060b0307817040bb2073d00e48209400920af705a1804ac16060b3b055582a94168e0b3f00be8002c16020a4705df82d1415fe0b2f05a482d440fb60b4b057e82c8c169a0afb084b8038c169d02cd84b9823540fe208db016682afc042e0269018881104067a00f30013821fc0585033d819e81cba06870ddf020840cf60832041b039d8097c185e02830147836fc017a0d5f0028821b410e2102e8188c25cc11ae08db0217814e4075e0cad01db40b360e4e0ec5003fc202c00fd026986ac8235411b208d7046d8085c04d20877001381a5c0e5e07230412804ac1676118503ee8425c10a6085707ee409a61ab202690162c03cc05870ae10160c0b0415dd026986ac8235411b208d7046d81b9c0d2e072f0391820940092012b003882cec018e118506be8461a042f12b90162407260b1e04330217814e40a7a0547031f817ac0bde06290312818ac0b45004b87c480fc4192d0019802f811340006019f0189812fc034e001104ae83b2411ee01a504c6811b40952049b0710813fc17be024b0930829dc07f2054f04dd817741372099d030480dc4153604b502578118423f20973004b80cb40b76111102fb83ae424a2113d02fe8182c0332060f00d68184c11fa0c5b063b848dc0392004b0264813040031004b882b8180c069605c3031c818bc0c2a0635030c8187c0be205bd031b8179c0b9a05e502e08235411b6063b030e8012c1842075d055f8085c014a025f013e809fc051e0d5f041d8210408b5021783ae817e40c0a05e103208163c0866042f029c814f40a8e063f03b4817ac0c4a062b012f80714207e02168025c187420ae060301a58170c104e08fd031c818bc0c2a0635030c817e412e6061f02f8816f40c6e060502f3817340bc205e503208235411ae063b013481dc40ede0e8b02ff80b0c059a05ef022080be41bbe094f020180e3c06fe0391031f817a41d8a062502e88174c029e004b002c8175c0b9210e102d8814bc0c4d02cd83b88209c0bf20973030f818140bca0641021681064180603ab020d80e8c075a05eb00f0818fc0efa05c90314817b40ba205d703118071404d605a5043f8473c0c5502c3830e8185412e6061f02f3817340bca0641031d8163c0866042f029c814f40a8e063f03be817ac0c4a062b016180e6c04220e4d061a820ec059a0d5e8161c0e84074e02168134c18740c06034b02e18209c0c720615031a818640bf2097302f8816f40b9a05e1046a8235c11b60abf02e4809a4058605ef02208377c129e038f01bf80e4409aa062502e88174c132605ff016280be40c7e0311033e8436a062305e903178187c0b7a063702f3817940c82063b012f80c44185d) (ReplayFast.packedGroup 2 0x37b04088297a03f307a5046c8235c11b607ed03f581fbc00a20f7b05a0809fc02ba00c700f3808ec17f2025b0050827241a42074f03ef835f41de601e5041a821b41cce013f00ab8056403f2020b0056c2e54181d00a183d281e9c242607448013c1e9406960217001381ecc0e8e008b84e480124047600708013c085c0f4a034b046a81fc402fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd73026a824c410b2094f009883dec03f2023b03d98082e1392079e8098c225c11aa08d9046b81fc411b60ec3071a804c414fa01ff04e4814840476024101cd844d41d5a) (ReplayFast.packedGroup 0 0x2781a481134004e0897023082aa40a1608b504cd826640a9e))))
def a15 : List (Nat × Nat) := [(5,0x3c41ae0d506482a013208503e81e40d0059), (6,0x26811405a02500e805401c00d406402400e0060024004), (12,0x7583800fc07803601ae0d5064830416c0ad054026410a08003e81e40d006102a0120050018), (19,0x3f01f00f007003741b00d706a83381980c905b02d01600ae05682a014a094046021410007d03c81d00d006102e01580a805002400e006e03501800a4048016), (37,0x3a41680ac0540294144029), (47,0x10007f03f41f80fb07d03e01ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801b80db06d03641ae0d606a03481980cb065017c0b005782b41560a605282380e204f), (63,0x1cc0b6054029c10a028), (65,0x1f40f606f03381820bf05c82bc15008003c81c40c205002300dc05000e), (69,0xf005402000fa071034013407003701800bc052024), (80,0x78033015c0a804001a00a004f02600e0052007), (86,0x35410a07203501980c80540240114084022), (113,0x13605b02c80ec07202100f807403801b80d0044016009002800c004), (190,0x2a010c068027811807003701800a402c007), (228,0x7f83e81ec0ee06f030415e07e), (238,0xfa07b03b81bc0c105782a00fc028), (241,0xb0038010006102f01700a0031), (261,0x2e00f0067033010007d03881a009c030), (267,0x3381980a804281a009804601c00dc052016), (289,0x3e01e00e004001fc0fa07903881a00c205c028013c06e035), (308,0x1f80ce06602e816c0ae05602a013c09c04282000fa074034018408c03801b80d4052016), (352,0x12d07e02000fa074030813407802d), (353,0x3f015808003e81d00c204d01e00c005a024), (354,0x3f015808003e81d00c204d01a80c005a024), (358,0x7e02b010007d03a018409a03c01a80c005a024), (417,0x7e030417a0ba05a02b013807d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19f046c8235c24c21251000583adc0f7e071703b9800340f7a000f08f08221c17ba023b0118830ac13920203039881e8412d608fd04c48111c1f460cbd088882b140f5a1211054182a1c242607c101858455c1289000d80018067c0022113d000581dcc0e2e0eb700288202c034e04bf047b8257417be075f093084a3c0f2606cf035381bd40f7e125100d680694033208d504c68003404de0f4107f28403403ea01f300f78442c1f460d6d0474810240f4212d303d680cec0f8201b701968071416c20b5d05af833a402e2017b06af802fc1b7e0dfb008a8050410e20d948006c009c11ee0019046d81dcc11aa071708fc82afc12e6098d046b823640d9e06a705a083adc00a2080b04ae82f7c0ebe0d3303df84944001a033b0693823a411ce031504718444408d2046d049084b4c08c200550039802bc1f020f85002f82f72015f097303af809fc014e0bf905fe802c40f8200a302c78025e083200838074801fe1bbe04408039c1dcc0e2e0eb700288202c11aa0b630966848cc1f0a005f86c9838dc110e01bf0016810b400b70389044d4015625a60717075b8014411aa074907c383ad410f20e3704ab84b3404fe0bf905fe80994017207c101458163c0a56057e8013c257411ee03f907e0833120033098d0228813fc08d1000d8196823dc23f20973038b83adc1016077304ae82f7c0ebe07bf09288236c001a045505dd8486c08a608eb02238239411d2074903d080cd41c6e0da50451806dc04fe07c1059a82fe40b1e055902768149c0e6204bd02bf8161c085a09bd086980e7a001b032d047b847e412e6098d03b981c5c1d6e005104058257417be075f03df8494411aa08db096981eb4113e000d000c8114c11d604470472823a40f420921019a806dc166a073100138221c110a002d028c8355405920b5b015a811841bbe01bf0235400b612e6039901ce810cc19f5002783d081efc166a073104b981c5c17ba017d015f809fc02ba023b05fc82ff41e5e026503e08163c0832052902a4833fc0b0a05190723815ac0579001983b98003425a6032d04c681c5c1d6e005104058257411aa07f1047b811b408c20b6300a7848cc16b20f85001982ff411fa07c1018380cc419e9000d83d680cb40642097304c681c5c1d6e08d5046c8235c11b608f703a483e1c10f20e1700be823941385000b80018067c002201a7025f823dc12ba0bdf09288179c0bc2113d00d2817f40c160199030781704035a08d5046d84984089a0313053b83b240bee111102dd80fe4065a063702de8025c0be2000b0137809c41e82064703198388422160fa305548244c123e098b068f843240816045d0230812bc095204b5030e80ff40c12049f024d82a6c1352054f01a8822e4133a09b904dd81774001a01f500f9807bc0dfe0799076181e9c0ef207b304058014410420ce905b082d7416b60b63005f801cc111e0841043c81e941b6601e506af8106c172601c7008b400360c72061501fe8170c0c3205f903018102c0c5a0f410310818bc0c0a05cd02f28190411ae063b030981b8c0d7a0711034983b6c0e3a0715096781c340e26007f00ff83a2c0c4605ff00068020c1e8a0019011a821f4110605d701da8174c00bd001980f6807c4059e0247012482fc42262016f00b58038401ea014107d2400360e2a071d0384821f400b6021b052e814cc0226011102be81c820017000300d38004412ba0ec90196823dc097e0a7701fc80694089a111101898067c17be1251089e806b424c2000b038f81c040dba07b503b3819340ef6099f044f8118410160051023682aa41226091f04c68347c134a050b03e880ff4135609b104438484c00de075104fc808ec187a07d48005c004412ba000300d3823dc097e0a7701fc83b240626044d05ef80694033e08db09308002c023e0d1f000680344009601c3055481c940952002d024d826a406a1000d822680c4c097e000300cf80694034e001104ae83b2411ee0a7701fc8002c023e0d1f04c48262c123e091904898212c012e05f10196844441d720bdf0928844f40332060f00d681fc424c2034901b882a6c00320027000681b240d3e076d0377830840ef2077105e681dbc110e01ff04e480b3c048e024d011d82fc418ce00e1007a820cc1076080b00ab80794027e0e6e8006c0d24089a01ad00d28067c033201a703f88003404a2024b05e58094c049e04a903b281bac0eb2069b03ae81d6c1552088704e48142c047608b505ee8319c15ca09cd04198303c1ec5000d854d80d2c0fe2000d03b281bac0d8a0759034d81d740eb6088700ff82724059e02910124808ec17e202bd013e82f7418ce007106ef8223404c6025b012f8297c1706082b0024801540ed20bd1077d827e419ce0dfb0045c15dc0541000d81a580d24089a08d50006820f4105e0887043c83b0c00a2014f00378118404fe0aa905fe8142c0fa609ab04d8827e2001b0a9b01a4811340fe2000d044b811841552050b045a8266c133209ad04d5826c40a9e0d73024d81354094a0931042c8022c0f6606a5036681bcc0f3e0c2908a5827220117034b046a8235c11b6008b005783b0c242e09c9086d808ec1efe00708057c225c11b208d7046d81fb40fd607ef04058014417ba080705a081f2c04fe00c7011d8106413f20bfd06be827240afa0d2102b980a740fbe0f970779821b4021e0b768045c235411b208d703d3838d4042a121304fc40036069607f1010b8022c0f6606a503c881b340de609c9016780a440476024105f882fe417ba0071007a82a94015e000c8045c085c069608d503f8805f41d8601ff04e480b3c048e02490126808ec04820bf1089a8319c1d5a00e1007a820cc1056083b044a8055c1bf601e50409839ba004f0a9b01a581fc40f4a0027036481a7c0eda06ef061081de40ee20bcd03b781cfc13921213041280b3c052202490126808ec14be0bf105fc8319c00e200e1007a8230c10760bd100f2837ec1cdd002781a58022c04a600268045c1e940eca075b004581cf2004f07a5054d80d2c004d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x26500134014612ba08f701fb80cd411ce0cc90283813f40a02096f01b383ff411d20d2503de8457c222207ad096980cdc065a032101858238c17be075f075b8490411aa08d9046b8236c1eb6046d049081184096a0ee906018009c242e083d00bf4009e0f82057d072f80036250609448005c000c034e04bf047b8004412ba0bdf089e806b4034a) (ReplayFast.packedGroup 1 0xab01ff012181cc414f207c106ef8100c083202b504a280b3c05a204eb06fa809f4043a))))
def a16 : List (Nat × Nat) := [(5,0x35c1920a804c82140f2059), (6,0x1fe0fb07303901b40a204f027012408a), (12,0x3c41ca0d8064822010a048), (19,0x1ec0ee07303901bc0d405f028813c09c04902280fc054), (22,0x3c41d80c105c82bc15a0a404782300e002c), (40,0x6c035c1a00c906082d815209904282000f207402a0120050018), (42,0x3f01f00f007303901c00d706a03301820b0057829014409e04e024811808a04001f40f207403881a00c205c02a014009e04d01c00dc06a02c), (45,0xf107683a417c0bd05782b414c02e), (63,0x80030417c0b005001f408003d), (65,0x80030417c0b005001f407a035), (69,0x2f410107f83bc0fc07b03901a80b403a), (75,0x10007f83041600af05001f407a035)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80b008940506173e0925050d8221413e2095f04ad82564108e08f708fc826342222046d051b811840952017d024f82a6c02261073008b82e8c026311df008fc07a41abd0117851c827c41236090f04f0814a41c8a0abf047c80eca02270d9d0406847ca01630317087a8257c121e0847047b847e4131a071f038783c1c13e606e5038683cd41e56045f01938410c0196044502278112c24ae0e8d03898228c036e0815005881c84217e103d012f8038403ca01e9017a80a3c14d200dd8172803260556027c8058c1c4c036e08a3035f81b940d2a070f048d8243c14660e6d0731812041c8e0d3d01bb8108c0762113900b18054c042207070005c246c122a0a330736812041c8e0d3d01b68143c080e039a8000c06b4034a000309308002c000200d5082881d5a00031261000180694035a000b04ad8246c122a084704c6802c40e060ba5035b81c040dba0b17036f81e6c0d6a078d03b383cd416820dc7044281114089e0d0303ef81ea41cae08a3059f82cf4196a0dcb0017820541cfa012100ae8290c16a6073906848046c10ca00010957803741cce051900d98054a01631261000180694035a000b04af8243c108e019900d382634097e08f7005880ca401a200c903ab828941e6a0f2b022f8410c193a044501ac81cf40eb608a300db8044c0aae03e303b480ce415ce048f00f4812ec022b00e100f24044e121e1043037681b1c0d3606c5034e81d5c12be095b04ac8211c203610450240843e4167e0cb500368421c03ce07690088c13bc03c900d18442821e4204a0a1a8064c12fc24c2000300d380664034a01ad005880ca40016095b048d82454108e098d047b803240a0603ed079580ce4063200d08064c094c097e126100018069c033201a500d6802c40652000b04ad8246c122a090f04238263401920319006883cd408be1043024780d641466104500398023c04f900d184918094c143600e906688046c143209e907228250411f20415064d40326097e126100018069c033201a500d6802c40652000b04af8246c121e0847047b80ce40192044500688286c1e2e0781022f8410c1b9608a300db80f8c1c5601e70087c079401eb04ef0070c072c1cf100d182278111404a6098d00748046c024201e9014280b1c13ba0c07078581574114601b7094884a74042601e5015d84a8405aa0467073583be201930253025f84984000601a700cc80694035a00b100058257c12b60959048d8243c108e019f04c6823dc1e6a111102348286c146e04ff00748302402360a9b0090807a413d209dd06af847cc1746080b071b832ec1d760a388058c002c12be084704c6823dc01620757051281d54110a0f3507958117c064e0445092b81d6c07fe08a300db80ce4091e0a33025d81da4158e11de805cc07a403c900b180058256c123609150423823dc23f2098d0129802c40a060cc50795835b41e62044f050d8015420ae0a270074822140d76093d00db8185c25220d03020a8314c143100b181298211c001e090f047b80ffc1e9e0055047083cd408be032708218113c06720f33018c8123c06ae0a3308228023c04fa0073041e822141d0a0db68047c09841c6100738142809fc13ba0cbb078b803a41e51005584f88286c01d20885008d8048422c5000f83f181fcc1e2e09f10512803a4110a0fe706f94002e12b6091b048a8211c131a071f038783c1c13e6070b037283cd420a2025302228113c089607130749806dc0c2e0065000f84aba00071261025f823dc000601a700cc8067c034a01ad000581f1c0f720313000782574227a0bdf053b80cec0eea03f701fd80fe40e320013002a81f14110e01f505ee8494c0476098904e481e8a00ab0013038c81d8412ba07b903e3823dc131a097307fa8006400aa0a9b01b84004e0eea0e23035581b4c0f2a06f9046a8236411ae08db042882cec1262092b049982cfc065e07d900098023a00ab071903e38202c1f32095106238316c0f460ed703994003e0006019900cf8002c0f7203130226849840f8e01ad00d28069c097e08f703c3821d422f2000f0692831ac0f8a0d5103998229c01da0aaf010080914058e023101388142415de005e8007c12fc0016000300d380664033e07b903c3845e410ea03130226849840f8e01ad00d2823dc0e32000f03e28229c03ea00550766829dc0676007301f984bcc0e6600af861b82aba00e7071903e2807d40f0e0885047b81d841d32116f02b48017e1e6207a2802ac000c0332000b038c812fc034e019f00d2806b424c207c7000781f1403ea08a703dc81e1c22f20875047b82454123a095b063b8387c1f2a085101398158410160ef1000882a6c0ec212c30028c0d1c0e65000f83c381c64110a07b908bc821d4089a08f7071083fd409f60cc5000783b34122a095b063b821441016001103b080d1c069e03d50399400460f0e07190442803a41fce0ee48007c1ee40e320ff503c38221422f2087501898113411ee07750007829dc06760e99097981ccc01da0aaf00908048c1be60851047d831dc079a034f077882b84099e07a28007c1dd40e320ff503c38221422f20313047b8243c122a091b04ac8256c18ee085108be82f74069e0347009080f620017000300d680694033e01a7046a84984097e08f7000882574227a0bdf0005825bc07ee0ffd019a80cdc24820eb703df84a3c0ebe08e904738238c065a1111069283ea425a607bd08af80144101608870007826240f4201b7053e807fc13920731016782d94056a046106ef82aa4004f050106a34003e12ba03f707fe823dc066a08e9069281ef422be000f088881eb425a60eb70920825bc11ce0fa9019b80cb40642030b047182f7c0ebe08d5046c8235c11b60bf507ad811a408da0921027e8141c08c204b507c38485c16ca07c1020c83c6c004d005184ae80fdc1ffa08f7019a823a41a4a07bd08af8003c222207ad092082f7c0ebe00c9019b80c84061608e3047381efc1d6e096f046c8235c11b60edf06648140409fa050700288262c131207a100db829f400a9) (ReplayFast.packedGroup 2 0x1ad00cf8045c13c205290494824fc157e049f024d8092c075e03b3054d813540a9601030723834240a1a0d4301b680b1c1c0e0aed050c405060002031700d3843d4000609f1025f84984033201a500d6802c41436088504ac8256c0226107304af8211c11ee11f900cf82494028204450513806dc022e0ba308fb8477c02df094104f4839120227))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x107304af8211c23f2098d0888811a4146e04ff044f805ec174611df012f80404038a01e9014280bbc03ca027d00d9c0aa405c9017b851c8286c110a09f1048d82454121e) (ReplayFast.packedGroup 0 0x17b80d6802c41436088504ac8256c0226))))
def a17 : List (Nat × Nat) := [(0,0xf106b83541920c005a02a014209903c81a00c2059), (1,0xc904c82140f2059), (5,0x3fc1e20e607203601ae0d506302d415e0ad051028413209604902280ac02c), (7,0x6002d81680a804202000fa06801c00a4040007), (8,0x6b03001500a504001f40d005601c00d4040008), (9,0x1ac0b604b82140ac006), (19,0x1f80f007483301920bc05802b41520a404601f409a02c), (40,0x1ac0b505282140ac02c), (42,0x1800b6054024810c08404001f40f206801c00d4052020), (47,0x7403581aa0c904c8158098048), (57,0xbc830015008404001f40d003801a80c0052026), (71,0xfe07b835c0f2077), (87,0x3c018008003e81c40d005002080e005a020), (88,0x7e03c41b00d706a83241800b5054028413208404001e40d006102b0120050018), (92,0xa0838010006102f01700a0020), (100,0x2f00f804001f40f607903b01a007a038), (104,0x6b83241800b70440210062029), (110,0x2fc17807f03e010007f03e81e40ec06802f00f807a038), (112,0x7f037c0c205f), (122,0x6f835c0c205f), (135,0x160070037c1ae08003081700a0020), (136,0x2c00ff070037c1ae08003081700a0020), (137,0x3c413c09c0430210052009), (138,0x16007f03801be08003081700a0020), (139,0x3fc1e20e605b02a0142092043021005c029), (143,0xa0838010007f030817009e020), (152,0xe006002000fe079030817009e04101c00dc060020), (160,0x78835c1aa0c906002a014209904b82180fa07903401840b2038), (183,0xa082ec12408604202000f2059), (189,0x7e03e01e20d806b83541920c406002d816a0a8050826412808804302100fa07903401840b205602400e006e018), (217,0x2fc0fe04001fc0fa07603a81780ba03e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x875051d845dc0f8e098d047b807ac062e109b086b823cc11e208ed018e8140c209a046d03d18113c114601b700f781ccc12da01ed04908207413aa06ad035581c640da606d508b282cfc196a07c703c3821d40f4608a300db807bc0e66096d044281dd420e6074b00bd81d2c0eea07c703c3821d40f4608a300db807bc0e66096d00b1807a4050a02ef05788056402a60c5d0109807940f92105d0080831d404fa01f38297807c6054e02e680f2c1d2c0daa06ad029483fe42142058d04a28079402ce117080f7c0844175201630557407b612da0bae80f5c28ec0f0e1177038c81aac0da606d503568263411ee0761005882cf4167e116501868079e06760e990479804c60a06046a807cc06640002071903c38221410ea0003051d8069c033e07b908bb81bec0d5606d3093081f1c0daa06ad00d680694131a04bf047b8243c1236095b04af84594167e0b3d065a803e404f20f41083d84234201a0f43071c83cc4254208f502278415c0f46021300db820541b16015304128058c03d6074b06848357c0f92052907df80eba01f30787043a81ee422ee0719047b802c40ec20317007c845ec0ee900f983c381c640f721177043a802c40ec206ad035581b4c0daa095b08b282cfc196a095f04ac8246c122a090f044282d040df60e23037c823dc20e6074b009881114089e044b00f383424224a011b08ef803fc01f201030399803bc0f920b27029482cac20e20bb680f3c1e8c102a01b7045181d2c0d5a06ab038c832d40fe606fb03ca81be4131a012100b1807a415e2006d00358341c02b2015300f28014c006a002904638084c10ce016705cc81ccc073a0e2f045c80db4039704fb0723404c60d5a06ab038c81b4c0daa095b08b282cfc196a07870442841cc0e96091b0487821d40f72117704c6823dc08da08f504798287413ee089f0098805ee1a1211df00818288c0f910131835681aac0e3206d3036a8256c22ca0b3f065a81ee40242016300358341c0ffa002903fc81ccc01860515028c827940f4500c3818b82454215212c901e4835cc1a7900b18442803a41fce0dca8000c06b4034a019f00cc8069c131a00030930812fc11ee11f9000083c0c145207bf03c281c5c101a0f3507958221401aa09a307a0802c41d3610d5094781d7c01d2002f08cb402c61e82071703c280354110a087505148117c1e06080d047b8243c208600b1064e80d640e92006d08398421c024207c1008d839fc01d210c303af402c61236090f038b81e1401aa0885043a828a4064e0f03040681aa40da206f703b983ccc20e60ce30036804841a12112508ef8040c0e6207c10519836b40a520e470838812241a79000180d680694034e098d000184984097e08f70000809dc04e20f4108f1811a41ada0f3105d28286c13e6044f082b8289c10ea088500db8185c1432096d006183a4423de0a0d019483914016209f08061c000c0002027708f18498414360ba500d6806941e820f310513806dc04e208f7025f8263408d2044f030b8286412da09f300fa8221410ea0d6d082b828dc0896026f013c847e4033e01a704ad8257c254201b9028c8143c144a0317087a827c402620ba300bd844e4009200fd009480b1c13d200c3015e8391c077a056b0241805be0a9611fc8098c21d4026100cd807e82ae2000301ad00d28067c033201a704c68000c097e08f7000080214028200cd04ea847c401a2031900b78286c1e2e0757079a820341b96002f02228113c16a601c5840a81e0202df08f7025f8000c0002098d00d380664033e01a500d680214028200cd01948298407da00d108fc821d402de07f3079a81114089611e705e1828ac23da080d08f2405be11ee0003025f82634034e019900cf80694035a0001004280504019a00d10194847bc1146089f0513835c4146d0141806a8423c143500cd825f8000c131a01a700cc8067c034a01ad00008021411ee125504f88286c23ea08850058c27a414aa0d088042c23dc0e1e09f3079a83cac064e119508b68479c23d1000180d680694033201a7000184984097e0001018b843d401620085006a803340ed50085825f84984000601a700cc80694035a0001005880c5c21ea091b04878211c11ee11f904c6802140e060ba5035b81c040dba0b17036f81e6c0d6a078d03bd83cd408be032708218371c110a0ce3022583ccc0fbe0e57059f832d420e6006d00908342423be010303ea814a414660e6d01d8812041c8e0377069e40216097e126100018069c033201a500d68000401620317087a8257c12b6091b0487823dc23f2019f04c68050411c208dd046f83cd41e56045f01938410c088a044f02258495c1e660357004283c5c0f02080d040a806dc02de0887043f81ca40016078f02ce840f419fe0e4702418152c093a098f026a405be0f0201b704518257c121e084700368057403ce0a4300a98056403ca021100b381ca40f06000b0296834ac0f1d008584878410c11c20f3301ab81fcc11be08dd04af8256c12b208470442805bc0d92069f03b78460c114601b704068205400da012100ae8079c14860d09008d8056403ca086500428037c01de016700e1c22a4171d016f84878410c11c20f3301ab8117c12be084700b78070c114601b7044280c9c08be01c508ef83be42032080d0070801b4038f01e700f240716024201e9003680794101a00e1081e83a8203870885078581eac101a01bf88408477a02df088501938237c11ba08e104ad825641236090f0294828cc1cda04810723834f406ee042301d8841cc22720833041f8203402c60e8100db8054c0422000b081940506097e126100018069c033201a500d68000401620317087a8257c12b609590423823dc23f2019f04f88286c110a0113083980504088a044f02258289c114601b700bd82e8c23ee11df049e805ba02f70a27051c827c41236090f008b827840a520929049f82afc09aa03b3024e809540a9612e1072380db41431014180008069c11ee014104fb80fcc062e10f50001827c4097e126100cc8069402f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x90f04238338c00da012108928046c023a11df039a8037c01de00ff007e8040c0f9e0e6703a6814a401f3085f0838834f20003098d000184984097e08f700d380664033e01a500d6800040d5a0a3b036a81f1c0da606ab03dc81e1c0e321177043a8221401f2017b013c83d0421ae0761074c80c3406321165044882cfc036f002f059e405ee0f0e) (ReplayFast.packedGroup 1 0x19988ec801b40e9a07cf00908155c1756011b008e834f401be00ef008283db202f71245017f8257c0e360f01040681b640d5e06d7035882d0401aa088503cb81bf41636))))
def a18 : List (Nat × Nat) := [(0,0x7883241800a804c81e40c2059), (66,0x1b00d706a83401920c0054028013208404001e40c205602a0120050018), (88,0x6002a010007d03c81a008203801a80a4040005), (97,0x3b01b00d506202e416a0af056829014209904902280a802c), (102,0x14105b01d808203801b80bc04c016), (124,0x3b817c0af056828413209204702280b602e), (152,0x7c83c41b00d00648318110048), (160,0xd8060028013208804201e4072029), (183,0x7f83e81e60d706a834816a0b2), (189,0xf106002a014e0a2050826410807d03c81a00c0037), (204,0xddc57d070035c1920c005c02dc16a0ae054029c1440a104c825812408a044021c10007d034018008404101c00d80600290130088040008), (219,0x15a011408401a80a404a00a), (223,0xc005401fc0f206802080e006e0300148098040008), (225,0x47017c09c04b01d00b803c01c009003c014006), (226,0xcc060010001a005), (227,0x94838010006102f01700a0020), (229,0x3c81e20ea07483901920a2), (243,0x3c41b00d006483001680a805002641280880438120070018), (245,0x3c41b00d606a83241800b4054028013208404001f40f206802b0120040018), (246,0x3c41a00ad050027411c088), (247,0x66030010007d02e014009a04402080e005a020), (248,0x2fc0fe04001fc0fa07603a81b80da03e), (249,0xbf03f81e20ef05782000fe07d03b01d40da03e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x121043982214191a0107036481a7c0eda076f03b882dcc044e089d0641805b41b120af08118c1df420320c8d080f4086e0eee0c8d03a6402ce031a001b04398007403ea0885002b80c9c08be000106d48000c11ee024706f8802cc0236024d00748327404760755090e81da201670001025f8498400060da900cc8263403ea018d000e8091c17de0df1002b806a41e560503022f841341e6a08f708fc8067400420873044280c9c0fe608df046e80484024a012700bb80a1405de11350694801ac0476021b011880d641b860bc305e0828ac122208270486802cc0d8a0759034d81da423a2073d03ae82bc40ff20a5f059e831fc167e0c4b087c8098609c204c9027b402ce06b2045f011d836a4048e050304d1822140fe6098d0129803a401620fc300518301c00620ea1005982344031e08c302418122c206a0e47027a8041c116e053d0754840e406ea008901138410204370327022f81fcc11ee03ff0799834441456048f0822812ec011e04e1010d408ee0fe6103080c6c07d4110a005701938117c0fe608df046e812fc24c200030000836a40332098d047b82f141d3610d5018680c6404020c9d011d8091c1be20bef0126820ec1086086b0437806340266019b00d881bac0d8a0759034d81da40e7a0b41008382c9c04c20bc1051582cac0eba0b2f011381f6c16460b11072982c4c162a0b1d014b8074603a202e301798312a04c3004f01f1801b4220a0db100ba81d7404b704e10625406c6110a024d0435820ec04a600e90534828f4218a002f07508041c205611ea80c6c07d4110a04bf09308000c00020da900cc8015c21aa08f704c680804193a023b074d80c64048e0df101268210c10760bc501f680c34064e045f03f983cd4089e049902478124c031e04f7026f8138409b6025b03ac81da40e7a075d00838089c20420ca700c6841f4035601b104ef4096e01d20bf9053483a1423d60107075040936156e011b007481da404930107039e4091e110a0f0103b180916101a02418129803a4047f002f051e408ee00ae08f7025f849840006000106d480664178a098d010080fb4193a0e9b018c80c3421aa01f5044280c9c08be07f3046f823740242012500bb80a1405de11350101837c417de0231079a811bc02660137009d837341a52035905e182f0414560911041382434128a085d011f821ac10de023b036281a6c0ed210f9039e81d74167e01070113830e418960cdb0044807440e4a037304678292a04770da90101822141b96023a811fc26341b520121010182fbc050a0885046f823741d5e0af103fc82cf4047606c5087c82cfa047708df046e8263417de0945027f822141b52025307e182b64180e103305438063c0a7a02358246813d20463048f0249813dc09c204db00c782fe404fa021b036281d640d360769039e8094410d6086f008383824043b0a71056f4063e031e055d08224086e17f20769039e842640eb9020388c883c02040310d5047b82f14064e04bf08ed845b407fe0f2b02af8066c208901f5802b80c9c08be08df025f849840006000106d480664131a08f7038d83c1c1be210bf00fa81c5c034601a1074d843541e6a0f2b000381c2c13460f05018d803a41d260545029e8251c12920a69009383d84145901f5847b8015c08be0001038d837c4217e0721000183c1c064e07f3025f849841b52019904c6800fc03520873000d80084033a11f90795841340a060713040a807d40e1610790879841fc207a025f02708136c0e2a1099038482a4417420cf1009480bb405060a690172807e605560bfa80fac21cc064e045f047b8094c01d20a69097b80a140e1a10c1083a82fec0aba1105038a807a6104a0d9e801fc1c6c17de08f7022f842fc0e420711035e81b8c064e08df046e82f141d3610d5018680c640e1602530074829a4024e028501778028c013e003f00b48327407da0709013e84bdc182a055d012c8097420ce0db1038a8137c09c2022704a28320c1c3a03c1066f405a611ee116d01ff811bc0ace00d58249832e200af04bf09308000c00020da900cc8263411ee0ba5050d827cc146a02ff0442803541be20ba3002b804e41e820d6d051b8018c145201a3074883914125e0a0d08d78259c12da09f1051c828640202082501138012402cf00ed00a6c282c14d100638001804e41ada0a37047b82634097e100d07f2809c404de0a3506f882e8c143600d5044284984174a02ff06d483cc4089e0a2700a68283421e20e450496824d41d220113000e821cc0036016701f4827c423be0101090e804a421d2006306b7847ca02cf0a1b006a8221405fe0a250074822440236002f003183ec423e5014d851b8289c113a0ba3051a82e9412ce096d051c82864204209d909704015e00060001051a837c4174609f3050d8035424c20ba5017f812fc1b52019904c6823dc035a0e9100d181b4411ee04bf09308000c00020da900cc82634174a0a1b017f827cc01aa0a3506f882e8c035a0e9100d4847e40346019d000d821cc003a093504968044c21ee0929049e8248c110a005701f480fcc13e20abf08ef8097c02020da509188048402c602850215828e423e6006b013e834b40ffa07f9012a8092c146e049d022283614144e089d00ac82bc400b3016700b48366a00af10f7049a824b4124e092504948248c13e60a1b006a82214174a02ff05128094c01d200b104488046c23e600310090805dc050a02c7000782f741c6e006d01f6828e400ae0059040482014180e055d088283ac407ce0a3702708109c16e601e5024f81114144e089d05788321c187202d300a680aea03cb02c707a88379c1d660f5505d283614098e02bb0513847ec14e101ad84f98286c110a0e45081d824bc126e0a0d00898259c12da0a39050c8041c01da0a6900908069e1c6e01a580358067e00520af880ccc263411ee084704878257c248a0b1b037e81b5c0d5e07970358828d41e0206d903e681c6c110a00d505a08117c064e1043040680bfc211a00b103b1805ec0eee1027064e80fa40331) (ReplayFast.packedGroup 2 0x103843984494156e032703bb81cd41a1a11df0081825b40e9a07cf0482839b41b5a0e468029c140c10e6088501938117c0fe608f7009080a1405de11350694801ac04760f33082182f0414560827010d837c40462103d0270805b40e7e069903a181b0c0e8a074707f18014c0202025f044e8087c1ad20bfb0578809440ff209cc80b6c0bbc02ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6e103ce81ae40e0a0b19080c803fc16820dc7026d81f7c0f6e026587338098e113a021f809f80566036a015880b6c21cc02da11df0825405b610e6077d080c83434203d) (ReplayFast.packedGroup 0 0x138c137c03da094508c1841c406d60b53029a809be006e0d98807fc1df40f56))))
def a19 : List (Nat × Nat) := [(31,0xfe06c035c1aa0d006483001500a004c821c10007d03c81a00c004101c00a0030005), (41,0x2820f107483981b00d7066032416c0a8051026410e08404001f40f20680300158082038014806402c008), (43,0xf106b83241800a804c82180f2059), (44,0xfe06002000fe076027812c08203e01c00c004000f), (49,0x1e20e806b83541920c0050026410c07903481800b2029), (89,0x3c41ae0d506483001680a804c82000fa0790340164082038), (106,0x10007c83841aa0d0062826412a060), (127,0x14c07f03e01cc0e106b83301920c605b028813209604902280fc07d03c815808804101f80e803800c), (129,0x14007883981c80e006b835418c0c005b028813208703e81e40c005602080e0060019), (166,0x6002b810006e02080f807803801800bc04c00e), (172,0x14c06601f40b6050026812808800c), (179,0xc005702000fa06e02080f807003001780b404c00e), (180,0x3841b00d5068032418c0c005c82d81680a8050026412c09503c8180070018), (182,0xa003f81f00e6070832418c0c005b02b813209604001f40f205602080e0060019), (198,0x3c41ae0d5064830015009904001f40f206802c8104070018), (199,0xd806b83481920b704b021c0ee059), (204,0xfc07883601ae0c906002a01440a104c82100f2060), (207,0x15a010c08401680a404a006), (210,0x2b404a015008604201a007003001680a4010006), (211,0x2b404a015008604201a007003001780b4052008), (214,0x3c41a00c00540288140092044021810808003f81f40d0038), (216,0x2800fe070835c1800b705a02b81500a004e021c10808003e81e40d004101c00d4052014), (232,0x7f033810007f03d01b80b6050027811807c02f), (242,0x14107e03841ba0d504e021810808003f81d00cc06401e008003c014), (244,0xa0813c09a0300178080018008), (250,0x1e20d7064830015009904001f40f206802c8104070028), (252,0x2f00f804001f40f607903b01a007a019), (256,0x1ae0d506803241800b6054028013208703c8164070018), (257,0x2500e005a02a01440840340180082038), (269,0x12807002d815c0a80340180052019), (270,0xbf03f810007f03e81d80cc06402f010805e02200f007002400a), (271,0x14c06601f40b6050027813408800c), (280,0x2500fe07c03981c20c906302d815c0a804c82580fc0790340158052019), (282,0x10007083601aa0d3068028012a060), (285,0x1920c6057825810e027), (287,0x5a02a00e806801e00e006a0300148050010005), (288,0xb405401f40f206802080e006a0300148050010005), (290,0x5a02a00fa079034010407003501800a4028005), (291,0xe005a02a014408403e81e40d006002080e0052014), (292,0x1680ae03f810407e034), (294,0x5001fc0c005a02b810007d02080e0060020), (301,0x29c0e106f835c19c07f028013c08c02f), (304,0xe106c035c1aa0d005002740c005f), (305,0xa603300fa05b027813408800c), (306,0x1bb8afa14c06602880fa04f026811008403a011007803800c), (311,0x7602f015a0aa01600a404a005), (312,0x9483c41d20e106f83681ae0d005f02f016c0af0568288140092047022811008402200d805c02c0148050018008)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb103b180c5c22f60777036b8237c0dfa0797058d8395c167e0885040681abc1236090f03f982374131a1199008e80484025201630142801ac1aea0d0703fe81fe40052074d069d81cd406d6036d069e801bc13ee0309051580fcc08c60c15012a835cc088a044b089d8119c20aa0e470243812740382015300ff82ad200df031704c6823dc066608f30811811b408d609a3027d8391c0a9603bd01ee4015e000a000106d482634000604bf047b827cc14760a3500ce8065c12be0e910514806b41c8a0ba30497824dc141a058d00898469c12da0cb300748286414920a26800dc206c1c5900058000836a4131a00030930812fc03320005000381e3402be07888003c0bec05fe07d5053281f32000b098d002b800e4064e08df025f849840006000106d48066411ee000503c681e240e1e0f170847820340036078500d18061c03420e9b086a802cc1e56000703ab803441e0a031b0017845cc147a0545029e8251c129200f305084006e000a000103c4837c40f1e098d002b8000c1e2e000903878203411ee04bf0930836a40332108f03c6800e4064e045f046f8237417de00bb086a80c5c20f2001d00d48006c033a03e901f9847e41e6a0f2b0826840f40ed609a303c08137c04be0da5040a81d04120a0967011d802fc1a52006f043f800bc006e072900f682514080e0dc907238031e0a96119e805fc1dac1e2e080d013f8031c16a60bfb0603802fc00520037012a81ca403da094502038032e077603da805dc00140002078906f881e3c131a0057000183c5c0012070f0406823dc097e126106d480664211e078d001c8117c0eae002f005d8007403520e850795841340a0607810617820540ed60b530068801aa01770003000283c5c0e1e07570017849840f1a025304c68015c0012080d047b812fc00020da900cc8423c0072032705e283a6c04020e69006880fb41d0a0a3d06e582fe401e60b5300c781ca4103a08150247812340f02051504f740016131a0057001c812fc24c200030000836a4033208f700028032c20a21068801cc04e41e820f2a8002c015c064e045f046f82374097e12610001800041b520199047b800140f9a071f038081b74162e079b035a837c4110a0dc703ea81f7c1cae0b3f065a800e421aa10b1000d8068c0f7e107901f481dec243a0da50053c08ec0ea10039802b8237424c20005035a81c7c0dba08df0000836a40e02079b058b8371c0fbe0e57059f832d400060b3d03e6837c40faa0885022f812fc0332098d047b81d9c1b96002f0053800e40f7e01a107b08348c209e1173039c803ac0113096d0038c14541461003980048117c00061261001c8007403520b5308268014e102a07a8801cc0484001200030930823dc1d360201018c8327416a611a903a840026026a11dd079a4001600ae0327022f812fc24c200030000836a40332098d047b807d4110a0053000284354216201a900108068c1e56104f03dd83c0c1be207c100048048423be0ae703b9832740e91000983e082214064e045f03f9823dc1a52006b011d800a4006e0749039883234210e010704b6814541206077305e080e6407d20d6b05f383442000b005300fa8000c000a087300d183c0c0162075e8002c014c03ea0885002b812fc24c200030000836a40332098d047b83a6c0012003106f8802cc193a024d041a820ec0072013500d083c0c0ebe002f000282d4c1e7d003980fa82214001200010001836a400a604bf09308066400ae0e9b0018837c411ee098d005983274049a086f04358210c1076083505e280fb4251e0327022f81fcc1e6a0f2b082781124007202eb013f805d4014e0c15013e81574220a101b0270802ec04ba0071036281d640d36073d03ae8041c18960227017182f44190600888038c3d7c01d20d0304a580c3c128e0949053482fdc09ea01070038402ee1df2076906e9833aa00730885064e8093410de086b0421820ec0fe611350030834a400d6035905e1828ac1222090d005d8041c00720a6900cb803a40ebd00bb83a481cf415e60ad306818252401fe0722801cc1fcc020e004d0534803a401da00f1006f81b140eb2069b03ae81c94044e051501cc800dc00720a5f0539829c418fe01d08018c3c04048e000703dd40026097e12610001800041b520199002b83a6c11ee0bc5002984a3c03ea032704c680484024a012700bb80a1405de0203005980fb4182a027d00c78002403420f3f03af40026110a020306f88018404ba025f012c81574203604e101938441411ee0c9d089a8117c0fe6098d079a83cac209e0009041d8210c10d6086f069480d64178609110486800c40e7a0dcb081a400c6110a0061008383874006206c503ac81a6c0eba022706258320c05c609df0044c0a5c17110031803583d7c15a60d0306e5800c20013098d079583cd4110a020306f88018404b2055d080d8135c09c204df047b83274226a032703f9800241a52006b01ac802ec11860bc304888209c121a0089039e802c42069008988d8822140fe608df008383874020606c503ac81a6c0eba108506088089c0a2a0089017180a5c163a0b1505898394c16220b2303ed82cbc213a093104a4810a40732039b01f3819b4138203c28081c2bcc01620e7d0681800c6006209490754803fe0a2a03988030c3be41b9607688004c080c11be098d047b820341cf60ea1012c8097400c2073d08f58340c00120d9104a3825241e0a0071878782a340e4500618406820fc10560885089a81fcc020e0e1d00388018401fe06c503ac81a6c0eba0a5f063f8312a01ff00090448401c600e20087011381d740f2200310763402ce1d3608f705e280c9c11be116d01ff83cac0ace0cb903218343a00a701f504428015c064e045f046f82374097e12610001800041b52019904c6823dc031a001d00d4821cc0036002100ce847e41e6a0f2b08268268c089e05030059841e407d20053055b84494023600f1006f803bc02060df105f78431402da0905085b808ec103a006d00ae803fc23be0ae7081e809c40e4d) (ReplayFast.packedGroup 2 0x3d7015a820b412da021307868152201d7098d047b8079a017f083b041e81fdc0fea08908037c015c000a000106d48000c097e08f704238243c1236095904af83c0422d207c3038d820340162019d00ca8065c0336088503b180c5c22f6077700bd801bc0f9e11df009080bbc1aea00bb83a6831d4202a00b3829681ec200df095f047b81c6c108e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x29700e68040e0a5e02e8807fc2634198a0595052c403ce0e36098d0685816340e2a1029027a832cc1b0a049303898331408da089d060a81194050a02d101448046c17e2) (ReplayFast.packedGroup 0 0x92c21ac10de10bf08628041c164e08f5022c823bc0e120f0f070981c54075e))))
def a20 : List (Nat × Nat) := [(2,0x78835c1920c005402640f2059), (3,0xfc07883601ae0a004081e40c0041), (4,0x6b8340192099043816408a005), (13,0x2b015006c034013407803801680a4048008), (24,0x1c00d405a02a014409504201f40f20680300104070029), (28,0xd7068032415009904381e40d2059), (41,0xfc06601f001a005), (43,0xf1064830015009904302000fa0790340164082038), (48,0x2500fe05a02a010807e03c81a0060029), (55,0xf106483001500a104c82000fa0790340164082038), (56,0x3c419a0bc05802b414802c), (68,0x1e20cd05e02b414802c), (83,0x7e032418c09604381f005c027), (89,0x1e20ef07002bc0c004e), (93,0x17e07f03c41c00c005b02c014c09e04702000fe06002b810406e02e), (95,0xc005a01f40f204101c00d4012005), (99,0x7983541780bb05a8290128034), (101,0x7a02f01760b50520250068033), (117,0xf106c03241800b405402801320940438120070018), (121,0xff07e03c41b00d506483001500a004a822010e08003e81e40e8068030015c09004101e00e0060028), (127,0x3e41e20e106c03541920a004a82200c0048), (129,0x2fc0fe07883bc15e08003f81e80ec05e), (146,0x15f42fc0fe07883241500a204e026411008704001fc0fa07602b810407e03a01600a0044021)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f700838021c174e0ae7002780134013207550435821bc08da032505388124c145602e5027b804fe03aa075c8051c03ac06320247001981da40d360759036281bac0ec208f7007f80c34110a07f3046f82374131a0ae5059e82cfc0fb20e57059681f7c160e0b21005181cf4120a0967085b82074027e027d012a80944049e0a9700b9842d4034201010862803ec02160bcd01a980ed406d60b25084b8394c16460b1303ed82c54165e10d90595406861d02076904428068408da0493027b8311403520a69055b80736056202ab01598210c05ca01b581788054a0353012100b180bbc05c202e5046480aa4054e0f5900a98230414ad01a183b481a6c0eb206c5037581fcc08ca045903ae8474403a60deb00ccc366c0327082d04fd405ce12ce090504c6823dc088a0f3105d88378c098e04a1047a811640a7204f701d7831141b19013f847b826340e7a10b704b3824140dd6069b036281d640fe60aab096281da40ec200eb018680a1405ee02890146805dc1d0210b5006f80404218a010b03aa841dc1bca032501a981d7423a20309076980ed403a60465082480dac0326017301748234c027e09ed070c4037e05ee0285053482adc01be00ef0435829cc052e017980e780b9202ef073d04b382414131a08f7079882ec41bc60dd1047a823cc0a720725095d80ebc01da042705344028e0ed2069b03ac81b140dd607f300838021c1d02009902368113c092604f706228028c04fa025101278041405de02f1053482b9c056202b300bac20d402e3084300a9404161c120e1d04e64028e020e0285017b829a415ce02e5006f803bc10d60c5e804cc1da408ca045903ae8474403a60ae88043c1da4020e0bb102638119408b204f703ae83114017a08430574400ce063208850129803a4006600738406808fa0067031901298334401d208f7007f80c34110a07f304c683a8425ee005d060a80a1405a2027f014080a2400e60ff70794829a40236113500358028c204e010708628042c105a08430437800cc109e0f0f004383a04016e102f004c811b408d60493027a814e40a7a0c6d048680c24075e031d08f5402660fe60465022c823bc0132104905eb82f2414e500b7814b806d40575009983f9840dc075e01d300b58088c2069008787878263411ee0f3105d88378c11de053906e883a5200bb08df046e81b4c0d56116506314010611ee04bf0000801bc00ae00eb0001836a4007603190123803fc061a0885046f82374000a098d09308342c0b1a0a5b027a832cc09b204e70274836140926048d024a8251408d2046d042e813fc11ea08f3023284aec00820761037581b140eb2069b03ae847440eb610f908638065416820825059f82cf4196a0815002e8021c016e0105004c808440e4a096d00928398c0af6057900abc0efc19c9009983ad8205423a2075d03ac81bac110a01290437802620253081506c58290c024707fd0035402de0eb611d103ae81d640dd60a69055b803bc0562086b004cc2c9c16560b2f03ed82c8c16220e53058982c54163a013f00ab8023602f201708043c1d6c102a11d103ae82214182a02d1013f80a1c05120a4d0035805ac0e4a07fd0295825b4024a0152802ec2054104a08850090805dc050a0af10036801ac02d60171013e821ac10de004d001a8088400b900818127829ba00fb08250442842b41aea0049007e821ac10de027f00ba80234010e0d19013e805c4044a0251002ec093c1afd00418001800041b52003b025f8015c00de00eb018c8091c131a058d052d8139c11be08dd018681364128a08f7027a8124c08d2046d047984aec084208f506c28125c196600ff044281fcc24c2025300748334400820c15014280b4404fe02810039829a4056a0dcb079e8028c016e103301e080f9c12da057b00924010604a60319000280004000604bf037c81e540da606ab00f581e8c0356083b092e82e040ffa0a3c801dc01bc00ae00050000836a4131a00030930812fc11ee0719038d83c1c033a019500cb8066c0e2e003b084d8435c062e032505cf823cc11e208ed0281813fc066a070d023684134089e0713040a8010401320721085f801741092096704b6815140e120707052d803b4042201d705348048c025202ef003e833c401020fe2802ec1c84064a070d018e823b411e2071b04c6823dc1242005d0384831d40a5a0539038a8063614b604f508148263c2155005d847b823cc217e072103898140c11da06bd046f823740d260b4103718263410f6005d053482adc01da00df00778210c10d6070700f682c9c1c26029700e7806d405ca02f1017b8049e02a602b1013e4017610f608f70479842fc0e42032503868140c063a08ed038d8263402460129014280bbc19e21023013e8017404a2024f009c81c5402da047d00938075c12020fe3017281c1c010202ab0153801f202db098d0621814e403ae0a5a809cc074c18810127839081c440d7a06e3046f823740e2a0cbf023e8251403ae085d01dd83874142d00bd80e98426201330713022780c940e1a031d018b81c6c11be08dd04c6823dc1a16058d038a8296c09ea1029044e813641b0a04c9024581244128a00f3004c8259c12da07090383803f401da021105348058c140d009986c281c4c0e2a089d02c680c940e1a031d0476823c40e2206bd03718248421220125050380a1c02c20179013e80944049e0099085181c2201330407042e82274064a00fd0412802f42046005d01dd8026407b60a1501c983d240a91012580ff83d9a01e70e6302bd815e4013f03b906724010604a600e9060384bdc050a0721053483efc01fa10b30384400ee0e36098d047b81c2c04a600e9007580c6401fe0c15014280a0405120a69004f800ec008207070079825b4105e0845043d822240e120905085b804940e4210bf0862823d408ca045901d781c540a5e0be88092c25b40b1a0fbf0294834041ff2038b0559403ce01d20253047b81c6c01fe0c150142829a405ee030d035e8237c11ba069305a081b8c01e6072107fb804940235) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8c9046080aa4054e0b9700a9808bc113a022c8027c20340ed208f700838021c0132075b023682054089e0493027b83114009e0ae700e6829a202ef02f101724013e0ed20107044281fcc11ee01210177801b4174e0ca7002782f34044e03250026c28ac0eb90035840681da40d360759036281bac01d6088504c680a1405ee027f014380a2400da006b03fe81fe4005200350392825b4009a073d00bb8241406ae075b00e8803bc020210c503aa841dc075e032503ae847442092023b01748119402d6082d008d8075e055e01d581568054a01df0a69055b803bc10d60ca701728230414e101d184828263403a601d703ae8073e08b201a18296811f2009b0885003681da40d360759036281bac0fe6) (ReplayFast.packedGroup 0 0x87817281ff40a5e))))
def a21 : List (Nat × Nat) := [(25,0x1fc0fc07883841b00d606a83241800b40540280132095043821010007d03c81a00c004802080e006a029), (26,0x5e41fc0f107083601aa0c906002d01500a004c821c10007d03c81d80d006002b812008203801a00a4030005), (29,0xf1064830015009904001f40f206802c8104070028), (32,0xff07883541920c005a02a013208003e81e40d00590240104070018), (38,0xc905a029812c0880438138068006), (39,0xfe07e03841b00d506803241800b4054028013209504382000fa07903b01d40d006002b812008203801a00bc052005), (46,0x1ac09c04382100ac004), (57,0x2d015007403400f007003501800a4028005), (62,0x1f00ce05702a010007d03c81d80d005e028013c09a046021010407403801b80bc0520220090030014008), (64,0xfa07903a81a80cc06402d010807402200f007002400a), (67,0xbf05301fc0f106602bc10007f03e81d80ea07203781900bc04d02100f805c0270128088018005), (70,0xa683380bc050027812808c00e), (76,0x7f03301920c705a021c10007602b80f806802f), (79,0x3e81ec0f407983481760b5), (81,0x7f03f01e20d806b03541920c005a02a01440a004c821c10808003e81e40ec068030015009004101c00a4030004), (91,0x17c07e02000fe07d03a016c09a03c), (94,0x3f818008003f81d80ae04f02080e005e020), (111,0x2f20fe06002000fe07d03b015c08404101f00e0060022009002800c004), (119,0x5f82800fe06002000fe07d03b01900bc04202080f8070030013808802400a), (121,0x1fe0f407883bc1c80df06902ec16a0a2), (130,0x17e07f02000fe07d03c81c80c805e02100f805e022009002800c004), (145,0x12805401a008a03801800a4010005), (146,0x8003c41dc0d005801f40da04d), (147,0xbc05301f00cc04001f40f207603401700a004d02200f407000c), (148,0x1980a803601a00b805002680e00600290100038010005), (156,0x17e07f02000fe07602b813c06e02f), (159,0x1be0ce05a017c0ae034), (171,0x3e81ec0f407983481760b7), (182,0xbf03f81e20ef07483841920a004c82000fe076030015c06e02f), (184,0xa603300d805c026811004200c), (185,0x1fc0f407883841b00d606a83341920af050026410e07f030015009002e), (186,0x53019806c02e0134088021), (187,0xa683f810007f03d01d80bc03e), (188,0x17e07f02000fe07a03b016c0ae03e), (198,0x2000fe07083601a00ce064828013209704381800ae04f), (201,0x7f033810007f03b01b80bc050027811807c021), (204,0x3f819c0c004001fc0ec06e02f014009e04602080f8070030), (208,0x7883781a00cf06302bc11c04e), (212,0x7030a083f81980a804001fc0fa07603a81c80d006402f013408803e01c00c005200c), (218,0xbf83300d805c028013408800c), (231,0xf106f034019e0c9057823810e04e), (232,0xf106482d015e08703f817c0ae034), (234,0x2980cc03e81ec0b8050026811007a00c), (235,0x14c06601f40f6050026811007a00c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x545062282484103a02210498807b401be073f01d7803b6021a042a806fc3be4110a0101063a81b0c0e8606e9034c81c8c167a00df007682cfc01e20c148110c3be411be08dd08c1831d423d501a9877c8237c11ba04c902608122c0922094508c1847ac12ce0ecf063a80ed40a4a097f04be8417a00930ef9074080c7411da0b9f044281fcc11be08dd04c6823dc020e004908c181b240d3e076d03778132403da019d059e8037c09ee0727027282cfc182a00ed040d803c61cae02510127829a4035207de8024c2214009210af090e40306110a0b1b037e81b5c0d5e0797078081ddc227607cf072b8203423020161008082cfc0e9a0c750296814940f620e47080a8152c05de02eb0176829a41a0e00c1007880576077a03da809ac113c0c6e031d0476823c4173e0317046f823740c82061104c6817cc11ee013506858163414b604f5026c836140992048b02488251401e600fd01108065c0e8a0747044e8058402ba073e80b0c2054101a096d08ce83c3a02bb08150406823b4110a092100928424402a6040700ae8058400d6003701ed80eec12fa03b904c18408c1d06010102c240886101a07e7046f82374128a088508c081dbc0ee210bb040a82274104a0b3f0108825b40427119d039340846102a080d03f2823741242012508488054c0252040700ae801ac19b6003700edc0f6c077209810723807060a1e0d98807ec237c11ba094504428460c01fa118108f58065e12ce0dfc807ec3a0411be08dd04a2820cc1076083f00f7840cc12da012500a98058c023a00fd0792847aa026b044f030582e7c0b7a031d0476823c40bca031704c68375c0b9a0613047b83c040eee113b0406820542332119b02eb81d3412ce10b70294834ec1e4a013500b5807b4233a073480b5c237c11ba10b504a280db402770e47009bc152c140501358314817b40bea06030319823c40b9208f302fd823b40bbe031702dd8179c0c36063b00e0825342122048b02488185409aa038701c680db406de038101c5818240c620e5f04c78264c0bd605d307238173c0b8a03db0312818e40c3205ff023f80ef40c0a105502ed8408c0b6e01610517818aa0267001d003780c5c11ee04bf019a80fcc00ae033b018e823b411e2000305cf827540042003b0442800140002098d03e181dd402d60133009a804dc02760197083081f2402020c5903a58259c216e0c750296841240f5e019d00ea813dc188a019880eac1b4c11be1165059f820740e9607c9008081aac110a08dd06c28131c0982109103d182514080e036b01da825f40346025508458341c0242015d0534806ae0562015280d1c040404fa12f7017b80a1c03aa02e680cec24cc099204f700cdc31142155019783e18221411be08dd04c68342c0b1a0a5b027a832cc09b204e906c2813240f46005d04a282054005e018783d781dd4110a0529029583ce40e9600fd068d405ae097e006f047b80074062e09d5000281dd4000207c3002b80cec063a08ed0478823cc00060b9f001d836a4131a1261086b811b4209a044f00b5841840f9201810406831640e960967063a814b40a7207af052d813d403b60d6080c0c1e8c0d5606d303ca81be40fe6005d05c0807b40356073300c3806040c2d016b847b80c5c067608f3082681e8c131a046d02278435c09fe07c3018e823b411e209d504428237c11ba0d0b02c68448414b604f5026c836140992048b024880174128a00f3040682054005f002f008dc46740e6500298014801b604220e2c8017c1e8c0eea096d00928054c02ba006d06ba842841e710021800e800ec00de00570002800040006002f043980084033a00b1073e81f0c00ba07330480803a6081a0c128017c03a404a6001d018b800ec110a006f002b81fcc000a000106d48263400061261025f823dc13aa033b019a823cc11e208ed018e80fcc07a2002f00cd8305421ae046d082680a1405a2027f027f83cf402360f29089a8372c15a6086b043783c0402d60ef9097b83fdc016e06c900cac1a7c0eda0a7280b5c237c11ba098d02c68296c09ea04d906c281324091602b504a2803cc2066004f84b680492005f0885046f82374131a07c303ba84bdc0f92058d052d813d409b204c9002e82514101a002f054a842f40e95001d801d801bc00ae0005025f80074008200a300758013c02170761007dc065c0ebd00a380ce8068c0f71004f893084a3c000a000108b482634000604bf047b83d7c0066030f027a813dc19a2058d02ca8013c032e0c15013f83cfa009f0933039981f2403da0c45060f401060336117e8019c252c1ebd001d801d801bc00ae00050000836a4131a0003025f823dc0066001d043980674048e076101298334401620733002e824ac126604c900f6813d409ee0907001ac16340f5e04f100ed81f220067003b0442801bc00ae08df046e80014000200030930812fc0066013500cd804dc027607610129803a4006a0041018680c64047e005c8020c1f240ec207c304c6823dc13aa033b019a83a640eea106105cf823c4063a056709338316414b604f5079c83114131e10ed0278400d60ec2025303e182214131a08f702c6813d419660d8503d184a44253a0b35092e8084c0e660e9904b68140c13c50033801d8221400de005703f98237c11ba00050000836a4131a00030930812fc11ee00eb018680c64048e00ff0020800cc0ec206eb036281d640d36076900ca8065c168200a30406800d404fa025501288093c009e073d04828259c216e01d100b982074216a075b004380404218a00fb008582f3420ee032501a981d7423a20a91076980ed408ca104901b58425c164607db0597807fc044202e9017580bc405e6006b00b581ff4105a011b0111c0ac4187d022183ac81bac0556011b043782c9c1bb20b2d070c82c84160d01ff84068048402c602ef003580ba40ffa01f58154807ae054e01528043c2034110a0087053482adc056202ab01598210c05ca02eb01788079e00d601cd83fe8054a010f080d00908058c05de006d00358021c194d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8430418822c40fbe0a0905b98376a044301d3053480ac4055a02138844809f203a70285017783054035302a70172404360ede011d04b6820540efa0107040681f9c089e04fb027f80c5c110a08df046e8263411ee0d8502648130409220945085d82cfc020207710203804342092053902918296c1c8e0c4501dc8329c211602eb001bc00dc00d5010d86c2811f409e6010c808ec2054101a02128086c205412421091020380434114a0549028780e4c233e0e468086c0494102a088501088054c105a0163008e40406020e089d00e98089c194e02ef017880bdc14d200f180a98037e05620c148024c113c09f604ff018e823b411e207f3046f82374131a08f7074083be4009201a9027a813dc0a72) (ReplayFast.packedGroup 0 0xd702c7017780944049e006b00a98055405720e1d070483d5c0ff6))))
def a22 : List (Nat × Nat) := [(14,0xf106483001680a804c82000fa0790340164082038), (16,0x1e20d5064830015009904001f40f206802c8104070035), (20,0x5602a00fa06802680f007002d0148030010005), (23,0x4001fe0f107703581a00cc05d82d81500a604701f40f206802e01580a004d02201040700300148030010005), (25,0x1ba0d405a0254108035), (26,0x10107883841be0da06b033813c056), (27,0x12805402940d003801800a4010005), (32,0xd606a01e40b2049), (36,0x7f03e01ec0f107483841b00d5066032418a0c005b02d41500a2050026412e08704202000fa07903b01a00c005702080e0052004), (39,0x8003c41dc0d005681f40da04d), (53,0x15f429814109403f81f80e406d03301500a204f027012408a04001fc0fa07903a81b00d005e02e013408803e01e00e006002f014808802c0120060028010005), (54,0x5602a00fa06802680f007002d0148090018008), (67,0xfe07883301800af05402000fe07d03b01d40e4068032017809a04202080f807002e0148088018005), (81,0xd606a01e40b2019), (96,0x7f03c41cc0e407003541920c506002d816a0a8053028813c094049023811408404001f40ec068030015c0a804101c00d0052016), (111,0x2f00f804001f40f206d034015c07a038), (116,0x3841aa0b5056828013a08c), (118,0x7f030017e0ba05b02780fe041), (120,0xbc05301f00cc04001f40f206802e015c0a004d02200f407000c), (125,0x1a80b403c81640ae034), (126,0x8003fc1e20ee06d03401980c005b02a014c0a204f027011c08704202000fa076034017008804101c00a402c004), (128,0x3f81f00cc06002000fe07d03c81d80d005c02b813c09a04402080e005e00c), (133,0x1ac0d405a01e40b2034), (134,0x3f81f00f107483841ba0d5066032418c0c506002d816a0a8051028013c099047021c10007d03c81d80d006002b810407003601a00bc052005), (141,0xd605602a00fa06802b01340820380148030010005), (142,0x2d81580a803e81a009a04101c00d8052005), (153,0x3c41aa0c906002a013208003e81e40d005902b0104070018), (154,0x7203300ff07e03e01e20e607203601ac0d5066032418a0c005b02d41500a2050026412e08704202000fa07903b01a00c005402080e0068029), (155,0x7983701b60d806a82d4128054), (157,0x3a81cc0e406e036c1b00d505a8288128054), (174,0x7a03cc1780b50520250068033), (176,0x3c41620a803e81a009a04101c00b8052005), (181,0xe607203701b00d506602e816a0af055828813c09c04a023410e054), (192,0xfc07883601ac0d506803301800a0047022010e08404001f40f206002c815809004402080e0030004), (195,0x7f83c41de0d606702d80bc0560280118082029), (202,0x16c05a01d00d804401e00e004800c004), (203,0x7f83c41dc0bb057829811c02e), (205,0xfe070837c1b40ce04c825c10e07f), (206,0xfe07083601aa0d0067028013a09904b821c0fe060), (209,0x7f03e01980c004001fc0fa07903b01d00dc06802e014009a04402080e006e00c), (212,0x2fc0fe04001fc0fa07603a81b40bc03e), (213,0x2980cc03e81d40b8050026811007a00c), (224,0x3c41d60bc05682a814802c), (230,0x14c06601b00b80500268094018005), (233,0x2820fe07c02000fe07d03c81d80da06802f015c07c038), (234,0x7f03e01c20dd06b03541800b505802a014c09e04e026411c08d04382000fa07903b01b80d0056028011008203801b80d005c029), (237,0xf407883981c80bc05d82d415a0a4051025006802c), (243,0x5302500cc05401b00d005c02801340700300148030010005), (245,0x2980cc03e81ec0ea05c028013408800c), (250,0x14c06601f40f6075028013408800c), (255,0x5041fc0cc05402000fe07d03b01d40dc06802f014009a03801800a4018005), (264,0x56808003d01e20ee07303901ba0d006602ec16a0b00540288140094047022010e07d03401700a004d02200e006803001780a401c005), (265,0x7f03e010007f03d01e40ec074034017807c038), (272,0x3f81f00c004001fc0fa07903b01b40d005e02b810407c038), (273,0x14c06601f40ea050026811007a00c)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x20f02e5017780bc4020d0121814280a1c020f0171055b401ae102a010703f281f9c1682080d03f48221414d212a500908058c00d5
def a23 : List (Nat × Nat) := [(53,0xfe07e03901b40cc06002a014409e04e024811408003f81f40f206c03401780b804d022010407803801780a402c005), (131,0x1fc0cc06002000fe07d03d01d80d805e02e013408804101f00e006000c), (144,0x17906603000fa06c02e013408804101f00e006000c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2438 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2438 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2438 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2438 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2438 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2438 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val) < 2438 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 49, outRef (448+i.val) < 2438 ∧ newAt (outRef (448+i.val)) = (448+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 497) : outRef (i) < 2438 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_4 : i < 256
  · by_cases hp0_2 : i < 128
    · by_cases hp0_1 : i < 64
      · have h := routePg0 ⟨i-0,by omega⟩
        rw [show 0+(i-0)=i by omega] at h
        exact h
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
    · by_cases hp2_3 : i < 192
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
  · by_cases hp4_6 : i < 384
    · by_cases hp4_5 : i < 320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
    · by_cases hp6_7 : i < 448
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
      · have h := routePg7 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 497 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 497 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 497 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 497 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 497 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 497 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 497 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 497 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 497 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 497 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 497 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 497 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 497 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 497 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 497 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 497 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 497 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 497 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 497 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 497 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 497 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 497 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 497 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 497 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 497 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 497 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 497 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 497 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 497 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 497 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 497 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 497 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 497 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 497 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 497 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 497 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 497 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 497 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 6, newAt (2432+i.val) < 497 → wantedMask (newAt (2432+i.val)) = get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2438) : newAt (i) < 497 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_19 : i < 1216
  · by_cases hp0_9 : i < 576
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases hp9_14 : i < 896
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · by_cases hp12_13 : i < 832
            · have h := newPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases hp14_16 : i < 1024
        · by_cases hp14_15 : i < 960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases hp16_17 : i < 1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases hp19_29 : i < 1856
    · by_cases hp19_24 : i < 1536
      · by_cases hp19_21 : i < 1344
        · by_cases hp19_20 : i < 1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases hp21_22 : i < 1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases hp22_23 : i < 1472
            · have h := newPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
      · by_cases hp24_26 : i < 1664
        · by_cases hp24_25 : i < 1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases hp26_27 : i < 1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · by_cases hp27_28 : i < 1792
            · have h := newPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases hp29_34 : i < 2176
      · by_cases hp29_31 : i < 1984
        · by_cases hp29_30 : i < 1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases hp31_32 : i < 2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hp32_33 : i < 2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases hp34_36 : i < 2304
        · by_cases hp34_35 : i < 2240
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
        · by_cases hp36_37 : i < 2368
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f h i hi
  by_cases he : i < 7032
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7032 < 497 := by omega
    have rr := routeEq (i-7032) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 7032+(i-7032) by omega]
    change Replay.Sat f (wantedMask (i-7032))
    rw [ne]
    exact good _
