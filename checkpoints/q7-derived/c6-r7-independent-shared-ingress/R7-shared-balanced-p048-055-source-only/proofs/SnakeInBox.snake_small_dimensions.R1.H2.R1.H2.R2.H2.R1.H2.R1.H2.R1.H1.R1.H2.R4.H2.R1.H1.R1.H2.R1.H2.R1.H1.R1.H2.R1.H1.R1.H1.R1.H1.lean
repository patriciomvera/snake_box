import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1521c6c54c2a715e0ab0e8478e39c1cdce6c7910e187043801bf0df06f437878d0dd9e2037478706f0370e940d806b8358e820d539e9cf01a873b12b09604d425d2db0c0cae256f266932898c45a22c522c99e19e0cd065c9901950ca130c8d20b0233918c8c40a7 else 0x2c02998b328172d22089042581569ab48b4682052ba0554ad4b9a559dd893e49926d13655a2a1a53210f485e43623711d0ea446c3a82859438a1850bd2a47763ce1e09e4cf254a8a498d5c6b03701af0e78e983971ce0e6c7327493a40e54e8e87843bd2490622a3) else (if page < 3 then 0x64fb2759380f764a03d59240f4648b2429b14d0a6352ea95949733a9a18d0667b36d9b68db0bb936f2c8163e6d936e2c71310add4b818f130a63656da5bd6b097d5c223ad4ee8d830ca3a11ce61553aa9d0c2e8d65aaa9ad6428342c1ac98b648304179608b34818 else (if page < 4 then 0x225110888a48223c3294900ca3714b8adc554f7a7753929934af1ee0f79bfacd36b853b69c74bca5732086f43861be8eb47583ab1d30e91b3e3aa6b70ea4746c9b64d35ae9c54c7a5dd2b69302e31728b985dc2ea664d23d9981e60f287903c21e00ee8771932c93 else 0x79d3b81dbc63f75c1905becdf475a190dbf863e6fd3ad5be6eff6fc5241e2e60b73d1885b46f1430eb6adcf2e776d139d0a145c72f21785a7e5c62ed1710bb2e7069b9778b8a5dd69d175da6ce65a7fd3c29cc4ab25d92b096a4ae2711395d634fea77d395cdc440))) else (if page < 7 then (if page < 6 then 0x70526893649b44db38213430254dab815c06fd67023ffa01d009494a499b76910805a495b74db46dc2491ff8fe8422217d0868566a8a109fdc8556a7a1490a2fcb42a35350a6fd4a855416a014f9a78d39e9a74bfa58d274d6e6cb3621af8dd8e1a3743b84dca6eb else 0xa6ad3369834b3a4fac31da6b16588ac39670ff559bbfcd5e8ec3574bae55e6ae85793af5fb0af084a53b2922a30518aa51d0ce7e5493a15508a8a73ec285520e837412a3aa2150ba8354069f54f2a7453329814b2a4f27ad3d89fb4f827bdc40fe67f2bf8a0489a4) else (if page < 8 then 0x62bbead8bafb183c31398b2fad62fc1ea28cc6383f4462a33517a8754129d74dfa67d30e96b4a15d72eb1754ba85e12f1577ebc05e1bcf9789518a8b54369d54cea6152d1e0eb765b92dc5e3cb895c53c7601ef035adbc12001096a8ad446a19507a8153ce9d34dd else (if page < 9 then 0x9804780f5e7ac8ef9eba5f91de3d6cbe63bb2f83b29d80ebf1bc3af46ecec52e88dd4b963732e48fd94aca5854929694e8a665fa90517de40e4ed27647549d64ea931c7523a64e9931498490d1b3926c6c491048792612163611af8d73ebd88cc4983e31558c8c4c else 0x93d4a02628b40941c9ee50531693fcda958eac155caafe4d126b935499a4d2a5152328f548325292acbc64a3254927c94d4593629b0a52d29a9584a9a7024853014e34cfd3852fe91b22bd1608b79009f5cfb07da3f21f790e4871436a1c10de86e97d21aa5fe7b0)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x676478e792ceb8f14f15958cab6584ef19551c0657c6fd95d1be9db300d818c08602cac256538b5d92ed5768bb35e6af4179734494d4d097a2bcc9a2ca6d79f37f94e4d0e6fd3965bdade972332f94aae42664b929b8ccb9684b3e93ead06508b4593e2d2167f281 else 0x944cf9251b2879464a3e51128e9f14a2e7beeaa751ba7e4df27293749c64d8e61728b949ca8e5892fc965d1325d92bcefe4b9418a0bd02247addc6eeb79dbc2e147094f3a4893cb9fcc8ddb18d8e6cb364a77b3ed9f6480da20d1868a3591ac53b467533b63c8ce9) else (if page < 13 then 0x80cccee7f8fde7ee3f6dff0ff97fd4c766393229f54c6a63f3e7a28cc6e6433e99905166558f877c63e2df12fc1a1ed0d1e88f4594f501a808f4a7a3501de9142da02d0f9e16f0e7863c8e52cf287924fdde52f259fc50927ed3f576d3b65db0ef19453bc1def290 else (if page < 14 then 0xa12c2c26f1428a2bcdca6ed427a3d41960d3067842c20a10d08c841c23a6b908a9ac518a10908b9acd18e8dd461810c07605102a8164d2a68f40a9a44d3e05302b9a4c0be6a140d9a650268b902d9a7502e00901280bccde6753fb80b4cda67b3fe9fd4cd66793fd else 0x9d7512e76144da3bcec689d478a42c5ae2d51698b3c5967413a3a23ce8a2891438a144fe7311558ab51068874718a7d1028854708924e2222b10b883442a21111f89142ee17d3839c0c2f617f3829c250be189387a19517e70b43084d42a215737485542b26e7375))) else (if page < 18 then (if page < 16 then 0x4b624b124291f48f24552288fa465218109a846422a0fd07083741b209100c7583ab17b4bd65ea2eb1754ba45d02e79730b965ca2e4970cb845c02de16b0b2458f2c59628b0e5862bd15e09ae45b8c046127511859d4ceb28931828c34eaa75b44a9d7d13230f3ab else (if page < 17 then 0x209104081ca39206a2e0819158899c31c6830367ac8d01d28e4e6ec0cfdb12d2063faf7d56833d51c0cf128e33b4550ce8fdd22f38d152245641583fbea9f52e0f706b809c02e006ffb7ddb3ad9c6acb561aaad466a2b511a78d326172f1977c9a54cea67131696d else 0xf7041c05d53da9a54c6a5cf517a7ba31c7adca6c033ed8fcc7d63e000154aaa351928b927a939499a4c91428a044f227112e89644aa24d12088f446a22d1108874429f18f867be3dd9ede1a87197c79c60e2e7165271c5117471328a94389ec4f38641051eb4413)) else (if page < 19 then 0x31a0e448d638c32218956b464231d9888c304112059029c4ca13378a828dc86d61880c3460e3ae1d08e506004051fd8fb860238b2030fe43141880c28ec074038e04a024867c3391848c106041790bb85d43881a00cc862430e1840bc05d82e80df05a02bc12a093 else (if page < 20 then 0x8e446f63691b28d4c69e34b1a08ee474a39d1b88d6468e332a2784ac24e1228806bb1d7195075b7e7bf32130fd96ba35cdae4efc70cb4d5a68da06cf34b1be0def698366d8f687e43ea8816a8a02408a03d1a67f64b5a5a90048c83891b80ae45703089840ac6635 else 0x9ab4c4a62332d9964c36683340987cca656727793b4a4e53123f932ca6649d2219c948ce46329f94ec8ba52f294916ca4a3d535795a4ab643d21791c481a48b241921c90247d1d18d546a234c34291948c245522990748323451a18e5c7263c31d78eb47423991ca))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0x55d2abd3b90681b594c1d2a55b2a81544aa40034f227851622c040f17526cb41d9b3cd9a8f74799f851aa7df468a334c166113d7983cf5a60d3d5a2d51625e53c397a4f0a8ab2f39e0d14a8a146ba2f516e8a744f9f7503a7bd3dd9f9cf6a8074029edcfca64b391 else 0x29cc9193262bb24f0ae962027d68d43e9f022be7ae3d796d8b6a72f3c60ab2c39351bb406de34f8742f9e19e1ff9123a406109416e9bd62270fdd3f53a721c28bc1b1110c8a2e477c6aae084cbdd4519bfcd247e7383479d8326941873465a110e53e294fcfca553) else (if page < 24 then 0x3332e0cca481f5f4c32958011438f43b4fd22c95d7c165b32c38943245895267f24e0f260acb0f6f599696e705516819ea446fa3823ab35f32b088f647d05eae882672d45fd910f40e3d313d068d4f6afcc00432418ec52cfa506d3902bfa44af8e68dc64a44d111 else (if page < 25 then 0x2048060224fc856518b4e2270f38718ccc1a60c2ab2d491828c045fbbe5df6dec6f6be91f4b53ca9dd4eaa73538a9bd4daa6b533a9954c2a5b52ca95d4aaa53528a93d496a4911600845f8d6898c7c20e1440a2045500ca11ca35b831881ca846650029fc4796721 else 0x388344980ec012a21f8cb5423b3bc29ea1cd0ce3388e104f90db95313022651573c31eac9d0ffb68f9c0ce026fc0090cc065e0010020d24698136104882041414a0a6051c2861440a1052c2921450a4050429e14e0a30119ad2b1a7693b71db67687989b4041e337))) else (if page < 28 then (if page < 27 then 0x5292400c242d8245005d3011ab127a5d53288ac4bd278c77859c1eea2cdbc891927c2909322e8e3a2aa2246ae6920f04443731c152eb9d8b3e6032c49131d4ae6848148e96cc31e5b412b582651e0e8c8e4b5f0810700638a4b1948ed269882e5b130239892aaec5 else 0x5d1268cddebd67b9afc103b14a7afa0363d27df3f034543d51265b02345bc02b65390b385fef6c4f2c73dbac2fe83a47b46d0ff083787552fcba10e58ce034cba55fc202582cbf5760a46946eec20039fce64672368e95f97f6f82386c6d838a976605a38871257b) else (if page < 29 then 0x4a8b77cc0061339a32b4e187dd8e3b715c9a82c8e1a29c5e0e9e4aebcdc57e64b2a034360eb19a178abaced627538e80461f66a98fe0955f070d641721704509d09114129563048689b06d4c228a8259f8633b10e09e92842be150610c34454401e16cc58c278bff else (if page < 30 then 0x11e856e0c26ac879bc885aa62693aafad7d42d60da2dd59962ae425a59da48dd44a7ab684703964513daa3e0e8f6c8c4356046c07f9203136e8898069abc89a00682a1ed035aa11409282018643e7aa10962cc19c86cc340fb28b24fe06e1d506bd22aa5394a862c else 0x2ae95783b0a583392b910367b52aaa3a97f52a21e415dd7f8f655c74c29866606a97b438a7d53e0f4b94c23c4a8752090620506a4fa1b5defa9965318455cac3e34eb237d4b4fa07cbb6109623484b089a47c50c5692a2ee1fe1df0f18adcb3c16c0ae85ac5682b5)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0x3853b2240ac7863bc89e4092d78c632f5976cbc0e698c85f44a667c473638c946682c8813065fd63aa0ae43e7cb3b4ac56338254302a49d372982559b655bcd234564b7646b41f13009fb0fdb22c2db993d800c153773f6a1d85ab28a2b8d19d351524b9b43a6f71 else 0xed94862b451f2904b75b04a0f6cb802c2691b756294c847cd8848504c57d01556a7143e3ccbba074017ca784f117107c917a5284cd8d9cff00165f29021008dcd3508ac18f2c7644ea2391526c761a1a88430e9114d1b0a5bd1939704b365b92df96dad365b4709) else (if page < 34 then 0x54bc0d5f8cfc41b7037419cdda74b4714f9b1590158091a4602568480989f61c76ca04044a10734a92294a8c1d25eb8bc93ecbd55f03629ed67f90c0bda1eda3cf01380800502da0880464fa000c0051c2005a02c009a29877c7cc7250efdb0f1a40ea04892ac7ca else (if page < 35 then 0x6f5124dd9315b42bbd551067f525e13bcff44f029136191a81ed8b10550d2619281ec6d59ca50d08d0b164901ae7f6b71d3ccd0732494d04c6b06654912233c3061231420384fea3049be9a0c8a427aad3895ee4b8f714159641333ea87b0a0905c681c65927881a else 0x9abb5252252925d1a29288b2315eaaa4dc4ab229b93ca3b252a4612d4d53f1984134b190b0a4a5020b30ee076f1669551d24f637f5a92d21d1db155be01ec2d046bbb48882d027007279c03718f4261b14b3adf53c82524b4f1974333a4dd1a7ce3dca50d57c7d1))) else (if page < 39 then (if page < 37 then 0xe414755980080bd23d58ca8f747c18c1118bce4ec93e89fc48f4ea48ed698d1e252003cabee2409314711243d47b494589f250627a145cdec272291cc399ee0ec0eba5c8e2aa366c1867ccc86596740635a42d4975104e51287dc2a71f223e28a80b9941ca9e95c else (if page < 38 then 0x25f46b5c4e5ef6bd375d284945455c51d60aeeb0ae1c2c61e9e06bf35fd1b4f7b0ecae64df2d850948b9ce4d2c20c8caf1ef51fe74bbd48fad1fd8fd1da96088000af182076c6a452aa9f62dcb636deb3e588611f4198c29e7a6560c7c5247af19b09205f4264123 else 0x148b76697039832444a1c630b3794114c3618c182c67dc9893850a2854ea8bca01542e1fe2c665dec29d39a2e15ed0aa44fc3693ea43a91e69df17b111d73acb75984330a7a50300f808c25a6f708b846022c01a838c710fe118b3989cc8efe7333c09e0e385309)) else (if page < 40 then 0x5cb187d27412e8189f4d026777188a2e526ca103571f2433a19b5f11e084730df7a59d9a5550d29000a661b86ce13dc65609a8d04cfa655feefe99140aa107c1ac6f485ec3212d36a804bcc1cd0a6eaba81ee03a260e8b5cf0024832c434c4665125351a56196021 else (if page < 41 then 0x3e11fa1ee493b15c0ae5b8ced5125399cd3c6a771d2ca4a4e36455e3d9811650c292378a3e630c6e74761c72688082008953c52617b8bb466812564019323e451b73c04b02601275622b0801ac98344ac911ec0db52605f09542f9526a41001240f32a19b4254be1 else 0x54fc09e06e03803100e20e707302e81e056213caa9017c0bd06002fc6a41006e41f04f9e06f1498a10226a3a))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 4 then (if page < 2 then (if page < 1 then 0x5481986c006597203e0f1084302812042b204c0725aa602e0d5f884220b71d0a58d10e568d6140dd87c68046376687d00e9c280311902f4006e2b92a1680e675ac59c8b245cd2b02b4f297718856d415 else 0x334de7b23c731294602272cb51252b449f52688727c0625441262381182e84c60274f80223a1ea031bd0c9b1e36140dcadce3fd27058632f6140d14d32a0742d50861e6a554a91b217aaeb694e01cc18) else (if page < 3 then 0x55eb4452b57d06252dd14dd3b2e4be6c8a713c6a6f09914c1b0985e69c014b8025985234c1a7908d8482408e58a51191ec4d5de265f62e8d6ceaa8562d82a6fc8f4714270c391150a759446f4d1f4d4c else 0x218332392d1e6be386bb2324d09444489060302c7001c0a2100db66710c92ec5c9244b70a2217440bd82117cbc0ea5f304a81b4c636861354d99da3125d9f55a2433d815bc760f9324b075298e45769e)) else (if page < 6 then (if page < 5 then 0x16e8f0dcb0a115482a2f07ddc3e8207a4ba8c19e68e455fe3219c7f1ad05469e52bc38370b32c857121651c164348f57b943ac03d4e9e089549ae1d8389d54fa0ec821c47d1e46d07779fd8ec693d1a9 else 0x5004e2d15540ca1650db79c147c5613109c1b263b09e8350df204c73163d2910f4819941306128d70f07e0d4d8166b93f5386ba813f9538a8777c047984511623e6e478130ad2409e85a410ca1a58c3b) else (if page < 7 then 0x2c5b3979b872908601c5300c820e78aa471880d08217b3f0047b4f632d590c0a3996097c9ab7bd090b511194a205c5426dc9b057cab9ba01574199168762907aa2945aa68130846443ec8a2fdd04d83f else 0x249ad9f5789564e7f25a96e4f3dc9330c892ae2b81201a6827026158e64c9219315472)))
  (v >>> (10*(i%64))) &&& 1023
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xc031e2d5fa036d11249ebaeba517f50c2da70a1a33ef00323bb8ede42adea9e4e9e1bd349be37b8ee562887c40cd9540176188d03a331c838b4f1168d78e63181bb27ac0ca99503c else 0x9557835dc4c985f74aa9321882720f03651d2f849af7194ac2041e95e473a152a2e9a8666eaa9c2e69f83eb74d90243839a56a929c2158df9314972584eb1fa81a50ef41b0dcd8e0) else (if page < 3 then 0xc1ad0a6dc73cc96bdc1423ced7d914877f3c928469007e6f73b8d85930c4d67d3672f41737d18cb72cc9c55c6b678bcdbdce876c1347463f540f7056139c29383fc042adaf72d7dc else (if page < 4 then 0x2bd56b3adc2cd7b864e8eaa3501ee773b9dcee773b9dcee773b9dcee773b8c2ee43df242b61f84123bc355a55cb0089a76d51c6d05b065f70ffdcd493dd1b6b535ad373e7f71b3b7 else 0xee437b8055b457b9585be07b9dcee31bb988ee29df8c53a040f5dc2b773b9dcee3cfb96584c23b88b83c9d3479ee643b8bdee1cf3ddcb3093b85e26a1b41ba833ca5163bdf73b813))) else (if page < 7 then (if page < 6 then 0x968ad2b96d7773b9d84bf73b992ee0ebb9dc64f73b9dcee773b9dc05a963d1ca0f72e9dcee77183dcee08f51dc5fb36f93aaa0ffb84cee770a0805c92225dcee773b8848c22bb97f else 0x46f7106afee65297bcee77003dcdf2cfb9dcee55fb40cd162a01dc54f7087dc97f73b989674c01bdcee06ec9dcee0efb979e1773b9dcee773b9dcee773b9dcee770b7dcee77195b9) else (if page < 8 then 0xee77209d5ee773b9dcee770e4bbee68eeb51d0c67567dee116676ebb92a4ca12e773b914ee417b936ee773b910ee2161ddcee7717182ee160107b3beef31dcee00f70e944b8fb8ef else (if page < 9 then 0xee532d07c8198b8a6a0e7712625ee4b1a1319c253b9dce654f1ddcee25a26ccee38bb9b10ff731f0a1ed0bb84bee5178c5233a7f0eec1c43059dcee4e749af27773b9cb3077395dc else 0xee773b3dcee773b9b4ee347b9dcee773b9dcee773b85dee773b9dcee7734bdcb87729fdc6d6f7b9dce9f53b89cee773afdcee77317dce9759edc4ee771cbc3ee11e5d86ee77289dc)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0xee3ebb9dc7c772b511ee77178beee0cbb917ee657b9dcee24767dcee0bbb9dcee633b9dcee303b818ee727b9dc02770929bee773b9dc9f773b9dcee773b9dcee773b93bee772addc else 0xee773b9dcee773b9dcee37fb9dcee773b9dcee773b9dc22773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee24bb9dcee773b9dcee773b9dcee5bf2fdc) else (if page < 13 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc2cf73b9dcee773b9dcee7708d0bee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee58bb9dcee773b9dc else (if page < 14 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee3abb9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc))) else (if page < 18 then (if page < 16 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc40f73b9dcee773b9dcee773b9dcee773b9dcee773b9dc else (if page < 17 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc)) else (if page < 19 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else (if page < 20 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc) else (if page < 24 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else (if page < 25 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc))) else (if page < 28 then (if page < 27 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc) else (if page < 29 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else (if page < 30 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc) else (if page < 34 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else (if page < 35 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc))) else (if page < 39 then (if page < 37 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else (if page < 38 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc)) else (if page < 40 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else (if page < 41 then 0xee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc else 0x773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dc))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x9402a007003001480980480089402a00d003801800a404c0249402a00d003001480980480089402a00d003801480980480089402a00d003801800a404c0089402a00d003801800a4048008d20390148097480e4052027a9014809c04ba4052027012f20290138096a414e029013d380dc04e007ce037013801e9c05e027003e7017809c00fb80bc04e007a7014809c00f9c052027003d380dc052027dc052027003e701780a404f780a404e007dc05e029013d280d404a005ca0350128017280d405a025d405a025002d280a404a005ca02901280169406a029012ea02901280169405a029012e501680a404b680a404a005d405a029012c600b0038010006402c014004460130058010006402c01400446013005801c008003201600446013005801c00800320140044c81640720199901c80640133205901080666407202100ccc81640320179901c806402f3202100c805e6403201700af201900b80562e1159904b806402f2e03700b801eb80dc02e007dc03e017003d701b806402f5c032017003ee01900b801f700f806402f3209500c8056a80d402a0059502a806402b2a03500c8056a80d4032015e806402a005,0xd8c0d280cc40c600bfc0b980b340b060ad80aa90a7b0a4e0a1f09f009c2099309650938090908db08ac087f0851082407f707c8079a076c073f071006e206b306860657062905fc05cf056b050704a3043f041003e103b203830354032502f602c7029a02840255022601f801cb019d016f0142011500e600b80089005a002c0000) else (0xe406a02900cf902080e406b0407203500cc101c80d4053e407203700cdc80e406e029f203901b80a7901b80a40337204101c80dfc81040720378203901b8066080e406e029f203901b80d7901b80d40530407203701acdc25b37094cd816c07601f00e006e0320134d816c07601f00e006e02600b4d816c07601f00dc06402600b5b80e406e017ee03901b805edc07e03901bfe03901b80ce080f40720359a02d00e803c01c00d40640149a02d00e803801a80c80480149a02d00e803c01c00d4048014ea0350128057a80e406a015ea03901a8097901a809402be80d4066025e406e035019f301d80dc067cc06e035019f603701a80ce5e1299702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ede02f015809ff01780ac04f2d094cb42332c05600f006002d01500900192c05601b006002d01500900192c05601b007803001680a80192c05601b00780300168090019b407a02d006ed01e80b404be80b404a00dad01680ac01bb405a02b006fa02d0158036b405a02b012ed01680ac04b680ac04a00df405a02b012eb01780b4057d80bc05a02b948467c81a40720299401a00700300148098048008,0xddc0daf0d810d530d250cf70cc80c9a0c6d0c3e0c100be20bb40b860b590b2b0b150aff0a9b0a3709d309a409760947091a08ec0888082407c0079207640736070906dc06af068106530626061005ac054804e404b604890473045d03f90395033102cd029f02710244021501e701ba018b015d0130010300d500a8009200640000)) else (if page < 3 then (0x62819409a045c502a813408b940aa04d022e2812408a005c502a812408b54092045002e281340920459a049022801728134092045aa04d024811682137a084d68212fa084b682129a084668008002080f80780380180082800c0040010407c03c0180082800c0040010407c0380180082800c00400104078038018008304082039010c081040720218203d01c80870410204101fc0810407e021c102080fc0730204101f80e6080fc0720218203f01e8086080fc07a039bf03f80fc05f7e07f01f80dff80fc06e02ffe04101f807ff810407e02f8203f017807ff810407e0378203f01b80bff810407e03b8203f01d80bf0417a04101ede81f407a02dbd03e80f406b7a03d01a80b7e810407a01dbd02080f405bf408203d016c101e80b403b7a04101e80d7e810407a0358203d01a8076080f406a02dfa04101e80ee080f40760358103c81040737207901c80a7c80e4052019b903c8104073e408203900cdc8104072029f204101c80a6080e4052019f203901a8067c80e406a029,0xbdf0bb00b810b530b240af50ac70a980a6a0a3c0a0e09f809e209cc09b609a0098a092608c2085e07fa07cb079c076e073f071006e106b206840656062805f905ca059c056e0540051204e404b60488045a042b03fc03cd039e03700341031302e502b60288025a022c01fe01d001a101720144011500e700b8008a005c002e0000) else (if page < 4 then (0x15406a01d00b805802a81480295406a01d00b805502901100295406a01d00b805802a8110029d40ba05500add02a811402bd40ba055022dd02c815402bd40aa053022d902b81540a7cc0ae055029db02b81540a74f0a6d3c2934f0a0d3c25f4f094d3819c06e028013c09404600753819c06e02f014009e0460076781bc0be04fde05f027811f7817c09e04ba685269a141a684b69a129a603300d805c0280134094044a603300d8050026812808800ca603300d805c028013409400ca603300d805c028013408800ccd036813401b9a05d02680376817409a00dcd026811401b7409a045006e681b40a204dcd026812c01b9a06d026812f6813409600d9a04b022803768134096045ba04d02581175813c09a04ba485069212fa484b692129a484669006802c01400920460220022900c802c01400920460220022900c803401400920460220022900c803401600a00490230022900c803401600a00490220023240d2049023d1c22f920c7024811f1c0ae047003e702b811c00f8e04f023801eb813c08e007c7024811c00f5c092047003cf024811c00f920c50248116c8154092045,0xd190cb50c510bed0bbf0b910b630b350b070ad90aab0a7d0a670a510a3b0a250a0f09ab0947091808ea08bc08a60890087a08640800079c073806d406a506760648061905eb05bc058d055e0530050204d404a604780462044c04360420040a03a6034202de027a021601e701d101a201730145011600e800b9008b005d002e0000) else (0xe104081840bfc206102f81670817c0ba059fe05f027807f7c0fe05f02bff02f815c03fbe05f02b813ff817c0ae04ffe05f02d815ff81840be01fdf030817c09f840be04f00fff030817c09ffc0c205f02be102f815c09ffc0c205f02de102f816c09f5d08bf083740c205dae03700f805d02d015009801cdd03e81740abf40ba05500efd02e815409bba07d03081770817409a01dfa06102e8137740c205d02afd03081740ab840ba055026fd02e816c0ab5806c01e00c005902b0150031e40b204900cec81840b2019f206102c8067640c2059024e102c8124033e40b205500cd902a8124033840b205500cf903081640ab840b2055024f902c815c033640ae04900ce102c815c033840b2057024d902b8154033640ae055024e102c815c0ab570a7d5c293570a0d581ac05e02c015c0a404600b5581ac07602f01600ae05200b5581ac07602c015c0a404600b5581ac07602f01600ae04600b5581ac07602f015c0a404600b6b815c08e017ee05902b805fb817c0b2057aa853eaa149aa8507081740b2055aa03500b805802a8148088014,0xc940c650c360c080bda0bab0b7d0b4e0b200af20ac40a950a670a390a0b09dd09af0981096b093c08d808a9087b084d081e07f007c2079307650737070906a506770648061a05eb05bd058f05610533050504d704a9047b044d041f03f103c30395037f0369035302ef028b022701c3015f0130010200d400be00a8009200640000)))) else (if page < 7 then (if page < 6 then (0x1de07f037813ff81bc09e02ffe06f03380bff81bc0d602fef03881bc05fde071037813f881bc09e02fef03f81c40dffc0e206f017ff03881bc09fc40de067027ff03881bc0cfc40de06b027ff03881bc0d7e20ed03881b6040fa071036f681f40da02ded03881b405bda0710368137881b409a02ded03e81c40dbf40e206d016fd03881b409bc40da065026fd03681ac09bc40da06b016fd03881b40d70207903881a7a40d2049014f481e40d2029f206902480a7a40e2069014f481c40d2049e206902480a7a40f2071034f903881a4053e40e2069024f90348194053c40d2065014f903881a40cbe40d2067014f9034819c093c40d2067014f903881a40cf610abd842ab610a7d8429b610a4d842836109ad8425b61094d842336004001840bc05c02c01400416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c0140041c2081030808784102061028f081840b2021e104081840b3840ba059010f081840be021,0xb7d0b4e0b200af20ac40a950a660a380a0909db09ad097f0951092308f508c6089708680839080a07dc07ad077f0751072306f506c70699066a063b060c05de05af05800552052304f504c70499046b043d040f03e103b30385036f03590343032d0317030102eb02d502bf02a9024501e1017d011900ea00bb008c005d002f0000) else (0x5e426b79097de425b79094de42337804001e40ec07403401600717807c02000f207603a01a00b17807c02000f207603a01600717807c02000f207603401600717807c02000f20740340160071f207903a80e7e40f2077034f903b81d4073e40ee075034fb81fc0ee037f703f81dc0affc0ee05701bff03b819c0afee07903b80dfc81dc0ae037fe07903b80dff81e40ee057fe07903b819fc81dc0e6037fe07903b81ceea145ba845ee80f403c01d40e406402a00d2e80f403e01d40e406402a00d3d40fa07501afa81f40ea055fa0750328157d40f207501afa81e40ea055f207502a80d7c81d40ca035f20750328157d40fa07903afd03c81d406bf40f207502afd03a81cc0abe40ea07301adc42c3710abdc42ab710a7dc429b710a4dc428371097dc425b71094dc42337004001c40dc06c03401400617007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061020710378147c40e206f034c081c40de069e206f03681a6040fe071037f781bc09e02f,0xc670c510c3b0c250c0f0bf90b950b310acd0a690a0509d609a70979094b091c08ed08bf089108620834080607d807aa077c074e0738072206be065a062b05fc05ce059f05700542051404e604b70489045b042d03ff03e903d303bd03a70391037b0365034f03390323030d02a9024501e1017d011900ea00bb008c005e002f0000)) else (if page < 8 then (0x2040fa071020c081f40e20618103e81e40830207d03c8186040fa079038c081fc0c20418103f81c40830207f0388186040fe079020c081fc0f20718082040fe07d8103f81f40830207f03e81c6040fe07d03cdfc2f37f0b8dfc2af7f0a7dfc2837f09bdfc25f7f096dfc2537f08cdf81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f7f81fc0be03fff03f81bc07ffc0de05f01fff03b817c07ffc0ee06f01fff03b81bc0bffc0f606f01fdf42f37d0b8df42af7d0a0df425f7d096df42537c07e02000fa07a03a01b00b97c07e02000fa07a03a01b00797c07e02000fa07a03601700797c07e02000fa0740360170079fa07d03a8177e81d40da03dfa07b03680f7e81ec0ea05dfa07b03a81b7e81ec0e605bfe07d03d80eff81f40f605bfe07d03d81aff81f40f6073bc85c6f2161bc855ef2155bc853ef2149bc8506f2137,0xaea0abb0a8c0a5d0a2e09ff09d009a109720943091408e408b5088608570841082b081507ff07e907d307bd07a70791077b071706b3064f05eb05bc058d055f0531050304d504a70491047b0465044f04390423040d03a9034502e1027d024e022001f201c401960168013a010c00de00b0009a0084006e00580042002c00160000) else (if page < 9 then (0xe705b82bc14f6e0af053821f9c1520a7013d4829c10e027e7054829c10f6e0a9053809f9c16e0a9053db82a414e087af054829c04fce0af054829ebc1520a7043db82bc1520a7e505a829404b6a0a50428096b414a085012da82b414a085a9052821404bca0a90528216d41520a5012f282d41520a5b5054829410bca0ad0548296b41520a5042da82b41520a5d805c028013209604a0222e014009904b0250110018d8050026412c0940440063601700a004c8258128018d805c026412c0940440063601700a004c8258110018d805c02801320940440062e413209700cdc826412e0899904b82540333209704a82275c16e09700beb827c12e017b704f825c10fae09904b805edc13209700beb82dc132097d704c825c10f6e09904b821e7c13209700beb827c132097b704f826412f6a09504280575416a095042ea82d413a095b504e825410baa09904a8056d413209500aea82d41320959904a821402baa09904a8216d4132095042ce826412a0858082040e20618103881840830207903081060208103c81c6040f2071020c0410207d020c081f40c2041,0xcd40ca50c760c470c180be90bba0b8b0b5c0b2d0afe0acf0aa00a710a420a1309e409b509860957092808f908ca089b086c081607c0076a071406be0668061205e305b405850556052704f804c9049a046b043c040d03de03af03800351032202f302c4029502660237020801d901aa017b014c011c00ed00be008e005f002f0000) else (0x2e416a0a904ce082e416a099c105c82d4153720b704c80e7e41720b704cdc82dc152099c105c82dc133820b905b82a6e416e0b504ce082e416e0b5f605f02e016e0b205300dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f705b829c12fee0bf05b825fdc16e0b304bdb82cc14e097bf05b82cc12fe80bc05c02d41640a401a7a02f01700b50590250069e80b805a82c814809401a7a02f01700b50520250069ea0b50528257d417a0b504afa82f416a0a5bd05a829412bea0b50598256d41660a504ade82d4166095f305a82cc067e60b705a82ceec16e0b5059df02c015e0aa053023805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e01757829c11e02fef057829c11fde0bf057829fbc1620af017f782fc1620afb1057829c05fde0b1057829fb01780b005682a814808cbc05802b41540a404600b3b01600ad055029011802cec05e02c015a0aa04600b3a01700b00548298148088b805802a414c0a404400a3a01600a90530290110028e805c02a414c0a404400a3a01700b00548298110028e805c02c01520a404400a3a41620a9014dc82c4152029e90548294053d20a905380a6e41520a7014d882a414e029e905882a414f520a705280a6fc16e0af053db82bc14e027,0xf1a0eeb0ebc0e8d0e5e0e2f0e000dd10da20d730d440cee0c980c420bec0bbd0b8e0b5f0b300b010aab0a5509ff09a9097a094b091c08ed08be088f08600831080207d3077d072706d1067b064c061d05ee05bf05900561053204dc0486043003da0384032e02d80282022c01d601a701780149011a00eb00bc008d005e002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x1ae0c9063811f5c1920c7043f3835c1920c7cf064831c08f9e0c9063821f5c19e0c9063ea831410a045cd062821408baa0cd0628117941aa0cd062e4831410a045e5064831410baa0c90628117541920c5042e6832418a045cd064831410bca0cd06483170417c0bc05c02c014004080030417c0bc05c02800810006082f81700b00500102000c105e02e01600a00204041820b9050c041820bf050c041820bf05ce002fc1740b6057027807dfc0c005f82e816c09e01f7f030017e0ba057027807dfc0bf05d02d815c09e01f7f82fc15e03fff05f82dc07f7e0b705780fffc17e0b7057df82dc15e09fbf05d82dc15ffe0c105f80ff0417e0af01fff830417e0afc105f82bc13f820bf05b80fffc1820bf05be082fc16e09fc105f82dc15f820bf05d82de020fd06082f7f01800bd05d02d013803cfc06002f41740ac04e00f3f417a0ad01efe82f416a0adfd06082f413b820bd05680f7f41820bd056e082f416a03dfd06082f416b820bd05a82b7e417209901cdc82a4132039f905c82a4133820b904c80e7e41820b904ce082e4152039c105c82a4133f20b905a80e6e416a09901cfc82e416a099,0xd4d0d1e0cef0cc00c910c620c330c040bd50ba60b770b480b190aea0abb0a8c0a5d0a2e09d80981092a08d308a30873084307ed0797074106eb06bc068d065e062f060005d105a205730544051504e604b704880459042a03fa03a4034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3841b20c904cfc83841b20c9f906c8354133b20d50648267841b20d504cfc83641ae099d906b8324133c20d906b8267841b20d7064ec835c1aa099d906b8354193ec0de06c035c1a40c602b7b03781b00d706902580adec0de06c035c18c09602b7b835c18e097f706f835c12fbe0d7063825fdc1ae0d304beb834c18e097f406e03601aa0d20620153701b00d50690310128054f406c03541a40c404a0153d01b80d50690310128054f406e03601aa0c404a0153d41ba0d504aee835418a095d506982540abea0d50698257541a60c504afa83541a60c5dd06a834c12be60d706a834f6c1ae0d5069ff83bc1be0cfee06f034019e0ca063023b781a00cf065031811c04eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bbc1be0cf027f7833c18e04fef06f833c18f9e0cb063823f7c19e0cb063fe83b41ba0cdec06e034019a0ca0620233701a00cd065031011804cec06803341940c40460133b01b80d0066832811804cec06e034019a0c40460133b41ba0cd062f5833c19a0cbdb0678334197d00d8068032418c0c40446c03401920c60620220091d00d8068032418c0880247403601a00c90620220091d20c906281272418e0c5024f4832418e0c5cf063821c08fae0cf063811f5c19e0c7043e4831c10e047,0xf1a0eeb0ebc0e8d0e5e0e2f0e000dd10da20d730d440d150cbf0c690c130be40bb50b860b570b280ad20a7c0a2609d0097a094b091c08ed08be088f08600831080207d307a4074e06f806a2064c05f605c705980569053a050b04dc0486043003da0384032e02ff02d002a1024b01f5019f0149011a00eb00bc008d005e002f0000)) else (if page < 13 then (0xf107683ac0dbe20ed07582b7c41da0eb066fc03c01d20e607203200d1f00f007483981c80a80347803a41cc0e406402a00d1d20c905481a7e41d20a9034fc83a4192069f90748324153e20e906482a7e41e20e9054fc83c41d20c9e90728324153f20e907282a7e41d20e5064fc83c41d20e5e90738324153f20e907382a7e41d20e7064f883a41ce0a9f907883a41cf0007083781b80d80680283841bc0dc06c03401400608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a003070837c1ba0618083841be0dde106f83741b3be0cf04f817f7c1ae0cf02fef835c19e09fff06f835c19fbe0db06b833ffc1c20df02ff0837c19e05fff070837c19fc20df06b817ffc1c20df06bf0837c1ae0cf8083f41c20dde006e83681a80cc04e0173f01c00dd06d035013805cfc06e83681a80cc04e0173f41ba09d02efe837419a09dfd06e83540bbba0d50668177f41ba0d5066fe83841ba05de106e83340bbfa0e106e8337f41c20dd06af083741aa0cddd06d835419bf00e006c83581a80c802c7c03801b20d606a02600b1f00e006c835019009802c7c8364132059f906c8324133c20d904c8167e41c20d902cfc83841b2099,0xde80db90d8a0d5b0d050caf0c590c2a0bfb0bcc0b9d0b6e0b3f0b100ae10ab20a830a540a2509f609c709980969091208bc0865080e07b707880758072906fa06cb069c066d063e060f05e005b105820553052404f4049e044803f203c3039403650336030702d802a9027a024b021c01ed0197014100eb00bc008d005e002f0000) else (if page < 14 then (0x7c83d41ca0d5fd07c83d40ebfa0f907a82d7f41f20f506afe83e41ea0e5f5079835416bf20f507982d7e41ea0f306afe83e41ea0f3f107703b01d00d005801c2000f107703a01a00b00384001e20ec07403401600708083c4162071f107482c40e3e20e906881c6020f107481c7c41da0b1038c041e20ed038c041e20ed058f883b41d2071f107683a41630107883b41d3e20ef05881c7c41de0e9038f883bc1d20b18083c41de0e98083c41de0edf107783b41d3fc0f007783a81cc0ae0377803bc1d40e606702b80ddde0cf05781bffc1de0af037ff83bc19e06fff077833c15fde0e706782bffc1de0e7067f783ac19e0afff07783ac15fe20ef05781bfc41de0cf037f883bc19e0afff07883bc0dffe0f107782bffc1e20ef067f883bc1ce0aff1077839c19ffe0f1077839fc41de0eb037f883bc1d60aff107783ac19ff80f007683a81c80ac03676833415a06dfd07683340dbfa0ed06682b7f41da0e5056fe83b41ca0cdf107683340dbe20ed06682b7f41e20ed056fe83c41da0cdf1076839419bda0eb06682b7f41da0eb056fe83b41d60cd,0xcb30c840c550c260bf70bc80b990b6a0b3b0b0c0ab60a5f0a0809d809a9097a094a091b08eb08bb088c085d082d07fe07cf07a007700740071106bb06650636060705d805a9057a054b051c04ed04be048f04600431040203d303a403750346031702e802b902630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x10107f83c41830107f83c41c30107f83e41830107f83e41c30107f83e41e30107f83f41830107f83f41c30107f83f41e30107f83f41f30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83dc1be0bfff07b83bc17ffe0fb07b837e020ff06f82fe000fd07d03d01d80dc03e4001fa0fa07a03b017807c8003f41f40f406e02f00f9fa0fa07a03b01b80bc03e7e83d41ba0bdfd07a83b40fb0107e83b40fb0107e83b41bb0107e83d41bb0107e83d41dbfa0fb05e81f7f41f60ed06efe83ec1ea0ddfd07d83d41dbf80fb07903a81b40ba03d4001f20f607a03a01b00b88003e41ec0f407403600f10007c83d81e80d805c01e3e41ec0f407403601700788003e41ec0e806c02e00f10007c83d01d00d805c01e3e41d20d903cfc83dc1d2079f707382dc0effe0f705b81dffc1ee0d705bfb83cc1ae0b7f907b82dc0eff20f706b81dfe41ee0d705bfc83dc1ce0b7f907b839c1affe0f907b81dffc1f20f705bff83e41ee0d7ff07c83dc1cff20f707982dfe41ee0f306bfe03d41e40e406a02d00e9ea0d505a81d7f41ea0b503afe83d41aa0b5f907a82d40ebf20f506a81d7e41ea0d505afc83d41ca0b5,0xe710e410e110de10db10d810d510d210cf10cc10c6a0c130bbc0b650b0f0ae00ab10a820a5209fb09a4094d08f708c8089908690839080907d907aa077b074c071d06c70670061905c2056c051504be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f0149011a00eb00bc008d005e002f0000)))) else (if page < 18 then (if page < 16 then (0xc105982bc082033017fd83c415a07b03880b7c41c20ad038818405be20df05681c40be02df106e82b40e205d016f8833c15a07102780b7c419a0ad038813405be20c105681c408202df105782b40e202f016fc83c415207903880a7c41c20a90388184053f20c905481e4092029f106482a40e2049014f0832415206102480a7b41820a90368104053920c10548124082029c706082a408e041014e082dc15204101b80a72415e0a902480bc053c20c90528184092025f106082940e2041012ff838413207f0308067e41c209903c8184033e20e104c81c40c2019f906982640f205300cf0834c1320610298067fc19e09903f813c033e20cf04c81c409e019e106782640c204f00cfc83241320790248067d419209903a8124033e20c904c81c4092019e106482640c204900cfc831c13207902380678418e099030811c033c20c504c818408a019c9060826409204100cf082dc13206101b80678416609903080cc0339e0af04c813c05e019ed05482640da02900cf082a413206101480672415209902480a4033820a904c8104052019ab054826405602900ce0829c13204101380672415209702480a402f5209704a80a402e0158083c41820818083c41c20818083c41c20c18083e41c20818083e41c20c18083e41e20c18083e41e20e18083f41820818083f41c20818083f41c20c18083f41e20c18083f41e20e18083f41f20c18083f41f20e18083fc1c20818083fc1c20c1,0x10b01067101e0fd50f8c0f430efa0eb10e680e1f0dd60d8d0d440cfb0cb20c690c200bd70b8e0b450afc0ab30a6a0a2109d8098f094608fd08b4086b082207d90790074706fe06b5066c062305da0591054804ff04b6046d042403db03920349030002d002a002700240021001e001b001800150012000f000c00090006000300000) else (if page < 17 then (0x6b01580279c04e009db00d80276809301a5a00d0027580930165600b0027fc08b03f7e022c0f9f008b03c7c01e0017e008b03870022c0c1c0060005eb022c0ada808b02a67022c09d9c04e005e6022c0999008b02445810f00116040b604580dad806c00bb404580d2d006800bae04580bab805c00bac04580b2b005800ba804580a28c117160239804580624c11716013ff07e83c40fe07d038fd83c41c207b0388187e41e20e103c81c40c3fe0f106781fc0e204ffb078833c0f6071027ff838419e07f030813fe41c20cf03c818409fee0e106781dc0c204ff1070833c0e2061027f0835c19e06102b813fc419e0cd038813c09bd20cf06681a409e04dfb07883240f6071024fc83c41920790388127e41da0c903c81b4093f20e106481e40c2049f107083240e2061024fc837419207902e8127841ae0c9030815c093e20cf06481c409e049e106783040c204f020fc83c417e07903880ffc419e0bf038813c07fe20cf05781c409e02fe106782bc0c204f017ee833c15e05d02780bf3c1820af027810405fc20b3057818406602f,0xc830c610c3f0c1d0bfb0bd90bb70b950b730b510b2f0b0d0aeb0ac90aa70a850a630a410a1f09fd09db09c609a409820960093e091c08fa08d808b608940872085d08480826081107fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x21c00f0a005e005e046efc48611bf45e7b4c593fe07001f80c1f80e003e0183801ac06002b7003500c0054e0067018009dc00cc0300133801900600247c01e0087c0060021e70138087c00b603000db3816c04e01b5b010c06dc00b403000d2d816803601a7002b80c002ece057013805d6c0ae01b00bad015c0340177f02b00fc02cfc05601f0059f00ac03c00b3c01580700167002b00c002cd60560158059a80ac02a00b33815804e0166602b009802cc80560120059580430166002b008002cb605600d8059680ac01a00b2b815802e0167f02a00fc028e00540180051800a802000a2d81500360145602a0058028f805181e3e00f0023e00518183800c0023ce027008ed806c023b405180d2b805c023ac05180b2b0058023fc04c01f0031a809802a0062b013002c00c540260050018f804981e3e00f0013e00498183800c0013,0xa1a0a0509f009e009c809b0099809800951092208f308c4089508660837081507f307d107a207730751072206f306c4069506660637060805d905aa057b054c051d04ee04bf04900461043f041003e103b203830354032502f602c70298027602540232021001ee01cc01aa018801660144011500e600b700880066004400220000))) else (if page < 19 then (0x20808403f7403a00dba01d00af402a00d9f00fce8076d80eed807fb00fdb00ef601da6013b804ea013d1028d880c684043440634404388086880271004c2009a200dc401b0803740134401f8803e1007f8027c01b1e00f9e02f007cf007801ef007801fe00f003c68036680b401b6807401b6803400bd00680165802eb005c90148026480640134806401324012007a4012007c802400f1c04e0078e017003ce017003c7007801e7007801ee00f003c7004801e7004801ee009003c501280162805400b2805400b1401a0059401a005,0x67a06590638061705f805e305ce05ba05a60593057f056c055805460534051f050a04f504e104cd04ba04a604930480046c0459044604350421040e03fb03ea03d903c403a3038203620343032e030d02ed02cd02ae029a0287026602450225020401e401c501a40183016301420122010300e200c200a300820061004100200000) else (if page < 20 then (0x12e089043e2829410b8a095042d2825410b8a08d042d2823410b2a08d042ca822410b4608793043c5821e8c10b260858b042c382179814c067ec0ee073f6075039f703a81cf5812c057ec0d604bea065012f503281176819404bd40da065ea069032f981cf9c0cfec0b604bbe05b025dd02d812ef81740b7c40c2051e2051024e102881278814409b840a204da204d024f1028813f0814409f4409e049a204f026c5021fe03b015fa03b015fa03b019fe03d01df102080c7880c405304062029e2031016e202d014f101880be080c405f880bc053880bc05b5808f08104043840420198202100ce101080760808403b080740338404201f,0x7b90797077507530731070f06ed06cb06a90694067f066a06550640062b061605f505d405b3059205710550052f050e04ed04cc04ab049604810460043f041e03fd03dc03bb039a037903580337031602f502d402b3029f027f025f023f021f01fe01dd01bc019b017b015a0139011900f900e600c500a400830062004100210000) else (0x3c41820b1f105882a7041620a9f105882b7041620adb105682a7c41620afc105882bec415e0a9b105782b7841820a1e1050826704142099c105082770414209fbf04f823f7c13e097df050827f7413a095da05d02781380920456d82ef6c1177608bdb04fdd827e7c117b609dbb04ece822e7c13ba00b00500238118088d1058e88286c4143a2089b1044d0823634113a208fa1047e782bc11f9e09f047d7827c11f9e08f043e6823410b5a08d042ce823410b1600bcb045d5822e3c1171a08bc904c8226a4132089a9044821664112085a9044821e64112087c7053821f1c12e087a704b821e9c11e087c7044821e9c112087,0x796077407520730070e06ec06ca06a8068606640642062005fe05dc05ba0598057605540532051004c704b2049d04880473045e04490434041f040a03f503ac03970382036d03580343032e0319030402ef02cd02ab0289026702450223020101ec01d701c201ad0198017601540132011000ee00cc00aa00880066004400220000)))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then (0xff05c02dc1640a604b00dad810c08401b5c01e007903881b80d005002080c3f41e20ee07403401600709602b00d803c01a80c005a0290066c02dc14009904a0220031ec0de06e83601ae0d504b02540adb00d705b82a414009900c6c02dc1520a004c8258031b00d505b82d414009904b0063601aa0b805a828013209600c7203501980c804201100480140060025c01e008003f81c40d004f0185c01e008003e81c40d004d0187e82c015a0aa05202300592807c83c41d203801800a404c008bc03e010007d03c81a00b0035014d801c008003c81840bc05000cf9834c167f60f3069fb83cc167ea0f3059fd83d41e7ee0f5079f783ac197f60ef075f683ac197f60ed075f783b41d7ce0c7053fb839c14fee0e7063f7839c14fde0e7063f4839c14fd20e7063fb83a41cfde0e9073f2831414bea0e5062f6839414bda0e5062fa83b41cbd20e5052f4839418bea0e9072f683a41cbe60ebf3073f5839fac1cbce0e5fb06d832fc41c20d1f10688327841a20c9e106883374419a0c9f1068833f841a20cfd106783274419e0cdbb05982afec17e0bb,0xcb00c5a0c2b0bba0b640af30a9d0a2d09d70981091e08bb083f07db0777072106b0063f05db05b90597057505530531050f04ed04cb04a9048704650443042103ff03dd03bb0399037703550333031102ef02cd02ab0289026702450223020101ec01d701c201ad0198017601540132011000ee00cc00aa00880066004400220000) else (0xd505c02801320960440063e41920b8050026412c094a703380e205e028013c08c02ff805402000f2076034016007003001480980112f05b01d807c03801b809802df00a804001e40e806802c00e006002901300226e0f804001e40ec06802c00e23009802c015c0700370100064011f20e806a83341920880244001fe0f9074035c1920b803c4001fe0e106c034019e0a00305c415006801c00c00520260044001fe0e1068033c1920a004c8182000e106f03401920a004c8182f80fc04001f40f206c03081540797c07e02000fa07903601700aa03cf406e03601ae0d5063831012e054fd06e81840bbae0c905b82a414009900c5c01e008003881b80d0050020d801c008003e81840b004d0105801c008003081780b80589602b00d803501800b405400c9602b00ea06c01a80c005a0150064001f20f606c03541820b503c4001f20c105f02c01320408003fc1f20e806b82e01320789481400600200070030011b40c105f82dc1380920456b0218108056f005702000e206e03400f805e026004d7021810802ece043021009dc00860420182000fd07d03d01e00ea07202f015807cf807803a41c80c806381a3c41ca0b805a82a4110028ff06c035c1a40c604b015a000f907403541920b805a81e3f419a0bc05802b414802cb882b00d803c01800b404800cf806a02000f207603a01a00b805802a8110029a80b404e0254108014d404302100a9fa0f107083601aa0a00307f83d81700b7057829812c036e006a02000e806102e01600aa0500220080029800860420102b010c0840164cc0e406a0330190084022f807002000fe07903401840b005702800e0041d00b805a82b41520880145d40e406a0330190084022d00580280116088fd07083041700b50580103e01c008003c81d80d006102f01600a00380107c038010007903b01a00c205c02c00e0013d00d806a83341920880246c035c1aa0cd064822010e0488003f41f20e806c02e016a078f105c02a414c08803480a3e41c20b804c8258110018f907882e01520a604400a3e41c20b7054826412c018,0x17bc1766171016ac161515b1151a14b6144513ef138b132712c3125211ee117d110c109c106d10170fb30f4f0ef80e940e230dbf0d680d040cad0c570c280bab0b7c0b4d0b1e0aa00a4a09f4099e093a08e4088007e907a00771071b06b8062105f205c3056c04d5047f042803ec039602ff0275021f01bc0158010200ac00560000)) else (if page < 24 then (0x2800c004001fc08203c0178082000c105f02e01600a002080f6800c004001040700350168083901680a80528288108035014ff83c41820b704c8102000f907403601700b7053825c0f1ec0c105b82bc15209601b4581ae0b702b00d803c017009001a500a803881240700290127f83e41d00e106c02e016e078e805c02dc15e0a904400a2500a803400e006a02d0148022fc0fe070837c19e08003f81d80dc03e8003fc1e20e806802bc0e1d80dc066832818804cb803c010007103601a00a0041f907883601a00c906303101337007801f40e2068030814005bfc0d604001fc0ec06e02f01600ae04601f005a800c003e810407c03801800835816c07602f01600ae04601f00e006e02600b4b815c07f03880dc05e0260077f83c41d00e105802bc0e17807c01f40f20760340160071dc0de067832818c04ea0030010007d02080e005a020be03f01f20f506a82000fa06c02e00f2000f1076033c1600af0384a015006801c00dc05e0290047e030010007d03a01b00b804101e00e0060020da06082fc15e09c049022a000e106f03701b0060f907883b01c20a903850018008003f810407803801bf883841bc0d80608182f00f804001fc0f206802b8124071a00c1057827c118088cf06682c014009d0470222900c803401600aa04d0248023f01c00dd06d035013807d02acb821c032017c9462105d00eb401920c606202200f2071034ff83f41f20e806b83540f17807c02000f206802c015406a029e004b821c0fe07903b8182e00f004001c40d606802800c28007f038810407c03c01c0082e00f003f81c40d806802800c2000fd06082e01600ad0500102d010807402200f007002400a0030013f81f40f6066032010804401e00e0048015c80d4066032016808403a01100780380120057e03b41ce0cc05601f7a01ce0c105a82c01520870147f83c41dc0e807082c00e12c05601b007802d0150092800c0040010407c03c01c6d030417a0b504f0248115fe0f107083601ae0a00307403601ae0cf0648220091c80b4056029410c084da06082e81420920457f83f41f20f607403601aa078,0x181a17b6175216ee168b164215d1157b150a14b3145013fa1396131812c11278121411b1114d10b610520fbb0f570f010e9d0e540df00d720d1b0cb70c200bca0b800b370ad30a8a0a1909d0097a091608b30884085207ef0799072806d2066e060a05a6054204c6043d03a7035e02fb02a5024e01f701a1014b00f500ac00630000) else (if page < 25 then (0x5922b482480255a01140840050012b4022810c00a00370307503981c806a033019326188c16c036ba05a5051027804401ebd05bf051008af316f4144022ba05a7051008ade169c13c01eb7859304e0072d315f413801cb2457d04c006326188c17403ac205e705600b2fd174415802cbf05cf05600b3771b141b405ad8e0da02d6c634e833809da7c19c04ee046ed07001837783800c1bb8d8fbb0d8bb18d3fb10d3ba78cefa70ceb930c4b928c47888bf7880bf37e0ba3690afb3a89873089372688bf0d081b0c88170287c7f10eef901b4f6b07c01e2b402181080060024eb0800202c00e003f81e40c20570280082e00f003f81c40d005002080be000ff070837019e0a003053019807d03601540a004d024803292050018008001c00c0045040a00300100038018008ff07b02e016e0a604b00fc06df407c03d81c80d405a01d00780380120055f01f808003e81d00c204d01e00b6580ac03600f005e02d0120032000ff07883b019e0b003853c0a00300100038018008d806b835416e0b504c82200314006002000fe04101c00bc04145021008802400a0030013c41920b805482980512e05701fc09e041017809801d2c05601b009a04101a80c005a024,0xe030dd10d920d530cfa0cc80c7c0c4a0c180be60bb40b820b500b1e0aec0aba0a880a560a2409ff09cd09a80976095109390921090908f108d908c108a9089108790861084908310819080107e907d107b907a1078a0773074e070f06ea0686062205cb055a050304ac044903bf034e02ea0293023c01d90175011e00d500710000) else (0x1888b7a0a20116c035c19e0c90620220091fa0c105f02e01600a00204001820bc05b82c0140040d7064830416e09904400630416a0ad0548298110028bc03e010007f03c81a00b003700cdc40a003d01800b404a02000700225c0ae04302100e204f01f009af00f804001e40d005802a810406bfe0fd07c83d81d00b805a81e2000fd07c83a01aa0b804c81e2800c004001040780370180082980fd07083740d805002681100191804c01600aa04101a80800320088003fc1fa0f906c02e016e0b503c4001fe0c105e02e016e0b00504b8210030017fc04302100f9fc08604201fa9c108028013d4829c1080279904b821002fe20e9034cc82240915903901a80cc064021008a8e07203501980c80420114940e406a03301900840228c02d013007402c00f007002400d0050012be05a01d00780380120055640b403a00f007002400a8e027010805c02200f004801e00a00300122e04201100480140060024b413805c01e008003a0140065e413805c01e008003a01400643014008c030013008002c00e006002000f7102800c004000e0060022c2050018008001c00c0045e40a00300100038018008ab821808c02600b0038010007b8821808c02600b0038010007a4821808c02600b003801000796821808c02600b003801000797821808c02600b003801000794821808c02600b0038010007b0821808c02600b0038010007a7821808c02600b00380100079b821808c02600b0038010007a6821808c02600b00380100078c821808c02600b0038010007bf821808c02600b0038010007be821808c02600b0038010007a0821808c02600b0038010007bc821008802400a00300100058183e3065012bba1c882e00711788660dc06c01700b117886a0d802c45c21983600b1b40cf41540a6015009a4d11741bc05ecf06260a001062408e046022001c00c00457c049022802400a,0x1581154f14f914a3144c13f613a0132f12be125a11e91186112210be104d0fdc0f6b0f070ed80ea90e7a0e4b0e1c0ded0dcb0da90d520cfb0ca40c1a0bc30b6c0ae20a8b0a2709c3093908e2088b083407d0076c070806a4064005dc0578051404b0044c03e80384032002bc0258022601f501a90177014500fa00c80097003f0000)))) else (if page < 28 then (if page < 27 then (0x7e83d01760b805b82d4148034a603300e205c028013408802d9602b00fa06c01800b404801d9402b414a08503400e00600290045e413c05e01f00bc03e01900b59204902281080120050012fc0fe04001fc0fa07603700ec05fa00c905802b414008e042d702a00fe06e03400e006e03001780a401c008bf03f81be08003f81d809e037017d3819c07f02f014009e046017f602f01600ad04580b2fc0fe07782000fe07602f00dc05f7007801fc0f2071034013c0612e05701fc06002f015009801d5406a01e40e805c02a811006a019a703380fe050027812808c00eec06082d41600ad0520230059dc0e106b833c19208e0275c01e008003e81c40d0050016e082e406c03400c7a03a41780b805a82a414e09401a53819c07f037015c0a004f02300bff81f00e606f03601ae0c605b02580ec056b50528218108029012de01f008003c81d80d005801aee02f014009d04a0232f00f803f81f40f206802b81563009802c015c06e03500c8052c90248114086009002800d7107301d80dc068033815c04c007ce05f829c11e08a0435e01f008003f81e40e806801b80d7841bc0d806802800fa06002e8156f00f804001e40d005501a8066fd15f414409e04e008803c01cbc03e010007f03c81a00ae02900cd501a807d03a016c0b005702a8053d81ea0de06e83601ae0d504b015af00f804001fc0f2074034015c0ab4c06e83300fa06c028013408802dde06b82f816e0a004f823af80fc06e82000fa07403881340797c07e02000fe07d03601980c805502100f004401e00e00480157c07e02000fe07d036016c0aa03cab03580fe05802b814808c016fd070830416e0b00568103601820b5050026411008500c4a015006801c00dc060029003ef02f814009f04b023af00f804001f40f206802a80e0033fc0f007783a81cc0ce03f81c6500a803400c005a0290130016e208602300bc052016003eb83241700a004c822010e018cf065830417e0af056027012408d04502135c1920af054826410f7007802000fe071034014005f1804c016007001900b0052f00f804001fc0f206802b80e00336f0afa09e04e0078039fa0f406d83601ae0d50620153b81820b705802bc15208e0177f03801be0da06b02780fe057,0x198b192818c4186017ef178b173216c1166b15d4156314ff14b6144513e1137d130c12a8124511ef118b114f10df106e0fe40f9b0f370eee0e8a0e260dcd0d5c0d130ca20c320bce0b680af70a860a1609a5093408de086d07a1073006cc0676061305af056604f50492042e03d7037402ea02a1023d01e60175012900c600630000) else (0xbf03f810007f03b01b80b603e8003fc1e20e806802c00de04f017dc01e007d03881b80d0021f907083601a00c1054828012408a0300103fc1c20d806783041400608003fc1820b705482800817807c01fc0fa079034016006a029fc07083741b40d406602700fb0007c83841bc0d005002640c17007801fc0f207102780c0053c20cf058026411c08c0447403041700a90520220051e20c905c02a41480880147c83c41b00c906202200914806401a00b0057028012400ffc0fc07d836817407abf05f01fc0fc04001fc0fa07303701b007c03cb801fc0fa07103701a00a0030016f7036c1a00cf063023809d2805401a006a03001480980117c07e02000fe07d03981b00780359402a00d003701a80bc052008ad008a02480280130007c83841b80d004c8182e00f004001fc0e206c02780c3401600a7050023010fdc0de06b834019e08702756804500640140098003c41dc0ec07401c38419e0b004f8230111e00ac04001f40e2068028010405a0240067482a40e2069ff07883a019e0c10384d816c07602b80f8070037017801efc0fe04001fc0fa06e02b80ec05f7e07f02000fe07a037015c07d2e05701b807c03001780a400f5a02580cd056023411406c01e00c005a0290054a410c05702300bc052019003df81fc07f03e81d80dc05e01f7e83e41820b805682800818e0ae054029c14408601780a7e41c20c105b82bc0810006082dc16a0ad0500102000f9074036017007f03b815e980e106e83301920c504302100e2050016fa02f01700b5059029410a0348003e41e80d805c01fc0ee057ad008a0050018009780b405802b41540a8051025411803501600a7e81dc0ec07583281552c05601c409a03c01800b4049ee0e806f83601ae0d006482200912805401a006e02f0148066000c105c02dc15e0a00204001c20d806b833c140060c9459305d0288138022fd06e02d414009d042d3819c06e02f014009e027003df81fc08003f81c40bc05701b80be000fd06082f816e0b50500102f80fc04001fc0fa06c02e00ec05b2e05701b806002f016809804a00e006ca015006801a80b4052019,0x183017cc175b1704167a162415cd155c14f91495143113db1385132f12d91275122c1194112310cd10690ff80f940f550efe0e9a0e510dfb0dbc0d720d290c9f0c700c270bb60b450ae10a7d09e3097f091b08c50862081907c2075e06d30670060c05cd053604ed0489041903c2036b031402c8027f021b01aa014600d500570000)) else (if page < 29 then (0x7f83c416e0b0057829811c02edb06b833c19a0c6047013b2615f41740a204f027007402200f0072580ac03e81c406002d0120077141680ac0528288049d00d8068032418c088022ec7326164c1b40ba0510270045d00b705802a41480880146b833c16e0a9044021f381920c5043015009d9a0c906282180a97807c02000fe0790338160070029d706782dc14c08e044021fb01780b505802b410a02ca403200f207102c01400920460047b03781ae0d506302580ade20cf05f02bc14c02eee068033c18c08e03f81840bf2807883a419203801800a404c008f807001fc0f2071030815c0700290105922be83601700a004b0220031e20d8064831015208802470307801c310148094046022010b4807c83a4152058028012408c008d605b029c13c097049015c06f9c0ae03701780a004f02300f806002f0136b03200ec06803081600ae04f02480580112803c812406e02f0148092b404dc19008402b80bc04c0160050020009fe0f9078835c1920b803c5801c008003081600ae04f01070832417009904b02501111802b815407002000c8058028008ff07883841b00cf0500182000fd07c83a01b00b505481e2f00f803f81e40ec07102c00e00530007883ac1a00b003c81a405341038813c06002f01000300114006001e40c204101f00e0061fe0fd07d82781380920454001f20f107283401600ad0387b03041700b7057825810e0368003c41d60d005802bc15a070e806b83401920c40440123e41c20c105e02e0160040bc01fc0fa07903b01a00b003801ac60130079030815406a0190047e83c41d00e105802b40e16e0b505682a414c0880146202b41520940440216000f907983a01b00d706a81e2d810c07f03c811808203801b809802c00e004001e6c0b603f81e408203801b809802d71043013c0920370148058010007b8821809e049013005801c008003c001fa0f9068830416a0408003fc1f20e806b8304132078e006402000d006102c015c0a004f02480800118807503901a80cc05d02601140840220024a016e0af05381a00700300148022000ff07c83b81c20d705f01fad810c07602300f8070037013005801c008003c001820be05a82c0140040,0x190318a0184a17ca1766171d16c71661160b15c21579153d14cc1476142013af1359131012ad123c11bf1159110310de109510240fc10f370ead0e560dc90d730d0f0cb90c480bf20b8e0b1d0ab90a5509f1099b093708d40870081a07c4075306ef0699064305fa059604f204810410039f034802e4024d01c3015200ee00570000) else (if page < 30 then (0x2a00a004d01c00d406002d014809804000e0046702180dc05e028013c08c02600b002000f0007e83c41d00cd05801c2c00e004001fc0c20580278082000f907403601ae0c105b81e3841ba07d02efc02a00fa07903b01a00b003701780a4011bb8d8a0da00eef035c17c0af050027c133f20f106082f8132040f907883041780990204a015007903400dc05e0290044a00d003801780a4048007be03f010007f03e81d00e606c01e6b033810c084024811ef20a803400e00600290120022f00f804001e40ec07402c00a6e00f003f81c40d806102800c005fd00d70678324132048e1068821810804ef106782bc1540a604700bafc0fe04001fc0fa07302f00f806f7009403c015008003881a00a003801800b405200d0045c01e008003881a00a0030016809401bfa0b0055029011808604200b2000e106f035c1a00990306783241820af0500230111c20d904c8218108056ec06e033c19a0c40460132000f907b03a01ba0d806a83140f1fc0f804001fc0f207603701a00bc05801f00e2c010007083781b00d005002000c205e02c0140041f20e903881a65c0ae04302100dc04f01f00dc0600298003a018208604201fc0de02fec05802a8118086042010407a02ced0568218108071036d801c008003f81840b804f0106e82d012a08402a8053901a80cc06402100cc0140060024001e20e806782c015e070e805c02c015e0a9051022006802c0144600b005501b80d4062019003d702b0150031ae05600c4053c00c804001a00c205502681240633405a01f40f203c01c00d4048019002fe035010007d03a01b00b805802a8110078014fc07c03c01c20dc06c03401800a00400183801a808003a01840b0055028013408802000a7f83f41ec0ee06f02f80fdf20d705c028013208801b805c00f0007c83d81e80d805481e2000f907a03cc1ae0b804c81e3e41600a90530290110028fd05d82c015e0ad0520230059e007902080e40633605b01d80ae03e01c00dc04c007f607983781ae0d506483180ad4907002000c205c02c01400413605b01d807c03d01c00dc06a01600aff82c015e0aa053023805d40060020008203b01c00dc06b928b4a0a204e80e804401e,0x18fa186317d91782171e16ba168b160115cf1579153014e71483142c13bb1372130e12aa123911f011b4115e10ed103b0fbd0f5a0f030ead0e640e0e0d9d0d060c610c320bb40b500ae00a970a3309ea097b092408a70843081407e5077506f7066005d6053f04e90479042203be0368030502c9025801f50191011300bd00590000) else (0x1c20d505a82a4132018e106b82dc15209900c520190058028013c092044003fc030010007f03e81e40e805802080f806e035a0030010007902080f806e0300105e01f007f03c81d00b004101bdc41c807403601a00ca04401a80a7f417e0b805802bc15a0a9052023011002c01470832417009904b0062000c105c02c014007d01e80b7041780b805b82bc1400408003041780b805b82bc1412e05701fc0f607701800bc04c00e9b02d80f205701f00e006e02600cc001fe0c105c02bc1400408003841aa0cd04c81830417a07d01efc03a41cc0e406402a2c00e003c81840b80580280106de15f41b601e00e5ce2d2f883601920c60548220091648afa0e106a82e01320960440063b51c0e900c8034016009e049003fe83601aa0d206202500a98c07203501980c8056027011c0840220034d816c07f03b00ec07003701a805bfc1e60e106c035c1a409602b5c40a004d01680a404000e0047e83e41ec0f106c0354170078f907883b81d80d005801c2e00fd07683341000710340140061f00c804001e40ec06802c0124088038010fc83c41c20d506682800c14e06701fc0c2050027811805f7807c02000fe07903981600700358b035c16e05f02b00d802e0120037a03701ae0d506202500a94e06701fc0dc057027812401df80f004001f40f407103601a00b805001e00c2800c004001f408203e01c00b6800c004001f408203e01b80d7f41f20e106f03601aa060f907083781b00d00608183b01b80d0065023010c0840265581ac07602f015c0aa04600b5c413807d02a80f004001d00a0033f81e008003f81d80e206802f0140082030017c6013209502c00e004001900b00229c0ce03701780ae04f024803a000f9074036016a0a904302100f8078f906c03401920c60548123b01780ad0550290059fe0f907b03c41b00c905c01e35810c084024811c00fac086042013c08e007f907883a40b0050024811807003001480980117807c01fc0f206802a80d40339c08603701780ae0500278098032008003e702180dc05e02b814009e02600b002000f29043015c09e04601300640100079401a007003501680a404c0089402a007003501680a404c008,0x18dd1894184b17e7175016df167b160a1573152a14c61470141913a8133712e012961267121e11ba117b1163110d109a1082102b0fd50f4b0eda0e770e130db00d5a0ce90c5f0c090ba50b340ac30a6d0a090972090e08aa085407fe079b073706c6062f05be055a04dc0486043d03da0391034802b1024d01c3013900c800640000))))) else (if page < 36 then (if page < 33 then (if page < 32 then (0x6ee2c98288084022e606b033818e086042015f2414409204502273b19340859d0c96042e805c02c01520a6052028812408aa90510248114089f207503981c80a2a2049022810c084e606b033818e0860237303381900c7043011b981ac0c8063821808d2805401a007002f014801f5c19e0c105b827c11c01ea4035c18e08703401600a00490044d816c0a703f81d8070037017805ba01c00d5068033c14408703001235c1aa0c105c02d4144099049022810fae0d506082e016a099044021f0416e0b0054822c05dd00d5068032413208804281235c1aa0c105c02dc16a0a204c82481157e07f02000fe07d035817807c02fb260ac051027005802200f007311836817407f03e81ec0857807c02000fa0790328160070029d006082c0144099049023811808ae805c02d41600a9051022810a0289702b80fe06e01d80bc05a026bc03e010007f03e81e40e605801c6a833414809404402163005801c00800320130045bc2be830414201e00e7883b81d00d005801f40da02d8003c41d00d005801fc0de02fbf03f80fe07d03c819c0bc03e017c041ec0da06082e016e0b5050825812408a01b7603541a00cd0650230099dc0d7068033c19408e02757c045eb83041700b705902bc1520368083c41da0d0067833418c08e046813a580ac03e80ec06002f01680900196102800c004000b0046ee2be82880fe07d03d810804401e00e4c8224051a00b00500264116028d005802a4140099045fc038016c06001c8066800c002080f80700350168083f41f20c105a82c0140040fd07083041700ad0205c010007103701b00d0021b803c010007103701b00d10007c83a01c20d705c02dc0f17807c02000fe07903a016006e0198003e41e20e106f83601ae0a904c81e00317e07f02000fe06e02f015c082037b803c0100071037014009a030016c001fe0f107603a019e0b0fd07a02e016a0a404e82640697807c02000fe07903981a00b00559402a00d004101b80a400ffe0f1070835c132060,0x16cf1690163a15fe15d915b41544150814cc1490144713fe13b5135e13081297122611b6113910d6108d102a0fad0f3c0ed60e7d0e0c0d9c0d2c0cc80c570c0e0bb70b6b0b080aa40a33099b094508ef08d7087407f60785073b06bb06990650060705be055a050404bb0464040d03a9033802ad023c01cb0174011100a000490000) else (0x1ec0ee06f036c1ae0cf04b0138092047003ea832416e0a004c82140310007f83f41ec0e6072037815e0a203f6b835414009904b0214031ae0d5050027c13208500c7b83d41da0ea073028bf41b60cf06682300da04cae05601c4063fa0ec06d833c19a08c0266701c80d406603201380840060027802140e0006fd06a82f014009d042d9305d02d814409e04e00db5c1700a004c8250110018a8028013407003501680a404c0200070023f41d80d5068033410a04cb005301c00cc03c81c40c205c02d81600a004d016ea02140a8006fd078830416a0990205b02180f205702300f80700370130038010007f807803a41c80c70340127e01c00d406402e014009904a02200b0018e106482c013208b0447f82fc10c08402080ffb00f807203681a80cc06402600b000b71042013409202400a002000bb00d505a82a41320960440063a01aa0b7054826410e02800c5200d00580280124086008bc81400600200058023f419a0c105e02b414802cd505b82a41400990438062e00f004001c40d005002780bfc015808003881b00d005001e00b404800c9602b00e204d01e00d405a029ed40a2049022810804201100480140048003fc1820b70580264081890ad20da05d02b014409e04901080580220094b815c071027810406e02f014f703401940c6047021810804eb003c419a08003881840b80580280134041f00e005402000f207403401840b805801c00a4048008d3c64d02162506d02e8085ac0b605601e40ee02cd606702b00920470167602c015a0a404580b2c00ff06f835c10006102c01400416007e837419a07903081600a0041b003f41ba0d504001840b00500268083381800ac040012408203801b80bc0580200060023fc1bc0d706482dc13208702b6002a010006802080e006a02d01480800112907002000c205e02c0140041fa0f207883b41cc0a2e406a032018a0860427f83f41f60f907883a4145f20f707783a81c80b70517f83c81e20ef072028be41e40f107503a4145fe0f907b83a81c80a2ddc62302d0108075fe0fd07d83981c80a2ddc5930510270084022,0x17f9176f1719169b164515ef15a61550152114cb145b142c13e3138a133412aa125411af1180113710a0104a0fc00f770f2e0eb10e4d0dea0d870d300ce60c900c3a0bd60b4c0ae80a680a110977091308b008250774074f071d06d4068b064205d1056004e2043e03db035102ed02a4025b020501af0166011d00d40095004c0000)) else (if page < 34 then (0x35016809c04a821006bfa0f107403841600ac050025411c08a04402100e1c0c0e406a03301938183900e406a0330193c015808003881b80d805001a80c005a02a0065c02c01520a604400d404a0059401a00700300148098048005ff06f034019e0ca057823809dec0f306f035c1aa09904b015b3c1920b70548264110087e805b82c0152099044021c0510007f83f41ec0e406f02f814e0a203f7802a01080790348013a0192099042015009804800274035419a0c904c8123a01c80d006603181100840240013a01ae0d0064826410e048c80420120009fa0f803f01e40b004901a8063a01cc0b005702a414808804280a000ffa0ec06a833419208c02653019806c02e014009a049002f002000fa06102c014009a04101680380110007f83f41e20eb07401c3b81760b0057829811c02efd07603041600ad0520214059c20d706082dc13208800c52415006801c00dc060029003ff83f41c20d806803041600a004902280c0040a403b01b80cf06682140d005802a81400980490045c01fe0f007782000e206802800c2000e106483041700b004c82481100600204001fe0c105e02dc1400990207e83b01c20d00458132000ff070835c1a00990304b015806c026810406a02d014cb815c06e02080dc05e00e003c001fa0e106a8340132060fd07883841aa09903053819c0ac035814009a04601780b001d980840260012a01080280026a02100a80049402d815c0ac05401a00700350148023b5028812408a0430108044012005001a881300920450218030006f107382e015208804380a3580e406a03301900ac04200300133818c06602b013808e0420030012c983681740a204f0270084022fe04201f8009e00840380013100da05402280b003800d0050013b01780ad05482140592e057010407603001780b404c00ee805a82c015209904280a3d01b80d5064826410a054c005701e40dc06102080f8070030017809801dd80dc066832410a04cdc05e028013a0990460216e20a8034010406e029003d40214050006ff07702dc15e0a904700bae015a0a9053022010a028,0x17e6179d16f916ba166e15d71574151014ad144a13f41391131312ca1267121e11ae1158112910c610490ff30f8f0f050eae0e580df50d9f0d3b0ca40bff0b8e0b030a9f0a5609ff099b093708e00897081907ea07bb078c070e068e063805e205720502049c046d043e03ce0385031402be026801d10188013200db00ac00560000) else (if page < 35 then (0x7f835c19e0c9057813b801ac0c704001d80c205802b814009e02000b6b02fc16c097042815e000ff07d03901bc0cf05f02dc14407ef106c03401920c404401e40d2029fd07c03841bc0d806803001400800306482b01520a0046022009c02e0165c01e00d6064828011008504001fc0f206802b0140058029ab03580fe07602d81600ae05500b7e83a01820b805b82c01520a004c822010a0400140062580fd07883041700ac05001b009a03501680a7a01820bf05b82a413208804280a0031aa0c905c028013208500c7e83b01aa0cd064821409940060020008203e01c00d405bcc0d6067031c10c057003c001fe0fa077037816e07ea082180ae046013006401c008003fc038010007f03c81d00c205802b81400700209b02d80fe07601c00dc05e016003c001fa0f207883981c80d006782c0144070f1070835c1920b7054826410bd00d806b8340192088034811ff41d00d706a83401920a004c82140a8018ac04e021405802200f007000d5008003881b80d005002680e006a03001680a4011ae0c906082dc1320948c01840b005501c00dc06a019003ec032418c0c403c81c40d39d41b40ce02d013ae00f004001fc0ee071034017c0a0030e807083541920880428123c01c007f03c81c40c205802780c0052020d806b82dc15209904a0220031680a803a01a008203801a80c005a02900a0022800ff06002fc1000710308104071d00d706803241100850348116920d403a01700b00550268124029ae0d506082dc132088042d40214032009f004001c40d005002680c005a0200070023a01c20df06b83241320850240062e01600a9052022006e027003e483041700a905202200f2071034eec2be828808403a011007376169414409d02100e8045d00d706683241100850247e83b01b40ad054827810a02ce106482a41320960428120052018d3c62305d01080755606b01840b605802b815408c016fd07a03841aa0c904c82140a99e0c905782b414008c0447403601a00c905b82801320850240063601ac0d00670324188088043012008dc0085030001ba01820a90520264110028a703380dc06102b814009e007e806c035c1a00c9050026412c0880428120031fe0f1074038415e070d806a03401980c90630220108048e406a033018a084ee07002c01540a6047018005d7807c01f40f206802c010406a029,0x1ad71a8e19f719ae193018c0184317d3171416a315f2155a14dd1487143113cd1377132012af121811a7111c10b910560fcc0f690ec50e7c0e0b0db50d760cf80ca20c180bb50b1e0aad0a4a09d90983095408ca085a07f70787072e06d5067f061c05ac056d04fc0499044303c60349031a02c4026001c90180011000d400710000) else (0x1fc0a204502180fc006fd07c032413208703c81631296f8b260ba04f02735c1920b5050026410e018b883801ac08003b01d40c205e02c015c0aa05000b78038010007f03881a00c205802780c0041dc0c105b82bc10e02ee1064826412c07902080e6920a803400e00600290130023f81f00e606b02f81700b705302580f2036d805a826412c0880208087fc1760b805b82d415209904380db6016a0a004c8258110018b805a82cc1520a604c825811e0880140063fc1c20b704f826410fae0c905b82a413208700c5e905600b31282e807588c1740b601d00dbf41e20ed06a03141097807c02000fe079034016006e029ea073039016e0b5059828bc41b00d0064831811007903480a7d01780b50590290132034ac0540104063f00a804001fc0f206802c00e006e03001780a40113706002b810007f037010407002f0135fc1800ae04001b808203e01c00bc04d800a803c81a00c204101b80c005e02900470832416a09904b0063d81c20d7067832413208702b7f83f41c20cf06482640c1b00d0064831815208803c81c40d3fa0ea07302f01700b50590290144034b803c0100071034013405bfe0df06782e8138087f805402000f207603401600700300148090011fe0fd07083601a00cf0500182000fd070834019a0c904c8183c41b00d406803301920c60440210091fe0fd07083401920990300138099aa0cd0648318132048ddc013f107781fc0df9c07203501980c804e0030012e00f006702b810007f03881b00c20500187603001600ad054028812408c043021010006801c00d4058020002569051024810c084fd078832413208604201e40d2060014d801c00d606702000fe07903081600a0020aa03500f205c02a811006a0198003841b00d0050017c0ae04fa704380a404fdc0be05782a414c08e0175581ac07f03b01840b005702300dc033ce0d40660314109d00d7068032416e0a904c821c053ec0de06b832413208702b7f03e01cc0de06b832418c0b604c82580ec056e806302dc152099044021c051d00b8054822010c08401b00b8051fe0ee05b82bc1520870177f835c17c0b805b829812c036e805c02bc1520a2049022810e028,0x18d11888183217e6179016eb1661161815c2155e14d4147e140e13b8132e12e5128f126a1245120611bd114c10f61086103010010f5d0edf0e610dd70d8e0d2b0cd50c650be80b910b480ab10a4e09ea096d08fd08b4089c086d080a077f06a7066805eb056004fc0498046904130395035902e9029301fc0199012900d300700000)))) else (if page < 39 then (if page < 37 then (0x15c0a803701a007c03801800bc052007d805a82a41400990440214031f00c004001fc0f2074034010407803801be7016809c03a00f00700240060025402180d004601c00c005202600b003800ff80f004001f40e807103401700a0041016fe030017a0ba05a02700fa041b883f010007d03a01c40b8041016df01f808003e81d00e205c02080b6bc0de03f01800be056025807af80fc06682c015a0aa052023010007d03a017008202cc105f82d807ffc08003f81d80e206e03601a00bc05001f00c32417009904b021810805401a00635c1920b8054828013208401b00630016c07f03c81040700370180098040016f006a033815008503f81e40d006102a00e0061fe0ee05b82c015e0aa053023b10836817407203501980c805a02100ebc41ce0d806b8324110048c005b01e40ec06102080e006e02f014805a8813c09c043021000c004d706a832416e0b504c8063c019c08604201476815c09e04e024810a02e0036b82d41520a004c822010a018fd06702ec1600af052023009c02cf006701fc0f2071034017809e046018003bf41c20de06c035c1a00990306c035c1a80b705002701320880430210031b00d6050027813208804302100a803400c7c83841920a904c8214090018e106c0324152099046821409002900c6c03581aa0b505002781320880430210031840ad20ac0510278138092016008ad8150076034010407003701780a402c008d805b82a4132094044021c031fa0e807283541880ad054fe83841b00c906303041320840300122580fd06082f410c084038813406a030002f8835c1920c1054826410a041003d00180079030810406e02f9402a00d0038018008fd01780b5054826410a034ec06e03401160860420133841920b504c80dc02e007a003000fe07902080e005e020a003000fa07902080e005a020f106c03581a80ce0660324110086042011fc010c08003881a00a004f02300bc052016003eb833c1920c404c8123841920b804c82500c2049f607083601ae0cf06482580ad8008003f814008203801800bc04000c004001f381980ac02880b2e016e0af0548290110028d706482dc16a09904a0063a016e0af04c822010c08401478833c1920af0500230111fa0ec05a82c015a0850165200d005802a813c09a049004001fa01c20d006482e01320850240063841920b804c8250031dc0be05782a814c02e,0x1b191a9c1a3919af193f18b5182b17c8175716e6168215d015a1150a149a142a13a0130912a6122611d0114610f0109a105e0ffb0f980f280e9e0e3b0db10d270cc40c470bbd0b4a0ac00a5d0a07098a08ff088f083807ee0798074206ec06880624059a050304ba04640401036a032e02d80282021f01c901730102009200490000) else (if page < 38 then (0x35816c09e04b821802d9a0c9052025010be40da06a034c0a57807f03dc1ae0b704001e40e806800cf083541a00c904582180a804ce106b834019208b0277f03c41800b605802a014408b04300bbfc1600aa053023811602eec05a82c015a08b0167f03f01f60da05d01fc0fb2907f830017e08003881840820389903c8166f2086027812404c016004001ee815f414409e04e008a8813c09c0430210092009b803c00fa07903881a009a030f107002b414008e0440180099e20ed07002b40c004cbe03f010007d03c817009a035016ff83841b00d506682800c14806401a00a004f024811000f7e07f02000fe07a03b013c07d930c425a705d02d814409e01b008bb01c20d5066823010a04cb604f027012408501b001ae20c803401400920460220022580ac03e81340820300168093c81e20ef075039015e0a2b605401fc0f206802080e006e02900b001fe81e40ee07603981c80ca055028b841bc0d806a8334140060d806b82dc16a0a004c8250111ce0de06c035c14e09602b7f03f41c20d806b833c1800a00400183e41e20a90520264110028d806b82dc1520a004c8250111e20cd056828011c088fe05702000fe076030813c06e030017809a000ff07d03d81dc0e006b830010007e03881840b804101c7f83c41820b605802bc15a0a8051023810c07002000dc05c029bc821809e04601b80a402c008003eee2be82880fe05f02b810807402200e53819c06e03081640a004f023008401d6007002000fa06102f0134041f00c004001fc0fa079034010407003701afe03c01c20dd06a821810807d03c81a0082035fe070837c1b40d606702780ff7c07e02000fe07d03a016c09a03c8003c41dc0d005801f40da04df907883841b00d5064828012a0880300123f01e20d806b82801020790300106b4021810802d014809400db00c0050026411008403c80e4053e209e04e0218108029004ff037c0c205ff006002000fa07103401400820380168082a010c068027811807003701800a402c007fc06082f41740b405602700fbf80ce06602000fa07403601ac0b8050027813408c0440076202d4152099046022010be00cc04282000d005c028011005a006a804301a008c03801b80c0052016007001f5813808502b001b6815809e04e0214058006,0x1a0619bd1981194518c71864181b179e174816ff16a91638161615b21566151014ac14491400138f133912d5127111fe11a8115210ee108a10340faa0f3a0ee40e810e2b0dae0d580cf50cac0c220b630a980a2709a7092908c5083b07a4074106d0066c05e20572051904a904530424039a031002ad01ef0199011c009200560000) else (0x1f20f704201dc0ae0049402d81680ae05402181080680148022000f107603ac1d00d0057c001f20f207883a01cc0d005682880e10007883bc1d60e806802c00e1fe0f907a03c41d00d806b81e3e41ec0e806c03541700b503c510218108029004cd82640f305b02d40ec07201f00e807003701a0098045e20ec073834019e0a90385f01f808003e81d00d804d02080768209e03f817808202000f805800f4408b0430210032009d506682d4148088042fe83701b00d506482d410a054fe07883841ae0c904701f809c02ef205d02d0166032f205d02d8166032a504280d404b820bf03f80ff801080600027f03dc0f2077e906401c40d30107082040837e04101ffc83d40fa075f807803800fe07903b01c40d006102c01040780380187c83c01d20a903881b80d805802481180600088003e41d00d806082dc1600a705001e0081800a8040010407803701800bc0520240047c026010007903401600ae03701000640116107802b0100071035814005a0240065f82dc16a0b305802a412a0880147f83e41e20e806a82e016e078be03f00fa074030813408202db801fc0fa07103701a009a030a403200d006102a8134092008aa03500fa0790308154088014bf03f80fe07903701840ae03ea4026411206802c014008db00c104c825811005901cc001f20f606a82d4132078f906a82d413209604400638417009904b01e00900189202900c803401600940094406201900a804c02280128c0c6033015809c0470034c816407201d00d00660228b02580ac01e00c005c00d1604b015806c01e00b801a2c09601b007803001700345012805401a007002a004f107703a01c20c103867832414c096044021fc41920a90530290051900a804c022410c084e405602a014a0840127202d01500a504200939815c0a8053821804dc80b40560294108024e605b02a014e0860137302d815c0a7043009b1814c096047022010fe00c005882b81580a8,0x163515ec156e15171499143513d2136f13331281122b11ba1149110010b710540fe40fa80f6c0f3d0f0e0edf0eb00e810e510e2f0e000d4f0cb80c2d0ba30b190a9b0a2b09c809640900089c083807d4077d072706d0067a062405cd0576051f04c80471041a03c3036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 40 then (0x1e20d0067831817e0ba05b0278138092047022809c03eb0038010006102c01540a001db003f81c00ce05702600f206102c00bb3010c04c0034001fe0f607883ac1d00de03f01c3a018e0b805802a410e0288003c41dc0e806800c40533605b01fc0e603e01c00dc06a026a804c02140130107883a41820ad0520284059fe0c105c02c015e0ad053029414008e02000bbf01e209903e00c6c010007083781ae0d005002640fe07902c013c041e20d706482dc1600a905002641100850146c02e014009904400dc02e007d8050026412c09404400dc02e00780030416e0af04c8103a416c0a8053821804de00a803c81c40a004902080f406002d01480340110007c83d01b00d705b82d40f10007083701920990380182fc1700b005682ac1520a4044021810a037014009a000e106f03601aa0cd0504001f60f907a03b41b00b805101e3841aa0b805a826412c0888003881b00d004f02680bc05a0290100022000f907983a01700b705a81e2c00e003e81c40c205802a80835013007902e01600aa04401c00d40400190046e831415808d0424001e20e806682b40e17007802000f2071032814006002db803c0100071034013c05f4e07783380bc050027811805fd20a903c81a6c01520a605202200f2071034f403601a00c906303101440920454a015007102480a404c0240045c01e008003881b80a0049014c6408c037017806400fe20e106b833c18c0af0275401c40ae04901c00a404c016007001ea00d004f02480e006e030014805800fd40e6072035c1aa0d30514001f20f606c02e00e2069024ed033813c09c042813800d7106c03541700a004e026411007d02680f006a02000ef4035c1aa0d0064828812408a0440123b81bc0db068033c1600ac05002701100870277f83e41bc0d806b831812c056f907883841bc0d704c8182800c003f818408203801b8037fc1c20c105f02e0160040f005b82bc14e08003881b00d005001c00c0052008c705b02a014e0860134a40e204d01800b404000e00450018007d038810407002d0104001f20f407903c41d40e406c035c144078ac05401b00d004101a80b405200c0047c83c41c20d806a832417009903c0180031800a80430210072035f107083241800b40540288132092043021010005001c0082000f907403541920b504c81e2ec15809e04e021c058004,0x1abd1a0c19a8192a18fb188a183417dd176c173d16d916421606156114d71474140413ba137112cd12691212116e111710a610500fc60f620efe0e670e2b0de10d700d190cb50c860c230bb30b4f0aeb0aa10a4b09ce095108fb08970841078f0712067b061805c2055e05080464041b03b7035302c8024b01c1017800ba00560000) else (if page < 41 then (0xf107003241820b70438180051d00c105a82b41520880147f03801be0da06b02780c1e20ee07003681a00c1056827811c08803000bbf81f00e006082f81760a804382000fa07903401800b003801800a404c008fe07c03801820be05d82a012c08003e81e40d006002c00e00600290130022020f106081e40c00590277c03801b20d406782dc14c096047022010e058b0814009a041016808001c008b0038010007f03081700ae055b0038010007d0308154092020b0038010007f030815409e020f406e035418809403081640a9e207902080e7841ae0b804c822010e0189602b00fa07b03a80f006002d0120033cc1ae0b805b82d414c09601b7083701ae0cf04c81832010806802c012408c0440120050018005e105a82a410c08402a0062e016e0b504e826411008700c7f83c41c20cf063023809d9e0cd058027413208e0445d02b014409e04e02481140490160027b81cc0d0067832819008e043021009dfe0cf05b827c132087d506982e813c09c04902280a74005e82d410c084040010407c03d0180082900c8063821c0d0058028012400b6c0a204e021006c004b260da05d02d814409c01d00db5418c0b7054826411008700c5680a4032010c08403401600aa05002781240114806401600aa04d0248118011c80d4066032016808404101d008804201e009002ab814409e04e024810a02e00352019006802c012408c044a0030010004101d80c005e02d01078833c15e0a00460222e016c0a004f02641280880428063b01a00cd06502300c205d02aeb831c13c09c042812408e006ce04f027012408a043013800d740ae0510278138085017001bbc1ce0d705f02e016e09601b79835c17c0b805b82d412c036c802400180098a0850248116800fd05e82d410004101f00c0041e20c905481e4082039fc07002000fa07403881840b005502080b6d01520a501a009400b64c1b40b405100d32010c06802c013c092046013005801c007bc05581f00d604001fc0f206802c015c0aa046022805a900c8063821c0d0058028012401164c1b60b405100d2980cc03601840aa050026812405b300180030012300980308154070013a003000fa06102080f007002d01050018008003e81e40820350180082ec16c08501b001a000c105a82b4132040,0x19fc1999194318ed185617641672161b1584152014bc145813f413911362130c128e122b11e211581102109f10490ff30f760ef90eb00e4d0dc20d510d080ca20c3f0ba50b410a9e0a3b09e40973092a08ba085707f40791072e06cb06680639060a0599055004c6047d043e03b403020291025201e101b2016800f70086004a0000) else (0x4041fc0f807783b01cc0e0068033c1900c105802b812408e045022010e08003f81f40f206e03401800b004901c00d80520190040017d01900c105e02dc16a0b005702a014e0a003f81b80d0058024811007003401780a404c02400c8030010005a4046019009803401600920380128064010005f806402b810007f03c81b80d005802480dc05e02900c802000bf00ec070033c1900c606082c011008003f81f40f206803001600ae02f014806400b1807c032018c0a8047022010e08003c81d80d005802480c00520190040016020f1064830411007903001380520058083c4182079034818009c029002c041e20c103c818009c018002c041e20c103c818009c03d002de41fc0f1070026010e08003e81d80c005802700f807403801b80700331804c016007003700f80640110107f03e01dc0e607003581a00c105c029814208703b018009c036f8070033c1900a904c022010007f03c81a00c005801800a4048019002de419e0c80548260110087034016009203801800a4048019002ff03e01c00cd06403041780b504c022410007d03c81a00c005802700a4048019002de41900a804c01a00b004901c00a4048019002d702b00fe07d03580f806002f016809804800cf806401fc0fa07903401600ae055024811800bc00cd06082fc13808703f81e40ee0600277403801820b7058021c0c0028e806082dc1600a9044021c0517e09b04601fc0f807783a01c00c605b02c011c08003b01800b005701d00bc0500190040017e019008003f81e40d0058028012408803700c8023e019007d03c81d80b0050024811005201900456806b833c16e0a9051024811400a0037a03041780b50520264128034,0x135711ae10540fbc0ef10de50cf20c740c030b9f0b3b0a5509f1091808330767065b05c3052c0495040b03a80345021e017a00e300630000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2651 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (5440+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 5440 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 5440 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 5440 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 5440 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 5440 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 5440 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 5440 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 5440 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 5440 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 5440 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 5440 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 5440 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 5440 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 5440 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 5440 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 5440 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 5440 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 5440 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 5440 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 5440 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 5440 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 5440 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 5440 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 5440 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 5440 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 5440 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 5440 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 5440 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 5440 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 5440 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 5440 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 5440 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 5440 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 5440 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 5440 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 5440 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 5440 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 5440 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 5440 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val) < 5440 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val) < 5440 ∧ rawSeed (2560+i.val) = rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 27, refAt (2624+i.val) < 5440 ∧ rawSeed (2624+i.val) = rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2651) : refAt (i) < 5440 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_21 : i < 1344
  · by_cases hp0_10 : i < 640
    · by_cases hp0_5 : i < 320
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
          · by_cases hp3_4 : i < 256
            · have h := seedPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_7 : i < 448
        · by_cases hp5_6 : i < 384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases hp7_8 : i < 512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hp8_9 : i < 576
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := seedPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases hp10_15 : i < 960
      · by_cases hp10_12 : i < 768
        · by_cases hp10_11 : i < 704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases hp12_13 : i < 832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hp13_14 : i < 896
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := seedPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases hp15_18 : i < 1152
        · by_cases hp15_16 : i < 1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases hp16_17 : i < 1088
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
        · by_cases hp18_19 : i < 1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · by_cases hp19_20 : i < 1280
            · have h := seedPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := seedPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
  · by_cases hp21_31 : i < 1984
    · by_cases hp21_26 : i < 1664
      · by_cases hp21_23 : i < 1472
        · by_cases hp21_22 : i < 1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases hp23_24 : i < 1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · by_cases hp24_25 : i < 1600
            · have h := seedPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
      · by_cases hp26_28 : i < 1792
        · by_cases hp26_27 : i < 1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases hp28_29 : i < 1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · by_cases hp29_30 : i < 1920
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := seedPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
    · by_cases hp31_36 : i < 2304
      · by_cases hp31_33 : i < 2112
        · by_cases hp31_32 : i < 2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases hp33_34 : i < 2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hp34_35 : i < 2240
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
      · by_cases hp36_39 : i < 2496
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
        · by_cases hp39_40 : i < 2560
          · have h := seedPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases hp40_41 : i < 2624
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := seedPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<5440, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2651) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5440, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2651
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x907001b401be11d205b306ed819040c86147a8023c1e6c113e088304338010411560ff3044082384113a0c5307ff831fc10ca14a506e48528c11d208fb063d828a411fa147303c5823bc0efe08f103cf81e5414fe06cd08d481abc0d4a069d0a458234c11ba0f9f01ab804fc008e093500378021407c6038106b3835cc008a050709fa8125c29120a0707f0823b400420641064a8462c1aa208e502f6805d411d50045847880f8c1ae6013f04328219c11020883047082274113e0c5307ff831fc11f60c7b00228260c2941008584788234c14fe0865043382204110608e1044e8227c18a60fff063f823ec18f608ab07f98522c11ba013f01ab83e7c11fa0a8b064082f4406e20fc504e680ccc066208d70475813ec28fa0fdf024b82cdc118602ad066b83fc413221493087c82c7418aa008501ea80f641f56136e8042c264418760d7301e784494224e039b01ce8260c00020cbd06bd401be113e08830433822ac1fe608f101e88029c06ee03cf01b880e6c066608d70a3e830441185004783bf81e6c11e208e903578234c14fe0865043382204110608e1044e8227c18a60fff063f823ec18f60041045583fcc0d9a148b046e804fc06ae07950a5283e7c23520dc90a51828a411fa14730545832040f1608ef03cf83f2c1486095f02aa8125c19ae004505e880dc41f8a09cd019980cc411ae08eb059b851f41fbe08c30156824bc13221493087c83154189e0c4b062383fdc18860c41047a831c4008e03d1005385184079d004784af8527c0062000107df4011611e2013f04408220c11c2089d044f8314c1ffe0c7f0433821941b9208fb063d80f8c06ee0d730018800042941004183cd82204110608e1044e8227c18a60fff063f8219c10ca14a506e4823ec18f61473047481e2c11de077f047881e7c0f2a0a7f00878529c008a0a35050182834141e0ffb04ff82394014a06cb03578234c1326006f047680104236e00750a4a84d54034a0d1b0475839840c760641031f8021200830041001d8011c11ae0d5d046140296113e0883043383fec11ca0865044082384113a0c5307ff831fc11f60c7b050782834021e0dc904788029412ba09930469847cc11ba0cf30a438107e121214948052c219410ce0881044182384113a089f062983ffc18fe08fb063d8280c11d20a2905458376c0b660ffb0472827fc14020a0f05068043c1b9208f10037823b40c82063f004280e14034a0d1b05e880db423ae0df3003a823ac26aa0335046e8235c008e04ed027282e2c09a6041f05a340216113e0883043383fec11ca0a35044082384113a0c5307ff831fc10ca0dc9053f8021412120041001d8011c033208d7046183574136a12dc8042c23c411020883047082274113e0c5307ff831fc10ce086506e4823ec18f60a0d050783fec11ca006f04ff828041406010f08db801d4292a035701a784d5406a603d307e6837cc11ba08d702768139417160e2b09ac8525c11a60fd304738332c02e213230a1b401be021e0355069b846dc06ee03850a5840116294e079b04408220c11c2089d044f8314c1ffe0c7f043382194294a0dc90a51823a411f60c7b0514851cc1516078b047781dfc11e2079f03ca829fc295208e50a5780294008a08ed01aa834dc290a037701c282574136a09bd0a1b8239c0b0e05b306ed852ac1a020a5d052f8290c26060fad024681bb2008b079503cd81dfc0f3e078b0477851cc294614a50a53852a4295e00a504728043c11020883047082274113e0c5307ff831fc10ce086506e4823a411f60c7b051482a2c11e20a7f02c18372c1bb60641031f811e408fa0041001d8011411ae08c30a3c801bc239a08dd0733813b4232e007705ba80214034a03310a5883f5411d5006f84328219c11020883047082274113e0c5307ff831fc18f608e902c182394021e08f10a41801bc11ba0cf3009f80f8c0702038507b283ee41fa60ed507a5850da08fb0865043382204110608e1044e8227c18a60fff063f823ec18f608e902c18043c1b920a290478811f42906149b046e810b419e6130301bc81e9e232e0080823ec2394021e0881044182384113a089f062983ffc18fe086704328372411d208fb063d828a411e2007508db80de4034a035701a780d5426aa035305d280db41f9a0df30a1b8066411ba1303019a8235c26460951023e8465c09da0b8b06658234c1f6e02f90a59411e6133209930a3c8230a0347008500d180dee00ea00ad84ae80662014b010f04408220c11c2089d044f8314c1ffe0c7f0433821941b9208e9047d831ec145208f1048480294010a0377068482f4423ae08ed05d2823740b06130302388465c00f100a58472805c411ce0909008782204110608e1044e8227c18a60fff063f8219c10ca0dc90474823ec18f60a290545823c414fe00a502c18372c1cfa063f00568299c085a1453095b84c0c14b208c308cb8266421e6037905e88475c291e08dd0238851d2015b08e500b88239c120e0909008782204110608e1044e8227c18a60fff063f8219c10ca0dc90474823ec18f60a290478800c41a16095f04ac82ebc176a149b098182964236e11970a47851da014b0907048482394021e0881044182384113a089f062983ffc18fe086704328372411f60c7b0474823c411da0d37005285254006209590a4c4029611e208ed069b80dec06f203550472805c411ce090904818043c11020883047082274113e0c5307ff831fc10ce086506e4823a411f60c7b051482a2c14fe0a6707e58514c256e08c304cc836d4236e0081005281a3c05aa0507023c81e9c26da110304328219c11020883047082274113e0c5307ff831fc11f60c7b0478823b406aa010f06e48230c133211b7069b80de4010204790472823a4295a0e470056802ac141208dd08f683b0c168e027709cf452be0f3614a904728529c294a010f04408220c11c2089d044f8314c1ffe0c7f0433821941b9208e9047d831ec14521473054581e2c11de077f047881e7c0f2a0a7f0365846a40d5e06a50469852bc2969) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39d047583f6c014b00c9046b4004e0702089f04418219c11560ff3047482194110208e1044e8314c1ffe0c7f047d831ec14520a8b0478823b4002600a502d98376c1a020a5f09818029e08e20fe08052c0e1406ee089f04418219c11560ff3044082384113a0c5307ff831fc10ca0dc9047d831ec1416057702c382c1c11ca019b0a1b8256c010b) (ReplayFast.packedGroup 0 0x1cdc260c125a00010018832ec04aa))))
def a0 : List (Nat × Nat) := [(9,0x17907f03c41dc0e006b02e00ec06002c013807003701780a0032005), (32,0x8083c41820790300138052005), (34,0x17907f03c41c009804001f40ec06e030016009c03801b80bc032005), (35,0x10107883bc1820790300138048005), (55,0xfe07703801a00c604701800be04e), (66,0x11802c011407002000c8058010005), (82,0x13407002d00e806001e00e0048014), (83,0x26c0a9053821c0fe07601c00dc05e016), (86,0xa403200d00580248110062008), (209,0x4641900a8034016009204401c00a4048008), (445,0xa404a01900a8034016009204401c00a4048008), (461,0x17909a04601c00d706082e013808804381f40f606002c00f007002400e8064010005), (527,0xbc8320150098034016009204501c00a4032005), (979,0x128053821c0d003801800a4048008)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1b09ad8190c01961341016c83ac412520b528366c29ec13ca09e9027d83f220d9706570835834ec237603cd03218107614ee0e6480bac444413c609e704f2827a4214a098b032b8033420ba0a650835826fc11fa09f1020e8296c079a0175069d80ddc071a038f0710851a4051a0d0d089882494048e1423031f84fe20caf09e304f38279413d2086b0471830a4114208850853405d613f209f108888417413c609e704f2827a4214a023304c5826fc11fa033b008180aec057202b708428508c14f60e71030684fe4048e028d014a80e3402ea140907c8823cc10a20d448306c27ec13e20a8d0891818340b1d0175819d808cc148a09e9014a80e341c420f0b07c8844c4124602bb00ba829ec1ce1064384f18279c13ca09e901ea82114116e0873044882924148a0a4b063d840a420690641834a842520c7f0a27084583cfc0d2a099b08b9418ee25d20f0b01b680f34067b033d09144184625d20d3b01b680f34067a0411027e817b608ca04d282c1c2a3c0c2e078506e8415de0fda0bbe828fc419c14a2006e8261c298c14860a6102ac4126e19a202bd0374412360a3e051b01ea411f614d610c6823cc08dc048e098b09e3411ae19a2066705d940f6613120ce281eac224413d209e304f28211418f609e70439831fc11e60c6f063083104116e03d504b6825ac07b20c5b094083134149e111c821ac3fe418c903d984488279c13d20a5705288477411ee123a81eac278c13ca0845063d8279c10e60c7f0448827a418d6114f0638825dc12de0c630940823dc14ae11dc81e6c279c13ca08fd04f480ee410ee0c7f04268367a0773140f0a0b40e7613c609e704f2827a41142086b04718221418520c7b07a8831fc11f2100081cdc247c124e142281bfc42a411aa0bc7046640bee10c20bb3042d40be6152a079306f740ab607d20dbb008b80f6c17fd025380828262417b2023180b0800ca00df144304b5801ba043b09e304f785114148a087b04288278c13da09eb04f7831f4288a01a7863f823cc02eb0a4b0524823641132017507fc83124189a0c5b04b8825cc18da017988ed833fa02eb08990637830f425a60c3e8070c356405ba07588066c4ba40462023d0446402de01ee00f30444401be11b2089906358510c18e20973047a8316c18820c4d0815831da009f062306c64013606ae0e1501f782dca00930993009f8011e00a200ae8022c2ecc04a611348020c13040dea04d48009c299c082205f30960400360c76107e8000c51cc0f3608e9054582204110608e1044e8227c18a60fff063f8219410ce0c8103c5823bc0efe08f103cf81e5414fe08fb063d828a4294614a506e48010411560ff30000824041212090500238282c08d604710469823741f3e013f01ab80114009208d7022d812541bce0cd103668239419e60f3d0a43801bc002603e301bb800dc006209b501e683f74001a0a67047383e9c11d60bb5012a832ea0093079b04558219410ce0881044182384113a089f062983ffc18fe08fb063d81e540f3e077f047881e2c11de004702388237412120ff306e4829fc0666004f002483e44092a0de7046180e1419a208e500cc84fb4136a12de8022c1dfc0f3608f10020822ac10ca086704408220c11c2089d044f8314c1ffe0c7f047d831ec0f2a079f03c5823bc28e614a500008011c08e208dd01ab811ac11a6013f07cf823f419ae090507f983724294608e90514815540a0e04fb046b80ccc009a004907c88230c0772037701bf80e04008a12b70a4f800c4019a13f1017c80bec11ce0983005b84a84172d0047844f8220c10ce08ab07f98220411c2089d062983ffc18fe086506e4829fc003e04f10283813ec0a1208dd046b80ccc009e0f9109898126c06ee03850472833442961001f824e843d408b614188000c1e6c113e088304338010411560ff30a5282194110208e1044e8314c1ffe0c7f047d831ec11fa1473047482a2c1902078b047781dfc11e20795053f8011c01c205090081803dc1f3e10a3046b851fc291a047107378387411ca0cd1036a823b41186035500ba824bc293a0a0902c3847b42922052d04758234c132201790a1b8516c034e021d00008007c1f5612ad0109405e610ca086704408220c11c2089d044f8314c1ffe0c7f047d831ec1452017100bc80ab201c3004703cd8227c110608670020822ac1fe608e904328220411c2089d062983ffc18fe08fb063d828a428e60a8b03c5823bc0efe08f103cf81e5414fe00e1046e851fc291a04710278839bc11ca0cd1036a8195c11da035505dc85274070a017505048161c288e11ed0a1b8524402f208eb04da80ab610ce0883047382ed4168e059701e8405d6145205b306ed84c0c086a0d008070c011c0f36089f04418219c008208ab07f98528c11d20865044082384113a0c5307ff831fc11f60c7b0514823f428e60a8b03c5823bc0efe08f103cf81e5414fe035700ba82f4406e20fc5066882734066603310a458235c11d604fb059b82e4c28fa0fdf05838460427ea08c3015b80ab419ae08d302db801bc125e099107de81bb4027e1493004f82b2c163a03d5007083fc4079a00dd026180e5c2641017583bf81e6c11e2035700238227c110608670020822ac1fe6088104708227418a60fff063f82194294a0dc90a51823a411f60c7b0514851cc1516078b047781e7c0f2a0a7f01bf80e14073a04fb01cd8234c23e6118102358397c19a2066b036a833d4219e135902a9814d411ca0a4300ba8521c286e09b502c38239c176a13fe80bac219410ce0881044182384113a089f062983ffc18fe08fb063d828a411fa017100bc805d411ce08eb05da83444178603d1830882f8a073b0ea3046b40e6e11e2013f01f18227c11060867045583fcc11d20865044082384113a0c5307ff831fc11f60c7b051482a2c0026058306e58376c00de063f01e680e5418ba0c4b062383fdc0736000d06bb40e6e072e037f01bb82204110608e1044e8227c18a60fff063f8219c10ca0dc9047d831ec19020c3b07d383a040735) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x31b070d8508c1a9a0d3b07c2834c403920b5301a9850c416b609d9085040a6e224206428065c278c27f20a1108888195c019a105d0835826fc11fa02bb015c80aa405621085053d8141c0d9a110f01e68114c26b6064304cd80b640196143108b4815741eb6029906004032e126602d9019d80334137e098b00018040c051a0b2301c680a840536134104d583cdc039200cb049583ac202eb078d0888814a414ca106903c38195c019a105d051181e2c20d609bf04f28278c13d2077508ff81e4413ce08fd08528262c02ea0d4b03a6818940c46028d09fc80a54054a038d014c80a6c065606cb015d80ae4055202b108428284c0d9a03cd000180cec02060e2106b083cdc1296095504d5805f41ca2) (ReplayFast.packedGroup 1 0x17b819d8278c27f20a110835823f40a0e029b04cd84a1c05b2093308dd826ac02fa016d00bd80e3c0646))))
def a1 : List (Nat × Nat) := [(0,0x4041e20c103c818009c005), (6,0x1ec0ee06d835c19e096027012408e007), (9,0x6b83241820b705a8264110085), (15,0x5c02c01520a604400a004a005), (32,0x7983541700b705a8290128034), (34,0x35019007d03a01a00b00550268124028008), (35,0x12e05701b807c03701800bc05200e), (36,0x9702b80fe06e01b80bc05200e), (38,0x3e016c07f03c81a00b004101c00dc04c016), (39,0x1fa0cd05a828013a085), (55,0x164c1b40ba05b0288138036), (91,0xa804c01e4072037), (101,0xf807803801a80cc06082f014009e04c825010a08003f81a40b8006), (102,0x6a01e40c2059), (112,0x17008003f41f40f407802f010007103681a00a002d), (186,0x4041fa0c104e826010a006), (188,0x16f41740b605100e806c022), (189,0x3f41f00f007603681980c1054828013c09904a021410007f03c81a00b805802a814006a006), (211,0x2b482d814409e04e824806c012), (270,0x5b021c06c004), (280,0xa082600b0038010006402c008), (297,0x30013007d02c010407c030014806402c008), (342,0x1fc0c003f81f40dc05702080ec05e020), (380,0x3e41e20e106f0280132060), (381,0x14806a033019008b0340160092008), (414,0xbc05a82a413208503c81d40aa034), (447,0x2500b605a02b81580a803400e0052008), (461,0x6400a4012004), (462,0xf804e02140f0006), (476,0x2c982d0144034), (486,0x5a0214068006), (488,0x3b01b60d5066832818804c), (490,0xac04e0214058006), (492,0x8c02600b005502080d4032008), (526,0x3b01820bc05a82b410a02c), (538,0x67631182e808403a), (565,0x14807c83c41d205802a8134092008), (572,0x350130079030815409a04401c00d4032008), (574,0x3fc1fa0e106c03401820b004902280c0040), (582,0x1fa0c105e8214058006), (589,0x8003c41d80d005801a4092029), (609,0x10006803041700b004f8230110040), (655,0xb260ba05b0288138036), (699,0x3e41e20ec07082a40f2029), (705,0x1fa0f90708334132060), (758,0x7a02f01700b504a0214068025), (774,0x3e01d00e006a033419209804a82140b0048), (776,0x2f00f806082f013208504001e40d005501c0094032006), (797,0x2f00f805e02a413208504001fc0f206802a80e0032006), (799,0xb803f41b80cd06482a414008804282000e2068028013809802e), (800,0x3f419a0bc05682a410a02c), (801,0x560214058006), (811,0x7c02140f0006), (870,0x1d00c105a82a410a028)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x465879f83b1a084b0a7b03ee8031a03f305070533829ec14261111032b805ec137e09e3047e810c4018e098d008381ea40fc60b1b094182d6c054a11330a1180e6c20ba0ba701c280e341cc61047099b80a340fbe13f905ae84314213d00c784f4833ec1ed6052b0297850a200fb00cb03c38195c0f16106b03c684444137e09e504f1827a40eea11ff029481e4411fa108504cf8031c27f201f90a058284414ce0437003e81434020200f3008380f34054a041106908113408620425068683cfc08ca05728218c500c06a5042588888195c02f61283013280cac16aa0b5d01aa80e3c1dbe04250218847dc042d057384cf834341bda08d107b58236a08cb0a6705088278c27f20a2708888195c02f609e70542841bc20c2060f07658233c084a124e803ec23f428160a1104f184fe4144e106b08428267c2222065700bd826fc04ba007505f7801f412a6039b08fa82c6c0ac20a8d09418486c19ee029b046d82edc00a208d0821bc23f428160a670508844440cae017b01a580f340822046509b284bf4074704fd082a40d2e00720043082180f52054b08fd0a058299c142203cd06ab80a5e08221064812ec278c27f20a2708358267c2222065700bd826fc11fa0379014b806940632036d01b7839a41bda0ba3018782e7c1e7e09cf01a7813b4077a095305aa82d742116142300cc8411c28420ec70836407e620d6108504cf844440cae017b04c58043c03f20379027680dba03f3106b08888195c02f6108504cf8262c23ea092300878278c27f20a2704df8279c13ca122b003b801d403f20d0d05d180c3c173e0f3f017880ba413a2025d014d841bc249e0a7105e1828bc096e0059070384b3a053709e304f3827942855025d84918195c021e111104c58278c27f20a2700bd8279c13ca08fd04f48293c14a2025d01bb80e14071a104507e080a3c051a0c7b013082d7418fe0c5b08458363c284601990823850841fee059d062382a1418b1025d84bb8293c2222065700bd8262c021e0b1b09418248c11fa11d701b780d4c069e03bd087d82b7411f20fa908d582ba411be0259851683f9203f31111032b805ec1316010f058d84a0c1246031701c780cac23ae036d014780a3404c20b5d01d180964149e035300fc828440c221133082e409660cae111100bd8043c071e036d04c580cac051a03a305ae80a3c04c211d7018b82c6c2506092304f384b3c03f20611010b407e61f8200310019807e412f60f3500e4c097404b100c783c5841ac210a099f03c6844440f0e065700bd8032c137e09e504f1827a40eea11ff029481e4413ce029b01ea829dc054a10a509f78262c021e0b1b0941810dc23ae036d01b780d3c09da0d79003a80d2c219a09d5096781d3c0e9202db018680c5c065601c907e0800c40066028f01238031c068e0f348276c26fc052e03190231c450c051d034b80658293c13ca09e304f481dd423fe078d088881e1c0cae017b03c8842140f16106b04df814a4053603d5015284fbc13ce10a50087810dc23ae035304bb80dbc069e036d04c582c6c25060a7704cf835e400ea10cd04ea81d3c0e9202db018680c5c03920fc10018800cc048e0bf1006380d1e06960346821bc29dc133e04ec8152c279413c609e908ff80a6c07aa0a77083584214133e06570888826fc086e02a500878248c08c604ed81bc80e3c1af20b9f016d8433208c71111032b805ec13ca09e304f4847fc13161085008782c6c2506042704918293c14ce0a7708eb80dbc06a613550297813cc08c604e5067d841740f4a0247003b812fe052e028c821bc0a6c07aa0a77083584214133e1111032b805ec137e09e7021b8475c259e0463082e8091c174e01c901e682e7c05b60e648231c13cc142206570209844cc2506035506a683b7c079a070b0230c118409a5043785338284407aa0a77083584214133e1111032b805ec137e08fd01bc80e34071e0ded05cf80b6c219a120904fe827e408c603cd0080801d417de095301cd80a341cb21171090d8091c16ba05f3092f84e94084705bf02eb40a9614ce0a1101ea829dc20d6108504cf844440cae017b04df823f4054a037901c680e3c173e02db08668482413fa046301e68040400ea0bef04a980e6c051a0e5908b88486c048e1077092f40a96149e0a6705088195c23ae03530212814bc09e6044d05bf833ec082202a1882e833b40799029b883584214133e1111032b805ec137e11bb018b80e3c0656031908eb80a6c149e0a63015082844054a035302128072409e60b7f0207c091c20b9035384f18279c13ca09e9028f8214410f60d448152c42140cae010f04918360406da007501e6800fc0e1604110a4040a8612ee065708428444402f611d704f18279c13ca08fd04f48429427de098b0087834241b0200310146800cc250603cd02118091c049e0437098e80076003a1318814dc0e3c0cae10850888805ec23ae0319019580c5c13c609e704f2823f413d212cf00e48091c049e0b5d010b8429427de098b00878342415ba0d81001883f0400661283013680f3408461319000e82fc2042f105d04f380e3c0cae111100bd8475c259e0329019080cac13ca08fd05088299c09e60413089984a0c18460d3701aa8099412a6107d05bf835341dbe142300cc810c4079a070d02b98085c02ea144b02e9407260642032b0888823f4051a0b5504a98262c04ca140b09418284422660cf7082e84cdc2845017b84f18279c13ca09e90974808f4214901758276835fc097e0da28065c1e1c0cae078b083581e34222209bf04f28278c13d2077508ff814a40f2208fd04ba8291414960a230532841a420ba00cd00ba82844081e108903a6818940c46074b09fc8032c02f603cd027e848a41f0e1085023281184133e0643094380b64126611bb04d5840f40646032b018d80724051a146d082f8028c1256098b04c08263c134e0b9b0832821fa02f709e309fc8195c20d6111104df80cec02f6108505d380404071a038f0146846ec12a606430816829dc08c610cc80bdc05ec0cad) (ReplayFast.packedGroup 3 0xffc29ec142608fd029a8183c051a0b5505878262c130e0981013284a4c04c21283092684194079a09fb04f9810540826105d019d82cb403fe09ab04b4818441d9605f3090d822541092044503d183d2417350611829a805ec137e09e304f38279411fa1423073184cdc0b0a13f905e782a140b2e0a4305e182984249d060f883584444137e099f05cf837b41a1a0a1300bd814ac0b7e12830132845ec15ba044c829ac0a6c0a6a08d082dfc2d7420d6099f0509826fc0a561065049181ebc0b7e11bb02ebc425407a905bf85098278c11fa13f9031f8289c150a142302cec06640ae7142102ce414ae16ba09bf04f1827ec13e60413082e8091c27f2))
def a2 : List (Nat × Nat) := [(14,0x45c12805401a007002a004), (62,0x4041fa0c105402140d0006), (99,0x7e83041780b805b82c014009c042810005c006), (101,0x2020fd060827410a006), (186,0xfd07a03041780bb05b82d410a034), (189,0x8503c81840b2006), (228,0x8b83700f805d02d015009801c), (252,0x7e83e01c00c105e02a413809904282000fe07103681a00cc04e01b00b8052006), (255,0xb805802a814809b03f81fa0f807803b81c00c105f82f01700b6054828013809904282000fe07903b01c40d006102c014009c03801b80b8052006), (267,0x2e20fd07c03801b80c105e027813809904282000fe06802a0140052006), (300,0x1ae0cf06082dc13e01e), (302,0x12907e83e01e00e004282000fe06802600e0052006), (331,0x6b82e016a0a004c822010a018), (333,0x19c09e04e021409c006), (336,0x5e01f00d405a02141000790340160082006), (338,0x35c18208501b00d0030006), (419,0x8b83d00f807503901900a8034), (421,0x1fa0cd06082f013808501a80a404a006), (425,0x1740b604e021406c006), (465,0x7c03801a80c806082d414009904a02200b0018), (519,0x1a8085030817409a006), (529,0x6e036c1b00d706a8310128054), (530,0xfd06082f01700b7054828013808501b80b8052006), (536,0xb604e021406c006), (539,0x7e83e01c00cd06082f01380850148094030006), (560,0x7a02f01700b5056825010a034), (561,0x2e0160078038010007f03b81c40d006102c0140060020), (562,0x17007e837019e0cd06202301000710340140098030), (607,0x94838010006102e01600a0020), (630,0x9483c01c008003f81dc0e20680308160060020), (661,0x17007e833c13209504282000e20680308174060006), (666,0x67030417e09c042813805c006), (697,0xec06e034019a08c0428130092045), (718,0x2900ec06e034019a0c804602140d00580280130092008), (735,0x5c02900fd078035c19e0bc05c02a414009c04c821410006d03401840ba05802700b8052006), (747,0x3b01780a904e0214058006)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f783848045608420f32801ac284c20ba1133032b805ec16ba04250130809b409e20a7b08358278c0bd6003509fc8093c022a136301e64045620ba056502f5844cc0cae09e704f2823f41a9a010301e080db4067e0f33068280014168e0031068581574124a096705d0833f4022a1278801ac15940bd60a13032b841ac26ca0fc301e6800141a9a010301de80f0400620923049284844093a0cfd023a82d0c11a1002d83c881e1c13ca09e304f481dd423fe078d08888195c02f6007d003480e3c0656078b0835826fc051a0b5d00658308c25060425014784a4c09e201f9019080c5c14f60a1302948091c1a7613f901e68289c26ca002d001a82a342116056102d181d241596069100fac475409b100358941844440cae017b04df823f42846060b0492806641cc601f500fb80db425f200350085810e419f605e50297850b2005b0a27032b834ec079a0a13047e84a240c76001302b8800b403321422810bc10c409e20a7b05098195c02f609e304f38279411fa140b05ad80a9422661065082e827e413e60247067682e9c1ce213f9067d819e415460b470297841bc053500338195841ac222209bf032b8308c25060431027880e3c14f60a1300bd823f408e600330a0580656054a113308328417413f20ba7024e400ce08620473054c827240656106b0888826fc0cae0c230941805ec051a0b5d0147809b41df204f1019080e3c062e0a7b0509823f4084a049d024f8043c1246065d059c80db41f82142300cc8398c208e109f09918065403ea025905f88085c00650425832b827f413f2045701e68040c1e16036d082e81056067e0f3280fcc01a40642032b01c780c5c00fa0a7b050981e3422220787032b805ec0196078b0835826fc13ca09e304f481dd423fe079104f3823f412be0a31051b828fc14ce0a6302a9815541df2028f01468308c214a029b094982d7425060cf30218807e42846092500cd806640b0a142102dc816cc159e02f1020a81b1c1f5e042504fc8115c08ba03cd07f8834ec15aa0429879984172084b0469053d8284c093a0e510087838dc0062003309aa81e8417e501f9832b8279413c609e908ff8279c214a0cf3053d8284c20d6057502dc816cc159e02f1020a81b1c03f204690332811741fe90415823982ad4284e0497021c8043c069f09230019407e620d609e504f1827a423fe02f1032b81b1c1fe20faf0393813041d1603cd00e0c34ec20b90069803e8284c0196078b083581e34222209bf04f28278c13d2077508ff814a40f0e079104f38343400d201c1018683e5412aa095904cd80bc405da03d502eb8114c0d2601f90518828fc14ce0a6302aa80a6c21020de9055d819e4069e04310234850e2069f09e304f38279413d210a508888195c02f6035709a1803dc25060b110174c15d41cb901f9806581e2c20d6078d0888826fc0f22078702948279413c609e903ba847fc00fa01c101868266c07aa05d703498114c14f60a25057183e5405da02f104ac8255417c2006906868195c02f609e700fc80ba4018e08cf01a782a1c1ae20a2d0a1c4031e14f604f1006340d3e11fa142305098195c13c609e704f2827a406ae034f02838142409f610a501b780f34290e03770a10800c407130005070d40d3e08a60a7b05098278c19f6108106f484f5408f606788174c1e440f1a078702948279413c609e903ba847fc0f16106b0888826fc0196007d06868070417c2030d04ac8266c1f2a02f10176807e407aa064109fc8175c0d06069303a681d2408a60a2504aa801a414f60a13047e828bc1d960d0307488508c06a60ea50174815441ee102e9882e8195c06ae08fd0a11829ec2222017b04f18279c13ca09e902ae812dc0a0e0509027d811b4214a0b1b01b780f341fe21487094180ddc0b821421001880b36000a05d280fcc0f5408a60a25053d844440cae017b04f18279c13ca09e9044d80a6c11a2087d042e8237c0a6a124b0528828ac1a060c7b02ae8236c18fe050901ab8363c16220ff70130845120383106b0888826fc1a1a0a7b05098195c02f609e3047e807fc0bae099b016c84f04059a0ae7018784fe405e202e905138070414ce050700fc8226c053608d1043e8217411be053508d3825dc14560bb7025b8340c19820cbf02ae80d3c151a046f046d8263401da134b00268508c1636036f004e810a4263e092506594070613c613f90513829ec14261111032b805ec137e09e704f2823f413d210a504c58070403f2089b014d8234410fa085d046f828ac176e0d03060382a3411b614230679803dc124a148701bb80e340062142109928097603ee028c80fcc278c27f20a2704f380e220383111104c58278c27f20a27053d8195c02f609bf04f3823f414620a3f053180a6c20de124f068184b3c06ae0cf3007b82c44070a0b1b072e84a0c0aea05850a11824941cc5006984f28278c13d2077508ff81e440f16106b03c684444137e0d0d003e829ec01960787032b814a413ce099f06f680c3c173e02f100fc842941316010f049183964250601ff02eb80b6427f2025d05138070414620a3f05318154c0aaa029b083783ecc1706124f02cc812dc097200690242811b415060f0308de80f32038309e30835807fc0bae02d909fc8289c14f60a1304f38070407130a8508378290c145a0a2f0927407fe05b6069709fc4070613c609e704f2827a4214a0923032b8043c2222098b08358267c14f6017b04df823f41136029b0468821f410ba08df029a825dc145604b706818330400d2048b046d8157406ae11d7009b84d2c1622037701c080e34196600dd0130800c4051a093500e0825e4013a09a50663407e620d609e504f1827a423fe111104df8267c061e02e905cf8195c1bda0d0d053d805ec14ce050700fc803cc06ae11d701c280e3403fe055d04c683d6c1cb20b11094184a4c0b7e029b07778234203ff09e504f1827a423fe106b0888826fc1a1a0a6702838267c0cae0ded05cf80c3c05d201f90212805ec23ae038d01c280e0407120357007980bc403fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x140b006383dac19f601430177802bc2666047500ca84a0a005b00cb0218807e400d20321019580e3c062e031f003e8284c0f1a111103c38195c02f6078b0835826fc13ca09e304f481dd423fe052903c8823f41df2028f01468308c16ba128300198085c005a105d0899800d42846092500cc8508403ee03cd008180db40062033f0002c00141e65) (ReplayFast.packedGroup 1 0x16c44440f0e065700bd8032c13ca09e304f481dd423fe078b0835814a40f2208fd0218813c4005a094504ac8262c131a))))
def a3 : List (Nat × Nat) := [(2,0xf406e035c1aa0c402a00d4032015), (22,0x5f82f012e08083f41c00c105802a414008804281a006c006), (52,0x5c02020fd06082140d0006), (99,0x3f41820bc05b82a414009c042810005c006), (138,0x7a03701ae0d506202d410a054), (224,0x2f00f806a021410007903400d4032006), (250,0x3d01d40e607202f01700b705a8290144034), (251,0x7e83701ae0d506202d410a054), (252,0x4041fa0c105082140d0006), (255,0x1fa0ed04301c40da006), (302,0x2c00e004001840b00550280114040015), (358,0xf406e03541a40c402a00d4032015), (372,0xee06b834019e0c904701fc0c205f), (423,0x8c02600b00380148080032016), (452,0x6202b415208804280d4032015), (522,0xdc06b835418809403c81d40a8035), (532,0x7a03701ae0c404a02140a8006)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x875042383fcc1fde146500868041c021600fd0458803b41166088b046280aec117202b7019f822fc137a12e90a2b810ac08e2036b07478044c1452130302c3809d423d2144d08dc80e2414b20e6300d580e140642035301868430c115e0c2101b98109c11860f5b02128263404960249012381c64119208bb060b81a5c0df6141f071781d52084f0a8902da8165c152e08bb08af80b4c0ee608c88212c28a4117e088b0974810ac08e20893043a8211c1fe608c307ad851c40492024705778232411760a37083940cfe08e21041019f828f408430459024e40f061122089308ef831cc10ea0873063f848ec23f608f6813ac224c10ea084707f983fbc01da08b302388042c1116042b051484c0c28ca08c5008380434057608b9015b826f401fa08b100898232c04ea0385019080d4c077b0d0d0457409d611260875042383fcc1fde00ed0459839bc118208cb01aa811c40216088b0215828a4260605870a3282314020e010d015d822e4056e09bd0974803f41162145707478044c11fe08910439822dc108a14470a08850dc197e03bd01f080e3c06520353045780bbc1e3e013b0999809d426ae131b058083dfc282608be81a9c4ba41fe6035281dec2314137a0847043a8224c061e0d0d0178822bc232a053f029e8514206d7088b027f8211c10ea089307f780aec117202b704de83fcc01da08b30a2b810ac08e2146502028268425d2038d014f80cac06e608bd051484c0c288e141101c48426c1a1a08af01a9c460424220aa901a980dac20ad03898459813fc108e08750449847a4289a1450815dc222c01da08b3021585194080a09a109748224c10ea084707f9843b423c211f1045e82304118609b1013182634051e02a3019580dcc0576118905f58160416f608ae81b9c2b9c061e13bf046580bd4230a08ae81a9c10ac08e2035301b2c1cc40e5e0aef091b8139409ce0a3d099f40d4e0856047101b9819e41672072d09818479409cd033f821584cac20920b390a2040cd614ea1209029081144166210ae8120c4ba40482088e8196c276c05cb09cf082740aa609d60a07027440a9e0d1a069905f040a66174e0101077040a561376140d09fc409b6137a09bf02c9816a41781024f84f180b4c05ae0217808184fe203f3033501988174202070a2709684032e13d209e704f283fec057602b708a04031e13c6024901268417426ca13f8803ec267c227d006984f18279c13ca09e9014d8226c10fa085d062b8237c149e0a51063d83124006b0c7f07fc8363c1fee0c47073983162003709e304f2823f413d2078b03c881e340f0e07750294841ac222211ff04df8195c0196017b001680aec057202b7015480ac4210a1423050981b34079a003504c58040c0036007d08ad84a0c224613f900ca8039c147e0a330543807e400d2095504cb82684018e043107c880ddc071a0031071083be41cd90069853d844440cae017b0835826fc11fa11a506e780c441dba0069014d80bc40a6a0f3705278340c096e038101c680d4c08de028f01e184fc203f3111104c58195c02f609e504f1827a423fe038f019583e44051e0ef9021884a4c0536052f06964039e13c608fd0a118448c27f2111104c58279c13ca09e909d0844dc20ba0003074e401f60f1a111103c881e1c13ca09e304f481dd423fe078b0835826fc01960657001680aec057208fd015b8508c006a098b084281b34079a0a7b050980ac40552052904f380d94065a033b082e807e400fa0a3f0531815542742049509418114c18460643015380cac13360edd00348039c08620beb0a1c401f60a52078b08358032c0f0e0657001680ae4210a08fd015b8508c057606cd01e680cec20ba01f902b280cfc065a036503c881e3413ca09e304f481dd423fe001b0888826fc006a010304c5829ec1426017b003e844a427720e7102a8810c4049e021704cb8266c006203d502eb80a54246a068303a68467427f605eb023680986275205d88127c4444131602b908428284c11fa02b70a1180aec137e09e704f2827a4150e00e709d080a9c18461282810bc23f420d602b70a11841740aca02b908428284c056202a9015d8444402f609bf04f28278c13d211ff003480cac233a028f077c80a341c4e05eb094980a6c16ba0a3308a382d7c1a3901f984f1807fc032a116509fc400c61426095504cd800c4071203d480cac278c03fe02d902eb401a61b9e006901884039e11fa02b70a118159405721085050980aec02f609e704f2827a4150e0bab09d0815e423261282803ec23f420d602b70a1180ae405761085036680f340676105d02b280cfc065a111104c58284c056202a900bd826fc13c609f902298117c0c86099b003e84a0c22460e27079984fe4150e02d90499840742682032b06e78469a00fb106b015c8421408a6064304cd8117c057606cd01e680cec20ba032d08888262c14f6017b04df8308c052a02990195801f405b20933060083b7416a200c706a3810c200fb106b015c8421408a6064304cd827d411fa02b70a1181594142602b101548278c27f210d7030e82a340d2e0bab05218168c1b9e031102d5801a605ca11a6800dc195c20d602b9015d842140d9a03cd0888826fc11fa02b70a11800d40206098b050980ac40552017b04f18299c0a0e110f04fe827e408a6045f0321801a406ca032d019d80cfc20ba05f9084782c341fae0f4d08a38113c0c4213f905438176c0036028d049984a0c2682117d08d3401a614ce111104c5823f42846065700bd8456c2506121b08a5817cc0862044f07c88109c071a0ef9014d400d6210a06cd01e6829ec14261111032b805ec11fa140b05338141c221e116704fc8417420ca044d019d84a0c0066115b04c6833ec22d2117a8019c421411fa140b02838299c0d9a03cd053d8284c01ce00fd08b6810c2005b078d088881e1c0cae017b04f28278c13d2077508ff814a40f2208fd003e801a4071e002d01ab833cc06e60d4d0a0580f340e1612288016c07e400d2031d01c780f8400fa0a7b050981e340059) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc6106208401412da09710683409d6116e0c510626831241ff2087504228211c10e60c81061d83d5c18be0c3f04488224c18ca0bad062083fdc18c20c47063a84b9418960971052583172047b12e9011e8222a025f015f00ad804bc14f6011383c08337a021b0847043a8224c1fde0ff30a328043401fa00ed00838044c1d1e010b0462822c41166088b015d80dac28ae12e9045c826f4056e033f045f809d4117a0373019080d4c28c608c108128398c1286038904658109604e2124881c4c22cc108e08750449847a423c6145081a9c222c11260875042383fcc116614570215811c41122087304228230c27fa098d0a3483904051e08cb0460809a415fe0fd108f2831fc26060dd307f1409d61126) (ReplayFast.packedGroup 0 0x15dc292425ca))))
def a4 : List (Nat × Nat) := [(13,0x10107e830410a006), (22,0x2020fd06082140d0006), (24,0x2300c4054827013008503881600700350188080032006), (25,0x1fa0e8060827010a07901c80a0030006), (26,0x33b15a41b40ce05d02881380920270108044012), (52,0xce04e021409c006), (62,0x1e00e003f81e40e206102c013c052020), (99,0x5a829011008503e81840ba006), (101,0x3841aa0c904281e40e2069), (115,0x3a01c00d7068022010a08003a01a40b005002400d4032006), (129,0x1d80e106a833410a04c), (134,0x2b015208403c810407202c), (137,0x7f83841820bc05c02dc1600a0), (151,0x14007f83841700b7054828010004101f00e0060020), (202,0xfd05e02a413808503881b409a006), (252,0x6e03601aa0c404a01f40f2075), (267,0x3b01c20d50430214098006), (286,0xac03c81840b202c), (288,0xfc03e01e40b2049), (295,0x3841aa08503e81c40da006), (304,0x3d01d40e607203701b00d706a8310144054), (310,0x8003841b80d8068033c1960c906202200e2051), (314,0xddc0ba056027807402c), (330,0x14c06602180d806102a812405a006), (332,0x7c02a010007903401600aa03501800a4048008), (339,0x170076833415a08003881a00a0041), (340,0x3d817c0b805b82c810e036), (349,0x1bb8b7857d05d82b014409e02100e8058022), (370,0x1d807c03a81c80da06a0330130058005), (406,0x1d807c03b81d40da06a0330130058005), (410,0x7e83b016a0ad0548130058004), (434,0x3e41d20b805b82d41520a604c825811008703c80d8050018), (478,0x2e00f005702b010007f03881a00a002c), (480,0xad20ba056027813802c), (528,0x7282e016a0b00548298110028), (530,0x3c019c07f03c81c40d0057027811806000e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa690238811a408220a7d0335817bc11260875042383fec04ea08f907a883fbc21d6042d0687815f4116608af009a8100c0a1e0511027f830a4116212e908fe823240666011d01fd82e3407060f7501b88232c06b603590229c18c40bc904038449821d4152a05ef0423819ac1fde057d09db8343c115e0411053e83fec21d608b3086f810b414d204710234830141a260453071f828141b9a09890492803ac0f8210fd049a84f141192145d09eb8100c2035046983358224c10ea084707fd811dc1fde0469086f411de245e06428238c10440cd605ef0449821d4108e0ffb054a822d408f6050708878114c163e09fd04fc848640b1d045385348437c0f7e0d128107c104414fa066b0534817bc11260875042383fec152a057f07aa84edc041e08b5023d81e6c0a0e110f03df81f640aae120304fe8132c156613088107c224c10ea0a9502f78211c0cd6057f09db83fec1eaa115309748104414fa0a690a0e8114c1fde10eb0459811a4041e0cd5060284c4c0a1e04ff073b847f4116207d9046484a6c171212a70465411a60a0e07b706894083e08220a7d03358224c10ea084707fd8114c1fde10eb04598343c085a141d054a817bc0afe13b708a9829a408d2020f0238822f40c5e0a29098a8515423860a43023b80d6c278a0d5103c98194a08e308af04ca804d425d20a69049e811c4119602fd01ab80fbc256a0c0308e480df41ada02f901b7411c6127a0995054a8122a08d30d0f04578265408220a7d03358224c10ea084707fd843ac116601350a0e82a5408e2093d02348232c0917077d07c0837f421190469817e811a208e308af0459822f414520d5b0a2a81ac41196046981f78472c1c2904538a0e8224c10ea0a9502f78211c0cd6057f09db83fec1eaa0411053e829a40c8613e50917827dc1236091900c2811a4286608bc8208c17bc11260875042383fec08220471024e8507409160453058f815fc0c861155091783d5400a6091903ed811a2093b066b02f78224c10ea084707fd82a54118e049f03c98143c0f5a07e5039a84ca40bc605908229c11c40822141d024582c7c0c86005302294122e25d204710a0e819ac14d205ef054a8463c21be08b303d581f940fd202c303f0847e4171211fd04588232c1192129b0953411c60cd60a690449821d4108e0ffb054a822d408f6050703d681f94240a0d1307f74114e082208ff048f82c7c22aa045e8208c19ac152a08af06878122c163e08cb03218455411660057024e811ec01d2049f0208811c408a50411854a819ac115e048b04658343c163e1155045981274093e047b00748190c245e0057048f829a40bde0893043a8211c1ff604330007811d420f20411045f4127e0cd605ef0449821d4108e0ffb054a8231c0f26139b028783e3c0e6a07ab06cb411ee14fa0893043a8211c1ff608b503cd8141c2181045384578343c163e11550459803cc0c86005703358122c11960a6902f7848bc133a0137023d8114a093b08af068782c7c0c86091f0534817bc11260875042383fec04ea08f907a881eb40fca127d09028447c2482123f09d08164411620507000c830a422e608bf0066815fc067608b5095783dd209170a7d07c081fac17a50453847f8247c192e099d04598380c06ae0e310229411ee115e08b304a2824fc12761261045e845fc26c104718335817fc11260875042383fec152a057f08a9811c41ea90475821984f820823099d0335817fc11260875042383fec11660a9504fd810440b1e1177045881f9c0fd2033b08848232c06ae013701f7834fc24f6037901c080204017f00bf006e4117e11fe0b1f0917829f40cd60a6902ff8224c10ea084707fd822cc152a0939022f8489427c604330007822c40a1e10790225822fc13e609f904fd80cec1486058f02ca815d40af608bd023a81f6c0fca117705c48232c180603ef01be834fa08eb0a7d033584c4c096a10d88234c4ba40bfe06430449821d4108e0ffb0459822bc026a0a950487811a40afe046f0335829f41eaa115309db8061413ee09fd045e818bc1b8a047109898436425760abf056180134087208cb02a781df408e70a8103b6411c625d20a6902ff822cc0fca07e905c4801341195046f8534817fc11260875042383fec132a08b3054a8229423a612c708e38114a08d3090f0449821d4108e0ffb0459804d4132a08c108138061c03220dbd02c883d5401be0e5b04524117e0c86093904f1822cc192e0ca109168385408a504578974829a40bfe064304f1822cc0cd60893043a8211c1fe6045d07aa8395422820b870891827ec117e1213022f8115c0bc6044b071f82474131204ff064e832e41d5608b0822fc190c13c608b30318844b41196091d070b411760c8609e3045982a4412420ca1070a8232c0efa0f81040b82f9208af0a6902ff8190c13c608b30449821d4108e0ff304fb815842866121302268247c133a0ca1065c83854131a045385c48232a089b0565045f829a411260875042383fcc13ee1433053e82a44148612e904f1822cc0cd61091098984aec11620d41025980cec08720e1501c083dd2087308cb0215c1df40ecd0427802b8019c26250389853d81b3409f60fef06e682c1a01ef094d04a5803dc16e10373853582a440bfa0df8811bc4ba4046e088a811fc29f414f608c50202822d20467094f04a5801d4114902298114808fc047202330460822e4161608be81b5c211c10ea0893032183fbc108a0d9f09c080f0206a70107008682292045b12e901168319a067f015904d18056a04eb087504228211c10e60c81061d82244116e089306288313418920ff90622823dc18c60c71013a825cc12d6096f07ac8317418960c4707fb8310c18820c61015dc31d418de0a450634409d6116e0c510626831241ff2087504228211c10e60c81061d83d5c18be0c3f04488224c04ea0a4f05228294418ca0bad062083fdc18c20c4706378312c1de20c68813ac2244112608b706288313418920ff90622823dc18c60c71043a82114108e0873064080aec04e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x989007180e0c06ee038105c683a1c006d0015854a8224c10ea084707fd817bc14d2066b01ac8190c06e20275047c83d440822042d06148100c115e020f0974811c414fa13e5045984244116200e30234827cc13f209fb02098290c28661173021384c4c0b1e08bf049f826bc0966045d019d8005408f608cb009b83dd40702038709f88357c07de0275047c83d44185208cb07ba80f8c07060357009b8038c10e60845022f82324171a0e83096a82be4023609c704eb8207c1829047b853e819ac1f02081705e94117e026e0f788216c143c257609f9071f4100e06b206430534829f411260875042383fec082213e504598017c08e2066b0848822c401c6020f022f40dc6123a0921088540d66152a) (ReplayFast.packedGroup 1 0x2b08f907a8810b4002a0c29023a8112c25d2035701f78046c1eea0333019d81f0c1192020f888c822fa0237))))
def a5 : List (Nat × Nat) := [(10,0x6ef07883841b00d7064830016c0ac054828013209604402140fe04902080f806e03501600a0010007), (95,0x26c0b603b00f807a03801b80d404c025), (123,0x8c02600f205802b80dc03200d), (263,0xfd07a03841920ac04c82140a802c), (276,0x6682b01100870308164058019), (278,0x5922be81e40b2057), (281,0x9402b015006801c00b004800d), (283,0xac03c81640aa02c), (287,0x1620ac05482040f202c), (314,0x1bb815802c), (349,0x1740b4a57d051008803c01c), (415,0xa0030010004101d80e0060020), (425,0x15808403c810407202c), (428,0xf1070835c1920ac054826410802c), (437,0x15809e04e00b000c004), (441,0xf907083241820a904902280c0040), (452,0x1e20e8068030416a0a9051028012408c04502200d2028), (513,0x3c41c20d706482b015209903c80bc058008), (520,0xf1070835c1920ac0548264058029), (531,0x3c41920a905200dc04e007), (533,0x7f83d81e20ee070837817c07e), (534,0x1f20f1070832415209904b022010a028), (540,0xf607883b81c20de05f02b00fc02c), (550,0x7b03c41c20de064831416c0af05602a414809904281e408203801600a004c016), (553,0x7f83d81c20d806b831812c056), (555,0x7883841ae0c905b02bc1580a9052026410a079023010407002c013005801c00c), (558,0x3c41d00e106b832416c0af056026410a0790248118082038016009802c00e), (559,0x3e018008003f81f40f207402c010406e035), (564,0x3c41ae0d006483041580a9050026408202c), (567,0x1e20e106b832418c0c005b02b015009903c810407002f0160058010007), (568,0xf1070835c1920ac054826408002c), (569,0x8003fc1ec0ee06f02fc17607e), (570,0xd806b828013209404400dc02e007), (571,0x1e20d706483041580a904c821408202c), (573,0xff07883841ae0c905782a4132049)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa950201828741436084104278376412c2099d04cc8264c133e0b2104238212c1b56050b071682fe4204603810216c19540d921307025d40e06133e13f3039a81a9c0825012b843681e4c0be20a4d0523827ac252a0a69054a8100c02c60a1d050c8294c10820cd101c082c54199e02bd024d81bac158e0411042783c04108e0e1f0716821bc17f204a500958149c0a160735038e8104e0e2213788208c14040e6a0733038e81c4407f3070107f840e0610da079302f882934148e09eb094a829a4152a040300b58058c14720961053c829cc00fe084705a0800e4109e050107c981cd4169608530391821c401070e9908ac400560be20a4d0523827ac14d20a950201842b4252a016700b18210424aa12e901c08020c07f202c501618333c21ba0377058a8163c22a6109b053c8325c002a0cd307808213c004211e681fcc2934148e09eb094a829a4152a040300d58058c1fce007704258258412ba0b1509988333c0312018501f14020e070205f105268291c13d60a69054a8100c215a129501d98059c02c6084100888043c020200f300418041c109e144505908416c085e079b053f82fdc1b52086f05768155c1b260871042380fe42156012d075482d041ac60b630047801ea070312e902f882934148e09eb053482a54080610ad094a806ac02ce0841092a83e040702087100888043c01e60083008380ddc288a0b21021781e6c1ede0d9107a78217a08070a7d07d040e0602ce0f81043880ddc0586016304f582104149a0a47092a80e041fce018900c28212c07c713af059f40e3621ce109901c3c267c00ed038180d58059c02c60a69097482a541f02087101bb80b0c00ee096104ae84cc416290377854a829a413d60ccf086e82c5425ea0a73053f82d0406e30c03042a40086152a0a69066782c5414fa084104f5829cc168210ad086e817fc26ce010f053f821541312035b02c8836b40b1e0a4d05238495412720053053c8211c12c207bb03dc80dc402c60205064b83c0419a60021000780044109e144505a2813bc25ea145f092c84f3c136210ab099a8306419b609330809842f206e310dd02ff82a54199e084104f584d9c14d20b15053e842b4021e0a7f042a8262406b6059103dd8102414e60b4106d682934148e1255049c8014c14f2084704b084ba41f620857041f8287414360a19052a8287c14a612210911838c4245a143500ac82fec19b6109b0828804e4288a0121042781dc409de0c690612831b418720c71061b823d4186a0c4106468319418660ff906248313418b60371003f8026401160c8306428322418560c910616830bc19260c3104e28270c191e0c8b03248321a06e3093900298329c1b660cd308c182d1206b709eb042082934148e1255053982d0412720a7d08568014c14fe0855053c8211c12c20a95036b8396c02c6122109118336c213610bd049982d24135a09b708e082cfa06b30c2904508221c1146086d0435840e206770965000180b3a02fb017d00b684374066705ff02c740b3e112e084f01dc8213410f20d74815ac087415f902af849284cda041305ff072a4064e115208a7045681e6c14fe1036808dc0b3c251500678452809d411f211cf04cf822d427be079b0729400660222010f06894005625d2001504528211c10ea0893031883e04003202c3049382064102608170884822bc00ce064307f7847f42032118d0464822cc06b60ef28033c0054114a0f81000c8205c22120ea704578162c0f7e09270161829a40bde0893043a8211c1ff608ff058f827ec2432044b057a80444086608b309d5822f41b7e046f045a400661f0205ef03be82a5414d2063103298096c25d2001504528224c10ea084707fd809d411f2125909d082e1c0b2210df045f822f40afe0b1f04d88190c0ad6056904fd81584123e093b045d80064115e0ea700298019c0896044f008781f4c0fa207d5008d822cc09e612c10394822d4116213f7020480cec23360ff105ba80824139602af015a842c421f1011b84528043c163e06430029822f41276091f04d884ba414d20275047c81ed408ea128f09d884524194602af015a822c4216210f9027e80d4424ae08b48033c2c7c0c8608a50029822f41276091f04d8809d411f2043302178178c19460ca70459842c41e720ee9015780ae4056a13f7063c4006611260875042383fec0bde0b87045e82a5421be0b1f0321824ec0b22057f07c081df4002a08a50534829cc0d560bd309f980ae40fa21205022584454022204330942822ca002b0a6902f78224c10ea084707fd82a540cd60a7d0208811c406b2064309f284244116608b1007180064002a08cb031883e0400ce0e27092c8164413fa09fb02138436408ea044d05e98178c0fa2044a8033c0064002a08cb01ac8190c1242047b0201822ba003303590208819ac0bde0893043a8211c1ff60a95046381e4c0a1e12bb021681cd413fa05e302ca4005606b206430534829f411260875042383fec082213e504598005400be047104ca819ac212208b1007182a5408d2040304a98242c24c100158534829f411260875042383fec0822035909f2822cc08e20137033584244116200e303218278c0bde0a95013a823e41ea208af000a8389c170e059104fe827ec117a057f021384aec08ea093b06148115c06ae094b070140056115e066b053e8104406b210910458829a411260875042383fec27ca08b303218278c08e205ef054a809d411f20f510490800540032006709db827f413ee0565021384aec22e608bf0973830a4046e033b07ba4019e002a066b02f78178c00ce08c703c98143c0e690067800a8177c06b2064302ba822f4127601930534829f411260875042383fec082213e504598006408e2066b0848822c401c60a950234817bc25d203ef022e8019c180a050f02208046c1eea045f01c6823240f12117504c684f9a02370333019d8232422a208be800ac0d640c8609210534829f411260875042383fec082213e50459811c4026e066b0848822c4152a046902f78005404e9) (ReplayFast.packedGroup 3 0x68c4d7410a6130702248055c01a205e107768152417760801025d411ee10da09eb037d84f6410a60f83082d82c8208d30a1f050e8366c10da079302f882934148e09eb053482a54080610ad094a8115c0e2e132d08558404408d1047184208197c0caa0ff104f581b3c0d3e100b035082d041b6e0871009d8050c169a0b208237c19ec0cfe10af0499826d418390469842c82a54143a0a19050f8366c08ae0b89022ec08bc266e05a1017d4115e10de0a55052984bb410e1044d854a8287414aa0a1f0529829e40cfa0f4106cd81fec0ffa0f8106f04112e108e0a79033e84bba08830501037983a520867086d03c9817c4149a0a4704f584a5414d2))
def a6 : List (Nat × Nat) := [(10,0x5041e20e106b826411608403c809801c004), (12,0xd7064828013208804381e4072029), (16,0x1e20e104c822c1080790308120032004), (51,0x7082dc15e0ac054026406202c), (65,0x26c0f906b82e016c0a004c82200fe07601c00dc05e007), (104,0xfe07c83dc1e40f107703981c20d806b83041740b805b02cc1600aa054028013c09904a023811608601c8098042018), (141,0x1f80ce06602000fa07403581700a004f026811808800e), (149,0x14107883841ae09904582100f006901c00a404c007), (190,0x1d00e1068026411008402a813408a004), (201,0x78838415009903f010006c028), (260,0x7883841920c40548264110048), (343,0xa403200d006102a8134092019), (346,0x5b021006c004), (359,0xb404200d0024004), (409,0x7403841a00c90620264110048), (413,0x16808402a806402a004), (428,0x1f008403c0108024004), (429,0xf107483841920b104c822c10807901c0080010004), (440,0x12e06002b811607f02780bc04c00e), (443,0x9703c41c20d704c822c10807f024009801c004), (448,0x2000f907883a01b00d706802e015e0ad05101e0062029), (451,0x9402a00e206801c00a404c008), (454,0x2500f005402100f20380148098010004), (497,0x7883841ae0c6057821810804e), (508,0x3e41ea0f2075039816a0a2), (513,0x1e20d0054828013208b), (520,0x2000f907503a01b00d705a8288132078), (521,0x4001f20f707883a01cc0d706802b4144070), (534,0xf907883b41d20b605802bc1540a8047021805c026), (537,0x9403c41c20d705a026411608403c01a0052026), (544,0x4001f20f306b82d4132078), (549,0xf107582d411602c), (550,0x3f01f20f107703ac1c20d7056826411602d), (555,0x7f03f01f608b), (558,0x2900ec06a03401940c806202301160680308154092008), (564,0x14807e03c41dc0ec07583901c20d706402d413208b04201e00d0004), (567,0x2980f107683ac10807d02a812405a004), (568,0x12e08003e41e40f107783a413208b04200c0052007), (573,0x4a02000fd07883601ae0b5054026411608403c01a0052007)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab5017b818d40cee0db70059821c40f2e014300a6807f6011e0d8707ca807b607ce086e80ddc27ac10820a4d052384954002a1099086e817fc199e105308568122c0582016304b0801dc00f600ff04278140c0a6a0b45029782cfc1a9e0a91018f8081414d20857041f8286c14320a1f042a84a5c020a086d01bb84ca408861243091e8164c0b6e05b9066e81064220e0635064b8158c10e2018f01f980bc41f2a030f00dd82744137e0583043780b54059602d709938167c1992061900f680cbc03f9052f8667829a413d6018b02978325c252e0cd3000884ca20a6b10ad06678437420a605ff054880054213201630534827ac10820a4d05238495425ea052f042a84a5c020a0f830994810bc2889052f84d982584063e016704f5829dc14e2084705a080bcc0a5303130258c023c0165048b8856803fc109e0ccf086e8414c12c205ff0548800542132031f00b1829a413d6084105268291c24aa0a1d050f8122c0b220b45097a815ec0afe0c9706698489423ce14450012813bc2582038d043683e4c0e420bed03c281e640e6e087104378115c0de6070102648373c1fe204e7027480b5c1b360493825884c2a01ff0ccf086e8414c0bfe0a91000a8426402ce016304f582104149a0a47092a803fc092604910537829ec14ea048902c882d0410aa0847007c83c0c0572086d01bb82d1425ea11530677840cc192e134f0a228334c0a1307210272403fe199e10dd0829825840bfe0a91000a8426402c60a6904f582104149a0a47092a8376421ce02c104368164406ee0b4508a98325c19a60509053b8142c108e0445007f83c020a1310dd0548827ac002a0ccf08298258402c60dd90873817fc213202c102c880ddc168a12f504368059c148e0841042a84e1c1e020847053682d0418061033084d813fe288a04f1827b82fb206ef086d04f582104149a0a47092a80644192e0cd300088005c265204f70a224005602c60a690526827ac148e0a950201842b4252a0377042780054199e0b15053c829fc108e04b389c383c02002b0a69054a8100c06ee084f00b182934148e09eb085684a5410821255000a82d1409e20dd90668812cc058602bd00c3821b4192e0793066980044002e1445027b81124088a0733039a843fc1472071f038981bfc093606eb027dc2b1c1fe104f185268291c13d61295054a829a412c2099d04c982c541642084b066781e6c27be0187042981366002e0c968259c42b40356016304f582104149a0a47092a817fc0c0a0433042c8378c12ba0dd881bbc27ac002a0b4505268291c14d20a950201842b4252a01ab04208495414360a19050f812cc06ee05ff02fb81814089a0859085582ecc1e9e0187059f850dc02ee05a30322816d40b720abd07f440dde096609eb000a82d14149a0a47053482a54080610ad094a8058c10ae083901bb8333c21ba048b058a8199c12c20a7f01ac84a5c00ed0377825980ddc13d6001505a282934148e0a69054a8100c215a129501c1806ac10821255050d82864143e0187064b8334c0022001708f384714288a0a39027782bb421560223017d82ecc1bc60f4f0a1b826f413760b3f00bb838ec0b4605a104388185c0d0e086f026c8132c0caa06c90a274136610ae083906a480d6209970a9503c981bac201a06a5025bc1cf4096b06f307f8412ce06ee09eb000a82d14149a0a47053482a54080610ad094a8210424aa0cd102198122c0586018704368325c0f260501000b81ccc0e6a1445024fc1bcc0e02049d838f83fc2091709eb042082934148e049f092a40dde13d6001505a282934148e0a69054a8100c215a129504208495406ee048b0668810cc093a049f8667843740b220191064b8334c002211e6824ec2934148e09eb094a82a5414d202c300c3821b4192e079302808334c0022049b051c8111208670857041c810ca09170377054d82934148e09eb053482a54080610ad094a806ac14320a1f0245817fc0bee060502268216421561011024e4122e02c60a69054a8100c215a0a4d0523827ac252a044b04cc801dc0a060377054d80054168a01ab04208495414320a1f02458061c192e0025066983dbc08920417085584044044602fb024ec2ecc0b41048b84f580054168a0a4d0523829a4152a0403085684a5410821255066784374162a0a7f042a84a5c020a086d09948199c19ba059100c88325a06ef0a69054a8100c215a044b04cc82a74154209eb000a82d14149a0a47094a8074c0356016304208404c0cf6086f01bb801dc0a06044d02458333c21ba0b15053f81b5c0db61297006882ccc10d9048b828182a74154208410809821bc089601d304f582934148e125500c3811bc192e086100128334c15d5044d82ff817dc0c0a02fb042c40dde14d20a950201842b410ae083901bb810ce0bfe0601042c80b0c06b10377866882a74154208410809821bc0cf6044b054d827ac002a0b4505268291c14d20a950201842b4252a01d3092a8215c107200d101bb80d6405860ccf0870848f40322115c81bbc33441536001505268291c13d60a69054a8100c215a12950420849540f260501038181ccc1c6a02c3051c84384279e123d03de804ae19a60c968068c19ec153610ab0882811bc199e058f086e4005614d20a950201842b402ce09eb042082934148e125502f88005410da07930068833440256051307c982d2c10a6087100748039406ee0b21042780af414fe131709bb8104201a30015043681e4c0be20a69054a8100c215a01d300b38058c13d6084105268291c24aa0a5302198140408f6086f006881ccc08220f9305a581c0c089608530438842ac1f060377023782c841dda137b00abc49a40a9100d184f582104149a0a47092a8058c14d20a950201842b40be20015043681e4c0866047b0437811040a02129500e9806ac02ce0a1d050d8294c0cce065f032a821641fe2044b04cc801dc1bb2007b001f811c4089a0469036b819ec08de10af0430824cc136a0417099681c0c183204d3026a81c840e2e00290096803440a49) (ReplayFast.packedGroup 2 0x2c1003b801ec0a06053505a2814bc167e01bb053b829c4108e0b410102803c4020a010f0a22821b406ee079702db816e405ee063506db802cc10e2014300fe4081613d60ccf0829829c416820a770423817fc0582016304b0801dc00f6050305a2814bc167e0a91018f8059c14d20a4d050d8287c23ce0cdd064b84bfc0af2059302db816e4154e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa1b050f80bbc05ee109b00a1c18d40b6900ff86678437420a6096102ff82a44002a1099018f8059c02c60a6904f582104149a0a47092a8286c143e10ad007f8213c0916) (ReplayFast.packedGroup 0 0xddc27ac167e))))
def a7 : List (Nat × Nat) := [(10,0x141078838413208b042009801c004), (104,0x14c07883b41d60e806c03501a009904201f405a004), (127,0x5041c20a804c822c1080480130038010004), (149,0x28209904b82181080460130038010007), (161,0x7f83b81c20d0067832811c04e), (171,0x3f81820bf05d02d815c09e), (221,0xe1068022c108071037813805e004), (246,0xfc04582040fe071), (537,0x70836413208b04201a4052004), (550,0xa403841b20cc04c822c0d0008), (585,0x3bc1cc0bf054029c10c026), (590,0x3e41ee0f2075039016e0a2), (591,0x3e41ee0f507502dc16a0a2), (600,0x25c0ae03701b406002f016809804a00e), (601,0x2500c0054021810803501680a404c008), (602,0x3e41ea0ea073039016a0a2), (603,0x4001f20f607503a01cc0e406c02e016a0a2), (613,0x1f20f107503a01c80e106c033c1700b705a82c0144070), (620,0x141043015c08c0370130038010007), (632,0x7f83e41d00e106c02dc132078), (637,0x1e40ef07683981c80a2), (639,0x7f83e41d00e106c028813809904201e006c004), (644,0x7c835c17c0b805b829812c036), (660,0x2e012e07802b80e206e034014006002f016809804a00e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa69042b820e40ce60499015f8163c15660b85022d8140c0622095104df849441372009f005182e1c215e0123005582d1419b611c102c1821c406b2117501aa82f9a0a0709eb020280ffc26a20f19043640afe213209bd015b80c440a06086c8155c0254213209eb042082934148e1255000a8246c121a031f00d5829a410b2055504de821b40c0202ab085683e8c0a6a050f04b0829ec14ea0b41042a8211c0376005f01658511406260311015f8140e07e604b385f68426a05570095084c82164137a09eb042082934148e1255000a8246c121a031f00d5828741436099f00298015c00ba02bd0425851140336019d00c08218405560e85025d812f410e2052d01788215407e613b28155c27ac14da0a710423821540596030d020580ffc26a210b5066d4086e10960a1d050d83a14097a0871029682b9c032f03f3042a4025613d6084105268291c24aa0015048d8244c03ca01ab05348215c10720a1d050d82a54080610ad00298015c00ba084b0a22829cc162a0e7f025d8285c199e0871035781acc10be0f3104d782d1403ba0633013380be406b212e9016183d3a002b0a6904f582104149a0a47092a8287414360a19050f800541272093b042582cfc15120535004a821a414e6143303578285c0976144f02db811fc272500958534827ac10820a4d052384954002a09390425824ec167e0a89029a842b412860163050c80254199e10dd0905817fc25ea0ecb088b8065c108e10e7016080aac056604b30436827ac10820a4d05238495412760b3f05448211c0596085505a2829a41272084b029a842b4122a0937048882524128e094101d980c7c04360165050d8287c14a6084f028080dc410de03ff009180c44013e05250361816d40c6a0637043880954007e01ee812ac21bc10ae083f041c82884269a070301d280ea42156025505cc407be0a020737026984dfc082e02110109807bc2155037183c282c22012b0a6904f582104149a0a47092a800541272084b049d82cfc151205350856824541222094904a38250c0356016309da80af41bb2007704278353c032e0555004a821b2032f0a6904f582104149a0a47092a800541272084b049d82cfc1512053504a48251c1286031f00b182864142e111709058211c0596053c804ac1804109e0503015e829a4109609eb059f82a240a6a031f00d58058c149a0a1b050f8066c033a002f00c082184082e070302248110c09a604d5051c8059c10a612ff07c183ecc0d5e009480b3c212c143a0a1b026d81374097900958526827ac16420dab028a83e6c0f2e12ff0423821bc17ba0d90800ac06ac02c60a6904f582104149a0a47092a800542132009504908065c0a7e0a3b05448217c030a0c9706698155410da060100b3842b4133e02bd06ec801dc109e002508f34059e03560015084c8025413d6084105268291c24aa092100cb814fc1512085f00c28155410da0601064b8334c147609bd00b3829a40a1e0b0509f180044004e144505a283d3c1c9e0bed07c980af42136079708c38483406e1055584de84ba41cc5055184f582104149a0a47092a8248414d208570529820fc14aa109d07d8820e4160a0e5701ac80adc0899053f800a84264012a09bd018f8059c14d209eb042082934148e1255029f82d04132e01bb005781544142a0b15053d829d410aa0847085b804ec05961445084d80c44062604f5020280afc10da0553830082fb20aa30015084c827ac0a7e0b4104cb8059c037600af004a826f410820a4d0523849541242031f00b1842b4057a13b307f380c4c1bb202e100a580b2c109e0cdb05908211c0a060f98829fc005421320a69029a842b4133e0015084c8025414d20535085680af413d6084105268291c24aa092100b184ed4143a0a19029f837640596084f04238353c14da0eb70251414fe002a1099004a842b4057a09bd04f582104149a0a47092a82484063e0163029ec0c34173e052f084d414d6142a0a6f058a414be0f060a6904f5842b41bb2007704278140c09160f6305904122e215a078304f582104149a0a47092a8101407fe0f8304368336c288a060106704065e002a1099004a826f413d6084105268291c24aa0921018f8058c152205ff050b8414c12c2019700dd8212c14da0a6f05388211c215a13b5042a80b2c057a003905f0801dc1f060b9f04278101407fe13510281851142136086d06708336a032f0a1708298258415220015084c80254137a09eb042082934148e1255049080c7c02ce016300cb80b2c108e0a750536829dc215a0b41042a80af41b6e13b300a5801da032f0a170829825840bfe0015084c80254137a09eb042082934148e1255049080c7c14d208570529820fc14aa109d07d880c44062602c9015e8065c10da10ad064b8143c0f320cd309f184e9c1cae144501bbc1c8400220b44804ac00542132031f00b3827ac10820a4d052384954199e10dd0548817fc20a60961004a8255c123e10ad0537829ec14ea0b41042a8211c037600af085b804ec288a109b027a80b2c062203130164819cc05ef0bed043640b2e13d602d90165406ee05e601ba80a7c27ac16820a91053484bd416b60cef007fc04d410a5009586678437420a6096102ff82a44002a109900f28059c14d209eb042082934148e1255041c8288414aa00ff0537829ec14ea0b41042a8211c212600950339816440b1e014f05a284bd41db6115304d9833bc180602f300ef82dec192e0135009c84d3c213609c503198334c288a0729027a84ae41efa04e902f38008c0b8e0adb097d838cc0f9a09310177c331424d9014f84f582104149a0a47092a80644192e0cd300088005c15de1444804ac333c21ba1053007f829d4108e0a7b042a827ac14de0b4104b0800542132031f00b380bbc13660cef017984efc062600b300a7802541c6502ef86678437420a60a750423829ec10aa09eb053782d0412c20a91000a84264063e0167059f806ec015e013b084d807f423760f950165c0b5405ba0205885e8336a03fb040b01ff8470419b5) (ReplayFast.packedGroup 2 0x10b904274018e05560a17082982584012a1099000a80c7c13d6084105268291c24aa005300dd842b414f60a75042a8211c05960063018983e54137e09b901ff84d44014710af08d98336a00c70095084c80aac142e105304f582104149a0a47092a8005400a610ad053a8211c05960a7b042a8017c288a04f500dd8018c12c205ff01ed80c7c02ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x125505348018c1096053508568015c288a0095084c80aac142e105305368211c05960a71042a8059402c60405020580ffc26a203f304368336c213604f708d98122c215e) (ReplayFast.packedGroup 0 0xf6e149a))))
def a8 : List (Nat × Nat) := [(10,0x5041c2099045821004c004), (49,0xa083841a0099045821005e004), (74,0x5041e20e104c822c108004), (81,0x4001c20d0064826410c08403e0180098004), (127,0xb6045810407e02f), (167,0x12e070835c1920ae0548264116084038810404c018), (179,0x16e0b3058025c11602e), (203,0xc004582040fe071), (221,0x70834011608403881bc05e004), (247,0x2ac0f907a03a01b00d605e02d414809904201e00bc05702300d002c004), (254,0x1fe0e1067832413208604202040e2041), (258,0x7603841a008b04302100f804c), (269,0x5c01e00b70580298116071034013c06002e), (298,0x5f01f80f907a82d411608404001fc0d806603200f003c004), (341,0xa083841a00c804c822c108004), (351,0xb803c01d00e106c02e016e08b04201b80d80690248104060004), (357,0x3841a008b04201c40da02d), (375,0x6f01f80c005f02d015809603a00f007002400a), (379,0x7f83a01c20d805c02dc116078), (440,0x7e83e41d00e106c02e016a078), (443,0x7c83dc16e086042006402e007), (493,0x141070834014409c04c822c10c08404081a004e004), (601,0x1f20e807083601700b704201f80f0004), (641,0x1d00e106c02d415208b04202040e2041), (663,0x4a01fe0e105782a013208b04202040e20680180098010004), (666,0x1a00af054828013208b), (680,0x148070833017009904b022c1100840388124030004), (681,0x7f83e41d00e105c02dc132078), (682,0xa40320132079038812408c008)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4d092a82d0400be1445084d81c6400ba0053085682c0c2132099703c28217c0556091304868287414320a41054782a44092e10af03388198c0cb6100308af81da40d8a053102a282b1c10aa02010140809fc225e0eb900ae4080610b210af084c827ac10820a4d05238495400a610ad03c28246c121a0f2905e0842ac0c36016d00ce8075406420d7d09df8211c080a0d6903a983a5a03f710ad028783e940f0a06010155829a404e2026705a283ca40c9a0bc1057884ae4085e0721085582904000e04e707498131c1d650141800581e140c0209eb042f82104149a0a47092a8362c0556005d048d8243414d20a1d050d8286414a60063017c8160c1e52064d05e084264215e10ab051d829041522061b042c8032402da019d0103807541afa084707678115404e20b45013c807ec10a60057002f842b4097a04bb028780504092e054d032d8146c1a320ac706b4407ee13d60b450523813dc085e072109228179c089e0235000383acc03f60201038381f3c27b1045584f582104149a0a47092a80174143a0a1b084d83a1400a6005f0856851140a1e0beb022a81c640cb6107a8031c27ac10820a4d05238495410be0d8b0133844342136027905a24002e0c0209eb042f82104149a0a47092a8362c05560a69052a821bc00c610ab00058159421360779013c815820acb060104f58217c0556084105268291c24aa005d048d8005414d20a1d050d809c404ce0b45017c8426407ce056500298015c133e1445027b810bc0e4204e502f2814b40a86085502b583dbc160a0feb051c82af40975056b8082815a613120bd882b2c426413d6084105268291c24aa005d048d8243414d20fa50856814d414de050f054782a44092e10af042c819c402da02d3096683e52001700630300827ac10820a4d05238495410be0d8b002e829a416820053002f83e94215a144502878159410e2027105a2849140a72042f095c81c8400160a7b02728139c267e0b2a82b2c21bc0c0209eb042f80aac14d20a55052381de40a7e056185a2844342332055d85e082a3c1be1053f838c81de40a1e0fa50300829a413d60a470922810bc2572000b027282bfc1656133f0264829041d2e07d303264018e0c0209eb042f82104149a0a47092a8362c0556005d05348294c00c6026708868426c168a0717013c82d0400a6005f07d2842b4288a050f0578810bc279e0aff0877814f60f66135e813cc27ac10820a4d05238495400ba0a1d050d806b400ae005f0856829bc1d0901ad838b8291c10821445027b810bc1649006384378180413d6084105268291c24aa085f06c58246c122601df04e280aac121a0a69042b820fc10720a21017c84b0c213210af00d680b4c00c60a4104b083c9c0ca2064d042a83bd40ef20799043880c4404f2027101db80c6c168a05390537829b4215a0847002d8048c24de0f4506c284b2c074e09dd04ea850ea0a730871042a827ac10820a4d05238495400ba0a5305a08014c00be013b0856851140a96050f00b0c10bc0a1100638437829a413d6085f042082934148e125506c580aac05f21099030084b0c215e02d3048d8244c03be005d04868018c1682099700298017c1f4a10ad0a228414c0a1e0859024b8032402c100638437829a413d6085f042082934148e125506c580aac05f21099030084b0c215e02d3048d8244c03be005d04868018c132e0053002f83e94215a144508298143c241a085903388058626920161097480c84033a01b3065b800ac15ea0f7d05a28354c21360779038c82f040b9e07388031c27ac10820a4d0523849541236085f04898077c14d2060106c580aac258610af00d68271400ba0a1d050d812ec1d0a04bd0438809e404e20b45003182c541f460a17002b85114085e072100d8c3984012b0abd07f54018e14d202f9084c821bc10e203e7030084b0c215e02d304f582104149a0a47092a8246c1226090d041c8288414760a91042c803241f2a03b70190815540336019d00c0805bc035e01b3003182684196e098904c28090c198601170032c0e5c074d006381f080edc10de087101f380b4c0c020a69042b820fc10720a2104f58291c1642050b03cb8364c0a72055705e08214c1ebe0065069580e9c1bbe070505cc83334162e024301a4800ac274500158534827ac10820a4d052384954143601ab00f280c7c002a090d04898246c012a109900318258c14760a41054482a3c1522085f0857821640aaa086d0300803240336019d00c08218400ba016906c58077c04fa01b100b083e54133e09a104cd8265c055610ad074982c84108e084b07948143c27d603db843780ace07ce08708155c18cc04e60b4480b4c2874143602f3017a805960976084a80b0c4264143a0a1b018982e7c213602f309784017600ba0cd68064c0af426a610ad066b801b60a1e04968031c02542132001500b4829a413d6084105268291c24aa02ab02ff8285c20a600630425814d414da0a7108568211c10aa00570a228058421ce02c10038801b410da04f700b281e1406e20ce903998213c215606fd008c843fc0192000380018480a02cb09eb004a8426405560a1708298018c10960a6d042380b2c10820a47000a8293424aa0a69029a842b400ae144502ff80584058210e70436813dc17da087104b080c7c14e2085501f98373c167e006d015980af400b6091701d98059410ae083f041c8288414360a1f04378048c25960e79004f84394129a0951018880bc40b6a063709b4834a202c3084105238005413d60a4d092a829a400c6084b029a842b400ae1445004a8426405560a170829829b4108e02cb002e8016c14e2085504b0817fc122e090d01d980e0c063e016500b08287414360a1f052980f6c17c20f9508dd8254412b609bf0928826cc215e138b036184bd4109e05b5090082d1409de0635031b821c426d2048b02c1821bc0246009f0292801ac007e003d012a8474409a604db020b810641ede0e3d08554122e10ae083901ac84ba4252e0355071b40f6e10820a47000a827ac07b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x403053a8081e213201fb86be8211a028309eb0155829a414aa0a4703268194c23320267030a82d142136042f0394849140bce07b503e682bfc15b612fa8005c27ac10be084105268291c24aa0d8b015580174002a0a6903008002c0f0a014105a08014c00be0fa50856851140a1e01fb084d8081c0ca61199030a814fc1689020784208291c13d6) (ReplayFast.packedGroup 1 0x50600ba091b0486829a4162a014102ff817dc0be20859085582d14221a064f030b8186c215e016d0a1e8075404f210ad00298212c14e60a6d0103409e6215e))))
def a9 : List (Nat × Nat) := [(1,0x70832417009904a015406a015), (5,0x5381f20e10670264116084037014004e004), (10,0x2820e104c822c108004), (46,0x53821004e007), (49,0xa703e419c0af04c822c10806e030814004e004), (50,0x17c07e02000fe07d036017007803b), (54,0x7c83a01600a90530264110028), (74,0x1de0ce064031c10c046), (100,0x3e41900b004c8220108071034812404e004), (160,0x29c10007e83841bc0d006702e016e099045822010c084037017c0b0050027809c00e004), (176,0x7c835c17c0b805b8298132036), (178,0x3b81600aa053023811602e), (180,0x1600a604581c40de04f), (214,0x1fe0f906b82bc14c099045821006c004), (216,0x3d81de0de06b835419c0c804b02180ac046), (253,0x14c06602b011607102e014009a044), (256,0xfd07c83d81e00ec07083781b00cc06402c011608403401800a004f02080bc04e004), (341,0x1c20df04302100be04f), (345,0xfe04582040fa071), (493,0xfe07e022c102071), (581,0x2f00f806c0300140099045822010807f038815c052004), (668,0x1fc0f906b830015c099045821004e004), (670,0x7903841740b405982640c2019), (686,0x4001f80e106f03681b00d406882700fa060), (692,0xa003000fa04101f00e0060019), (693,0xa003000fa04101f00c0052019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x181027b82184035e021f010580f2c13be00cf00b7818bc168a022b011c810ec023e084f099681c0c0c8e073702e882a9c0ce9011f842a82874143209eb09c382e3400ea0be9008f8010c04fb04a50423408e610aa0a1d050c827ac1082044905768213c270e0b8d05f48047c1b3a08468067c215414d209eb0143808e4044e015d00ad82d14019e042f013bc2bb4109d016f841f829341f620841052384b94187a0c3f042b8295414a612c30794842bc10de016f0138c0e5c07260395092d4082e09ee0603042a82a2414d209eb031b809f404160651079482d1410de042f02f3815ac0b860448810fc060410c206030438820fc149a0fb104208291c25ca0c3d061f8215c14aa0a5306ff80f24079e0637013e83ca42586086f085780e5c0726039100b78496a035f0871050d827ac143e0721039282d141fd203c9013b809c40b71014184f582104149a0a47092a80174143a0a1b0201842b400a60ed704254002e13d6084105268291c24aa005d048b8246c14d20a1d050d8295410be000b00f18079c043e01af0436818040b02085900a082a5408060793002f842b4288a0053027b8212c14e60e85058a812f410e2052d010382154133a058b039081c94168a12a301098089c0c99058b84f582104149a0a47092a8014c10960a73050d8287400ba04bb042c821b41236090d039a81ce419a204710998806740de2058780c0842aa02830581042c806bc10da0601000580c9403ce085f04f582104149a0a47092a801741236090d0534828741436109900a0828ec14820a8f0064842bc1e9e019d00b6821840436099f04d08266c132e10ad05908211c1096050f0742836bc10e2086f02c2c0f9c098f02d307ca4086e2132086d04f5821040626030f016c80b8405b6079901428211c19b612ef0811835a40df20f29030a8213c0a36075b042a80fcc2136075f05c083a5c15520bf908564050621320581042c8002c064a085f04f582104149a0a47092a8017414d2005f0a228050414720fa5002980af4133e021a80a0c06bc10da08410523829a400be1445027b842640b02085903008002c064a01e7042f827ac149a1255048d82434162a096102638426c0ef2071909d383d3c033a0141018980a14030202e10325821840c2a0cda82c0c06bc10da0601000580c9414d209eb042082934148e125505488285c20a6005f04b08511409ee04c7084d81c6417da0f130336819bc213210ad01898014c0596057d8425815c614da08468263c258413d6084105268291c24aa005d02b282d0400a610ad0581829ec14ea04c682b2c258414e60a6d05388131e21320847042a80b2c07e6031080d7c002c064a01e704f582104149a0a47092a806bc098e0a91050b8414c0aca10ad08738014c14e6084a82b2c258414d20403053a84264108e02c902b0c0b2c0621054d816180adc215a040304344131e25d209eb042082934148e1255048d8243414d20859073180b0c10d210ad054a8100a035f12e9000580c9403ce085f04f582104149a0a47092a8246c266201af01f5c3d3c10b101af8534827ac10820a4d0523849541522105301f5842b400a6084b0539829c4035d03eb8201829ec035f1099022a821520283096100a0842b40806030f084c4050613d6084105268291c24aa00530425829cc276610988005c217c13d6084105268291c24aa005d048d8244c14d20857041c8287414360d8b00ef80aac0016035909748050410de04c7002f85114035e040308568014c10960a73074282c54097a04bb04388285c199e052d0353809c4040e03eb0161821541fd60b4509988041c0be2042f01c280dbc0a8b135502f2406be10820a4705348215c107203590974821bc098e005f0a22827ac149a1255002e80054213203f700d78439c057213bb015b8285409ea0fa308c38126421ba0961053d829d40bfe058f042a8211c156602cb009182e140622045b018d82e3c013e00ab04a680572035f0857041c80d6410de109901fb82104148e0a6909748131c00be144504f58293424aa0913048680054035e0ccf086e82c540bfe0961018780edc071e04f90856813d414f60a75042a8211c0596012302a280cc416c60d3d093a4151614d20b15053a8211c14f6085504b0817fc10de03f70526827ac10c212f708978263413120651093184a94248504f989748293413d6054480d7c215c1072035904378426407ee08410523829a425d204c7002f8511413d60a4d092a8246c002a04f901db80e3c06420f4f0998817fc20a601af08568151600a60adf04258213c14da0a71042382154252e036d091080cc41312086109298490a035f09eb042082934148e1255097483d3c121a091b00d08060c2662105304378426407ee0a19050f829ec14ea08550423806bc215e05a30309818642156053f8198849ba035f12e9048d84cc41e9e1053053a8211c14f6085504b0824340342086f01fb8244c240e01af08978218425b6098907bf8213a09f313b30187825841f4504c784f582104149a0a47092a8246c121a0a8f054882a54215e0859084c8398c056e02d301fb80c841f290141842b820e40016035909748217c13d6084105268291c24aa005d048d8243402820a3b052082a44152a0859084c8398c056e0321014081154164204c704298015c215a050708958125c1f320b13055482e12098f0a690691813cc1b26103708388359410e1045584d082bea0503078d03c782d6410a9014184f58217c10820a4d0523849541b1602ab05348017c288a014103b9818b410e20271013382d140be20650802fc27ac10820a4d05238495400ae005f0856814d4109501418534827ac10820a4d05238495400ba085f06c58081c21360279058a8215c1072000b01ac82434002a01410277813d409f204f30427842b410aa00530425829cc14da109908738211c080a02cb05fd8253427150279850e8286c14720fa5002984bc2040f02ab01388099c1d9a0b4480a0c215c1072000b01ac84ba413d6085f042082934148e125506c580aac0281) (ReplayFast.packedGroup 3 0xf8c0af4121a005b04b08014c10960a6d042380b2c0622032100cd80684030603290538821541472005f0a228245c002a0a19050f842ac02da10af02d18185c0c32086f093a815ac03e21245069282d12041706010534827ac148e12e900d7842ac046a0223092282d12035f0601027782154108e0a47052984f3c0e060417026d813840e7204d703c2804940a49005b85348002c15120141084c82104148e005f0a22827ac149a1255002e8246c121a0015050e8286c14320deb07d18285c142a0ccf013c8014c00b602bd04cf821c4109604bd025d814b40a8606bb042a80fcc276603e1018c80c840aaa133100ce821b40c06))
def a10 : List (Nat × Nat) := [(5,0xe10670264116084037014004e004), (45,0xe10580264116084037014004e004), (47,0x68028013208b04200dc04e004), (103,0x5001c20d806a830016e099045821010006102c812407c030), (143,0x28012806002c015008b04202000d003e01a80c0052008), (160,0xf1068033c140099045821004e004), (183,0x7c83841bc0d806a828011608403f81ec0e4066030012408a004), (215,0xf907083541800bf05b82d415809904582200f0034), (248,0xf007083601a80d00510280138099045821810808003f81c40dc058028012408c03e014809c00e004), (259,0x100070834013208604201fc0be04f), (261,0x3e41c20c005f82dc16a0ac04c822c11008402c8124068004), (269,0xb803c01c20d806a82c011608403c01b80d00590280134060004), (312,0xc420da05d01fc0fa07b03901980c8042), (315,0xd806a82dc14009904b022c068018), (318,0x2f01600aa052023011602c), (320,0x2e010107e83c01c208b03881b80d0050), (501,0x52019008b034016009e007), (554,0xb803c00f207103701a00a0041), (611,0xb803c010007d03881b80d004d), (636,0x5e02800f806c032416e0b1050026411608804202000fa07903400a404e007), (671,0x2f80fc04001f40f207102e015408202d), (674,0xfe06f03601ae0c604b01e40ee056), (678,0xd0050026411608403c81a4092004), (688,0xb803c01c20d00458210100071037014006002d), (690,0x5c01c20d005882bc11608403f81b80a0004), (696,0x5882bc11602c), (702,0x58822c05c02c), (706,0xb803c00fe07d03881b80d004d), (707,0x1a808402c812408a004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1b054a8100c215a00530425829cc0d6604ba8043c27ac10820a4d05238495400ba0303084d8012c00c30a4105448016e02d2085e8025c27ac10820a4d05238495400ba0a69050e8017c037614450425815040d8212008005c29a413d6000b0544805042132005b007d821540096040501f98102c07fe086d084d8336c0c0211b48025c016c01f6085504b0829a400160a8900a08426413d6084105268291c24aa091304868012c010e0535053a82d04108e013b01658426c062206350190809e400c201470091832dc19b6093303b9842f4215e05a703294018614d2000b0544805042132005b04b08021c14ea0847016580c4406420279019480c6c009600fb042a827ac0a6a0b41009d8426c0c6a01390055804c410820a4d05238495400a6005f0a228018409de0a39002e8245c1236001507d88215c107e0839052a8294c01420b8f04a6824c41266045b00ac831a4215e049906368370418e208f50620831941ff20c4906268316c0132035909748042c1efa145905a2807ac22360219010a846d413820367093a821ba013309eb042082934148e1255048d824340ef2066d09e98193410b2019b0117842aa010f08410523829a400160a89002f8511400b600fb042a8018409de004b09a78258414720141084c827ac149a1255002e8245c12360fb1042b820fc143a0a550529842b400a6084b0536808d424020847043881adc0d7602cb02b2804cc027a038f018d80c8406520279004c825341312098500a38021c23d6009f0221831a4085e003f063682d1424860c710245823d418820c6507fc83124189a0c5b0137807ac0432021109748088c0e4a10dd027581304098a04c907f88198403dd009985348002c15120141084c827ac10820a4d052384954215a005304258016c143a005d002f85114046a087102b280c8404f20329018c80edc01f608550025804f402660a6d042380b2c00c204ef04b0828e41226090d000a83ec410ae083f052a8294c196e0f450498842bc18d20c6d0638823d418820c6507fc83124189a0c5b007e80564179a0099066d801d4058202b901b8821b201fb04ef042a827ac10820a4d052384954122e091b05348215c14a6083f052a842741f62129700828051410da0443072b8105c085e10ab05a2807ac1a4a022102c18349c10dd00fb84f582104149a0a47092a829ec14e210ad0060c014c1681006184278012c00b60961051c829a400160a8900a08426410820a47002f85114002a09eb052684954010e01f10856814d414f60a75027a80184168208470499804ec015602cb008c82fec215e109b0188803f401f60635018d80c8410da0b8f013c81de40182044309e982caa03e30053007c8212c14da0a710061c2fec108d008780258016c12c20a69000582a240282109904208291c00be144504f58293424aa005d050e82534028e006108568014c10960a6d011a8211c10e202cb02b280c6c15ed006184b0829a413d60535053a82d04108e00ab0165843da0097005b04b0828e414d2000b0544805042132084105238017c288a09eb0526849541226090d000a83ec410ae083f052a8294c03e210ad029a829ec14ea04f505a082154108e0061016580c44076e03e1018e80c6c06420329005880224010e009304a6826341312098504bf831a418da0c71013c8110c11ea024506208213c18ca0119087f83fe4171a009f0624803f40186004b0626821b418a20c5b047c843ec0726086f01cc80ea207270785085a409e613d6084105268291c24aa091b04868215c107205ff0300821640aaa03588049c057401260cb68122c29a415120141084c80b2c13d6084105268291c24aa053505a08018400be1445027a8245c12360fb1042b820fc10720a5505298263423d6098904c2825fc085e14590634831b4168a0c71047a8310418ca0ff906248313418a20c5b047c807ac048a11b5013c821c406b212e906924091610de0123012280e94065e034181a0843ea04f30a8908da81e140df6087106d0837fa03e3005b04b0828e414d2000b0544805042132084105238017c288a09eb05268495400ba001507d88215c107e0a1d052a8294c00a6084b029a829b414e20847042a80b2c062203e101c7808d410e201f1086e817fc050e084f0277809e4131a11eb04c2825fc085e0c69063682d1418e20db90245823d418820fcf066d81e140df6064d06d082f9a050f138708b1409e610820a4705348002c1512005f0a22813bc143a09eb05268495400ba00530425808d410e201f1086e817fc00b6096100a08426414da0847016580c4414e20855051c8244c121a001500ae8056c1e8a1449009184a5c215e0cdb013c821b2046b06bd0105c1504240101f184208291c14d2000b05448017c288a09eb052684954121a00530425814d400b60a7105368211c12c20141084c80b2c06220319015e808e4109e04ef019080e3c10aa005d048980054143a020b090081af4046a060100f880574196e112f0a248048c27b610af066d809e60f0a06fb030b842f427a2075680f8c002c00b60961053482a240282109904f582104149a0a47092a8014c10960a6d042380b2c0622038f01908287400ba020b090081af4046a06010486814d414e20319015e808e4109e0855051c8017c288a11eb04c4810bc24860b45091e8088c03e1020b84f582104149a0a47092a8243414d2000b05448014c10960535002d829c414da084704b080504213202cb018880c64057a0239042780c84071e005f0a228150404160234811cc4e1c17d10235853482a2402821099015e827ac10820a4d05238495400a6084b05388215412c20a39002f851141236090d000a8215c1072035902aa8041c0bfe04f905dc838c419b612bd05a24082e10820a4705348002c1512005f0a22813bc02821099015e8016c12c209eb05268495400a6084b05368211c059603110190829c41472091b0486818040416019b00f88105c035e021f83e28110a03e309eb042082934148e1255048d829a400160a8900a0807c42131) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f1025d803ec10aa120102a1814d414da084701438213c09de02cb017682cfc143e05b5031b828e41f660b4508568267c0b6e0917048d824340df6078506d0803f4035e0371039c842ac1d7e0ab9027080c34289e0b0505be847ac062e022500828001c006d00fd84cf84ba405720213019480c32013309eb042082934148e1255002e829a4143a) (ReplayFast.packedGroup 0 0x1e00160099084c8021c0376084b050d82874149a1255002e8012c10e2))))
def a11 : List (Nat × Nat) := [(3,0x14007e83e41c20d806802dc1440a004e0264116086042014004e004), (5,0x708264116084037014004e004), (37,0x1fe0e1068026411608403881bc04e004), (45,0x19c0b0053022c0e206f), (48,0x1c20d1053022c0e206f), (67,0xe104c822c10808103881bc04e004), (73,0x1710a0030010005002080f806002d015808001c008), (76,0x78838413208b04201bc04e004), (96,0x15c08604200a404e007), (97,0x14006002b011608002080e006a020), (125,0x1820b1045821004e004), (126,0x1e00d604c82000f207603881b00bc0570280118052016), (248,0x2800b10458200082035014809c040007), (261,0x3fc1dc0b705782a814c02e), (271,0x1f20d806482e014009904a02200f2049), (282,0x3fc19e0b705782a814c02e), (284,0x2500c0054021810806801a80b4052008), (323,0x2800c0054021810808002080f806a02d), (416,0x1c0c0fa07503901a80cc055), (457,0x3f41f20e106a8340132060)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fe80f7c27ac000e0869054a8217c00960a69058a8258414e60a7f042a82104149a0a47092a80084030a086d03c9802842136066702ff8005403de02ab08cc80be4168a098d013f82d2c0a26015a80f7c27ac000e0869054a8217c00960a69058a8258414e60a7f042a82104149a0a47092a80084030a086d03c9802842136066702ff829e4108e0b410201842b4002a0e4b0180807bc050e084f028084e0c1e260bed0721842ac0e36085305a28088c002e00e905eb407be10d2086d033381e4c1b8e09eb000382a5410be004b053482c5412c20a73053f8215410820a4d0523849540042018500508426c0bfe0a7904238100c215a1295000a8295403de0bdf073a8084c10de040102b580b7c0c960ef502cd842bc0c4e0d2f09c184e24039e084f010ac144c1e01021385568434423b20211880382e0203df086904368199c0f260dc702ff82154149a09eb05298210403de10d100d78401c1e26073b027b81d040a9e076a80f7c21b40cce079302ff82a5414d209eb04378100421760fed054f82a640e2a0b95078981cec25b205010055c4d340e1d00a180f782d0200430869054a829a4162a0a7f042a827ac14e60b4104b08012c10be0007042082934148e1255086e817fc004213510050821b41bca066702c8806340156087100f7c0bf4027602070725402ae10da1351043482a5414d209eb052a8291c03de086f0200802aa03df086d0434827ac108210d100d78401c1702073b08ec81bbc028f100b06e34028626a210dd02ff82a5414d203ef01fd8102421360cdb085d82c9c236601468010c437410d20a95053482c5414fe0855053c8211c13d60a7305a0825840096084105268291c24aa085f049d8100c215a129500038005410ae08390010821c41806013b00f1802d4014203590a32838c400ee0b8d08cf807ae0246086e8050c17fc152a079303338081c0b22018d06b54008621ba05ff043482a5414d20b15053f821540096085f0201827ac10820a4d0523849541076077d00508008410da0de503338164421a2018d007e82634035e10070789814040a26138480d7c2a640dee137507f6403f62176039308d9846441fd9002183be843740bfe0a95053482c5414f2084704f582104149a0a47092a8217c12760403085684a5425d200fd0857824cc004210bb05938051e168a121f08d883ff4232211128010c2a5414d20b15053f8215428ca10dd02ff8258413d6084105268291c24aa093b0201842b4252a0007041d826340042138501ad8479c0b220cdd00c6832e201fb05ff053f8215414f20847054a829a4143209eb050f846cc0d12061704c6842f40b4a06530a37839ac0556142f01494028610d2077d086e817fc152a0a69058a829fc10aa0a790423827ac14e60b4104b08217c149a0a470201842b4252a0007000a8210424aa0857041c8295410de0123005080d6425d2146505c680564026a098d04c4851142176064b057a82d141dea018b08898173421560627019882dd4058a006b08e94028610d20a95053482c5414fe0855053c8211c10de012303be843740bfe09eb053982d0412c2085f000a82104149a0a47092a829541bca066702c8806340142146505c680564026a098d04c4851140c96006b057a83bd4253a06268050c27ac10820a4d05238495410be018d0437821a40efa0a790423829fc12c20a69054a8100c215a0015052a80284015710bb0325801ac1fda0ef5031381c541d8900a1842a8048c148e084104c68501c19ce0087808482fb42889006b83be82a5414d210bb032583fb40b360061855e8371a0097085f0534821a4152a0403085680054143609eb05238210412b609af04d6826c4199e10dd085782c540bfe12b70539829fc108e0b41042a8018400960135009d851142136077d08d9821bc179a12970084821b40cce0bec8030c21a4152a0a69042f826bc199e0b15053f8215421ba05ff04d6842bc136209eb042082934148e125509a88192c2366086f01fd80fa410da109b06f28199c2176059b06e381644168a06a308b04001e14d209eb042082934148e125500038258c00c20869020180504215a085f0029826bc10960ccf053982c5200c3000704b1829a413d609bd04d98333c21ba0b3f058a803ec10aa006101f9807f42135006184f5829a4000e09630035842b40a6a0b4104de8333c162a0a750030803ec10aa09b3086e84bd4168a05ff04dc842bc167e09bf04ae8256c12a2084105268291c24aa0917048d8005410ae08390043846d40b06087101ac845d4027612e901aa818dc17b5009981ef80f22010f084701658215410ae083904378048c02ba0bff00558426c01420635096c80ebc0c9a0651085581de40c32053f01ac401ae00c2000704b1829a4137a0ccf058a803ec10aa09eb04d982cfc028210dd04208291c00be144504ae8256c12a20a4d092a80174002a0a1d050c8014c10960235088b821c4108e03f301658021c10de012309c7801c400d60b2f07ca4021e000e09630534826f4199e0b15007d82154143a09eb042082934148e1255002e8014c00be144504d982cfc10960235043880fcc21ba12f505a2817fc137210af04df8245c12360857041c8160c06b2048b08ba84ba406aa038b031b8084a0097085504ae8256c14d209eb002540186000e09630534826f4199e0b15007d8215421ba05ff04dc842bc13d609b3059f826fc10820a47002f8511412ba095b05268495400ba0015050e82864061601bb0425814d4222e06c308568211c240205430025c056c02ba12970091821b400170583066d4001e13d6084105268291c24aa005d000580264213200610005802642132008704f582104149a0a47092a80174122e091b000a829a4143a0a1b050f8017c0376004b0a228212c10e20535017680bc4215a0b3f07d9812ec240205b505a2803ec14da0543031b82154108e02cb001b821b401fa060100038336a01fb099f009180574171a094d0038801ac1b85003781aa803f2000f08410523829a400be144504f580054000d) (ReplayFast.packedGroup 2 0x1ef097480b0c28ca0077093b80de4016a0cd306018426c0efa021901228479c109e11010137c436c19b50245800881efc21760b44810cc334c13d6081903e2842ec160a0b45027b8005c10a501ef82ff8217c13d6084105268291c24aa002100c2821a4152a0a69058a829fc10aa0a7305a08258400960007043681e4c0cce00a1084d807bc026a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x105072b4086625d202c30a32847bc1e9d01ef842f827ac10820a4d05238495400420185043482a5414d20b15053f8215414e60b4104b0824ec080610ad094a8001c0bfe) (ReplayFast.packedGroup 0 0x122c3d3c282a01a50669801dc0212))))
def a12 : List (Nat × Nat) := [(3,0x1c2099045821004e004), (5,0x7c838419a09904302100f8060), (16,0xe1067026411608804201c0090004), (27,0x1e00d604c82000fe07903881b00bc0570280118052016), (37,0x70833813208b04201c00a2004), (48,0x4001e20ec074039c18e070), (53,0x1fe0f107403841b00ce066831c18a09904301c00c0046), (67,0x1fe0f907403841b00a204e02100f004101c80d8052004), (76,0xab83f810007f03b01b80bc03e), (80,0x4001c20d006702b813208604201fc0a004f0230104060026), (85,0x7e03e41ea0f2072035016807d), (126,0x4001fe0fd07c83841a00ce064831c18a09904302100c0046), (163,0x10007f83c81e20ec0740390144070), (215,0x7f83f41f20f107403941b00ce06382180f0046), (245,0xfc045810407a02d), (247,0xe1067032413208b04402100e0004), (264,0x1fe0fd07c83a81d00e406c0354144078), (265,0x10007f83f41f20f107683a01b00c505102100f0070), (266,0x2500f905c82a013203501680a404c008), (268,0xf106402a013207902781240820300148098010007), (290,0xb2457d06c03201500a004c822010c084034016009e04902301040600290130038010007), (311,0x1f008604201f80f807902c012406a018)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xccf050b83f9c1bb212d700cd80094109e01810050c2bb410c1004b866784ba4058613308010c29a410d20a950201842b4000e09eb042082934148e1255042f8012c00420a3906678061401420b2103cd807a409e60bf706c98156410e20b4102998081c05fa09930725407a613d600a105908217c10820a4d05238495400420ccf00c2828e400960869053482a54080610ad094a8001c1436085300f480bfc25d202c3007984cc4034a007707f382664109612b1042340bfe03d208530434827ac01420b2103cd8217c10820a4d05238495400420ccf00c28285c1472093b053482a54080610ad094a8001c10da060105a683bac0a16053705a08264c05fe0cd1032f8116c01ca00f1042782c4c2802086f042380c041e820357038b81c6c0ec60b4507938005c07330227072440d5e10da050b030081e6c149a0a4704f5829a4152a0403085684a54000e0841092a81ce4169e06f30267842ac20120449023783374193d030183b080d9c201502ff85c881d840e6901e98429821a413d600a1059081e6c10be084105268291c24aa00210667806141472004b053482a54080610ad0003828741436087100f48266413260847042585004109e00e5003c818041dd6050b07168146c17f2086f081180bfc085a03de817fc0394199e12e9016180d5c266203850711401e6215a09990667828e4149a0a4704f584a5410ae0839050e8286406b212e9016184cc4070a01a506f9801e427d20043802183b3a03d309eb0434802841642079b042f82a5410e20207042982104149a0a47092a80084199e01850025829a4080610ad094a8001c10ae083900f480d6425d202c3007984324266101e98438821a40f36085f0667806141472093b053482a5408060a4d0529821040c020b4d028584d640a9201e9037580f7c0d6612e901618077403ce133080f4c21c410a6085f049d82874143609eb032a80c04260e00e5042782c4c10de01e9017e80bfa03d3093b00ee83bf407ba00d5806a836c20143085f04f582104149a0a47092a80084199e0185050b828e40096093b0434829a4152a0403085684a54000e099d010c821b40c02079301cc8142c03d2085300748120c10e20207005080c0407bf06e9037581cd40e660ac70353841d206b70aab07f840c0610be0a1d050d827ac0caa0ae10983807841ad601dd017fc0bfc097501e984f582104149a0a47092a8001c10d20a69054a8100c215a1295042f8267400420a1706678086410da0399028581e4c0c020185051c8012c1276030104388081c014203df01e483da401f2010500f48328c109e0cd3028a8145c06b6039501c582bb4108e086f080483d0408de10aa8180c27ac10820a4d052384954000e0869053482a54080610ad094a8217c133a0021050b8333c0432086d01cc8142c0f26060100c2828e40096093b050e8286c14a60483029881c6417da073906688106c109e00f9093b80c0419a606ab0274812e40ffe048b856a84d7a0733086904f582104149a0a47092a8001c14d20a950201842b4252a085f04ce80084142e0ccf010c821b40f26060100c2828e40096093b050e8286c14a6039902418511409ee071905f681ce419a2041b042784e1c1e1a127701808009c19a606ab02a081124097204e9087f82b5426be05cf0400837420837086d04348197c19a204f7038c81ce413d6084105268291c24aa0395099681bec2012100b0855821bc08960f410237819ec03aa10af00b684b5a060309eb04348100c149a0a47094a826740432086d032a84c2c16820cd1038c813dc030a093b042082b841e1a127700d28009c19a612d702248305c15fe0181093f8132415aa086101808213c2012041b038283d040cfa113b04234120e0f26060104ce824ec152a00e9022d82e4417ca06ad035182d04216e0feb009a832a41c960cd3000b80aac273a0b44822dc180419a20655093b83fac19a6001705a2810ee0c62139c81ccc21a413d6084105268291c24aa0007053482a54080610ad094a8217c133a0021050b8333c0432086d03c981804030a0a390025824ec143a0a190529821c4040e00a101cc80f7c10a612f3017e835ac1dfa01e1000b801dc00fe0ae105a28126c0dd60ac702088213c1e020043042383b3c07f704a50939821ba07bf086d04348210409ee03c900f0801dc15c203cf824d80f2e0dd60735039982b1c1556100c81e4c217c143a0a1b06b58077405fe03af825c8120c0975039984f58001c10d20a95042f8012c14d2040308568267410820a4d052384954252a0021050b8333c0432086d03c98061410e200a10300828e412761387007480424109e144501ad833440caa038b07a080e54201210130225819ec10de10af01cc81c84265a10ab0237805b403aa019c81ccc21c407d209eb03c98217c152a020705348293414aa0b45095180be4131a0227012680e5e28de029281cac1bcc0e26073881c5c197c0d3e100d080480d9e0de6073881adc1ba40dd6073309e5807be158e0aab0964400860096085f05268291c10d209eb053482a54080610ad094a8001c10821255058a8258414e60a7f042a80084030a01ef010c821b4058a07930050821c2058b09eb042082934148e12550003829a4152a0403085684a54162a0961053f821540432086d03008061414f20847053982d041276001503be80b14058e008781ad803a4010d035b84368215413d603170280813dc0606084f0429826341e0210bb06538005c1689031784368180414d209eb05f681cd410a6071b09f180c2e026a0e028181c21540a0204f704278214c05bf013507ce40b160efa09eb042082934148e12550003829a4152a0403085684a54162a0961053f821540432086d03008061414f20847053982d04127608570529820fc14aa109d07d88091404f2127706698009c160a11e7027b8213c10a60119001c8005c268a0b450142842ea04f30601042a842b414d209eb052382104270e00e9008480414109e1445022182c14082e042f08558088c1689024580c2824ec0489) (ReplayFast.packedGroup 3 0x7970a47092a824e414320021050d837ac142e129500038215c10720a1f00f480f2c06b2004b00d4802bc0d620ebb01e7c16dc1572144e81e5c2d0413260939027981e6c142e0a9503008035c009601a9005781ac41d7606550a274035e16820993049c80d5c0cbe06550a2784c2c2352069d0806802bc24fe1009039c832a401ae0ad506698139a06af03cb037440bfe14320021050d837ac199e0a69043482a54080610ad042081534058e049b021980f2c10d901e984f582d0413260939066782934148e0869094a829a4152a0403042080bf4015e00b500d4832a419a6004b04368180403d202c701e7407a61326))
def a13 : List (Nat × Nat) := [(16,0x38419c09904582100e0004), (33,0x1fa0b0055023010c08401a80b0052025), (37,0x52013208903c814008c029), (60,0x3e01e20a804c822c11208403f814008c03801a80c404c004), (67,0x5002000ff07c83a01c20d806803001500a204e026411608804201e008c04101780b4052026007002000e004), (80,0xd805b82d414009904b022c0a8018), (106,0x2fc0fe03f81f40dc05e01f00e406e017), (107,0x10007c83c41b00d006783281900b805b82c015c0a8051026411c08604201fc0f0070034013808c03e0148098010007), (244,0x4001c20b805b82c015c099045822410807f038014009e04601f00a404c007), (247,0x3d41e40f107783b415e0a2), (290,0x2c915f41b00c8054028013208804302100d005802781240820300148098010007), (316,0x7c83841800a804c822c11008402c8124072004), (354,0x3fc1e20e10640264116088042013c092004), (367,0x140060010407003701a80bc05a020), (383,0x4001c20b805b82c013208b04201c00d2004), (384,0x8003fc1f20f107783901b00bf05c02d4144078), (385,0x2800f906002e413208b01c00bc05a020), (389,0xb604301d808c04101c00dc05e02600b0038010007), (395,0x10007f83a01c20b804c822c110078023010407002f0130038010007), (427,0x8003e41e20e806c03401700b705802880f0070), (429,0x1ea0f207683a81cc0a2), (435,0x8003e41ec0f306c02e016a078), (453,0x8003e41e20ef07483601700b705a82bc144078), (458,0x8003e41e60d805c02dc16a078), (459,0x4001840bc05c02c014009a041016808001c008), (460,0x1ac0c803b01a00c2057027812402c008), (471,0x3b816e0b005782a811c02e), (484,0x53819c0b705802bc11607f02f014008c00e), (485,0x2000f107083401820b805b82c015c0a8051027813208b04302100fe070034014008c03e01800bc052004), (487,0x1dc0e9068033c1940c8047021810804e), (495,0x8003e41e20e806c03401700b005782880f0070), (509,0xfc06002e81680b005682a814809c046022c08202c), (525,0x2000ff07483601a00c805b82d416009904582100f0070028013c092004), (541,0x7f83e41c20d806b831812c056), (557,0x3fc1f20f1074838419c0c8054026410c08402300e006e030014809801c007), (581,0xf505d02d0166032)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x653012d81f1c131a09b100c6824ec149a084f09218471404420cdd097f83294196204ef014983c8c081208290789821b203d30869054a8286c0042007903548287c0c6a05b501628216200f3002105268291c10d209eb053482a54080610ad094a8001c10821255050d8287c10e20079051c8258414e60a7f05a0821541272013b0161807a4270e010900828519410da060103c982c1419ba042f05a28490c05fa0cb106548300c015e06b102da818dc1e460da7033380f3a03d302c30438821a400f20a7f042a827ac14e60b41009d829e4108e0961051c80084149a0a47053482a54080610ad094a8001c002a0841092a8035c03d20b45017f80bf406aa0cd101ee8336c0f1210b30325842ac0c2e10af00be80fa407de086d027b80dc4075e03f587808213a07d3093304f582154027603dd066d824e414d20c0905c680a1c12b6098904278479c19ba0ca7064f801fc0137009b067240f7607d20f2c81d7c24e41b660ca701afc334c16090355842a80bfc027609eb042082934148e1255049c842b4000e001505348215c14a6083f052a842741f62083907f3849dc1b660cd308f38395c109e04f7014380fbc06b102ff8856827ac10820a4d05238495410ae083902ff818040866085901ac83f9c07de037905dc40bf6147209eb042082934148e1255050d8287c030e019100c5843740b2206cf02db40b0e10e20869003c829fc10aa09eb053982d0402760a790423828e400420a4d0523829a4152a0403085684a54000e00150420820ec2342125505108214c01d200d700f482d14002e035f06de8037c24720e4500c3815e419a2043302c8407a610aa0a950534817c40c5e0d91092381e741e5a086e806fc24e4002e035f0650836f201af098d01fa8302200f30871001082934148e086904f5829a4152a0403085684a54000e001504208495414360a19050f837ac199e013f003c82154133a01e9006b8214c01be12f3007482d140be20d9104dd8263407ea1399090a407a614d20869054a8100c215a099d050f827ac1436084105268291c24aa00210667804fc252a0007042b820e40f12079303ce821bc06b212e901618519416ea0b79003b80cc406aa01a5043082d14009605f70317826d4137612c308574035e14d20869054a8100c215a0079042a82674143e09eb050d82104149a0a47092a8008414320deb0667804fc10e2000701d782d04027602fd08d4807a401ae02c30a32849fa01af0a1f04f58286c10820a4d05238495410d20a950010828641bd60ccf009f8285c14d20403085684a54000e086d0300813dc05fe00d680f4c27ac1682013b04ce8333c142e0a4d0523821a4252a0a69054a8100c135e021900f4813dc10d902fd84f582d040276099d050f8286c10d20a95050c837ac199e013f050b82934148e129505348100c0dd60cd101e7826bc043202fd00f4821b40a26127e81d7c2154133a0a1f04f58286c10d20a95050c837ac199e013f050b821c4149a0a47094a829a408060a550529821040d5e0bc90757806241546093b04d78081c0432086d0300813dc0caa015f0403804ec05fa07b106e883644100a0b4501d784e1c109e039508048455c08960e29033d821bc02460525031382bb4082e0703099680f4e09be04d681d7c334410e20a4d0523827ac252a0a69054a8100c1fce1277078680f4c041a022306d88218406eb0393066d4057e143a0a1b01d7401e6143e09eb050d82104149a0a47092a821a4152a0021050c837ac199e013f050b821c414d20403085684a54000e0a1d03cd801e4133a015f04d780864101e086d030080be41b2205b105a28037c06ea080301e5c14b409710375850f827ac1436084105268291c24aa0869054a8008414320deb0667804fc1682013b01e54057e143e09eb050d82104149a0a47092a821a4152a0021050c837ac199e013f003c81e6c142e087105348100c215a129500038057c168a00df027980bfc03120b41009d80f2c136a09bb085783d84215603dd0111818040b0600d704378519407de0355019883f9c058f037901ba4062610d206af01e783aba01bf086904f58214c01d2013701af8005c1c0600db049c8037c10960f83016383aba02bf0a69043482a54080610ad050f827ac1436084105268291c24aa0021050c837ac199e013f003c826740f36087100038005414a605f107d9836440d5e11a904dd8263407ea0b41049c804ec015e03cb00d48214c0a92004b0074821b402be050b05fe404fe0312018500c3816e40c5e0b44803cc21a40f360a1900108286c1bd60ccf043882934148e09eb053482a54080610ad094a8210424aa0a53024c8214c00f206eb0757803d41682054d009f821b40a920b4c803cc21c409320853043481e6c14320021050d837ac199e0a1705268291c13d60a69054a8100c215a129500038210424aa0857041c8294c19a200f501e7826bc040e13dd02528142c09fa050d01ac8213c0096007908f74129610a60a6905268287414360a5302ac849a40a9204bb04c98286414360deb0667826bc12760a170438829a413d60807017e8129400ee128f00d28005c0096019b05a2821b40c060d908252c21c414d209eb00798039410da084f030082c4c1b22086f05a280d7c002e0c9b06d8403d60d5e11a905a0824e41326013f06b78152401ea0558824cc21a40f360a1900108286c1bd60ccf050b829a4152a04030003827ac143e04f306c9833e40ab2053301e5826bc136a09bb085783d8407ba060102c180f940cbe03cf080881b240b4103e58437821a40f360a9505238294c108206e9037584f0c158e0687026584a3207bb10ab0857842b413d60b4104c982104149a0a47092a824e410d2079b054a8215c10720a19050f80d6407ba06e907dd83bec2786068f0343802bc10de0847080880ec41eda03e501988120e0b46042d877a80e9207bb0a19050f80f3c156a06c907ae82a9c0b4103cf850d827ac143e03ce81e5c21a40f3604f3017f829a4152a04030856827ac168209930420829340795) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xad3056c81ce4087e0f4680f4c27ac10820a4d05238495410d20a95050d8008400f206a9050f818d40b6a093b03be829a4080610ad094a8001c002a0a3904b0829e414fe0847042a807a40bfe0b650329826c4131a025b09c3804641dfe140708578185c19b5025b854a81df40bfe0a69050d81aa4143e063502da827ac0b76057505a28466416ca) (ReplayFast.packedGroup 1 0x10c287c10d20a9502018008400f2077d0354818d40b7605b500c6807a41bd60c0f03758285c15460ab907ae83fa40c020717017c82094105a082b03b682b241fe2))))
def a14 : List (Nat × Nat) := [(16,0x708288140099047023011608604201c000e004), (77,0x5301fa0e106e814009a04401e80b404a00c), (107,0x50018007f030810407002f), (111,0x5b02180fe05702300f80700370178098010007), (122,0x10007f03c41de0cf06082e816c0b0054028013c08604201fc0d004001b80a4010007), (159,0x1c20d0067832811c086042012408e007), (175,0x1dc0b705802bc11602e), (196,0x2000d006783201600af04582100e004e), (355,0x9482000f207603a01a00b0038), (382,0x1e20d8068033c16208b042015c08e004), (431,0x7c83841700990440210030017), (442,0xf907083541a009904302100f8060), (471,0x4a41f20e105c0264110086042015c08c02f0148098010007), (485,0x77030416e0b005782a811c02e), (487,0x7703a41a00cf064022c10804e), (489,0xf707a02f01700b705a825c128034), (494,0xa003000fe07d02080f807002d), (498,0x1f80f907403841b00cf066830417a0b805b82c0116070), (506,0x12805a02a011603801680a404c008), (534,0x17c07e03841ba08003e81d00d803c), (577,0x2f80fc070834019a0ca062023010007d03a01b009803c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1117042340286010e0021000a829a413d613bf059f82a240376030f07ca8256c137a09b901658333c215e0847058a81a6414ee10bd00ac80e8410dd008780108001c002a0a6904f582104149a0a47092a8215c10720a950201842b4252a099f0050829cc14f20a7f036f82d04108e0855049c806ec0596008701ac80ae4080a1465014280c641f2e0bcd09c880812010f0021054a8028414f208470165827ac14e60b4100dd82104149a0a47092a824e414fe0855037381b9414d20403085684a54000e060100438246404ae109b01d58096c09ee010902808214c109e10b701d6c02d41e0103ab84cf80ae4106604050142838ec0632085f017fc26cc0629025b849c82fb40e6a0853038d842dc026a00e905bb4095e0c020a950010827ac01420a7305a0806ec10820a4d05238495412720a7f042a829e4108e06e70372829a4080610ad04cf84a54000e001501f9804ec050e00af042780ec4016a0501014281ccc06e207070381821bc2156126f012b809241ba10087830082a54004209eb0050829cc168201bb042082934148e1255049c829fc10aa0a79042381b9414720a690201842b4133e129500038005404b602850043821c407e6013b0143802bc109e0ca9028080dc419a6086f02b581112010f00070010829a4152a0403085682934148e09eb094a8028414fe0855012d80a140c020841092a829cc16820939053c8211c0dce06e5051c80054010d028584cf80ae428ca0076812dc2a54004209eb0050829cc168201bb042082934148e1255049c829fc10aa06e70369828e414d2040308568267c252a0007005a836dc216e134f009d85114213604f7070280ebc168900a185268291c13d60a69054a8100c215a129500108001c10821255050e8287c162a0a170667826f4057a00a1042f824ec030a025b030081e4c05fe03e101d680784034a0ca709988067419a6002700c08218407d2084f01f78426c081204f7038c8112417da073907a181b640da2065f032a81bc40b9e070504378489c1fe20dd1094f809341b360285041a80eaa08130cd303c981804152a0a6904f58214c002e0b450072810240e2e063109ba834cc0ca503ef817680fba0813085303c982a5414d20b1506678217c030a093b04de8285c133e040304f584f7408b60169043880fbe040e01dc81f4c140415d503e1817f8096c0f260601054a829a4162a0ccf04f582104149a0a47092a8028410be01850201842b4004202bd04de8285c133e129500038376400ee007b0427814141a9e03e1099880674005e018104308105c0e06132d022481ccc09aa0cdd036c81b440cbe0ab7056b8137c1fe212ff023d811a207c300210003829a4152a040308568267c162a0ccf015e82934148e09eb094a83764109e0223012d801dc0a0a02ff03008210424aa00a1042f80614127609bd00d480c84195a0cd300128112407c20f830a22809fc037603e90425409fe064201e7053480774062a02ab013f80be207d30a9500dd81acc02bd03e183c981804152a0a69058a8333c137a040304f582c84169a0eeb058985004099e086f042381ccc070a126909ee833bc02d20f6306ee821c2070b052d0299833ba05ff025b03c982a5414d20b150667827ac10820a4d0523849540142085f00c2824ec080610ad001080af4137a0a1704cf84a54000e083302aa8086405f201e700d2806a416420b4d0155801dc101a01dd05bd803cc19de06b300af8511204b70a95053482c54199e09eb042082934148e125500508217c030a0403085680084057a0a1704cf84a54000e0857041c80d6404b60555010c8426c034a0b2105fb801dc041b00f304294028614d20a950201842b400420b15066780af4137a0a1704cf82934148e09eb094a8001c10821255042b820e414360a1f009f801e410e200a1017f8083406b203ed02aa8069406420dd9018a8088c109d020d801082a5414d20b15050b8028405860a1f04f58286c10820a4d052384954199e013f0201842b4057a09bd04cf84a54000e060103c9808340632032106ec801dc0aaa133100ce8213c0a0a0181039981c0c10c102c3836880f3a041b0021054a829a4162a0a17005080bfc143e09eb050d82104149a0a47092a8333c027e007904388100c215a02bd04de8267c252a0007010684cc4034a0dd9003b8213c0a0a0223018a80fcc07ce0b2105898336a04470a950161408360f2606010534827ac041a10ab01178088c06ab0d9105a240bfe152a0a1d050d827ac143e01bb03588212c058b05b70a2782b140975020d83c98180c14d20a950201842b4004202bd04cf827ac058a022705a2818bc0ca613d3030a80832058b0021053482a54080610ad04cf80b1201430021050f827ac1436084105268291c24aa0a95053482c54199e013f003c821c4080610ad015e826f4133e129500038209c05da025b030081e4c1b220b4500508213c1bb201a5018c84cc4044608610162c0e4c1e76020d843784ce4215d00a184f5829a400420827054a82c54143e0a1b042082934148e12550667804fc00f20871012d818040f260d9105a28081c05da093b03e48100c215a02bd04de8267c252a0007010680fcc014203150161c0b8c0596029389778211a01430871001080fcc199e09bd0003829a413d6084105268291c24aa03e10190832bc1f1a1331066985114044600a08106c140413d60a690413818040f260d9105a28287c14360a95058a8333c027e007904388081c05da093b04de82c84169a0b130a008202c10de084701f380b541bba12670190832bc041a1330812dc008405da0a69054a8100c215a0ccf015e826f4142e099f05268291c13d6129500038210424aa0857041c80d6425d203ed02aa80864070a01a5019082c8423ae0dd9018a81e6c288a084f0165807a61b520846803cc2a5414d20b15050b8286c13d60a55050f8294c0efa06a9031a816ec0b6a08270418842ec183e0fe9054f82a7415720ac107c481db4105e0745039f4008614d209eb042082934148e1255050d828640041) (ReplayFast.packedGroup 2 0x701c680c6425d20b7500508212c040a037905bc8005414d2084705368095c04b603a1018683adc05260d6904278146c2202086e81d0c258c137a0ccf058a4096e108e0a1d050c827ac02b60b8d04ad83ae41d6e030c812bc212c143a0a1b09a780efc097206c1084d40816010e002105348286413d6030f07ca8258c137a125101658333c21ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x84b01028095c237610af054780b2c061a095b04d984944074206c30538816d402b6063501df821c204af002104cf8215c10720359015c81014020e09eb042084dc4010e) (ReplayFast.packedGroup 0 0x4af038d05ba80c640142))))
def a15 : List (Nat × Nat) := [(16,0x1c209904582100e0004), (60,0xff078838419e0b004c822c0e2046), (67,0x1e20e104c822c108004), (80,0x170070826411608404001d40d004101c00c005e004), (244,0x80030416e0b5050022c08002c), (258,0x5c01c20af04c822c10808003701a0060004), (262,0xb604581e4072029), (273,0x78838416a0b004582100e206d), (299,0x14007c03c01c20ca054028013208e045821810808003c81dc0e206802c01040700300148098010004), (301,0x5c02800f006002c011608404001c40d004101f00e006002c), (319,0x14907c83c41c20ce04c821810807103701b00d0050027811806000e), (322,0x12807882a00f207102080a404c008), (329,0xec05a82c011602c), (353,0xf1074834019e0c804582100e204e), (354,0xee068033c1940c805802bc15408e043021009c02e), (383,0xb802000e206e03601a009e030), (426,0x100070836019e0a004302100c0056), (450,0x12e06082fc16e08604201c409e026), (464,0x1600a004c822c0e2051), (470,0x9782a007003501680a404c008), (500,0x7c83601aa0b5050026412c018)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4d052384954020a0f0501c6801dc083302c105f64095e01020779027b828e41482042f085d83814160a04a903da806b20263018b00c682d14085e04528088c29c410aa134f04f58210414de10ad09b8829040102008700108001c149a0a47092a806ec095604af009a804ec288a109b027b81c64035a0779059281d9c168a0cd3031a818e410be1251078340206010210ad012b829bc010210ad012b829ec10aa0a41008880c740042000704f582104149a0a47092a82d041272099700dd804c4015d0257808880c8401020fa5042b820e406b212e90010827ac10820a4d05238495407de02b70050404c613d60b41009d8426c08b608410523804d4288a0139009884d3c022203210040842b41f4a0857041c80d6425d2008700108001c002a0a6905268495414360a1f0520806ec021608590490815341cc60f4f012b4042e14ea08470520813d4080a09eb05a08265c12720a1b050f8042c167e12f5020c82d141242013f06578334c00220f6e8085c17fc09ea09eb05a0824e425d20491043781264244211f1021782d140316010a824cc29a41312049907be83c3a092305ff05a0824e406560325053481dcc0946018b024c81242094705ff05a281ca4085e063102f2815ec242e076703b482b340d89049183b9817fc14d2018b08cc807740c6a0ec108e0410660bfe0a7504238290409ea040504cb824e4065603230974829a4143609eb050f82104167e12f5031a82d140b6a05b900c881ae40932010b066d81dcc23820653080f836940b1e06650193c400c22f1010b84f582d140bfe03270974829a41f620857041f8293414aa0a47052982104024612210a028124423e2010b042780cc419ba0443091e832bc0832094b069a8316c189a0c4907fc83194188208f50638831b41e420c68824cc254c13120caf066982bba09230a4d04f584884280a010b09214122610c20a1904f58287c1cd6061302d2411a610de09eb0857811a416c6047b897b8218208d30651096c83bd416c210aa822dc008410ae083901ac81014022203b70040842b4010e0a6904b1826f4137e09b304dc80e8421ba10af08d7829d40bfe12d9043783a7c108e10ab019880b261dea126e8088c0204215a0fa5042b820e406b212e9004380084000e00150534827ac10820a4d052384954022213bb016480adc21ba03ef0548817fc237e0961053d829d414de058f042a8211c168202cb00dd80c4412ae095b04df826cc13721251097a842bc21ca057905a28158c21c60407027a8116c0276109b08e0821bc1d3e12210a0280cc402460ef500858213c1d42041902214116e1682093900578056c19520cd308f841126026a0f768203c24e413d60853009a803b420b101118040842b41f4a0857041c80d6425d200210003829a413d6084105268291c24aa0a1b050c8101c14de011101f7802841bd6095504a382684132e085f0590806140a0e0fd906568214c27c6001707644101e010210ad07d28215c10720359097480084000e0a6904f582104149a0a47092a8286c14320b4102198101c07da0405084d82c841bea0a7b0283802841bd6139700d48217c088b12690677410ce215a0fa500438008414360a1904f584efc087e0b3f07ca82a241bd602cb01d8c29d4108d01118040842b41f4a0857041c80d64010e0021000a829a4143a0a1b050c827ac14de053501d0837ac151e085f08578359425c2109b066d81dcc0146040509df846ec21861083025c8214c269e05370079c03b404b500a385908023e0a0e0f628040c215c10720359004380084000e0a6904f582104149a0a47092a84dc4133e02b9004082c84011e00a301d080e3c034a03f7021980ec4071a0dd9007980444109e144507b582c4c0a2a086f06ac8211a087f09eb09df82cfc151201ba8219c27ac164200210003829a4080e03ed084d83d8c0a0e052e81fbc27ac10820a4d0523849540042099f015c82c840146038f00d48069414d203a109b88021c000e0a1b050c82d0408660b3f0544837ac03760a15018780c4c1dd203f701658511419b60d230423410ce16820b21015c8267c19de0d65081f8426c080e053b081b838040ab2050709be41026142e105281f7c333c20a610dc8051c021c004209eb0520829dc14e2084705a080b2c0376031307ca80a24137a09b9020380fdc014610dc8047c27ac01020b21042b820e406b20021042082934148e1255019080e3c14e2008e81c7c0ae425d20a69050d827ac143e03a10050828ec199e004b01bec061404af013f059f4023e13d6084105268291c24aa0b41049c80c740632038f004082c8400420857041c80d640572099f09b884ba4010e000705348286c143e0a41051c829ec0376038d0774837641b6e010f0a228213c0a6610cb05a28095c011e037d086e817fc238a1243066e832bc032203e102dc821bc0c6a0d49043840f860f1a0d8681bec0c84137a013f06f1832bc06f30cd308e24023e064209eb04d98023a04af032104f58217c24a2008f80c5832bc19a611c506f18216201030021042b820e406b202b90974827ac10820a4d052384954080a0107012b82854011e038f019080db406de00a105378020201430a1b050c837ac20a603eb042f4020613d6084105268291c24aa0b41049c80084133e000709b880ae4020e0319004080c74080a001505348290409120491053d829d40376084706db802cc216e0f0309a7804ec0116144504278426c02b2072b04c68262409ca0f7d0a2c83374168a033106578336c0316018703b982cfc16ce10dc8047c095c142a0857041c80d64020e0021020280ae4133e12e900438001c13d6084105268291c24aa0a1b050c80ec41682093909df80284167e036d0544837ac06f2037d00dd829d41dce0f9500598023c108d03b180108267c010e0a69050e828640a6a0a6f01028258c15120a8f01868217c215e0169016c80b6c090a03ab82518211a04af0857041c80d64020e0021020280ae4133e09eb042084dc425d2008700038005414d20a1b050f8095c16f1) (ReplayFast.packedGroup 3 0x4a582c8812a40d6e06bb075f81984201a023907f8813ac0982084e8098c020409ee09eb0420829bc215a137105368211c14e2085504b0828e414820021000380054149a0a47092a824ec13660131043880fcc0aca0257058283374085e03c78787832ba04af031900828262400fe0cf100ac404c6004209b304f582104149a0a47092a824ec010204f7053882154269e0a6f085684dc414720a4103008001c0e320131012b81594078e032506578077419a607cb05824095e13d6084105268291c24aa0081030081c64026207790010826cc09ee0a6f085684dc414e2085504b0828e4148200870003829a404ae0b4508cc8116c160a0cdd077e812660c6a0491835e81d9a08b709eb0420842b426e2))
def a16 : List (Nat × Nat) := [(64,0x1f00e104c822c108004), (71,0x8003fc1820af0548280132040), (80,0x14807082c013208b04401a00b0007), (81,0x10007f82bc1520a004c8218108040), (121,0xb805001e00c0058022c10808003c81c40d004101f00dc06002c), (133,0x2e214007f83c01c20c906002f816e0b105702a413208b04402100fc07903881b80a004101d009803c007), (136,0xe105882bc13208b04200fc05e004), (152,0x38416e0b10578264116084037013c07e004), (299,0x2e214006002a010005002080c005a029013006401c008), (356,0x2f80fc070837410007d03a01c408202d), (403,0x4001fe0fd07303901bc0cf05f02dc14407e), (444,0x3841920b504c8210030017), (446,0xe1068032811c086042012408e007), (455,0x2900e1058026411608403c81c4052007), (469,0x3b01600aa052023011602c), (472,0x5882a411602c), (483,0x2e20d6043021009e02600b0038010007), (496,0x7e83841820be05b82d4140040), (503,0x3841600990458210090004), (507,0x2e00e1057026411608403c8100052004), (515,0x16c08b03c815c08c0410178098010007), (516,0xe106482c013208b), (524,0x1fe0f907083601700b703c01c40d2029), (537,0x2e00e104c822c10808003400bc050004), (543,0x5c01e00e1045821010007103781a005e004), (546,0x25c0c105f82d815c08604201c409e026), (548,0x14006002000f204101b80c005e020), (557,0x3fc1f20f007083601700b7054022c10807102b813c08c0410180098032004), (564,0x17c07f83f01c20de06c03401920a004582101000790360130078004), (573,0x3841a00c904582180a804c), (580,0x3b01c20d00668324116054), (584,0x8003fc1ec0de06782f815e07e), (588,0x8003fc1ec0e106782f815e07e), (593,0x2000ff07803841920be05b82b813208604201f80dc056), (594,0x2500f907783601a00cf06483181800be05c02dc1620af054028811608804302100e204801b00b4052008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa71042a825841472060100438001c002a0a6905268291c24aa078501b0804dc050e084f037d80464061a0319003b83e0c00f612970082800fc27b20739058283374168a04e1026f8044423a209450a0f404de01020785027b827ac108210ad09b88211c0c020021020280fcc0816109b02c181c6417da10af039c83afc126606fb09c58213a023302c1015c80dc2022309eb0420829bc215a137105268291c24aa0caf00c580992015300210520829b4108e02cb04f58210414de10ad09b8829c410aa0a3900408021c000e001505268291c24aa0a1d050d82864143e134f0088802a402320871017680bc407e603bf01e1804dc07760b3f090083ecc288a05b705a2813dc08fe019107f4808941d7e058901948256c129209b901b0842bc10de05a3009184e3c1dea010501d382c1419ba0c988194c13dc13d60b4505388215407e60a4105368211c0596084109b8829bc12c20a390300829a4149a139505cf84e1c020a0329092182c1419ba0f228112c27ac10820a4d052384954004200a9008c821c405da0a41050f8286c167e02f107d982d140b6e01910040829c410aa01370a22813dc269e0a1d008884804077603c301df80fcc14da08470165829bc215a137104b0828e4010e0007000a8089419b6024500988439c272a036184df826e40b0610ae8098c1e1409ee060105348291c06e2073506748213c09c601308112c13dc14820a6d042380b2c13d6084109b8829c410aa0a6f04b0828e40c020a4d011281e14048a138f04ad82624272a0b05015c82fd2048b06010534827ac270e129701b88213a044b0123027b82d1414e20a6f051c8180414d2022509c384a5c020a12430582833741e4604e301da804f2044b0123027b829c412c20a39030084e3c128a095b04c484e54160a0cdd015c8138c1932013d839b80486269a03a8808cc02a402220a71042a84d3c00420a4105368211c059609eb0420829bc215a137104b0828e40102060100438001c002a0a4d052384954143a03c503bc81b0424020e0505a28048410de012301ff804f4044a085309c9803a4002e0ce704a280462044b03ff0537842b414e20961051c8180414d204f705f68439c252e122104ad84e52027b00210538821540242086f01ff827ac01020779070282d1410820a6f085684dc414da084704b0828e40c020087000382934148e1255075f84f7409ee071903b3818d410be1251049d8062c1ab2045b01af832ba0243008103bc827ac10820a6f085684dc414e2085504b0828e40c0200210003829a410ae0a4705268294c107e0a55084e849541f620121075f84f74157604f7038c81d9c0ed6063508018217c0cc206f7042c8091425d207388090c27ac01020779070282d140c020021000382104024204f7038c811fc0e7a076b0092c1bdc2005012183bc829c410aa0a6f0856828e4148209eb042082934148e1255042984c1c272600e9000b82a640e2a10e9031a8217c1276011989d68164421b900a98088829c410aa134f00108290414da08470165827ac10820a6f085684dc412c20a3900408021c000e001505268291c24aa0a1d00908214c01d20137084d80494027a022502808213c1e020039008c802a41b32009f085782534271e0bfb066d80d76081605828112c1de410a608550300829a4149a09eb09f182d2c026612ff043782c141312138e809ec101404f1013383bc8180414d20a4d04f58291c06e20ce905a58213c25fe0131887f8113a024b0ebf09ee83e0c24020319035e849440625012180108290414da08470165827ac10820a6f085684dc414e2085504b0828e40102060100438001c002a0a4d0523849541f620857041f8295414a604f7009882cfc040a087101f9804cc027a012505828041413120bfb09c780564109e0cdb009084f3c0df607850634842ac18da0c71047a8310418ca0ff906248313418b6027909ec81ce406e20b4501b083afc0022022507ca80ca422dd027988568439c071a0145818c83e52024b0a71042a800841482013104f582cfc040a087101f98020409ee0a6d0423829bc215a0961030080054028a010504c4810f417f6138f00ac8213c19b60125037d81e1409a604d7001f84c3c155204df039e4081614360a1f031a843c2028b09eb021782d1419a60131059f8020409ee0a71042a84d3c00420a4105368211c059608410537842b426e20961051c81804000e001505268291c24aa03f3009b8051412a2095b04a4826f4137e09b9086e842bc0b06086f009182f3404ca02050160801cc0b22009f02bc832aa04cb09eb0420829bc215a137105268291c24aa03190252832ba028b0a71042a804dc13d6042f05a28334c02620b3f0040813dc0222134f00108290414da084701658210414de10ad09b8825840c020087000380054149a0a47092a828740aca03b7018c80c6c064203290252832bc12820945013c80d8409be04e3090081adc201a0145078084e3c071a007704278336c0582037080a2c27ac168a0847042a8258414720a410300829a4149a0a47052984e1c028a084f09218027c08ce07010791847440c6e0265029281e140c9902798010802040c020a71042a84d3c09ee09eb021782d14026e04a5009e80fcc14720a6902218334c167e01110520829b4108e02cb0420829bc215a137104b08021c000e001505268287414360a1f013c848040b6a04dd031b800dc09520239003b801ec109e124300a2800fc007a0f2301ae812bc097b06fb03c281ce2095f084f05238294c04aa052508e8412a6108e0855016081cd40f0a086f009182f3400e6009e813cc020409ee0a6f0856828e414820601001082104095206b7035d813ac04f202c1015e80ae40e6e10dd056a8163c09570ab107f8409e6010204f704f58210414de10ad09b8829b4108e0a7104b0828e40c0200070534808e400ee084f094b8130409920ff1039b8198410b2027900cd4129613d60b3f0420829bc215a137105368211c14e20a39052082934148e1255050d8287c030e0191086e812940b6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x87000380054149a0a47092a813dc007e086f02b58048c07fe0b05066e80574171a042f04a68251412b600e905a2804441ab202c1015e801cc21ba009f02c8806441955011184f58210414de10ad09b882904149a0a47092a8286c143e0caf00888062c032204ad0818400fe010204f700548008414820a6d042380b2c13d608410537842b426e2) (ReplayFast.packedGroup 1 0x1ce0246095b02808336c023210870186400fe015200210520829b4108e02cb04f58210414de10ad09b8829c410aa0961051c802040c02))))
def a17 : List (Nat × Nat) := [(31,0x7082dc1620af04c822c108004), (57,0x7c83c01c20d805a82a013208604202000e206c02080f406e03001680a4042007), (84,0x7082c415e099045821007e004), (136,0xb883e41b00b805b82c415e08b04201c40ae036013005801c004), (140,0xfd07c83841b00b805a81c40d2029), (144,0x17c07e03e41ea08003e81e80d803c), (146,0x3fc1fa0fb07c83d41cc0a2), (152,0x3f41f20e807082dc14e0990458220108078), (153,0xff07e83e41d00e105c02d813208b04402100f0016), (158,0x17c07e03e41ec0e806c02e010007d03d01e00d803c), (162,0x4a41e008003881b80d8068), (258,0x3fc1c20d006782bc11604e), (290,0xfd07c83a01c20c005c02a013208b0440210072029), (316,0x7802a010808003c81c40dc06c01c0098010004), (430,0x7e83e41c20cd04c82040e2041), (432,0x7e83e41c209904201c40a2004), (597,0x1ea0f2075039818a0a2), (606,0x7e83e41ec0e106c02e016a078)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf009d8426c0ef2007304df82dac24a100738040803c413d6003f05a08215412c200070520800840376084105268291c24aa09390012802bc0276109b038c81de4269e0073027b828e40c0200870534801fc108e0a75085684dc40122013905f68439c252e030f018c80e32027309eb042084dc410aa04f7075f80c3c0632007706ec84a5c020a084f039c82bd40992010b82758025e1576130a8048c27ac1082137103bc813dc0c020a69020280ffc0816014b05f68336c217611b5075f82d1410be007700c580eba00ff09eb001f82d0410aa0961000382904004201bb042082934148e1255049c80094015e013b084d804e4269e00b304d4801cc010200f1027b81804010e001501658042c215a130109b88025c0122007f009bc0c4406260405020c401fe06320cb700a4801fa02170719042a813dc13d60b41049c8258414720a4103008286c143e0137018880c8403220bed09748042c10b2092101be8398a032304f705208286c13d60a1f03368121c10b204e5049080df419a60cae809bc1c640ef204f70300829a413d6040501ff8102c1d2e0bed066d842ec236a0dd1032681d0c1d7e0b45042f809cc0ed6031300c580c9427790025842a8020401e204f705208008413d6003f05a0806ec12c20601004380c74026e10ad053a8211c05960025018880c4c080a03f3075f812ca004b01370856829d4108e08550040803c409ee09eb042082934148e1255001f82d0412720a39052081804010e002100038005412ae095b04de8494406c210dd078b821bc0af2138f06548009406bd01378040803c409ee0a410010827ac007e0b4100dd82104149a0a47092a824e41472060100438001c002a1371009b8256c137a09b3092880d8421ba12f5043782d140322057906548078e19a60011800882c120323085501ff80c7407ae0a1b050f816440b6e05b9075f816f41f2a0871009d82ffc02b7039f06dc404de03c6085504f5800fc16820a4100408180400420a69042082934148e1255009b81e6407e603ff02058193421360cdb085d846d40c720b45042f8062c16f5013784f58210426e2031d003982154010200f1027b829040042003f05a0806ec149a0a47092a824e412c20a3903008021c000e0a53018884ecc061e02cb086e80b040572084702c882fb414ea0dad0438804ec0a96013506548334c09ca03770582404d614720a4108a98064200e708550040803c409ee0a410010827ac007e0b4100dd82104149a0a47092a824e412c20a3903008021c000e001505348286c143e13e3009a842dc00e6031d009b84dc401d20ca900ad80df412b60989086e80c3c160a02c10217816440323019105a2404de1482002104f5800fc168201bb042082934148e1255049c842dc063a0073051c8020401e204f70300829a427c6096100438001c215a0433053a83afc108e02cb018880afc12ae01368078c2904004209eb001f82d040376084105268291c24aa093904b0828e40102060100438001c14d208530078842b40a1e0a7b053a84f8c10aa0847085b801cc0596031d01888255c137a01378928832a421ba0579078b403c610a60a410010827ac007e0b4100dd82104149a0a47092a824e412c20a39004081804010e0007000a8287401e20137066d80d84060e0855009a842dc01d2031d05c68056c062213b3018782634059610dd016080e4c0b06084702c7844140a460eb7055983c52060f078504f58210426e2085305a0824e412c20a4105348142c14f60a77042380b2c06220319018e842dc015e126902ad8145c109e0289807283c02026f00f104f58210426e20853052080084007e0b4100dd82934148e1255049c825841472008103008021c000e001505348286c143e013701448142c0f2e0a7709f18211c05960311018e832bc17aa00af01be8426c24d210dd018382d1403160191059f80ca60c6a05b88183c28e414820841097a81c5c0c620e0502bf8062c0ed205e902c882b3415b202f1832c819841fe102898534800540042008700408180414820961001f8214c01e2013704f58210426e20b4100dd82934148e1255049c828e4000e0855009a842dc01d20bd9079580c74109e0dfb09d98140423d602c1086e84f8c0b2212ff02bf832a2026f09eb05a0806ec10820a4d0523849541272095b04de826fc13661251086e84bd4168a0137042a80996026a00e905ec404de1e4e0df7031b821c4009203d706c4403c610a6008103008021c00420a6904f5801cc164200f101448494406c20df701ed403c61472085304f582104149a0a47092a802040c020a69003982c840a1613e303cc84dc414820021001f82d04037600070078821bc07ce03fd084d8193421760df7031c82d1425fe085f078482c1201e300210520827ac10a600730590829dc108e02cb053d8210426e2003f05a0806ec149a0a47092a824e412c20a39004081804010e0007050d8287c01e2013701be843740afe123302c880a2c1d7e0313018c80c74196e022586c1801ea026f00210520827ac16420a77042380b2c14720853042082934148e125500408180414d2050b09f184dc4007e0b4100dd824e412c200870003832bc195203f7018982f5405820133084d403c613d60853003982c8414ee0847051c82104149a0a47092a802040c020a69028584f8c14f61371001f82d0412720961052080084000e0b45097f82c1401e213ad086e804dc250a0ca7008c80fd2026f0a1b04f58287c03160191059f816e4246606350054c0fc410e10073804081e641482002104f5800fc168201bb042082934148e1255049c8180414d210b701f980ffc081601e3084d8336c0c9a11b5085d80d840c72085f078780772007f09610520802040c02008700108001c002a0a6904f582104149a0a47092a829bc14e20a6d085682154108e13710165802a4007e08530074801cc0f3203f301ff8102c0c9a109b066d818d40c72063101b08217c168a093b00c58005c1dfa03070942401ce10aa00e90300827ac050e0b8d00ad801cc109d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x870003829a400e6087101f9804ec015e03d7018e8373c06220f95059f826fc06c202c1015c83c9c10de0735031b81c941b610073885682d0400e600af018e804dc00ff09bf06fb8494200e710ad00a68054404f20bed075f82da41f29002585208008413d6003f05a0806ec10820a4d05238495412720961004081804010e0007053482154004a) (ReplayFast.packedGroup 1 0x123055f02cd84b1200e7002105208009414ee08470165827ac10820a7b085684dc4010207970078813dc007e0b4100dd82934148e1255049c825840c02))))
def a18 : List (Nat × Nat) := [(8,0xf907082e0132096044015c02e007), (18,0x3841800b104c822c108004), (31,0x3841620af04c822c108004), (57,0x3841620990458210082004), (63,0x1fe0f007083601820a004302100e2051), (72,0x3e81e40ee073037419a0ca06483141540a2), (75,0x1d20ae054029c10c026), (84,0xfe04582040e2061), (120,0x38416c0b104c822c108004), (133,0x3d81d20be05c02dc1640ae054021806c026), (154,0x1d00d8064831c16208604201a408e007), (173,0x2fc0fe04001fc0fa06e036815c07c03d), (241,0xf907082e0132088042015c02e007), (274,0x25c12805702a00dc06801800bc05a029013003801a008), (306,0x14006001f408203701800bc052020), (324,0x9402a006e03501680a404c008), (376,0x1f20f207503a41920a2), (404,0x7f83841a00cf065031811c04e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93b053482c54151e0081028782484004200070190832bc01420cd30013815420047003f0438827ac10820a4d052384954004a03ef04908102414d2002101d080204010e0007050d828641f4a10ad07d1837ac0a1e0a8f042f842bc127601850085802bc064a032106578077c19a6055100118009c196e01b307bd402be007e087100108036407e609eb042082934148e125500038021c0102002501f783e94215a0a6907d182a3c215e010b028780e84002a0a1d050c802bc0622030f024b80b4c05b602d9015b8336c05260eb90423804c4109e0d6904298146c01c60bbc806cc27ac10820a4d052384954000e0021004380204004a03ef001f821c41f4a10ad053483e8c151e10af00858286414360deb042f806140a1e09210204818041642079702ac80364070a01a9018e81554015e1347024b40366007e087104f582c84010207970534842b40a1e002502ac84d641c4a084105268291c24aa000700108021c07de0fa507d182a3c215e010b050c8286c1bd6085f00c2824ec1242040903008214c27c60ca10656832bc0aaa00af039981cd4092a04cd01b18213c01b600bd805e8036202170a19050d837ac10be0185049d8143c12420409053480e840c0209eb04d08266c132e0b21042383f640f2e0e250a0083e6410a6051d0427821bc27c602d301f3832b419320caf077e83e540aaa02ab013383afc0e660bc101a2834aa007f00810010829a413d60779001f8267c134209970856802460146084a801fc0094081203ef0534800840742008103008021c000e09eb001f8042c057a13b3018980b8419b6010f009680b6c05b2084706b48146c10aa040b022a8024402730b3f009bc2a242369012d885782a3c0d2e10bc8048c0af4062609eb042082934148e1255049080b6c05b20293042783764034a009107a74043e13d600210043800fc14d2002501d080fbc021602bd018984ecc05c20cdb004081de410820a4d05238495412420007050e8286c14320a15028782c541bd60a8f042f842bc12760185016d80b64108e02930767835a4109e048502478146c10aa0455007c80c5c25e1010b801f8009407de0a69001080e84010200870003827ac10820a4d05238495414360a1907d2842b41f460deb028782a3c10be10af049d80614015e0497005980adc062604550970803c605b20b21066d8034e1b5e08468059c143c0ef209210300829a410760a4d04f582fb416960735042982d140e2a13e3072684c14193a0b0502278028c01d6022b04c483c72015f002501f7827ac10820a4d05238495414320a1b07d2837ac10be0185049d829a41f460a8f085780204215a050f049081024004203a103008021c000e0ebf018980b6c05b202d304238336c1ad2051b042a81154015e01e706568077c19a601b505828008c183500af84f582104149a0a47092a8061412420e4f0048c4b5c04360586801fc27ac10820a4d052384954004a03ef04908102414d2002101d0802040c02008700038286c14320321001f83e94215a0deb02878217c1276018506578155419a613e3058285114004e0e4f05f6400fe0642031903bc824840812060105348286c143209eb01c780af400e6003f0048828541bd600a1042f824ec030a0caf06698027e004e0b048048c248406320073050e8286c13d60077004681c640e720aa5033a82ad41576125d018e82d041b6e00d3060b8334c085e0f11068a40236063a031904f58214c1f060b2105a683d8c24d20db705a0401ce0a1e0513003b400fe0ef209210300827ac17da0b4b042982d14002e0187070983454007b0b3f0425800a6151202048012c02040c02008700108001c14d209eb042082934148e12550520828e412c2003f05a0824e4037600f1027b8009414f60797053b842b4108e13710039800f40e3210bf0298801fc01220319018e802cc015e002905f681cf421ce038d00878376415ea04cf0427400a6063204f704f583afc00ee007b06ec8034c011a084f065b800a415ea04c500854024613d60a6900108021c010206010012800f400fe00730520829dc108e02cb053d842b401e204f7001f82d040376096101fb810640625003d801082904004a0a77042380b2c14f610ad004081e5c01e204f704f5800fc168201bb04b0828e40c0200870438800f407da03e701f88336c06c2039302c180244062602c1015e81ccc21ba06f708828163a01230025053b8211c00420871001e80fc4010209eb01f38336c0b0610af049982904072610ab01b081e5c1ba2007301658210414f610ad09b8803c4007e0b4100dd82934148e1255049c8258414720007053480c8c0632031d0672802bc02fa1359075f8361c01170dd90427400f610e20073001082904004a0a77042380b2c13d60841053d842b426e2008103cb803c409ee003f05a0806ec149a0a47092a824e412c20a3903008001c107e0fb10972830f4187e0857052980244063a00b3005783f1c0112135905d683fdc188e0c4b004f800f4058202bd015c83bdc0e6a10dd05a281c7c0b220ffd02bc8078c195d003d818c80edc13d6084109b8813dc0c020a6905268295400ee007b06ec800f4011a008b0427832dc07c2002904378432c160a0b4509218334c1a4e0caf062e8063c11f210fb019783b92013f08570529820fc149a0fb104208291c25ca0c3d061f8009414ee084705208008413d6003f05a0806ec000e031d07e382eb41fee0c470625829a4010207970078813dc00e60961092a824e4015e135902ad802cc0112031b01db80b2c14f610ad03008021c14aa095104df826e424a2036106e8842bc1b22086f077a8184c168a012d01d3842ac1a4e009f01d283d9c07220c5d001e84d34066208f9039c81ccc21f6071f075f8350a0123087100398008414820025053b8211c05960a7b0856802040f2e00f1027b827ac007e0b4100dd8258414720601004382874143e084101fb8373c06220f95059f826f4137e09b901b080b0421ba0f2706e8842bc08ae0733039a816440b1e0ad1038f816b40121) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3ef00108008c057a099f001f821c414d203a100408021c13d6030f018980b8407e60cdb0590804b40a1600f186d78036605b208468057c009407de0021001180af4133e003f0438829a4074200810043827ac142a050f058a82a3c215e00af018780c4c267203f30078402be004a03ef04f582104149a0a47092a8286414360a1506f58217c030a) (ReplayFast.packedGroup 0 0x50c0c8412420a1b050c827ac1bd600a109978217c19a6093b0708400fe004a))))
def a19 : List (Nat × Nat) := [(17,0x38413208b04201b8050004), (18,0x1c20b104c822c108004), (20,0x1fe0e106782bc11604e), (30,0x3fc1c208b043021009c02e), (31,0x5c01c209904582100dc004), (57,0x12807c82e413206801800a404c008), (69,0x12805a02a011606801800a404c008), (70,0x17108003fc1f20b805b02c01500a004c822c10806e03400c0052007), (72,0x2000ff054828013208b043021008002e), (79,0x7c838417009904b02200b2017), (80,0x2e20e106c0304160099045822010806802480e404c007), (87,0x38415209904582100dc004), (89,0x7f83e41d00e1054829c13208b04402100f0049023009801c007), (94,0x13605b01d807c03901b80d404c016), (105,0x7e83e41820b8050022c08002c), (108,0xac04581c40da04d), (120,0x1fa0f906082e014008b03881b409a040), (150,0x3f41c208b04201b4098004), (155,0x3fc1fa0e106c033c140060), (156,0xff07e83841b00a004302100c004e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26905a2803ac0e2e0ff706238312c18ba08f900858143c0cda00b900078325c01b6094b01a8843ec01ba0861087282dbc05a201cb0186805fc1ca900dd818f80a7410ce0a1904f58287c27920247066d842bc1e7e0a8d0a174003e13d60b45050b8005410ce084105268291c24aa0a19050f8334c001e13e302f38111c147e0e2702e3842ac2792024701258336c215e0f3f02cf402e6168a0607050b80da4056200db006e843ec19a6000f005c82784139605e709328111c0b9612fa8011c058c05e6084b01768426c05ea0a1b050e812e40a6e085500af8214c13d6084105268291c24aa0857041c80d640046010b885680ae41f050023852a8005410ce02f3042580bb4213602f5050d8287409720537042a826341362029d02058215c10720359097480a3c1eb609c10134803ac1fee0c4706258317411f2002704f583904168a05f300eb8076402be0853007680e0c063e01d300b58005c142e09a102a382104149a0a47092a805a400ba02e70175824ec00460c97006d8252c06a210fb015880db4139e033704e980c3410c2066b08718072c21c900eb841f829341f620841052384b94187a0c3f05298310c175a0c4104b5834e200470857052a8316c189a0c4907fc80e0c02d6085307d8820fc149a0a4705298210412160cd300078306412fa0c690636831c411ea0c410621831941fee0c4706258317411f200230158843ec017703510040c02ec01b90023897480dbc06da0351087d80cdc0672086108258213a002f0027000a8219c05e6084b01768426c05ea0a1b050e812e40a6e08550205826341342015f0429827ac10820a4d05238495402d2005d017380bac1362093b042b820fc1072092100c28008c08da008100d580a74063e0383060c8325c002e0359097480adc01da0f5b00d080dbc06da01bd00c180d441c11001784f58005c168a05f300078334c12420a1704338102c131a0a19050f8143c0cda0e990223828fc01d612e9015b83d6c103a01a105f082054037a081b0792403ae0e2e086705b681cdc0ede075d04378179c28d605c904304020613d6084105268291c24aa00150433814dc10aa0023050b8102c131a09a102a3844e419ce051100768038c01d2086d04278181c0cda0081075681ddc02460f188013c005410ce02f3042580bb4213602f5050d8287409720537042a8102c02be085304f582104149a0a47092a8215c10720859049080614004e035902aa803b4035611388013c0bcc1096016904f582104149a0a47092a8005410ce02ed084d80bd414360a1d025c814dc02be0853042a821640046046d050a806141242040b02a3801741276050f001380c241d7e02bd015b8125401021139064b8334c002e000f05a2817d40e2e0b4b022381cdc0eba04d102f38213c0b9210fe8040c28540a1e049504f582104149a0a47092a82484002a0867042a8102c131a09a10071803ac109e0ead058c811640102029d064b8334c002e132b05a2842ac1696022f09e4803960ede0cda8040c219c10aa098d04f582954148e084106738512402460cdb037d8400c0ede0b3b03ac81d5c19d206810017c2d740c55002781798212c02d209eb042082934148e1255000a8219c05da109b017a8286c143a04b9029b8057c10a60855042c8008c08da0a1500c2824840816098d04d08151c00ba09b1049d8009c01da00e300758213c005e0ce70a24802041c160f4f0a0a82d14053e0cd302fa81c5c2042028f02f2802ce03b60fea8040c213c0a1e09eb011d808bc044e086105a28105c0e06071706aa81cda005f085900c2824841362093b04f5806ac192e019b0669808bc265608608013c27ac10820a4d052384954002a086701768426c05e6084b017a8286c143a04b9029b8057c10a60855042c8008c0a1e0169023682854030a09210205826341342005d04d8824ec227201ab014e80c7c18320c9702aa8066c033a0cd300138005c0476022f022382d1410c207170017818f40eba0feb074b800f60b920b348017c1c5c10c20867042a8102c131a09b10510827ac1cc205e707f58171c0b9201db074b80a440ede077704be821bc2522109705f04008e081610ad015e803a425d60f82800ac27ac10820a4d052384954143a0a1b050f8001c00420081001280fbc0812092100878008c005e0015085680284109600af017680bd4213604b900af814dc10a6085507c1806940aaa003c8057c212c143a0a1b04f58287c167e0a89036180b12014309eb00dd80bcc1db1003d850f827ac1436010f0204829a40742092100cd806740302086103bc8267c0c020853001e81c5c0c62132d04278039401420b3f054481afc0b6900a184298267c13d6016909d584c1c19a60017095f400a613d60029059f400f610a60a1f04f58286c021e09210300829a4149a0b45000b808ac25fe03e904278376401ca0ca709d5824e40079001580178008c143e09eb050d82104149a0a47092a8009407de010f04908102414d2002101d0802040c020007000a8287414320a15028782c541bd60a8f042f824ec05da02f3017a8426c10961083025c81de410a6053702a38028c27c60cad0a0a81554033a01810430801dc0e2e0b45097f808ac0aa10077874b84cb40df2084f0437800fe07fe0f2a8017c008c143e09eb050d82104149a0a47092a8009407de010f004080084000e0a19075f80af4056e0fa50856837ac0a1e085f024b824ec05da00b3084d4008e143e09eb050d82104149a0a47092a8009407de010f04908102414d2002101d0802040c02000700118267c057a00af001f80c640642007309da801dc1bb2038f04278353c0336019d00178060402160861042980fa41f060cd3097f82c840142079705a7842bc0bc213d28087c0df4030a0ed88085c213c0642092104f58066c033a0181043080fa4082e07030669813541a2a01668050c0c84124204090300829a4149a0a1b04f58287c1642079702ac802841476037d00cd80674005e018100b98218407d2132d020b81c0c19a604e102ea8177425fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe41006e82d1410c20717087282e0401b70b570437402e60cda13dc8007c009c00460607018f80a7403a6016b00b18005c142e0015043380bcc109602ed084d80bd414360a1d025c814dc10aa040b04c68268402be085302a3827ac10820a4d05238495402d2005d017380bac1362093b042b8295425d200ed07ad80a3c1c8209c100ec809ac03ae) (ReplayFast.packedGroup 1 0x14b843782b94049a02d309548379403ae014982b3807320277076f05d482e0419d20b45038d8144c1d190131830380a74002a086704d8827ac051a))))
def a20 : List (Nat × Nat) := [(7,0x2820b004c822c10807903881bc09e004), (10,0xe104c822c108004), (11,0xb004c822c108071037813c092004), (17,0x2820f8058026411608403881bc09e004), (19,0xc8058026411608403881bc09e004), (20,0x1fe0e1057822c10804e), (23,0x7e83801ba0da06a0330138061), (30,0xff07a83601ae0d5063025812a056), (31,0xa003000fa07102080f806e035), (59,0x5002000f907b03601aa0c00548264116078038810407c037), (64,0x13605b01d80e603e01d80e006e026), (80,0x38411608403881bc05e004), (87,0x70832016008b04201bc09c02e), (89,0x73032018e086037817c09e046), (92,0x3e41d20c905b029c10c026), (93,0x13605b01e40e603e01d80e006e026), (109,0x16007e0380116080030816009a020), (110,0x5041c00c9045821010007103401740b005502800c0040004), (114,0x2020ff07c821810807c), (117,0x192811601e), (133,0x12805402100f207102080dc00e004), (135,0x70832811c086042012408e007), (152,0x2820ff07c83a0192099045821010007803881a00b004f02400c0040004), (157,0x9b03fc1fa0f907403601aa0b604c821810807801f00dc04c007), (164,0x2980d5066032418a06c02e014009a04a), (165,0x5c02c014c07e03e41c00d806a833019208b04402000e206f03401840a004f0268120060020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd3091e80634243a0caf051e801741d0901838433827ac28d20eb5077c821841cd6061f00bfc1c0c082e1466802bc21b40c0e0a1704208291c01d2144500848005410ce040b04c68266c001e09b104f58293424aa093b02c88063400ae009d008880a8c02c60c0d0438824cc28d210e480b1c1c641e2501118436826c413d6084105268291c24aa093b088680774168a026707218426a013b0a730404801c60d5e015e802bc27ac10820a4d05238495410da0607050b81644031a00f90427803a4288a010500848005410ce040b04c68266c001e093b042b8294c107e0a55084e83ec400ae0933004e843941cae01070669810bc10e20b450a3480884194a007108fa4015e002a08670205826341336000f04d8827ac10820a4d05238495412760cb7065a8015c0621009d8533828f413d6084105268291c24aa018d04368181c002a08670205826341336000f04d8824ec126610e50083821c428d20267015180cac0792031102d78027417fe015e8083c21b410ce040b04c68266c13620719007681cdc0ede0707043780b540492007b893880c4200af10dd03038333c0b1e0591000a8219c0816098d04d88286413d60a1f042080b6405aa02dd08578439419b6055f0a17851a4051a0291084d8088404d6076f05a281c5c0af6107a8011c266c151a0a9307c5842ba001f00150433826c413d6084105268291c24aa093b042b820e405e6084b00078258414e60a6f0538829b4215a0855042384dc4131a040b00118058c063e0c19002b80d64020e10e707694015e0046016304f58210405e6084b0007829bc215a137105368211c14e20855053980bb4213602f505268291c24aa093b050e8015c288a0541003d84804020e048101c64015e02c609eb0420842b426e20961051c82904147a0a4d05238495400ae00e9068f83c041d7e02bd0427843740a02060702c884f8c026a0c96803dc0bcc1096000f05368211c12c209eb042082934148e1255049d829bc215a1371000a8219c13620a71042a8263400460c19049980ecc063e01630205829cc05da109b017a828740a8204f7038c848040902007b075f80af401da10dd087281dbc0c0e086f039b809240686126e803dc3b4400f50023800a8219c05e6084b0007829c410aa040b04c6827ac10820a6f085684dc414da084705398258405da109b017a826c4149a0a47092a824ec143a002302a08480402fe01110436405fe090210ad008380e3421ce015909ca805ae013a0b488088c008c002a086701798212c001e0a71042a8102c131a09eb0420829bc215a137105368211c14e60a39051e80bb4213609b105268291c24aa016b075f804440bea0607030482d141c1608588088c27ac10820a4d052384954002a02ed084d8003c147a0a3901798212c14e60a710537842b414da08470011805ac1d7e0719027b8287405ea05410900811fc02220cdb03b781dac0e720aa5080140446004604f701798212c143a02f501768426c0a82120102408005410ce000f0538821540816098d05368211c14de10ad0539828e4147a09b104f582104149a0a47092a824ec10ae0a53041f82954213a0fb105e68356401d20105072b8334c085e011105a2405ae0e3204f70433821540816098d0526827ac01da076f043782f34020a00f90427805ac0c1211e700bec10bc02e70b4501108490a02d7084f043780b5409ee08670205826c4149a09eb00988181c23ce0737021784d34283612428098c2164057a012b87a7803be06420be08076c27ac108213710433826c40e6a0b4b030381824168a0859015e8382a00470015043380bcc1096000f0538821540816098d05368211c14de10ad01768426c05ea09b104f582104149a0a47092a8287410a600570074844e417f6138f09008213c19b6130709ee82b0c1d36026b0011821b401c7050106754008e0816098d0974840540215000f81798212c05da109b017a8005410ce09eb042082934148e1255050e8286c02d204b900af801740a6e0853042a82684131a040b00138285c001e11390673803bc01da00e30074821b4109e10ad0303802e41d5a0123066d81dbc1c71000f800b8009c142e0015043380bcc109602ed084d80bd414360a1d025c814dc10aa040b04c68057c10a6054704f582104149a0a47092a805a400ba016b014e8008c0c0e000f005c804ac19b6076f009d842ac026210af0546816442726050f05b682d1402a302210720404c60ede00150433826c413d6084105268291c24aa093b050e82864048e028d011082d140e2e0b4b039d8143c0a020513037b842b4109e0bf909b88418c1d9d012b809880c1413d60169017a80bcc1096015f042082934148e1255002e8009c004600b900078181c0766029d000b8005410ce02ed084d8286c143a04b9029b821540816098d049d8215c14aa014b012684aa403b2026b01348097c04c60c5b05a28313418920ff900a68143c215a130709b8804ac257d014d838b83ec4107e0a4d05238294c10820b6d039b81dbc269a03a509b58045c1cf5014b84f582104149a0a47092a8017401720607050b8005410ce040b04c682874143210af087282a342792020302c88088427260b45028781c5c16da073703b780d0c24de03a50423849ac023a04510427404c613d60169017a80bcc1096015f042082934148e1255002e8009c004600b900078181c063e0017050b8005410ce02ed084d8286c143a04b9029b821540816098d04d0826c414320a55050f804c4029610af087282c34151a0221010181644168a139300a68143c17c20b6d03b7821bc0c5202d702cf4052e05da109b01798212c05ea0a1b050e812e40a6e085504d08005410ce098d02058009c002e00230007827ac02d2015f042082934148e1255002e802e40262031f014e8074c02d6085302a3826c410760a1900a5842ac04420b4500a682f8423760ae5016d8211c19b6029303b78213c169600e302878468a029b0607050b849641c86050f09834052e0c0e0a1704298219c136209eb05b7804ec0295) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe90a22804140212001504338102c131a099b0007826c413d60a4d092a824ec14320a55050f8015c0cce0ebf032c81984225e030f085780cac0306109b02a081c64030e015105a28302c085e120f0a12813a41fe204c9035a84f640ede086f05d8809240b3e02910564809ac0ec90187850b8213c12760a4d050e8286c13d6086109328494c235a) (ReplayFast.packedGroup 1 0x20f060700b18219c0816098d04d882864143e022f008380a340b1a018b81258168a030f0a8d001183d14215d005784368181c142e00f9042782104148e))))
def a21 : List (Nat × Nat) := [(7,0x26411608403881bc09e004), (17,0x2e00d10648210100071037014005a004), (43,0x140068032415e09904582100f0071027812008203901680a4010004), (56,0x3c419e0b705802bc11602e), (61,0xfc07802000fa07403881b80d805c028010406002d), (78,0x3c419e0b7057822c0e204f), (113,0x7f83f41f20f607402d4132078), (118,0x8003fc1f20f607403801700990458210100078038813c052020), (119,0xa483c010007103601a00a0041), (131,0x5801fe0f9070034019a0c905c02dc16a09904582100f0071037015409e04c024810405a029), (136,0x14e07883381920b804582100f006e030813c08c004), (149,0x78032010007103601a00b00500278124082007), (152,0x78032011608003881b00b00500278104052007), (165,0x5f02c00ff07c832416c0b0053826411608403e81e00e206c0260120082004), (166,0xc9817c07f83e41d00d806b832417008b04001f40f006c02e013408201e), (168,0xb0038010006102b815409e020), (177,0x7f83e41e20d806482e016e078), (181,0x129036814007a030016808001c008), (185,0x6c035814009e04c822010c0840308164068018), (190,0xd805b828013c09904b822010c0840308164068018), (191,0xf906e03541880b504c81840b2054), (193,0xb003e41c00cd06482d413208b04001fc09e020), (195,0xd10648210100071037014005a0290100038010004), (197,0xd0066832818808c03081740aa04c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85900db806e426e2093d0179806fc038a0009004482cf400a607f503f7802d407fe07f101f98336c19b2100f06cd8401c2012076d037781fe40c62075905a2814841e36084f00f0808e2016b07f304f582794167a0933016c82164137a0841042184dc416420a6b058a84c44010e0dd107758500402e207f7028d8071c10de01cf01f384df401630bf7066c402261d7e06e303348199c0dca06e1032f81b44036e01b9036c806fc038a000901798210c133e09eb04f28210426e20a1d050f80fc4081603fd066c82c8419b6100f06cd8401c2012076b0377814c40a76053703ac8214c0a2e0ebd002ac02d426f900538179824f41086099f04f58279410821371042c820ec23420b3d0029820f426220b1504af829ac27220855008283f9c25320bee8029c27ac13ca0b3d016c82164137a099f042084dc414d2008703008374402e20039066c838ec1f020ee3013f8067200730a69049980b6413d609e501f380fcc19b60b21082d833940a16084f00e8845aa00130933016c80bcc127a085904de8210c133e09eb04f28210426e201bd04af83e5c162a0323019280c6406360321098880024109e0501001c8014c167a008706e8805c400760ce5003a8366410de015307b682c8200a70321018d8257c133e09eb04f28210426e2085905268291c131a098b099b82c841dd60b29028c817ec07d20d990669800ec24aa0185068a400e610b209bd0526827ac13ca0a47042081fd400721255000a83d3c030a12ab0433400e60fe602d9042c826f413d609e500b8843540332028303fb83744167900098421827ac13ca084109b8806f405e602d907cb80c840636031d018c80c94076e095f049e82164137a099f041d8468410ae083f08a6808e400720d8106ec837540a1a0101007c815640aae0053002a82bf417ee0d930299804a4184e08710058840ec246201710826802240fea086f00cc80024018a0f3106eb8182418260f7306668090a038b084304f282104108e029308118070e17f2084e80dfc286413d609e5050f8216c0352101102d0406f605b213cc80dcc210c143a0a1b04f58212c02be04bb04298016600b213dc80dbc27ac13ca03cf059f405b6045e040b04c6826fc05b20933099b805b4048e01d5014f840bc038d01b584f5827941082084309b884e1c202e0847014982fe4204501b3854782a14035711f5042f406a614320a1f07da8216a034b086f050c827ac13ca0a1f03828173c26760f2480d0c140426e5019f8523827ac13ca0a4d042084b8c0a1e051300cdc210c057a101680c8c1dec1c19011d838b8211c0802098d050e82864148e0a5303bb829e4265a084f008e8066c09420191037182ea41c1a052680cdc1ddc0db2068b09ba82d2c1c1a0705028982f120323071703bb84cb4109e011d0423829e408020a1d050c8291c14a604a10811806440a4e083705c083d0c0e8e06d1028984aca03230777038b8279414ce0181070681f5c08060aa5098640566131a09a10007827ac10820a4d052384954127600150117842ac04760227097480ff4137e02d7018880c7c076e03250195832dc02b2093300e1806fc037212a904238067403be026b034a80af41042015d07d2842b4023a050f00bbc2c64109d015984df82634134209eb042082934148e1255049d8003c07fa02d70188832dc0656032501db80c7c044e0863038b82864143e022f0855808ec25d20159013d8094403ba0a85031e8168c0ade056d00ce80af426a60fa5085682ea40a1e0177039b81a1414ea05c503788125c0bd20187856283fc202b3098d043181c5c002a02910135809a404be011700ae81d440ede0181039c8144c02b1015d843181c5c148e084101d284d340302015900ae8339c0a26134f0a2281cdc085e0aa30272843bc02ee0abb0093c1a141fe10117841c82884143201168091c21840ade01bf000a8219c081609b1000782684061e032b01db80c7c131a0839051082864143e0fb502d18187c0c3a0eb50148821bc2136026b01348097c05ae0187008bc049c022e012306634061e13d60b45038b821bc10c2001504338102c131a09a10523821041e5e03a504ee84d3413a6132501a680d24030201590673803e4270e144507d2810bc15e6113c80c0c142c0ef6073880bbc21bc108e069b009182b1c1592076503b684d3c0ef6015c8074c27ac10820a4d05238495410b2018504908005410ce040b04c682684001e09b1049d82864143e0177007480edc06420cb7096b83d3c0aaa01bf00c08089c0476086d043082d140ade0fb502d181b640dba02e3034481a340d0e067b030f8386410de084709c68048c1795017784f582104149a0a47092a82164030a0921000a8219c0816098d04d8824ec14320a1f015e80adc1f4a10ad043684aec030e10ab011780644285e028d014f850f4033e017702d04064610ce085901178286413d60a5505238287c0d120aaf0346821bc2022084708698063e176205a280c3c0af41f4a10ad015b821b42576050f0668827ac0bf60187036e82abc0d1a0733038182e12030f02bd08568100c14ce02b704368143c14fa0cd104f582104149a0a47092a806141242001504338102c131a09a10007826c412760a1d050c8287c1f6a082300848079405460c0d04998070c1d720eb506738426c267a14448084c21b4002a086704d8827ac10820a4d052384954127601dd08868099c168a109b0083c1ddc169500e984338102c131a09a104d882864143e03150171803a410c20fb5041180714036e0c0d00ef403a610b2086704d8827ac1082083b08d082864143e022f0a1f850bc1d110057807c8213c10820a470074851140212086d000a8219c0816098d04cd8003c136209eb0526849541276060700c38015c030a02bd008380c3c062a081100b180b6402220871085780a8c0305010784f582104149a0a47092a824ec002a086704d88003c131a040b00c3803e4109e00e90a22804140212086d019583d14215e0183084d8041c10c2125305a280636044e0e408083c041c10d9) (ReplayFast.packedGroup 3 0x57032304f58279410821371042b8291c149a0a53041f82954213a0fb1000a813dc02e2003b086a806740332104d00f983b8c00560b290062c10bc1ea50051842b8291c149a08410529820fc14aa109d07d88279400a20d95068b802d6002a0c668044c27ac13ca0b21050e8286410820e0f028d8213c17f204a6803ac257c10ae0a4705268210414a6083f052a842741f6209eb04f28102c07fa040d04c582c8419b60c67028582e7200a70933016c827ac13ca084109b88266c167a0799000a8374402e2003b068b8339400ea005104378055415fa03e70590840dc19b10009875f8287413d609e5050f821040dc60669033381b940db206d103708197c1086))
def a22 : List (Nat × Nat) := [(4,0xf907883a4116071), (21,0x5c42900f907083381980c805b826411608803601a00a004d02480b4052021), (28,0x3e41e20e106e82b013208b04081fc0e2050026811005a029), (40,0x2500e1054022c0d003701800bc05a029), (41,0x5302500f906802c015009904582040e2068030014009a04901780b4052021), (42,0x25e0b605a02b815008604201a0052008), (43,0x5001920af04c822c108078038813c08203901680a4010004), (44,0x3a416c0a8053821806e029), (58,0x7c82c015a08b04081c40c2021), (68,0x8003f41f20ec07203441600ad054022c080029), (88,0x78830416e09904302100fc040), (90,0x1648afa0e10458210030004), (98,0xb2457d070835c1aa0b805b8264110018), (116,0x3c41a00cd0640264116084038813c082004), (131,0x7f83e41e20e806b82e0132078), (132,0x14e07883a019c0b804c822c108078037013c08c004), (139,0x8b03e816809804101e807801a004), (142,0x1fe0f907883801b00d706a826411607d03c01c40d806102e010406002c), (145,0x3e41e00d8068033413208b04201e00e206802b015009e045020806001a004), (147,0x3c81da0e6072033415a0a2), (172,0x14807f83e41e00ed066832013208b04201f80fa071030816409e0490230104010004), (174,0x2f814007f83f01f20f007683781b00d5066826411608404001f80fa07803601700ac04101e00c0040004), (182,0x3c419007103401840aa04d024810405a008), (187,0x7402e015a0a90458220068028), (192,0x7f83e41ec0f406c0304132078), (195,0x1e40ea072031c14e0a2), (198,0xb0038010006102b813c092020), (199,0xfc07003681a80d0066832818809c04601f40aa04c), (200,0x3fc1f20e806b8304132078), (205,0x6002a0116080038812408203801a80b4040008), (207,0x7c830017209904582000e204902080d405a020), (208,0x7c83d81d00d806a82d4132078), (210,0xbe03f01f20f507603541a0095045818408202d), (212,0xec06a834011604c), (213,0x78038019c08b04001fc0e20680308160060020), (217,0x78034419a08b04001fc0e20680308160060020), (218,0x3b01c80c005802a0116080034010406a020), (219,0x1dc0e9068032011604e), (220,0x1dc0e905802a011602e), (222,0x100071034013c09a02f01680a4040008), (223,0x1d80e4068032011604c), (225,0x7202d01500a5051022c108029), (226,0x1d80e405802a011602c)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 0 0x2b818c8014415fa028b019180b64081208590029828ec15120a8f042c80c840055
def a23 : List (Nat × Nat) := [(21,0x5c41f20e105802a013208b0430210102071034014009a03001780b4052021)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2651 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2651 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2651 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2651 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2651 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2651 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val) < 2651 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 28, outRef (448+i.val) < 2651 ∧ newAt (outRef (448+i.val)) = (448+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 476) : outRef (i) < 2651 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 476 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 476 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 476 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 476 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 476 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 476 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 476 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 476 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 476 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 476 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 476 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 476 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 476 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 476 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 476 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 476 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 476 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 476 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 476 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 476 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 476 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 476 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 476 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 476 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 476 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 476 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 476 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 476 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 476 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 476 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 476 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 476 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 476 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 476 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 476 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 476 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 476 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 476 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 476 → wantedMask (newAt (2432+i.val)) = get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val) < 476 → wantedMask (newAt (2496+i.val)) = get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val) < 476 → wantedMask (newAt (2560+i.val)) = get4 s24 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 27, newAt (2624+i.val) < 476 → wantedMask (newAt (2624+i.val)) = get4 s24 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2651) : newAt (i) < 476 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_21 : i < 1344
  · by_cases hp0_10 : i < 640
    · by_cases hp0_5 : i < 320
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
          · by_cases hp3_4 : i < 256
            · have h := newPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_7 : i < 448
        · by_cases hp5_6 : i < 384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases hp7_8 : i < 512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hp8_9 : i < 576
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := newPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases hp10_15 : i < 960
      · by_cases hp10_12 : i < 768
        · by_cases hp10_11 : i < 704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases hp12_13 : i < 832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hp13_14 : i < 896
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := newPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases hp15_18 : i < 1152
        · by_cases hp15_16 : i < 1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases hp16_17 : i < 1088
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
        · by_cases hp18_19 : i < 1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · by_cases hp19_20 : i < 1280
            · have h := newPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := newPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
  · by_cases hp21_31 : i < 1984
    · by_cases hp21_26 : i < 1664
      · by_cases hp21_23 : i < 1472
        · by_cases hp21_22 : i < 1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases hp23_24 : i < 1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · by_cases hp24_25 : i < 1600
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
      · by_cases hp26_28 : i < 1792
        · by_cases hp26_27 : i < 1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases hp28_29 : i < 1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · by_cases hp29_30 : i < 1920
            · have h := newPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := newPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
    · by_cases hp31_36 : i < 2304
      · by_cases hp31_33 : i < 2112
        · by_cases hp31_32 : i < 2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases hp33_34 : i < 2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hp34_35 : i < 2240
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
      · by_cases hp36_39 : i < 2496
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
        · by_cases hp39_40 : i < 2560
          · have h := newPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases hp40_41 : i < 2624
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := newPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f h i hi
  by_cases he : i < 5440
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-5440 < 476 := by omega
    have rr := routeEq (i-5440) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 5440+(i-5440) by omega]
    change Replay.Sat f (wantedMask (i-5440))
    rw [ne]
    exact good _
