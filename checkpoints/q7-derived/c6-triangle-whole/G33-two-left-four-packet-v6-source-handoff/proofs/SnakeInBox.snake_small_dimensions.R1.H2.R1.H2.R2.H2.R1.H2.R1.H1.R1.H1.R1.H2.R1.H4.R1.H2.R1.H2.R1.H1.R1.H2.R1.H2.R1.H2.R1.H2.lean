import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xb2c2c6457511809cc82909ec27807cc23623bc23523ac23223a911706d882506e41b8066085a215085320d11160ad42b613c02bd0ae42b7445425b098825e08b85e808b02291788228143018a13881a6069c24606ac1aa0b902250b7c2dd0b70180087c21d0a60218084c1d205cc16f else 0x332cc411a686992fbcbee2fb457110244082fa84072f9cbe645ed15244782d10b502ec2e2cb892f50bd32e14b830bb8b8708e8bce2f302392f2cbca068419f067917a4474a0345e516f454114344705c923605ce17305ca45e114213c44f513cd141135116c457914d45011190b042c2) else (if page < 3 then 0x45291232d8cb602d7cb5e33d91b6465917f45d51222d34b4b2be4b382ce4cd02b50ad335e51af469d17d45cd154451d1202880a282884a24288ca22283ca0b2834a0e2860c512858c4e25d096e2fd4bf42fcc8d223448d035cd1a6464d17c45c9153451911f1e3c7701db476e310c774 else 0x25689602574ecf2394eb63fa4eb43acceb23f94fe422e48c122f88bd2138fc63ef87541d487503bac6801778eae3dc4eac3aacea93dacea816a85ac3d28e623984f433d08e5e0f583d80f703da39d0e5a3a84ee43b8ce573b2cec23a58e933a481fa39e4e5339311ba46dd1b246a5180)) else (if page < 6 then (if page < 5 then 0x3ffd0f136190ee35f0fdf3f790763f810e634e8d3134d0cec4268f934274f943e3d09e3e48cd94318f623d8507041bcc6f31b0f093c210963b78c323158ef24180c60318cc623af507e2e64b972e58b9b2e68e6f4154b2c2cc8b2f2cb8ac62b00ac22b04f50406c9e527e49e627b89e9 else 0x35e8d4233e0ce731dcbf82db4b592bb4ad628d4a1925ec8f6234c86120f48201e7077817cc51d103c2f10aa424007a01a238f4e3b38e0e3738d8e2a38a4e28386503f41090cb432904343d8e10383d03540a902940b50bc374cdd13734dcf373900b40290a540390f3364cd944005000) else (if page < 7 then 0x1c9070b1d8c6b819d067019a865f194464318ec629187c6141a1c60b18005a0160c57516c854214d452a13244b0127c494122047211b4465117c45610f84370f383bc0eb439a0e3c3860dbc3e20d543400cac3180c1c3060bf83054150b793910e3f38c4e1e37fcddb36a4d9a3640d84 else (if page < 8 then 0x644186060417705c8227062417a47d11f347c51f047b0e203810deb36f4d243480d0c30b8c2a3074c0c2c90b182c48b022bc8a5227709d827149b4268c995254494224c89222458901226086738cc81c389c8193834dc534dc8051fecb311fc4ac41fa49f71f6c95f1f3c8c01f0c742 else 0x3a60e6d3994e5c396ce543948e4f3c88eb03a98e663974e55290cde7377c8f423cc85d2180b952e5085e2e4cd7435c8811202880935e0d7533305f03328cc812fc4a9333c2a80a9cbf00a98beb2fa42a52f40bcf0438bf12fb0bae1f7c7c61eec7ba121c44010c443008b4217085019a)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x4388c4d25650e1438cac542cd01c44010ff3fbcfee3fb50f23f4906641950643f110e043790dc3eb8fb93ee10f543a0fb6437d0dd3de50c73ced0b000050ac3c74f2d4330f2c42ed0b73cad0af42b50ab2ef8e8f41c906d3a31059416105739250ae41cd06e3eccfb13ec0faf3ca0f21 else 0xa50291419ce45096470e09c4c570120c480ff04033da0b5b0afcef30b28f3c3b7004701190b1328cc4741380573c680490df8f123eb0f1b05f42c00b40f231d78e474288e6e07f01fd3eb4fab426cc583e6904c412d0153ea8fb53e6cd353e750140bbc5b11a189e41e400263754b5c) else (if page < 12 then 0x2ccd1e927f51e827fca76479c8c2479886b231096247951e347891e10094e4147791da47611cd47251c847191c547051bb0a4ce233850d3b34f0c792fe8c3430d4bab2cd4a772590d4c31ed1eb00a0032424cc363280c4a3c5420d1d582c73b990954250f593e5ce4a39181c70a48290 else (if page < 13 then 0x828207081420c0818201080cc6731d0c732dc4bc42dd8b422d04b402b7ccf32140d7f1e4cda5369852e1a2068a16cc5b5008c2f30bd042f0f94daa36acddd3770dde3518d873514d701aa87b81edce0b38f8e2f47dcd4d47d4ca132a0c7a3288ca92eb11ee2eb51ef2b1d1ea2a18ac9 else 0x281c25f0b141ea19e867719e467f19e09751e30d4a41f4d4b27cc26e3290c370bb44123728dc335b8cf91ab0dcc0ae8fbb42c8d443ed027d284404330e86e534a8d6b003042e10a04231084200211426417645d717505d217545d107f82860a2c28d0a282890a2028e0a1c2820a1020b))) else (if page < 16 then (if page < 15 then 0x2fe434525c077c27bc9f2312cdcb10709f61e7896537509c027e87a225c87100cbc9052410f0a312477e3b7c3a90f90c4638d4e2c3be8785284ca09284878740f026f34a078e3ff4b4609683300bdc96f25cc971277c24209140332f242e619f04f410401a80ae0270287804e1e342ab else 0x2804f7e3e00ef73df10254014f8c3d6cf7d3e24ef9409d007441110540ed0da3e350fd1e0496c25983ff25ac97625a45ba232c8cc231c8c634f8e1538c0b3634fcdd910083ed0ff43e90fec4043e550373e85031405c7660940d4926b84013708cfa1044a140d18bf209e432e2fdc784) else (if page < 17 then 0x40911033bf4a343c00fd93fd068c1a347971e607991e6cff13bf90031da8b6b1e68a312d4cf7f4060f823fe10393d5cf583bd8ef83e80fa23768d3d3760f8b3e28fa340650461dacd403ea501a4129053435d0d843ed0d943f0a7b29e496a1a485bb16f05b616dc5b92808a042818768 else (if page < 18 then 0x9487a014e05a72754d912f9499827a825600d015a38b49e81e189eb0e50d41088c2810c786a50fd803000d875801609e3259c04008702c80b3004b1d8024a090c2aa390c9e13ff82ac103426609102cf3b68efc1dd8f981d4d01d3d78a731a406931a50b582bacfd63d70fda3f6cfdc else 0x11f8266467b1e84265389869727f078309d43d52fd8f0e094477d)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x29112281c282d7185c25d1f642d6292c0340fbd228228522811e08e318d0fd30b50a0c48a122848a06bd000107c1aaca04175c63e09785d83f542581ac06ac3034c0c27192280d5c3a91ab425a2a9c61811942e910982d5094d02b09642563f80b1d011c04c099c27b09c827a0004c16 else 0x48a122848a122848a122848a122848a12280a4922848a122848a122848a122848a12280b35228190522848a101e48a0a481edd00348a122818f122809f828048a12281aa835b0574a3e23d9228104ca4a3f48a20273c254057122848a06a900d47c130446ae09d4a2348a122828b4a49) else (if page < 3 then 0x48a122848a122848a122848a122848a122848a122848a122848a0eb848a122848a122848a122848a122848a122848a122848a09c548a122848a024848a122848a122848a12281788a3f48a122848a122848a122848a122848a122848a122848a122848a122827f922848a122848a1228 else 0x18cd22848a01820b3d228394122848a1228182922848a122848a122848a122848a122848a122848a1228100122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a1228093122848a0a2648a12283b9d228)) else (if page < 6 then (if page < 5 then 0x48a122848a0db9091d22848a122848a122848a122848a122848a122848a0c7348a122848a122848a122848a122848a122848a122848a0c1f48a099048a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a1228 else 0x48a122848a122848a122848a122848a122848a122848a1228265122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a1228) else (if page < 7 then 0x48a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a1228 else (if page < 8 then 0x48a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a1228308122848a122848a122848a122848a122848a122848a122848a1228 else 0x48a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a12283f8522848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a1228)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x48a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a1228 else 0x48a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a1228) else (if page < 12 then 0x48a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a1228 else (if page < 13 then 0x48a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a1228 else 0x48a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a1228))) else (if page < 16 then (if page < 15 then 0x48a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a1228 else 0x48a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a099548a122848a1228) else (if page < 17 then 0x48a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a1228 else (if page < 18 then 0x48a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a122848a1228 else 0x48a068948a122848a026348a122848a122848a122848a122848a1228)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x25c0ae03700f806002f015003a5c0ae03700f806002f013003a5a129968446580ac01e00c005a02a0120032580ac03600f006002d0150092580ac03600f006002d0150032580ac03600f006002d0120032540aa03500e805802b011002b580bc05600bd603b01780afb01780ac017ac05e02d015de02d015802fb01780b405729088ca015003801800a404c0240044a015006801c00c00520260124a015006801c00c00520260044a015006801c00c005202400467017809c00f9c06e02f013e701780a404fb80bc052027d405a029012c7c2231e04f00f804001f00d005801d1e04f017804001f00d005801d1e04f017807c02000f806802d1e04f017807c02000f806801d1e04f017807c02000f805801d1e04f017807c01f00d005801d1d088c7013803c010007403401400647013805c01e008003a01a00647013805c01e008003a0140065b01d806c0176c07601f00ddb00f806c017d807403600bec03e01d00dfc03a01b005ee01f00c805fe01900b801f500e806402b100480140040011007003001110048014006001100700300111004801400600200088038019100480140060020008803801110048014006002000880300113c05e01f007cf017803c0173c05e011007cf00f804401f7807c02200f9e011007801e7804401e00bf804401e00b9a02d0088036680b401a00b9a011006802e900c804401348064012007c8044012007,0x103a0fd60f720f5c0f460ee20e7e0e1a0db60d520d240cf60cc90c9b0c6e0c410c2b0bc70b630aff0a9b0a6d0a3f0a1109e409b709a1093d08d90875081107ad0749073306cf066b060705d905ab057d0550052304f704ca049e0471040d03a9034502e1027d024f022101f301c50198016a013c011000e200b400860059002c0000) else (0x7f030817c0b7840be05b027fd02e813403b840ba04d00efd030817409bf40ba05b026e102e816c09b5806c01e00b205602a0120031c40a204d008e10288134023c40c2051026d10278134023c40a204f026e1028813c09b4f097d3c23f4f088d380dc05e028013c09404600753819c06e02f014009e04a00767813c08e00fcf037813c08f9e05f027811f3c0de04f025e7817c09e04bcf027812c08f7c09e04b023e7814409e00fcf028813c08f6c09a04b005eb02d81340979604f026812e7813409600bd604f026812ed813c09a04bc7033811c00f8e04f023801f3813c08e007a084be82111fe03f01b80be7612f9d84b67611f9d8476761119d02e807c03c01d80c805401a9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401a9d02e80f403e01e00ec05401a9d02e80f403c01d80c805401a9b84be6e11d9b02d807c03801b80c804c0169b02d80ec03e01c00dc04c0169b02d80ec03e01b80c804c0169a8476680b401e00e006a03201200525e12d9784a65e11f9784765e1119702b807c03001780a804c00e9702b80dc03001780a804c00e,0xccf0ca10c730c450c170be90bbb0b8d0b290afb0acd0a9f0a710a430a1509ff09e909d3096f090b08dc08ad087e084f082007f107c3079407650737070906da06ac067e0650062105f205c405ae0598056a0554053e0528051204fc0498043403d0036c030802f202dc0278021401b0019a01360120010a00f400de00c800640000)) else (if page < 3 then (0x17f08edfc2237e07f02000fe07a03b01b807d7e07f02000fe07a037017807d7e07f02000fe076037017807d7e07f01fc0f4076037017807d0207f03b817efa171be84eefa12fbe84b6fa111be03f010007d03d01d00d803cbe03f010007d03d01b00b803cbd03e80f807b03901a80b403af606b02d80efe81ec0b603bfe07d03d816ff81dc0ce037f207703380dff81e40ee067b88586e214fb884bee212db8847ee211db88446e008003881b80d806802800c2e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3f81bc09e02fde06702780bf781ac09e02fe206f02780bff81c40de02ffe071037813f881bc0d602fe206f035813fe81b409a02de206d02680b7e81c40da04dfa06d0358137881b40d604df207103480a7c81a40ce029e206903380a7c81c40d2067b0853ec213bb084bec212db0847ec211db08446c00e004001840bc05c0280083f817c09e01fbe05b027807f0817c09e01ffe06102f813f0817c0b601f,0xc7d0c670c510bed0b890b250ac10a920a7c0a660a500a3a0a2409c0095c08f808ca089c086e0840081207e407ce07b807a2078c07760760074a06e60682061e05ba055604f204c404960468043a040c03de03b003820354032602f802ca029c026e0240021201e401ce01b801a2018c01760160014a00e600b8008a005c002e0000) else (0x2f01600ad055029011802cec05e02c015a0aa05200b3b01780b005682a811802cb1056829411bd40ba05602ac14408a0157582ec15608beb05d82bc157760af055822fac15a0ab045dd82b415608beb05782b4157760af05682aee01600a90530290110028e805c02c01520a605200a3a01700b00548298110028e805c02c01520a404400a39816c0ae054029c144026b705782a414f6a0ad05482977817c0a004f826811c01ede05f028013e096047007b7817c09f04d025811c01edf04f826c11fb80bc050027412808c00e6d02e813c09b0490228035b60bb04d822f6c17609f04ded827c13608bbb04f826c1177609d04d822eec13e09d04dcf827413608bd8050026412c0940440063601700a004c8250110018d705b827c12fae09f04b821edc13e097043eb827c132097b704f826412f3e09904b821ec01400910470230110010d0058024411c08c0440043401600a00488238118010d0058028012208e04400424411e08d044e7827c11e087cf04f823c1179e0af048823f3c13e091047d7824411e087bd056827411b5a09d0488236b413a08d045d6824411a08b9d0488234117940aa04d023811808b005548264122089c9054822410f32091044821efe17dbf85c6fe161bf853efe12f,0xe760e200dca0d740d450cef0cc00c910c620c330c040bd50ba60b500afa0aa40a4e09f809c9099a094408ee08980869081307bd078e075f0730070106d206a30674061e05c80599056a053b050c04dd04ae0458040203ac0356032702f802c9029a026b023c020d01de01af0180015100fb00cc009d006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0x7883b41d60adfd07883b41d7f40ee07603ac1940aa0354041f20f1074fc03a41cc0e406402a00d1f20e906482a7c41d20c9054fc83c41d20c9f1074839c153f20f1074839e000e106f03701b00d00307083781b80d806802800c10007083781b80d00500183f81be0da06b033813c05eff06f835c19ffe0df06d827ffc1be0db067ff83841be09fe106f833c13ffe0e106f833f841be0db04ffe03741b40d406602700b9fa0e106e836fe41b20c904cf08364192099f906c835c193c20d906b8327c01c00d10670330190050f006883381980c80480143c41a20cf048f0834419e091e106f834419fdc0de068033c1940c60477703781a00cf065023809dde0cf047813fbc19e0c7047f7837c19e0c7df067832c09fde0d1067813f7c1a20cf027f5836c19608beb06d833c197ce0c7043811f3c18e087023e4831c10e047d7064831c08f9e0c9063811f3c1920c7043eb833c1920c7be05e02ec1640aa04d00ebe817c0bc05d82c815403afa05f02f01760b204d00ebe817c0bc05d82a813403af605f02e016e0b205300dbd81700b7059029812c036f605f02e016e0a604b00dbd817c0b7059029812c036f705b82cc12f760b705a82cef81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02e,0xf6b0f3c0f0d0eb70e870e310e020dd30da40d750d460cef0c990c420bec0bbd0b8e0b5f0b300b010ad20aa30a4d0a1e09ef09c009910962090c08b608870858082907d3077d074e071f06f006c1069206630634060505d605a705780549051a04eb04bc0466041003ba0364030e02b80262020c01dd01ae0158010200ac00560000) else (0x73819f840c3be05fdd02ee881473409b7e03fbd01edc80e6dc06f62031af017d680b6ac05752029a7013d280968c047420219f00fcd806e5c02f220118f007c680362c0171200987003c001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fd0007e83e81e80dc05e01f2000fd07d03b01b80bc03e4001fa0f4076037017807cfc07d83c81d40da05d01ebfc1f60db05dff83ec1d60bbff07d83ac1b7fa0fb075836ffc1fa0fb05dff83f41f60eb8003e41ec0e806c02e00f10007c83d01d00d805c01e3e41ee0e905cff83dc1ae0b7f907b835c16ffe0f907b82dffc1f20f706bc001e20ee07603a01a00708003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e1fe0ef06782bfc41de0cf057ff83c41de0cff107783ac15ffe0f107783aff01da0ea072033015806cfc07803b41c80cc05601b3f41e20ed056fe83b41d60ad,0xbb30b9e0b890b740b5f0b4a0b350b200b0b0af60ae10acc0ab70aa20a8d0a780a630a4e0a390a240a0f09fa09e509d009bb09a60991097c0967091008b90862080b07b5075e070706b0065a062b05fc05cd059e056f054004e9049204630434040503d603a7035002f902a3024c01f501c6019701680139010a00b4005e002f0000)) else (if page < 7 then (0x70035413c06000f6a833813c04e00f6a828c13c01ed504f008c03dfc0d504e01f8039f80d504e01f0039f00d504e01e0039e00d504e01c0039c00d504e0180039aa0ce04e0138039aa0ba04e00e8039aa0ae04e00b8039aa0ac04e00b0039aa0a804e00a0039aa0a304e00735413802300e6a827813801e00e7e035413007c00c70035413006000c6a833813004e00c6a828c130018d504c008c031aa09e04c0078031aa09c04c0070031f80e503e004f941c0060009f803380e004e009e702e809c03a009e702d009c034009e702b009c02c009f282a0050013ce0540138050013d504f00780279c09e0270078027ca09800c004f3813004e00c004ff01aa09003e0043c01aa0900380043801aa09003000435419c09002700435417409001d00435416c09001b0043541580900160043541460900086a8240046010d504f024003c010d504e0240038010d504c0240030010e5048004c021aa09000980433812004e00980428c12001300871c18dc7023404103fe07ffd03efd81efdc0efe2071ef037f681b7ac0d7d2069,0xc5f0c230be70bb80b890b4d0b110ad50a990a5d0a2109e509a9096d0931090208d30897085b081f07e307b407850749070d06de06af0673063705fb05bf05900554052504e904ba047e0442040603ca038e0352031602da02ab027c0240020401c80199016a012e00ff00e900d300bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x11c02e0078e00f003dc01e0078e009003dc0120079802e6007b003f16381f02377ec4358eb034ee5e325ff03f01aa07e03e7e03e01aa07c03c7e03540f8073fc07803540f8070fe07003540fc060fc07003540f8060f007003540e0060fe06a83380fc04efc06a83380f804ef006a83380e004ee006a83380c004efc06a82e80f803ad505d01cc075e00d505d01c0075c00d505d0180075aa0ce05d0138075c00d505a0180069fc0d505701f805df80d505701f005de00d505701c005dc00d5057018005daa0ce057013805daa0ba05700e805df80d505601f0059e00d505601c0059c00d50560180059aa0ce0560138059aa0ba05600e8059aa0ae05600b8059c00d50540180051aa0ac05400b0051fc0d505181fbf81aa07e011fe035414607cfc06a81f0047f00d505181e3c01aa0a3038700354146060e006a8180047aa0ce027008f541740a301d6a82e8074023d505b028c06daa0b601b008f5415c0a30176a82b805c023d5056028c059aa0ac016008f541500a30146a82a0050023fc06a82780f801e,0xc310c100bef0bd00baf0b900b7e0b6c0b5b0b430b2b0b130afb0ae30aa70a6b0a3c0a0009c40988094c091008d40898085c082007f107b50779073d070106c50689064d061105d50599055d052104e504a9046d043103f503b9038a035b032c02fd02ce029f02700241021201e301b401850156012700f800c9009a006b003c0000) else (0x2ac11a08bc7053821f1c12e087c7047821e9c11e087c7044821e9c11208797044821e8c1274608b93045d1821e4c10f16087e6033f6073ea073de06b015ed03580af3811c04fdc0ce027ee067023ef033811f4819c04fa40ce047ee069033ef034819f9808f5808f3808f9819f5819fd817c0b7740b601bf605d02ddf02e816f9804ed804f9816f6813401b7409a00dda05d026d102680376814409b740a204d9a04b006ed026812ee81340973400b9409b5409b340939808eb011ce023940479804f6013b804ea013ac03600bac01a00bd80340171c04e007,0x6c606a406820660063e061c05fa05d805b605a1058c05770562054d05380524051004fc04db04ba0499047804570436041503f403d303b2039e038a03760362034e032d030c02eb02ca02b602a2028e026d024c022b020a01e901c801a7018601650151013d01290115010200ef00dc00c900b600a4009200800060004000210000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0xd880e5e3819c09f7e01ca0bc058022c059a70ce60e5e80717075039bd81aa0be05c028c06dfc0f807b83c81cc0d6f3059fd83cfdc1e7f60eb055f783ac157da0eb055fd83b41d7ce0c7053fb839c18fde0e7063f4839c18fca0a5f5072f68397a41cbe40ea0730390145e60a3eb051f983afac1cfca0a3f3072f58397741b609bfb06e836f5412bea0d5dd06aec8357c81b40d606a024b6c127e60dbd7049f9835f6c1afaa093f306aed83575c1abb40ce066032c11404ae90648227a41b20c9e906883272418e089e9064831f641920c7d1064831f981ac0ce064031c10dca0d5e5064ea8326cc147560a3a7051d2828ecc12736093,0x7b0079807750729070406d206890640062b0616060105df05bd059b057905570535051304f104dc04c704b2049d0461044c04370422040d03f803e303ce03ac038a03750360034b033602fa02e502d002bb02a60291027c02670252023d01f401d201b0018e016c014a0128010600bd00a80093007e00690054003f002a00150000) else (0x6602b01380900468033301580900468228019c80d406603228812408a04347007802000e804c0190007903841b80cf05002480e0060027807a5803c01800b404600c8003c81c20df067828012404faa804f00f803c009b141b40d603f817c09f6007002000c205e02e013c040011b802000fe071034013c060011eb06d82f81780bb055026afc08003f81cc09e03e8f02780bc03e01d808003e01d00768833c11fe00ae04001c40dc06c02800f806002f015003b7817c0a004f826812dbc0be050027c12c08eaa804f008803c00955005e01100780134d0357771b140b4056de05f027c001fe0fa077037817d55025c06e02780f807603001780b4009e40e106f835019e092aa804f017803c0096809001a0043c81be0d4067827c125e40f1077839019e0a2ff079037c1a80cf04944012005001800a4040011007001e5c0ae01f00c005e0230074b815c06702380f806002f0075f02e016e0a6049e782f814009300f7302b81500a7051021b8e0e7067f3833c17c0b0057821eb011406c02500f006002d015006801c00c005d702280dc04a01f00c005e02a00d003801800bff07903bc1c80cf0514001fe0ee07203781ae0be05d828b8e0d7067c001fe0f306782f809fc20de06a83401410007f83f41d60de06782fa000ff07583781b60cf05f4001e20ee0740340161e40ef072033c15e0a2fe07e03e01e40f0072028e000e106a83401410007083781aa0a00304001c20de06c03401410007883b01d00d00585f027803f541700a004c8258031aa0bc050027413401cbe05802bc14608e01758010006102f01700a0020aa800a0030013c01ca070bf03f810007f03d01d809e03e,0x131b12d21289125a122b11e11156110c10a81069101d0fac0f480ef20ea80e370e150d7e0d350cec0cad0c6e0c560c240c030bb90b390af00ab10a820a3909f009a7093608df087b083f080307ba0797074e06b7062005d70566054304f904bd0466040f03c5037c032602e9029f0255020b01ea01a10158010f00b8008600640000)) else (if page < 12 then (0x64a31082e8075920c43888bf20ae0176222fde2005700bb1117e4168034c405f9bf45d105400a2fd174efd02b015002c0145f805400a2fd174415802cbf05d1ba05a9b50581b4c57fafc08a043002800c0049ae1000404ae243c86225c82223c061eff3c377e706ebbb0d3f741a6e98325be85a7690230019da41fc0fc03f01f3b583e00f1c08dda0e00306ef07001835883581a805602a6c406a03380a804ed6069b067013b4e833809d97c190048c900ba01d62005a00d2fc02b0059c58dda0e40326c434d83500a99c8c9355010c0060025540450028009c606771809db141fc0f203f01900b40568003f01e40dc06a833c14009203e018009f0007c83c81c80e106f037419e0a00496e02500f806002f016806801c00c005f903581a80cf05f02ec14009f047007a5c06e01f00c005e0260076782bc144092047f883901a80d1067f203841a80d1067c001c80e106b835019e0a004cc001c80e106f03701a80cf0506d833c1960c804351027c13a09b0436402a013008904300233015809c04682280199809c048023411400c,0xc730c410c290bf70bdf0bba0b880b700b3e0b260ae70ac20a900a780a600a480a3009e409bf09a7098f0977095f09480931091a090308ec08d508b10872084d081b07f607b707780746072106fc06d706b2068d065b0629061105df05ad059705810528049d041f03a3032602cf02930257021b01b70153011700db009200490000) else (if page < 13 then (0x161045012805401a00700300173b045012805401a00700300172d045012805401a00700300177f045012805401a00700300172f045012805401a007003001711045012805401a00700300171f045012805401a007003001711880e0d806801600a112881a0d002844820583400a10307c20ca063012808d0287c20ca0254061ee831808df00e8417c0bc01f00f3de1cf82f817803e01e7b839d05f02f007c03ce806ee0b801c48622483780bda70c9414c02695848307401a32417d828004135895a0ee0374af07701bad4027013001c00c5a82bf827003969813801cb5057f04c0062d3026003160012408a04300480140060025802aa824812001200857e0490240024010afc555049004abf1554120010ed473f07903c00e4070e820f207801c80e1da8e820f203976839f83c80e5d0c1e4072e8470307503900d4064e8071707501aba11c0c1cc0e40330193a01c5c1cc066ba45a7051027804401eba45a9051008ae8169c144022ed20fe07c01f80f1dac1fc07eed60fc03e76a3a1f4038183900c9cf8e2fb141b40d602d015b771b141ac056d620da06a01680a9bb81b40d602d015b7603580ada70ce60c802469c32fe9a06401234d19cf25188416c036c94623c940ba05b00e806d92016c036,0xe810e1d0db90d550cf10c8d0c290bc50b790b470b150ac90a970a650a1a09cf09840953092108f008be088d085b083607f707c507a0076e074906e306970658062605f405a805690537050504e004940462041603e403980366033402f502d002ab029302610249020a01d80199015a0135010300eb00c600ae007c006400250000) else (0x1dacc900eb056827c11603f017ec02e00bc05a02a010007403400c9700ec05e02d013003a3811a02e016807e02f010007402400c0056a82c413a08b00e6a827411e08b00e6a82ac13a08b00e6e02741340940460073541780a004e822c0397003881b80d806802800b7b585801e20ee075834016007003081780b805001070307903a81cc0e403271c1e40d5067832fa11c0c1d40e607201931003b819e0be05802a814409201776b08884001e40f1072035019e0b005101c00a004d0250074019bb00b4056be051027cf025803ee9155414409e01100780250007883b81d80e406a033c1600708003f41e40f107203501a00cf05802880e1d00e2e06a0336ed07903901a80d106781c80e00640305d004f008803d0007283401600708f017807c02000f805801dd00e2e0a3ddc6c506d035ba11c0c1c806a03301935819c0c8051cb00d604d01e00c005e02d00674038b81bc09e02faa812e037019c07c03001780b401c004de051027f7037817c0b0057828013e08e017007a000fd07903901c20de068033014009203074238b828c0d4066e405a02b015004401200500180097b03901680ac0540095640e405a02b01500252b03901680ac05400946c0e405a02b0150025d408a03d01b80d806b02500a803400e006002e5e0e603b01b80d0067023009b6819807a03601780b805b028013409401a0065f41b407a02f01700b604a00d5841b407a02f01700b604a00d4ec1b407a02f01700b604a00d4b41b407a02f01700b604a00d5041b407a02f01700b604a00d47c1b407a02f01700b604a00d6602280d805c028013409402a00d003801800b9683300d805c028013409400cb883300d805c028013409400cbe83300d805c028013409400cb083300d805c028013409400ca783300d805c028013409400c9d83300d805c028013409400cbf83300d805c028013409400c9783300d805c028013409400c8883300d805c028013409400c8f83300d805c028013409400cb8822809402a00d003801800b,0x16f91693162415da154f151314d7149b1452140913b2130b12bf1282123611c310f510d010af108e10350fc40f390f070e870e550e180dc10d9c0d6a0d1e0cef0c8b0c4c0bcc0bab0b2e0aa30a6409f509ab0961091708cd083607d2073b06d70673060f05ab054704e3044c03e80384032002bc025801f40190012c00c800640000)))) else (if page < 16 then (if page < 15 then (0x742381955038e0e406781375419e0ac05101b40b40560268088021c0c1aa0cf04881c80da04d016f410b0035419e0ac05102440c205c02d814009e02c0107702ec15e0ad04700bb5419e0be05782b414409101770835419e0bf030013fc41dc0ec070833c160070e807170e383901b40d606402881240860350134025e20e106a833c17c0af05100bb25169c1e40e4067828812408601d00b8058022e820d5067828c0e406d02680b805bd041e00d50387e83c41d80d506782bc14408b03e01c005de20cf05f02bc1540a60175a707303540b4056026808ba084041e4072036813405b00070835419e0a0030013c03daa0cf05001800b4056024008803c010dda10107e83c01da0d503601900c005b028013c05e02cdda10107e83c01d80d503601900c005b028013c05e02c8003841aa0cf048c001f80d506782440f8060027f801c40d806102f01700a004f01780833c144092048823f77835419e0b004882300c0010afc0d50480043b583e81e20cf04f81840be04fff07d03c41bc0cf05f01fba083f01aa07c8003c41d80d506782881236004001840b805b028013c0417007e03c01aa08003e01b80d8050017f030bf03f41d80d505681900b604f017f6b0bf03f41d80d505e01cc09e02fed66ef0b003f41d80d505681700a004f0107e83b01d60d505df412e883540e406c03581840bc05c028013409402f010003377835419e09f0488183a085801d60d506782440e406102f01700a00208003f41d80d5056df01f80d503981840b803c8e017004001d0098033811bb41aa0cf050018009002200f00435419e0a00300078026010e820ea06a833c14609103901b409a02de860d50678288122073036813405bd041f40d503901b409a02dee05f02bc15a08e04580ba20050014808002200e0064400a002f010004401c00caa806e02f014005e02000f804401c00c00279035419e04e026812f5414209d017808c01fc20d5067831c13a08b00e64809b02d80ec03e019009802dd0838e0eb06a833c09a02e0110070025920afc0d5065027c13a08b02800bc05a02600e004801c00c0045d008f02780bc022010006802c00e9601b005e02d0118033a09bbc2e00f206a833c13e07203701b00c00500185d00e3828812408603380480096003881840bc05c0280082e014006002d00e806802200e,0x1a8b1a3219b5194f189b185217ef17a6175016a9164615ac15391507147d142713ce13751311129411e0112c10ef108b100e0fd20f6c0f3a0ed40e7e0e4c0df50d910d130c930c200b930b570a960a4a09b00973091c08d2085207fc077c070906b0065a060305ac051f04d6048d043703d103510283021001c6011f00b900620000) else (0x3880c405f7a0ad04ede82ec13b4209d048d0827c13b7e0bb05bdf82ec15f7e0bb04ff08284133c20a104ef0828413fc20a1048ff82fc16ffe0bf057c041fe0f98083fc1fbfe0bf05dc041fe0e1ff05f827e020ff078d0010003e01e00e0060020fa03d016e202f016e202d008fa03b016dc01e008003e81c40dc050016f101880b790148067901b80a7c80e4053880bc053880b405302079030c081f40f30207f03efd01e80ee040fa0618103e81c710178046100e804708084023080640230807c023c40620118002f81780b80580282020b9b9050de82e6e41638404201fd506702180d606102e016c0a004d017808804001100670306a828c0c9fa0e106a834419e0cc05782880f80600176a833c14605102680b8023e20e606a834019e0ad0540288122070dde0d506782440e00640307420e3835419e0a204f013404401e00976b0bf03f80ec06e030817805fc706a833c1440900268088021c5c38e0f006a828810c0700350136b00d805c028013409403c01800b405400cc440d506782b8140060017008803c010e820fc07803540da04db001f40c205c02d814009e020,0xd060ce50cc30ca10c7f0c5d0c3b0c190bf70bd50bb30b910b6f0b4d0b2b0b080ae50ac30aa00a7e0a5b0a0409e309c309a30983091f08fe08de08be089d087d085d083b081907f707d607b40792077207520731071106f106d006860670065b064606310610055f052d04a3044d03d0037702f70291022d01ba013000b000640000)) else (if page < 17 then (0x7c82e416f0107e83e6c415a09181018f882c4123e20b1054f882c415b0807c03b8404201dc4043c8087d010c08086c415e0adb10578247c41620affc07601f8101ffe021fc063f80f6f416a09dbd058fe82f413bfa0bd056fe82f41774209d04cd0827c13342099048d0827c123620a1bd050c081fc0e302071030c081e40e37e0b704fdf82bc13f7e0a1bf058df82f7f80fc03f0207f030c0414301058c0417b0105fc041e20e18083e41c30107c83c6020fd070c041fa0f1fa03d01af901c80d7d01a80b7d01a8077901a8067901b8066100e8066100f806708084033f80dc05ff80ec05ffc07e02ffc05e01f,0x76b07490726070406ef06cd06ab06890669064806350622060f05fa05d805b605940574055f054c05390526050404ef04cd04ab0489046704450423040103ec03d703b503930371034f032d0318030302ee02cd02ab0295027f026902530230020d01ea01c701a40183016201420122010200e200c200a200810061004100200000) else (if page < 18 then (0x6e028013c06002f01500980400110065550700354144060024008b981aa0ce050019809a02200c6a831c1400990438063f41d80eb06a82bc14c08e03e00bbc41dc0ea07403901a00cc05802b00d9aa0ce05882bc0a204e026f5835419c0b00530238118088028813809a02ef107583401600af053023805d10028013c05e0200088032aa04400a002f0100044018004e606a82880cc0560268088014006fd07d03d01d80dc03e7582f815e0ad053023805ddacdde16007e83ac1aa0ad02e014009e020fb07603ac1aa0af053023805daa0ce06602c011808b030817c0b60500270043b583d81d00d50408186c012e06a833812c09104701b80c205c02d814009c02f013008001e00bf004001c40dc06c02e014009a04a01800335419c04e0160070021c081a80a103001680ac054011007a000fe079028009e03001680740234e09701c80dc06402f014009e04a01f00c005e02d011004801c00a0024b825807203201780b405602a013c09a03e01800bc05a02200e804802200e0026f035c19e0bb051028013e09a049007aaa04b80dc04f01d80c005e02d0027903c41c80d6067032015e09f04700bae007f038814009e04d01800b6aa04b823c06e02f00c005e02000f80380092e03f813c06002f01680380172e03f81b806002f013003a5c07f03700c005e02a0077f03f01e40a003f01f40c205402780c005a01d0088013781760a004f826812c01e9e02f017007c03b010007c03a00e0066601ac0b804f026812805a02000880380191002800a4040019008803bb583f81f0081f2077039017c0af054828812408e0177e83e81d60e106d82b63c09e03f813c03e01a008803ae00f004001fc0e206c02780463809c02e00ec04001f00e8033300d805c027813409402d010004401c00c9702b80dc06b01f00bc05a00eee05f02bc14c09104777033c17c0af0550246fc07f03b01b80c205e00fff83901c20dc06a033c141c20cf05f027c12c08e00f5c82dc16b720b704cea828c069e80b403be80ec03bf407a01d8101ec080e6c415a0a9b90548266e416a0a9b905b82a7e41720a9,0x17f7177b172216bf1676160615891533149c143913e2137c130c12c3126d11e0117d10e6109a0fb40f2a0ee10e6e0dfd0d170c170b9a0b270aaa0a4609b9095508fe08a707f607a007230699064206100593054a04e60482041e0394033002e7029e024701f1019b017901570135011500f500d400bf00aa00880066004400220000) else (0xe8271732417e0ba01c707583801aa0cf06503201600aa051027412808e04582180d406102e01680ac050027013405e02201000738e0d506782f81600a2047013405daa0bf04e822c039c706a833c1600a204e82380c2051026808ba09880afc0f106a833c14409d03081700a004e02680bc05a0220100070019d041e20ec06a82740f9aa0560268077b81aa0ce05d82c015e0ad0175800e206102e016c0a004f0105601b00b8050026812807802d01500900198e0b0050024411808700874107803841aa0ad0368137c41c20d5048c001aa060028013c05e0230100044019e007103601840b805b028013c05e020,0x77005d205610525049a03a50359032a02c7026301d90183012a00fb007d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1167 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4600 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x200000000008000000000000000000000000000000000000000000000000001000000000000000000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000080100208500000104042010484000000402144160000000800510000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4601 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4601 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4601 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4601 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4601 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4601 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4601 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4601 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4601 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4601 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4601 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4601 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4601 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4601 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4601 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4601 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4601 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4601 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 15, refAt (1152+i.val)<4601 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1167) : refAt i<4601 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he9_14 : i<896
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
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4601, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1167) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4601, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1167
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x279811e809e60dea0279837b809e60ffa027980cb809e60dde027980fd809e60ff2027983fb809e6060a027983c5809e60f1e02798009809e6122e0277817a809de0d0a071a811ec1064047b05b5011ec0f9c047b0605011ec17e4047b05ef011ec18a4047b064d011ec193c047b0627011ec1904047b05e7011ec1dfc047b05f3011ec0fb4047b05fd011ec1b1c047b05a9011ec0fac047b03e90307402c60b4200b18299802c6095200b1838b802c60ec200b18219802c60c6a00b1821a802c6062a00b18488802c6092200b1820e802c6094a00b18308802c60b5a00b1825f802c6091a00b18253802c6097600b1820c802c605ea00b1848d802c607da00b18363802c607d600b181f4802c60c1e00b182d4802c60bfa00b182f9802c60b5e00b18058808f60bee023d8387808f609a6023d827b808f6090e023d8236808f60912023d844a808f606c6023d83b4808f6102a023d807f808f6073a023d841e808f601d6023d83e5808f605ea023d8349808f60282023d83c3808f608a6023d822e81ad201ff0861007fc0a3c01ff0763007fc081401ff0835007fc20c401ff01a1007fc15f403a100b18246802c6083200b18253802c6094a00b18488802c60b4200b183b0802c6095200b1838b802c6123600b181f6802c60d8e00b181f5802c607d200b18307802c60b5200b182fe802c60be600b182f3802c60bca00b182f1802c60b5e00b1818a802c6062e00b18114802c60dce00b18219802c60c6a00b1821a802c6092200b1820e802c60c2200b182d6802c6097a00b18255802c6097600b1817a802c60fa600b18386802c605ee00b18214802c601da00b18075802c6123e00b18267802c6112a00b18364802c606c600b18194802c6073a00b1840a802c60ff200b18058803fe050e00ff8187803fe10a200ff840d803fe0a1600ff815e803fe05ae00ff8186803fe034e00ff834e803fe05f600ff8080803fe01fe023d81bd808f6074e023d8146808f6033e023c80d3c11b4034f07d300d3c107c034f007300d3c1b04034f006500d3c1ad4034f00bb0323402c6073a00b1843b802c606c600b183fc802c6090a00b18267802c6090e00b182d0802c60a6600b1825f802c6091a00b1825d802c6092200b18489802c60f6e00b180c4802c611ea00b1814a802c6016201a781808069e04f201a783d28069e104e01a7813b8069e03a201a781718069e034e01e680c4c1edc0313030f00c4c0c1c0313028d00c4c0e9c0313080300c4c0574031300ff00c4c05940313018900bc402c6073a00b181b1802c6112a00b18267802c6095200b182d0802c60dce00b18299802c6094e00b18252802c6092200b1811e802c611ea00b1814a802c605f600b1813c802c6104a00b183d2802c6104e00b183ec802c6073e00b18279802c609ea00b18285802c6074e00b1840b802c60162069b816b81a6e02ba069b834d81f5a123f0315048fc0c5c123f0229048fc12ac123f0579048fc189c123f078b048fc1934123f07f9048fc064c123f074f048fc1bdc0355070d824681c360832070d825381c36094a070d848881c360b42070d83b081c360952070d838b81c361236070d81f681c360d8e070d81f581c3607d2070d830781c360b52070d82fe81c360be6070d82f381c360bca070d82f181c360b5e070d818a81c36062e070d811481c360866070d831a81c36086a070d824881c36083a070d830881c360b5a070d825581c360e1a091f844a8247e0d92091f81b18247e102a091f848a8247e0252091f83c480e72122b046d048ac1f4c122b041f048ac0bd4122b0695048ac1e1c122b06c1048ac0194122b06b5048ac02ec0c8d0789818281e26025609128386c12340e1b04190386c129c0e1b04a50386c24440e1b05a10386c1d840e1b04a90386c1c5c0e1b091b0386c0fb40e1b06c70386c0fac0e1b03e90386c183c0e1b05a90386c17f40e1b05f30386c16bc0e1b05e70386c0c540e1b03170386c08a40e1b06e70386c14cc0e1b04350386c12440e1b041d0386c18440e1b05ad0386c12ac0e1b041f0386c0bd40e1b04d30386c15e40e1b06270386c1c140e1b03030386c0b340e1b05e10386c19340e1b08e90386c18b40e1b09150386c24740e1b04010386c0ff40e1b03f90386c1e240e1b012b0386c1c34123f068f048fc1b3c123f010103814246e062a091b818b8246e0452091b82998246e0952091b82198246e0c6a091b821a8246e0832091b82468246e0b6a091b81f38246e0c0a091b82fc8246e0bde091b82558246e0922091b820e8246e083e091b817a8246e0c3a091b83cc8246e0efe091b83748246e0c5e091b83148246e0af2091b83208246e0e0a091b83278246e0bd2091b837a8246e0dee091b848e8246e0faa091b80958246e122e091b81878246e0f6e091b83488246e0d1e091b80b28246e087e050683b0c16840ec3031503b0c0c5c0ec3091103b0c15540ec304bf03b0c12ac0ec304a903b0c12340ec304a703b0c12ec0ec304a503b0c12440ec3041903b0c10740ec3061903b0c184c0ec303eb03b0c0fb40ec303e903b0c16e40ec3061d03b0c1e640ec3060f03b0c14cc0ec3022903b0c16a40ec304d303b0c1d8412370579048dc17f41237064d048dc17cc12370713048dc179c123705bf048dc2474123700f7048dc246c123f079d048fc1ebc123f06cf048fc1e2c123f01c1048fc064c0de1091d825e824760976091d83a28247610a2091d8377824761056091d815c8247609ca02bc848dc168412370555048dc1294123704a7048dc1864123703eb048dc16e41237041d048dc184c123703ed048dc1e64123704ab048dc0c5412370317048dc08a412370579048dc244412370533048dc1d841237064d048dc1bd4123706f7048dc24641237091b048ec1c4c123b05bf048ec245c123b048d048ec1064123b03e9048ec183c123b05a9048ec17f4123b05f3048ec179c123b06f3048ec1244123b04a9048ec134c123b0303048ec1b9c123b061d048ec1844123b05ad048ec12fc1239) (ReplayFast.packedGroup 3 0x433013cc18d404f30435013cc0c5404f304bf013cc12ec04f302790171c122405c704850171c1b2405c703630171c1ff405c7039f0171c0b8c087f00ed021fc0ca4087f07f9021fc066403a1039f817380e7e060a039f80fe80e7e1052039f843980e7e0e5e07828171c1b2405c704a90171c10cc05c706350171c0bd405c706930171c1a4405c7068f0171c0a3405c7028f0171c0e7405c707ff0171c20f405c701410171c114c05c7012f035a40a3e061e028f81418244a051b08950146c0e8c051b07b70146c2064051b01650146c10fc0a0d02798173809e6062a0279818b809e6045202798299809e6095602798254809e6091a02798253809e6094a02798248809e609a6027982bc809e603de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2e3824480b8e090a02e381b180b8e071a02e383fe80b8e10ca02e381cf80b8e03fe02e380cc80b8e065202e383ca80b8e0d2602e3834280b8e0d2202e3834780b8e051a02e3814780b8e073a02e3841e80b8e0e0602e383d480b8e05f602e3808080b8e004202e380a080b8e06f602e3816880b8e060e02e383fb80b8e106e06b8813cc12a404f3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb18219802c60c6a00b1821a802c6122200b18248802c6083a00b18252802c60c2200b182d6802c605ea00b18058809e605ce0279813c80b8e0e1e02e3826980b8e09ee) (ReplayFast.packedGroup 0 0x2c60b4200b18299802c6095200b1838b802c60ec2))))))
def a0 : List (Nat × Nat) := [(88,0x1aa0cf03081700ac04e026808804000c), (127,0x1e20dc067833015e0ac055029813a09404500b803800c), (196,0x7883bc1aa0cf05181f40d806102e016c07802f), (211,0x74238b96002580c7056028c124086036013408e03c01780b402400c), (286,0xe841c707203681ac0cf06402881380920268088038012), (315,0xd805c028013409402f010004401c00c), (326,0x5f02c00fc06a828c0d806102e016c0a0020), (327,0xe820fd078835415a09d), (463,0x3a083541780ad05502900da04d), (944,0x1aa05a02b013809a022), (964,0x1d041e20d504e81b409a02d), (1162,0x1d08e2e58006382b014609204301b00b8050026812808e03c01780b402400c), (1166,0x1d041d60d504e822c0f801c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ff0055c0fe40157037d0055c007c015701010055c01340091006b81b6801ae097e006b825d801ae059e006b8378801ae05ae006b8215801ae086a006b8255801ae094a006b8246801ae0d86006b820c801ae0b6e006b8307801ae0b52006b82fe801ae0be6006b82f3801ae0c4e006b82f0801ae0c82006b8253801ae0aaa006b82dc801ae07d6006b8363801ae07da006b8254801ae0866006b831a801ae0b42006b818a801ae062e006b8248801ae083a006b820f801ae05ea006b8004801ae0016006b82d2801ae0a0a006b837b801ae0382006b80e2801ae07fe006b805d801ae07fa006b846f801ae06fa006b81e3801ae0d8a006b8385801ae1002006b80b0801ae00d600ab83e7802ae0156009e8040c1244010305a10040c0c5c010303150040c12a4010304330040c18d4010304a70040c1294010305550040c16e4010303eb0040c1b1c010303ed0040c10d4010304ab0040c1234010306c30040c1064010305b70040c183c010305a90040c17f4010305f30040c179c010306270040c1784010306410040c02c40103036d0040c10740103008101fdc0eec07f701d501fdc119407f7022b01fdc11e407f7047d01fdc134c07f7062f01fdc113c07f7045301fdc115407f703fb022ec0ec408bb07fd022ec239408bb0835022ec20dc08bb07f3022ec142c08bb02d700e740fee08ba03fb806380fea08bb03bb022ec0bdc08bb08f3022ec03ac08bb08ef01e940fee077603fb825480fee091a03fb825280fee092203fb817a80fee0d2603fb834480fee0dda03fb81e980fee10c203fb846480fee051603fb81be80fee040203fb808080fee113e03fb83f280f5a03ab04a500eac123403ab06c300eac12ac03ab049300eac15e403ab04df00eac138c03ab06f300eac1bd403ab06f701024020605fa0081821a8020609560081825280206091a00818361802060832008182db802060c1e008182d4802060bfa008182f9802060bce00818313802060bc20081832080206094e008182aa802060b72008181f5802060d8e008181f68020606da008182548020608660081831a802060b420081818a80206062e0081824880206083a0081820f8020605d2008180408075605ce01d5846b807560f6601d580768075611d601d582ab80756010a01d580868075607f601d581158075608f201d5823d807560c5e01d5829d8075605e601d5842e80756100a01d5840080756021601d581e3807560d9e01d5817d80756038601d481fdc03b407f704a501fdc123407f706c301fdc12a407f7043301fdc18d407f7043501fdc12ac07f7049101fdc107407f7041f01fdc1c1407f7079b03624020606da008182d080206062e0081824680206094a008182488020605ea008181d880206018e0081804080fee05ee03fb807680fee01d603fb819880fee07a603fb83fc80fee10ee03fb813c80fee092603fb823a80fee08f201a8813cc132c04f304df013cc137411e900c782488031e083a00c782538031e094a00c782aa8031e0b7200c781f58031e0d8e00c781f68031e0c3a00c780948031e0f1203d28040c1f4c010302e90040c1244010305a10040c0c5c010303150040c12a4010304330040c18d4010304a70040c1294010305550040c16e4010303eb0040c1b1c010303ed0040c02c40103048d0040c1064010305b70040c183c010305a90040c17f4010305f30040c179c010306c30040c0db4010304350040c10740103041f0040c0bd4010306950040c1a3c010306850040c1a1c010308eb0040c0cc4010307f90040c0314010304650040c08ac010304790040c11ec010305a50040c18bc010300650040c114c010304590040c236c010100c583e980316095600c5824880316083a00c5820f803160af200c58382803160dde00c583628031605e206c08058c10740163041f0058c031c016300c50058c1414016300bb03624011e0952004783b08011e08660047831a8011e086a004782d08011e062a0047818b8011e1222004782488011e083a004782528011e0c22004782d68011e097e0047825d8011e0452004781208011e0162004781678011e008e027981b1809e603fe02798005809e602da02798194809e6071a027983fc809e610c6027980d0809e603a2027984188142203ff036300ffc121403ff048900ffc12fc03ff04bb00ffc0e2403ff07fd00ffc07fc04f3084300e8405b6091a016d820c805b6094e016d8252805b6083a016d83cc805b607da016d8363805b607d6016d81f4805b60c1e016d82d4805b60bfa016d82f9805b60bce016d82f2805b60bc6016d81b1805b6112a016d8236805b60862016d8167805b60952016d8219805b60c6a016d821a805b6097e016d8255805b60976016d820f805b60012016d8005805b6102a016d8323805b60652016d805d805b60802016d81fe805b60ff2016d835a805b603a2016d83fd805b610a2016d81ca805b60746016d80b0805b60df6016d83db805b602da01648023c1294008f06110023c2444008f05a10023c1d84008f04350023c12a4008f04330023c18d4008f02410023c02c4008f042b0023c0b3c008f02fd0023c0c54008f03170023c08a4008f05330023c1c5c008f04190023c1234008f05b50023c0f9c008f04910023c1074008f05ad0023c12fc008f04ab0023c129c008f04bb0023c107c008f04d30023c15e4008f023d0023c0c0c008f070f0023c0b34008f06f10023c1dbc008f02d70023c0704008f01c50023c2474008f078f0023c1edc008f08010023c0404008f010b0023c0444008f06a10023c011c04f30045013cc057c04f303fb013cc17fc04f308e9013cc17cc04f305e703824090604f2024181cd8090606c6024183f680906087e0241828b8090604820514821fc12a4087f0491021fc208c087f081d021fc1f74087f0821028c40b8e025202e383c480e7204f30315013cc0c5c04f30229013cc12ac04f3048d013cc129c04f304a5013cc124404f30419013cc15e404f3023d013cc1c4c04f305c1013cc23f40efd) (ReplayFast.packedGroup 3 0x6b821a801ae0956006b8252801ae091a006b8361801ae0832006b82db801ae0c1e006b82d4801ae0bfa006b82f9801ae0bce006b8313801ae0bc2006b8320801ae06da006b82d0801ae062e006b820f801ae0102006b8035802ae077600ab80ea802ae08ca00ab82d2802ae000e00ab80048235a00d7036d0035c12fc00d704bb0035c0b3c00d706f10035c0b5c00d7042b0035c10d400d704ab0035c129400d7048d0035c1b0c00d704190035c16dc00d7060f0035c16a400d705fd0035c17cc00d705e70035c189c00d705e10035c190400d705a10035c0c5400d7041f0035c01ac015703b10055c235c015707fd0055c0b4c015700070055c1ecc015705570055c0744015705050055c1fdc0157))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x60f0040c16a4010305fd0040c17cc010305e70040c129c010304a50040c1554010305b90040c0fac010306c70040c0fb4010306c30040c1684010303150040c0c5c010304910040c10740103041f0040c0bd4010306930040c1a54010306850040c0314010308eb0040c08ac010303310040c18bc010309050040c113c010304530040c050c07a5) (ReplayFast.packedGroup 0 0x40c0db4010300c70040c1f4c010307ed0040c1234010304190040c16dc0103))))
def a1 : List (Nat × Nat) := [(35,0x6a833c0b80560270134044020), (53,0x1aa0ce03081700b604e026808804001c), (64,0x3a115501c20d506701700a004e026812805e02d010007002400c), (88,0x74238195501c80c702d8134096047), (98,0x3a11c0cba01c709603541440a004e821809a02f016807002400c), (99,0x35419c09d036813809a02d), (182,0xe2e0d5063828c10c06102e016c09a04701780b403800d), (234,0x6a833818e0af04e821805c01c), (255,0xd5051823005801c), (288,0xe846ed0e3835419e0600268088038012), (316,0xf107383901a00cc06382c015806c), (369,0x1d041aa0a304e81b409a02d), (543,0x8083841aa0a3)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81823a8020608f2008183178020608a600818040802ae0f5a00ab8198802ae120a00ab8431802ae07a600ab80d4802ae05ee08d88040c1684010303170040c23e406b1006b8252801ae091a006b8361801ae06da006b816d801ae0b42006b818b801ae0956006b81d8801ae11ae006b83fe801ae0f5a006b8377801ae06b2006b847c815e200cf00590033c0f4400cf048d0033c106400cf05b70033c183c00cf05a90033c17f400cf05f30033c179c00cf04a70033c129400cf05550033c16e400cf03eb0033c1b1c00cf03ed0033c1b0c00cf036d0033c21b400cf08690033c219c00cf085b0033c0b6c00cf05a10033c0c5400cf03170033c124400cf041d0033c107c00cf02e70033c031c00cf00670035c0cc400d709050035c0f4c00d7006b0040c11940103022b0040c16940103062f0040c01940103044f0040c114c010300730040c053c0289006b8174801ae062a006b8255801ae0922006b820e801ae083e006b8382801ae0b4e006b8062801ae0d8a006b81fe801ae011a006b80978229200cf02e90033c123400cf04190033c16dc00cf060f0033c16a400cf05fd0033c17cc00cf05e70033c129c00cf04a50033c155400cf05b90033c0fac00cf06c70033c0fb400cf06c30033c0db400cf086d0033c216c00cf02db0033c168400cf03150033c0c5c00cf04ab0033c124400cf041d0033c107c00cf07ad0033c155c00cf03590033c23e400cf07050033c169c00cf00c50033c1b1400cf04010033c023400cf0067004140166094a00598246801660d86005981b68016605b6005982d080166062e0059825f8016609560059825d801660f3a005983d7801661012005981be801660662005981ac8016611f2005982bc801660b0e005980c981bc2008f086d0023c21ac008f08690023c0b6c008f04a90023c10cc008f06350023c10d4008f05a10023c0c54008f03170023c1244008f041d0023c16b4008f07170023c08a4008f02410023c1e74008f07af0023c2024008f0047002cc01ac00b3037b002cc0ca400b30357002cc067c00b3005f002cc01ec00b3016d002c401ee071a007b841b801ee10c60508802fc0e2400bf019900ff40166091a0059820c80166094e0059825280166083a005983cc8016607da005983638016607d6005981f4801660c1e005982d4801660bfa005982f9801660bce005982f2801660bc6005981948016606f6005980cf801660d920059844a80166099e00598114801660956005982488016605ea005981738016605c60059848a80166034e0059817b8016601d60059803d80166073a0059843b8016603520059816580166031e005981c280166009e0059802c8017e00be008181808020600a20081847a8020607220081811b802061072008180d98075a00d700470035c0c5400d703170035c08a400d704bf0035c12ac00d704bb0035c15e400d7078f0035c1e2c00d701c10035c064c0de1004782558011e091a004782538011e094a004782488011e06c6023c8006c12a4001b07610006c10cc001b06350006c10d4001b05a10006c0c54001b03170006c2444001b05550006c12fc001b04ab0006c1234001b04a70006c12ec001b04a50006c1244001b04190006c107c001b00470006c0db4001b06c30006c16e4001b05b70006c0fac001b060f0006c1b1c001b05a90006c0fb4001b05fd0006c17cc001b05e70006c189c001b05e10006c1904001b00b10006c01ac001b03d10006c1fb4001b000d0040c0b3c010306f10040c0744010302d70040c209c010307fb0040c1ff4010308510040c1454010303c70040c0ec4010303d50040c0bec0103015f0040c0024010306990040c1694010305050040c0704010303ff0040c0ff40e15000d81b68003607a2000d83f6800360956000d825280036091a000d8361800360832000d82db800360c1e000d82d4800360bfa000d82f9800360bce000d8313800360bc2000d832080036094e000d82aa800360b72000d81f5800360d8e000d81f6800360b42000d818a80036062e000d8254800360922000d820e80036083e000d8040800360776000d80ea8003608ca000d81158003608ea000d823c8003608fa000d82d28003609a6000d831780036089e000d822980036001a00ab81d8802ae0ffa00ab8472802ae0a1600ab841b802ae0fe600ab816b8073a001b03bb0006c1fb4001b02f50006c0b9c001b00c70006c0034015702f70055c23cc015708ef0055c23c4015703d30055c15f4015700ef00d4400360776000d825480036091a000d8252800360922000d817a800360d26000d8342800360dda000d81e980036120a000d8464800360662000d81be800360fa2000d8006800820103036d0040c0f44010307ed0040c12ac010304a50040c1234010306c30040c1064010305b70040c183c010305a90040c17f4010305f30040c179c010306270040c1784010306410040c129c010305550040c16e4010303eb0040c1b1c010303ed0040c1684010303150040c0c5c010304910040c1074010300810055c0ec4015708d70055c1ff4015706ef0055c15e40157022b0055c18bc015704530055c1164015700ab00b0c0bdc02c300ef00b0c145c02c3082301e9402ae083e00ab82ab802ae0f6600ab8174802ae07a200ab8246802ae083200ab82db802ae0c1e00ab82d4802ae0bfa00ab82f9802ae0bce00ab8248802ae083a00ab8253802ae094a00ab82aa802ae0b7200ab81f5802ae0d8e00ab81f6802ae0c3a00ab8475802ae04ee00ab8042802ae120e00ab803e802ae118200ab8411802ae100200ab81eb802ae0a2a00ab812e81b3a0103036d0040c0f44010307ed0040c12940103048d0040c1b0c010305a10040c0c5c010304bf0040c12ac010304a70040c12e4010304bb0040c0bd4010302e70040c0204015702f70055c145c015702690055c20a4015708270055c208c015707dd0055c0bec015701d10055c1bbc0157050b0055c0f4c015702650055c15f4015705790055c074c015700ef0055c11d40351) (ReplayFast.packedGroup 3 0x2db0023c219c008f08690023c011c00b3036d002cc1b0c00b305b9002cc16dc00b303eb002cc183c00b306c7002cc16a400b303ed002cc17f400b305f3002cc179c00b30627002cc178400b30641002cc02c400b300590033c0f4400cf006b0033c031c00cf00670040c0b3c010300090040c1bc4010301d10040c1694010302d70040c0714010308270040c2144010303c70040c1454010303d50040c057c010302fb0040c1a8c02c9006781b68019e00d6006780638019e00b2006781e88019e094e006782528019e0aaa006782dc8019e07d6006783638019e07da006784368019e10ce0067816d8019e0b420067818a8019e062e006782488019e083a00678033802060776008180ea802060456))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4781e88011e10a20047840e8011e057a004783f68011e0dde0047815c8011e0af2004782728011e045604d28006c12a4001b07610006c10cc001b06350006c10d4001b05a10006c0c54001b03170006c2444001b04a50006c1844001b05550006c12fc001b04ab0006c1234001b04a70006c12ec001b04910006c1064001b041f0006c0034008f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd825d800360922000d82d080036062e000d818a800360ec2000d821980036086a000d831a80036001a0047807a8011e01e6004781208011e06da004783618011e07aa) (ReplayFast.packedGroup 0 0x361222000d8252800360c22000d825e800360956000d825480036091a))))))
def a2 : List (Nat × Nat) := [(6,0xd502b013809a022), (47,0x1aa0a304e824405801c), (61,0x1aa0a304f824411c02e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd98093803660a8600d983b8803660d9e00d982df80366020a00d983db8141a018f04a90063c18d4018f02f50063c0b9c018f00650063c15f4018f0723034b402fe083a00bf8073802fe01d200bf8072802fe0f22074a8053c031c014f09110053c1074014f04a50053c129c014f06130053c0fb4014f07990053c1234014f04190053c1864014f03eb0053c0fa4014f060f0053c16a4014f05fd0053c17cc014f05e70053c189c014f064d0053c0034014f04910053c1874014f00b10053c142c014f02d70053c12fc014f04bb0053c0744014f00c50053c0b24014f04650053c1784014f04ab0053c12a4014f041f0053c0bd4014f00d90053c16bc014f01990053c1d2c014f07b30053c005c014f00210053c0134014f00a7005fc037c017f010d005fc0524017f00bf0075c1a1401d703050075c03ac028b064100a2c1414028b067500a2c0b94028b045b00a2c01a4028b039f00a2c18cc028b06c500a2c16cc028b01f900a2c04e4028b01c300a2c1cdc028b00dd00a2c1b3c028b074500a2c1e0c028b010500a2c049c028b054300a2c1dc40b7d00eb8182803ae05ae00eb82fe803ae0be600eb82f3803ae083a00eb81f6803ae0f3200eb8248803ae0c3a00eb8254803ae086e00eb8207803ae0c7200eb839c803ae0e8a00eb83c1803ae024a00eb8093803ae0a8600eb8439803ae0d8a00eb83b8803ae027200eb82df803ae01ba00eb8082803ae0d9e00eb80e1803ae0e9200eb82d9803ae061a00eb8402803ae0f7200a0805fc1074017f03ed005fc1e64017f0627005fc1784017f0491005fc1874017f04ab005fc12a4017f041f005fc108c017f00d1005fc034c017f00c1005fc02fc01d705a50075c18cc01d706c50075c190401d704430075c102c01d706390075c1c2c01d708e30075c1c1c01d707450075c0bf401d707b702b540366122200d9820e80366094a00d98253803660c2600d981f6803660f3200d9824680366083200d9830c8036607d600d981f4803660c1e00d982d4803660bfa00d982f9803660bce00d98313803660c9a00d9800680366092200d9830e80366016200d982858036605ae00d9825f80366097600d980e880366018a00d981648036608ca00d982f080366095600d9820f8036605ea00d98173803660afa00d98169803660efa00d9806c803ae0d0600eb8345803ae0d1e00eb834a803ae01d601458320805160a92014582828051600ca06968075c0b5c01d705fd0075c17cc01d705e70075c102c01d7040f0075c03ac028b012f00a2c070c028b06cf00a2c20040095012f82d9804be100a012f83e7804be00c600a48075c10dc01d702d30075c1f4c01d704910075c107401d7061d0075c143c01d7001b0075c1c9c01d707310075c141c01d706330075c22340d8100d983e98036605ae00d9820e8036607da00d983cc803660bfa00d982f9803660bce00d98313803660bc200d98248803660c3a00d9825580366083e00d9836d8036601a200d9806980366018200d9805f803660b4a00d98319803660d8a00d9832080366088600d982058036601ae00d98398803660b7e00d98399803660f2200d983aa80366120a00d9838580366062600d980a68050201af07d3006bc0b5c01af02e9006bc17f401af05f3006bc179c01af0111006bc045401af070b006bc070c01af05b3006bc201401af0063003f4031e122200c7820e8031e094a00c782538031e0c2600c781f68031e0f3200c782468031e083200c7830c8031e07d600c781f48031e0c1e00c782d48031e0bfa00c782f98031e0bce00c783138031e0c9a00c780068031e092200c7830e8031e016200c782858031e05ae00c7825f8031e097600c780e88031e018a00c781648031e08ca00c782f08031e095600c7820f8031e019e00c780648031e01b200c7806b8031e01aa00c78063803ae0b5e00eb80cc803ae0e9600eb83d9803ae004200eb813b803ae009a00eb8042803ae021a00eb8075804be0c82012f8282804be0e32012f833a804be0d9e012f8034804be038605b28075c0c1401d702d70075c0ba401d705fd0075c17cc01d705e70075c124401d7041d0075c0fb401d7061d0075c12a401d704370075c102c01d706390075c1c2c01d707390075c070c01d707450075c16cc01d701250075c201401d7053b03624031e001a00c7806a8031e01ae00c7806c8031e019200c780678031e122200c7820e8031e094a00c782538031e0c2600c781f68031e0f3200c782468031e083200c7830c8031e07d600c781f48031e0c1e00c782d48031e0bfa00c782f98031e0bce00c783138031e0c9a00c782488031e0c3a00c780588031e0a1600c7816b8031e097e00c7825d8031e03a200c780628031e08ca00c7817a8031e05ce00c782be8031e05a600c783be8031e0d0600c783438031e0d1e00c78063803ae0d9e00eb840080112018f07d30063c0ba4018f07330063c070c018f05070063c16cc018f085d0063c018c00fd00c5820e8031607da00c583cc803160c4e00c58326803160bc200c5825580316083e00c582bc803160dde00c583fc803160fda00c583fb80316109600c5802c803160e9600c582df803160d9e00c58324803160c8200c58074803160f6600c5800b80316004200c5840080316020a00c582d380316009a00c5801481b2a016302e90058c17f4016305f30058c0bc4016307fb0058c1ff4016308510058c16cc016305af0058c1d14016308050058c1f4c016300630058c04ac016300730058c0234016300ab0058c0204016306bb0058c032c00fd00ab8174802ae0db600ab8069801fa010305fd0040c17cc010302f10040c1fec010307fd0040c2144010305b30040c16bc010307450040c1f4c010300630040c04ac0f0d006b83a5801ae10c601a88033c0c1400cf08e1039040166081600598206801660ff2005983f6801660fee0059818e801660b7e0059819f8016601d20059800b8016611da0059808280166009a00488023c1bc4008f01d10023c20c4008f07fb0023c156c039d) (ReplayFast.packedGroup 3 0x30504894029e122200a780068029e094a00a782538029e0c2600a782468029e083200a7830c8029e07d600a781f48029e0c1e00a782d48029e0bfa00a782f98029e0bce00a782488029e083a00a781f68029e0c3a00a783cc8029e0c4e00a783268029e016200a780628029e059200a782328029e0bc200a7805f8029e097e00a782558029e095200a7825d8029e083e00a780e88029e0a1600a780538031e05ae00c7830f8031e0c6a00c7821b8031e0c8200c782a48031e0a0a00c780608031e018e00d982d780366033200d983a5803660f6600d980108036604ee00d98086803660cea00d981828036605ca00d98034803660e7200d981cf803660b6600d983a2803660f0600d980fc803660386))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f3002cc179c00b30627002cc193400b300b1002cc178400b300bf002cc12ac00b3041f002cc031400b302c9002cc029c00b307f9002cc1fb400b307f7002cc0164018f074b0063c16fc018f06cf0063c1904018f07b30063c005c018f00210063c0414018f05050063c0434018f010b0063c0304018f07030063c1edc018f02770063c1d9c018f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x41d002cc129400b304a7002cc184c00b303ed002cc187400b3048d002cc106400b30619002cc0fac00b303e9002cc183c00b305a9002cc244400b30799002cc17f400b3) (ReplayFast.packedGroup 0 0xb3000d002cc124400b3))))))
def a3 : List (Nat × Nat) := [(35,0xde06e036814009d04b025012408e046022803801a), (44,0x1aa0cf02e01680ac04d017808804000c), (51,0x1d041d60d5057829811c072036813405c02d), (53,0x2bf03541a00af0500238110010), (64,0x1d04c900d505e82740b8050026812805e00c), (85,0x97033c09e04b01f00c005e02a), (88,0x1d04c900d506782f413a05c027813405e00c), (95,0x1bbcafc0d5067814409e04d), (98,0x37797401aa0bc043013c09a02f011008003800c), (107,0x324058413a09b037017805e02d011008002c00e), (151,0x19202740ba01900bc05a01a)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d381f68074e0c3a01d3837b8074e0dde01d380c98074e10a201d383a68074e01ee074480e7c10b4039f042f00e7c1074039f03ed00e7c1e64039f05fd00e7c17cc039f05e700e7c189c039f05e100e7c02fc039f064d00e7c1244039f061d00e7c12fc039f04bb00e7c0bd4039f074b00e7c1ecc039f001700e7c23b4039f004d00e7c01e4039f014900e7c03ac039f01d100e7c1bbc039f050b00e7c15f4039f02d700e7c067c039f02d900e7c069c039f05bf00e7c1d74039f031300e7c208c039f076700e7c04d4028101a782168069e01ee01a783a28069e051e01a783b38069e026a01a7841e80502033f06cf00cfc2004033f004500cfc0bec033f055100cfc0414033f05bf00cfc1454033f031300cfc208c033f014103b3403ae0bfa00eb82f9803ae05e200eb83fd803ae0ffa00eb82d9803ae0b5e00eb8031801ca00b30911002cc107400b304a5002cc129c00b30613002cc0fb400b30799002cc123400b30419002cc186400b303eb002cc0fa400b3060f002cc16a400b305fd002cc17cc00b305e7002cc189c00b3064d002cc178400b3000d002cc12ac00b304a9002cc124400b302f5002cc016401d705f70075c146c01d705930075c034c01d705790075c05b401d700eb00cfc029c033f074b00cfc218c033f014500cfc031c033f010b00cfc16fc033f016100cfc1d54033f08270285405b60956016d82bc805b60b26016d8248805b60952016d828d805b6097e016d825d805b61086016d841a805b60ff2016d83fb805b60216016d8101805b60a62016d80b0805b609a6016d8378805b603d6016d8167815f201d7041d0075c129401d704a70075c184c01d703ed0075c1e6401d704ab0075c244401d7048d0075c106401d706190075c0fac01d703e90075c183c01d705a90075c17f401d705f30075c179c01d706270075c193401d700590075c034c01d705790075c17dc01d705930075c124401d704a90075c146c01d705e10075c003401d704bf0075c12ec01d700eb00b6c0b3c02db06f100b6c074402db02d700b6c1fec02db07fd00b6c073c02db05af00b6c051402db000b03a5403ae083a00eb8252803ae094e00eb8309803ae07da00eb83cc803ae095600eb8488803ae091a00eb820c803ae0c3200eb81f5803ae07d200eb8307803ae0b5200eb82fe803ae0be600eb82f3803ae0c4e00eb8326803ae00b200eb8069803ae0af200eb82fb803ae0b2600eb8248803ae095200eb828d803ae001a00eb82f0803ae017e00eb830e803ae097e00eb825d803ae01d6016d8169805b610c6016d8085805b6028a016d8367805b602c2016d8378805b60a16016d80cc805b605e2016d8413805b61062016d8428805b60b5e016d83be805b60eaa016d8458805b60406016d83a2805b60b7e016d82f5805b605ca016d83db805b6020a016d83e0805b600e6016d80898141a02c304ab00b0c129c02c302d700e74051610c6014581698051605b20145841b805160d720145810080516046201458239806a2021704ab0085c164c021704910085c12a40217051b0085c1fcc021702030085c14c4021701f30269403ae095600eb82c9803ae092200eb8254803ae0a3600eb817a803ae0e9600eb806c803ae05e200eb8418803ae10a600eb83fe803ae10a200eb8101803ae0b5e00eb83a2803ae05ca00eb83e8803ae025600eb8039803ae0f0e00eb803c803ae0db60020806cc12ac01b30579006cc164c01b30491006cc12a401b3051b006cc12fc01b304a7006cc12ec01b301d1006cc142c01b3057d006cc0b5c01b30865006cc1ddc01b301cf006cc20dc01b30203006cc14c401b301eb02694034e092200d382548034e0bee00d3828d8034e095600d383798034e0dee00d3848c81b8a00b30911002cc107400b304a5002cc129c00b30613002cc0fb400b30799002cc123400b30419002cc186400b303eb002cc0fa400b3060f002cc16a400b305fd002cc17cc00b305e7002cc189c00b3064d002cc178400b3000d002cc12fc00b304bb002cc016401a702cf0069c1bc401a700d3006cc0b6c01b301d1006cc214c01b307fd006cc16bc01b3000b006cc1d2c01b3074d006cc1e7401b300c7006cc161c0d9d00d3820e8034e07da00d383cc8034e0bfa00d382f98034e0bce00d383138034e0c9a00d3825f8034e097600d381678034e0de200d3816b8034e0bc200d3805f8034e092200d3830e8034e01a600d983fc803660fda00d983fb803660e9600d982df803660d9e00d9800b80366001600d9840080366020a00d982d780366008a00d98088803660e0600d98283803660ece00d983db80366051e07448069c10c401a702cf0069c0ba401a700bf0069c17f401a705f30069c107401a703ed0069c1e6401a704910069c187401a704bf0069c12ac01a704bb0069c074401a708530069c1fec01a707fd0069c214401a705b30069c16bc01a707450069c201401a700630069c002c01a707d30069c1d2c01a7074f0069c06ac01a7074d0069c091401a707b70069c1d9c01a701350069c1d4401a7050f02af40166001a0059825280166094e0059830980166083a005981f6801660f32005982468016608320059830c8016607d6005981f4801660c1e005982d4801660bfa005982f9801660bce00598313801660bc20059805f801661222005983268016609220059830e80166097e00598255801660976005980588016600b200d3816d8034e10b600d384338034e10da00d383778034e03a200d382858034e0af200d3816b8034e014e00d383a58034e033200d380638034e0b7e00d383ad8034e0e6600d383c88034e120a00d380208034e0efa00d3809a823620083041f0020c108c008306db0020c0344008300d30020c0304008305a50020c19040083040b0020c010401b3014d00a04031e05b600c7825f8031e097200c783ce8031e101200c783678031e0c9200c780c58031e036201be8053c1eac014f07ad0053c1ebc014f06cf0053c1924014f05bf0053c0694014f01b10053c1dcc1135) (ReplayFast.packedGroup 4 0xe1820e80386094a00e18253803860c2600e181f6803860f3200e1825580386122200e1824680386083200e1830c8038607d600e181f4803860c1e00e182d4803860bfa00e182f9803860bce00e18313803860c9a00e1802c80386001a00e180e78038603a600e182bc80386059200e1821680386084200e18217803860bc200e1825f80386097600e1820d80386083e00e180e8803860a1600e180cc8038605ae00e182d7803860fa600e18070807ae038601eb82d9807ae00c601eb83e7807ae00e601eb8056807ae025e01eb8231807ae081e01eb8320807ae0d6601eb82a4814ba01c307d30070c0b5c01c3042d0070c107401c303ed0070c1e6401c306270070c178401c300bf0070c1b3c01c301610070c200401c3001b0070c038403d705bf00f5c1e4403d7075500f5c241403d7024300f5c04d403d7031300f5c148c03d7014100f5c0bec03d7014d002240386003600e1840080386084200e1821780386092200e1820e803860c3a00e1825e80386097600e1807b80386020a00e183a280386008a00e180448038601c201eb80f5807ce027201f3809b807ce027601f3809a807ce0d8a01f383b3807ce0c3e01f3840d807ce0c4601f3815680af203d7001b00f5c200403d707d300f5c0ba403d704ab00f5c12a403d7049100f5c107403d7041f00f5c166403d708a500f5c037403d705a500f5c14ec03d7064100f5c1b1403d70437031a4074e05a601d382488074e083a))
def a4 : List (Nat × Nat) := [(32,0x2bf03c019e09e0490228100071028013c09a04b01f00c003e01a), (44,0x35419e05c02d015809a022), (83,0xdde5d02d3035419e0870278088042011), (99,0x2e816981aa0910438184044021), (105,0x310035419e0a204e822c05c01c), (108,0xd506783301780af051028013a09004500b803800c), (112,0x1aa0cf05e02800b405602680bc044020), (117,0x32404b017a09d03600c005e00c), (133,0x6a833c1760b0057828810e02e), (162,0x1dc0cf057828013e091047021c09e02e), (176,0xd505d027813608a), (182,0x1aa0cf06602bc1440a104e822805c01c), (207,0x74137797402e011e06a828013c06c028013c06002f011008003400e), (211,0x3a085c01aa0ad04e81840ba050027813406002f), (231,0x6ef324035419e0a0048017409e04d017808804001c), (233,0xdde0d5067828013a091045817409a01c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33182fc80cc6060a033183bd80cc60bd20331818e80cc60f06033181ba80cc60e86033183c080cc60f6e0331809280cc6103e033183ec80cc6030a0331836280cc606e6033181bb80cc602ae0331840180cc602ba0500818ec10cc063b04a9018ec1244063b03ed018ec1874063b0639018ec1ce4063b0185039e40a3e0922028f820e80a3e094e028f825280a3e091a028f820c80a3e0bce028f82f980a3e0bfa028f82d480a3e0c1e028f81f480a3e07d6028f836380a3e07da028f830e80a3e0952028f831a80a3e05ea028f839a80a3e0d1e028f8398818ca050704a70141c12940507048d0141c1064050705e70141c17cc050705fd0141c16a40507060f0141c0fa4050703eb0141c1b1c050703630141c10cc050703230141c0a0c051f085b0147c219c051f07ab0147c1ebc051f05bf0147c1d74051f08270147c208c051f081d0147c1f74051f02410147c0dc4051f03750147c0ddc051f01350147c15b4051f08ab0147c0574051f018700bc40a0e0646028383d980a0e086a0283825580a0e0c9e0283832080a0e083e028382a480a0e094e0283825280a0e091a0283820c80a0e0bce028382f980a0e0bfa028382d480a0e0c1e028381f480a0e07d60283836380a0e017e0283814180a3e0042028f80fc80a3e000e05048141c107c050705490141c129c050704a50141c1234050704190141c179c050705f30141c17f4050705a90141c183c050703e90141c0fac050706c70141c0fb4050700850141c0434050702830147c209c051f028f018ec0dd4063b0781018ec09740b7d028f83d980a3e083e028f82a480a3e0952028f821980a3e0c6a028f805e80a3e0922028f820e80a3e05ea028f842680a3e109e028f81b580a3e06ce028f846580a3e0016028f845b80a3e027206c48141c05240507010d0141c129c050704a50141c1234050704190141c179c050705f30141c17f4050705a90141c183c050703e90141c0fac050706c70141c0d8c050704330141c08dc050705bf0141c09040507025d0141c0c4c050708230141c1f74050703710141c22ac06ed025d8255809760952025d82b881452048304910120c1074048304a70120c12940483048d0120c1064048305e70120c17cc048305fd0120c16a40483060f0120c0fa4048303eb0120c1b1c048303ed0120c1874048305b50120c0f9c048306050120c17e4048304a90120c0c140483023d0120c17a4048309070120c0c24048305430120c21cc0ee1023d8182808f6097a023d8254808f60976023d8095808f60ebe023d815c81d12046f0491011bc1074046f04a7011bc1294046f048d011bc1064046f05e7011bc17cc046f05fd011bc16a4046f060f011bc0fa4046f03eb011bc1b1c046f03ed011bc1874046f05b5011bc0f9c046f0605011bc17e4046f00e1011bc2434046f0781011bc002c046f0767011bc07cc0bd101f98191807e6097e01f9825c807e6003e01f9829f807e6059601f98000807e606ca01f98328807e6110e01bc80f9c12f403e704bb00f9c1d1403e7081b00f9c0a0c057101ed8439807b601fa01ed820f807b60a9201ed8248807b6083a01ed830e807b6095201ed8219807b60c6a01ed805e807b606be01ed8400807b603a601ed801a807b606d601ed80f6807ce03f601f3813f807ce050601f38319807ce06ea01f3809b807ce0f0201f38088807ce022a08c480f5c240406e101d3807e8074e097a01d382538074e097601d380228074e022201d3834c8074e0f0201d383a08074e061a01d383a28074e062602bc8070c02f401c304bd0070c12ec01c308ed0070c09dc01c3010d0070c0c1401c307810070c1d0401c307450070c0c4c057100598006801661222005982558016609520059824680166094e005982528016609220059820c80166083a0059817a801660c32005983098016607d6005981f68016607d20059830e801660f3200598307801660b52005982fe801660be6005982f3801660c4e005983268016600b200e180708074e0bee01d380698074e0a3601d382c98074e0af201d380b68074e03a601eb8431807ae028a01eb8085807ae02c201eb8285807ae104e01eb8428807ae0eaa01eb83a2807ae01ee05be80e9c0bd403a7041d00e9c0fb403a7079900e9c05b403a7042f00e9c124403a7061d00e9c12fc03a704bb00e9c036403a7082700e9c1fec03a707fd00e9c214403a7057d00e9c1d1403a706f100e9c03dc03a7016100e9c16fc03a702d903ae4038600b200e1821780386001a00e1825280386094e00e1830980386083a00e181f6803860f3200e1824680386083200e1830c8038607d600e181f4803860c1e00e182d4803860bfa00e182f9803860bce00e18313803860bc200e1805f80386122200e1832680386092200e1830e80386097e00e1825d8038605ea00e180708074e05b601d384208074e0ff201d383f68074e0fee01d380628074e0e9601d382df8074e0d9e01d382328074e0f6601d3800b8074e11da01d380828074e100201d380268074e029201d380228074e034e01d3816b8074e0afa06f08070c016401c309110070c107401c304a50070c129c01c306130070c0fb401c307990070c123401c304190070c186401c303eb0070c0fa401c3060f0070c16a401c305fd0070c17cc01c305e70070c189c01c3064d0070c178401c3000d0070c12ac01c300e100e9c073c03a7074b00e9c1d3c03a701d300f5c15e403d700c700f5c16fc03d7075b00f5c1d5403d7024300f5c202c03d7082900f5c06a403d7018b03244073e0c4e01cf83268073e095601cf83d58073e0f5e01cf80538073e0b7e01cf83ae8073e0af201cf841381bba01c300590070c244401c3041d0070c129401c304a70070c184c01c303ed0070c1e6401c3048d0070c106401c306190070c0fac01c303e90070c183c01c305a90070c17f401c305f30070c179c01c306270070c193401c304910070c187401c3000d0070c073c01c300e100f5c209c03d7085100f5c1d5403d7074500f5c03dc0b7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbd01b6c124406db041d01b6c0d9c06db007301b6c1b0406db006501b6c1b1406db0139046840d6605a60359824880d66083a035981f680d660c3a035982df80d660f22035983aa80d66120a0359812180d660ffe0359809a80d6606260359841480d66103a035980d580d66059e035983c18236206af04ab01abc0d8c06af074f01abc0b4c06af00bd01abc10cc06af00fd01abc0cc406af01eb01abc0a3c06af024501abc21dc06af02cf00d540cc609220331820e80cc6094e0331825280cc6091a0331820c80cc60bce033182f980cc60bfa033182d480cc60c1e033181f480cc607d60331836380cc607da0331830e80cc606c60331825480cc608660331831a80cc60b6a033181f380cc60c0a) (ReplayFast.packedGroup 2 0x1b6c10d406db04ab01b6c106406db048d01b6c16d406db03e701b6c181406db05f901b6c17bc06db036301b6c18a406db064f01b6c190406db041f01b6c152406db04a701b6c129406db064d01b6c189c06db05e701b6c17cc06db05fd01b6c16a406db060f01b6c0fa406db03eb01b6c1b1c06db03ed01b6c12a406db043301b6c18d406db))))
def a5 : List (Nat × Nat) := [(44,0x1aa0cf02d015809a022), (112,0xe820d505e01840b805b028013c09a02f010004401c00c), (231,0x1bbcba00d5067828814004f0110084038011), (233,0x1d041aa0bc04f01840b805b028013c09403e010007c03400e), (245,0x78035413806c03081700b605002780bc04001c), (246,0x7032aa03c41aa0bc056827813808c04581840b805b028013c09a03001780b004001c), (249,0xe820f106a82f015a07c), (252,0x2d404401aa0a004e02400a0030010007001c007), (283,0xba216006a82f00c205c02d814009e04d017808002200e), (286,0x1d041aa0bc03901b409a02d), (288,0x5d1070835419e0bc05101c80da04d), (302,0x4001c20d506782800c004f), (321,0x5d12d4035419e0a004e02400b805b027813405e01c), (327,0x17441aa0cf04881c80d806102f01700a004d02500bc04000c), (398,0x37783f41d80d505681900b805b028013c05e020), (408,0x17441aa0cf04e02440da06102e016c0a004f02680bc04001c), (427,0x17441aa0cf050027012206102e016c0a004f02680bc04001c), (428,0x6ef06a833c14009104701800b8050027813409402f), (438,0x53825c12c06a82b013806c02f016c0a004f02680f8078030017808803800c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f680d6c0c8c035b018f00d6c0c14035b00fd00d6c0da4035b049100d6c1074035b04a700d6c1294035b048d00d6c1064035b05e700d6c17cc035b05fd00d6c16a4035b060f00d6c0fa4035b03eb00d6c1b1c035b03ed00d6c1874035b036300d6c02f4035b043300d6c16d4035b03e700d6c1814035b05f900d6c12ac035b04a900d6c08f4035b05e900d6c1ddc035b036b00d6c0654035b010d00d6c0084035b071d00d6c1ea4035b036500d6c1d9c035b08b100d6c07cc035b083700d6c057c035b035f00d6c00d40d41019582198065609520195831c806560f020195839c81d12031f00bd00c7c0bd4031f068500c7c1a3c031f002100c7c21e40e81012382488048e083a012382538048e094a012382468048e0832012381b18048e0c9a012383138048e0bce012382f98048e0bfa012382d48048e0c1e012381f48048e07d6012383638048e07da0123830e8048e0b6a012381f38048e0c0a012382fc8048e0bde012383148048e0c9e0123805f8048e086a012382558048e0c82012382548048e08660123831a8048e097a0123825d8048e083e012382a48048e0246018f816d8063e1056018f84208063e031e019582178065601ea01958079806560872019583a2806560b7e0195815c80656057a019583f4806560fd601958272806560646019581af806560c660195809b81c62031f084300c7c2104031f082b00c7c0b6c031f043500c7c12ac031f064f00c7c1904031f041f00c7c1524031f049100c7c1074031f04a700c7c1294031f048d00c7c1064031f05e700c7c17cc031f05fd00c7c16a4031f060f00c7c0fa4031f03eb00c7c1b1c031f03ed00c7c1874031f00bf00c7c0d8c031f00bd00c7c10cc031f04a900c7c063c032b02d300cac1d3c032b075500cac211c032b084500cac0dbc032b035100cac0d7c032b00fd00cac0cc4032b080100cac074c032b028f00cac07ac032b040300cac0b3c032b054300cac0914032b05a500cac1414032b01ad00cac1474032b046500cac00a4032b02cb00cac1614032b06cb00cac09bc032b011100cac1cc409a5018f84208063e05b6018f821a8063e0956018f83278063e0c82018f820f8063e0a92018f82538063e094a018f82468063e0832018f82f38063e0be6018f82fe8063e0b52018f83078063e07d2018f81f58063e0d8e018f805f8063e06c6018f805e8063e0866018f81918063e0f66018f80c7806560b7e019583f5806560fde019581208065606be019581a88065604ee0195840080656020e01958003806560a0a019580148065600020195836580656009a001e80c7c0c8c031f07b300c7c2104031f02db00c7c10d4031f04ab00c7c193c031f064100c7c107c031f054900c7c1244031f041d00c7c129c031f04a500c7c1234031f041900c7c179c031f05f300c7c17f4031f05a900c7c183c031f03e900c7c0fac031f06c700c7c0fb4031f061d00c7c16d4031f03e700c7c1814031f05f900c7c0384031f023700c7c0b3c031f043100c7c001c031f000b00c7c0434031f01eb00c7c1694031f050500c7c17a4031f001f00c7c07b4031f000100c7c21240ca1012382488048e083a012382538048e094a012382468048e0832012381b18048e0c9a012383138048e0bce012382f98048e0bfa012382d48048e0c1e012381f48048e07d6012383638048e07da0123830e8048e0246018f807a8063e01e6018f83a28063e0b7e018f840e80972024704350091c12ac024704190091c1234024705b50091c0f9c024706050091c17e4024705ef0091c0d8c024706290091c193c024706410091c107c024705490091c12440247041d0091c129c024704a50091c1934024706270091c179c024705f30091c17f4024705a90091c183c024703e90091c0fac024706c70091c0fb40247061d0091c02fc024700bd0091c10cc024702830091c1d3c024703590091c03f4024703570091c219c0247086d0091c2024024706510091c063c024703050091c1dec0247012300cac17a4032b082700cac213c032b074303c14063e06c6018f83268063e0c4e018f820c8063e091a018f82da8063e07ce018f83028063e0bf2018f82f78063e0c52018f83278063e094e018f82528063e0bce018f82f98063e0bfa018f82d48063e0c1e018f81f48063e07d6018f83638063e017e018f81418063e017a018f82558063e0e9e018f81ac8063e06ae018f84368063e10ce018f842d8063e01fa018f821a8063e0c82018f820f8063e0a92018f81748063e032a018f81678063e0306018f81b88063e026a018f82af8063e0282018f80a88063e02a6018f82ca8063e080a018f806e8063e0802050480c1c0b4c0307024500c1c21dc0355012382558048e06c6012383a78048e05a6012382488048e083a012382538048e094a012382468048e0832012382f38048e0be6012382fe8048e0b52012383078048e07d2012381f58048e0d8e012381f68048e0c3a012382548048e08660123831a8048e0b6a012381f38048e0c0a012382fc8048e0ef6012382f48048e10f6012380918060e061e018380928060e024e018383c18060e0c66018381228060e0996018380d48060e031e07928091c0c14024704910091c10740247061d0091c12a4024704330091c18d4024700bd0091c1d14024701f30091c1cf4024703710091c060c024701870091c04d40247013f0091c048c06db00dd01b6c113c0d890195820c80656091a019582da8065607ce01958302806560bf2019582f78065606c60195831480656017a0195825380656094a01958326806560c4e019582f3806560be6019582fe806560b52019583078065607d2019581f5806560d8e0195832780656017e01958141806560956019583a78065606b2019581ab806561012019583288065610da019584348065610ce0195842d8065601fa019581698065605ea01958343806560d1a0195834a8065606da0195843d8065606fa01958122806560356019580d480656032a038580c5815e206fb037101bec04d411b1) (ReplayFast.packedGroup 3 0x3eb00cac1b1c032b03ed00cac1874032b00bf00cac02f4032b019500d6c001c035b000b00d6c1694035b05e900d6c1194035b071f00d6c1dac035b02f300d6c20c4035b083700d6c0d7c035b003500e9406560646019581b1806560956019581b4806560b26019582488065609520195828d80656083a0195825380656094a01958246806560832019582f3806560be6019582fe806560b52019583078065607d2019581f5806560d8e019581f6806560c3a0195825e806560976019580c780656060a019580d680656106201958429806561162019581018065606ca01958172806560e3a0195808680656121a019583c080656032a01eb83b3807ae0e8a01eb83b2807ae11ce01eb8426807ae09d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43500cac12ac032b041900cac1234032b05b500cac0f9c032b060500cac17e4032b05ef00cac0d8c032b062900cac193c032b064100cac0c8c032b055900cac048c032b036900cac164c032b049100cac12a4032b051b00cac1074032b04a700cac1294032b064d00cac189c032b05e700cac17cc032b05fd00cac16a4032b060f00cac0fa4032b) (ReplayFast.packedGroup 0 0xcac107c032b))))
def a6 : List (Nat × Nat) := [(145,0xd506782700b604f02680bc04401c), (193,0x1e20cf050024411c08c), (199,0x4801b00c205c02d814009e04d010004401c00c), (202,0x6a833c13809003081700b604f026808804001c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed8172807b60f1a01ed82ff807b604f601ed83ef807b6046a074680cac2434032b078100cac244c0ecd0155824880556083a0155825380556094a01558246805560832015582f3805560be6015582fe805560b52015583078055607d2015581f5805560d8e015581f6805560c3a0155807e8055601ca015582548055608660155831a80556017a0155817a805560e6a01558347805560c6601558486805560f02015583b3805560e8a0155813e8244a01c3001700704048e01fa012380728048e086a0123825f8048e0956012382468048e094e0123825d8048e094a012382488048e08320123820e8048e083e012383138048e0bc2012383208048e0e96012382a48048e0f6601238091805560c3a015581f6805560d8e015581f58055607d201558307805560b52015582fe805560be60155809e80556059e0155800380556001601558378805560b4a01558282805560b5e0155816b80556038a015580e0805560ffa015582d9805560d9e015580e880556100a0155842580556008a0155832480556009a015580008007a027b06bf009ec1ecc027b00fd009ec0394027b02e9009ec02f4027b08ed009ec09dc027b0085009ec037c027b010d009ec0374027b0741009ec2174027b007f009ec14ec027b045b03694048e083e012382a48048e01fa012380728048e017a0123825f8048e0976012380708048e059e012380038048e0de2012382d28048e05ae012380e08048e0d9e012384008048e008a012380e98048e0222012384288048e0f0207448070c039401c300e10091c23b4024708510091c04340247078103a240186086a0061820c80186091a006182da8018607ce00618302801860bf2006182f78018609560061825480186094e0061825c801860976006182528018609220061820e80186083e0061817a801860c9a006181b1801860c4e00618314801860bce00618327801860be600618320801860bfa006182d4801860c1e006181f48018607d6006183638018607da0061805f801860c3a006180918018606d20061828d801860b2600618030804f6085e013d807a804f601e6013d821e804f60e8a013d82df804f602aa013d840e804f60f2e013d83b9804f60646013d812e804f604d6013d8458804f60ab2013d816d804f60fd6013d812c804f606ca013d81af804f606ee013d838e804f6009a08ac8030c0d8c00c304ab0030c048c00c303690030c164c00c304910030c12a400c3051b0030c106400c3048d0030c16d400c303e70030c181400c305f90030c17bc00c306290030c193c00c304a70030c129400c3064d0030c189c00c305e70030c17cc00c305fd0030c16a400c3060f0030c0fa400c303eb0030c1b1c00c300bf0030c10d400c306410030c0bd400c30061009ec0b4c027b0863009ec0554027b013d00cac0b6c032b079d00cac0d7c032b01eb00cac20dc032b014500cac08c4032b08a100cac15e4032b047f00d54055610c60155816980556092201558254805560a36015582df805560e9a015583b980556059e015583ba8055611420155823f8160a027b0433009ec0d8c027b0369009ec06b4027b0863009ec1244027b04a9009ec146c027b041d009ec129c027b04a5009ec1234027b0419009ec179c027b05f3009ec17f4027b05a9009ec183c027b03e9009ec0fac027b06c7009ec0fb4027b061d009ec02f4027b041f009ec0bd4027b00fd009ec0654027b0111009ec0554027b068f009ec0b3c027b013d00f6c20d403db084700f6c211403db077500f6c228403db035100f6c0d7c03db036700f6c15bc03db000900f6c169403db050500f6c07c403db002900f6c0dac03db085f0365404f601fa013d8219804f606c6013d81b4804f6035a013d8431804f605a6013d8255804f60b26013d8248804f60952013d828d804f6094e013d8252804f6091a013d820c804f60bce013d82f9804f60bfa013d82d4804f60c1e013d81f4804f607d6013d8363804f607da013d831a804f60b6a013d81f3804f60c0a013d82fc804f6083a013d820f804f60356013d80c1804f60462013d81b8804f6107a013d80f5804f605b2013d82b7804f6025a013d842c804f60f96013d8022804f60bd2013d801a804f60eee036a8096c04f4025b01410096c112c025b012d0362407ae06d201eb81af807ae106e06b880d6c1244035b041d00d6c129c035b04a500d6c1234035b041900d6c179c035b05f300d6c17f4035b05a900d6c183c035b03e900d6c0fac035b06c700d6c0fb4035b061d00d6c16d4035b03e700d6c1814035b05f900d6c0c14035b077b00d6c17a4035b077500d6c2094035b074300d6c1cbc0f050195807e8065606c60195821980656095201958248806560e6201958486806560e8201958269806560ece01958189806560f7e019581228065606e6019581368147200c303630030c12ac00c301230030c0da400c305930030c124400c304a90030c146c00c304190030c123400c305b50030c0f9c00c306050030c17e400c305ef0030c18a400c3064f0030c129c00c304a50030c193400c306270030c179c00c305f30030c17f400c305a90030c183c00c303e90030c0fac00c306c70030c02fc00c304350030c190400c304bd0030c12e400c3041f0030c0c8c00c305590030c065400c305bf0030c06b400c307730030c1db400c307ef0030c0b6c00c3082b0030c1e8c00c308430030c22c400c303710030c0d4400c302010030c0d9400c307a90030c1f2400c300050030c22d400c302e10030c018403d7005b00f5c0c0403d7012100f5c0a9c06e501958191806560f5e019480d6c0da4035b04a700d6c1294035b048d00d6c1064035b05e700d6c17cc035b05fd00d6c16a4035b060f00d6c0fa4035b03eb00d6c1b1c035b036300d6c10cc035b05bf00d6c1dcc035b076d00d6c0974035b037100d6c0c4c035b082700d6c2074035b07dd00d6c0904035b037500d6c0ddc035b056d00d6c04c4035b08ab00d6c0574035b018700d6c05c4035b016500d6c215c02f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1ed82f3807b60be601ed82fe807b60b5201ed8307807b607d201ed81f5807b60d8e01ed81f6807b60c3a01ed82da807b607ce01ed8302807b60bf201ed82f7807b60c5201ed82f1807b601fa01ed8072807b600c201ed8254807b6086601ed831a807b6017a01ed821a807b6095601ed820f807b601c201ed83a5807b60c8a01ed82f0807b60a9201ed80aa807b6060a01ed80ca807b6022201ed808c807b603e201ed8489807b603da01f78092807de0fee01f78362807de0c5601f7809c807de100201f7806e807de008a01f7805b807de0066050480f8c0c1403e3049100f8c107403e304a700f8c129403e3048d00f8c106403e305e700f8c17cc03e305fd00f8c16a403e3060f00f8c0fa403e303eb00f8c1b1c03e303ed00f8c187403e305b500f8c0f9c03e3060500f8c17e403e3076700f8c1e0c03e3012900f8c0c740bd101ed808c807b6030a01ed8182807b6083e01ed82a4807b6086601ed8254807b6092201ed820e807b6094e01ed8252807b6091a01ed820c807b60bce01ed82f9807b60bfa01ed82d4807b60c1e01ed81f4807b607d601ed8363807b607da01ed830e807b60c7201ed807e807b601ca01ed831a807b6017a01ed82da807b607ce01ed8302807b60bf201ed82a1807b60f1201ed8489807b60bd201ed8092807b60ffa01ed8319807b60d8a01ed8377807b60a1601ed809c807b60b4a01ed816b807b601ba01ed8350807b60cfe01ed822a807b6061a01ed80af807b602ba) (ReplayFast.packedGroup 0 0x1ed8248807b6083a01ed8253807b6094a01ed8246807b60832))))
def a7 : List (Nat × Nat) := [(48,0x6a833c13805b027813404401c), (112,0x3a0835413a06102e016c09e04d017808002200c), (145,0x1c5cba00d5051027412006102e016c09e04d017808804001c), (150,0x3a11c0c2e00f007202000e206c032014009e030), (158,0x3a01c5c0c205c02d813c09a02f010004401c00c), (170,0x2e8835413a06c03081700b604f02680bc04000c), (202,0x1d042c00ec06a82740c205c02d814009e020), (214,0xba20d506782bc14409103901b409a02e), (245,0x1dc0de06a82c014009c04700b803c01c), (246,0x17441aa0cf05102400c205c02d813c09a02f011008003800c), (248,0x17441e00d503681700b6050027813405e020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x210058c1c74016302eb0058c2164016307d10058c1ea4016307670058c150c016309130058c02c4022f0827008bc20c4022f07fd008bc0a54022f03ad008bc0ea4022f05610458402c601fa00b18253802c60dde00b18285802c601b200b1816b802c60d4200b180af802c6077200b180e1802c603a606ce8041c0184010700bd0041c10d4010701170041c0b6c010700510041c020c016300e70058c03a4016303350058c0ccc01630823012e4020e00a2008384368020e10ce0083816d8020e097e008382468020e094e0083825d8020e094a008382488020e08320083820e8020e010600b182f3802c60be600b182fe802c60b5200b18307802c607d200b181f5802c60d8e00b181f6802c60b7e00b1830e802c604ba00b180f6802c6104e00b18411802c603a200b183b3802c6059e00b1809a82362010700510041c09640107086d0041c0b6c010704bf0041c12ac0107048d0041c129c010704bb0041c1294010704190041c107c010706270041c1784010706410041c1d2c010701cf0041c1eac010707ad0041c1b1c010706cf0041c1924010703eb0041c0fa40107060f0041c16a4010700830058c0b3c016300070058c1bc4016301c102d24020e083e008382a48020e04b2008382488020e083a00838041802c6104e00b18058804ce04ba0133830e81702010704bf0041c12ac010704b90041c1bbc0107050b0041c15e4010705a50041c0b5c010701c30041c06c4010705b30041c06fc010700690041c0b2c0107067500114014610da005184348014610b60051816d80146083200518246801460b6a005181f3801460c0a005182fc801460bde0051825f8014609560051825d80146083e00518072801460f5e005183ce801461012005183a580146065200518192801460642005182f0801460c5200518313801460bc600518322801460a92005180288020e059e008383788020e03a2008382c38020e0f42008380d88143200a304910028c107400a304a70028c129400a3048d0028c106400a305e70028c17cc00a305fd0028c16a400a3060f0028c0fa400a303eb0028c1b1c00a303ed0028c187400a305b50028c0f9c00a306050028c17e400a3041f0028c0144010707fb0041c1ff4010708510041c0cbc010705e90041c1d14010700630041c04ac0f0d005181908014606520051817480146095600518377801460a16005182bc801460b4a0051816b801460386005180d880146065e005182868014600d20051844380146112e0051833b801460be2005181968014600a20082808bc0184022f0491008bc1074022f05ad008bc045c02670133011bc039c046f00e9011bc0cd4046f0333011bc208c046f07ed012e404ce09220133820e804ce0b5a0133808b804ce00c20133805e804ce08660133825f804ce095201338246804ce094e0133825d804ce094a0133820c804ce046e013382f3804ce0be6013382fe804ce0b5201338307804ce07d2013381f5804ce0d8e013381f6804ce0b7e0133830e804ce0fda0133812e804ce0c72013380f6804ce062601338413804ce1046013383ee804ce0c46013380e8804ce0ece01338099809b6059e026d83ff82362046f0061011bc1244046f041d011bc16b4046f0117011bc0964046f0435011bc12fc046f04ab011bc12e4046f04bb011bc107c046f0627011bc1784046f0641011bc1d2c046f02370136c152404db07b30136c001c04db02cf0136c169404db05050136c1bc404db01c10136c0b5c04db06cf0136c200404db01070136c011404db004d0136c007c04db02cb0136c000404db06490136c212c04db01bd0136c1e8403a1025981cd809660fda0259821f80972046f0491011bc1074046f05ad011bc045c046f0061011bc02f4046f0435011bc12ac046f048d011bc129c046f04a5011bc1064046f041f011bc1904046f074b011bc1524046f08ed011bc0134046f0259011bc08dc04db061d0136c1afc04db03ed0136c170404db06c70136c097404db03eb0136c209c04db03e90136c1bbc04db050b0136c183c04db05a50136c0b5c04db05a90136c19d404db00690136c16cc04db01c30136c1b3c04db0107038c409660a92025983f6809660fee02598425809660d9e025981ad8096610020259808380966008a025983658096600660259801481412046f00bd011bc107c046f0549011bc09dc046f08ed011bc0184046f04a9011bc10cc046f0635011bc1234046f04a7011bc1294046f0491011bc1064046f041d011bc07b4046f05c1011bc16fc046f06c7011bc0fac046f03e9011bc183c046f05a9011bc02c4046f06ef011bc142c046f05a5011bc0b5c046f0675011bc116c046f0069011bc1b14046f05b3011bc04e4046f01c3011bc1b3c046f0107038c407b604ba01ed8411807b6103a0782808bc0184022f011700f6c1b2403db032900f6c038403db000b00f6c0b3c03fd011780728045e00c20117805e8045e086a0117820c8045e091a011782da8045e07ce011783028045e0bf2011782f78045e097e011782558045e094e0117825d8045e094a011782488045e083a0117820f8045e0c52011782f18045e0246011782f38045e0be6011782fe8045e0b52011783078045e07d2011781f58045e0d8e011781f68045e0c3a011780f68045e059e011783788045e05ae0117811a8045e0c8a011782a48045e013e011780e88045e0fee011781928045e100201d2804fc179c013f05f3004fc1814013f05f9004fc0bc4013f07fb004fc1ff4013f0851004fc17fc013f05e9004fc1d14013f0805004fc018c013f0781004fc057c013f0117004f408d6097e0235825d808d6059e02358378808d605ae0235807e808d601ca0235821a808d6083202358246808d60b6a023581f3808d60c0a023582fc808d60bde0235820f808d60f660235800b808d6000e02358005808d60bd2023583fe808d603a20235811b808d60fee02358425808d6022202358086808d6003e023580fb808d60db2023581a9808d60002050480fbc20040089) (ReplayFast.packedGroup 3 0x11836480046071a0011800780046031e00118182800460ed2001181c4800460ffa00118432807f2001f00110007c003c0c8d00b18072802c600c200b1805e802c6086a00b18255802c6095200b18246802c6094e00b18252802c6092200b1820c802c6083a00b1820f802c605ea00b18313802c60bc200b18320802c60ab200b180c7802c6060a00b180588045e0c3a011781f68045e0d8e011781f58045e07d2011783078045e0b52011782fe8045e0be6011782fb8045e01a60117828d8045e0b260117806c8045e0b4a011784188045e10a6011783fd8045e1162011783718045e0b66011782f58045e05ca0117801b8045e0cea071c8058c12ac016304a90058c1244016301950058c04340163))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11825d800460162001180088045e059e011780058045e0de2011780e88045e05ae011783fd8045e0ffa011784288045e075e011781db8045e0f02011780af81a820163074b0058c0ca40163062702f0400460bca001182f18004601ca0011803080046086a001182198004609560011820f800460162001182348004608da0011824480046090a) (ReplayFast.packedGroup 0 0x11807e8004601ca0011803080046017a0011825f80046094e))))
def a8 : List (Nat × Nat) := [(7,0x580049022810c04f009004401e004), (8,0x1c5cba00d5067828012006102e016c09e04d017008804001c), (40,0xd504e82400c205c027813409402f0110084038012), (65,0x1bb41aa0cf04801700b604f02680bc04401c), (79,0xe8264a2e8835417a09d03081700b605002780bc04001a), (88,0x5d006a8240044010), (251,0x8f02780bc02f010007c03400e), (282,0x2e8835414409d04801840b805b027813405e022010007002200d), (300,0x1aa0cf05182740c004f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f0014c1c94005308150014c0b9c005307d30014c1a440053068f0014c1e1c0053028d0014c1e04005307410014c018c005308510014c0c4c0053082d0014c0e54005302bd0014c0ab4074d001180728004600c20011805e80046091a0011825380046094a001182488004608320011820e80046002200298178800a6104e002983fd800a60ffa00298428800a6004a0029830e800a607da00298363800a607d6002981f4800a60c1e002982d4800a60bfa002982d9800a60be6002982d7800a60fa600298031800a60f0e00298182800a6025600298094800a60e8603de8012c0394004b00bd0012c0bd4004b07450012c1e04004b068f0012c0c14004b074303c140046083e0011821a80046095600118313800460bc200118320800460a92001180728004605d200118030800460ff20011805e8004608660011825f80046091a00118253800460976001182528004608320011817a8004603a200118377800460a16001180cc800460b4a0011816b800460022002581f6800960d8e002581f58009607d200258307800960b52002582fe800960be6002582d7800960fa600258032800960d2e0025833f80096047a002583a0800960d7e0025842e814b2002302d70008c107c002304350008c12ac002306270008c1784002306410008c1694002305490008c0394002300bd0008c10cc002304910008c10740023061d0008c0044004b01c30012c0094005303050014c1dec005301950014c0ebc00530069033f4009601ca0025805e8009605ea00258347800960d2e0025803281de2002306cf0008c200403a50001803080006017a0001821a80006083200018246800060b6a000181f3800060c0a0001824880006083a000182d680006097e00018253800060976000182528000605ea000180418000600020011816d8004600220025812c80096003e002582f3800960be6002582fd800960bfa002582d4800960c1e002581f48009607d600258363800960b7e0025812e80096104e002580e880096059e00d8800fc0b6c003f04ab000fc1234003f04a7000fc1294003f0419000fc107c003f02f5000fc02c4003f0627000fc073c003f07ab000fc1eb4003f05e1000fc1b1c003f06cf000fc1924003f0641000fc0fac003f03e9000fc183c003f05a9000fc17f4003f05f7000fc034c003f0579000fc1694003f01b1000fc001c003f050d000fc1e8401b10011816d80046097e0011825d8004601ca001183d7800460f3a001184048004606520011805880046064a0011819080046022e00118167800460de2001180e8800460b0e001183d0800460362050c8000c0184000300bd0000c10d4000304ab0000c12a4000304910000c0bd4000300010008c096400230011000fc210c003f0835000fc1fb4003f03bd000fc05b4003f051b000fc164c003f06f301014004604b20011820c80046091a001182da8004607ce0011830280046097e00118253800460976001182528004605ea001180088007e0bce001f82f98007e0bf6001f82fe8007e0b52001f83078007e07d2001f81f58007e0d8e001f82df8007e04ba001f84138007e03a2001f816780362002302590008c12fc002304ab0008c12ec0023041f0008c02c4002306270008c1784002306410008c156400230011000fc0b3c003f000b000fc0744003f0827000fc1ff4003f025d01d94004604b20011817a800460022001f806c8007e104e001f83fe8007e10a2001f812e8007e0766001f81ed8007e025608a68008c03a4002303bd0008c0974002303130008c208c0023081d0008c1f74002303bf0008c0f04002303c30008c1ea4002301270008c04c411b10001803080006083200018246800060b6a000181f3800060c0a00018255800060952000182488000605ea000180088000610860001841a800060066000180008007e0bce001f82fd8007e02da001f828d8007e0b26001f83798080a000300330000c01840003084b0000c1fdc000300fd0000c0394000304350000c12fc000304ab0000c12ec0003041f0000c02c4000306cf0000c0054000306270000c0094000305e10000c1924000302cf0000c001c000306410000c1bc4000305050000c0b5c00030001000fc00a4003f0049000fc0134003f0111000fc007c0267087903a0400ce106a00338421800ce090e00338244800ce071a00338284800ce047602068012c0394004b00b10012c0184004b07f70012c1b3c004b00150012c063c004b03050012c212c004b08410012c02f4004b04350012c12ac004b048d0012c129c004b04a50012c1244004b04190012c1074004b041f0012c0bd4004b06270012c1784004b06490012c1904004b00250019c1874006703ed0019c1b1c006703eb0019c0fa40067060f0019c16a4006705fd0019c17dc006700d300b640096002a002580ca80096021a0025801080096004a0033842c800ce0002003380e9800ce006605048008c0394002300610008c02f4002304350008c10640023048d0008c16d4002303e70008c1814002305f90008c17bc002304bf0008c12ac002304a90008c129c002304bb0008c1294002304910008c10740023041f0008c0044026705e70099c17cc026705fb0099c17f4026705a90099c183c026703e90099c0fac026706c70099c0fb4026707990099c18a40267051b0099c164c026705e30099c045c026702cf0099c0744026708310099c214c026707fd0099c080c026705e90099c1bcc0267000b0099c00240267064502d24045e0832011782468045e0b6a011781f38045e0c0a011782f38045e0bf6011782558045e083a011782538045e094a011782f98045e0bfa011782d48045e0c1e011781f48045e07d6011783638045e07da011783cc8045e0b26011782488045e09520117828d8045e0c3a011782fc8045e05ea0117806c8045e05e2011784188045e10a6011783fe8045e10a20117842a8045e1162011781018045e0bd2011783a28045e0bea011782f88045e05ca011780958045e009e090a806cc1bbc01b1) (ReplayFast.packedGroup 3 0x2982da800a607ce00298302800a60bf2002983bd800a603e2002982f4800a6033201828008c03f4002300e50008c0184002307f90008c02f4002304bf0008c129c002304bb0008c107c002300110014c0b3c005304310014c1bc4005301d10014c0b5c005307fb0014c1ff4005308510014c00a4006703950019c0e8c006707810019c057c0d4100298174800a6086a00298255800a60e9e00298313800a60306002982f0800a61202002981e5800a607be00298320800a60ece002981da800a6100a00298031800a60f02002982a4800a60d7e002983e9800a6022a007e8008c0394002300610008c02f4002304330008c12f4002304bb0008c0bd4002300110014c133c005308950014c1b240053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5a90014c183c005303e90014c0fac005306c70014c0fb40053061d0014c00a40067028f0019c0b3c006706f10019c0744006702d7004f400a609560029820e800a6094e00298252800a6091a0029820c800a60bce002982f9800a60bfa002982d4800a60c1e002981f4800a607d600298363800a607da002983cc800a60e9e002983fc800a60866) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4190008c1234002305b50008c0f9c002304bf0008c129c002304bb0008c1294002304910008c1074002300e50008c03f4002300110014c179c005305f30014c17f40053) (ReplayFast.packedGroup 0 0x2300610008c1fe4002300bd0008c10cc0023))))))
def a9 : List (Nat × Nat) := [(0,0xdda0d506782400b805b027813404401c), (8,0x71706a833c12206102e016c09e04d017808804001c), (15,0x5d006a833c14409d048013c09a02e0110084038012), (18,0xe8210007e035419e0a204881840b805b027813404000c), (108,0x6a833c1980bc057828814009d04800b803800c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3782f3800de0bd2003782f9800de0bfa003782d4800de0c1e003781f4800de07d600378363800de07da003783bd800de0f0e00378031800de00ca003782ff800de0b4a003780e181b62004b062700634004600c200118000800460ff2001181698004609220011820e800460b5a0011825f8004609560011825d80046002200258012800de04b2003783a7800de005200378167800de0de2003780e8800de104e00378418800de10a60037812e800de0356003781de800de046600378019800de0de608a08014c12ac005300610014c09640053074f0014c1fe4005302d30014c02f4005304a90014c124400530029001bc0bc4006f0827001bc20c4006f0853001bc1ff4006f0851001bc2154006f025d001bc0f6c006f03c5001bc0ef4006f03b3001bc04ac006f051b001bc228c006f08a1001bc22c4006f02e5001bc1bcc006f03ab001bc15e4006f004f001bc11cc006f090b001bc0bdc035100298030800a604b2002983fc800a605a60029805e800a6083200298246800a60b6a002981f3800a60c0a0029825f800a609760029817a800a603a200298377800a60a16002980cc800a60066002981d6800a60f0a002981de800a6020e002983aa800a6120a00298189800a6103a002983ee800a6077e002981e0800a6078600298073800a6025200298098800a602ba00298417800a60d1201788012c0184004b07f90012c1064004b048d0012c16d4004b03e70012c1814004b04bf0012c12a4004b04a70012c12ec004b04a50012c1244004b041d0012c00dc004b05e70012c17cc004b05fb0012c17f4004b05a90012c183c004b03e90012c0fac004b06c70012c0fb4004b061d0012c1e64004b051b0012c0094005302cf0014c1bc4005301d10014c00cc005308310014c1bcc11410025801480096104e0025842880092006f00e5001bc0184006f07f9001bc1064006f048d001bc16d4006f03e7001bc12fc006f04bb001bc107c006f00370022c0b3c008b01d10022c20c4008b08530022c011400ef038d003bc06840a110045825f801160ff20045825d8011603a200458428801160ff600458429801161062004583788011605ae0045816980116095600458253801160e9e004580d580116035e0045811980116046200458022801de0af2007782388011a008b04350022c12ac008b06270022c1784008b06410022c0b5c008b00fd0022c1bcc008b00d30022c0704008b08a10022c17fc008b06cf0022c0f04008b056f0022c217c008b07810022c0444008900378072800de00c20037805e800de08660037825f800de09760037817a800de006e00778243801de08da00778267801de091200778364801de071a0077802f801de0e4a00778173801de0d1e0077807f801de121a039c801bc0184006f07f9001bc02f4006f0435001bc12ac006f04a9001bc1234006f04a7001bc1294006f0491001bc1064006f041d001bc107c006f074f001bc189c006f05e1001bc1904006f0029001bc0bc4006f0827001bc20c4006f07fb001bc1ff4006f0851001bc2154006f0025001bc1874006f03ed001bc1b1c006f03eb001bc0fa4006f060f001bc16a4006f05fd001bc16cc006f05f3001bc17dc006f00d3001bc16c4006f05af001bc146c006f08a1001bc22c4006f0579001bc1694006f0145001bc0b94006f05eb001bc00dc00ef06cf003bc013c00ef07c1003bc15bc00ef067b003b400a60ff20029825f800a6097a0029825d800a603a200298377800a60a16002980cc800a605ae002980148020e060a008380198020e075a008380958020e0252008381e08020e077e0083840d80ae2006704ab0019c15e40067074f0019c12a4006704910019c146c006708630019c05140067010b00b0400a601fa00298072800a6017a0029825e800a6094e0029825d800a605ea00298352800a60d1e00298186800a6121a002983c0800a60e8200298189800a60f7e00298416800a6057a002981f1800a607ca002981e0800a607be00298148800a60fca00298162800a610c600298122800a605260029815281e9a002300610008c0004002307f90008c02f4002304910008c1074002305ad0008c12ac0023048d0008c129c002304a50008c1064002300110014c09640053074f0014c00a4006705e10019c189c006705e70019c17cc006705fd0019c16a40067060f0019c0fa4006703eb0019c1b1c006703590019c039c0f2100298255800a6000200298030800a609220029820e800a60b5a00298008800a604b2002983a7800a605d2002983fc800a6086a0029825f800a609760029820f800a60c82002982a4800a6005200338167800ce085600338218800ce03a2003380c1800ce104e003383fd800ce0ffa00338428800ce04ba003381e4800ce07b6003381d9800ce07b200338402800ce00c6003383e9800ce026a003383da8157a005304350014c12ac005306410014c12440053041d0014c16b4005300010014c0044005300610014c1fe4005300bd0014c107c005300290019c0bc4006708270019c1fec006707fd0019c21440067025d0019c0f24006703db0019c0ecc006708050019c018c0067012b0019c1f4c006700730019c1e1c0067008d0019c1aec0a990029820f800a6086a00298255800a60c82002982a4800a6000200298030800a609220029820e800a60b5a00298008800a604b2002983a7800a60ff20029805e800a6097e00298246800a6094e0029825d800a6094a0029820c800a603a200298377800a60a16002980cc800a60b4a0029816b800a6005200338214800ce0d760033805f800ce0d8e003381f5800ce07d200338307800ce0b52003382fe800ce0be6003382d7800ce0fa600338032800ce0b320033842b814ba005302d30014c02f4005304330014c1234005304a70014c1294005304190014c0bd4005303590014c1b1c005303eb0014c0fa40053060f0014c16a4005305fd0014c17cc005305af0014c0194005306970014c19cc0053077b0014c1ca4005302d90014c041c03ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2e70022c1e1c008b00630022c0e54008b07fb0022c070c008b07f1010e400de10da00378434800de083200378246800de0b6a003781f3800de0c0a003782fc800de006e00458413801160ff6004583fe8011610a200458012801160bce004582f4801160be6004582ff8011600c6004583c380116060a00458095801160252004583a180f7a004b079d0012c12fc004b04ab0012c12ec004b06cf0012c0094008b05790022c161c008b01930378400de0f3a00378436800de10d2003783fc800de083200378246800de0b6a003781f3800de0c0a003782fc800de0bde0037825f800de095600378253800de097600378252800de083e003780e8800de0dde00378285800de0332003782bc800de004a) (ReplayFast.packedGroup 2 0x45820c80116091a004582da8011607ce0045825380116094a0045824880116083a004582fe801160bfe004582d4801160c1e004581f48011607d6004583638011607da0045830e801160e8a004580af801160d460164801bc1e74006f086d001bc21a4006f00370022c133c008b04890022c122c008b06c90022c017c008b07250022c0dec008b))))
def a10 : List (Nat × Nat) := [(8,0xdda0d506781700b604f026808804001c), (18,0x5d006a828813a091030808804201c), (20,0x6a833c12206002e016c09e04d017008803800c), (25,0x1aa0cf057828814009b048822809e02e), (27,0x71706a833c13a09103901840b8050026812805e022010807002400c), (34,0x62107e035417408003601780b805b026812807801a)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cd0014c0bec005306230014c0a24005307df0014c1f64005302b3016140006001a000184888000609220001820e80006094a00018308800060b5a0001830d8000609520001817a8000600b20001821980006086a0001805e800060c6a0001831b8000600c200018000800a6085e00298213800a6085a0029807a800a601e60029821d800a6087a0029821c800a6010600298014800de05b60037807f800de00da0036807fc12ac01ff04a9007fc12ec01ff0827007fc21440b39006d821a801b6017a006d8030801b60002006d8217801b6084e006d807a801b601e6006d821e801b60872006d8254801b60866006d831a801b60922006d820e801b60b5a006d830d801b60c6e006d8216801b60876006d8041801b60052006d816d801b604b2006d825f801b60956006d825d801b605ea006d80e8801b60dde006d82be801b60af2006d8036803fe0b3a00ff819b803fe0f4a00ff83d5803fe0f5a00ff81c0803fe06ba00ff80d88143200db02e70036c12a400db04330036c18d400db00bd0036c107400db006d007fc206c01ff075903ab401b6097a006d825d801b60922006d820c801b6083a006d820f801b604ba006d815c801b60b82006d847e801b60502006d82a4801b60b4a006d8319801b6026e006d803681aa2010702590041c12ac010704a90041c12ec010707f90041c020c01ff009f007fc02fc01ff0827007fc21440b3900bf83fc802fe0dde00bf80198142a013f03bd004fc0f04013f081d03aa4020e0ff20083812c8020e09220083820e8020e0b5a0083825f8020e09760083804f8020e10a2008380e88020e0dde008380cc8020a013f03db004fc1d4c013f0745004fc2414013f0313004fc1f74013f06bf004fc1714013f073f004fc200c013f018700bc4020e08320083820f8020e0106009f81898027e103a009f840d8027e0fc2009f847e8027e0766009f81ec8027e07ba009f82a48027e0b4a009f809a8027e1006009f80bc8027e00ca06788041c12f4010704bb0041c1244010704190041c10740107041f0041c0974010702b90041c0af4010705c10041c23f4010703b30041c1394010705490041c1694010706330041c0194010701370354400a604b200298255800a609520029825d800a605ea002980148020e008a0083801b8020e104e0083842881672008b04ab0022c12a4008b04910022c210c008b08350022c1fb4008b03bd0022c05b4008b05930022c146c008b06f30101400de04b20037806c800de077a003781e0800de103a025c8014c0964005304ab0014c12a4005304bb0014c00dc005300290022c209c008b085102ce400de08320037820f800de0fda003783fb800de11fa00378199800de06fe003782a4800de11d600378026807da0053048d0014c129c005304a50014c1244005304190014c10740053041f0014c1bbc0053050b0014c00a4006f05e7001bc17cc006f05fd001bc16a4006f060f001bc0fa4006f03eb001bc1b1c006f03ed001bc16fc006f061d001bc0974006f081d03a2400a604b200298255800a6016200298313800a6002e00298476800a60bc200298026800a60c82002982d2800a60cea00298034800a60022002980e1800a603ee06ce8008c0f24002303cf0008c207404b90001803080006095200018219800060c6a0001824880006083a000182d680006097e0001825580006097600018000800460ff200118008800a610ce00298434800a610da0029801b800a6008a0029812c800a60052008383a78020e059e008382158020e0862008380e88020e0306008384138020e0ff6008384288020e04ba008381e48020e07b6008382e08020e07b2008380af8020e02ca008380b8804b2008b086d0022c21a4008b08670022c0184008b00bd0022c10cc008b04190022c1234008b05b50022c0f9c008b06050022c17e4008b04bf0022c12a4008b04bb0022c1244008b00e50022c03f4008b079d0022c01ec008b00250022c01dc008b05e70022c20c4008b07fb0022c1ff4008b08510022c17cc008b05fb0022c17a4008b051b0022c06b4008b08a10022c0114010702e50041c0b5c010707870041c0b3c0de1007b81c6801ee06f6007b80d0801ea00ef07f9003bc142c00ef06ef003bc009400ef0033003bc17ec0bcd00378436800de10ce0037842d800de00c2003783fc800de097e00378255800de09760037820c800de083e00378174800de006e0077812c801de0e9e0077803b8020e059e008382158020e0862008380e88020e0306008384138020e0ff6008383fe8020e04ba008381e48020e11fa008381d98020e07b2008380318020e0a920083809a8157a00ef0037003bc21b400ef0869003bc219c00ef0061003bc1fe400ef00bd003bc10d400ef0433003bc01dc010708270041c1fec010707fd0041c21440107025d0041c0f24010703db0041c0ecc010700630041c057c0107012b0041c01cc0107016b00b2401de09560077812c801de0e9e0077820c801de091a007782da801de07ce00778302801de0bf2007782f7801de0c5200778436801de10d20077842d801de0ff200778169801de097e0077825d801de03a200778377801de0a16007780cc801de0af20077816b801de00ee008383208020e11fa008382f08020e0eaa008381218020e0a46008384148020e04b6008380d48020e0c56008380c58020e1016064a803bc107c00ef0549003bc169400ef00770041c039c010706bb0041c1664010703b30041c2414076900778246801de094e00778252801de0832007781ac801de0d8e007781f5801de07d200778307801de0b52007782fe801de0be6007782d7801de0b3200778032801de0d7e0077811e81e1a006f0869001bc219c006f0061001bc1fe4006f00bd001bc10d4006f0433001bc12fc006f04a7001bc12ec006f00e5001bc03f4006f0037003bc0b3c00ef0431003bc1bc400ef01d1003bc0b5c00ef07fb003bc214400ef0045003bc17cc00ef05e7003bc009400ef0395003bc0e8c00ef015f003bc1a8c02c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x60f0014c16a4005305fd0014c17cc005305e70014c189c0053064d0014c1784005304910014c1074005306130014c0fb40053061d0014c168c005303170014c0c54005300b90014c13f4005304bf0014c12ac005304a90014c12ec0053041f0014c00a4006f02cf001bc001c006f06f1001bc1414006f08e9001bc0b5c006f0641001bc08ac006f04dd001bc1384006f0437001bc102c006f0587001bc18e4006f033f001bc2374006f0105001bc0124006f01110283400a60f5e002983d9800a6001a00298072800a6122200298252800a6091a00298000800a60d860029820c800a6094e0029830c800a607d6002981f4800a60c1e002982d4800a60bfa002982f9800a60bce00298313800a60c9a00298248800a6083a00298309800a607da0029830e800a611da0029803c800a6005200378040800de084600ea8014c1ebc0053000d0014c0394005308ed0014c05f4005301690014c0434005300170014c1234005304190014c1294005304a70014c1864005303eb0014c0fa40053060f0014c16a4005305fd0014c17cc005305e70014c12440053041d0014c184c005303ed0014c1874005300010014c168c005303170014c0c54005300b90014c13f4005306c30014c2444005304a90014c03140053022b0014c134c0053062f0014c23a40053061f0014c18d4005300c10014c09dc005303050014c1cec005303e10014c1cb4005307830014c1edc005308570014c1ee4005305070014c15940053) (ReplayFast.packedGroup 1 0x5307af0014c0034005300170014c0394005309110014c12940053048d0014c0004005306c30014c1064005304a70014c1864005303eb0014c0fa40053))))
def a11 : List (Nat × Nat) := [(0,0xd5067815809a022), (8,0x6a833c1740a003e018009e03a), (20,0xd503081700b405602680bc044011), (34,0xd506783301440a104e818005c01c), (59,0x62206a833c1780a204e82440c204f017008804201c), (61,0x1aa0cf051824405c01e), (79,0x35419e0ae04881f00c002e), (95,0x1aa0cf05e02bc14409d048813c05c01c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5fd0030c17cc00c305e70030c189c00c3064d0030c1fb400c305a30030c0c5c00c303150030c02e400c304fd0030c12fc00c304ab0030c12ec00c306ef0030c074400c3050b0030c15e400c301990030c0b5c00c3022b0030c16bc00c308e90030c019400c301290030c030400c300190030c1a0400c305990030c21740281002384888008e094a002382468008e0002002383618008e0832002382538008e0c32002381f58008e07d2002383078008e0b52002382fe8008e0be6002382f38008e0c4e002383268008e0c26002380148008e0b7e002383f68008e097e0023825d8008e01620023801180186059e006180058018603a2006183fe816ba0047000d0011c1234004704190011c1294004704a70011c1864004703eb0011c0fa40047060f0011c16a4004705fd0011c17cc004705e70011c02c4004700170011c1ecc004700e90011c2444004700010011c1b0c004706270011c1934004706130011c00a4004705bf0011c1fb4004704910011c1074004703ed0011c1874004704bf0011c12e4004700610011c0bc4004707a10011c1fec004707fd0011c2144004705b30011c16bc004707450011c018c0047012b0011c01cc004700790011c0084004700230036c1eb400db02cb0036c06f40c910061800680186091a0061820c80186094a00618253801860c32006181f58018607d200618307801860b52006182fe801860be6006182f38018601620061800b801860f660061807480186122200618000801860d8600618313801860c9a00618309801860052006182df801860fda0061824880186083a006181f6801860c3a006182d180186062e0061818a8018601720061827e80186097e006182558018609520061825d8018605ea006183778018603a200618285801860af2006182be8018605ae006181158018609a6006183178018611d20061847d801860c3e0061831a801860182006183d68018611da006180268018602920061833a8018600d2006181e68018603860061836780186033e006184568018603ee00618483801860c460061817d80186104600618144801860fbe0061815980b0a005309110014c12940053048d0014c0004005306c30014c1064005304a70014c1864005303eb0014c0fa40053060f0014c16a4005305fd0014c17cc005305e70014c189c0053064d0014c1784005305a30014c0c54005303170014c0034005304bf0014c12a4005304bb0014c1244005302f50014c0bf4005300e50014c00a400c305f70030c075400c304650030c08ac00c304750030c11e400c3047d0030c134c00c300490030c016400c301d10030c142c00c302cf0030c00dc00c302d30030c01ac00c302490030c232400c3028b0030c058400c307f30451401661062005984298016604120059827480802009308430024c20d4009302090024c13a404010037825f800de0976003780e8800de0a16003782be800de11ca0037841b800de0fe601608014c0034005300e50014c2444005304a50014c1234005300010014c1b0c005304190014c129c005306190014c0fac005303e90014c183c005305a90014c17f4005305f30014c179c005306270014c1934005304910014c1074005306130014c0fb40053061d0014c168c005303170014c0c54005300b90014c13f4005304bf0014c12a4005304bb0014c00a4006f07f9001bc0094006f00370024c10bc009304210024c10b4009300f70024c1d14009308510024c0314009301d10024c1bbc0093050b0024c08ac009301990024c0b5c0093062f0024c23a4009305af0024c18d4009300190024c0194009307d30024c118c0093067d0024c1a04009306730024c04bc009301c300cf400de122200378252800de091a00378000800de0d860037820c800de094e0037830c800de07d6003781f4800de0c1e003782d4800de0bfa003782f9800de0bce00378313800de0c9a00378014800de004a003783fc800de05a600378006800de01ca00378248800de083a00378309800de07da0037830e800de0b460037818b800de097e0037825d800de006e00498167801260de2004980e88012605ae004984298012610a200498484801260e8a004982c3801260f6e00498367801260036004980828012603ee004980888141a006f0911001bc1294006f048d001bc0004006f06c3001bc1064006f04a7001bc1864006f03eb001bc0fa4006f060f001bc16a4006f05fd001bc17cc006f05e7001bc189c006f064d001bc00a4006f0025001bc0034006f00e5001bc1244006f041d001bc184c006f03ed001bc1874006f05a3001bc0c54006f00370024c1ff4009308510024c0204009305af0024c1d14009304230024c0334009307d30024c1edc009300eb0024c044c0a0d00378488800de094a00378246800de000200378361800de083200378253800de0c32003781f5800de07d200378307800de0b52003782fe800de0be6003782f3800de0c4e00378326800de0ff200378248800de083a00378309800de07da0037830e800de001a003782d1800de062e0037818a800de01720037827e800de097e00378254800de09760037817a800de018a003780e8800de0dde00378285800de0456003780cc800de05ae00378317800de11d2003782d7800de0c3e0037831a800de01820037800c800de00ca0037834b800de0cf200378182800de02560037839d81d120053000d0014c0394005309110014c12940053048d0014c0004005306c30014c1064005304a70014c1864005303eb0014c0fa40053060f0014c16a4005305fd0014c17cc005305e70014c189c0053064d0014c12440053041d0014c184c005303ed0014c1874005305a30014c0c5c005303150014c02e4005304fd0014c12fc005304bb0014c0bd4005300b10014c1ecc005300170014c1ebc00530029001bc10bc006f0421001bc03dc006f08ed001bc1d14006f0149001bc2144006f01a7001bc0314006f05af001bc1194006f022b001bc15f4006f08e9001bc1bc4006f0065001bc0b5c0ce9) (ReplayFast.packedGroup 4 0x4709110011c12940047048d0011c0004004706c30011c1064004704a70011c1864004703eb0011c0fa40047060f0011c16a4004705fd0011c17cc004705e70011c189c0047064d0011c184c004700290011c16fc004707ed0011c12440047041d0011c0fb40047061d0011c168c004703170011c0034004704bf0011c12ec004702e90011c008c00c302d30030c241400c307670030c039c00c307ff0030c04d400c300610036c0b3c00db04310036c1bc400db01d10036c214c00db07fb0036c1ff400db08510036c242400db05b30036c16bc00db07450036c161c00db08050036c018c00db07b50036c1b3c00db001b02af40186001a0061824880186083a0061825280186094e006183098018607da0061830e801860052006182df80186004600618482801860ece0061809a801860ffe0061807380186122200618246801860002006183618018608320061830c8018607d6006181f4801860c1e006182d4801860bfa006182f9801860bce00618313801860c9a00618030801b60ffa006d8428801b60b5e006d83a2801b60f06006d83da801b601d6006d80a781f3200c3000d0030c124400c3041d0030c129400c304a70030c184c00c303ed0030c187400c300290030c16fc00c300230030c241400c307670030c04d400c307ff0030c039c00c309110030c123400c300010030c1b0c00c304190030c186400c303eb0030c0fa400c3060f0030c16a400c3))
def a12 : List (Nat × Nat) := [(17,0x1aa05a02b013405e022), (20,0x1aa06102d015809a022), (27,0x1d60d506602f015e0a6050027412008e04500b803800c), (36,0x1d60af053028411c02e), (44,0x1d60bd057829811c02e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d831a801b60052006d825f801b60976006d8167801b60de2006d816b801b60856006d8217801b6017a006d820c801b60b6a006d81f3801b60c0a006d82fc801b60bde006d8314801b60bc6006d820e801b60b5a006d820f801b603a2006d816d801b60ff2006d83f6801b60fee006d8062801b60246006d811a801b60c8a006d8192801b60a92006d82d3801b61002006d8115801b603a6062c800cc12a400330023000cc10cc00330635000cc003400330001000cc168c00330317000cc0c54003300b9000cc13f4003304a5000cc1234003306c3000cc184400330083000cc209c00330841000cc006400db02f70036c039400db0517006240066094a001983088006612220019800680066000200198011800660106001980368006609220019825380066091a00198255800660d86001982d180066062e0019818a8006609fa0019805c80066086a001982548006608660019831a80066005200198428800660ff6001984208006610620019841380066017a0019820e800660b5a0019825f8006609760019817a80066020e0019806280066120a0019828a8006605f600198089800660456001983168006611d2001983a2800660ece001983c18006600320117807a8045e026a011783468036a022702fb0089c168c022703170089c1b0c022704930089c15e4022704cb0089c1384022704df0089c064c022706f10089c161c022702650089c0c44022702c50089c0c34056d010784288041e0ffa010784208041e10a6010784138041e0952010782198041e0c6a010782d18041e062a0107818b8041e091a010782538041e094a010782488041e08320107820e8041e05ea0107817e8041e01e60107807f8041e0456010783178041e0c5a010781f68041e0102010783638041e0b52010781f58041e07d2060e807fc0b4c01ff05a3007fc0c5c01ff04a5007fc123401ff06c3007fc12ac01ff0491007fc124c01ff0579007fc033401ff06f5007fc064c01ff024900d5401b60922006d8252801b6094e006d8246801b60956006d8361801b60b46006d818b801b6062a006d827e801b60172006d821a801b60952006d8219801b60c6a006d8014801b610a2006d83fe801b61082006d8429801b6104e006d805e801b6083a006d82d6801b60832006d817a801b600da00ff8062803fe0a2e00ff817b803fe048e00ff8066803fe0c5e00ff8316803fe07da00ff83a2803fe0d8e00ff807a803fe07d600ff8040803fe07d200ff8307816a2019b03090066c132c019b04dd0066c137c019b02990066c0c14050d008382488020e094a008382538020e091a008382558020e1222008380008020e0d86008382d18020e062e0083818a8020e001a0083827e8020e0172008380118020e086a008382548020e08660083831a8020e00520083805e8020e083a008383088020e0b5a0083825f8020e097a0083825d8020e083200838041803360ff200cd83778033603a200cd8285803360af200cd80cc8033605ae00cd81158033609a600cd8317803360c5a00cd84748033607da00cd831c80336003200cd83638033607d600cd81f4803360c1e00cd82d4803360bfa00cd82f9803360b5e00cd83e98033600ca00cd811e803360cee00cd829780336118600cd83ea803360c4600cd83a280336055600cd83f080af2010704910041c1294010704a70041c1234010704ab0041c2444010700010041c1b0c010705a30041c0c5c010703150041c0034010704fd0041c02e4010700230041c10d4010704a90041c10cc010706350041c00a40107041d0041c1844010705ad0041c01b4010700c50041c1fb4010700830066c0bdc019b00e70066c03a4019b05170066c208c066900c5824880316083200c5820e80316083e00c582e08031611fa00c5831780316045605a68041c1244010704a50041c129c0107048d0041c12ac010709110041c0004010706c30041c168c010703170041c0c540107000d0041c13f4010700b90041c008c010704350041c12a4010704330041c18d4010700290041c02f4010704190041c1074010706ef0041c142c010705790041c0b5c0107022b0041c18bc010708e90041c23ec010703ed0041c0064010706c70041c0fac010703e90041c183c010705a90041c17f4010705f30041c179c010700b10041c1eb4010708ed0041c0134010706750041c01a4010705b30041c070c010706cf0041c041c03ed006d8254801b60866006d831a801b6017a006d821a801b6091a006d8253801b6094a006d8248801b60832006d820e801b601ca006d8079801b600a2006d8091801b60bce006d80aa801b60be6006d8182801b603e2006d82fe801b60b52006d8307801b607d2006d81f5801b60d8e006d81f6801b60c3a006d8362801b6024a09128014c1064005305b50014c0f9c005306050014c17e4005305ef0014c18a40053041d0014c107c0053064d0014c193c005306270014c1904005305e70014c169c005305f30014c08ac005305fd0014c18bc005305a90014c0fb40053060f0014c1b1c005303eb01f44008e001a002380008008e0b460023827e8008e062a0023818b8008e094a002382468008e0d86002384888008e097e002382548008e094e0023825d8008e09220023820c8008e083a0023817a8008e0c32002383098008e07d6002381f68008e07d20023830e8008e0c1e002382d48008e0bfa002382f98008e0bce002383138008e0bc2002383268008e0052002382df8008e0fda00238011801b60bee006d80ea801b608ca006d8115801b608ea006d823c801b608fa006d8269801b60c5e006d802c801b60c6a006d80e8801b608c2006d822f801b6059e006d801b801b605a6006d8431801b6120a006d80cc801b600d6006d83b3801b60b5e006d817b801b60f96006d8094801b600c2006d8187801b60faa006d83da801b602ce006d80b5801b602e2006d8039801b60282006d8172801b6060e02048030c016400c304bd0030c12ec00c307450030c23dc00c3081d0030c13940579) (ReplayFast.packedGroup 3 0x780008001e0d86000782d18001e062e0007818a8001e001a0007827e8001e0172000780118001e086a000782548001e08660007831a8001e0052000783088001e0032000780368001e10a2000783fe8001e1082000784298001e104e000782158001e083a000782d68001e05ea000780288001e018a0007828b8001e048e000780668001e11d200078003800260012032a8028c10bc00a300bd0028c10d400a304190028c123400a305b50028c0f9c00a306050028c17e400a305ef0028c18a400a305e30028c12ac00a3041f0028c0144010701230041c08d4010705e90041c1914010700090282401b60922006d8252801b6094e006d8246801b60956006d805c801b6086a006d8254801b60866))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4350003c12a4000f04330003c18d4000f00290003c1844000f04bf0003c12ec000f02f50003c0064000f02cf0003c10ac000f006d0003c209c000f08310003c214c000f08410003c1fec000f07fd0003c2144000f00070004c0b4c001309090004c03fc001301130004c0bf40a29000782488001e094a000782538001e091a000782558001e1222) (ReplayFast.packedGroup 1 0x3c1244000f04a50003c129c000f048d0003c12ac000f09110003c0004000f06c30003c168c000f03170003c0c54000f000d0003c13f4000f00b90003c008c000f))))
def a13 : List (Nat × Nat) := [(3,0xd502b013405e022), (17,0xd502d015809a022), (20,0x3a103901b40d6064031c14409c049019809a0470110070024006), (48,0x74107583841aa0af05302380f802e), (98,0x3a11bb41c00d506382880cc060026811c044006), (102,0x10007e03c41ce0e4066031c1600ac)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9805e800260716000981b08002605ba0009825f8002609760009817a8002600120035816d800d610860035841a800d60fda003583fb800d61096003581cc800d606f2003581aa800d601e60035807e800d6002a003580c7800d6060a0035811e800d6032a003581c3800d6022200358086800d6023200358010800d60e3a0035842c800d60706003580e9800d600860035816b800d6006a006780158019e0de2006781c98019e071e006780cb8019e03d2006780ee8019e02da006781038019e060e00da8004c0bd4001300d90004c168c001303170004c00240629005181b08014605ba00518255801460b42005181cb80146062e0051818a8014601a600518114815e2001b03610006c105c001b04110006c1054001b04bf0006c12ec001b000d0028c0b3c00a304310028c1bc400a302d70028c014400cf03270033c1fe400cf01d10033c0bc400cf07fb0033c1ff400cf08510033c0e4c00cf03870033c0e8400cf08050033c057c00cf00a10033c1f4c00cf00ad003a40146001a0051821780146084a005181b080146097e0051825d80146059e005183788014600a20067816b8019e08560067800b8019e0016006781c38019e0ffa006780e88019e05b6006783f68019e0fee006781cc8019e06f2006784008074a00a302d70028c0d8400a304170028c0b7400a304ab0028c12a400a304a70028c124400a305a10028c0e5c00a303170028c0c5400a305330028c08a400a304d30028c15e400a305870028c1c4c00a3091d0028c071400a303790028c0e6400a303930028c200400a301010028c1ee400a3015f0028c1a7c0141000d81b080036082e000d820a80036001a005181938014600a2006781788019e0ff6006783fe8019e10a2006781c98019e070e006781d08019e100a006780af8019e0fa6006782b98019e015a00a28028c0d8400a307f90028c001c00a302e90028c123400a304190028c129c00a304a50028c111400a304470028c107400a304910028c12a400a304490028c18d400a306c50028c0fb400a306c70028c0fac00a303e90028c183c00a305a90028c105c00a304bf0028c12ec00a301d10028c142c00a301990028c0b5c00a303870028c1f4c00a3023d0028c1c2400a3008d0028c02b400a3012f0028c070c00a303790028c200400a3001b029e40036000e000d81748003606c2000d825f800360976000d8074800360f66000d800b80036001a005181cc801460fda005180148014610b600518434801460f560051829e8014606f20051804680146015e005180288019e0ae6006783788019e0a16006780cd80e1a00a304170028c105400a302d70028c070c00a300a501c9400a60732002983d9800a608260029820a800a611fe00298481800a60276002983ee80e92004708f901aa40066103a0019814081cba001b00f30006c1ebc01c1000782468001e0832000782538001e094a000782228001e088e0007820e8001e0922000782548001e08920007831a8001e0d8a000781f68001e0d8e000781f58001e07d2000783078001e0b52000781b08001e05ba000782558001e0b42000781cb8001e062e0007818a8001e0e2e000782998001e0452000782698001e0af20007837a8001e0dee000783898001e123a000781cc8001e01ee0007800380036064e000d83fc800360326000d8377800360356000d817b80202000f05a10003c0c5c000f03970003c0d84000f02dd0003c12ac000f03150003c08a4000f05790003c1c4c000f03990003c1244000f04a90003c14cc000f04d30003c2474000f00f70003c1c5c000f02e90003c1234000f04190003c129c000f04a50003c1114000f04470003c1074000f04490003c18d4000f06c50003c0fb4000f06c70003c0fac000f03e90003c183c000f05a90003c1ecc000f00ed0003c1ebc000f00810003c1bbc000f07f70003c1c54000f03790003c1c6c000f08010003c02140a790001848880006083200018246800060b6a000181f3800060c0a00018252800060c220001825f8000609560001825480006094e0001825d8000609220001820e80006083e00018006800060002000782d18001e0d860007818b8001e062a0007827e8001e0172000780118001e08660007821a8001e0c6a000780148001e000e0019800c8014604560051823c8014608fa00518269801460c5e005181f6801460d8e005181f58014607d200518307801460b52005182fe801460bee0051802c801460092005180e880146059e0051825280146091a005183618014608320051825380146095200518219801460c6a0051820e801460922005182d18014609fa0051818a80146062e0051820f801460b6a005181f3801460c0a0051805c80146086a005182558014600520051800c801460456005183178014607da005183638014607d6005181f4801460c1e005182d4801460bfa005182f9801460bce00518313801460bc2005182698014608f20051823e801460bee005180248014611f60051825f8014600b20051825d8014603a200518181801460b5a0051831680146017a0051817a8014608ca005182518014608ea00518004801460332005181698014610c600518035801460b5e0051817b8014600ce0051801b80146018a005184828014600c2005183b380146061e0051807a801460faa005183da801460f9600518142801460d260051834a8014600e6005183e68014611c20051817280146060e027a801bc0bdc006f00bd001bc1234006f02f5001bc0bf4006f00f3001bc2024006f0249001bc1a3c006f028b001bc0654006f04e70102400660b460019818b80066094a00198246800660d86001982558006603aa001982d3800660bf600198320800660bce0019831381782001304ab0004c12a40013048d0004c129c001304a50004c1244001304190004c1074001302f50004c1bbc001305790004c08ac001304790004c11f4001304d30004c18bc001300370004c0fb4001305f70004c1b1c001305fd0004c0fac001305a90004c0fa40c1d) (ReplayFast.packedGroup 3 0x35801b800d6073200358030800d601ea003583ea8242a0013048d0004c1064001304a70004c1294001304450004c111c0013041d0004c1244001304a90004c1124001306350004c1b14001303ed0004c1b1c001303eb0004c0fa40013060f0004c16a4001305fd0004c0034001300510004c02f4001303610004c1054001303270004c03a400130009001ac0bc4006b07fd001ac2144006b0387001ac0e84006b07d1001ac03d4006b012b03c340026091a0009820c80026094e0009825280026088a0009822380026083a0009824880026095200098224800260c6a000983628002607da000983638002607d6000981f4800260c1e000982d4800260bfa000980068002600a2000981938002601d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2383638008e07d6002381f48008e0c1e002382d48008e0bfa002380288008e017a002382088008e05ba0023820a8008e097e002382558008e09760023805f8008e03a2002383778008e0b46002380cc8008e0af20023818b8008e062a002381c38008e033a0023823a8008e08fa00238011800d604560035811e800d6035200358269800d605ee) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2381b08008e0ff2002381698008e091a0023820c8008e094e002382528008e088a002382238008e083a002382488008e0952002382248008e0c6a002383628008e07da) (ReplayFast.packedGroup 0 0x2380068008e0716002380048008e10c6))))))
def a14 : List (Nat × Nat) := [(0,0x6a815809a022), (3,0x3a0835409c04d017808c03800c), (4,0x3a0835412005b026808c03800c), (6,0x1d041aa05b02680bc04601c), (12,0xfd07583841aa0ad), (17,0x3a0835417805b026808c03800c), (20,0xd5030014009e02f011808002200c), (40,0xc400d502700b804601c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x581f48001610560005842180016006e0005830c80016096a0005800480016091e000582648001609f200058305800160b52000582dc800160bfa00058114800160be6000582bc800160bce0005827d800160e0a0005818f800160046000580028004e05ee0013807781b32000b02db0002c224c000b05770002c00fc000b031f0002c1034000b07d30002c136c000b04d50002c210c000b07a30002c1c04000b001d0002c004c000b02cb0002c1b3c000b08490002c0cec000b00050010c07840685000982218002600020009801a80026006e0009830c8002609660009831a800260aa6000981f680026096a00098006800261086000984158002605b60009820d800260b7a000982d080026062e0009818a8002601760009822080026083a0009820f8002605ea000982bd800260c3a000983198002609320009824a8002609360009811180026044e0009831c80026099e000982dc800260af20009830480026059a000982d4800260d660009818d80026001200218028800860e56002180108018601de006181a58018604fe05108028c0be400a300fb0028c188400a302af0028c0a040575002180f7800860636002183d980086081e0021820480086106a00218421800860f460021816d80086007e002180488008600420051800e8014600260051819e801461092005180e4801460672005182b380146000a005181a4801460682005184488014603c20051816f8014603b6005181a3801461022008e801bc1684006f0315001bc0c5c006f041b001bc0bd4006f04ff001bc16ec006f022302bd400d60b420035818a800d6062e0035820d800d6083200358256800d60a4e00358112800d60c2a003582dc8182a001b05a10006c0c54001b03170006c0004001b041b0006c1074001b02f50006c00d4001b057b0006c0034006f0223001bc1874006f05bb001bc0fb40aa50035820d800d60002003582de800d607d2003582d0800d6062a0035822a800d608b20035818b800d608320035820f800d605ea00358247800d6098e00358264800d609aa0035826b800d609fe0035827c800d60c160035830c800d60b52003582dc800d6096a003582fe800d60452003582f9800d60af2003582c4800d60bce00358166800d60e0a00358206800d6081600358207800d6063e003583d8800d6004600358395800d6002a0035817b800d6085200358077800d601da00358281800d6069a00358411800d60a220035814d800d60a9600358439800d6047200358133800d60afe003582d7800d60986003580c8800d605ca06fc8011c1364004704d70011c0be4004700f90011c03ec0047034d0011c0d3c0047081d015c400560f66001582fe800560be6001582f380056096a0015801f800560132001580108005605a200158009800560d9e001582a2800560392001580ec8005605e60015841c81c42001b041b0006c0004001b05bd0006c1684001b03150006c114c001b04550006c1164001b03170006c1104001b04430006c1074001b041f0006c0bd4001b057b0006c1264001b04950006c125c001b02230006c089c001b05b90006c16ec001b06090006c1864001b05530006c16a4001b04b30006c12d4001b03ed0006c17f4001b06350006c18e4001b06330006c17cc001b04cf0006c179c001b05790006c1c14001b04090006c1034001b031b0006c1ec4001b07b30006c002c001b05bf0006c0024001b000d000ac0054004700210011c03bc0047034b0011c208c0047027f0011c21cc0a210015817480056007e0015804280056007a0015842b814ea001b02d10006c004c001b033d0006c095c001b01c90006c144c001b082500ec400260636000983d9800260f620009820780026081a00098117800260b420009818a8002605d2000981a2800261126000982bb80026010e0009805480026025e000980e68002603ea00098004800360ace000d81688003605e6053a8005c0c6c001707b30005c1ec40017040f0005c102c0017022f0005c0bd4001700f90005c03b40017072b0005c00fc0017017f0005c02a4001700990005c0084001702d10005c004c0017033d0005c0724001700090005c1bfc001707110005c20e4001701d90005c0bec0017026103c640026081e0009820680026059a000982bf80026068a000980c88002603ea012e8000c1074000304910000c1294000304bb0000c129c000304a90000c12fc000306110000c16b4000309110000c0004001304150004c1044001304170004c1114001304470004c1124001303610004c1b4c001306350004c1b14001303ed0004c184c001300090005c0b3c0017042f0005c10c4001706f10005c0b5c0017000b0006c0c9c001b07f90006c0744001b02f10006c1fec001b07fd0006c2144001b03930006c0e1c001b03a10006c057c001b009d0006c02b4001b016f0006c01d4001b087900b24002e06c2000b825f8002e0976000b80048002e059e000b83788002e05ae000b82158002e085e000b82468002e0832000b82538002e094a000b82228002e088e000b820e8002e0922000b82548002e0892000b831a8002e0d8a000b81f68002e0d8e000b81f58002e07d2000b83078002e0b52000b82fe8002e001a000b80288002e017a000b81c58002e05ba000b817a8002e0016001581c3800560ffa001584328005603a20015816d800560fda001583fb800560732001581bc8005601fa0015800a8008e03a60023842e8008e10be002382b58008e07260023808c8008e038a002380b68008e01b6002381838243a0013048d0004c1064001304a70004c1294001304450004c111c0013041d0004c1244001304a90004c1124001306350004c1b14001303ed0004c1b1c001303eb0004c0fa40013060f0004c16a4001305fd0004c0034001300510004c02f4001303610004c1044001304150004c0024004707f90011c008c006b02f1001ac209c006b07fd001ac2144006b0387001ac0e84006b00f5001ac04ac006b090b001ac0bdc006b00e5001ac145c0731) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x530010c0154004305eb0010c1804004308830010c0074004304b70010c119c0043046b0010c14e4004305df0010c0bcc004307f50010c01fc0043006902d94007609da001d82668007609e2001d837280076042a001d8109800760c3e001d8179800761072001d83f38007605aa001d8367800760c46001d80848010a0027046f0009c1344096d000d831f800360a0a000d82d38003607ea000d82338190a001302e90004c1ec4001307b30004c23b4001308ff0004c0214001302e50004c01f4001302f30004c2014001308010004c16cc001305370004c12dc001304ef0004c13c40435000580008001608360005820c80016083e000582d080016062e0005818a80016006a000582de80016001a) (ReplayFast.packedGroup 2 0x36001a0021831f8008607e2002181f9800860b4a002182358190a001305fd0004c17cc001305e70004c004c001306270004c1784001304fd0004c168c001301390004c0bfc001302e90004c10740013041f0004c1ec4001307b30004c005c001308ed0004c00240043004d0010c0214004302e10010c015c0043))))
def a15 : List (Nat × Nat) := [(0,0x3540ac04d), (2,0x5e027012006702d015809c04d017808803a00c), (4,0x70332403901b40d606a02f0140067028013c09a02f011007402200c), (5,0x1dacc900eb06d833814009c048022c0ec06e030813809a02f013007402600c), (6,0x2bf0240020004), (9,0x6d03581a80a3), (10,0x192023a0f206d835019e0a0048022c0ec05001900bc04c022010005802200c), (14,0x1c0cba011e07983981c80b805b82980c804f01b008804000e), (17,0x1ca0bc02e813403a013), (26,0xd706a016809c04d), (27,0x362035009c04d), (40,0x76b08003ac1b60bc056817409a01d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f30050c20cc014306d70050c1b840143051d0050c09fc014304210050c0344014302730050c17b40143072b0467400f605ea003d8000800f60886003d820e800f607da003d830e800f6014a003d8259800f60c72003d817f800f60dd2003d801e80286100600a183118028604be00a1815881d1a007b04b3001ec1074007b02ff001ec0fb4007b06e9001ec133c007b061d001ec1814007b05f9001ec110c007b02e9001ec0004007b007f001ec0284007b00a9001ec17cc007b003d0303402b60c7200ad8189802b6010200ad8411802b60fb200ad8041816fa015304b30054c1074015302ff0054c0fb4015306e90054c133c0153061d0054c12d4015304430054c107c015302f50054c1e9c015300a50054c21d4015308730054c17c4015305ed0054c189c015305e1004840296096600a5831c80296096a00a5831d80296010200a5841e802960f6a00a582df802960c4200a582c7802960a9606b6801ec17e4007b041b001ec107c007b0883001ec225c007b0899001ec17c4007b05f5001ec189c007b0813001ec1924007b0577001ec009c007b06b3001ec101c007900a1826780286088600a18259802860c7200a1825a80286083e00a182f3802860bd600a18038802860c4e00a183d280286110e00a1844180286110a00a182f0802860c9200a18303802860b6200a1804880286102600a18013802860b5e00a18028800e200eb04fd003ac168c00eb022d003ac133c00eb0443003ac12cc00eb0639003ac23b400eb0149003ac021400eb0017003ac1ecc00eb0139003ac110400eb02e9003ac23fc00eb007d003ac230400eb02e5003ac0bcc00eb085d003ac188c00eb025f003ac0ac400eb0747003ac14ac00eb063b003ac09ec00eb030500a0401b60dbe006d820e801b60b5a006d83d8801b6000a006d8074801b611da006d8042801b6007e006d800b801b60f66006d8004801b60272006d8221801b605d2006d820d801b6083e006d8033801b600ae006d802a801b60c02006d8036801d605e6007583fa801d600fe007582d9801d6112200758034801d60aee06b28036c001400db00090036c03a400db07b10036c1b7c00db041d0036c16b400db00670036c015400db06010036c17f400db05f30036c014c00db05eb0036c220c00db04510036c015c00db02e10036c179c00db061b0036c23b400db01490036c021400db00790036c00fc00db00b30036c013400db00170036c1ecc00db04b50036c12cc00db04fd0036c168c00db01390036c110400db00010036c107c00db00710036c1b2400db06310036c189c00db006d003ac178400eb0313003ac20a400eb00a1003ac01d4014b08570052c2014014b08010052c15dc014b05b30052c1b3c014b06410052c165c014b01a502d3401d60bfa007582f9801d60bce007583d8801d6000a00758074801d611da007580a4801d6010a0075801f801d6009a0075800b801d60f660075825a801d609660075809c801d6088600758174801d6083e0075817a801d600fe00758048801d605ca00758051801d60b5e0075803a802960b0200a580fd80296060a00a5813f80296028e063c8050c17f4014305f30050c17ac014308830050c179c014300010050c0bd40143057b0050c12cc014304430050c0ba4014300a10052c028c014b007f0052c22fc014b08050052c2004014b06230052c16cc014b06cf0052c097c014b02b50052c14ac014b02bf0052c0864014b020d045d4028e083600a3820f8028e05ca00a382b38028e0b6600a384488028e00d200a382bb81aca014305fd0050c17cc014305e70050c0274014308050050c2004014305b30050c072c0d9d009d82f9802760bce009d8313802760bc2009d82f580276096a009d822180276083e009d803a802760af2009d80c68027603c6009d80f38027604ea009d82e1802760122009d82d78027603b6009d82d8802761026009d840b81f5a012308930048c1af4012305770320401c60bd60071817a801c60af600718221801c605fe00718047801c60f4e00718189801c600e2009180408024609a60091813980246090a01e48047c2224011f08750047c16bc011f063b0047c04a40dd9006782fe8019e0be6006782f38019e11da006780428019e002e006783d98019e09660067809c8019e0882006782218019e05d20067847f8019e00fa006780338023e05ca008f81798023e100a008f84008023e0c72008f82d98023e0d9e008f83188023e039605668038c17ac00e304cf0038c18e400e303130038c20a400e300810038c0c2400e305910038c206c00e305430038c09cc00e306210038c079400e302970038c223c00e302df0038c0c1400e3027f0038c01c40b5d006d825a801b60966006d83d3801b61112006d80368023e0b5e008f82a08234a010706230041c040c0f190081809f818ea00eb02d7003ac106c00eb041f003ac0b3400eb01c9003ac1acc00eb06cf003ac102c0095006d8259801b61052006d8444801b60a3e006d8469816ba00cf05fd0033c17cc00cf05e70033c23b400cf00850033c005c00cf07b30033c0ba400cf08ff0033c01f400cf08c10033c0b9400cf02f30033c201400cf08010033c188c00cf05b30033c1b3c00cf02b50033c072c042d0009809c8002600020009820d80026083a0009820f800260c32000983098002609fe000982d58002607da00098304800260b52000982fe800260be6000982f380026002600098313800260bc2000980068002601d2000983d8800260f660009800b8002611da000980048019e010a006784158019e0f460067841a8019e00420067825b8019e0902006782418019e0086006781708019e00aa0067829c8180200c304990030c126c03c5004384768010e010a0043800b8010e0f66004381748010e11fe0043803e8010e05ca004384028010e043a05b28010c13f4004305a30010c04e4004302ff0010c13b4004304cd0010c13c4004305250010c1b940043061f0010c188c004308c10010c0b84004300550010c08540c01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6d827b801b600ce006d8170801b600a6006d8228801b600aa006d82f5801b60c02006d8047801b6110601e4801ec1ec4007b0005001ec03a4007b08ed001ec05f4007b0149001ec0214007b0079001ec00fc007b0017001ec1ecc007b0009001ec12cc007b041b001ec0004007b05bd001ec0fa4007b060d001ec0f9c007b0605001ec17e4007b04fd001ec168c007b0139001ec110c007b02ff001ec1074007b041f001ec0bd4007b057b001ec01b4007b05a9001ec1824007b05ab001ec154c007b03ed001ec1874007b06e9001ec18e4007b04cf001ec01d4007b02e1001ec015c007b0053001ec1144007b0055001ec115c007b00ad001ec0294007b0309001ec1644007b0543001ec00f40143) (ReplayFast.packedGroup 2 0x3d8002800f60012003d8259800f60836003d8000800f60b7a003d81f4800f60272003d8221800f605fe003d8074800f60f62003d8476800f60292003d801e801b6098a006d826a801b609b6006d827f801b609f2006d82a9801b60b52006d81f6801b60bfa006d81f7801b60be6))))
def a16 : List (Nat × Nat) := [(4,0xda06b02f012006702d015809e04d017808803a00c), (16,0xe0664809704001e60e405f02e00ce06402780c005e00e), (30,0x1ac0bc050027012006702d015809a02f011007402200c), (33,0x64805f02f016409a037014009e02f013008002200c), (48,0x32418e0b805802a414c028), (51,0x717324036c178067028013c05e026011008002200c), (56,0xe825f80b804b01e40e406a033c17c0bc05c029814006e034019c0a004d01800a003a00c), (58,0x3a083ac1c80db033814009e02f013008002200c), (64,0xe8217007903c010007203701a00a0030), (65,0x3b585f81fc076037018409e02f), (71,0x1d04bf017007902c415207203701a00a004d), (72,0x15f825c11c04901b80ce03e01800bc05a02000e8038018004), (78,0x76b310050025c11e08e036c1920b8058029814409b04001b80ce05a02b013407c03001780a004402000e8038018006), (81,0xc9011c075836c17c0bc04d01c80b405602680bc0560220100074018006), (82,0x3a09bbc2e010007803901b60d4067833014007203701a00a0030), (86,0xe826ef0bf05c02020f203b01c80dc068028013c06002f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e70017c17cc005f05fd0017c16a4005f06090017c16ac005f06050017c17e4005f05ef0017c18a4005f05e30017c04e4005f02e90017c1074005f00870017c0264005f007d0017c1524005f001b0017c1914005f062b0017c102c005f040f0017c20e4005f07db0017c181c005f059f0017c056c0125002d8000800b60836002d820e800b6083e002d8269800b60dd2002d8234800b608da002d818c800b607da002d830b800b60b56002d8304800b60b52002d82fe800b60be6002d82f3800b60bca002d82f1800b60c8a002d82d3800b607e205a48013c110c004f00050013c0024004f04b30013c18e4004f041f0013c00f4004f000d0013c1784004f041b0013c0004004f05bd0013c0fa4004f060d0013c0f9c004f06050013c17e4004f05ef0013c13f4004f05a30013c133c004f06270013c179c004f05f30013c009c005b08070016c200c005b08050016c2004005b06070016c188c005b05ff0016c18ac005b025f0016c0ac4005b052b0016c072c005b055d0016c0afc005b020d010c4009e083e002780008009e000a0027827e8009e0b460027820d8009e0b7a002781f48009e0c1a002781f38009e00120027801e8009e099e002780368009e001a002782f08009e0c4e002782f38009e0be6002782fe8009e0b52002783048009e0b56002782a98009e0c0a002782fc8009e0bde002783148009e0bc6002781168009e0886002782598009e0c720027817a8009e0af60027825a8009e02720027817f8009e05d2002782ca8009e016a002780438009e011a0027804d8009e02a20027801c8009e004e002d82f8800b6005e002d8052800b6005a004f82c88013e0a86004f83038013e03be004f83298013e0f8e004f82ed8013e0096004f83cf8013e10e6004f82bf8013e0bd2004f82e38013e1126004f82e48013e0aee004f832b8013e0c8a004f832d8013e0b9e004f832f8013e0cca004f80578013e016e004f83538013e02b6004f83118013e04be004f815881d1a009705430025c1644009703090025c1b54009702930025c1884009702710025c223c009705c30025c1ef40fad002f82f3800be0be6002f8267800be0886002f831c800be0c0a002f82fc800be0602002f808e800be0c76002f82c8800be0a86002f8149800be0536002f8439800be060a002f8273800be09ca002f813e800be0bd2002f8310800be1126002f807d800be00e6002f801d800be00c6002f816b800be042e05fe8016c0004005b00050016c04e4005b041b0016c16f4005b03e90016c1834005b03e70016c0024005b003d0016c1814005b05f90016c17bc005b04cf0016c18a4005b041f0016c0034005b05e10016c189c005b05e70016c17cc005b05fd0016c16a4005b06090016c16ac005b05530016c13f4005b05a30016c01b4005b05950016c02d4005b00870016c026c005b01510016c12cc005b00390016c009c005b008b0016c178c005b022d0016c110c005b06390016c0bd4005b057b0016c12d4005b02ff0016c0ba4005b00a50016c1644005b05430016c0254005b07a70016c21cc005b057f0016c17a4005b05c70016c224c005b05c90016c15dc005b06570016c1914005b00030016c14d4005b04770016c1194005b02210016c08fc005b05a50016c1514005b00c10016c1664005b002d03154000e0836000382218000e0272000382ca8000e010e000384498000e0aee000383578000e0ca6000382ed8000e05da000382f08000e0c4e000383028000e0bf2000382f88000e01160003805a8000e0112000382f38000e0be6000382f78000e0c520003827e8000e0b460003817f8000e0cb6000382e78000e0ba6000383318000e0baa000380548000e11160003802e8000e00b60003832f8000e009e000383328000e0bea000380578000e016e00038001800be07ee002f8353800be0c96002f8185800be0422002f810a800be0366002f8105800be0c56002f82ff800be005e004a8057c1764015f066f0057c0004015f041b0057c107c015f06b30057c169c015f00c10057c1664015f02210057c19a4015f002d0057c19ac015f066d0057c18ac015f00d50057c15140cb900a9820d802a6083200a982ee802a60fae00a9832a802a60f9200a983e2802a60c9600a982e1802a604a200a98138802a601e200a9832c802a60bae0670804ac0c24012b05f1004ac0bbc012b079f004ac2264012b005d004ac1b5c012b0547004ac09fc012b004f02f4400e602a20039808a800e608860039831c800e609fa003982d1800e6062600398015800e60c7600398040800e602820039808d800e6024e003982e1800e610fa06208015c20a4005705530015c133c005700010015c1074005703090015c1644005708230015c150c005707d90015c16fc0057059f0015c03e40057010303754009e0bce002782f98009e0886002782598009e0c72002783028009e0bf20027827e8009e0b46002780508009e0c0e00278013800ae0f4e002b843a800ae1112002b831d800ae0bd2002b8463800ae0c46002b812f8147a004f041f0013c0034004f04b50013c12cc004f04fd0013c168c004f02ef0013c221c004f08810013c2214004f064b0013c170c004f05470013c009c005701590015c204c005700390015c0254005707d70015c0be4005700f90015c00ac0153083b0054c15d40b7d00a1826780286088600a18259802860c7200a1827e802860b4600a1817a80286110600a183d38028610ea00a18444802860c7600a18052802860bd200a1808d80286118e00a182e1802860c4600a1814f8028604be00a18158802860a5602be8036c003400db05e10036c189c00db05e70036c17cc00db06050036c17e400db05ef0036c18a400db05e30036c12d400db04b30036c0b4400db05490036c006c00db06450036c18ac00db040b0036c103c00db05450036c165c00db01d90036c075c00db05ff0036c072400db08910036c201400db05790036c15dc00db01b70036c06c400db00990036c181c00db064b0036c203c012d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x90013c12cc004f041d0013c0004004f041b0013c107c004f003d0013c0034004f05e10013c0bfc004f04b50013c00b4004f04cf0013c189c004f05e70013c17cc004f05fd0013c16a4004f06090013c16ac004f05530013c0fb4004f061d0013c18e4004f05bd0013c0fa4004f060d0013c0f9c004f06050013c17e4004f05ef0013c18a4004f02f50013c15ec004f04fd0013c168c004f01390013c009c011302f30044c20940113002f0044c013c011305950044c0224011b00b50046c0604011b005b0046c181c011b008b0046c167c011b015b0046c020c011b05bf0046c163c011b054b0046c162c011b05130046c1adc011b024f0046c166c011b06210046c192c011b08b30046c223c011b080f03eb4022e0c4e008b82f38022e0be6008b83028022e0bf2008b82f78022e0fbe008b83ed8022e0bfe008b83158022e1152008b817c8022e01f2008b844e816fa00c7040b0031c103c0125005d841980176104a005d8184801760b22005d82a18017604e60292802dc0bcc00b70627002dc179c00b705f3002dc181400b705f9002dc17bc00b70839002dc1fd400b707e7002dc18ac00b705ff002dc167c00b7010902b14013e001a004f82f08013e0c4e004f82f38013e0be6004f83028013e0bf2004f82f78013e0c52004f82f18013e0a92004f800d8013e0c8a004f83158013e0aee004f83f88013e112205fe8017c0bcc005f00010017c106c005f041f0017c0034005f05e10017c189c005f) (ReplayFast.packedGroup 0 0x4f04430013c0014004f))))
def a17 : List (Nat × Nat) := [(1,0x76b32515fcaa832508003c81e20ee06803281920be05e02e016e0a8053028812406803381680ac050027813407c03001780b404c022010007401c00c), (19,0x1c80d605e028013809003381680ac05002680c005e026011008003a00c), (21,0x3b59b142c010107903c41d60e406781680ac050027813404001d), (22,0x1e40ea07303901ac092048015809a010), (23,0x64a08e83c817e0a204902400ce05a02b013c09a0300178098044010), (28,0x74136284bc2020f207583900dc06702d01580a004f02680c004001d), (37,0x3b585002000f207883901a80cf06482c014403e01c00c004001d), (39,0x19282380bf051024812004f017808804001d008003c018004), (45,0x3629928b4e11e07902fc16e0a203201680ac04f011008003a00e), (46,0xf207883901a80cf06482fc1520a2), (49,0x4d816c07601f00dc04c013), (54,0x19281b60d606a033c17c0a2050024009e02f013008804001d008003c018004), (69,0x6ef325169c2380ff072035019e0bf051028013804d011008003a00c), (80,0x74137797e8ba217008003ac1c80db06a02f81780b705482800dc067028013c09a030), (84,0xed65a82bf901c2b014008003c41dc0d006482000dc06802b014009a03e01e00c0052020)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8259800f60dbe003d820e800f60b5a003d830d800f60c6e003d8000800f605ea003d82bd800f609fa003d82d1800f60272003d817f800f60836003d8269800f6007a009d81708027600ae009d80298027608a2009d822c80276015e009d806e8027605f6009d8050802760a3e009d830e8027607da009d830b802760b56009d8304802760b52009d82fe802760be6009d82f5802760146009d804e802e60c7a00b9809f802e6028600b98093802e6107e00b9841e802e6060a00b982e2802e60b8200b98157802e604a602ba804ec188c013b0803004e4028605fe00a182598028609a600a180a480286010a00a1801f80286016600a1802680286088600a1800080286083600a1831c80286014200b982d4802e60c1200b982d5802e60aa600b98056802e6061206e08057c106c015f041f0057c1084015f00c10057c1cac0d6500ad8259802b60c7200ad831d802b6010200ad80a1802b6024e00ad841e802b6060a00ad8310802b60b7e00ad8157802b604a602ba8051c1644014705430051c09cc0a3900a1822180286096600a1831c8028605fe00a1826980286000200a1817a802860af600a182fe802860be600a182f580286013a00a1842e80286010200a182c8802860a8600a1813981472013b05fd004ec17cc013b05e7004ec189c013b05e1004ec12d4013b0443004ec0ba4013b041f004ec0244013b007f004ec16bc013b00a3004ec0144013b02d7004ec02740143088d001d400f60002003d820d800f6083a003d8033800f600ea003d82d4800f60c3a003d8304800f607da003d830b816aa004f00050013c0024004f04b50013c12cc004f041b0013c0004004f05bd0013c0fa4004f060d0013c0f9c004f06050013c17e4004f05ef0013c13f4004f05a30013c04e4004f04430013c0bfc004f02e90013c1074004f041f0013c0bd4004f003d0013c0034004f05e10013c01cc004f057b0013c00b4004f04cf0013c189c004f05e70013c17cc004f05fd0013c16a4004f06090013c16ac004f05530013c0fb4004f061d0013c18e4004f008d0013c0224004f00270050c0bdc014300e70050c0394014300c90050c032c0143063b0050c16fc014305430050c208c0143054b0050c162c014305130050c13040143059b0050c127c014305c30050c0a4c014308330050c21d40143054f0050c17c40143059f0050c014c0143011f0050c200c014301570050c1a9c00f9008d8314802360bc2008d825a802360966008d84068023610e2008d8437802360c96008d8315802360a8a008d82df802360b1e008d8127802360a26008d813480236104a008d82618023603b2008d80d180236034a05788039c132400e704f90039c189c00e705a90039c179c00e705fd02f94009e083e0027801e8009e001a002782f08009e000a002780048009e096a002782598009e0836002780008009e0b7a002781f48009e0c1a002781f38009e0c0a002782fc8009e0bde0027827e8009e0b460027809c8009e08860027817f8009e083a0027817a8009e0af6002780168009e099e002783138009e0bce002782f98009e0bfa002782d48009e0c12002782d58009e0aa6002781f68009e0c3a002780448009e004e00738029801ce08a20073802a801ce0be200738303801ce00e6008d817980236104a008d802e802361072008d83fa802360fce008d8052802360c56008d82ff802360b3e008d80a6802360036008d80848158a00e7041f0039c00f400e7000d0039c178400e702ff0039c001400e700090039c12cc00e704b50039c00b400e704cf0039c189c00e705e70039c17cc00e7041b0039c000400e705bd0039c0fa400e7060d0039c0f9c00e704430039c13f400e705a30039c181400e705f90039c0bd400e7057b0039c107400e705fd0039c16a400e706090039c16ac00e705530039c0fb400e7061d0039c022400e700270039c015400e706070039c014c00e705f10039c115c00e704590039c114400e700570039c0b8400e706390039c04e400e702e90039c023400e700730050c20a4014300930050c0254014301530050c0284015b00ad0057c00e400fd00ad8006802b60bc200ad8313802b60bce00ad82f9802b60c0a00ad82fc802b60bde00ad8314802b60bc600ad842b802b6100a00ad8400802b60aee00ad82ff802b60c5600ad8322802b60b2e00ad80d28169a0143041f0050c0034014305e10050c133c014306270050c1814014305f90050c17c4014308830050c00040143041b0050c179c014305f30050c17f4014305a90050c1824014305ab0050c154c014305ef0050c18a4014305e30050c12d4014302e50050c026c014308130050c223c014308910050c17d4014306210050c17fc0143020b0050c0abc0435009b820d8026e083e009b82bb8026e0c8a009b83598026e0b4e009b80608026e080e009b80c68026e01ba009b801d8026e03c6009b817d8026e05f2009b807c8026e093a009b824f8026e04d205be804ac0c4c012b041d004ac154c012b03ed004ac1874012b0639004ac02b4012b0081004ac06140055009380068024e0bc2009383138024e0bce009382f98024e0c0a009382fc8024e0bde009383148024e0bc6009381688024e0a920093800d8024e0c8a009383158024e0aee009382cb8024e112205fe8039c220c00e700010039c110c00e704fd0039c168c00e704b30039c0bd400e7057b0039c107400e7041b0039c179c00e705f30039c17f400e705a90039c182400e705ab0039c154c00e703ed0039c187400e700890039c04e400e7041f0039c028400e707a70039c053c00e708750039c222400e7063b0039c17a400e708930039c04a400e705770039c01cc012700650359402360886008d827e802360b46008d82598023605ea008d82bd80236083a008d81f6802360c3a008d8044802360272008d80bf802360296008d805680282011304cf0044c0bac011307d30044c1ffc011307c30044c17a40113063b0044c17c40113027f0044c1644011305430044c09cc052d) (ReplayFast.packedGroup 3 0xa18096802860bd200a180418028602f600a18093802860b7e00a1818680286115e0620804ec18a4013b05e3004ec107c013b000d004ec1784013b02db004ec143c013b0549004ec006c013b0645004ec18ac013b07eb004ec16fc013b00f9004ec20b4013b072b004ec043c0a0d004d812f8147a007b06df001ec1074007b05ad001ec0004007b02f5001ec15ec007b04b3001ec0bfc007b041b001ec00f4009b04870026c133c009b04850026c1ba4009b03ed0026c185c009b05ab0026c1824009b05a90026c17f4009b00670026c17cc009b00530026c17ac009b01e70026c128403c9003d8476800f60292003d806f800f6010a003d801f800f60166003d8026800f6002e003d83d9800f60886))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5a30059c0bd40167057b0059c0224016704cf0059c02d4016700a10059c1644016705430059c1474016700a30059c012c016702710059c17c4016707c502e140286030200a180a880286088600a1825980286083a00a181f6802860c3a00a1831c802860c4600a18401802860c6a00a1809c802860c7600a1805680286107e00a1846380286089a) (ReplayFast.packedGroup 1 0x59c110c016704b30059c1074016703ed0059c1874016706390059c188c016708030059c13f40167))))
def a18 : List (Nat × Nat) := [(19,0xd605e028013809003381680ac04d017808803a00c), (30,0x100072036c1ac0be05e02e016009c03381680ac050027813405e022010007402200c), (38,0x2000ff075836c19e0be), (57,0x34e169c1ca022), (68,0x3a097e8ba20f207583901a80cf06481c806202f), (70,0x6ef2e915fc1c80db06a033c1920a2050008804201d), (73,0x32504701e40d606a033c17c0a2050024812004f017808804001d008003c018004), (74,0x36285c02020f2075839019e07603901b80d005a02b014009e04d01800bc04001d), (77,0x1bbcb0014e08e03241700b0054829814009c04902400e406e02d01580a004f026811807802b014008804001d0080038018006), (78,0x37797481440a104902400fe050027813405e02200e804001e00c), (80,0x6ef2fd174425e10007f03c01d60e406d82f00ce050027813406002f), (81,0x2000f207883901a80cf06482c01520a2), (86,0xe826ef0b804001e00eb06d82f00e406e034014009a030), (87,0x8e01c80b405602781340960220100074018006), (89,0x1bbcbf45d109784001fc0eb072036c1a80bc058019c0a004f02680bc04001d)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ab003cc182400f305a9003cc17f400f305f3003cc01c400f30053003cc114400f30055003cc17ac00f30067003cc023c00f301e7003cc128403c9007182fe801c60be6007182f3801c605d20071803e801c6118200718179801c6100e00718400801c60c4600718300801c60d9e00718151801c60376020e8034c1ec400d308ed0034c05f400d301490034c037c00d300850034c01e400d3003f0034c005c00d307b30034c110c00d304af0034c1b7c00d3041d0034c16b400d3061b0034c18dc00d300010034c0bd400d3057b0034c13f400d305a30034c04e400d3041b0034c133c00d300690038c0c4c00e308250038c20a400e307a50038c024400e302e10038c015c00e300530038c114400e304590038c015400e304570038c02bc00e300dd0038c025400e302fb0038c16ac00e306090038c16a400e305fd0038c180400e305f30038c179c00e30071005ec17ac017b061d005ec02f4018300c10065c0324019708230065c206c019700c50065c1704019705af0065c040c0197041b0065c107c019708bd02e240326027e063c8062c133c018b03090062c1644018b05430062c09cc018b027f014b40306062600c183d98030605ea00c182bd80306095e00c1825680306083a00c1831180306010600c182b4803060b8200c1836880306049600c1840e8030604d200c1817c80952017b07a5005ec2094017b07dd005ec0a8c017b05c1005ec0844017b0105005ec06ec0d9d00918412802460962009182578024605d2009180008024608360091820e8024600fa0091846080246100e009184028024610020091803f802460c3a009181f6802460aa6009182d5802460c12009182d4802460bfa00918300802460b66009182f9802460bce00918367802460a8a00918466802460376009180e3802460ab6009180d2815e200ff0313003fc110c00ff0639003fc188c00ff07d9003fc1f8c00ff063b003fc020400ff011b02e1401a6099e006983d8801a611da006980a4801a601be00698042801a600f20069801f801a6002e006983d9801a6083600698000801a6095a0069830a801a607d200698306801a607ce00698258801a6095e0069827e801a60b460069809c801a608860069820e801a6083e0069801e801a605c20069802b801a600a600698228801a608b20069802a801a6015e0069806e801a605f600698034801fe1066007f803f802460c3a009181f6802460aa6009182d5802460c12009182d4802460bfa009182f9802460bce009182f5802460c4e00918444802460bc2009182d780246012200bd8469802f6100600bd84028009a00ff0833003fc1e7c00ff04cf003fc181400ff05f9003fc12bc00ff04fd003fc168c00ff0443003fc01c400ff006f003fc17cc00ff0543003fc21d400ff0873003fc181c00ff05ed003fc234c00ff0311003fc0a8c058100698042801a6007e00698174801a600020069820d801a6083a0069820f801a601760069830e801a607da006982a9801a60b5600698304801a60b5200698300801a600ce006983d3801a605e6006983fa801a600fe006982d9801a6112200698034802f60aee06b2805dc133c01770149005dc12bc01770639005dc02e40177063b005dc02040177083b005dc1ed40177083f005dc170c01770621005dc188c0177029d005dc0aac0177052b0163402e6061206e08037c18e400df063b0037c020400df07b50037c20fc00df06210037c14840c45006782fe8019e0c02006782f98019e110605ea801ec1ec4007b08ed001ec0214007b003f001ec005c007b07b3001ec106c007b0001001ec12b4007b0615001ec0fa4007b060d001ec0f9c007b04b1001ec12bc007b04fd001ec168c007b0139001ec1104007b0443001ec0ba4007b06df001ec1074007b08ff001ec01f4007b08c1001ec0b94007b02f3001ec215c007b0807001ec2014007b0577001ec1ab4007b0027001ec234c007b0623001ec01bc007b0639001ec101c007b061d001ec00ec007b02f9001ec03e4007b05c1001ec152c0b15002782578009e04c6002782958009e0582002782948009e054606028004c0014001304fd0004c168c001304430004c0bfc001300010004c106c0013041d0004c107c001302f50004c16f4001303e90004c1834001303e70004c1814001305f90004c17bc001300090013c12cc004f04b50013c009c007b02db001ec20ac007b0843001ec20d4007b003d0033c0bdc00cf04270033c039c00cf06dd0033c03a400cf00e50033c032c00cf06cd0033c003400cf002d0033c15ec00cf05e10033c133c00cf004d0033c189c00cf05e70033c17cc00cf05fd0033c16a400cf06090033c16ac00cf05530033c167c00cf03ed0033c16fc00cf08030033c187400cf054b0033c1fac00cf063b0033c18ac00cf05430033c147400cf06d70033c22e400cf049f0033c139c00cf05ff0033c09ac00cf04c302b3400f6004e003d8421800f60f46003d816d800f6000a003d8004800f60836003d8000800f60b7a003d81f4800f6083e003d801e8019e09aa0067826d8019e09fe0067827c8019e00e6006782a98019e0b52006782f08019e07da006782fe8019e001a006781f78019e0be600678033802e605c200b98029802e603ca05ea801ec009c007b0835001ec210c007b07a3001ec20ac007b02db001ec0014007b0009001ec12d4007b04b3001ec106c007b0001001ec16f4007b03e9001ec1834007b03e7001ec1814007b05f9001ec17bc007b04fd001ec168c007b0139001ec110c007b02ff001ec1074007b041f001ec0bd4007b057b001ec00f40173000d005cc00b4017305e1005cc133c01730627005cc179c017305f3005cc17f4017305a9005cc1824017305ab005cc154c017303ed005cc187401730639005cc02240173004d005cc188c01730803005cc0274017300b3005cc230401730053005cc114401730457005cc17c4017300a3005cc18ec017300ad005cc20fc01730187005cc05dc01730083005cc0424017305bf005cc1fac0c55) (ReplayFast.packedGroup 4 0xbc110c002f04af000bc1b7c002f041d000bc16b4002f061b000bc18dc002f0001000bc0bd4002f057b000bc13f4002f05a3000bc04e4002f041b000bc1ec4002f07b3000bc005c007708ed001dc00fc00770085001dc037c00770149001dc05f400770079001dc133c00770069001dc20ac007707a3001dc210c00770835001dc00ec00a700570029c014c00ab0451002ac116400ab0055005ec115c017b00af005ec0374017b02fb005ec02ec017b061d005ec0fb4017b0553005ec16ac017b0609005ec16a4017b05fd005ec1804017b05f3005ec17ac017b00a3005ec01f4017b0091005ec0324017b063d005ec20ec017b083f005ec1894017b024d005ec0a84017b02750154402460c460091804180246021208d4803ec12bc00fb0311003ec14ac00fb02a30160400ee106a003b8415800ee0f62003b8476800ee010a003b801f800ee002e003b83d9800ee0836003b8000800ee095a003b830a800ee07d2003b8306800ee07ce003b8257800ee05d2003b820e800ee11fe003b803e800ee1182003b842b800ee100e003b8402800ee1002003b82bb800ee004e003b8355800ee0c46003b831c800ee0c3a003b846a800ee01f2003b801d80246080e06f8803cc1b7c00f3041d003cc16b400f30001003cc0bd400f3057b003cc12bc00f30443003cc0bfc00f3041b003cc134c00f306e9003cc13dc00f30487003cc121400f3048b003cc0fb400f30639003cc154c00f3))
def a19 : List (Nat × Nat) := [(4,0x6b02f013809003381680ac04d017808803a00c), (11,0x3901ae0bc04e019c0b4056028013c09a02f011007402200c), (19,0x19282000ff072035c19e0be05101f8074036), (30,0x2000e406b828814009c03381680ac050027813405e026011007402200c), (51,0x32402e406c028), (55,0xe8217008003c81e00eb06f033c17c07203701a00a0030), (56,0x3b5992025c0d705902980dc030017809804400e), (60,0x5c025c0ea072035c0dc06702d01580a004d01800bc04400e), (62,0x10007f83901bc0d706782f816e0a2), (63,0x7410b804041e407e037019c0a0030), (72,0x1dace0417e07f0350142076037017c0b405602a013c05e022), (92,0x1dac22210007903c41c80d406782c0144050026812803a00c), (93,0x1d0422210007583901bc0d706a033c16007203701a00a004d02500c003a00c), (98,0x1e40f107583901a80cf06482c015a0a9), (100,0x1da8e7e17007903c010007203701a00a0030)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3810f8000e09620003817f8000e05d2000380378000e0b22000382a18000e10ea000384398000e0be2000382bf8000e0bd2000382e38000e1126000382e48000e0aee0003832b8000e0d5e000383228000e0b96000382e68000e0ba2000383308000e00a6000380188000e01ba000380618000e015e0003800180156059205348018c106c006304430018c1ac4006301810018c200c006304fd0018c168c006301390018c11040063041f0018c02dc006304550018c033c006306b30018c05dc006301750018c0b34006300650018c19dc006307bb0018c0c340063003100b14014e016a0053827e8014e0b460053817f8014e01aa005383538014e0cce005380b9802a2009f06390027c1e9c009f02ef0027c220c009f087f0027c012c009f05f10027c170c009f08b30027c18ec009f01210040400fe04c6007c801dc20340077086f001dc192c0077058d02df4006e095e001b80008006e0962001b827e8006e0b46001b820f8006e001a001b82f08006e0836001b82568006e0c2a001b81f48006e0c1a001b81f38006e0c0a001b82fc8006e0bde001b800d800ee0c56003b82a2800ee0c52003b82f1800ee0a92003b8322800ee05a2003b8313800ee0bce003b82f9800ee0076003f80178013a0077040f001dc102c007704b1001dc0764007701d7001dc06ec007701b9001dc06d400770607001dc15e40077064b001dc201c0077080f001dc071c00770097001dc17fc00770099001dc22440aed) (ReplayFast.packedGroup 0 0xe0f3e000380718000e010e0003831c8000e0bc6))
def a20 : List (Nat × Nat) := [(1,0x3a09928bf45d12d415fc2e012f08003f81e40eb07203781ae0d406783301920be05e02dc1620a2050027012007f03901b80d006702d01580a8050027813407c030017809804402000e804001c00c), (13,0x1ae0a205002400ce05a02b013c09a030017809804402000e804001e00c), (29,0x1bbcb5057f08003901ae0d4067828004201d), (31,0x8003fc1c80d706782f816e0a2), (39,0x7412fd17442e014008003f81e40e406a033c1920be05e02dc1600a205001c80dc05001f00c004001d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s21 := by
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
  exact h21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1168 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1168 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1168 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1168 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1168 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1168 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1168 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1168 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1168 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1168 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1168 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1168 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1168 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1168 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1168 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1168 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1168 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1168 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1168 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1168 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1168 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1168 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1168 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1168 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1168 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1168 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1168 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1168 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1168 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1168 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1168 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1168 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1168 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1168 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1168 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1168 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1168 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1168 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1168 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1168 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1168 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1168 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1168 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1168 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1168 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1168 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1168 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1168 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1168 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1168 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1168 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1168 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1168 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1168 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1168 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1168 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1168 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1168 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1168 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1168 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1168 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1168 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1168 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1168 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1168 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1168 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1168 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1168 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1168 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1168 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1168 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1168 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 40, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1168 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4648) : outRef i%2≠0 → outRef i/2<1168 ∧ newAt (outRef i/2)=i := by
  by_cases he0_36 : i<2304
  · by_cases he0_18 : i<1152
    · by_cases he0_9 : i<576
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
            · by_cases he7_8 : i<512
              · have h := routePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
      · by_cases he9_13 : i<832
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
        · by_cases he13_15 : i<960
          · by_cases he13_14 : i<896
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := routePg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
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
    · by_cases he18_27 : i<1728
      · by_cases he18_22 : i<1408
        · by_cases he18_20 : i<1280
          · by_cases he18_19 : i<1216
            · have h := routePg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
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
            · by_cases he25_26 : i<1664
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
      · by_cases he27_31 : i<1984
        · by_cases he27_29 : i<1856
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
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
  · by_cases he36_54 : i<3456
    · by_cases he36_45 : i<2880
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
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
      · by_cases he45_49 : i<3136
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
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
    · by_cases he54_63 : i<4032
      · by_cases he54_58 : i<3712
        · by_cases he54_56 : i<3584
          · by_cases he54_55 : i<3520
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
          · by_cases he56_57 : i<3648
            · have h := routePg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · have h := routePg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
        · by_cases he58_60 : i<3840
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
        · by_cases he68_70 : i<4480
          · by_cases he68_69 : i<4416
            · have h := routePg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · have h := routePg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
          · by_cases he70_71 : i<4544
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4648 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4648 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4648 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4648 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4648 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4648 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4648 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4648 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4648 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4648 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4648 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4648 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4648 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4648 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4648 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4648 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4648 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4648 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 16, newAt (1152+i.val)<4648 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1168) : newAt i<4648 → wantedMask (newAt i)=get4 s21 i := by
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
  · by_cases he9_14 : i<896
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
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
