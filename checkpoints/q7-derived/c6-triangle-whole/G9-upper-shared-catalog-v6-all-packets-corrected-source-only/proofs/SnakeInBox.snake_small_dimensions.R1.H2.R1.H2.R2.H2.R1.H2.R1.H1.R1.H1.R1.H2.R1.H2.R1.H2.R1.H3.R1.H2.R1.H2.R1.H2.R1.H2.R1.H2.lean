import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x9a801d09c427009b04de13604d005e417605dc22104c81c508a01c408284dd06dc12c04b41b6049c1aa06a021504981a9137019506504d608044db135c4cf06d004006d403f06cc03e06c801b063c01a0634019063018403fc10004104ce00f403b012c04a00d402e00b402c003800d else 0x10dc43510d846a0f8c3e5112044710b03da10a445a10ac44b117c3d010942070818205107441c106c3c40f583e80fb03bf0f843ad0eb839b0e503770dd44e713944e413542c3138c4da135022a0bc04e2086821b0b88152054c4e613844d9134c27213804d2014426d0104282137c4d1) else (if page < 3 then 0xbd42ed0b982e30b202be0ae02b60a902910a1828109d023208ac222087020d07f41bc06c019805ec15d04c011d0460052010803011cc470132446212dc4c5115045513103ea128049312d04921258398122c48a1214406097425e097c2620994260098c2640fdc45e0fcc4690fd445b else (if page < 4 then 0x4a403c00e003700d801713d84f513c83010b382cc0b2c2ca0ab82ac0a642980a5c2960a4c2920a242880a1c27909e027709d4224088c212084421006fc1be06881a1067c19e066c13e04f413b04e813904d013303d00f303c80f103b00e903982d00a701a305000f70c5030e0c1c2ff else 0x12d448c107c446107844511103b00ebc3970f603960da83e90f6c3680f5439e0e7439c0e6837d0df037b0de03760dd03670d943790d9836408102fa0be42f806e41bb0a141ba0a102ee065c19606202de061c2db04b812f0aec28304702b509cc2b40ab426e0aac2aa013c12b013802f))) else (if page < 7 then (if page < 6 then 0x9ec21306940fd13a000b00c827a0a78484121c24e03783eb0c5836b03e04670f7822512501a604881ac0b904f304fc0df0dc83ee0ffc28a12983fe0ff440c129c4bb0cf83410d543330d083d2001c334100c40004842b010483950e3c21d0a743880dc0456122042113084c012343d1 else 0xe1c41800203a912083b60e4439f0e9837300083a10e08383118c4790f343cf0e3041311904ac105047c12e02420ee841a092c3a50e8c41903943f111084590f5036f0dc411e0bdc2da0b6430c04c412404943080a2c4f108984f008244ef06901c113b81c013b04e90c102d30a9829f) else (if page < 8 then 0x12e42290504144115c2330bec4330f884110f982bc125c4b1127849812c83a012644b3119849a0aa02a108b022d05241510d443530f0c1280d382170d784020f902b7088021f0af422f08c0000008c21e0f7440a0f7c38111b038912243b700c439310c83a412e847b0f383e00e14384 else (if page < 9 then 0x3800fe09d83b50c804ed13ac1200a3027c0850142050c0fc0a803220cf43240c983290cb019c0c5418312f82b906bc2b10fc04650d142d80444219108030006384ea047c247089c00400a000600140030a942e90b082e70da401c06401d00eac00911bc46003b81500d24181120c2af else 0x4d810105982c70b1415502002ba01f82b20a8c159055815e0acc07d0b5016505a0163059012a01d407201cc2d70d3c16205281720d3008f0f5c33a057015b0eb03d911ac40505b440111f82c400a4231044041611483c105d420f05d0246083844e105c1a007083a20db03440560475)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0xea024108fc37e07504310c744b6126c44c08f424000583c008ec44d11700890c70244060802200cc0be11e83fb0ec838e11c43b80cb834b11602000db436e0fb426b0c2c4860ef847411b42660d5c04902e83580ba035c0d1c1c80c3c31307442c60cf032f07e41c60cec4230cc0157 else 0x8e41bd08f823c08e80b60bac31a0f4c2430bf83bc0114410113c1030ce01480924248046420301b40f60cb43560f9c44a12903b90d0c3590d6c32b09144400a6c3461038461103432511e03b10fe016b0fd03f60bd843f07fc24c07f820802ac0810ea8109062808d022c3540624363) else (if page < 13 then 0x7f042806141fb094427f0b701ae130c43913284ae002825c0c603190c84058028c10f018c04d0ca83dc0e4006b0e6406c0e0031f04d425a01dc07601e042601a033604dc13807a00e105b0441080811305a84500b4815a0b24453011017e05fc0da0bcc2d60b8024d051420c082c19d else (if page < 14 then 0x10d043d10f83c50a3c29006181fa0ba8115130448011fc4cc131c4cb12c02fc02b00a203302fd032c0d009a428d0284020077826809f801509f41ab0098025009c1ca072c1c7070c1c907842c00b04046010c04812a443010f04bd12044c8128c4cd109c1df0c14306094c2f209482ec else 0x11f43b4004800f00500130c6c0b412f00670cc438b11a005912882d102bc42a0cd426f127c02b10e84a812fc2560060302033411a0f081e000440740f2448f0f2c490007843812703ca127449112943cc069c49510b84ad10ec4c612a84af0b7c2ef0c242e506b44a110bc09407483c6))) else (if page < 17 then (if page < 16 then 0x2f4061099c1d91174114102044308583c7014025004180b104f0064017c04711dc01f021006a023842d0730409038806f01e40ce0a542f40a9c1610cdc3230ca00dd0370062021c0880290311078814b02a003a062c06006c40b8042c03902182a20248034029c3920ce43120d2829a else 0x64c362093c1d5019814c04300b5014c09f03600d401fc05e01940d202dc0aa0518123025407a09541600fbc09a0fc806e075c102027045108601dc035431006e03fa0d7434d0b3c097034437f00904760aa441501683860ecc31e0e9c3400428105020c26110883bd101016701ec3fc) else (if page < 18 then 0x57c0ea078c1db07740b2102c08c053c14e02601e70244093073c28011240cf095c2540cfc107026c0a90358082046c1e4036c33207941e602b809601a40b301c446e12ac24a02f030d0f2025b09602bf0b3425906441d806481ce0e2837a06680a60c5c3600d7c36112383bb02c030a else (if page < 19 then 0x3e40850c0c0d9024016e03ac1690b5447208d014d051c09d08dc23808d805d03bc0e802e402a017004c04203f901f0057015842402ec38d01c04f404381d604341d30bc408a03b40f507680fa03ec0e7015005502641f507c81ed07d01ef07b81eb07b01f007c41f3035c00c00400a0 else 0x13e017005c4021030c0e305f00c003c011207a417d0d480c2031c0c503200ad03900c40b7428e03040bf029417a0d6816f13dc1540c9c09e05e040f08d440705cc19906001f603241ea0b8411704580ca0d201f807dc2940318350073405b08b80d3)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := 1
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004000 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001) else (if page < 3 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else (if page < 4 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001))) else (if page < 7 then (if page < 6 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001) else (if page < 8 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else (if page < 9 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001) else (if page < 13 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else (if page < 14 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001))) else (if page < 17 then (if page < 16 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001) else (if page < 18 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else (if page < 19 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x10004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x34812408e0459e049023801f3813c092047ae04f024811f28134092045a084be8211fa0844704102041010e08104072021c102080f40438204101e80e7e810407a01dfa04101e80b7e810407a03b8203d01d80b6080f40760359d84bfd80ec06602bec06602b00dfa03b019806fd01d80cc057e408203900cf902080e405304072035014f902080e406f0407203700cc101c80dc05337097f701b80cc04fc80dc06602799846fb01b80d40672f094cbc23f2f088ed01e80b4057ac05e02b005eb01d80bc057d80bc05600bd602f01680aef01680ac017d80bc05a02bce02f013801f380dc05e027dc05e027003e701780a404f780a404e007dc05e029013ea02d0148096080840320118202100e80460808403e0118f8446d80ec03600bf807403600b9a01d0088036d00e804401b3402200d005c9014804401324032011004d2019008802648044012007c8044012007,0xa820a540a2609f809ca099c09860970095a092b08fc08cd089e08700842081407e607b807a207740747071a06ed06bf069106630635060705d905c30595056805520525050f04f904e304b504870459042c03fe03d103a403760348031b02ed02c0029302660238020a01dc01c60198016c013e011100e300b50087005a002c0000) else (0x7e830417a0adc105e82d415b820bd05d82b7fc1f60bf05dfd82ec15609bfb05e82ec137f60bd05d82cefc17a0bb059fc83041720a9c105c82a4133820b905a82a7e41820b905be082e416e0a9c105c82dc16bfe0f705f82dfdc16e0a704bdf82dc1660a7bb05b82cc067760b505980cedc16a0b3019f282d415a0a5e505682a414b6a0ad0548297841820a1048f08304142099e1060828413bc20c1050827f0414209f048dd827c13a09bd1048823c11b9a0ad04882373412208d045e482a4122089c9054822410f52091044821efe14fbf8506fe12fbf8447f81ec0ee05fbe84befa11fbe8447f81f40f603bfe07d03d81aef212ff207703380dff81e40ee037fa07903a8196f815c09e01fbe05b027807e9e149a784be9e11fa78446f813c096047a684be9a111da04d0258037681340960459e04d025802f5813c09a04ba484be92111,0xa2309f409c5099609670938090908da08ab087c084d081e07ef07c0079107620733070406d506a606770648061905ea05bb058c055d052e04ff04d004a104720443041403e503b603a0038a0374035e0330031a030402ee02c00292027c024e022001f201c401960180016a0154013e011000fa00e400b60088005a002c00160000)) else (if page < 3 then (0x1da06de9034f3819f940cbbe05fdd02eec81675c0af9e04fcd026e5812f240938e047bd01edd80eee40736e037b501ad880c6ac05752029a7013d080867c03f3601b9700bc880463401b1600b89004fe83ec1ea0bdff07e83ec177fe0fd07d83affc1f20f705bff83e41ee0d7ff07c83dc1cffa0f507282d7f41f20f505afe83e41ea0e5fd06e833413bfa0e106e8337e41c20d9064fc83841b20d7e106c835c193d60cf066832f641920c7044f3833c1920c7d7067832418fca0cd0648316000c105f02f01700b00506082c4142041c105c8284083820bd05081070417a0b9020c041820bf020e082fc142041c105f82e4083820bf05e8107fc1820bf04fff830417e0b7c105f82dc13ffe0c105f82ef0417e0bb04fe082fc1760b7,0x8dd08c808b3089e08890874085f084a08350820080b07f607e107cc07b707a2078d07780763074e07390724070f06fa06e506d006bb06a60691067c06670638060905da05ab057c054d051e04ef04c0049104620433040403d503a603770348031902ea029302640235020601d701a701780149011a00eb00bc008d005e002f0000) else (if page < 4 then (0xaa019ac03600b9600d005d600d005ec01a00b8e017003f16381f02377eb034eff03e00fc078fe07001f80c1f80e003e0183e01c00780307001cc0c1fc07e02af001800abfc0ce03f013bf019c07c0277c03380f004ece039813b8019c06002767015409dc00cc0300133300aa04cce0660138099fc0c803f0123f019007c0247003200c0048ce0640138091fc0ba03f00eb8017406001d7002d80c0036ce05b013806d740b601d00db80158060016560154059fc0a803f00a380150060014540154051740a801d00a2b015002c0147f02780fc01ee004f018003d3c05500f67027809c01ecc04f013003d5809e016007aa013c02800f7c02400f0010e004801800212005500867024009c010ac04800b00215009001400427812001e0087002140c19c0850275402140513c08500f48021402101040ff81ffec0f7ee077,0x9ec09d809b80997097709580937091f090708ef08c0089108620833081107ef07cd079e076f0740071e06ef06cd069e067c064d061e05ef05c0059105620533050404d504a604770455042603f703d503a603770348031902f702c80299026a023b020c01dd01bb018c015d012e00ff00dd00bb009900770055003f002a00150000) else (0xf706c835f641ae0c7bd05a8297d416a0b3b50598296f416a0b3b905a82ce8413a08d9d04d823764132089d9050826684132089b5042da8276d4133320859d04ce5823c1175608f045cd823c1171e08d045e3823c10f4e08f043cb823c10f8e089043cb822410f1e089043c682162410b160878b042c38217980cfd81cfb81cfa81cf5812c057ec0d602bf606b025ed03580af681ac097ec0da06bee067013e9033809f6819404bd40da065d2065012f50348196d812c0377c0b601bf605f02ddf02d812ef815c02fdc0be057be057023df02c815fa8156a8116e8156c8157d00e8037d00e806fa01b006e402e009,0x770074e072c070a06e806c606a406820660063e061c05fa05d805c305ae05990584056f054d052b050904e704c504a30481045f043d041b040603f103dc03c703b2039e038a037603620341032002ff02de02bd029c027b025a0239021801f701d601b50194017301520131011000ef00ce00ba00a60092007e005e003e001f0000)))) else (if page < 7 then (if page < 6 then (0x197c190048c460b601b5d305400a2bf02400215f8aab55010c08400355404502100155fc190048afe0ce02772032018bda0cc062e00102aa00bc03e00f8003841bc0d80680277601a00cc0648318110084afe085d0058028010a010fc07d83a81ba0babe05e02ec1640aa04d57f05d00eba41ca0c9c440a80145a600e006348194053d08e2e0e5035019b771ac67810201eaa804f017803fdc1900c704357f070828413ffe0df04fd7f0660133841be0cfe106f827f7c19e09f8003841bc0cd0648283fc1be0cfff070837ed01380980426082d014209f0427083041680a10426082d01420910427082d014209f0425a82bf8270131550014006e105a02841220848003fc1820bb05c02d41600a08003fc1820bc05b82c01520a0b5057f00e0062bf8156000f7070835c1a00a0be05c02dc1640a604f0260113d00e505c02d41600a90445e01000790340154071c20ce06082c414204ee805c02c01520a40446b02d81300970435a82bf82d7d41ca0c5e90728297ac1cbce0e5df06b831f641ae097,0xc0d0be80bc30b9e0b790b610b2f0afd0ad80ab30a910a6f0a5a0a2809de09880970093408f808af088a08680843081e07fd07be07a607840752072306f106cf06aa06880666064405fa05d805b60587054b050f04d3049704650440040403a0033c030a02f202a8024501ef01a5015c011300d700b20090006e0059004400220000) else (0xb805802a414c0a40447402e01600a905302922c05601b006002e006ec06803341940c40467603701a00cd0650313b81bc0d0067831811dd00d00648318188088ee06f034019e0c6045f602f01600ad05502331814c096047022010f0801400600200090036802c01400910470233401400910470230111a00b004882381180888003e41e80e806c02e2000ff07b03b81bc0bede05f028013e09a04b7b02f81700b7053025ba01700b005482981110007083781b00d00504001f20f607a03a01710007083781b80d80684001c20de06e03401410007f83e81ec0de05f4001fa0fa07a03b01b90005f02e016009d02070028413c09c04c0243d01d80e807283101490005f02f01700b00207602f01600ad0520232f01600ad0550290119d80bc05802b41540a4e0047818003c010c105f82d016609fff06082fc1680b3f807b83981ac0b6e006c8358190098c80540260112086e606b032018e086a2815006801c00c74303974238183a81c806a03274238183981c806603276b07f01fad302700396a0afe09800c5a604c0063b583f00f997c19804cd3865fc460ba01d65e311dfb05a00d31117eefd1744150028ba60ac0165fa2e9dfa2e882b0059740b53698affdac1f0078dde0e00306b106b01580a9a7419c04e,0xeac0e630e1a0dd00d870d3e0cf50cac0c630c1a0bd10b870b3e0af50aac0a620a1809cf0986093d08f308a9085f081507cb0781073706ee06a5065b061205c905800544050804cc04900454041803dc039f0387033b02ef02ca02a50273024e0229020401ec01c701af018a01720140011b010300d100b900a1007c005700250000)) else (if page < 8 then (0x2000ff07e83d81dc0eb06f5f010007d03d01d00b804101dd7f04f007b11027803d69816bcc081ac40e7d80ea06b83301960bc05802b6000e106b034014009b8003ec1c20d60680283ec1ac09bd602df5835819e0cbfd07083741adc20dd06b0337741ac0cbfb06e835b5819e0cb045ef8358197fe0fd07d835bf01f60ea06b82ebec1ac0cbd3a0ce03f817c0a9ac40fe05f02a013ef808003e81b00aa03cbe02000fa06c02f816c0796a0120041010807f58817c0a804f00fc001f20e106f03401680a00424001fa0e106f03401680a00424001fa0e106f0334140091b605401040720198003841bc0d006482d0140084bc02000f20760340160082037f907083781a00c105a0212000c105d82dc16a0b00504001fe0ee06f02f816e09bbc02000f207603a01a00b17804001e40ec07402c00e2f008003c81d80d005801c5f010007d03d01d00d805cbe02000fa07a03601700797c04001f40f407403600f25006801c00c00520260124a00700300148098048008bc02000f20740340160071ee0d705f028013e09aff07083701a00c10507f83f41820bb055026b401600a0048822c111fe0fd07b03781820bbc105a82b41520a60447703781a00cf065031bb81bc0d0067832811d1a02d00e803801b0057403601a00c90630223e81dc0ec0758328155d80b005682a814808c8003fc1f40f6077037a000ff07d03b81bc0bebe05c02dc1640a604b7d02f81780bb059026b401600a00488238111a00b00500244118088,0x111e10c71063103e101910010fed0fd50f720f280ede0ebc0ea70e780e490e1a0df80dd60da70d850d560d1a0cf80cb90c7a0c300bd90b9a0b5b0af70a930a3c0a00099c093808e2088b083407dd0786072f06d80681062a05d3057c052504dc0493044a040103b8036f032602dd0293024a020101b8016e012400db009200490000) else (if page < 9 then (0x19c090017803f1102400219c0c803f817c0910007f839019e0be0477082f81760b404f8238109748b53740b4f5fc13809800e00634e0330099a70190048cbc0b601b5d22d3827803d6a413c01eaaa0900086b0067013bb81bc0d0067832411c084ee06f033c1920910427703781a00cf06682381093e09104782133c12208f04267827c11e084afe09104502240680288a0430212d01580a80528093a81cc0e4fe06b81f80b5c208503480a71101570417e0b4058827e000fe07e83b01ca0dc06803341780bacf06082f816809f04274238181a80cc064b5009c04c0104042011d620e106c81fc0ee05401be6031414b0007f838416809104201f00f188caa80ba05b00bc056027c4457fc4403400e00632f0384142040cbc0ba01d6a02d013009600a00367027811c05001800500262e00a003424014006a803400e0060014006e406a03301900b405602a5801fe0850347f838410a06802fe082140d1fe0ee070830417c09f042e2207402e01600a4017809c00f888aa80e806082c013208401b80bc04fa209102f815006002ffb07603841ac0d00668232e80d602f015801a000ff07b03b81bc0bb8003fc1dc0de06b830416ffe0bf04800e806c0109981c80be054027807e000e1068032416809f0424a00d003801b80c005e02901266032018b6a016a055,0xf350f060ee10ea50e5b0e050ded0dd50d960d710d4c0d270cf50cd00cab0c860c300be70b910b620b330b040ab80a960a5a0a380a0909da09c20986090808bf0880083407db07b9075506fc06e406b20680065b061305be059b0578053004db04ab046f044d03f70391031102c80272023601ec0195014c010200ab004700250000) else (0x4b816a0a104f024008202f00f7f033813c02f01000780238881fe0c004080e4060020fe07003380bfc00ce03f817f800be04f00feb12d404780bc05401d808003e00eddc0d702d6b12aa04780bc05401b808003e00eddc05a02b6ee03f817c09fbb80fe05f00feee02f813c03f6982800c004001f40600290106ee06b015ad304bc18008002f00c004001f0077020700182800c004000e0060020a0030010003c01800828008002080f007003001050018003c01c00c00413a03d00f007603200d4780bc02000f806801d1e010007c0340160074780bc02000f805801dac40d40660324001c20de06803341680a00424001f40f406c02e01040780380180082bf8270130041010807eb013c09c04c00b0043dc0d0067830413e084ddc62208f02d40bc01f0077403401920c405082678419e0b40488213f81c005f00fff03380be01fcc04e024011e08de505682a414c0998003fc1dc0de06b03041770007e83041760b805b82c0141a7029e0d106082d013c08402f010004100076030417c0b505802b41540a0d3a62207f838419c0c0d3a0ce04f01fc0bf55023c0ee06f033c13c084010006402200e0068027f01740ac02080f6aa03fc1c20cf06002d013e0980428080023fe0e106002d41430007e83941c00cc05af0827c12388819c0c101d00d8043820bf04f80e806d8880680218002d41600a002065e06000d7e41720b5f806c83581900a1d6054015805188815802cd0058028013e091046622042e7830416e0b404f8213f81f807c02f807e000ff072034019e0be,0x11cb1167111110b81089105a102b0fb80f930f200efb0ec90e970e650dff0dda0d670d420cf80cae0c570c0d0bc30b790b2f0ae50ab30a4f09d20986093d08f4089b0852081607e707b8077c074006e906850605059405480509046204260399035d031302f102a502690244020701e201c001840155013000e700cf0086004a0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x1ca0d006703341780b00568232000ff07083401600a00420102000dd06c82f81600a00420102000ff07702f814009f04d021e5e076034019c09e04901b80bff01d80dd06b83301600ad0556803241820b4058024411c0848003fc1f80ee07383781afd20e706f03741a00cf0664001fe0f907702f816e0b58002f81600ad05002100810007c82f81600a004201025006802080dc052011003e8030417c0b4058027c1230005f02c01520a00420102000ff07c83a01ca0b705ac001fe0ee06f03041760b7d625a608f017804001f0076683241600a00488238109f20e105f02c01520a002053c0e803c01c00d406402488816007002000c80580112f02500a803400e006002f2f03001620ad017803bfc1fa0f9077037817dfe0ee073038418209fff070834018209f04774030416a0ad0548223fc1fa0f407083581790007f83901a00cf0477f82dc16809f0488213fc19e0b404f8213f81800bf05d02da6403a01b00d006750098048022410d90098048022410dfe0e1050827e880640240116d483f80fdc80cc062f283301820b505802b4121fe0e407083381800beff07203841820bbff07d03b81d20e60708340182041ff07703901c20cf06403001680ad0425a8088024010804d02480c005e02000c004401b9781800a804800c005e00eff07703901c20cf06482b4109fe0e106782140d1fe0ee07383841bc0cf06082d0109c20cd06082d013e0848003401980b4050027c10806d03000b7778300108081dde16007f83001035fc12205f01800bf2f03fc1c00c104f02440bf9781fe0cf0608244109fe0bb05a027c122084a003fc1c20c005a80c35885f01f80d7040017c08202daa80e10678304122084e506082d41600a90536782d013e0910426b107f017c0a801f,0x143513d2136e130a12a6124211df117c112510cf107810210fca0f730f1d0ec60e6f0e180dbf0d690d130cbc0c650c0e0bc20b790b300ae70a9e0a550a0b09c20986094a090d08d1089508660836081107ef07990750071406a40627058d053404d10495042503dc035e032c02ed02ae0255020901c00176011000c4007b003f0000) else (0x8003401680ad05482801220840206802a4140091047021008002cff05802b41400840207f82c01520a00420102000ff07082c01400910420102aa02000d806802f013c06002f0075002440f2069d005682a41400910470212000f807083581a00c80500262000fe05a82c013c040ed662306082e416a07f03bff838419e0cc06082f81760b505802781211002480a40400110064001c20d806b034014188c1800b5c445a80880240092034018008003e011c440cf06683041680910425a82bf044016a09002480c004001fcbc10007082d4160040cbc0e106082f81600ad0204d80ec03701a809802d9c0b5059813806755022004d02480c00400110074001c20cd06483041680b00500244108010c460ff070833c1820bf0478213fc1c20cf06082c015a0aa0427f83ec1c20d0067830414009c8003f81f20e8072838416c0b58003fc1f80d906b834019fdc0e106b833c1980c9047f083401820b4059827c109c20de06803241820b40427083781a00cd06082d0109820bb05b82d413e08f0427e83e417c0b405802800810007f83901bc0be05a02cfb81a00cf05f027c10804ee1068030417c0b404f8213fc1ce0e106b033c1410007f83901bc0c105bff83f41c20d00678283901bc0d006782381090007f83f41c80de05f7083401820be04f823b841b00d0067830413f40060020006a0208003fc1c80b704fc001fe0e405d827fb51c0c0e5800b2c0019590102000cb1117441680349e04a02300c005e02a00747816c05e01d808003e00efd070834019a0c404669c2d404401c20de068030410804d01800bc0400119d04d814009f04701fc0be03c01d80e006e03201355408f040019c0c105a82c014005e027007c01d5fc23c0ff070832418209102f011c03e00e8003dc1c20de06802e416c0b40508212aa01e80d806b027813405e02a0137703b01d60de068033c19a084,0x1580150f14ac1463141a13b61343131412be125a121011b7112d10e3109910740ff40f9b0f280edc0e830e390dfd0d970d0c0ca60c430be00b7c0b250acf0a790a2309cd0977092108ca0874081e07d5078b074206f906af0666061d05e005a305660541052c0517050204ee04bc0467041003c70320027b01e1015400d600630000)) else (if page < 13 then (0x204063820b1054d98294066025da0318103c8107c81a4093e40d2065f2069014fe83b41cbda0e5056f783b7b41a35501fc0e0068832018209f048823810804f02080bc00d0106082d013e091020c001a00ce066830416a0a604f824411c08480034019c0c105a027c12208e0427f830416809f04702125e10007f838017c09f048020009e035008003ba11c5caa812e08003fc13e02f01580a404e00ecbc0c105a82a013e08f04200bc040011b5055408802d4060029010004401da701980ac0088037981bc0c705f028013e08f0427f83b819c0c906082d814009f04d72830416a0a904469c06402d815006802080bc0400110077f83e01ee0d705d02e41680a804d822b1102b012008a04200bc0400110074001fe0be05802b41520a604f826c114088de05f02f41680a004f82381090006803041680a004f024406202f00f7f833c18209104201065c10006082d41600a004f00c005e02900f003b0416209e01800bc04001e0074b81d80c105a02c015009e01800bc03c00eff07703b01bc0c105d82c015a0aa054d540a780c005e020008803b341920c105a02a4122084ff06082c01520a004f02440bc04f02680bc03d4f05802a414009e04881a80cc04d018007a9e0800328134092030afc090017803f1195fc2800c00560200072020ff07c83b81bc0be05a02cf1182cc06a033cbc0c004000c005e02a008e220a0833c16809f01800832f030016bc00c005d02d80c1c00ce02f807f800d40660320182000fd072837016b2f07002781200300100038019800b5010e5e060008777830413e08402080d0042011007e9c06782d01600a004882100dbda80e406a03301934e03201680b0050024410806d032e2305a8102aa03f819c04f01800bc04001fcbc04001ae2302000d6bf82a0068028,0x147e146914471418140413e213c113a0137f135d133b13261311125d12131188111710ce10360f9c0f1c0ea90e6a0e070d970d5b0cdb0c5e0beb0b600afd0a7f0a36099e093b08b0083307da078406ed0662061805e60580052a04f8049f0446042103e503b6037a033d02d902b70292021f01b9017a010700e2007c005700320000) else (if page < 14 then (0xc105882b744163de0b1b10548247681ac09bf40da04dc1052810404ba4063b40d3880bc023f20e9072c041f20c18083841830107f83e6020e98083be020d1f503acb806002f015003a5c030017809801d4e02f013c08c00ebf02000fe07a03b53809e04a023003a9c05e027812801d4c036017009a04a0226d03281365c02f015009801d10018008002200e00467027811e08a04300be9006802c012408c044d2067024d2022006802c0124060020008801f48194093a4092029a401a00b00490220022900680248118088008a401a00b00490230023681ac05bf40da02dda04d016e202f016ed03280b73813c09004780befc08003f81d80bd7e04001fc0f405ea601b009a04a022003220030010004401c00ca603300d805500677839c19fd20e7054c001dc0ec07403401610107f8386020ff060fe83b41d7fa0ed066c041fe0fdb105682a79816c0a704300be040fa0798103f81e6040fe04181036c081f408302069,0xb240b020aed0ad80ab60a950a740a450a310a1d09fd09db09b809950972095c09460930091b08de08a10864082707ea07ad07630742070506bb067206280607059605750554050a04c0047604550434041303f303d203960359031c02d20288024b0229020701bd019a017701550133011000ee00b20090006e004c003700150000) else (0x3fc1ec0ee07082fbfc1c20cf05f023a78120030013808003e01a008801f380bc04f01800bc0120078e0300178080022007978278120030010007c034011003e782d015a0a0048823810955025c04b01b80c005e00eff07d03d81dc0e1aa811f04800c005e020008803b401920c405802a41400910427c82dc1600a90530223fc1fa0f406f02f81780bba0044018008002080c003201100776839819bfe0e1067828011c060aa812e03380c005e02d0074001fc0f907a03981700b6054e230708284122084a401940b004d024811bf41c20de06c0336aa04b806002f0070034013da0e6056f7839019ffe0ef0727e03e0102041bc04f013808003e0078003fc1f20f405b82a40f14e03901780a804f026812401d40060020006e030010005ff41c20d70668280123d40ba055822805f9c09002f013c06002000b804400f4e03901780b4054027806c02e00ed106482474419a0c9d106782474419e0c98800c002200e0060023b419a0add106783374419a091e10688337841a20c9e1068833f841a2091c405e029f90748327a41920a9e9068f683ac15bde0e9ff077833fbc1a3f40da065fa06d035c081fc0fbe40d2067d2067014f6839419bd20e5054c4418003801800bc0540200074101880bf04162091,0xe8e0e520e160da60d500d080c970c410be80bac0b460ae30a9a0a4409d309b10968090f08ab086c082207e6078d076b0749072706f806b0065905f5059e0555051904a90438041603f403d203b0036603440322030002de02bc029a027802580236021401ff01dd01c801a601910170014f012d010c00eb00c900a7004300220000)))) else (if page < 17 then (if page < 16 then (0xcbc12e06082f01700b505500ec05e00eaa811002680c0052020008803bfc1f40f807703981c20d00608107841a00cf0600214100068017ff83f41dc0de05f02deaa04400da04901800bc05a02b008ff838419e0c105f0283fc1f40cf06082d0167bb82fc08003f8178076037e106e035c182091d380d106780b401b7e07f01cc083888ba255409703a01820b5058024006e03001780800232e02080ec05e02d00765e08003fc1dc0e004f82440c001e88013405e02d010004401da701900b6034010406002f014808002200ea601b00be05b0268033fc1fa0e406f02fb40160092046018008002200e0045a60a7838010004f010007c01d698220084026810405e020008803ba11ac4aa814e032015009e01f0077f83b81d80e80680304153f80cc03680b6000ff07703841a00c105f0282aa053029006c03401700b004d024803ed304bc180080018008002200e9782780fe04f00f003b58955029c05e02a013c09200efc06703300da04ecbe0fc06601b75885f80fe07d03c81780a95f8220090043813406002f0106783041680a90488213b81bc0cf0648238109a00cd06202c015a0a0048823c1099c02f00f803e4005e01f007da80880134060029010004401dac425e08003f815004001f0076b10a082000fe054010007c01d55029c06702780bc0560270076f833c180081f705b029c11e02faa812e01b80c005e02d00ff42381955025c0e403200c005e0290075300d805c026803c0172f03b01a00ce046013440092030014808002200e9781e80d806b02500aaaa053825c06b02780c005e00eaa816101800bc0400119001800bc05a0200088038017ac42fc11e04001fc0a802000f803b5885f810007f03b015009f8008001b80c005e029010003af013c06002f007003401755025c03b01800bc05200eea072834019a0c90630223fc1c20c905a0244109fc0e00600207b81c20cf05a027c109c20cf05a024410804e,0x16101590152a14ba1457140e139b1352130912b0127412351205115111071094103d0fb00f660f2a0ebb0e550de20d6f0d190cea0c860c060ba00b560af00ab40a820a2909c3097a093108c10892086307fd0797073106cb069c066006070587053d04f3049c045203ec03a0033d02ca0271020e01b90160010a00c1009200490000) else (0x18881a00c9058028012208e017809ffc19e0cd064821358997cb520e10678334100054020ff02d41600a004f010005f55019c05e02780c005e020008803b2f030016808003f817806002f00fd540bf80c005e020008cb81c20ce06082f81780b805a82c00fc04e01800bc01d7e07d03841820b405002780fe04f01d00c005e01e008003b1104b82580d0066030415809c04c82440d804d010803aaa05381980c802f013c01d55029c0e006703300c005e027803b8419c0c906082d413c08003f815009c03b010007c01d55023c11002f00c004001f008803b110440068030016808002200ed6212f04001fc0bc054027803aaa053825c05e02780c005e00ecbc55409702f81780b805b82d406002f014803aaa05fc0bc030017808003f8882800c004000b4040018c440ac0540240068030017808001dd08d6255407282000fe05402080c005e02000f803bf81c0081020da82bf044016a090042013406002f01065e070828413f9781fe0ef06002d0120039018008001dfe0bf05a027ed415502200b502480c00400110077f03f41f20e106802fc1680b002000beaa053013c090036017c0b604d018009c04001f008e5f2bf04401c20d1018008001df20f607083241820b5d6217e070836410007f02f81580a8037e1060821405fd08e2e14e07281ec0ee05e027803bb5988c1ae0b505082071103fc1800bf05a027807602bff070834418209ff9070833c1820b404272034019e09f04262308003b81a00cf04882100c1ac428209e04801c809e030017808001d4e02f016c09e04d0077f837819e0cd065021e0009a04901c00d406002d0148023fc1fa0f906f03701ac0bec4617e070834019e0c104f823810007f02a4001f00f707703941bc0d006783041720b40598286aa0440060029010007402200ee106082c012208e0444001fe0d006782f811d920c105a024411c084e505e02d41600ad04670837019e0b4050027c1095502820300178080023698aa80c004000dc06603001780800231103f81c80a804f010007c01d820b605a02cc083ca0b805802b41520a6e807283201700b505802a4121fa0c105f02e016a0b00507f83bc1800b404f02401080390180082aa017809e030017808003e00eff07b03b818209f,0x19a1192e18f2187f182917b6174316f71645158614d214791406135512e2127c121611b0111610bd10640ff10f4a0f1b0e9b0e690de90dba0d470cca0c230bbd0b740af40ac50a520a0609a00964091b08df087907f907af076606f606a00613056e050804bf0475042c03e3038d034102c1025d022101d80175011f00a2003c0000)) else (if page < 18 then (0x62201800bc05a02a0106002f01680a8021fe0c104f824405f9e0c104f824410802ffe04280beaa04bc1fe0e0060024406002d0074001fa0e106f834019a0c40505540a701ac0bc04f024807c01d5501800b4050821405e01faa80c0050821410002f00fe230a004b818008001800bc04000ec440e0067830414009d04882000c003801a80c2d41580a8048010407603001780a004000ee5062830416a0ac054024005e029010003b5882000fe07d03c81b00d005e02a00c005fc5c1f00e60348127f01f00f505a6ee2aa05380bc04f024803bf81f0081020ff03801a20c806082dc13e09103f8107fc1dc0e105a02cc14009f04257e088024010804d02480c005e020008e2208802b411a08b018008001d978aa812e07282f81780b805a82c010803001780a401dbb825e08003f817809e00ebf81c80bc054027808003e00eafe140060020006002000bf603a81780ba05802b414802fc440d0067830416804e008803f4019a0c906082b41400910427282f01740b505802b405fca0c105d02d415a02faa812e01b80c005e02d00762207403941820b5058027013009001b80c005e02000755407f83b81c20d006002d013c090040013c06e02f010004401d55025c03b01b80c005e00ea083fc1c20c0050827006e0110074001fe0fd07703041770007f83e81ec0cf8002f81740b605801032f155025c0ba05b00c005e00ee106082f81760b004202040ff0007083781b80c1048fc83601820be05c02a414c09f0420107f81f8081020df82020e006081800bd0106081f80c1c80c105f02f41700b70530294112084020e2207403801920c1033818005e027c440fe07403801bc0cc06082fc16009f04802380c0049017eb12e983941700b505801a805e027d625a909703941c20c105a82840d404101800bf9415a0a90530222e01600a9053028012208e043e7830416809104200b005155029c05e02780ac04e00ee406f035c1a00cf066822c109c80e106f03581a00cf0668310109dc0e706f033c1920c404270834019e0cd0648212000e10678334193fe0fa070834019a0c905f02f016a0b0050827012188825c0d006482c014009101800bc05a00eff070834019a0c905f02f01760b5055027813807e,0x1967191b18e118a5185c183a17c7176316fd16a4164b15d8153e14b4142a139d135e132f12d612a7122a11c7114710e1102d0fd40f700f170eb40e4e0deb0d950d4c0cf30c3f0b710b180aa70a5d0a2009d60970090d08c30846081707cd079d071306a005df056c04d20496043303dd0384032102b1025b021201d5013100a40000) else (if page < 19 then (0x1c20c10508240021a741fc0ce04001780a802000f803b8183e00f14e07083440bc04f00770034416a09100f803b8419c0c005a8278100020c440e105a028011c02c00850018008504000c004186000fd07d03e41ca0bcfe05a81f8081bb8c440cf06082d012208402f00d005e01ffe04801f80bc02f010007e000e006082d413c090020008001da20c104f8238108040ef060827c11c0840204001820b3058027c11c084020554048017805e02000f804401d9e0c105a81fc080010ce04f024010007f0100043a11c5ccbc622097039419e0c104f821006002f00769c07f833c10803001780b40400110070034013a701fe0ee06f030416c0b501800bc04001f008803b4e03b01d00e506483041700b405802a411004100880371104401d00e505c02c010804901800bc040011fe070034419e0c104fd5409704780bc041017808003e00e97039419c0c1047813806002f008003ba11c5caa812e07280c005e02d008003b941820b5054829b2f155025c10007f839013e030017803b241820b50548298111a70aa811006082d4060020008803bb51ac7fc1c00c906082d81680a804f823c1000540178080023fe0ce06082d014009f02000bebf03fc1c00c906082a413e08f040015008202f0100046000c10500240108031017f6b34e033c1820a004882100fe06daa814e02f013c09202b00f803b580c005e02d00876b067830416a07f00876b070033c1820b504881fc05f6a0900087082d4120010a783841820b4050027c12008003d81dc09e0200087f838412004f020808002000e9004081040400100076230a78300100041017808001d7f04001b00d0030a782000d80680184b410006c03400c2fa08003601a00614104001b00d00309782000d806801844410006c03400c23e08003601a00614904001b00d0030a682000d80680185e410006c03400c29c0cc064017809e00eddc12f043019c0be04f0178038010007e84703377155029c06402f013c01c0079783f81c00ce060818004200e,0x16e916ad163a161515cb1582152c14d31489148214381409137c132612b5126c122311bf1159111010ba10130f790ed20e1e0d840d3b0cc80c4a0bca0b8e0b0e0ac50a520a3a098909260872081b07a80742070706bb065506330604055f04fc04b3044d041003d303960359031c02df02a20265022801eb01ae016400e400640000) else (0x1dac2f012808003b81b20d006082f01700b505902c010006d034016008203801800a404dc80e106402440ca029010f2038419009104700a4043a0070030014809801c008cbe0cc06402000ca05e02780c001d9c09e027803f84166021d3a0ce04f02000fe068026812006000eed60cf06082d41220410085a8278042011aa817f02f013c061c20b4010fe83841bc0d005a0280109ac4aa808003f81f40f2076033015409e03000769d2aa033810007f03c819c06000eaa808003f81d80bc04f018003b4e83841be08003580c001d0007f035817809e02b0077082d013c084007eb104f02000fe06702f013c06000eed6100070837c1920c405001a40cbac40da066026e702a813c09203000755409701ac0b804f026811006000ed3a0e106882000fe054026812406002b013803b2f84bc1c20d1066032012007f010f083781920c105a021311033818206b015809c043da8e070007083401680a004201f00be04f00fe8033819a0c805e02c015a0a0048823c109978c440fe06082fc13e08003f81f406e02100740010c001c20d80678283b59bbc1fe0b40500204081fe0e106082f81620a0c40430006802d0140091042015408002c014444043a74aa8111067030413c030d626232aa044419e0c105002781000300076ef32f84441ba0d90400194061bbccbe0dd036819781997c2f014807083641820a604001940aa038008f030bc05201820a604001940aa04901c00472f04b81820bf04f80c001dfe0e106082d013e084cbc111070030416809f01865e097038019e0c105a027c0610007083781a00ce05a028010806d02774238b95502220e502780c001df20e106f03401680a00425d1006082d413c04100f004401d0007f03e81e80d805e02e00f34e844419c08003f815009e00e,0x1461134512ef1299124411d111a21180110010a71078103910170fc10f270eb40e4e0df50d9f0d630cf00c7d0c4b0c030b900af60a830a3a09e109c9094b08c10827081307d6077d0734072106a3068d063405a705410502045b03ce0375032c02d3026d01ef01890133012d00c900660000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1272 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<1272 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000100000000010000400002010002112500000000000100002100010000020101024000000000
noncomputable def wantedMask (i : Nat) : Nat := 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<1273 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<1273 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<1273 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<1273 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<1273 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<1273 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<1273 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<1273 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<1273 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<1273 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<1273 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<1273 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<1273 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<1273 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<1273 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<1273 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<1273 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<1273 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<1273 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 56, refAt (1216+i.val)<1273 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1272) : refAt i<1273 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_10 : i<640
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_17 : i<1088
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
      · by_cases he17_18 : i<1152
        · have h := seedPg17 ⟨i-1088,by omega⟩
          rw [show 1088+(i-1088)=i by omega] at h
          exact h
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<1273, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1272) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<1273, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1272
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8781978021e0dce008780378021e04c6008781328021e134e008780a98021e05fe008780608021e050a008780ab8021e012e0087805a8021e01ca008781948021e010e024d83618093611c2024d8167809360922024d8497809360546024d84608131201cb03010072c279401cb01ef0072c0b3401cb01f10072c07cc01cb03f30072c0cbc01cb04a90072c274401cb083b03534021e135e008784ec8021e0c2a008780378021e134e008780a58021e0e020087824e8021e02ba0087824b8021e06320087818e8021e03de0087849e8021e13be008781808021e13ca008780608021e02ae008784898021e012e008780418021e02f20087817f8021e08aa0087817b8021e0e4a008784f18021e0dce008780368021e04ce008781318021e04ca008780a98021e056a008781ac8021e02e6008780728021e073a008781c08021e05e60087804380936063e024d8061809360786024d8262809360d6603208043c2714010f00870126c01ec0da500e5818c8039605fe00e5818e8039603de00e581f980396065e00e5813380396028a00e58072809360d76024d835b80936041a024d803e809360fa6024d817a80936017601a080abc261c02af045500abc0bdc02af015d00abc125c02af031900abc0c7402af01ef00abc0b3402af01f100abc07cc02af03f300abc0cbc02af061500abc098c02af026500abc269c02af06db00abc251c02af015900abc131402af00d700abc03f402af066d01a040396130e00e580a28039604c600e580ab8039613d200e5819a8039602aa00e5800f80396049a00e5817e8039601ca0387808480e1a018309d90060c0574018304970060c0c64018302ff0060c1274018309af0060c18540183031d0060c07bc0183093d0060c052c018309df0060c0c04018309e50060c1c94018303f30060c0cbc018302cd0060c07c4018306e70060c01bc0183006b0060c269c018301530060c03040edf06ef03b7c19d40edf06bf03b7c1b0c0edf030703b7c0cac0edf04cd03b7c273c0edf035903b7c0d4c0edf012b03b7c05d40edf03ed03b7c0f940edf032103b7c17c40edf032903b7c12a40edf00a704c1417c60e9e05f1809c81dba018309870060c0bb4018309d90060c1274018304550060c0bdc018309af0060c18540183015d0060c125c018303190060c0c74018301ef0060c24f40183014b0060c277c018303010060c2794018307250060c1c040183006f0060c099c018302630060c0994018309a70060c054c018300c102f8c17c40f6f032903dbc12a40f6f09c903dbc17d40f6f09db03dbc27140f6f06a703dbc0c7c0f6f022d03dbc1edc103b04cd040ec1ab4098905f184c3817c613b205f1824e817c608aa05f1817b817c6135e05f1830a817c602ba05f1824b817c6063205f1818e817c603de05f1849e817c6029605f184ef817c6060205f184f2817c60e4a05f18380817c60dce05f18037817c604ce05f18131817c604ca05f184d3817c602a605f1815a817c6074205f18295817c60b6205f1818d817c605fa05f1845c817c6122605f18263817c60f6e05f181e1817c6098a05f1835980c82098f031d0263c07bc098f02cd0263c266c098f074f0263c0ad4098f03f30263c0cbc098f01f10263c0c7c098f07c10263c1bdc098f03e50263c0cb4098f029b01ff4115604c60455813281156135e0455826380fea018309870060c27ac018309d90060c0574018304970060c0c64018302ff0060c1274018309af0060c18540183031d0060c07bc0183093d0060c052c018309df0060c0c04018309e50060c1c94018307010060c01bc018302670060c098c018302650060c269c018301530060c2074018303690060c27b4018303290060c12a4018309c90060c030408ab04cd022ac24bc08ab09cd022ac131408ab06db022ac17c408ab01b3043040306130e00c184d7803060c2a00c180ae80306092e00c1818c80306063a00c180f780306127a00c180a58030613be00c181808030613ca00c180378030604c600c1813280306134e00c184f380306018600c1806081156098a0455822a827c60d5a09f1817b817d213db09d904f6c185413db070104f6c207413db014504f6c1c9413db015304f6c0da413db049d04f6c26bc13db015d04f6c125c13db031904f6c0c7413db01ef04f6c24f413db014b04f6c277c13db030104f6c279413db03f304f6c0cbc13db02cd04f6c07c413db06e704f6c01bc13db09a704f6c0ad413db03a104f6c14ac13db074f04f6c0d6413db05b104f6c0c6c13db017304f6c0bf413db09ed04f8c27bc13e3008304f8c244c13e306bb04f8c1adc13e3020d04f8c01ec13e3007904f8c0cac13e309c504f8c0c0c13e3057104f8c1d0c063d09ef84c3827be0db209ef836d827be004e09ef8012827be082204cc84f6c261c13db09af04f6c185413db015d04f6c125c13db031904f6c0c7413db01ef04f6c24f413db014b04f6c277c13db030104f6c279413db02cd04f6c01bc13db026304f6c099413db09a704f6c266c13db090d04f6c244c13db06bb04f6c1f9413db007704f6c131413db00c3018f427ae130e09eb84ec827ae02ba09eb824b827ae063209eb817f827ae093a09eb84d7827ae0c2a09eb818e827ae03de09eb849e827ae029609eb84ef827ae060209eb84f2827ae0e4a09eb8380827ae00de09eb8133827ae04c609eb8132827ae134e09eb80a9827ae0d7a09eb84f5827b613da09ef84f7827c6065209f18254827c6139209f18266827c6125e09f184e6827c6098a09f1836d827c601fa09f184d9827c6012e090684f7c261c13df049d04f7c26bc13df09d904f7c185413df015d04f7c125c13df031904f7c0c7413df01ef04f7c24f413df014b04f7c277c13df030104f7c279413df072504f7c1c0413df09e304f7c1b9c13df006f04f7c01b413df09a704f7c054c13df02b504f7c1d3c13df035904f7c16c413df07cd04f7c05cc13df02fd04f7c043413df010f04f7c007c13df06d904f7c029413df003d04f7c27bc1225) (ReplayFast.packedGroup 3 0xe584e4803960bea00e584ed803960d4e00e5818f80396045a00e5846280396099a00e5835681312018309870060c021c018309d90060c1274018304550060c0bdc018309af0060c18540183015d0060c125c018303190060c0c74018301ef0060c24f40183014b0060c277c018303010060c2794018307250060c1b9c0183006f0060c269c018301530060c0ad4018303a10060c14ac018305b10060c0ae40183031b0060c0bf4018304c70060c244c1171008784c38021e13b20087824e8021e08aa0087817b8021e135e0087830a8021e02ba0087824b8021e06320087818e8021e03de0087849e8021e0296008784ef8021e0602008784f28021e0e02008781668021e03e2008780f98021e07e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe5818c80396063a00e580f780396127a00e580a58039613be00e581808039613ca00e580378039604ce00e581318039604ca00e584d38039602a600e582548039613c2) (ReplayFast.packedGroup 0 0xe584c38039602d200e5822a8039605ee00e584d7803960c2a00e580ae80396092e))))
def a0 : List (Nat × Nat) := [(67,0x708320122021), (96,0x1fe0e407082440d0021), (114,0x68032416a09e04881fc0d0021), (171,0x97039416a0b004f008402000e), (611,0xcbe10007f83901c20dd068033014006d), (760,0x1fe0fa07c839c1c80e1), (1271,0x1ac425c0ba03200dc06000e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x331006bc14d40d9d009f84c38027e1212009f848b8027e1226009f81d28027e0762009f81d68027e0db2009f836d8027e013e00d781158035e046a04cc8053c2764014f015d0053c125c014f03190053c0c74014f01ef0053c0b34014f00870053c24a4014f09af0053c099c014f06150053c2774014f06110053c0af4014f02630053c0994014f043f0053c11d4014f093d0053c1b9c014f006f0053c01ac014f09a70053c054c014f02ff0053c035c014f06ef0053c05f4014f06750053c1afc014f06bd0053c1b0c014f03070053c0bec014f04cd0053c1244014f067d0053c2024014f00c10053c0ca4014f00e50053c02bc014f00f50053c0d64014f03530053c04ac014f01750053c0f94014f03210053c029c075900f584d3803d613b200f584d7803d604c600f58132803d6010e00f58494803d6087e00f5823a803d602ba00f5824b803d6063200f5818e803d603de00f58166803d604ce00f5830a803d613ba00f58308803d601ae00f580be803d605fe00f5835e803d605f600f5835f803d60d8600f58266803d6127a00f5833a803d6060e00f58248803d60cfa00f58072803d602a600f58404803d6018200f58194803d60e5609bc8072c261c01cb06d90072c1b6c01cb01550072c00bc01cb037d0072c034c062100d784ec8035e02ba00d7824b8035e063200d7817f8035e135e00d780438035e125200d7800d8035e04c600d781328035e003200d782388035e05ee00d7818e8035e03de00d781668035e04ce00d7830a8035e13ba00d783088035e057a00d7849e8035e0dce00d780378035e00da00d784d38035e02a600d780ab8035e01ca00d781ac8035e06a600d7806b803d6065200f5807a803de014a00f7804b803de016a00f78489803de01ee0335826180cd608ae0335841180cd60e32033582d480cd6052a0335808380cd60b920306807bc0c7401ef01ef007bc0b3401ef01f1007bc07cc01ef03f3007bc0cbc01ef093d007bc0cd401ef012f007bc0f8c01ef0321007bc04ac01ef0711007bc0c1c01ef09d30167403d6130e00f584d7803d613b200f58043803d6125200f5800d803d604c600f58132803d6003200f58238803d605ee00f580ae803d6092e00f5818c803d6063a00f580f7803d6059a00f58133803d60c2a00f584ee803d60c2200f5821f803d608ea00f584d3803d6134600f5836c803d60db600f580aa803d6128a00f5817d803d6001200f58010803d60e6600f580fc80a9a01af09d9006bc021c01af0929006bc277401af02bd006bc054c01af0615006bc1b9c01af0353006bc0d6401af0287006bc0a1401af09af006bc006c01af0263006bc099401af0019006bc11c401af02f7006bc057401af0497006bc0c6401af031d006bc07bc01af02cd006bc099c01af0611006bc10fc01af0475006bc07c401af01f3006bc0fcc01af032f006bc24f401af006f006bc269c01af010b006bc26a401af054d006bc19ac01af0381006bc244c01af0387006bc04bc01af03e3006bc0c8401af029b006bc0a0401af06b3006bc0d4401af035f006bc0c4401af03d7006bc03d401af00f7006bc035c06810387818f80e1e0a5e0387835880c420703098701c0c1b64070306db01c0c05540703065b01c0c251405f500e584ec80396010e00e584948039613ba00e580ae80396092e00e5818c80396063a00e580f780396127a00e5830a80396106a00e5807280ca202af09d900abc057402af049700abc0c6402af02ff00abc26bc02af008700abc24a402af001b00abc098c02af026500abc006402af047100abc0bdc02af031d00abc07bc02af02cd00abc099c02af061500abc277402af061100abc0af402af093d00abc1b9c02af006f00abc269c02af015300abc030402af032900abc039402af035900abc0d4c02af083100abc055c0703009701c0c244c0703099b01c0c0cd40703012f01c0c0f8c0703032101c0c04ac0703071101c0c0c1c070309d3026640cd6063a0335818080cd605fe033580f780cd6063e0335848380cd6138a033584e180f4a02af098700abc276402af015d00abc125c02af031900abc0c7402af030100abc07bc02af093d00abc054c02af061500abc021c02af092900abc277402af00c100abc0ca402af09af00abc006c02af026300abc099402af001900abc11c402af02f700abc0b3402af026700abc184402af043f00abc11d402af03f300abc0cbc02af01f100abc01bc02af006d00abc269c02af09a300abc1b6402af06db00abc055402af015900abc055c066b07a3019ac0bec066b024d019ac246c066b017f019ac1fd4066b0311019ac03f4066b00d3019ac19f40681024d84c3809360db6024d836c809360f32024d83d58133202af098700abc0c7402af030100abc07bc02af02cd00abc07c402af099b00abc242402af090d00abc17d402af099901e940396130e00e584ec8039602ba00e5824b80396063200e5817f80396135e00e5804380396125200e5800d8039604c600e5813280396003200e582388039605ee00e5818e8039603de00e581668039604ce00e5830a8039613ba00e583088039603e200e580378039600da00e584d3803960e4e00e5839580396137a00e5818080396063e00e5836c803960db600e580aa80396137e00e5810580396041a00e584e180396138200e584e280396099a00e5848480396121a09968060c1b9c018308350060c042c0183074f03e64021e13b2008780ae8021e092e0087818c8021e063a008780f78021e127a0087830a8021e0dce008780a98021e0e4a0087804380306018200e582f980396060e00e5842080396025a00e5814d81792018300870060c1274018309af0060c2764018306150060c0574018304970060c0c640183031d0060c07bc0183093d0060c052c018309df0060c0c04018309e50060c1c94018307010060c1b9c0183006f0060c269c018301530060c0394018303290060c0ad4018303a10060c030402af035900abc0ae402af01570126c04a4049b09130126c0f940f81) (ReplayFast.packedGroup 4 0x10f09870043c25bc010f09a70043c006c010f06db0043c0564010f06d90043c0554010f00190043c0c14010f02cd0043c07bc010f031d0043c184c010f07010043c0724010f03190043c10d4010f02f70043c26bc010f006f0043c0644010f01e10043c054c010f06690043c1cdc010f072d0043c1054010f04630043c26e4010f01d30043c21ac010f05f50043c18bc010f06f50043c1ac4010f061b0043c07a4010f048b0043c008c010f00290043c009c010f00ff0043c0dbc010f02d50043c0bd4010f01c10043c0314010f00e7044a4006e130e001b84b78006e0032001b81828006e059a001b80f78006e063a001b818c8006e092e001b80ae8006e086a001b817b8006e0322001b81648006e0c5a001b81738006e03ae001b828180fe2003309af000cc269c00330153000cc276400330265000cc098c00330267000cc057400330615000cc125c0033006b000cc01b40033006f000cc1b9c00330319000cc0c74003301ef000cc0b340033093d000cc021c00330929000cc006c00330019004fc10fc013f09dd004fc11d4013f02bd004fc1844013f00a7004fc05a4013f0729004fc0ae4013f0359004fc0d4c013f031f004fc05cc013f012d004fc04a4013f0175004fc0c1c013f03e5004fc0c84013f07c1004fc027c01af017d006bc19c401af070d006bc19cc01af02fb006bc133401af067d006bc03ac01af00e5006bc023c01af00af006bc0eb401af03cf006bc08cc01af))
def a1 : List (Nat × Nat) := [(12,0x1c2021), (13,0x4200f), (67,0x25c0d106402440d0021), (96,0x1fe0e4070830414009f), (294,0x358955029c12e032013c06000e), (451,0x65f2e983941980c105a82c012006d)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cd0009c07bc0027031d0009c0c64002704970009c0574002704350009c0bdc002709af0009c184c0027006f0009c01b40027006b0009c0644002709a70009c054c002700870009c035c002700470009c0174002700b50009c244c0027017f0009c004c00f301eb003cc240400f302bb003cc253400f304c3003cc20c400f30485003cc115c00f30443003cc1b8400f306fb003cc1c6400f301c1003cc043400f30103003cc26c400f3089d003cc070c00f301e9003cc00fc00f307ef003cc111400f3058b003cc04c400f3041701594004e130e001384b78004e135e0013800c8004e060a001381668004e03de0013818e8004e0c26001380378004e134e0013806b8004e12260013804b8004e0106001380528004e010e001380ce8004e013e001380e48004e00360013818c8004e092e001380ae8004e086a0013817b8004e00da0013826f8004e03e6001380f28004e065e001380c88004e0a82001382318004e11ba00138009801e60df60079838a801e60e9e0079803c801f6059e007d803d801f60da6007d810c801f609da007d8108801f6042a007d81d8801f60d6e007d82bb801f60f3e007d80f3801f6028a007d8004801f60382007d80aa801f60ed202d4803cc261c00f3096f003cc006400f30305003cc0b3400f301ef003cc0c7400f30319003cc10d400f302f7003cc025c00f3001b003cc118c00f308dd003cc184c00f309a7003cc1ad400f306f7003cc08c400f30711003cc08bc00f3048b003cc074c00f30593003cc07a400f3007d003cc01e401eb00ff007ac0a9c01eb04ed007ac15fc01eb021d007ac05240aa5001384b78004e130e0013800c8004e060a001381668004e03de0013818e8004e06320013824b8004e02ba001380c88004e013e001382a08004e08c6001383098004e0216001381618004e0d2e001384d78004e00de001384d38004e01ae001384898004e00ba001380e48004e086a0013817b8004e09be001380f98004e03ca001381978004e02a6001384008004e0302001380728004e002600f58167803d600f600f582bb803d60f3e00f580e0803d6005200f581db803d60af202f48009c261c0027096f0009c0064002703050009c0b34002701ef0009c0c74002706130009c1a5c002703890009c060c0027001b0009c0c64002704350009c0bdc002709af0009c01ac002704970009c269c002702310009c1c440027022f0009c164c002701e90009c01f4002700790009c22d4002707f70009c0a9c002704ed0009c070c002701c10009c004c01eb003f026a40396130e00e584b780396058600e582d1803960b5600e580e08039603d200e582bb803960e2200e583898186a01af096f006bc261c01af009f006bc006401af01c9006bc006c01af0305006bc0b3401af01ef006bc0c7401af0319006bc125c01af015d006bc10d401af02f7006bc26bc01af0613006bc01bc01af006d006bc01ac01af09a7006bc1b6401af06db006bc263c01af09b9006bc118c01af00a7006bc186c01af00c5006bc07ac01af04f9006bc274401af08dd006bc17d401af09db006bc089c01af0225006bc1a9c01af0557006bc011401af005b024d4031612de00c584c380316003200c5818280316059a00c580f780316063a00c5818c803160c2600c5824b8031602ba00c584d380316131e00c5800d803160db200c5836d80316137200c5826f8031603e600c580f280316065e00c5805380316059e00c5821a8031605ee00c5834b8250a014f096f0053c261c014f00190053c0c14014f02cd0053c07bc014f031d0053c0c64014f04350053c0bdc014f06130053c00a4014f00270053c0a9c014f0031024d4021e130e008784b78021e013e0087800d8021e0032008781828021e059a008780f78021e063a0087818c8021e092e008780ae8021e0c26008780c88021e135e008782818021e0cca0087822d8021e11f6008783308021e12020086804fc25bc013f0987004fc0064013f01c9004fc006c013f0305004fc0b34013f01ef004fc0c74013f0319004fc0c54013f030f004fc11d4013f0497004fc0574013f0435004fc0bdc013f0613004fc0644013f09af004fc269c013f03f9004fc0f2c013f009f0053c1afc014f06bd0053c1b0c014f02d50053c186c014f07bb0053c118c014f061d0053c23c4014f00970053c1b64014f09b9036d4027e12de009f800c8027e060a009f81668027e03de009f818e8027e0c26009f818c8027e062a009f81878027e08ea009f84d78027e07f2009f81e58027e0e02009f80e48027e0036009f824b8027e02ba009f821a8027e05ee009f80378027e0322009f84d38027e02a6009f804f8029e012e00a784898029e0c1e00a782318029e0c3a08dc804fc261c013f096f004fc0064013f0305004fc0b34013f01ef004fc0c74013f0613004fc0c64013f0315004fc0c3c013f0475004fc26bc013f03f9004fc0f2c013f0701004fc006c013f0497004fc0574013f0435004fc0bdc013f006f004fc0794013f04df004fc167c013f0191004fc269c013f0153004fc1b64013f06db004fc021c013f009f0053c07ac014f04bb0053c029c018b09330062c182c018b02310062c118c018b061b0062c08ac13a100a784c38029e12de00a7800d8029e003200a781828029e059a00a780f78029e063a00a7818c8029e092e00a780ae8029e086a00a7817b8029e135e00a783098029e00de00a780368029e032200a784d38029e02a600a7848c8029e0bea00a780eb8029e0bbe00a7822c8029e0ee600a784748029e03a600a7843680aca013f096f004fc261c013f09a7004fc006c013f06db004fc1b64013f0019004fc0c14013f02cd004fc07bc013f031d004fc184c013f0319004fc0c54013f030f004fc11d4013f09af004fc0fe4013f03cb004fc1c04013f0497004fc0574013f0435004fc0bdc013f006f004fc0644013f0153004fc1444013f0641004fc118c013f09b9004fc17d4013f060b004fc186c013f0029004fc009c013f02a7004fc00c40935) (ReplayFast.packedGroup 3 0x8780a18021e075601e8803ec25bc00fb0987003ec006400fb0305003ec0b3400fb01ef003ec0c7400fb0613003ec064400fb009f003ec0c6400fb0497003ec057400fb065f003ec042c00fb01c9003ec004c00fb0675003ec079c00fb06bd003ec0b5400fb00ef003ec19f400fb017d003ec26bc00fb013b003ec04f400fb07a7003ec0d6c00fb08a9003ec09b4066d007984b7801e6130e0079800c801e6039200798009801e60d7e00798361801e60c360079804f801e6003600798182801e6059a007980f7801e6063a0079818c801e6092e007980ae801e60c26007984d3801e60db20079836d801e6131e09b88009c25bc002709870009c027c002700190009c07240027001b0009c0c140027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d8057801f60032007d80e4801f60026007d833a801f603ce007d8182801f6059a007d80f7801f6063a007d8309801f60632007d835e801f605aa007d8077801f60cfa007d8374801f602fa007d8377801f6013e007d84d7801f600de007d8035801f602a6007d8161801f60216007d808e801f600fa008781a88021e06ae008780c18021e0dba) (ReplayFast.packedGroup 0 0x7d84b7801f600f2))))
def a2 : List (Nat × Nat) := [(9,0x3200d0021), (60,0x4b8190021), (62,0x3fc190021), (79,0x32013c021), (83,0xce03380ac04e021), (98,0x9703fc13e021), (114,0x9784001fe0e407002f813e07603681a009e049)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d801e8027e0dfe048a8043c25bc010f09870043c0064010f03050043c0b34010f01ef0043c0c74010f06130043c0644010f03190043c005c010f03f90043c125c010f015d0043c0074010f001b0043c2404010f065f0043c118c010f04350043c0bdc010f01450043c092c010f0905017a400f612de003d84c3800f6003a003d800c800f6060a003d8166800f603de003d818e800f60c26003d800d800f61202003d84d7800f600de003d84d3800f61226003d8016800f602fe003d803c800f6050e003d834b800f6007a0087818c8021e002e008781fc8021e092e008780ae8021e00da008780c88021e02a6008780e98021e0a320087837a8021e0916008780f48021e01fe008780438027e0382009f824d8027e0542009f80b18027e05aa009f84648027e0de603a88043c25bc010f09870043c0064010f03050043c0b34010f01ef0043c0c74010f06130043c0074010f001b0043c2404010f06970043c054c010f03190043c005c010f03f90043c042c010f09af0043c01bc010f09a70043c244c010f002d0043c125c010f015d0043c0644010f05190043c122c010f01d30043c1bd4010f01e90043c03fc010f011d0043c05fc010f00790043c0a1c010f015f0043c2034010f0087004fc0b54013f00ed004fc0354013f02b3004fc2324013f00c7004fc05040709008784b78021e130e0087800c8021e060a008781668021e03de0087818e8021e0632008783098021e003a0087800d8021e12020087834b8021e135e008780378021e134e008784898021e005a0087824b8021e02ba008780a98021e03220087800b8021e07f20087828c8021e0916008780e98021e0dea008780f48021e01fe008780bf8021e11f6008782318021e02160087832e8021e0cbe008781618021e007a0087821a8021e05ee008780368021e0ace008782028021e05ea008783798021e04a2008781a28021e06be00878137812da00fb096f003ec006400fb0305003ec0b3400fb01ef003ec0c7400fb0613003ec0c6400fb0017003ec0fe400fb001d003ec006c00fb0901003ec042c00fb02c3003ec064400fb0153003ec125c00fb015d003ec197c00fb0079003ec0a1400fb0653003ec05e400fb0287003ec118c00fb0097003ec004c00fb0435003ec0bdc00fb01e5003ec0cbc00fb04df003ec21a400fb0903003ec1e2400fb024b017a401e612de0079800c801e6060a00798166801e603de0079818e801e60c260079818c801e6002e007981fc801e6003a0079800d801e6120200798085801e605860079834b801e600ba00798009801e6135e00798035801e6092e007980a9801e60b46007982d0801e60e9e007980e0801e60ca2007980e1801e60712007980a7801e6007e007980c181352005b096f0016c261c005b017f0016c0064005b03050016c0b34005b01ef0016c0c74005b06130016c0644005b03190016c005c005b03f90016c125c005b015d0016c197c005b010b0016c0b0c005b06970016c004c005b01530016c1bf4005b07150016c1ce4005b08010016c0e24005b01d30016c1ac4005b06f50016c122c005b01e90016c1f6c005b013f0016c03fc005b03d90016c0504005b054f0016c0474005b03a30016c2324005b02590016c03540c95001d84c38007612de001d800c80076060a001d81668007603de001d818e800760632001d800b8007607f2001d800d80076092e001d80ae80076086a001d817b80076135e001d83098007600de001d80368007600d6001d84d3800760db2001d836d80076131e001d806280076014e001d84dc8007608c6001d827c800760c36001d844880076003a002d8016801e6123600798111801e6044205568016c25bc005b09870016c0074005b001b0016c269c005b06d90016c0064005b03050016c0b34005b01ef0016c0c74005b03190016c10d4005b02f70016c005c005b03f90016c184c005b04970016c0574005b098f0016c0314005b04f90016c1b6c005b04630016c2244005b09b90016c029c005b061b0016c26bc005b006d0016c01ac005b02270016c08940aad001d84c38007612de001d800c80076060a001d81668007603de001d818e800760632001d800b8007607f2001d80628007603d6001d84d7800760c26001d803780076092e001d80ae80076134e001d84c78007609f2001d823180076086a001d817b8007613b6001d8353800760036001d84e8800760db6001d836c80076008a001d802d8126a002f096f000bc261c002f0013000bc006c002f0019000bc0c14002f02cd000bc07bc002f031d000bc0c64002f0315000bc0c3c002f0475000bc125c002f015d000bc10d4002f02f7000bc26bc002f0613000bc01b4002f0191000bc269c002f0153000bc005c003b03cb000ec1cec003b0819000ec1164003b0463000ec1874003b0079000ec00f4003b0097000ec21a4003b08c5000ec18d4003b01bb000ec0b54003b08fd000ec00b4003b001d003ec224400fb02a7003ec1de4074d007984c3801e612de0079800c801e6032200798182801e6059a007980f7801e6063a0079818c801e6062a00798187801e608ea007984d7801e607960079824b801e602ba00798309801e600260079840c801e608b20079830e801e608c60079839d801e60e020079800d801e6086a0079817b801e600de0079826f801e603e6007980f2801e6065e007984d3801e602a60079836c801e60db600798441801e610be007984dc801e6014e00798245801e60c3600798167801e6118a00798298801e603a6007983b5801e60d9a0079816a801e605a2091a8009c25bc0027001b0009c0064002703050009c0b34002701ef0009c0c74002703190009c125c0027015d0009c26bc002706130009c01bc002701910009c07240027009f0009c004c00f30675003cc1af400f301e7003cc0b5400f306e9003cc03bc00f30079003ec01f4010f01eb0043c2404010f094d0043c130c010f08310043c1214010f04430043c1a7c010f01c10043c1d74010f09b10043c04cc03d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3050016c0b34005b01ef0016c0c74005b06130016c006c005b09010016c00b4013f017f004fc0c64013f0017004fc0fe4013f010b004fc0b0c013f0191004fc054c013f0497004fc0574013f065f004fc01e4013f0285004fc194c013f0287004fc23ec013f0697004fc118c013f09af004fc01bc013f065d004fc004c013f09a7004fc268c013f011f004fc1e24013f0145004fc092c013f0733004fc114c013f0149004fc097406f1003d84b7800f6003a003d800c800f6060a003d8166800f603de003d818e800f60c26003d800d800f61202003d84d7800f600de003d84d3800f61226003d8016800f60d2e003d818c800f6002e003d81fc800f6092e003d80ae800f60322003d80a9800f60a32) (ReplayFast.packedGroup 2 0xb6130e002d84b7800b60026002d803c800b605ae002d800e800b6135e002d800c800b6060a002d8166800b603de002d818e800b60c26002d8037800b60632002d826f800b603e6002d80f2800b6065e002d84d3800b61226002d8016800f603a6003d801e8027e0dee009f844f80b3a005b09870016c25bc005b001d0016c0064005b))))
def a3 : List (Nat × Nat) := [(9,0x190021), (11,0x4201f), (14,0x25c021), (22,0x3380d0021), (60,0x39019c021), (62,0x6803380bc021), (67,0xce044819c0be021)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d84b1800f60cce003d80f5800f611b2003d801280702005b00130016c261c005b02c90016c1bb4005b06370016c1b64005b06db0016c1e64005b07ab016740076130e001d84b7800760032001d838a800760dbe001d80eb80076060a001d81668007603de001d818e800760632001d821a8007605ee001d8164800760036001d800e800b6012e002d846e800b609f2002d8085800b61002002d80c080392003b0013000ec261c003b096f000ec1a14003b0679000ec1b7c003b01d7000ec0c14003b02cd000ec07bc003b031d000ec0c64003b0435000ec0bdc003b02c9000ec1b64003b06db000ec250c003b0231000ec07ac003b04f9000ec2744003b08dd000ec21dc003b022b000ec11f4003b061b000ec1cb4003b062f00e94006e0026001b84c38006e12de001b837e8006e0dbe001b80eb8006e060a001b81668006e03de001b818e8006e0632001b821a8006e05ee001b81648006e0036001d80ce800760dda001d843b8007602ee001d827c800760b62001d8085800761286001d82d0800760b56001d8489800761162001d8341807a20037096f000dc261c003701d7000dc0c14003702cd000dc07bc0037031d000dc0c6400370435000dc0bdc003702c9000dc06440037045b000dc23ec00370963000dc214c003704f9000dc1c0c0be9001984b780066130e001980098006603ae0019818280066059a001980f780066063a0019818c80066086a0019817b800660592001980c88006607f20019830e8006610060019846e800660e060019804a80066098204ae800bc261c002f096f000bc1c54002f06df000bc075c002f0305000bc0b34002f01ef000bc0c74002f0319000bc10d4002f02f7000bc0b24002f0017000cc025c003308dd000cc13d4003304f9000cc1f8c07f1001784b78005e130e0017837e8005e0dbe001780eb8005e060a001781668005e03de0017818e8005e06320017821a8005e05ee001781648005e03220017836c8005e0d96001783818005e0b320017800b8006608b6095e800bc261c002f096f000bc004c002f01d7000bc0c14002f02cd000bc07bc002f031d000bc0c64002f0435000bc0bdc002f02c9000bc0644002f03f9000bc1874002f0977000bc12bc1261001384b78004e130e001380a98004e135e0013800c8004e060a001380c88004e059a001380f78004e063a0013818c8004e0c260013821a8004e092e001380358004e00da001380378004e05ee001380ae8004e00260017800b8006e07f2001b800e8006e008e001b802e8006e016a001b800d800b60576002d82a0800b6090a002d822b800b60886002d839a800b603d6002d80e0800b608c2002d8223800b6021e002d8081800b60e32002d80e1800b6007e002d83f7800b60b16002d80aa800b6003e002d8012800b605aa002d817a800b6017a035a800dc261c0037096f000dc007400370097000dc004c0037001b0016c0064005b03050016c0b34005b01ef0016c0c74005b06130016c0c64005b04630016c01e4005b01790016c0b5c005b002d001ec1bbc007b003d003ec01f4010f009f0043c074c010f00870053c227c014f061b0053c0214014f09b90053c1b4c014f079b0053c084c014f021b02764027e130e009f84b78027e007a009f800c8027e060a009f81668027e03de009f818e8027e0c26009f818c8027e002e009f81fc8027e003a009f800d8027e1202009f80858027e0586009f80c88027e02a6009f824b8027e02ba009f832f8027e00f2009f81428027e0ca6009f81438027e11f6009f834b8027e08c6009f84d78027e00de009f832e8027e0026009f84d38027e1346009f808f8027e0f12009f83848027e028a009f81258027e0e66009f82298027e0292009f812e80de2010f096f0043c00f4010f007d0043c00b4010f00190043c0c14010f02cd0043c07bc010f031d0043c184c010f03190043c005c010f03f90043c0074010f001b0043c2404010f010b0043c0b0c010f01910043c054c010f04970043c0574010f065f0043c01e4010f02850043c194c010f00130043c0b5c010f04df0043c07cc010f01e50043c0cbc010f009f0043c0b3c010f070d0043c1c2c010f00870053c079c014f02d50053c0dcc014f00ef0053c19f4014f043b01484027e130e009f84b78027e0032009f80e98027e007a009f803e8027e005a009f83778027e00f2009f81828027e059a009f80f78027e063a009f818c8027e002e009f81fc8027e0036009f83098027e003a009f84808027e11f6009f834b8027e08c6009f824b8027e135e009f80378027e0216009f832e8027e015e009f804b8027e011e009f821a8027e05ee009f80358027e010a009f83698027e0426009f82768027e0fba009f810d8027e079a009f80a48027e0caa009f82c18027e03d2009f837f8027e0cda009f80ac8027e01fe036e801ec25bc007b002d001ec1bbc007b0079001ec05e4007b0019001ec0c14007b02cd001ec07bc007b031d001ec184c007b0319001ec005c007b03f9001ec0074007b001b001ec2404007b010b001ec0b0c007b0697001ec118c007b0013001ec1c54007b0739001ec0e24007b01d3001ec060c007b009f001ec079c007b070d001ec186c007b0085001ec00f4014f09b903cd4027e12de009f800c8027e060a009f81668027e03de009f818e8027e0c26009f818c8027e002e009f81fc8027e003a009f800d8027e1202009f80858027e0d2e009f81618027e0712009f84008027e0026009f80a98027e0276009f809e8027e07d60650801ec25bc007b0987001ec0064007b0305001ec0b34007b01ef001ec0c74007b0613001ec0c64007b0017001ec0fe4007b001d001ec006c007b0901001ec042c007b0697001ec0b0c007b0715001ec0e24007b0183001ec2004007b0181001ec004c007b0739001ec074c007b002d001ec1bbc007b0463001ec025c007b0047001ec10d4007b02f7001ec125c007b0583001ec0214007b0033001ec00d4007b06d3001ec126c007b02a7001ec07d40bad) (ReplayFast.packedGroup 4 0x7b0013001ec261c007b096f001ec075c007b0305001ec0b34007b01ef001ec0c74007b0319001ec10d4007b02f7001ec0b24007b06d9001ec0554007b06db001ec0fe4007b0191001ec276c007b08a5001ec21dc007b0943001ec11f4007b033f001ec07ac007b0701001ec0324007b0661001ec1254007b0663001ec214c007b01d3001ec17d4007b09d1001ec2734007b06cd001ec08ac0c35001d84b780076130e001d80098007603ae001d818280076059a001d80f780076063a001d818c80076086a001d817b800760592001d830e800761006001d846e800760cfe001d838180076012a001d83eb800760c0a001d8260800760b2a0472800cc25bc00330013000cc261c003301c9000cc075c00330305000cc0b34003301ef000cc0c7400330319000cc10d4003302f7000cc0b24003304df000cc07cc003301e5000cc0cbc00330191000cc1bf400330715000cc1c7400330019000ec0074007b0017001ec052c007b06ed001ec21dc007b098b001ec253c007b04f9001ec24fc007b079d001ec1b24007b0801001ec197c007b02d5001ec0514007b0003001ec039c007b02a7001ec1e9c007b0147001ec225c0c91001784c38005e12de001780e48005e0032001780a88005e060a001781668005e03de0017818e8005e06320017821a8005e05ee001780eb8005e03220017823e8005e067e0017800b800f611f6))
def a4 : List (Nat × Nat) := [(9,0x21), (11,0x1c00d10670320182010), (12,0x1c00d10670320182068), (13,0x7203801a20ce060827c0d8068), (14,0x70033809201f), (22,0x1d08e2e554097039409e011), (30,0x25c0e4070034019c0c1034017806001e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b83348006e0032001b817b8006e08ca001b814e8006e086a001b81fd8006e05de001b81788006e0582001b818c8006e063a001b80f78006e0792001b84bc8006e012a001b80498006e012e001b82698006e099e001b83ce8006e0d92001b83518006e0fc2001b836c8006e0db6001b81018006e03fa001b81008006e0e7e001b80a28006e0292001b80aa8006e02b2001b814f8006e084a001b823a8006e0c06001b817d8006e0622001b81ad8006e022a036e800cc261c003309e5000cc1ed4034d001784c38005e12de001781828005e0322001781668005e03de0017818e8005e06320017800c8005e07f20017800d8005e002e001d8381800760dda001d8357800760e46001d823e80076067e001d816a80076019205fc800bc25bc002f0987000bc004c002f001b000bc0c14002f02cd000bc07bc002f031d000bc0c64002f0019000bc0fe4002f0017000ec075c003b0435000ec0bdc003b02c9000ec0644003b001d0016c00e4005b002d001ec05dc007b04f7001ec13e4007b08a3001ec042c007b08fb001ec0674007b093f001ec1b24007b06a3001ec0ac4007b065f001ec0514007b0149001ec24e4007b003d001fc0a14007f0287001fc0b5c007f0653001fc1e24007f0373001fc074c007f0655001fc10ec007f02eb001fc1ef4007f06ff001fc0e34007f025b0229400f612de003d84c3800f60026003d80c8800f60cbe003d847d800f6033a003d8085800f6060a003d8166800f603de003d818e800f60632003d821a800f603c2003d83ed800f60b46003d80f4800f60d06003d849b824ea005b00130016c261c005b096f0016c0074005b00970016c0c14005b02cd0016c07bc005b031d0016c0c64005b00190016c0fe4005b00170016c075c005b04350016c0bdc005b02c90016c0644005b08770016c21a4005b047d0016c0cfc005b07010016c03240ab5001d800980076130e001d84b7800760036001d818280076059a001d80f780076063a001d818c800760032001d81fc80076002e001d80eb80076086a001d817b800760592001d826f8007603e6001d80f280076065e001d836c80076005a001d843b8007609ee001d827c800761146001c8016c25bc005b09870016c0c14005b02cd0016c07bc005b031d0016c0c64005b03f90016c11f4005b033f0016c1c04005b00c9043f4006e12de001b84c38006e0026001b81828006e059a001b80f78006e063a001b818c8006e0032001b81fc8006e002e001b80eb8006e086a001b817b8006e0592001b818a8006e061e001b823a8006e09be001b80f98006e03ca001b81978006e0322001b80f08006e0cd2001b836f8006e0dfa001b839d8006e0e72001b80ce8006e03a6001b83768006e10ee001b827c8006e003a001b801c8006e127e001b83d88006e0d46001b83de8006e0562001b832f8006e05aa001b80a48006e0caa001b82298006e1272001b849b8006e04b6001b83428006e071a001b806a8006e0d02001a800ec261c003b06ed000ec0c64003b0435000ec0bdc003b02c9000ec00b41285001980098006612de001984c380066002e001980eb80066060a001981668006603de0019818e8006606320019821a8006605ee001981648006603ca001980c88006603c20019830e80066119a0019840180066114a00198381800660dda00198357800660e460019823e8006609160019816a800660e760019838f80066017e001982a480066055a05fe800bc25bc002f0987000bc004c002f01d7000bc0c14002f02cd000bc07bc002f031d000bc0c64002f0435000bc0bdc002f02c9000bc0794002f032f000bc137c002f0191000bc0724002f001d000bc0fe4002f0019000bc1bc4002f017d000bc19d4002f06bf000bc1af4002f06c3000bc079c002f02d5000bc186c002f06e9000bc03bc002f067d000bc005c007b003d001fc00e4007f0097001fc2374007f0177001fc13e4007f010b001fc23ec007f019d001fc253c007f074f001fc0cac007f013901b0400f6130e003d8009800f6086a003d817b800f60592003d836d800f60f32003d801a800f6005e003d8049800f60c6e003d8179800f60916003d823e800f611a6003d806481222002f096f000bc261c002f0013000bc0c14002f02cd000bc07bc002f031d000bc0c64002f01c9000bc0064002f06bd000bc0b54002f067d000bc19d4002f01e7000bc03bc002f06bf000bc1b0c002f061b000bc05f4002f06f1000bc0074002f03f9000bc075c002f0435000bc0bdc002f02c9000bc0794002f032f000bc137c002f0191000bc1c54002f0017001ec18dc007b0877001ec1e64007b04f9001ec00e4007b0801001ec253c007b0139019540066130e001984b780066060a001981668006603de0019818e800660632001980e480066003a001981fc8006603220019800c800f6007a003f8381800fe0dda003f8357800fe0e46003f823e800fe067e003f816a800fe019205fc801ec25bc007b0013001ec261c007b0305001ec0b34007b01ef001ec0c74007b0319001ec0074007b03f9001ec075c007b0435001ec0bdc007b02c9001ec0644007b003d001fc00e4007f0097001fc2374007f0177001fc13dc007f04f9001fc228c007f010b001fc23ec007f019d001fc24fc007f079d001fc1b24007f02b1001fc197c007f02d5001fc0514007f0003001fc19f4007f02a7001fc0bd4007f0147001fc094c007f0251001fc1924007f064701af400f6130e003d84b7800f6060a003d8166800f603de003d818e800f60632003d81fc800f603ae003d821a800f605ee003d8164800f609be003d80f9800f603ca003d8197800f60db6003d84ca800f602b2003d801e800fe005a003f823e800fe128e003f8380800fe0192003f847d800fe0916003f82b2800fe09f2003f8336800fe13b6003f8452812b2007b096f001ec261c007b0305001ec0b34007b01ef001ec0c74007b0319001ec0fe4007b01d7001ec10d4007b02f7001ec0b24007b003d001fc13dc007f04f9001fc228c1285) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5d80f78017608da005d82378017611aa005d801c801760db2005d836d801760f32005d83d580176005a005d80bc801760846005d81fa80176007e005d824580176008e005d816a801760d7a003c8023c261c008f06db0023c0564008f06d90023c0554008f080b0023c18e4008f00e70457400fe130e003f83f2800fe117e003f8217800fe0abe046a801ec004c007b0987001ec0c64007b02d5001ec1934007b078b001ec157c085d002d84c3800b6056a002d8373800b60b62002d8295822ba003b0987000ec004c003b0019000ec005c003b031d000ec07bc003b09a1000ec210c003b029d000ec0fec003b03c904014006e130e001b80098006e002e001b83928006e0e56001b838e8006e0dfa) (ReplayFast.packedGroup 2 0x760026001d84c3800760036001d800b800760e4a001d8395800760e2a001d837e800760cd2001d800c80076107a001d837380076003a005d818c80176086a005d82248017607f2005d823e801760c0e005d8401801760c6e005d815a801760792005d804d80176013a))))
def a5 : List (Nat × Nat) := [(11,0x38019c0c1), (12,0x33813c00f), (13,0x15541a20ce064030413c030), (14,0x34419c0c8060827809e030), (22,0x65e2aa04b81fe0e4070830406000e), (30,0x34e1978aa812e08003fc1dc0de064030415006802080c002200e), (31,0x32f155025c10007f83b81bc0c102080c005a00e), (35,0xcbc55409703fc1dc0ec07283781820b005682a406000e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3590036c19d400db06bf0036c1b0c00db03070036c0cac00db012b0036c0fb40be1004780098011e130e0047815a8011e0dce004784558011e01a2004780a58011e0c7a0047818c8011e063a004780f78011e059a004780f88011e03e6004781f98011e065e0047841e8011e0db20047836d8011e02aa004780ac8011e00f2004781428011e02f2004784a38011e008e006d80d1801b600da009983a980266095a0099831d80266078e009981e280266096a009982ba817ba012b0013004ac261c012b00d1004ac052c012b063d004ac06a4012b0319004ac0c74012b01ef004ac0b34012b01f1004ac07cc012b03f3004ac0cbc012b06e7004ac1f14012b0097004ac1b64012b06db004ac0564012b0079004ac0a14012b0179004ac251c012b0047004ac068c012b006d004ac1d4c012b04ad004ac0c7c012b0633031d401f6130e007d8009801f60632007d818e801f603de007d800b801f6107a007d8303801f61006007d815a801f60792007d8104801f60416007d8106801f6041e007d814e801f61386007d803e8025603360095846a802560d9200958351802560f3a0095818f802560006009580a4802560366009582df80256054e0095833e802560f2a009580dc802560e620095807e8025601a60344803ec261c00fb02b5003ec0c6400fb031d003ec07bc00fb02cd003ec07c400fb01f3003ec0fcc00fb032f003ec24f400fb083d003ec1b9c00fb0701003ec034400fb08ab003ec15f400fb0359003ec01f4012b00af004ac021c012b031f004ac04bc012b03e3004ac0c84012b012b004ac1a0c012b0307004ac0254013305f3004cc0b3c0133071104894025606320095818e8025603de0095849e8025606420095834180256056a00958373802560e9e00958295802560636009582b88025607fa009580c181fea010f00830043c023c010f09c50043c1b3c010f00910043c0214010f07590266401f6130e007d818c801f6063a007d80f7801f6059a007d80f8801f603e6007d81f9801f6065e007d836c801f60db6007d803c801f602f2007d8167801f6008e007d84e0801f600da031e803cc261c00f302b5003cc1b9c00f305b1003cc14ac086d001d800980076130e001d800d800760032001d800b80076107a001d817b80076053a001d821a8007607f6001d81778007605e2001d818c80076063a001d80f78007607e6001d849e800760792001d800e801e608ca0079803c801f60652007d84be801f6101e007d8343801f60d12007d8387801f60f3a007d8304801f60c06007d8183801f60642007d8300801f6055e007d833e801f6108e0558803cc261c00f30013003cc0a7400f30435003cc0c6400f3031d003cc07bc00f303f3003cc0f2400f3006f003cc1b6400f30155003cc1b6c00f302f1003cc20f400f302b5003cc01e400fb0179003ec01f4010f031f0043c16fc010f015d0043c2514010f06010043c008c010f079d0043c1334010f00930043c08dc0da1007d84c3801f60026007d83a3801f60126007d8364801f60d46007d83f0801f60f3a007d80a2801f6000e007d8292801f608ea007d817d801f6112e0310803cc261c00f30013003cc0ad400f30319003cc0c7400f301ef003cc0f2400f303f3003cc01bc00f306d9003cc1d2c00f306db003cc1b9c00f302ed003cc1d3c00f305b1003cc14ac00f3031b003cc104400f30591003cc00c400f30015003cc025400f306a3003cc241c00f30747003cc1b4400f30149003cc05ac00f3042d003cc163c00f30379003cc0fa400f3057103b140076053a001d817780076086a001d818c80076063a001d80f78007607e6001d81e48007600de001d800b800760296001d800e801aa00df00130037c00ec00df00970037c134c00df04cf0037c1b4400df021f039e401ae0026006b84c3801ae002e006b8068801ae0e02006b818c801ae063a006b80f7801ae127a006b841e801ae0dce006b8194801ae12fa006b8343801ae0d12006b8387801ae0c12006b8183801ae0642006b8423815a2003b0013000ec261c003b029d000ec10d4003b0319000ec0c74003b01ef000ec0f24003b06d9000ec1d2c003b06db000ec0344003b0701000ec0b34003b01f1000ec07cc003b02f1000ec20f4003b06e7000ec0ad4003b057d000ec0e84003b0359000ec05cc003b001d0035c0a1400d701790035c011c00d7006d0035c0b0400d7006b0037c1b0c00df08e10037c133400df03bb0037c124400df02a30208401b6130e006d8373801b601a2006d83e6801b60cd6006d80bc801b6050e006d81d0801b6056a006d80ac801b602aa006d8380801b60632006d818e801b603de006d841e801b60b7e006d81e1801b607c6006d8256801b60536006d81a8801b605ba006d81dc801b6128a006d802e80bf200d700130035c261c00d703c90035c1b6400d7074b0035c1b6c00d703f30035c1d1c00d700990035c025400d704d30035c133c00d7014f0035c07f400d704270035c01ac00db007b0036c008c00db06b70036c080406d5006b84c3801ae02b2006b849e801ae138a006b8266801ae1236006b8208801ae0d06006b81cf80c8200bb0987002ec009c00bb001f002ec133400bb002f00d74011e06320047818e8011e03de004780828011e0212004784f780bf2003b0013000ec0ad4003b00d1000ec0c64003b031d000ec07bc003b093d000ec0b34003b06e7000ec16c4003b052b000ec0bf4003b031b000ec27bc003b0591000ec1afc003b099b000ec0254003b090f000ec241c003b0683000ec0f0c0641001b84c38006e0026001b800c8006e002e001b841e8006e0dce001b83348006e0dfa001b838a8006e0e56001b83928006e0036001d800e8011e0602004781778011e034e004780e38011e039e004780cc8011e063a0047846a8011e12ba0047818c8011e0072004780bb8011e0972004780168011e007a004782188011e0c0a004782fd8011e0bf20856801ec0c74007b0319001ec00fc007b048b001ec011c007b02d5001ec1af40079) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x47003fc02bc00ff0099003fc01ec00ff031f003fc16fc00ff03c3003fc0f8c00ff0509003fc068c00ff00c3003fc03f4102d007b804b801ee0106007b803f801ee00f600898361802260da6008983628022601120912803fc025c00ff02cd003fc07c400ff01f3003fc0fcc00ff032f003fc0b3c00ff09c5003fc021c00ff0085003fc244c00ff007f036940266014a0099837380266056a009980688026606b2009980b98026611560099818c80266063a009980f78026607e60099819780266059a009980f880266127a009983a7802660b620099817e8026600da0099848980266098e009984cd802660786009981f1802660256009982b880266060e0099819580266014603bc8036c0ad400db) (ReplayFast.packedGroup 2 0x4784c38011e0026004782338011e07f60047818c8011e05fe0047841e8011e056a00478023801fe05f2007f846a801fe1092007f82df80c7a008f09870023c004c008f02b50023c18f4008f02cb0023c0c64008f031d0023c07bc008f02ff0023c20f4008f06e70023c0344008f08ab0023c15f4008f03590023c05d4008f01730023c0254008f))))
def a6 : List (Nat × Nat) := [(13,0x1a20ce064030413c030), (14,0xaaa0ce064030413c030), (30,0x69c2aa04b82000ff07703b01ca0de064030416004902080c002200e), (35,0x6232aa04401fe0e1068032018209e02780c003c00e), (46,0x1ac41580a803200dc056027), (53,0xc460fe068033818209102f015003e00e), (54,0x1dace8470308003fc1c80e106802800d2049), (55,0x4bc0e405e02a013c03e00e), (60,0x31195501fe0e40708304056027), (61,0x35884bc1ca08002f81700b004f026812406000e), (62,0x188caa8110068033818204f02480c003e00e), (67,0xd6212f033017c0b80580278134092044)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8381ac8020e07420083841e8020e0112098c8036c261c00db00170036c0ad400db04630036c0b3400db01f10036c07cc00db03010036c0c7400db03190036c24f400db083d0036c1b9c00db07010036c034400db08ab0036c15f400db03590036c026400db00830036c00ec00db00af0036c01b4012b009f004ac244c012b098d004ac1624012b0089004ac11bc012b03c3004ac0f8c012b0509004ac122c012b00c3004ac03f40afd008984c380226002e0089815a8022606020089818e802260632008980b6802260d62008983e1802260916008981f28022611820089813f80e6a00db09870036c004c00db00af0036c01d400db00170036c118c00db093d0036c0ad400db06e70036c22ac00db07010036c20f400db00d10036c15f400db03590036c026400db02cd0036c07c400db03010036c0c7400db074f0036c14ac00db05b10036c01b40113042f0044c06fc011309130044c05fc0113069b0044c0224012b046f004ac0f0c012b03e3004ac0c84012b012b004ac018c012b0307004ac013409b1008983a78022608c6008981668022603e2008980ec80226065e0089800b8022602da0089837b802260d9a008984e2802260f86008981968022602f60089809f814a2010709870041c005c010700d10041c1c040107014b0041c118c010702cd0041c07c4010701f30041c0c040107031d0041c0c64010701d90041c0cbc010706e70041c00b40107007f0041c25240107094704b94011e130e004780098011e003a0047800d8011e00320047800b8011e107a004780238020e062a0083821a8020e0892008381fc8020e061e008383038020e10060083823a8020e056a008381e48020e03de008382368020e01060089817c8022601120095801c80256127e009582c6802560b7e046e8044c004c011309870044c10d4011302f90044c18dc011304490044c200c011303c90044c07bc0113031d0044c02740113009b0044c20f4011306d90044c1b6c0113002d0044c1e64011301550044c1eac011301790044c108c011303f50044c0224012b0111004ac046c012b02af004ac045c012b0119004ac1414012b08d1016a40226130e0089800980226086a0089817c802260c6e008983cc8022610060089804e80226013600898224802260792008980f780226063a008980168022602f20089836c802260db6008983d5802260846008981fa80226047a0089811c8022602aa008982738022603e2008984db80226056a0089841e802260dce008981d08022606b20089804c80226011200958237802560b7e009580ae8025600fe009584a2802560dfe08568044c261c011300130044c0e84011301750044c1b9c011302b50044c0d64011302850044c139c011301f10044c26dc011301f30044c1124011303c90044c07bc011303150044c0c3c011304750044c20f40113058d0044c0254011300ab0044c2444011303af0044c2384011303210044c04ac07c9008380098020e130e008382248020e1006008381e48020e03de008382368020e09ce008380f88020e136e008380f98020e013a0083804d8020e002e008383038020e056a0083841e8020e0dce008383808020e01a2008384558020e0afa008381ac8020e01120083804c8020e010600a3804f8028e122600a3804a8028e08de00a382df8028e078600a381908028e0d6600a382458028e018600a3807e8028e13660368804fc261c013f0285004fc0ad4013f083d004fc1b9c013f017d004fc1af4013f08e1004fc0b54013f03bb004fc1584013f064f004fc2514013f00bb034640256130e009582738025603e2009584db80256056a0095841e802560dce00958358802560dea00958245802560642009584da8025611820095807e80256026e0095808281d9a010709870041c004c010709b70041c0ad4010706e70041c22ac010707010041c20f4010700d10041c15f4010703590041c0264010700af0041c01d40107031d0041c14ac010705b10041c10bc0107046b0041c01b401070083004ac11bc012b03c3004ac0f8c012b0321004ac04ac012b0063004ac0c1c012b004d026c4020e130e0083804c8020e1226008383a78020e0106009580478025602e6009580ba80256056a0095804880256012a009f80bd8027e0aee009f837a8027e089e009f80c08027e07fe03208036c05d400db02b50036c0d6400db09b70036c1bbc00db06750036c01b4013f0307004fc0cbc013f012b004fc08e4013f023d004fc0f94013f03af0190402660d060099833b8026606420099818380266025603e4804ac0294012b0173004ac244c012b06f7004ac1bd4012b0423004ac0c84012b023b004ac0f94012b03bd004ac04ac060d0091803b802460eb20091836680246012206ce8044c004c011309870044c1b9c011307010044c20f4011300d10044c15f4011304490044c200c011303c90044c07bc0113031d0044c139c011301f10044c07cc011302b50044c00b4011302850044c05e40113007f0044c0f1c011303c50044c1d34011308e10044c01f4011305bf0237401f60026007d84c3801f61006007d84da801f60db6007d836c801f60dea007d803e80226123607aa803fc261c00ff06d9003fc055400ff0505003fc0b5400ff078b003fc007c00ff042f003fc0ee408d5007d8009801f6130e007d81ac801f602e6007d8401801f609ce007d80f8801f6136e007d804e801f60136007d81e3801f6136a007d8183801f60dea007d8484801f61236007d83cc801f60846007d811d801f6047203b48023c004c008f09870023c0074008f001b0023c0064008f00170023c1b9c008f03190023c0c74008f02ff0023c07bc008f09a10023c0b34008f03f30023c24f4008f01f10023c0cbc008f01f30023c01f4008f02cb0023c011c00ff0329003fc13f400ff04a9003fc1f1c00ff09c9003fc064c00ff06db003fc034400ff09cd003fc0b3c00ff04cd003fc0bb400ff06bf003fc279c00ff05f5003fc05fc00ff099b003fc1fb400ff0353003fc0f6c06ed) (ReplayFast.packedGroup 3 0x2af004dc10c401370293004dc044401370117004dc046410e1008384c38020e00260083836c8020e02aa0083800b8020e06020083818e8020e005a008381778020e05f20083815a8020e06320083841e8020e0dce008380418026e08de009b82df8026e02ba009b803f8026e128a009b837f8215a010709870041c004c010700170041c0e84010706e70041c0ad4010703590041c0254010703010041c0c74010703190041c0c540107030f0041c11d40107083d0041c16340107008304884025608c60095849e80256059a0095804c802560b2e009582cc802560baa09aa8044c261c011302850044c20f4011306bd0044c2384011302d50044c25140775008384c38020e002e008383738020e056a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d818a801b6061e006d823a801b605de006d800b801b6107a006d815a801b600da0083817c8020e01060089801c80226127e008982c6802260b7e046e8041c261c010700170041c0ad4010701850041c118c010702cd0041c07c4010701f30041c0c040107031d0041c0c640107083d0041c1b640107002d0041c0554010700890041c020c0137) (ReplayFast.packedGroup 0 0x1b6130e006d8009801b60602006d818e801b60632))))
def a7 : List (Nat × Nat) := [(35,0x19c0c8060827809e030), (54,0xaa80ff068033818204e02480c003e00e), (62,0xaa812e08003841bc0d005a028010808003401900a804f02680c003e00e), (63,0x32f1888aa812e08003941820b5058028006000e), (72,0x14c0a401940be05c02c013c09a049), (74,0x7f83841ba0d9067028010204e), (76,0xed60e106e8364102041)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb83648002e0d46000b83aa8002e015e000b82008002e08ea000b818c8002e0292000b81078002e0416000b80ff8002e09ce000b80f88002e136e000b81328002e0e52000b80bf8002e00160085818f80216110a008580c180216082600858094802160eae00858190802160a12008581fe8021606220085818d802160afe052a8005c261c001700130005c1a8c001706c90005c18dc001707fd0005c27140017000b0042c022c010b042b0369400b60026002d84c3800b6107a002d818e800b6127e002d818c800b60862002d801c800b60222002d808d800b6022e002d808c800b60db2002d80168021602aa0085846880216128a02d48034c004c00d309870034c006400d300170034c011c00d3001b0034c01b400d302f70034c200c00d304e70034c07c400d309b70034c027400d3083d0034c0ad400d309bb0034c1ca400d306e70034c0e8400d302b90034c0d6400d301750034c04b400d301290034c0c1c00d300690042c1bbc010b05f30042c1c34010b06730042c19c4010b02f90042c1234010b06370042c19f4010b009f0042c07bc010b03c90042c0934010b04cd0042c0834010b01d10042c023c010b008503674027e0026009f83738027e063a009f849f8027e0632009f801c8027e00fe002c8034c004c00d309870034c006400d300170034c011c00d3001b0034c01b400d302f70034c200c00d304e70034c07c400d309b70034c1ca400d306e70034c0ad400d303590034c04b400d303070034c0e8400d301290034c0f9400d303210034c1a2c00d302b90034c20f400d309bb0034c01a4013f02f9004fc026c013f01ef004fc2684013f03c9004fc1b24013f06a3004fc0744013f0755004fc1bd41225009b80098026e08de009b849f8026e0dea09108034c004c00d309870034c1a2c00d308030034c20f400d306e70034c1c0400d305f70034c026400d301ef0034c0f2400d301d10034c1bd400d309090034c245c00d303cf0034c01a405290099837380266063a009982378026606320099837a8026612260099803f800b200db00130036c261c00db083d0036c0ad400db09bb0036c0a7400db04350036c0fec00db028d0036c0c6400db06090036c11d400db031d0036c07bc00db03f30036c24f400db03c90036c01bc00db06d90036c1b6c00db074b0036c01b401330099004dc04440137011b004dc045c01370119004dc027c013702c1004dc029c0137009b0055c08a4015700ab0056c0c84015b00ad005ac2264016b052f005ac00bc062100ad84c3802b6002600ad8377802b6063200ad818e802b603de00ad815a802b60dce00ad83a7802b60a5600ad82d8802b6071200ad818d802b6082200ad82c8802b6030600ad8031802b6099a00ad8056802d6044203aa8055c261c015701170055c0444015702b50055c1f6c015701370055c22640157076702084029e063200a7818e8029e03de00a7849e8029e0c1200a7815a8029e0d0600a7833b8029e107200a781908029e060e00a781f282092013f0987004fc0564013f0435004fc0c64013f031d004fc07bc013f083d004fc0ad4013f09bb004fc0a34013f0475004fc1824013f015d004fc0994013f0185004fc1ca4013f06e7004fc2204013f031b004fc1044013f07e5004fc226c013f0311004fc1d3c013f05b1004fc1cc4013f069b004fc0bf4013f071f004fc007c0c01009b818e8026e03de009b81e48026e07e6009b80b68026e0136009f83e08027e070e07da804dc026c013f091b0415402660026009984c380266053a0099821a8026606320099818e8026603de009981e48026607e600998037802660db2009983a58026602aa0099836d80266127a0099841e80266056a009984dd802660c12009980ae802660e52009983738026607420099815c8026606b2009980968026602520099804c8027e060e009f81f48027e07ca009f83e08027e0136009f81148027e0ce6009f83388027e099a009f83008027e0822009f84a2814aa01370013004dc243c0137091b004dc134c0137073d0267401b6130e006d814e801b6086a006d818c801b6063a006d80f7801b60792006d849e801b6107a006d815a801b61376006d8304801b60e52006d8373801b601a2006d8455801b60572006d81ac801b6025a006d8094801b60132006d8183801b607ca006d82f9801b60f82006d8487801b61236006d82c381b5a008f09870023c0064008f00170023c20f4008f06e70023c056c008f07030023c1abc008f07230023c0074008f00d10023c1c94008f05f70023c1254008f09a50023c190c008f04b90023c01ac008f048b0023c17fc05a9001d84c3800760dda001d841e800760dce001d84bf824d200370987000dc004c00370019000dc005c0037083d000dc006c003b001d0023c011c00db03010036c0bbc00db04630036c069c00db01d50036c071c00db031d0036c24f400db03190036c0c5400db030f0036c11d400db006d004dc0ca401370501004dc028c01370701004dc026c013f003b004fc1ebc013f04f3004fc13bc013f042f004fc11ac013f010104564026e0026009b84c38026e0a02009b842d8026e127a009b81948026e0db2009b836d8026e0112009b804d8027e013e03208051c004c014709870051c257405f1009f84c38027e063a009f841e8027e0dce009f83808027e01a2009f80418027e08de009f83a18027e025e009f83498027e07da009f81a78027e0786009f84798027e051602ec804dc004c0137070f004dc1aa4013706a7004dc1e4c0137090f004dc08ac0137022d004dc1c4c099900898340802260d7e00898361802260d4e0089811a81332010700130041c261c010706d90041c216c0107093d0041c0ca4010703190041c020c011306050044c17b4011305950044c11cc0113055d0044c022401370689004dc1c3c01370307004dc0c840137084702b4402260d520089848780226045609c48041c004c010709870041c1b640107085b0041c1a1c0107094b0041c1aa40107090f0041c08ac1389) (ReplayFast.packedGroup 4 0x5c004c001709870005c005c001700470005c006c0017083d0005c0ad4001709bb0005c1ca4001700190005c1b9c0017006d0005c0bdc0017000b0034c0fe400d302cb0034c0c6400d306090034c0c7400d301ef0034c268400d3093d0034c261400d309230034c034400d308ab0034c0ae400d303590034c04b400d301290034c0c1c00d303e50034c17cc00d307c10034c244c00d3091b0034c1b6400d306db0034c093400d30179003c4002e0026000b84c38002e002e000b800c8002e008e000b800d8002e00da000b817b8002e107a000b815a8002e1376000b81328002e0e52000b83738002e1006000b82738002e03e2000b84db8002e00d2000b80688002e05f2000b80168002e03de000b84d08002e0792000b83648002e0d46000b81058002e041e000b82248002e0eaa000b818c8002e0c12000b80578002e0222000b808d8002e022e000b80538002e0016008b84898022e02fa008b80428022e063e008b84428022e0306008b81d78022e0642008b83ed8022e025e06188042c004c010b09870042c1004010b04750042c1b24010b01450042c1ff4010b07e10042c06cc010b054901884002e0026000b84c38002e002e000b80238002e0036000b841e8002e056a000b84dd8002e0032000b80368002e05ee000b84018002e00d2000b80688002e05f2000b80168002e03de000b81e48002e0892000b83048002e0222000b80538002e022e000b808d8002e1342))
def a8 : List (Nat × Nat) := [(5,0xff067030413c04f), (13,0xce064030413c030), (14,0x708304120031), (22,0xd3855407f83841820b505080c002200e), (35,0x67030413c031), (65,0xd6265e2aa04b82000fe07083401600a004f02100d005e02680c003e00e), (66,0xaa8110074030416a05502680c002200e), (68,0x1ac42fc07f034817809202b), (76,0xd3855407f83841980c105a82c014008003e81a006000e), (77,0x1a70aa80cc06082d410007d03400c002200e), (79,0x1a70aa80ff070830416a0b005000c002200e), (81,0xafc554048017803e00e), (83,0x188c1fe0e105f02d4142081)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a70047c023c012700ef0049c04740127035b0049c22a4012706450049c09b40127024b029c4023e0026008f84c38023e063a008f80db8023e0c9a008f83c58023e01d2008f8258810ba011703290045c1a1c011706890045c15a4060d008781978021e0c1a008781948021e0882008780f8813aa010707e901fa401e60d7e007983668244200db09870036c004c00db00170036c002c00db00cb0036c1b9c00db083d0036c127400db09350036c11fc00db00690036c01ac00db02f90036c21dc00db06370036c146c00db02bd0036c26ec00db001b0036c24f400db03290036c11ec00db03d10036c082400db020b0036c083400db09c30036c074400db00870036c235400db024d0036c023400db00810048401ae0026006b84c3801ae00d2006b800b801ae0016006b815e801ae107a006b84dd801ae093a006b823f801ae0036006b8065801ae0dce006b849a801ae053a006b821a801ae05e2006b818c801ae063a006b80f7801ae127a006b8194801ae07a6006b843b801ae0f8a006b8035801b60d0e006d8344801b60e1e006d82cc801b6033e006d8190801b60b86006d819e801b60dfa05ba8035c261c00d700130035c032c00d706e70035c20f400d7049d0035c24d400d709db0035c274400d709250353401a60026006984c3801a6002e0069841e801a600160069828d801a6057a006984dd801a6093a0069823f801a6003600698065801a60dce0069849a801a605ee00698232801a6053a0069821a801a605e200698160801a606320069818e801a603de0069849e801a60652006981e9801a6120e00698049801a6012e0069805c801a60d9200698351801a60db20069836d801a6000e00698001801a60f1a00698007801a6084a00698301801a60d0e006984f3801a60f22006984e6801a6045604cc800dc261c00370013000dc032c003706e7000dc20f40037049d000dc24d4003702bd000dc264c00370835000dc042c0037054b000dc030400370263000dc057400370927000dc0d64003707cd000dc26a400370285000dc19ac00370719000dc15f400370653000dc006c00d302b90034c04b400d301290034c14bc00d303ed0034c0fbc00d303510034c0d7c00d303390034c094400d300e10034c16f400d309450034c215c00d3053b0034c0c6c00d303730034c239411cd001b84c38006e0026001b849a8006e008e001b832c8006e063a001b817f8006e03de001b81668006e07e6001b80f88006e065e001b80f98006e00360069817b801a61316006983ce801a610920069817d811d200370013000dc05740037001b0034c180400d3003903ce4011e01d60808800dc261c00370435000dc0c640037031d000dc07bc00370265000dc098c003702a9000dc11d400370179000dc0574003706d9000dc1b6c00370155000dc056400370945000dc12b400370601000dc0c4400370023000dc00bc0999000b84c38002e0026000b800b8002e0dce000b800c8002e008e000b800d8002e001600698034801ae0602006b8177801ae08c6006b80d3801ae03aa006b80ef801ae063a006b817b801ae127a006b8280801ae10b6006b8051801ae0e02006b8068801ae00d6006d843c801b60d0e006d8354801b610ce006d80c0801b6085e006d8420801b60772006d8183801b6014201be8035c261c00d700170035c006400d700690035c0bbc00d702f70035c069c00d7000b0035c075400d704630035c140400d700a30035c034400d707010035c24f400d701df0035c011c00d7001b0035c1ca400d7006b0036c1a1c00db06890036c1c3c00db01db0036c0c8400db084702dd401ae0026006b84c3801ae00d2006b8023801ae0036006b800b801ae0032006b8177801ae05ee006b80d3801ae0016006b80ea801ae08c6006b8280801ae0146006b8380801ae01a2006b8373801ae0296006b841e801ae0ba2006b80e7801ae0e52006b81df801ae0ae6006b842d801ae127a006b8180801ae063a006b80ef801ae0f5e006b8353801ae0d52006b836c801ae0db6006b8041801ae1292006b811a801ae0456006b8298801ae138e04cc8034c261c00d300130034c002c00d300470034c006400d300170034c20f400d300690035c034400d702af0035c25fc00d704fd0035c181c00d704b90035c259c00d702f70035c0a7400d704350035c0c6400d706090035c0c7400d7068704be401a60026006984c3801a6001600698023801a600360069800c801a6002e00698373801a600d2006b8303801ae07f2006b8165801ae0c7a006b80d6801ae09fa006b818c801ae0f8e006b84ac801ae063a006b836c801ae0db6006b80f7801ae0952006b80aa801ae1122006b84e6801ae127a006b84e4801ae13b6006b84e8801ae0d4e006b80c1801ae00d6006d831f801b60bd6006d80d0801b60e3e006d805f80d6a00d700130035c261c00d707c70035c18f400d7083d0035c1b9c00d7086f0035c174400d7078b0035c069400d7063100d0401a6130e00698009801a600160069800b801a6008e0069800d801a60e520069800c801a6107a00698373801a605ee0069814e801a6086a006981fd801a606320069825c801a6063a006984be801a600d6006980f7801a608ca006984b3801a607e60069849e801a6101e00698343801a60d1200698364801a60c1200698183801a6028a006981df801a6025a00698390801a60bca0069814180e42001709870005c011c0017001b0005c0064001700170005c20f4001702b50005c26ec0017000b0034c0c0400d302ef0034c0bdc00d300690036c034400db002d017c401a6130e00698009801a6001600698180801a6063a0069818c801a608c60069849e801a605de0069817b801a6002e00698023801a600360069841e801a6056a006984dd801a602ba00698394801a6003200698373801a607420069815c801a606b200698096801a602520069804a801a6060e006981f2801a6064200698034801b605f2006d804f801b60dfe006d833e8215a00d307010034c17cc0131) (ReplayFast.packedGroup 3 0x29d0006c0574001b079d0006c001c001b06010006c1094001b03990006c00340621006984c3801a600260069800b801a600160069824e801a608fe0069800d801a6019600698373801a6107a0069849a801a6057a006984dd801a60a3600698034801ae00d6006d817c801b60c6e006d8439801b610ee006d80368023e03de008f818e8023e08da008f82378023e0632008f846a8023e0072008f836c8023e0db6008f84ca8023e0f32008f83d58023e0b6a008f837e8023e0e3a008f80418023e010e008f835f8023e00f2008f80458023e136e008f80f88023e09d6008f80478024e0c0a009382ec8024e0ac608568047c261c011f09350047c1b64011f01550047c0c74011f09950047c236c011f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd8146800360632000d8304800360a66000d818e800360d0e000d80f78003607a6000d8430800361302000d836c800360d92000d83518003602aa000d80a2800360ef2000d83c680036001a006b817f801ae0572006b84a0801ae0582006b8300801ae001e006b800281092001b00130006c1b24001b01450006c1a8c001b028d0006c11d4001b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd84c380036002e000d800580036093a000d803480036124e000d80ae8003608fe000d800d800360196000d837380036107a000d849a80036057a000d814e80036086a) (ReplayFast.packedGroup 0 0x360026))))))
def a9 : List (Nat × Nat) := [(5,0x33818209e), (6,0x2bf833818204f), (13,0x1fe0e1060827c09e00e), (35,0x7403941900c105a82c0152090), (52,0x67030416804f), (60,0x2220800328134092030), (65,0x5f81fc073), (67,0x3f80e406a03301900be04f), (69,0x3b584001fc0be0580280108081)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd821a80036059a000d818c8003603de031c8005c004c001709870005c005c001706e70005c20f40017000b0006c032c001b049d0006c11fc001b09350006c003400370301000dc0bbc00370199000dc0c74003702f7000dc0c6400370029000dc05740037093f000dc025400370039000dc1b6400370995000dc05540037001b0019c11b4006707290019c16a4006706590019c1c7c006700eb0019c0df40067027b008e4006e130e001b80098006e002e001b80058006e093a001b823f8006e0196001b83738006e107a001b849a8006e001a001b81808006e05de001b817b8006e0332001b80148006e127e001b801c8006e0db2001b80aa8006e0036003380ef800ce063a0033818c800ce02ba0033804a800ce0bb600338343800ce132a0033836d800ce10e6003380ec800ce065e003380ea800ce08c60033815e800ce006600698034801b608de006d8395801b606b2006d81a9801b60b52006d81f1801b60cb2006d80b8801b604fe006d8140801b601d6006d841f801b606ba046a8034c004c00d309870034c005c00d3000b0034c127400d3047f0034c032c00d306e70034c20f400d309350034c003400d303010034c0bbc00d302f70034c066400d300290034c24fc00d300390034c1b6400d301550034c006c00d301df0034c0c7400d303190034c057400d300950034c176c00d306870034c265400d3007f0034c118c00d302cd0034c07c400d301d90034c0cbc00d3016d0034c01e400d307a30034c0b5400d300eb0034c201c00d3011d0034c077400d3027b0034c026c00d3017d01be400ce02b200338166800ce03e200338044800ce00d200338488800ce02fe00338356800ce095a048a8014c004c005309870014c005c0053000b0014c12740053047f0014c0034005303010014c0664005302ef0014c0bdc0053001b0014c118c005302cd0014c07c40053031d0014c0c640053093d0014c07640053032f0014c032c005306e70014c20f4005309350014c0af4005309bb0014c146c005301c70014c073c005308d50014c00e4005306d90014c1b6c005309950014c16d4005306fd0014c022c005300790014c00cc005304410014c1b0c005300290036c009c00db00230036c244400db02a70036c11ac00db02d50036c1f0c00db00310036c039c00db04b10217400ce130e0033841e800ce0b6a0033837e800ce0cd2003380ac800ce063200338019801b6006a006d8017801b6085e006d8179801b60916006d823b801b601f6006d812b80dba00d306a70034c1aa400d302350034c08ac0881001b84c38006e0196001b83738006e107a001b824e8006e126a001b84c98006e0216001b84d48027a001b09870006c005c001b000b0006c032c001b06e70006c20f4001b049d0006c24d4001b047f0006c0af4001b001b0006c01a4001b015d0006c01b4001b07290006c0d64001b012d0006c0034010708db0041c182401070095024a40036130e000d800980036002e000d800580036057a000d8065800360dce000d8036800360e52000d81a98003606b2000d80948003607ca000d80ba80036025a000d815c80036107a000d824e80036126a000d823f8003600d2000d849380036001a0083817b8020e10ee0083800d8020e01060087801c8021e015e0087849f8021e03de0087849e8021e0652008781838021e0642008781e88021e13a6008784ea8021e041e008780e88021e0162008784e280eba010709870041c004c010707290041c1b9c010700cb0041c0af4010703590041c04a4010703ef0041c0d4c010702b90041c006c0107083d0041c1274010709350041c249c010708730041c020c010f06370043c0574010f02630043c1b64010f06db0043c1e64010f006b0043c0554010f07ab0043c021c011f01790047c023c012701ef0049c0c740127046f0049c0c64012709950049c1b34012700950049c16a40127057b0049c0d7c012709110049c1964012702510049c05f4012700eb0049c25040127028f0049c0df4012708a1008e4023e059a008f849e8023e133a008f81948023e0632008f822480f4200db00130036c261c00db00170036c002c00db00cb0036c1b9c00db083d0036c127400db09350036c11fc00db00690036c249c00db000d0036c0bdc00db08770036c057400db001b0036c023c00db00390036c01b401270093004bc07bc012f031d004bc0c64012f0995004bc0254012f05db004bc236c012f08a7004bc1244100d009584c38025600260095837f802560cfa08568049c24f4012703290049c1a1c012703d10049c18240891008f84c38023e0026008f800b8023e0016008f80658023e0dce008f841e8023e093a008f849a8023e08fe008f80348023e124e008f80068023e05ee008f843b8023e0036008f849f8023e0d92008f83518023e03de008f80a48023e127a008f81948023e07a2008f823d8023e0892008f846a8023e0f3a008f80018023e0632008f818f8023e0366008f81538023e0cfa008f83ca8023e0372008f807e8023e0e62008f806980d1200db00130036c261c00db00170036c002c00db049d0036c11fc00db001b0036c032c00db06e70036c20f400db09350036c01a400db09270036c003400db02f70036c21cc00db00830036c21dc00db06370036c1b6400db06db0036c1e6400db01590036c1eac00db00870036c01ac00db006d0047c07bc011f031d0047c11b4011f03190047c2654011f06bf0047c2444011f017f0047c1ab4011f048b0047c1bfc0959006d8009801b6130e006d800b801b60016006d824e801b608fe006d8065801b60dce006d841e801b6126a006d8034801b6124e006d8006801b605ee006d8035801b60036006d843b801b60c6e006d83cc801b610e6006d8041801b60db2006d836d801b60f56006d8043801b6057a006d8166801b6127a006d8194801b607a2006d823d801b60892006d835f801b60632006d803c801b61222006d818f801b61336006d839580d4a00d700130035c261c00d706c90035c1d540d45) (ReplayFast.packedGroup 3 0x29806e8070a0037096f000dc00340037000b000dc07ac003704f9000dc1e1400370987000dc25bc003702e9000dc1c0c00370305000dc0b34003701ef000dc0c7400370319000dc10d4003702f7000dc276c0037059d000dc166c003708cf000dc2744003706d9000dc1b6c003706a7000dc01140037005b000dc0704003700dd00e14006612de0019818280066059a001980f780066063a00198310800660322001982a1800660a1a061e800bc25bc002f0987000bc004c002f0305000bc0b34002f01ef000bc0c74002f0319000bc10d4002f02f7000bc0034002f000b000bc0ba4002f0703000bc18741005000d84c38003612de000d800c8003608fe000d816480036093a000d817b80036060a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x29821a800a605ee00298174800a60e0600298409800a60c4200298249800a60b2a00298239800a60b3a002982cd800a60c4a00298408800a609b6002980e0800a600aa) (ReplayFast.packedGroup 0 0x2984c3800a60026002984b7800a6060a00298166800a603de0029818e800a60632))))
def a10 : List (Nat × Nat) := [(5,0x19c0c1), (6,0x33809e00f), (11,0x70033809e01f), (12,0xff070030013e091), (13,0x7f038019c04f), (20,0x700300100011), (53,0xaa812e08800c002200e), (74,0x18881820b104800d006000e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59d002dc14dc00b7050b002dc108400b708d7002dc1c5400b709d7002dc26240e99001b80098006e130e001b80058006e05d2001b83818006e001a001b80198006e05ee001b800b8006e0032001b824e8006e05f2001b843b8006e1026001b82ce8006e0b36001b82d28006e09b6001b800d8016e00b6006d8224801b600d2006d818e801b60c42006d8312801b60b2a006d802a801b608e6006d8217801b61022006d806e811aa00d301ef0034c0f4c00d30329049e4016e130e005b80098016e05d2005b83818016e05ee005b824e8016e05f2005b84098016e09ba005b826d8016e12e2005b815e8016e0b3a005b82cd8016e0632005b82f18016e11d6005b818e8016e0556005b801c8016e03de005b84218016e127a005b84eb8016e1312005b81908016e060e005b80318016e009a005b818d8016e01ba02fc800dc261c00370013000dc002c003702e9000dc1c0c00370033000dc0bdc00370017000dc00640037049d000dc0be400370813000dc137400370971000dc003400370877000dc0af40037059d000dc1a6400370537000dc142c0037084b000dc235c0037052d000dc1c540037084d000dc0d4c003704cb000dc0efc00370359000dc0c7400370175000dc0c7c003702ff000dc05cc003701ef000dc12ac0037007b000d400ce0026003384c3800ce002e0033800c800ce057a00338006800ce001600338174800ce0e060033814e800ce05c20033821a800ce058a0033818c800ce0bc60033818e800ce03de00338166800ce127a0033828b800ce123e003380198016e0652005b81e98016e12f2005b84308016e13ae005b84c48016e11d6005b81908016e060e005b805b81efa006700130019c261c0067000b0019c0ba4006704350019c0034006702e10019c0c640067031d0019c07bc006702cd0019c145c0067091f0019c24f4006705e30019c0064006700170019c0b14006702bd0019c1c0c0067059d0019c1a640067084b0019c235c0067052d0019c1c54006703530019c275c006704cb0019c2624006703bf0019c0d64006701750019c1f04006702c10019c241c006703070019c0bc4006701730019c01ec006706750019c245411d50019800980066130e0019800680066001600198174800660e060019800c800ce0066005b817b8016e05f2005b83cb8016e10ee005b80348016e00b6006d8165801b60a2a04e68034c004c00d309870034c006400d3000b0034c003400d300330034c0be400d302f70034c0ba400d307030034c181c09f9005b80098016e130e005b80058016e001a005b800c8016e0066005b817b8016e05d2005b83818016e05f2005b84098016e09b6005b82d28016e002e005b84ba8016e10ee005b80bb8016e0d56005b82cd8016e047e005b802d801a60892006981fc801a60956006982ca801a608120069818e801a608e600698312801a610220069802a814f200b70987002dc004c00b702e9002dc1c0c00b70033002dc0bdc00b702f9002dc204c00b704dd002dc25c400b70805002dc169400b70317002dc0c3c00b704db002dc18dc00b7076d002dc167400b7059b002dc0c6400b708eb002dc0c7400b70039002dc1f2400b701ef002dc1b2400b706a3002dc210c00b70469002dc24f400b70145002dc22ec00b702fd002dc037400b7031b002dc018c00b70057002dc0c8400b704d1002dc1dd400b707f7002dc053400b702a7002dc0bd400b700df002dc07ec00b7036d002dc059c0da500338009800ce130e003382cd800ce047e00338174800ce0e060033814e800ce05c20033821a800ce07f60033818c800ce063a003380f7800ce059a00338416800ce07920033828b800ce00de08ea800cc004c00330987000cc00340033000b000cc0ba400330703000cc0064006702f70019c00cc00b70607002dc0fe400b702cb002dc06a400b701ad002dc0c6400b7091f002dc1f1c00b7031d002dc0f4c10bd003384c3800ce00260033800c800ce05ee0033800b800ce001a00338005800ce05d200338381800ce0066005b83408016e0596005b84018016e09ce005b820f8145a006709870019c004c006700170019c1a64006702b50019c0064006702f70019c1c940067000d0019c002c006702e90019c1c0c006709750019c0114006703590019c0d4c00670033002dc05cc00b70175002dc121c00b70449002dc0fe400b704ab002dc1e1c00b704cb002dc0f1c00b70803002dc26d400b7046d002dc11bc00b704e7002dc1bd400b701f1002dc25ec00b70675002dc244c00b7090b002dc243400b70091003e40116130e004581528011611de018a8019c004c006709870019c0c640067000b0019c005c006709750019c1a64006702b50019c0064006702f70019c1c940067000d0019c00cc008b02ff0022c0efc008b02410022c090c008b02470022c0924008b06c701b3400ce130e00338009800ce056a0033834c800ce06a60033818c800ce063a003380f7800ce127a00338174800ce0e060033800d800ce00ea003384b8800ce0996003381e3800ce078a00338183800ce0f820033833a8244a00370013000dc261c00370319000dc0c74003701ef000dc0b34003702e9000dc247c00370703000dc23ac0037024d000dc1afc0037099b048a40066130e0019800980066002e0019839280066001a001980058006605d20019838180066053a0019817080066086a001981fd800660a260019818c800660bc6001983ad80066063a001980f780066059a0019828b8006612fa0019848f80066056a0019834c800660f0e001982658241a002f0987000bc004c002f096f000bc0034002f000b000bc0ba4002f0703000bc1674002f0305000bc0b34002f01ef000bc0c74002f0319000bc1884002f0435000bc0bdc002f0017000cc0fe40033001b000cc0b0c0033084b000cc00640067019d0019c148c006708130019c00a4006701870019c1a0c006706770019c13ec006705b90019c07a4006701e70019c135c006701330019c0594006707670019c1d240c3d) (ReplayFast.packedGroup 3 0x2f7000dc0be400370813000dc1e5c00370637000dc21dc0037001b002dc061c00b70681002dc1a1400b70687002dc016c00d308f70034c236c00d303290034c078c00d300690036c0c7400db03190036c124c00db06210036c148c00db084f0036c165400db03c70036c11cc00db06fd0036c1cac00db07290036c11bc00db046d0036c1f5400db008d0036c020400db00390036c1b6400db06db0036c1e6400db01550036c1eac00db060d0036c01dc00db006d0037c11ac00df00dd0037c1da400df01c50037c051400df00310037c1ae400df07770153401b6130e006d836d801b60db2006d83b8801b6004a006d8352801b603f202a6802dc261c00b70681002dc0af400b702e9002dc1c0c00b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1781748005e0e06001783928005e008a001783c38005e078e001781e28005e131a001780e38005e03b6001780ee8005e0cea0017848a8005e09b60017826e8005e00ce00178029810ca001b00130006c261c001b000b0006c166c001b023f0006c0ba4001b07030006c1674001b000d000bc005c00330019000dc0af40037049d000dc00cc0037) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17834c8005e056a001780058005e031e001782318005e059a0017828b8005e06020017818e8005e09260017818c8005e05de0017817b8005e0b36001782ce8005e0baa) (ReplayFast.packedGroup 0 0x5e130e001784b78005e0026001780068005e03ae))))))
def a11 : List (Nat × Nat) := [(6,0x19c04f), (11,0x7f833813c091)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x191000cc0c14003302cd000cc07bc0033031d000cc143c00330319000cc003c003301ab000cc0b9c00330717000cc0adc00330697000cc006c00330019001ec00f400d3087d0034c01a400db05990036c181400db033b0036c16e400db06290036c025400db03610036c0b5c00db08210036c1a6c00db034d0036c0bac00db04bf01a5401a6130e006984b7801a6001600698009801a603220069843e801a6060a00698166801a603de0069818e801a60a1e006980ce801a6035600698173801a60e2e0069834b801a6023600698088801a6007e00698240801a60c2e0069816b801a60caa0069833681a6a007b000b001ec261c007b096f001ec003c007b01ab001ec0b9c007b0019001ec006c007b0191001ec0c14007b02cd001ec07bc007b031d001ec143c007b019d001ec0c64007b04df001ec07cc007b0717001ec0adc007b0697001ec0724007b003d0034c011400d305990034c181400d3006b0034c00cc00d307f10034c0cec00d300950034c0a1400d306290034c0d8400d308210034c238400d303470034c244400d300f30034c05fc00d301c30034c1a6c00d3078b0034c1c1c036900198005800660026001984b780066130e001980c880066060a001981668006603de0019818e800660a1e001980ce8006606320019821a8006609be001980f9800660e2e0019815b800660d2e00198334800660dfa00198397800660e6a001980e98006603920019846a8006600720019803c800660032006982cc801a60676006982dc801a60c5200698142801a611c200698488801a60dea006980f4801a6116a006983fb822ba00370987000dc004c0037096f000dc002c00370191000dc0c14003702cd000dc07bc0037031d000dc143c0037019d000dc0c6400370435000dc003c003701ab000dc0b9c00370717000dc0adc00370697000dc006c00d3005b0034c00f400d3087d0034c074c00d3003f0034c00e400d306170034c1ef400d307fd0034c195400d304530034c06d400d306ff0034c0dc400d3071f0034c1a6c00d3012303a9400fe0016003f84b7800fe060a003f8166800fe03de003f818e800fe0e2e003f815b800fe0d2e003f8019800fe007e0069816b801a603760069837f801a60cda069a801ec261c007b096f001ec06ac007b02e7001ec0724007b0045001e4016e0016005b84c38016e0026005b82878016e0632005b834b8016e0b32005b83028016e0676005b804a8016e0ac6005b82b58215a008b00130022c261c008b096f0022c002c008b01910022c0c14008b02cd0022c07bc008b031d0022c143c008b019d0022c0c64008b04350022c06ac008b02e70022c1c5c008b02b70022c00e4008b06170022c1b24008b08d50022c1e74008b09550022c000c008b01d30022c06d4008b01bb0022c0bd4008b08290022c1cc4008b07d10022c049c008b07070022c1a74089d003d8005800f612de003d80e4800f60322003d8182800f6059a003d80f7800f6063a003d8287800f6033a003d838b800f6056e003d834b800f6007e003d80dd800f60dfe003d8019800f60cda003c8019c002c006709870019c0adc006706970019c16c4006704810019c0414115d001b80058006e12de001b84c38006e0026001b80c88006e060a001b81668006e03de001b818e8006e0a1e001b80ce8006e0632001b821a8006e0cd2001b837e8006e0e5e001b839a8006e03a6001b80e48006e11aa001b801c8006e00f2001b800c8006e0bf6001b82fc8006e0c0a0856800cc002c00330987000cc25bc003306db000cc0564003301c9000cc064400330305000cc0b34003301ef000cc0c740033050f000cc0674003301e5000cc0cbc003304df000cc1c5c003302b7000cc1a5c0033003f000cc00f4003301bb000cc16c4003307a3000cc22bc0033063900da4003e12de000f80058003e0026000f84c38003e05ee000f814e8003e05c2000f821a8003e07f6000f818c8003e063a000f80f78003e059a000f849e8003e060a000f800c8003e0a02000f81948003e0036000f83d98003e08ca000f83d78003e0db2000f80aa8003e0066000f81328003e04c6000f80ae8003e051a000f83048003e08ea000f843d8003e0582000f800a8003e0d92000f83518003e0fc2000f80a28003e001e004581888011608e2004581cc80116000a0600800ac004c002b00150022c02cc0f25003384b7800ce0016003384c3800ce086a0033818c800ce063a003380f7800ce059a00338182800ce0e4e0033815f800ce0dce0033849e800ce05c20033814e800ce055e003382e0800ce1066003381e2800ce099600338178800ce060e00338190800ce0f820033833a8238a0037000b000dc052c0037092d025e4006612de00198005800660026001984c38006605ee0019821a8006606320019818e8006603de0019816680066060a00198393800660dce001981fd8006605c20019814e800660e2e00198417800660f660019823280066002e0019806680066019e00198157800660552001983048006608ea0019843d8006602360019808880066058200198240800660bd2001982978006605b200198188800660fc20019801c81f92002f096f000bc002c002f0717000bc10d4002f0319000bc0c74002f01ef000bc0b34002f0305000bc1c9c002f06e7000bc0b84002f07cd000bc173c0ec1000d80b78002e001a000b84b78002e03ae000b81778002e0032000b817c8002e093a000b84c38002e001a000b81778002e0032000b817c8002e0016001780c78005e08c6001781668005e0a2e001781808005e063a001782cd8005e0b3a001782ea8005e05d2001783818005e034e0017800b8006e03be001b825c821d200330987000cc004c0033000b000cc166c0033059d000cc0034003305d5000cc0c040033031d000cc124c00330319000cc165400330473000cc063c00330463000cc0b3400330517000cc0bbc003302f7000cc0ba400330703000cc204c00330625000cc2044003304db000cc11ac00330055000cc0374085d) (ReplayFast.packedGroup 3 0x5cb0034c171c00d3038b0034c0f8400d303970034c0954058d003d8005800f6130e003d8009800f6063a003d80f7800f6127a003d8393800f6107a003d815b800f6055e003d8419800f61376003d82df800f613ae003d800b800f6060e003d817f800f6063e003d83e0800f605f2003d833a800f6122208d4800dc261c0037062d000dc0b9c07f5001980058006612de0019800980066130e0019838b80066056e0019834b80066001e00198182800660322001980d580066059a001981738006603de0019818e8006606320019828780066033a0019800c8006e04ca001b81318006e02ba001b849f8006e12a6001b81a58006e012a001b801c8006e00fe05b0800cc261c0033096f000cc002c0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x987002ec004c00bb083d002ec1b6400bb06db002ec056400bb05cd002ec215c00bb005d017e401b60016006d838b801b60d2e006d815b801b60712006d8132801b600d2006d8393801b6081a006d82b6801b607be006d824780d5200d3096f0034c002c00d307270034c1c5c00d302b70034c1a5c00d309ad0034c16bc00d307610034c0d4c00d3) (ReplayFast.packedGroup 0 0x2ec002c00bb))))
def a12 : List (Nat × Nat) := [(5,0xce), (6,0x4f), (7,0x5550608278100030), (10,0x1ac422208003f815003e00e), (11,0x2bf83fc1820a0), (12,0x1fe0e00608278100030), (13,0x2aa027812000f), (25,0x65e2aa04b81fe0e4068030406000e), (30,0x32f83fc1c20c105a0240100030), (31,0xaa812e07f83801a00c9060810406000e), (34,0x55409783fc1c00d00608278092030), (45,0x65e07f83041680a0042010006000e), (46,0x6b109703fc1c20c105b02c015009003200d006000e), (52,0x1fe0e1064030414009c), (54,0x3fc1c20c806082f816e0b5)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15808c800560236001580aa80056002a00218010801a60366006984a0801a60e3e0069805e801a606fa0069817a801a604ee00698012801a6053202fc8010c261c004300230010c008400d309c50034c0a9c00d301f9035040146130e0051800580146002600518016801460dce0051800480146110e0051818f80146007a005180078014600320051847b801460a0e0051800d80146063a005180f780146127a0051819480146125a005183b68014610e600518027801460c12005184c2801460ffa005183c98014603660051838f802120013000b0004c261c001300130004c00f40013000f0004c0064001308f70004c00b4001305070004c006c0013031d0004c07bc0013093d0004c0ca40013092d0004c1db4001308730004c013c001306090004c1c9c001302bf0004c0bfc001300090028c00e400a309850028c1e7400a306c90028c1e4c00a301b30028c051400a300030028c193c00a302a70028c0bd400a305ad0028c1e5400a302530028c0e6403710009800580026130e0009800980026007a000980078002600320009847b80026005a000982838002600360009818e8002603de0009849e80026065200098496800260eda0009843980026009e000983048002605fe0009802880026022e0009808d800260e4e0009815f800260db20009827f8002600d6000980aa80026002a0009804080026041200098106800260012006980d9801a6128a00698176801a60b5a00698034801b6111a006d8447801b608a6006d8179801b60496006d83ca801b6073201b88034c261c00d306db0034c056400d302650034c0c7400d301ef0034c0c7c00d304b70034c01e400d3005b0034c06e400d300d301a14016e130e005b836d8016e07e6005b81978016e059a005b80f88016e005e005b83af81102001306bd0004c00240d75005184c38014600260051800580146007a005180078014600320051847b80146005a005182838014600360051818e8014603de0051849e80146065200518496801460eda0051843980146009e00518304801460e4e0051815f801460dce005181a980146133e005184c28014600d6005182e9801460f3a00518432801460d92005183c980146015e0051818f80146028a00518001801460366005181f180146025e0051817a801460c9e00518284801460b5a005180dc8014604a603988027c004c009f04490027c1e4c07f1003d84c3800f60016003d8009800f60032003d818e800f603de003d849e800f60652003d8007800f611ee003d8016800f60a0e003d800d800f60e4e003d815f800f60dce003d8157800f61066003d84dd800f60b7e003d81e2800f6060e003d817f800f60f82003d833a800f6123a003d8489800f61222003d8487800f600d6003d80cd800f60f2601928016c261c005b000b0016c25bc005b00190016c23dc005b000f0016c0c14005b04df0016c06ac005b01eb0016c0b34005b09b70016c0b9c005b04bb0016c07bc005b031d0016c0c64005b04350016c028c005b07010016c1cdc005b04590016c24ac005b09690016c15cc005b02ad0016c1eec005b05df0016c1dcc005b06050016c0724005b03830016c06d4005b01d30016c06ec005b01450016c013c104d0019800580066130e0019800980066001e0019834b800660032002d841e800b60a0e002d800d800b6007a002d818c800b608fa002d8409800b600b6002d8132800b602ba002d804a800b60bb6002d802e800b600ee002d8028800b6005a0069849e807ba00bb000b002ec261c00bb0013002ec20f400bb0507002ec057400bb0095002ec099400bb0315002ec0c3c00bb0475002ec11f400bb0727002ec1c5c00bb0697002ec01a400bb002d002ec044400bb01ef002ec1df400bb077f002ec120400bb006d002ec1e9c00bb0179002ec141400bb005d003dc0b5400f70039032b4016e130e005b80058016e0e4e005b841e8016e0e2e005b815b8016e0d2e005b81578016e1066005b828e8016e135a005b84eb8016e00b6007b81a9801ee0ff6007b82e380f7a007b000b001ec004c007b0987001ec003c007b0019001ec20f4007b0507001ec006c007b0717001ec0adc007b0697001ec0c74007b01ef001ec24f4007b003d003dc057400f70927003dc204c00f7076d003dc01bc00f70887003dc1ee400f7031f003dc171400f70051003dc166400f70609003dc09d400f70279003dc09dc00f70273003dc0c5400f70435003dc112400f703f9003dc025400f70547003dc0c3c00f70303003dc028c00f707c1003dc11d400f70217003dc214400f704d1003dc00e400f70911003dc1b6400f706db003dc05f400f70419003dc07f4054d00518005801460026005184c38014604ca0051803b80146056e0051838b801460d2e0051841e801460f7200518443801460b8a00518259801460e4e0051808d8014602220051808b801460232005181c4801460902005181ef8014607b2005181ea8014605ae005184618014606aa005181cb80146094a0051809680146024a0051826c80146060e0051814b8014600a2007b8473806c200ef0987003bc002c00ef02b7003bc1c5c00ef083d003bc1ee400ef0697003bc221c00ef05c5003bc1c9c00ef09ad003bc1fcc00ef05cb003bc16cc00ef012d003bc042400ef033901c5401be0016006f8009801be130e006f841e801be0a0e006f8493801be02ba006f8131801be063a006f80f7801be0036006f817f801be00de007782cc801de0c120077813b801de04e60077818a801de086a007781fc801de012a00778187801de08ea007782ee801de00720077836c801de0db6007780aa801de02b2007782e6801de10ae00778324801de06fe00778122814e200df000b0037c261c00df00130037c099400df00690037c20f400df05070037c249c00df015d0037c1c9c00df07170037c1a5c00df011b0037c044400df077d0037c1dfc00df04810037c05e400df006d0037c1e9c00df05050037c017400df00390037c212400df079d0037c0bec08e9) (ReplayFast.packedGroup 3 0x21800980086130e0021823680086127e0021801c800860d7a002183ef800860f16002181dc810ba002b000b000ac261c002b0013000ac1c9c002b02bf000ac1b9c002b08f7000ac0abc002b0833000ac26ec002b05bf000ac0f14002b046d000ac11bc002b0483000ac2354002b06f5000ac2444002b0675000ac25ec002b01ed000ac07c409d100098009800260016000984c380026001e0009800c8002611ee00098016800260a0e0009800d800260dce0009818e8002603de0009849e8002606520009801e8002604c600098496800260eda0009843980026009e000983048002600120015844380056063e0015802880056011a0015801c80056133e0015836c800560db60015827f800560222))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2180aa800860dce002180ae80086012a002182ed8008604c60021839380086057e002184d68008606a60021803f800860ea200218176800860b5a002180108014605aa0051807580146007a005181228014606e20051829c8014604fa005181998014606b600518446815ba007b0013001ec261c007b047d001ec114c007b0649001ec092c0731) (ReplayFast.packedGroup 1 0x860026002184c3800860016002182838008606320021823e80086127e0021801c800860db2))))
def a13 : List (Nat × Nat) := [(4,0x65f0608278100030), (10,0x34e15f81fc0e106082d012008002f80c003e011), (12,0xff0608278100030), (16,0x1a70cbc55407083201820b5050021006000e), (22,0xe00608278100030), (30,0xc440c105a82a414c090047822810800e), (39,0x35898882fc11e04f02000fe00e), (45,0x1ac4aa812e03200c005a00e), (46,0xc4455407f83841900c105a810406000e), (55,0x65f2aa03fc1c20c806082d413c030), (59,0x1fe0e1064830414009c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23818f8008e028a002380018008e06260023822e8008e054e0023817a8008e0f2a002381298008e061a0023844b8149a003f0013000fc261c003f000b000fc204c003f04dd000fc0584003f05a5000fc136c003f02cd000fc07c4003f01f3000fc1c5c003f06d9000fc1b6c003f08eb000fc01ac003f0155000fc007c004700230016c122c005b05270016c1a3c1015002384c38008e0db60023802d8008e006e0023835f82442003f000d000fc004c003f000b000fc261c003f0781000fc1c5c003f059b000fc08fc003f032f000fc215c003f02d5000fc149c003f06bd000fc008c003f0911000fc08c4059d001b80068006e0016001b80098006e0f02001b82ce8006e0b36001b81748006e05f2001b823e8006e0c4e001b818b8006e061e001b823a8006e0036001f801d8007e00ea001f84658007e09b6001f826e8007e09a2001f81028007e00ae001f814f8007e0636001f80258007e01ba02fc800dc00340037000b000dc261c00370781000dc11f400370699000dc1c5c00370727000dc166c0037023f000dc0cbc003706db000dc006c003f0195000fc007c005b02850016c251c005b07070016c065c005b07530016c1a3c0d35001f80068007e0016001f84c38007e0f02001f834c8007e0e2e001f83938007e0902001f82938007e032e001f83d28007e0056040a800dc004c00370987000dc16740037059b000dc1e3c0037078b000dc0bf4003700dd018d4004612de00118005800460012001180c88004603560011801480046033a0011800d80046056e0011838b8004608be0010800dc25bc00370987000dc0c14003702cd000dc07bc0037031d000dc1884003704df000dc26dc00370329000dc12ec10e9001184b780046130e00118005800460026001180e480046060a001181668004603de0011818e80046063200118004800460c4200118249800460b2a001182398004603220011801480046033a0011822c800460e6e0011800a8004603560011817380046056e0011838b800460b5a0011822e80046072a001181ba80046050a001181438004608060011800d8004600760011803a8004609c20011847a8004609b6001180dd8004602ca001182a8800460ee6001183a98004607e2001182718004607ba0011819980046042e0011817980046049e001182688004606ca001180088007e04e20326800dc002c00370987000dc004c0037096f000dc064400370009000dc00a40037019d000dc1164003702b7000dc1cdc00370717000dc1174003701d3000dc16b400370285000dc0c14003702cd000dc07bc0037031d000dc0c6400370621000dc124c00370595000dc11cc00370015000dc06ac003702e7000dc137c003701f3000dc166c0037023f000dc0cbc003706db000dc251c003701bb000dc154400370753000dc006c003f06e3000fc1a44003f06e5000fc07a4003f08df000fc2384003f06f5000fc0d24003f0915000fc0354003f04e500da4006e0016001b84b78006e0322001b815b8006e0b5a001b81428006e0ea6001b80ac8006e0e2e001b81828006e059a001b80f78006e063a001b83108006e0632001b82ce8006e1036001b834d8006e106e001b81448006e0386001b807880d02002b096f000ac0034002b0987000ac004c002b000b000ac0024002b059d000ac166c002b02f7000ac0a74002b02e1000ac0c24002b0435000ac0fec002b0473000ac0c64002b05e3000ac189c002b031d000ac0c5c002b01ef000ac0c3c002b02cd000ac24f4002b0475000ac0c14002b0781000ac272c002b0465000ac0064002b06d9000ac23ac002b0155000ac01c4002b07ad000ac0ca4002b06c9000ac1c5c002b0699000ac005400370145000dc0bfc00370887000dc0c7c003707e1000dc1ec40037030d000dc0c4c0037089702904006600260019821a800660bc6001982ce800660b360019831380066062e001981878006608ea001981748006600720019803a800660eca001983518006609b60019810380a7a002b096f000ac261c002b0013000ac0b84002b0435000ac178c002b0319000ac0c74002b01ef000ac0b34002b0305000ac003c002b059d000ac166c002b0627000ac0c5c002b030f000ac11d4002b06db000ac23ac002b0073000ac01c4002b06c9000ac1a8c002b0007000ac000c002b01f9000ac0c94002b029f000ac10a4002b025f000ac080c002b08b7000ac134c002b04d1000ac085c06f5000f80058003e0d32000f838b8003e0e4e000f815f8003e135a000f82d78003e1312000f82e38003e07da000f82d98003e0712000f84598003e01c603388004c261c001300130004c002c0013000f0004c0064001308f70004c00b4001306e70004c141c0013001b0004c0024002b0319000ac10d4002b0449000ac0fe4002b047d000ac028c002b0501000ac07bc002b0015000fc098c003f015d000fc0fdc003f093f000fc0254003f0473000fc00e4003f05db000fc1b64003f0155000fc0084003f003d000fc0444003f0117000fc0464003f001f0028c0b5400a309410028c1c7c00a307e70028c0df400a3046b0028c09dc0531001f84c38007e0db2001f800f8014610ba046a801ec002c007b0987001ec004c007b06e7001ec221c007b06db001ec0564007b06d9001ec0554007b0507001ec0c64007b015d001ec0254007b0727001ec0afc007b09ad001ec0d4c007b007f001ec04a4007b0751001ec14c4007b03ed001ec0f84007b088b001ec0e5c007b044f001ec0494007b038f001ec2504007b071b042b400860026002184c3800860016002182838008606320021823e80086127e0021801c800860db6002180ac800860db2002180aa800860dce002180ae80086012a002182ed8008604c60021839380086057e00218010800f60222003d808b800f60232003d83ff800f6085e003d8028800f605aa003d84a2800f60b5a003d801e801a6048a0069812c801a60a720069816d801a604ee037e8028c004c00a309870028c11b400a306bd0028c21740fbd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x230012c006c004b08870012c1c5c004b02bf0012c1ee4004b05c50012c0c74004b01ef0012c272c004b07270012c1674004b059b0012c0ba4004b02f90012c066c004b01930012c11f4004b03030012c189c004b03170012c0c3c004b04750012c0094005b003b0016c01d4005b04db0016c1374005b08cb0016c18ac005b04d10016c1484005b066d0016c0814005b00570016c0b5c005b069b0016c0a7c005b031b0016c1a3c005b00dd01e0400960026002584c3800960b3a002582cd8009605d20025836c800960db6002584758009600e6002584a580096042e002582688009603fa0025802c80096054e0025818d80096004a002d806e80bf2004700130011c261c0047059d0011c166c004703190011c124c0047047d0011c1654004708130011c1894004704730011c136c004700550011c20440047042f0011c037408d5001f80058007e130e001f80098007e0022001f83938007e002a001f80048007e0ff2001f84b88007e0316001f84768007e0896001f84098007e05be001f80c68007e0df20188800dc002c0037000d000dc0c74003701ef000dc0b34003701f1000dc07cc00370011000dc005400370009000dc1e04003709cb000dc007c0037001b00c94007e001a001f84c38007e0026001f80058007e0f02001f817f8007e063a001f80f78007e0e2e001f83938007e057e001f84098007e0b4a001f818b8007e003e0023801c8008e0f92002382e98008e0d92002383ce8008e08e6) (ReplayFast.packedGroup 1 0x12c0034004b00130012c002c004b00110012c1a64004b001f0012c0024004b00150012c1e04004b))))
def a14 : List (Nat × Nat) := [(4,0x608278100030), (7,0xff07082d0140084), (8,0x700278100030), (10,0x2aa8278100030), (12,0x15fc25e0c004000c002200e), (13,0x32f83fc1900b404f0210100030), (15,0x4f0214100030), (16,0xd3865e2aa03841900c105a821006000e), (17,0x1978aa80c005a0240100030), (18,0x1fe0b404f0200060010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x381738000e0006001984298006603d60019849582592000709870001c002c000700110001c004c0007096f0001c0024000702cb0001c0c14000702cd0001c07bc0007031d0001c0c64000704350001c0bdc000702e70001c0054000706810001c1074000701870001c143c0007019d0001c000c0033093f000cc072400330039000c4005600220015800580056001a00158004800560d020015820e800560596001580c380056002a001b815f8006e0e4e001b81578006e1066001b83c08006e1396001b81e28006e001e001b800d80076127a001d84db8007603de001d80f880076063a001d818c80076086a001d817b800760146001d8274800760906001d8345807b200370307000dc1a240651001584c3800560026001580088005612de001580058005600120015834080056083a0015816580056030e0015818280056059a001580f780056063a0015818c80056086a0015817b8005605ce0015800a8006e033a001b80518006e02ee001b825d8006e0e2e001b80018006e0392001b839a8006e10fa001b80e98006e0032001b801c8006e0c2e001b83fe8006e0f7a001b832a8006e036a001b82298006e0e3e001b83e88006e06e2001b809181d4a0033000b000cc004400330987000cc25bc00330735000cc1c5c00330305000cc0b34003301ef000cc0c7400330319000cc10d4003302f7000cc137c003301f3000cc07940033032f000cc00fc003306d9000cc1b6c00330033000cc1814003302d7000cc02540033089f000cc1a6c003302cf000cc19b40033002f00dd4000e130e000380088000e0026000380058000e12de000380048000e0596000381828000e059a000380f78000e063a0003818c8000e086a0003817b8000e05ce000380518000e0976000380ce8000e00060019801c80066008a001982e9800660e5e01d28001c004c0007096f0001c002c000709870001c0044000700090001c0b2c000703050001c0b34000701ef0001c0c74000703190001c10d4000702f70001c0b9c000700a30001c12ec000707170001c05dc0007019d0001c137c000701f30001c07940007032f0001c1a14000701870001c01ac000706d90001c1b6c0007008d0001c000c003303e9000cc087400330845000cc10340033077b000cc074c003301c1000cc0a9c0033072f000cc009c00330035000cc0b3c0065000380058000e12de000380088000e0026000384c38000e0e2e000380bb8000e060a000381668000e03de0003818e8000e06320003821a8000e05ee000383408000e030e000382788000e09da000382598000e0422000381098000e0386000383ec8000e00620003800180a9a002b0011000ac25bc002b000b000ac261c002b0305000ac0b34002b01ef000ac0c74002b0319000ac0024002b0681000ac1074002b02cb000ac143c002b0853000ac12ec002b060504b44004612de0011800580046130e00118378800460e0600118376800460d5e001183918004605d2001182cb800460b320011820e8004600220015839b8005608b2001584498005601b6001584ad800560c12001584518005612d60015824580056118205448008c261c0023096f0008c1c0c002302e90008c1bb40023001d00ce400260016000984c3800260026000980048004605d2001182cd80046047e0011819780046002a0011800880066057e0019839380066003e0019800d80066003200258310800960bc60025818e80096086a002582248009607f2002580f7800960a020025817380096127a002580518009606520025822c8009610aa05ac800cc003400330013000cc002c00330987000cc006c0033001f000cc004400330727000cc0afc00330015000cc00240033059d000cc166c00330781000cc272c00330023000cc0c74003301ef000cc24f400330329000cc009400330813000cc1db400330873000cc136c003304dd000cc16940033004f000cc058400330317000cc23ac0033030f000cc00e4003307c9000cc0064005b04750016c11a4005b06c90016c11cc005b01450016c00b4006f02ff001bc2224006f031f001bc1ec4006f07e1001bc1ef4006f0313001bc0c34006f02f5001bc1c7c006f068f001bc1dd4006f035b001bc0a44006f0057001bc10ec006f031b001bc0dcc006f00dd001bc048c0d19002d8009800b6130e002d8005800b61026002d8475800b60072002d8351800b60292002d83e4800b608e6002d8364800b60032002d826d800b602ca002d83b6800b60b3a002d82cd800b611aa002d83ce800b60006002d818f800b60626002d8153800b6028e002d83ca800b603ee002d8186800b609a2002d8398800b60d1e002d83a2800b606de002d81a2800b605fa002d806a800b601ba002d83a8800b60b0207408012c0034004b000b0012c004c004b09870012c006c004b00090012c0054004b00110012c007c004b07810012c008c004b031d0012c07bc004b093d0012c0ca4004b09cb0012c066c004b01930012c11f4004b07af0012c1eb411d5001b84c38006e0026001b84b78006e0016001b800f8006e0022001b800a8006e0012001b800d800960a1600258250800961026002583b08009608b20928800dc00340037000b000dc004c00370987000dc004400370699000dc1c5c0037001f000dc0afc00370015000dc002400370781000dc272c00370023000dc0c740037001b0012c07bc004b08870012c1ee4004b031f0012c1714004b00250016c204c005b076d0016c1694005b03170016c00dc005b08eb0016c10d4005b03f90016c00b4014500378009800de130e00378005800de061e0037823a800de0d320037838b800de0e4e0037801c800de0f92003783d8800de0fc200378239800de062600378186800de0e3e00378347800de0a420037833681a6a005b09870016c004c005b05a50016c1374005b04db0016c0fa4005b059b0016c1b64005b06db0016c23ac005b00430016c0154005b04490016c14f4005b03030016c0104005b02170016c1344005b02050016c07f40725) (ReplayFast.packedGroup 3 0x1d800c800760f66001d800a8007602ba001d800d80076012a001d815f800760e2e001d8393800761112001d8230800760b8a001d825980076002e001d817b800760db2001d836d8007602aa001d80ac800760b9a001d842b800760916001d84a2800760f4a001d8015800760b6201bc800dc002c00370265000dc01dc00370681000dc107400370717000dc1c9c003702bf000dc1184003705cf00534005e086a0017800b8006e0c12001b80888029a0033000b000cc1c0400330641000cc03440bed000380088000e12de000380098000e130e000380058000e002a000380048000e0596000380c38000e060a0003826f8000e059a000384db8000e03de0003818e8000e06320003821a8000e05ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11000dc004c00370987000dc002400370015000dc000c00370017000dc0bdc00370187000dc1a040037041d000dc006400370727000dc01bc00370889000dc0c7c0037001b000fc0c54003f030f000fc11d4003f001d000fc00e410a1001d8005800760026001d800880076130e001d8004800760596001d80c3800760d02001d820e800760006) (ReplayFast.packedGroup 0 0xdc002c0037))))
def a15 : List (Nat × Nat) := [(1,0x38018209e), (4,0x278100030), (8,0x31), (10,0x30416809e), (11,0xafe0ff070830416a081), (12,0x2000ff0708304122084), (13,0x32f83fc18209e), (14,0x12e07f832418209e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58463800160d92000584a78001605ee0005835180016028a000580e48001612a2000580da8001600920005840f80016000a0015826c8005600be04328007c0024001f000b0007c115c0001000980038002611ee09868003c0004000f000b0003c25bc000f00070004c099c001304570004c0024001f059b0007c1674001f00d90007c036c001f061f0007c12840ec10009800180026130e000980008002612de0009800580026002600098008800260e2e000980038002604ce0009822b800260f720009847c800260d2e0009808580026098600098494800260efa0009823c800260dfa0009838e800260e5e000984b180026060a000980e4800260a5e0009802380026093e00098166800260376000980da8002603d2000980f7800260fd6000983e7800260d7a0009834180026122205e68003c25bc000f00010003c002c000f00130003c1c5c000f05410003c212c000f02610003c0b84000f01910003c106c000f02f70003c1274000f04a300c44000e00020003815d8002a000300110000c261c0003000b0000c0024000301870000c000c000302e90000c1ea4000306870000c003c000300010003c1e14000f08f70003c236c000f08a70003c0ca4000f07270003c0f1c000f093d0003c07bc000f0007000ac11b4002b0889000ac04b4002b02e5000ac0d54002b02b3000ac0f94002b0269000ac048405c5000780068001e0016000784c38001e0022000780098001e0012000780018001e05d2000783438001e001e000780008001e06520007849e8001e03de0007818e8001e06320007821a8001e05ee000782498001e05960007847b8001e0f0a000783c08001e12ce000784e58001e1242000782998001e114e0007846d8001e0f52000783428001e0bc2000780468001e00720007836c8001e000e001581f480056108a00158095800560eae046e8003c0034000f000b0003c261c000f00110003c004c000f00030003c0024000f02e90003c1a1c000f000f0003c0004000f03290003c24f4000f01ef0003c0c74000f04930003c0c64000f05950003c11cc000f02cb0003c23dc000f07850003c1e04000f09670003c272c000f09210003c061c000f07270003c1ea4000f08db0003c0f1c000f05170003c229c000f06810003c1134000f04ed0003c0f94000f02110003c084c000f03550003c1f64000f026b0003c001c0645000f80088003e0006000f80048003e04ce000f83108003e0a2e000f818e8003e059a01ee8000c002c000300110000c261c000300130000c1c5c000300090000c000c000302e90000c19dc000306830000c1ea4000302cb0000c1a04000301870000c0054000307270000c147c000305170000c10e4000309cb0000c0b34000309210000c07bc0003031d0000c0c64000304930000c10d4000305950000c13ec000302f70000c028c000304730000c204c0003076d0000c135c0003000f0000c2224000304610000c11bc000305c50000c1f54000304e30000c1c14000302110000c085c000304d10000c0814000301fd0000c0b4c000302a70000c00040aa9000f80098003e0022000f84c38003e0016000f80018003e0012000f83408003e002a000f828f8003e0a2e000f81668003e03de000f818e8003e0632000f827d8003e05d2000f84e58003e0cee000f80c38003e0d06000f821c8003e1242000f821a8003e05ee000f84098003e09ae000f82498003e0b2a000f81858003e0a46000f80078005e0e4e0017838b8005e0f52001782ce8005e0b36001781658005e08da001782f08005e0072001783828005e0db20017802a8005e02aa001782178005e081e0017806e8005e0b0a001782358005e117e001782458005e0aa2001784058149a002b096f000ac261c002b0011000ac004c002b000b000ac1c5c002b0009000ac000c002b07a9000ac0b2c002b0305000ac0644002b02cd000ac07bc002b031d000ac0c64002b0493000ac10d4002b04fb000ac0bdc002b02e7000ac0054002f019d000bc204c002f076d000bc135c002f0017000cc1b6c00330705000cc185c003306c9000cc129c0033020702194005e130e001780098005e0022001784b78005e0016001780018005e0012001781828005e059a001780f78005e063a0017818c8005e09f60017821a8005e05ee0017800a8005e033a001784098005e09ae001780b28005e0f52001781748005e0cee001780f38005e0e2e001783418005e03d2001782a78005e030e001780ac8005e106e001780e18005e081e0017807c8005e02760017809c8005e12da001782278005e07ce0017834a80e3a002b096f000ac0044002b000b000ac261c002b0009000ac0b2c002b0305000ac0b34002b01ef000ac0c74002b0319000ac10d4002b02f7000ac0b9c002b0003000ac0ba4002b0677000ac079c002b0683000ac07a4002b0191000ac1c5c002b07a9000ac1674002b059b000ac061c002b0737000ac1164002b045f000ac1514002b045d000ac1bac002b066f000ac04cc002b0403000ac1a6c002b0349000ac1544002b06f9000ac19ec08a1000384c38000e0016000380088000e0012000381658000e0d02000380c38000e083a0003800a8000e02ba000380018005e002e0019800c8006e05ee001b81738006e0a0e001b80518006e0036001d822480076012a001d8280800760bda001d80f78007611b6001d845380076063a001d8010800760922001d809a80076025a001d839080d8a00370319000dc18240037031d000dc1a1c003701ef000dc0ca412790019821a80066051a00198304800660d0e0532800bc261c002f000b000bc004c002f0011000bc000c002f0727000bc0afc002f0015000bc0574002f0265000bc0024002f0681000bc1074002f02cb000bc061c002f0717000bc0064002f07b3000bc249c002f0017000dc0bdc0037001b000ec0c64003b0095000ec176c003b005d000ec2224003b0461000ec01dc003b001d000fc12dc003f0111000fc045c003f0039000fc1204003f0817000fc218c0915) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5800080016130e000580048001600260005800880016000e000582818001605620005822180016090a0005822380016067a00058081800160b320005808980016021e00058002800560e4e001583c1800560b4e001584dd800560b7e001581dd80056102a001581e28005610620015838c800560e9a001580ba80056002a0017817b8005e05f2001783168005e10e60017800b8006608920019800c8006e08d6001b82178006e132a001b801c8006e129e001b82368006e039a001b80e58006e03de001b821e8006e015206d4800cc261c00330009000cc004c00330011000cc0c74003302ff000cc1f04003301ef000cc253c0033093d000cc24440033067501834005e0022001784c38005e0012001780098005e0c5a0017817c8005e05ee0017818c8005e05fa0017818d8005e05fe0017818f8005e11720017801c82352002b0007000ac004c002b0011000ac1d34002b0435000ac0b64002b0319000ac0bf4002b031d000ac1f04002b01ef000ac24f4002b0329000ac0c1c002b0321000ac0134002b00a9000ac018c09910005800380016000200058006800160016000584c3800160012000584b7800160022000580098001608860005819e800160b32000580878001602060005822380016090a0005828180016060a0005842980016033a000580e080016129a000580e180016059a00058261800161062000580f7800160cd60005838c80016063a0005818c8001613220005821a800160c46) (ReplayFast.packedGroup 0 0x58001800160016))))
def a16 : List (Nat × Nat) := [(0,0x9e), (1,0xdf), (2,0x1820b4), (3,0xff), (4,0x85), (7,0x8f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x5000cc188400050017800281672002b000502cd4003e05d2000580078001600120005800580016000a0015800a8005e0006001780098005e0022001780008005e130e0017847c8005e002e00198393800660b520019826180066106200198081800660df60019838c8006611820019800c8006e0c5a001b800d800760916001d845e8007611fe001d80158126200370013000dc002400370003000dc261c00370011000dc001c0037000f000dc00040037000b000dc23e400370929000dc0064003702f7000dc21cc0037062d000dc005c00370727000dc130c00370961000dc1b9c00370831000dc1c64003705a9000dc041c003705c9000dc236c00370103000dc169c00370173000dc0c64003702fd000dc0c6c0037031d000dc22e4003701ef000dc02940037093d000dc0ca400370307000dc208c0037004d000dc02840037020f01d940066130e001980048006600060019800380066001e00198000800660016001980088006600260019800b800660e4e001982618006612c2001983738006610620019838c800660b5200198083800660b920019846d8006602060019846080066053a0019821a80066051a0019816c8006606320019817e8006608ea0019829980066063a00198188800661046001980f78006600c20019805b80066127a0019826c80066009a0306800bc25bc002f0007000bc000c002f0013000bc002c002f0987000bc0024002f0011000bc0004002f08f9000bc24a4002f0305000bc0794002f04df000bc2534002f02cd000bc0cbc002f01f3000bc20c4002f01ef000bc0c74002f0319000bc10d4002f02f7000bc18b4002f093f000bc00e412ad001581318000a000b02650001c002c000700030002c0024000b00010002c261c000b00110002c004c000b000f0002c140c000b0005000ac0ba4002b0015000bc1c9c002f0783000bc0aac002f0815000bc2624002f09d7000bc1b84002f0175000bc1d34002f09ad000bc132c002f0407000bc05cc002f0017000cc008c0033031d000cc0bfc0033031f000cc1f04003301ef000cc24f400330307000cc0c8400330675000cc244c00330911000cc24540033090b000cc2434003304db000cc1f2c00330065000cc23ac003305d304b94005e0006001780058005e0002001780048005e130e001780088005e00260017800a8005e0556001783c18005e0dc2001784d68005e02e6001783938005e080e001782658005e000a001781748005e13ae001784c48005e0e9a0017840a8005e02ea001782ce8005e0b36001782818005e05ee001782328005e053a0017821a8005e05e2001781608005e0632001783138005e063a001783e08005e03de0017849e8005e060e001781908005e0cea001784898005e12220017848a8005e1216001784868005e0d82001784758005e09b60017826e8005e0f42001780338005e00a60424800ac0024002b000b000ac0004002b0007000ac25bc002b0005000ac140c002b0785000ac00a40339) (ReplayFast.packedGroup 3 0xb80088002e000a04dc8004c00ac001300050004c00240a2d00018013800060016000180068000600020025800480096004a05b68014c009c005300010014c002c00530009041840066003200298009800a60022002984c3800a610260028800bc24f4002d002b81668005a005300230014c00a4005709270001400a600460029824e80002004f00230013c1c9c00150019800c80bda002f01ef000b40096002a0025800380096004200258002814fa004700150011c00840047096f0011c00140c3d0019800d810d2002f031d000c40056002e0015800a8008e01b600028010c005c004300150010c03640005001f800b8007e04ee0002800ec005c003b027500014006e000a001b82f18000a0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7800c82162000300010003c0c1c002d000380068000e0036048a8000c0004000700210001c008c000700070001c00a4000700250001c17240005000d80068004600220015800a80076130e001d800e8007e004e001f800f823220003071900004009e0df600008012c1b8400010011833580002001b028700144002e0032000b80098002e0012) (ReplayFast.packedGroup 1 0xc000c000300010002c002c000b005300074000e0006000580028001e00120007800d8001e0026))))
def a17 : List (Nat × Nat) := [(0,0x0)]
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
theorem routePg0 : ∀ i : Fin 1, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1273 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<1) : outRef i%2≠0 → outRef i/2<1273 ∧ newAt (outRef i/2)=i := by
  have h := routePg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<1 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<1 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<1 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<1 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<1 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<1 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<1 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<1 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<1 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<1 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<1 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<1 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<1 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<1 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<1 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<1 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<1 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<1 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<1 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 57, newAt (1216+i.val)<1 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1273) : newAt i<1 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_10 : i<640
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_17 : i<1088
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
      · by_cases he17_18 : i<1152
        · have h := newPg17 ⟨i-1088,by omega⟩
          rw [show 1088+(i-1088)=i by omega] at h
          exact h
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h
  have good := allReplay (seedInit f h)
  have rr := routeNew 0 (by decide) (by decide)
  have ne := newEq _ rr.1 (by rw [rr.2];exact Nat.zero_lt_succ 0)
  rw [rr.2] at ne
  have hv : Replay.Sat f (wantedMask 0) := by
    rw [ne]
    exact good _
  change Replay.Sat f 0 at hv
  obtain ⟨k,hk,_⟩ := hv
  simp at hk
