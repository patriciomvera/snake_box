import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x15846320db455e18b862d0cb05ce0cd85ea0cd058c1720e3b38c0e22384029d14e412f16a00f216b40f116a80ee16a40a514c40630188554018455314e85340e603cc10bc3940bb03c90bcce0d03a43b30ec80e60d9805901600570a04126049012303240c8027c0a2027403700d8035 else (if page < 2 then 0xd183451ef03401e283480d1c3411e343441eece4938a0e163920e2704dc139387c79b03ec0fa1e780f903dc79c391ce2638500ab1d8806b1da806a1d907633918e3d38c8e25384c48613e44fb1a703d117506b1174464739143be16c03bb18d03bd164c39c164067a0e7836c158036f else 0x1af08672340e7a397ce4c216893e1a3c6912144690214069221488bb193c8ac3998e4b38dce2a38606161864617187880d20108c51884805230c80623485fb17e860617585dc22a45db1f0c8cb16505991e585981e508b63974e4a38d8e29385c50d11683d31f0479221343430d0878e)) else (if page < 4 then 0x3134ad02b3cacc3128aa629a4a683140c4b2d74ba22d44be32fe4bf72e1ca972cd8a962bd4af32af0aba2ae0ab72a78a9c2a6ca4e2928a491c847251c987222250734225c8fd1cd489823f894e39fce7e39f0e7939cce613950e4e38e0e2d386ce7b3980e4d38b06ca25406b91aec865 else (if page < 5 then 0x35c4d8129b8d7e35f4d7430847441cfc7401d047471d0874630cc748332874a345cc0934e0c0b3440bea32b4be632a4d362fa4caa33d4d35325cce82f3cc953394bad3214cf23204bab33b8d0d3390b8b31b4c6c338063d18eccd92d90b6131f8b62329cb6332e8b003144aff313cafe else 0x246891e249c91b249092a24b0928333091d24b492924acdfe32fccc636e4e0232c0cb536c0dad37c8daf3800c883234d9a3228def322cd9837e0dd22fb0dac2ed0bb13658bb03654bb33718d942dc0d9336a0d90363cb6f36c4d923644da62d10d802c0cb042c08d752b4cd9c2ab0aaa))) else (if page < 9 then (if page < 7 then 0x252493a21085830fec2dd18d8ccf18a8c4314a496f259c9592544940238c8d7231c8bc22b489a220486e216c81a1fe47c51e9879a1dc475e1b306bd1a88652189c610177c5b61670566147446c0f103a70d3c2b604e80fc02b4d6635a4de435a8de535acde6372ccc923e08f423cc8f2 else (if page < 8 then 0xf3412a0ed83b40e8839702843630d800f303a80e1019c05a012404600e803800fce963a54e912228885210484020fc83a1f407cf1f387cd1e0c7821e0077a1ddc5bd15a83f60fd43f40fcc3f20fbc3ec0fa03e60f943e00f7c2d60b542d40b3c2cd0b302cb0b282c60b082c10af095b else 0x37e8df137b8dc93610dc7360cdc53148cdb3368afc2be4aa32e90a9f2fa0a1d2ea8a1c2e78ac52b10ac32af8abb2ae4a6b2990a5d2970a5a2934a4b291ca212854a5118e45b216d47a516cc7a315947701504544150c5420f003c221887a10f048611db8372213c83e1d7083920e0836)) else (if page < 11 then (if page < 10 then 0x340892e282442c19b4e972fecdb3305cc16309893d10c8db437809d727709f227202832774b940074b2e20589c91d40b2f2a10c7a0ce8c1e1d4405f30a80b50e14845317467f2f008ee1950cf629406952a14d04344cd01368cc9c37fcc7037e4df7315cc5a35e4c5937ccc5835e0df0 else 0x190056b16105c43a345c33a30e8738188fa224089120a47d61e2067616142e7358ce86009c0bd3340d7335d864911bc47610d071926ec9d10c98ae80a2c3082a24b931c7c18d28c4d312edcc75210cac21f78bf20474d97161838634948b11a101683a483f82ba82a3272858d23eca43) else (if page < 12 then 0x30b4c3130b8d27351cdba30bcadc2ee0dd91c10b462d14dd13108bf432387101c607122b74c3f2e58cb73010cd6342cb982908b342d28a402cec81f207881d2070826209c37d168c59f153c0c100b46e424c893322c88a123248a022903c70f2038e0e3c84b1edce901abce8f1904e8e else 0x25c8357152835619b851f3574b0f2c34de32c1cc2536aca521c38b2d35ecb3202d8ab435b8a94323cb0b377cd5b2eecbd92de4a7b29e4c602fd4b4d31047112a080222b9cd6f2a3cad202e8b240238c762a48ae62bb0ae92b60a782e48c9f0484c623280b233178d592de0a8a29fcc2c)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x2f84ce32dc8a0822344881d7c9f602d0c1d2d6cb1b0f1408601c859e0ea06c2215469712246a612444a318508691b0c6c50d6448708ac23e151c10e08b435509986e3099426d1b6c22c0ea83ac0ea419a063007901c0753022818f0d446dc1b7c6e213584e7135411503f8074134c116 else (if page < 15 then 0x113045124ec9f01f741ca12386c721182422b9417d255c94c1a78689120815a081c0d301400510c4817005100fd017454803d04a508a830e031403c097c219086024800a8234014824a0fb40430d94196090497e0394095070419c0170a7a1f24367157ca9327b82f00e7c687339cba6 else 0x6382350a584691ffc1d5317ccab15e848d350c81123e418300e42fc05944ff11801c8075c15b067c2f20bac392057019e2a387ea21d8465065c5962a5423715b45671afc6c008c42c007dc1f5205c80914684720930202080c187068423607487df1b4817805c450707406d110c41ab)) else (if page < 18 then (if page < 17 then 0x3678dbc2b50d9b367cbdc3710d2e3700d3f37086d30a906da1b806e1235425e20c84f40734df61da466606f845613201b606e04833190ded06e81640be4abf15c01d3115c56c15c44ac12ac1d420b082825101cb085c848074444811b43e422bc5de2a046de0a6c7e317b42c435906dd else 0x7384440690d70196c9e62450a5407584960620c06126c24727a0147182847a22c0d7233e441809a460911e03210f9cb2c1b543e105e4c23100c1a0057c205100424312a86d622b85c6171c8c830906d0101cd0519546f124f085e20b4bc921a8d533264c292f5886836f4da936a8bd4) else (if page < 19 then 0xcb8c1107c845203680240c643012ff059b05081411f94c27327823c0e68a4621e487e1d9c4ea13001fd2264bfd13986d4111c21a11f024d18307e906dc2fa259014a05981b925b018925b8df525b4c8605a45f106f06cf21acdc83500cdf35e8d4c11c013c0644d8b11ac601053015d else 0x37048bd058c74e28bca2009807952c7407a35f04731440c1309642b2308859201f43021c6c930199c7d70bc419b067467d33c0e802a2c7160ba0ae120cc6ce041830d22002450128dea18384950af89421fdc2ea38301d9076034a07184bb05d84b907101c7114049006081c2094c5cb))) else (if page < 23 then (if page < 21 then 0x315860b0bec30306a820b122824b068c1c5070c20f08403db122c5e715602f824bca3c06d470b1898a052048e880f2c37505143802a20a7c1f2039305b4c5c09504b50850a6c1c78d8c29d04cd01003ab35146d916741c91ac01c00c3030f050c1bf06f40b102e002323008c122f8877 else (if page < 22 then 0x5e8b4f20a8cce07304a813689840250b29279089f272c38412604103388900111842e1070baf110c6cd10cc41b1cf8729073cceb1cc0988218c4a9059ca13247c4ed23a4cfa07e8ae31b604941b5c68d0fb868119f09eb276cbdd30a07d1115045328184e40cf43040b1c70104f8a0c else 0x264c99e275098c27a49a10b902e534582d725809c228409a526a49ad36b89fb26bcadb26ac78423a09773664cb336d4cc126a097037a42e935502201e603f0097425509589661c0850a186077823d48eb124c49205ec5eb01085682000324289c6fd258484717909d312b42881114835)) else (if page < 25 then (if page < 24 then 0x104899415a41ee07b41ec174c6e530e02b71448bbd1714b3a2658a320fac9df340c7b924242bf278c04e2668d50268c9160b489a21e14a002680a1126982a500008e527b497a0ab477d26148e720b82952640e8b3a243821ee078919dc40410184050b987d8279c7cc2a608e425f4983 else 0x10089992f907dc206413d07d89c5102444933ec44a06a4907203c995243c0560648cfd1a74a3920549982d64b71183c45808c887109f425b0968b5226c824026e064414786fb09ccc3c13d870517f46f51e5c8841bbc76626d823a1be070d05a820808fc6532d94920328ce983a50e93) else (if page < 26 then 0x29b4a1213bc99d13cc2512834a0e33006fe27f4b6732f44c6351077927b06b412681ea318c471126463827e487b06509d2200498611a881304049872644b25264882f203015311a0af01ca8c4034e849d19e45f805c84e101304ee09482ef12cc5030940154358487d27fca0104304fe else 0x3a6c80a20387a820209b72c447aa24209d01ea47ab10f07ac26d080b08309a73370201091029e27349c60a4c5ae2d7855d0d2c1a506989b1283cd8e069c9232e8c1a82008803)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x16d0d9538f84ef272c4262358ae0343443d13c44da0f701f20364e3e1b2030d04e02f738f843c1b181d9098c20538f82f538f800017c88360f6c3dd092c5f12344e260cf8b8d1b0042f0adcbb1071c4fe159c0201f68716007c0451bf083c088c27501e443b17ec3fc343026113c8476 else (if page < 2 then 0x38f8e3e2710e3e1834e3e38f8e3e23b4e3e21a4e3e38f8e3e218c93438f8e3e24e4e3e38f8e3e38f8e3e38f89da38f8344324ce3e38f874638f8e3e38f815d0d1c483177498831cc48420f435324fc6fa0c404070be0d6104dc1360a00c111520e3e07f88da0d486fb2fa81840f6029b else 0xd8c59638f83a2121ce3e07fce3e123ce3e08b44a010fc993182c22408103551214e3e0894238151422738f8e3e0d448a320d0e3e089871e11b41fa1240e3e38f83a438f8e3e0e9829e38f8c5038f83a30650e3e38f8e3e0620e3e062ce3e0d348dd156ce3e20d483938f8e3e38f8201)) else (if page < 4 then 0x7ec0c408b805138f8e3e13c003e014c26c085c18901489ca0858242275c04438f830f26b016e38f8e3e2aa014103f0d57017cd35146419008e8e3e0798e3e1518e3e38f8e3e38f8e3e38f8e3e26c8e3e12180e50ba8e3e1250e3e0258e3e03d01bf0658e3e38f805d38f802c38f84a2 else (if page < 5 then 0xbb019800ece3e055c8400b94e3e38f8e3e38f838c38f819106642fb38f81cc38f81e913e81e31130d0638f823021bc6da123448111c846e05e8e3e38f8182055880b38f819b27001d206a885b38f889521f824708cc30b0348e3e08ec1e11edc2b61f1068107e4e3e38f8e3e38f8e3e else 0x5683de11a023c060ce3e38f8e3e38f8e3e067c15806f0e3e077c24006c01ad38f8e3e38f81d438f8e3e38f8e3e38f8e3e38f88381370e3e38f8e3e0bd0e3e38f84dd38f845911a848238f8e3e06c8e3e38f8e3e38f821238f8e3e38f81e207941e4202022f15b448b20dc45d1ef0462))) else (if page < 9 then (if page < 7 then 0x1d28e3e38f8e3e38f841620c4e3e38f8e3e38f8e3e38f887c11d0e3e38f8e3e38f8e3e05ece3e38f87cd1eb8e3e136c19a38f8e3e38f826638f881e1fb449a38f8e3e38f8e3e38f8e3e38f8e3e11347ec20e818c38f81e738f8e3e38f8e3e38f8e3e0780e3e38f814838f8e3e38f8e3e else (if page < 8 then 0xc2484a0130e3e1264e3e38f81b938f8748123823712e07bb11b045606bc21f38f8e3e38f8e3e20ac7d438f85f52120e3e09202f912c04b204e844b0728e3e07108431eace3e06f447938f81b138f8e3e072ce3e0bc4e3e38f81ba38f8e3e07a8e3e38f81ec38f81c10518e3e0614e3e else 0x38f81a90508e3e0f101ac1be421838f84920dc03d41070e3e0c305dc38f8e3e38f8e3e0c201400108e3e07201f006f81dd2044e3e12247ee0e94411070ce3e38f842b0a0848812dce3e073ce3e0678e3e38f8e3e38f8e3e093027811bc2eb065419719c87030410e3e38f8e3e38f8e3e)) else (if page < 11 then (if page < 10 then 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f840e38f8e3e38f81d838f8e3e38f81d7075820802542f338f8e3e38f8e3e38f867f0938e3e090c209095824d124c4501114670 else 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e) else (if page < 12 then 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e else 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8ade38f8e3e38f8e3e38f8e3e38f8e3e)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e else (if page < 15 then 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e else 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e)) else (if page < 18 then (if page < 17 then 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e else 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e) else (if page < 19 then 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e else 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e))) else (if page < 23 then (if page < 21 then 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e else (if page < 22 then 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e else 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e)) else (if page < 25 then (if page < 24 then 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e else 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e) else (if page < 26 then 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e else 0x38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e38f8e3e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0xee03901b809fb80e406e033e406e03300bf2037019809ecc06e035019f603701a80cf880c4052011e204101880b7880c405e011e204101880be080c405e011e203101780a7880c405e02d9784b65e12997847e5e111bc056027007ed01e80b404be80b404a00dc405e02d015eb01780ac017ac07602f015f602f015802f580bc05a02bbc05a02b005f602f01680af90148094013c80c4052025ce02f013801f7017809c00f9c05e029013de029013801f701780a404f4a0650168096940ca029012e102080840338408202100ee1020808403f0404201f00cc201f00c80460808403e01d8403e01d008c7c2236c03e01b005db00f8074037d807c03a01bf807403600bae03700f805eb807c02e007dc03e017003fc032017003de01f008803e8813402200d9a02d00880366807402200d9a011006802ed008803401744092011004c9014806401324052011004c9008802400f48044012007c8044012007,0xaf00ac20a940a670a3a0a0b09de09b009820954092608f808ca089c08860870085a0844081707e907bc078f07610733070606d806ab067e0651062405f605c9059b056e0541051204e304b504870459042b03fe03d003a3038d035f0331030402d802aa027c024f022301f601c8019a016c013e011100e300b500870059002c0000) else (if page < 2 then (0x710288134023840a204d008f1030814409b4409a049008f10288134093c40a204f008e1028813c0234409e049008f1028813c0934409e04d008f1028813c09b4f097d3c23f4f088d3425f4d08fed026811401bb409a04b006d2c2374409e04d025eb027812c0176c09e04b005eb02d813c097ac09a04b005cf026812c0176c09e04d025d2425f4908fd24223a4092047004d1027812408f5c09e047003e702b813c08f9c092047003e7027812408f5c09e049023d0425f41096d042534108fd0422340040010407c03c01c00c00418204101c80870408203d010e0810407a039fa04101e8077e810407a02dfa04101e80ee080f407602d8203d01d80d67612ff603b019806fd80ec06602bec06602b00dfb01e80ec067e80ec06601bf204101c80a6080e40520198203901a80a7c81040720378203901b8067b80dc04e017ee037019809fb80e406e017,0xa4f0a2109f309c509970969093b090d08df08b108830855083f0829081307fd07e707b9078b07750747071906eb06bd068f06610633061d060705f105c3059505670539050b04dd04af04990483046d0457044103dd03ae037f0350032202f402c60298026a0254022601f801cb019d01700142011400e600b8008a005c002e0000) else (0xfe07d03d80eff81f40f605bfe07d03d81aef2171bc8506f212ff20770348166040fe07903bff03b815c06ffc0ee06701bff03b819c0afe40ee06701bf903b819c0affc0f207701bff03c81dc0affc0f2077033fd03c81d406bf40f2075032dc429371097dc42537108fdc42237004001c40dc06c03401400617007802000e206e03601a00617007801c40dc06c0340140061e207102880c7c4102071028f881c40d2051f104081c40d3e207103680c7c40e206d028f881c40da069f103881bc0a3e207103781b7f81bc09e02fe206f02780bff81c40de02fe206d02680b7e81c40da02dfa0710368197881b40d602de206d0358137e81c40da06be206902480a7c81c40d2029f20710348127881a40ce029e20690338127c81c40d2067b08506c212fb084a6c211fb084470817c0a2021fe05f02b807f0817409a01dfa06102e8137c81840b2049f206102c815f88144092011c20510248047881840a2049,0xaf40ac60a980a6a0a540a3e0a2809fa09cb099d096f0941091308e508b70889085b082d07ff07e907d307bd07a70791072d06c906650636060705d805a9057a054b051c04ed04be049004620434040603d803aa037c034e032002f202c402960268023a020c01f601e001ca01b4019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x17a0ad0558297ac15e0ab045dd82bc15608baf05682ac117d20b10548296c41520a5044db82bc14e087b7054829c10fca0b505682979416a0a9052f08304142091e10608284133820a104c8247841820a104ef0830414209fc105f828413fae0b704f825e8412208d044d8828412208f9104782341139a0ad04882373413a091046e682b411a08bcd04e82341179a091046822eb412208d045e482a4122089c904c824411352099048822724152089043e48244112087a9048822410f020710308106040f2071020c081f40e20418103f81840830207f0388186040fe079020c081fc0f20618103f81e40e30207f03e8106040fe07d030c081fc0fa0718103f81f40f37f0bedfc2f37f0b8dfc2c37f0a7dfc2837f09bdfc25f7f094dfc23f7f088df42e37d0a0df425f7d08ffd03d817407b0207f03e81eff81ec0b603bfe07b03580eff81ec0d605b,0xa450a1609e709b80989095a092b08fc08cd089e086f0840081107e207b307840755072606f706c80699066a063b060c05dd05ae057f0550052104f204c3049404650436040703d803a9037a034b031c02ed02be028f02600231021b020501ef01d901c301ad01970181016b0155013f0129011300fd00e700b9008a005c002e0000) else (if page < 5 then (0x1b20c906383179c1ae0cf063e7832418e087e7067832418fae0cf064831f9419a0c9062c001820be05e02e01600a0808304142041c10588284083820b905081070417a0a1020e082f4172041c105f8284083820bf05881070417e0b1050e082fc172041c105f82e4163820bf05e8107fc1820bf05be082fc16e09fff06082fc177820bf05d827f0417e0bb05bfe830417a09dfd06082f415b820bd05682770417a0b5056fe830417a0bbc105e82ec13b820bd05d82b70417a0bb05ae082fc17a0bbfb05d82cc157f60bf05d82cefc1760b304dde82ec1660abbf05e82ec167f20c105c8267e41820b9054fc83041720b5c105c82d4153820b905b8267041720b705ae082fc1720b7f705f82dc1677e0b7059825efc16e0b3053dc82dc1660a7bf05c82dc167760b705980cedc16a0b3019dd82dc16a0b3f106082c4123e20b10548247c41820b1054f882c415a091f106082c415be20b10578247c41820b1057f682b414a08ded05e82b414b7a0ad0528237b41620ad052d882b414a08d,0xbe90bba0b8b0b5c0b2d0afe0acf0a780a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1e20d105881c6020f105881c6020f106881c7c41d20b1038f883a41a20718083c41d20718083c41da071f107683a40e3e20ed07482c7c41de0b1038c041e20ef038f883bc1d2071f107783b40e3e20ef07683a7c41de0cf057ff83c41de0afff07883bc19ffe0f107783afc41da0cd056fe83c41da0adfd07883b419be20ed0728337f41e20ed072f883b41d60cdfd07883b41d7e20e906482a7e41e20e9054fc83c41d20c9f10748394153f20f10748397c41d20e7054f883a41ce0c9f907883a41cfc20df06e8367841ba0cd04efe83841ba0cdf90708364133c20d90648267e41c20d9064ec835c192099f906c835c193c20d906b8267e41c20d906bf083641ae0c9f10708344123e20e10688327c41c20d1066f8834419a0c9e10688334193e20d10678247c41c20d1067f8834419e0c9e1068833c193e20d106783377c19e0cb047ef833c1960c7dd066831411bba0cd0658237341960c5046ee83341960c5cf066832c117d60cf066832f641920c7044e4831c18a089,0xbc50b960b660b360b070ad80aa80a780a490a1a09eb09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x3e010a07885039c28156a010a0289e042807a4010a010f106082cc0e2041019ecc165b3019694149a5012404103fe07ffd03efd81efdc0efde06fed036f481a79c0cfca065e1030ef817f740bbb2059d1028e7813f3409b9604bc9024e3811f1408b7a03dbb01ddc80e6d406b62031af017d680b6ac05752029a7013d080867c03f3601b9900cc880463c01f1a00d8b005c48026020f10708306020f90788306020f90788386020fd0788306020fd0788386020ff0788306020ff0788387e41ee0e706bc001e20ee07603a01a00b08003c41dc0ec07403400e10007883b81d80d005801c2000f107703a01a00b00384001e20ec0740340160070,0x7ce07ac079707820760073e071c06d306bd06a70691067b06650650063b0626061105fc05e705d205bd05a80593057e05690554053f052a0515050004eb04d604c104ac04970482046d04580443042e0419040403ef03da03c503b0039b03860371035c03470332030202d202a202720242021201e201b3015c010500ae00570000) else (if page < 8 then (0x2e808403b0807401b7403a01b8403a01bb203900cf202100cc2019004d900c805e100c805e580ac0175806c0175803c0171c04e0079c02e0079c01e007b803c00f3802400f7004801ec00fc58e07c08ddfac0d3bfc0e003f0183800e6060fe03f0157f00f8055f803c0157800c0055fe06701f809df80ce03e013be019c0780276701cc09dfc0c803f0123f019007c0246401cc0919005502467032009c048ac02a80b2b015002c0147f02780fc01efc04f01f003df009e03c007a780e601ee004f018003d3c05500f67027809c01ec804f012003d7409e01d007ad813c03600f56027805801ea804f00a003dfc09003f0043f012007c0087c02400f0010e004801800212005500867024009c010cc0480130021900900240042e812003a008560240058010a804800a00213c09000f0043f810a07e,0x9aa0989096909480928090708e708c708a60886086508450825080407e407c407a5078507660755073d0725070d06de06bc069a067806560634060505d605a7058505560527050504e304b4049204630434040503d603b4038503630334030502d602a702780249021a01eb01bc018d016b013c010d00de00af0080005100220000) else (0x1d60e7eb072f38397dc1be0d7df06b831fdc1b20d7d906b831f7c1b20d7b50598296f416a0b3b905a82cf7413a08da104e823764132089d905082666412e089b504ece8216d4133320859d04ce5823c1175608f045cd823c1179608d045d582341173608d045e3829c10f8e097043e3823c10f4e08f043cb823c10f4e089043cb822410f1e089043d282162410b16087e6033d604b015fb03580afd81ac097b40d602bda06b025f7033809fb819c08f9408a025ea065012ed03280974819404b6c09601bbe05b00dfb02f816ef816c097740b601bf605d02df702b811ef815c02fdc0be057ea055aa045ba055b6055ae055,0x7890774075f074a0728070606e406c206a0067e065c063a061805f605d405b20590057b05660551053c0527050504e304c1049f047d045b0439041703f503d303b1038f036d034b03360321030c02f802d702b60295027402530232021101f001cf01ae018d016c014b012a010900e800c700a6008500640050003c002800140000))) else (if page < 11 then (if page < 10 then (0x6230d982d74a0f1038f083741b20cd05a0212b0138098016008403f6c05a02b00dba01c0ebf838414209fe106f833f841be09fdf067827e000e106f03341920a0fc07a8390168074b5009c04c010404201fff06f833ffc1c20dfb404e0260109820b4050827c109c20c105a0284109820b4050824410955005e011007f082d014209f0425a82bf8270131550014006e1068033c1940c6047700338198071028f082d01420910426cc1e20c1020f7034019e0ca063023ba01600a90530290111a505682a704082031008c001fe0c105d82e016a0b0050694182041a701b80bc050027812403e0078003841b80d706802823405a01d007003600ab5057f00e0062bf8157c41ca0b805a82c01520a6d980ec06f9609e04e026fc41dc0ec070833c1820b003869406bb305d82d7b81a00cf065022410f7804001e40d005501c7402e01600a90520222d415fc16bb305d82df4a0b5fb075832fbc1d60abef07683af9c18e0a7f7074839fbc1d20e7e50628297d41ca0a5f50728317b41ca0a5f50768397a41ca0a5e90728317d41d20e5,0xc6f0c4a0c270bde0b950b660b4e0b1c0afa0ad80ab60a6c0a3009e409c209a00971093508f908bd088b084f081d07f807af07730737070706be06750652062305bf059c053804ee04a40472045a040403e103b2034f0339031602cd0283023a021501f201dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0xc445f905a00d2e882b015002c0145fa2e882a005174c15802cbf45d3bf45d105600b2fc1746d315ff480f0d201c3811bb41c0060dde0e00306b106b01580a9a7419c04ecbe0c802462305b00dae982a00515f8120010d906901815f8aab55010c0840035540450210015740b605a02cf901900c5e40660316cc076035b4c140060020007c03b01800a40416982800c004000f806e0300168082d415fc08202100fe00102d014209f0488213fc1e20e106482d0122084b4c0610108047b01b80cd065031011955005e01f007da6010807c023f20f105b82c01520a6044694138098dde0f1066830414007c030016c0831e02f00f803e01a00b003abf8217f01f60ea06e82eaf81780bb05902a813574434a0ac0546941580a802af703041760b00578238117c0090038814409fa20cf05a828413da00cc05802b014009c048822010800ce907283271102a00516980380188003e41ec0e806c02e3a11c5c1ca06a0335f80fe07102b813c082037b4c55408801c40a0029010004401dbb8d633c08100f7e83b01c20d0066831011955009e02f007e230d203841420910425c010007103701b009a04901800a7d41e2075038fb832018e086,0xdb80d860d470d150cf00cd80ca60c8e0c760c600c4a0c180bf30bc10b9c0b770b520b2d0b080ae50acd0a9b0a690a3a0a1809f609d4096108ee08af089a085e080807d6078d075b072906d306b0063d05e605ce05920549051704e7049104550419039c037a0355033002e602a7025001dd01c501a3014d011b00cf005e002f0000)) else (if page < 12 then (0x4001c20dc06c03401410007083781b80d80504001c20de06c03401410007c83d81e80e805c4001fa0fa07603701790007083781b80d80684001c20de06e0340141b80bc050027413408cfa05e02ec1640aa04d4001fa0fa07a03b01b90005f02e016009d02070028413c09c04c02430014209e04e02601210007c83d81e80e806c7a03b01d00e50620293f817e0ba05b02b813df40be05e02ec1640aa8002f01700b00500102000be05e02e01600408002f81780b00500102f01600ad0550290119d80bc05802b41540a4f805c82d81680a804c7f03bc1ca0ce0576082fc1680b304fff830417e0b4059ff03dc1cc0d605b7003641ac0c804c7303581900c70436702b813c090047f0030014209e0487302d815c0a70436e827813608f9581c80b405602a49c0e405a02b01523607202d01580a91703901680ac054bb81c80b405602a5ec0e405a02b0152ba05401a00700317107501e80dc06c03581280552f07501e80dc06c03581280557f07301d80dc068033811804d2f045012805401a00700300171f043011804c016007002000fef0ed417c03eed474103974303974038a83a81cc06a03374238183a81c806a03273e38a83a80d5d08e060e607201980c9c58dda0e40325a82bf827003969813801cb5057f04c0062d30260031bb8d8a0d602b65f06601334e197f1182e8075978c477ec168034c445fb,0xfd30f890f3f0ef50eab0e610e170dcd0d840d3b0cf10ca70c5e0c150bcb0b820b390af00aa60a5c0a1209c90980093708fb08bf08830847080b07cf07930757071b06ec06af0672063505f805bb057e054104dd0479041503b1034d031c02f702df02930247021501c9019701650140010e00e900b70092007a0055003d00180000) else (0x7702f81600af05302181093603b00f8070037013005a6c07601f00e006e0320134d80ec03e01b80c804c016bb03d80f0077033015806d2803400e00600290130093fc1ec0f1077038417dbc0d904f826813208ed905f028013e0960477f83e81ec0f10770387c41920a9050024411dfe0e106e03401820a0fd07883841bc0d8066e802c0140091046021e000bc05b82c0140040de068033c1940c60477703781a00cf065031bb81bc0d0067832811d1a02d00e803801b0056502a813408e046022fa01b00d00648318189d00d8068032418c088fa07703b01d60ca0556f028013e09a04b023a000ff07d03d81dc0de8003fc1f40ee06f02fbe817c0bc05d82a8135f80bd05d02d015809cf605f02e016e0b204b6802c01400910470223401600a00488230111ec0be05c02dc1640a6fe06002fc1740ae04f6002c415c0ac0540243d01780b805a82c81490005f02e01600a00205c02c01520a605202222c05601b006002e006ec06803341940c40467603701a00cd0650313a01a00c90630310111dc0de068033c18c08ba501a80b404c025802bb817c0b005782a811d90098048022410c008f007483981c80c80547403601a00c90620223701a00cd0650310119d80dc068033419408cec06e034019a0c40466802c01400910470233401600910470230111c00c00508278138098f007683a81c80cc0566602b013808d0450033d81dc0e8073831814df80ed07503901980acee05f02c015e0a60477702f81600af055029a000ff07b03b81bc0bef605f02e016e0a604b7402e01600a90530223601700a004c8258111c20de06e03601a00a0,0x129b124511ee1197114010e91092104910000fb70f6e0f250edc0e930e4a0e000db70d6e0d250cdb0c920c490c000bb70b6e0b240ada0a910a4809ff09b6096d092408db0892084907ff07b6076c072306da0691064805fe05b5056c052304da0491044803ff03b6036d032402db02920249020001b7016e012400db009200490000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x10007883841bc0cd0500276000f907a03a017e0b7059f083241700a9050026412df20e106f03401820b40427f83c41c20cf05002380c14006001f407c038018008290071032816009a0490237883901820b40588294109ec0ac05401d007003600a8003041760b705a82c0141fa0f1070835c19a0a0048c001c20d006082f813e08eae03700c005d02d01300392803400e0060029013002220050018004401c00c0044e80f403e01e00ec06402a9d00f807803b01900a80357c04001f40e806c02e00f2f008003c81d80e806802c5e010007903b01a00b0038a0030010003e01c00c00417a07d01f00f606a02d00ea800c004000f807803001050018008001f00f0070020a0030010003e01e00e00617c04001f40f40740360172f808003e81e80d805c01e5f010007d03d01d00d803c9b01d807c03801b80c802d4006000f807803801800825c03e01800bc0540260074b80dc03e01800bc05400e9701b807c03001780a804d2c03600f006002d01500325c06e01f00c005e0260074d807c03801b80c804c016a701b80bc050027811801d7e04001fc0f407603700fa9c06e02f013c0940460075380dc05e028013c09400ebf01fc0f4076037017807d2e03700f805e02a013003a7407a01f00f007602a00d4e80f403e01e00ec06401a9d01e807c03b01900a80351e02f00f804001f00d003a3c03e010007c0340160074400a0030010004401c0088800c004001100700300114803401600a0049023011290068028012408c0440044780bc03e010007c02c00e8f017807c02000f806802d7e04001fc0ec06e02f00fafc08003f81e80dc05e01f5f810007f03d01d80bc03eb002000c205e02e01400416004001840bc05c02c0082c008003081780b00500105300d805c026812808800c88014006002000880380191002800c00400110060022c008003081700b00500105300d805c028013408800c,0x15b91562150b14b5145f140913b2135b130512b01259120311ac115510fe10a710500ff90fa20f4b0ef40e9d0e460def0d980d410cea0c930c3c0be50b8e0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 15 then (0x1ac40be054027807f771b140be04f00fe940e70007e83841bc0d005a02801090007083781680a004201c40a204fb4c14104001e40c205e02800f804001f0075a60a0030010007901f00ec060020ba05601f408203db4c055aa812e038819c07c03001780b401df60dc06803341880ba0568232d304400e2049018008002200ee820fc03e74107c01e2e8869416c0a802080e7b585e01c20d906482000ec06802080ded3050018008003e80f806e03001048014007c03901800bc054029012808002200e8883c41800ae03880f807003001780a804000e90037014007c03001780b4040011007002e7812005001f00c004e02000f806802200797827812005001f00c004001f00d004400f9c09004001fc0e206102780f805e020008d5408f82400dc05001f00c005e020008803a8011006002000a004101f00c00320110076002400a003e01e00e006002000880380194808f01a00bc058028012407c02000f801eaa03a80f406c035813c09a03e01780a804d3a09702b80f406e01f00f0076030017802e000fe06e03081780b605002680f8076020ac03600f807803001780b4054026012003aaa058415c06e02800f806002f0100047701780a004f01f00c005e00e006802f380dc05e028013c07c030017802400f2f04001fc0dc05e02d814009e03e0074001fc0dc06102d814009e03e010003a000fe06e030815c0a004f01f008001d1104001fc0dc05e01d80cc06002f0076e02300f806002f013005801c008003d5409701b807c03b01800bc05200edc05002380f806002f010004400f55025c06e02580f806e030017803bc41a00cf06082bc14009f027007a3c0b602f00f807602000f803800f55029c06e02f015c09e01f00d805eaa04780bc05b01f008003e01900755409701b80ce03e01800bc05a00ef907083641a20bc05a0268118084a781b80bc03e01800bc03e016005d5409701b807c030017803801a009bf81b80b605002780f804001f00777037015c0a004f01f007c03400edc05e028013c07c027010007c00f0007083601a00cd064828011a0888003b81c20d0067828011c0600276902800c004000f806e030010005ef008003c81a00b0037019809fc41d40e506803341920c60444001c20de06803241680a004255408f017807c01f00e80680237804001fc0f206802b80e00337804001e40ec06802c010406f0007e83b01b80bf05d82cfc41920b805802a414c099,0x1ba91b6a1b2b1b151ab11a4019b31940190418ec1879181617b0178b1766171a169a1627159014f8146e13e4135912cf124211b7112d10a210150f8a0f000e760df60d7a0cfd0c7f0c020b850b070a8b0a1809a9093608c6085507e2076f06fc068c061b05a8053704c8045903e80377030602a2023f01db0175011100ad00560000) else (0x4001fc0ec06e02f00f804001f00b003b4a12e07201b80b405601f00c005e029007554057024003e00fd283f819c05f00fe702400e2055028eb10b882000fe06e02a00f804001f00777837c19c0cb05f02c015e0a68003f41f40e106682f015b9c0a804801c40a2028c004001fc0fa06e02f00f80760300104001fa0fa076038419a0bcce06602400e2051f00386220d284400a0030010004401d3603b00f807003700f802400fbb8d8a1a5030813c07c030010007c02369822005001800a40400110075a60308104043bb8d8a06102f807f771b14b4c11e02780f804001f0076ee362969823c05e01f008003e00eaa811f03700f805e029012808002200eddc6c508882000dc06102f014009e02000e803b771b14aa811e02f00f804001f00e8047771b14aa811e02f00f804001f00c8047771b14aa811e02f013c07c02000f8066d305002200c004000f806002d012808002200eddc6c52aa04780bc03e010007c03a00e8003f81f20e406c03241700b60548223771b140fe05f027eee36281fc0c205fddc6c503f817c03fbb8d8a55408f017807c02000f806401d7805b02000f206802a80a7a01c80d80648318111b30d284b81c806e01f00c005e0290075d10d280b0051a502a80b00517c04001f40d805501e5f010007d036017c0b603caa81a50a701b80c805e02a014009e02c014003b4a09001600a002188caa81b30d284b80e206e01800bc05a01f00755409701b806e03001780b403e00ed3a0e006701c40a3f80e004801f00e2051ba01a504f02400436982800c004001f407c0300148082aa053825c06e035814009e03e01800bc01d69818009004001b807c03001780a404a0200076002000dc03e01b80c005e029010003aaa04b825006802080f807603701800bc05201100755403701780a004f01f00ac04e02000f803ba11c0caa812e07201b80c803e01800bc05200ed6214104001fc0dc05401f008003e00ecbe10007e83e41c20a0038814409fac42fc09e04001fc0ec06e02780fad305002200c0040014007c030010004401d5502e206e02800f806002f010004401d698120041010eb10bf047810007f037015007c02000f803b5885f810007f03b01b80a804f01f5a8048010404201fb4c12f06002000bc03e018008003e00e,0x19f3197618eb18ac186f183317b3175016f916b0163315dc15a0158b152514c1144113db13a9136a12f712841204116a10ea106a0fea0f500ed00e520e130dd40d950d150cbe0c750bf70bc50b950b4b0af40a5a0a1d0983091008d10888084907d6074906af0632058b04fe046403e4037102fe027101f101bf013200bf00800000))) else (if page < 18 then (if page < 17 then (0xdd06b032f7c1ba0d6d6066832c117ac0cf066832f7c1ac0cbfc06e835c19809cff07e83ec1adfc0fb075035c175f60df06b7f83ec1ac0bbfd07d83ac1add08d3a171072033810007f03701900a805001f69415c09e04800bc01fd08e0617e07202000fe07903701b40c805e01f71736299783661a50bf03f01f008003f81b80bc03ee821b30d285f81f80f804001fc0dc05e01f65f07e03300e206dd285f829c08003f81b80c805e02a014009e03e00769d06701fc0be054f00106232aa06cc23c05e02a00f804001f0076220d28397771b14aa806b027812c08f88c36603a01b69429c11e03701780a805002780f804001f0076b1030817c0a801fd625a60b002000f206102f01500a0020d6255408f01780a803e01b808003e00ed6255408f01780a803e01d808003e00ebf05a60d2850018008001f00dc060020c705b02a014fb30d283f01ea0e4aa811e05b017807c03b010007c01d6a022005002680c0052020008803b771b14b4c111040813408203e01d80e405202000f80474019e0cd064828013e09d047022f81853c1e008003f81b80bc05001f00c0051ac429e08003f81b80a803e010007c01dac40fe05f02a007f4a0e501600a38185f82e00f004001fc0dc05e02800f8060028d6217104001fc0dc06102800f8041ac42fc16004001fc0dc06102800f8041ac42c208003f81b80a803e010007c01dac41d00df068032411007702c81535881680ac054e8210106081f00f1a50bf82000c205e02800f804001f0076b104001fc0dc06102a014009e03e010003b771b140b4056d6212f04001fc0dc05401f008003e00ebf02000fe07d037016c07c01fb4c1b30a0030015808001f00c005802901078038417c0ae018807b1106940cbc0c1e00ea07201b405ba508003f41f20e807083741700a00446cc34a17e04001fc0fa079037017807d9c0ae00f803f5881fc0be054027f8024006202fd982400740360086941fa0e106f03401837e05b02000fe07d03c81b80bc03e,0x16b8169616741645161615f415b81589154d152b14fc14cd143313e9134f12a8121b11dc113710f810e31063103e0fe50fb30f1b0edc0e5c0ddc0d5c0cdc0cad0c700bfd0b8a0ad60a6609d90959091a08ea085007dd075d06dd066a063805f9057b04ee04bc043c03d8034b030202dd0291021301950166012700f800bb00710000) else (0xd625a608f01780a803e010007c01d88c34a17e07202000fe07903701900bc05401f007f819888aa81a5072030010006e032017807c030017808003e00efd07883841a00cd06503136605101d00da000e1068032416809f0427883841b80d006683281920a004882300e3dc0e806f834019e0c9048823810f698aa811e02f016c07c02000f803b11169834a14006002000fa03e0180083661a509703900dc03e01780a402200ed2833c1820b304fe230d984bc18008003f81b80bc0300104001fc0dc05e01f00f407603301800bc01d0007c83841a00b404f82122007102480a403a01100771707f01c40de02fafc110048021c0a004d01800bc041d00e2a0e5035019b301900c5d203f417a0b5d625540b0835c0f405e02e015007c03b010007f58955029c06e02f01500a004f024803ba11c5c1ca07103780be800c004001c407c03b0168082d404001e20e106f034019a0410108047901be0cf065830413c04100f7703b01be0d006783341940c40476b10bf02000fe07d03c81b80bc05401f4001dc0d0067830415c0ac054027812007f037014008203e018007ad304bc18008002800f8060020008803a000ff07883b81c20d006082f81415fc13c01e9782780fe05002780f803c00eaa812e04801b80a003e01800bc05a029010004401d88caa81b3097030010006e01f00c005e029010003b4a09e00f742381955025c0b405282100dc03e01800bc05a00ed6214104001fc0dc06102800f8041d08d625d10d285f81c808404001fc0fa06e02f015007d74434a065e846b12aa03901680a504202000fe06e03201780a805002780f806002f016f4238195502fe0b405282100dc05002780f806002f016f42381974434a0e707202100d5fa0e106f036019a0c105074235885f41c808003f81b80c8054028013c07d88813c01eb4c0b5c461b301af30206b1039eee362835c0b5ac41ae05a02a4001c20d60680280137f80ec06e835c1980b005682a80b90007f83d81dc0d605f6b83381960ab8003ec1c20d60680283ec1ac09bd602dfe83841ba0d6e106e835819bfa0dd06b0337741ac09b,0x1810179d16f6162815d215a2154b14c1145113de135e12e012a312231199114210eb10ac10390ffa0fd80fa80f0e0e8e0e420dde0d5e0cfb0c8b0c0b0b320ab20a410a1c09b80911086a084707a0072d06790654055f04ab044503ef03550330031802f302df02c702950263021901a9015f013000e600c400af0080005100220000)) else (if page < 19 then (0xcbe5540d283c01c20de05002000dc05001800bc05a011d2830417e09fd621b30d284780bc054010007c01dd04c461a50bf03c41c80d0066832416008003f81b80c805e02a014403f4e03701ac0bc05002780380177406b01780ac00da507f033815c0500270080023a507f03381820ae037013804001f008f883901a00cf052827fc01c80ae04001b8053a509703c015c090037004001da509702400dc030017804001dac434a14e07f03301900c1057027812006e02a013f4a100070833c19a0a0d283c41c80e106783041592e03881b807c02f01680a801d7804001e40ec06801080677c1ae0a6047022010fb141fc0e006701c80bfb141c00ce03f817f771b14aa804f026812c08fac434a17e0b003f81c808003e81b80c205e0106c52d305801fc0fc04001f80e406102f014009e020e846b12aa05381c807f03201500a004f00f803ad306941c80c105881874a10006082f81660b0057027ec008003081780aa020d285f81c808003f81f40dc05e02880fafc08003f81f40ce05e02d80f803fa70b4c0d1067024410007f037018409e03e010003b4e969819c08003f81840a003e0178083819888aa81a509703900dc06401f00c005e00ee2e0fe07e01f00de02fddc6c5030817c09fac4b5014104001840bc05001f00ec04001f00770331106941fc0c103700f805e02000f8047a086941f00f107203841a00c105682040ffac4c441a507f00f805e029010007c02200ecbe5a808803c41a2030014808002200ed625a808f01780a803e01d808003e00ed986941e20c105f02c0103c0cc441a509703f81c803e01780b402200ed283841820be040dd10d283974a0fe070830417c081d284001fa0f9070830417a0a988014009a02f016808002200ee061b30d285f81f80f807202000fe06402f00f805f55023c05e025811c07c02000f803ba11ac42fc14e07202000fe06402f01500a004f01f6c507c03801ae0cc03c0176000ff07e03d81dc0ea06f035e000ff07b03b81bc0bb8003f41d80dc05d02d8167ca0d806803341920c6d9069017e0bdc44140060020007c03b01800a40416004802000dc06102800f804001f008003aaa04b80dc03e01800bc0360170077883941b80d00668328193b1434a0fe070017c03fc0c1fc0e403901bc0c802fd8a6220d283f81c80c004001900bc03e01800bc05a02000f804401d69823e0c004000f806002d012808002200e,0x1b601aac1a7c1a09192118bd1881181d179f1756170d16a91645159e155414fd1499144213f913ad136e1315127b11d4113a10ee108a10400fc20f510eaa0e2a0d900d440d050c6b0bde0b510ac40a4409c4096d08e008a3087e083407d0076c06c5065205ab055204ee04a4044d040403d4036102d60263020d01c10168008d0000) else (0xff07c03c41dc0eb070835b0410a068aa81100280134060029010004401dfe0fa07c03c41dc0e60708340182041f9070832410b00070833c19a0c90508216c20fe070032418208501f003a140d00498003fc1c20d0060827c11d55029011003401600a004d02480c004e0110070023c41dc0eb07083781ac0cf06350018008003880f806e0290106002140c2021f1070836019e0c104fcb81fe0e1067824411c085017803b84122085007ff83c41c20cf06082f8141b3042810407a039014d540b081a00b005002480c00400110046b1311955036608003f81b80c205e02a014004001f008ec80816a41fc07e03965e0d980e806dac019c04e8f017808203e017807c0340118f01840bc04101f007c03400ec4411e060828412205e01f006801dbb8d8a17e04001fc0dc05e01f00ec06f0007c83a01ca0d805c02d7641a5e806082d41600ad05482234810005f02d4160040c4409000876030416a0b005682a8119ac41fc0e002f8152fc0fe03981c40dc04101f6c50b005301fc0f107001c40de05f028013405e02000e8033111744aa812e074030416a0b004801b80a003e01b80c005e020008ec507f038019c05f9701c40dc04101d80bc05a00ee847030b882d014a07f038812407c03701800bc05a00f003e941f20f107683a41c9a507281bc05f6982800c005602a010007d01f00c0041a50608140040010d284001fa0f907883901820bf05802800f8078d2839015c06f027e941e20c105880434a0ffd625a608f038007c02000f803b58969823c06101f008003e00ecbe10007883b81c80e105802940e0051008e5f2d3038019808002780f804001f0076ee36296982c008003081780a004f0268082d30440108050026810405e020008803b771b14b4c16004001840bc050024808362969829e0e0040014009e03e010007c01dac4b4c11e02780f804001f0076c5070017c09e01fa003000f203e01e00c004174434a110077037819e050018008002200eaa812f03701780a004f01f008003e00ee065d12aa069425c06e01800bc01d97c2e00f00708378140080037014006002d,0x17f817a21780170d16901661160a15a61584152d1486142313bf1390134712d612a712511207118710d310bd108b105910340fd00f6c0ef90e790e220e0c0db60d6c0d470cf10cb20c5b0b9a0abf0a800a1c095b091108e108610824078c074f071206fc0696063005a30523049604160396030902a30264020d01800100008d0000)))) else (if page < 23 then (if page < 21 then (0x1980c5052f1707f03e00f006f017eee31106940dc05e02880bc04001f008e220d282b80bc050010007c02388c36614008f030010005401f00c004001f0076230d9847c18008003700f8072030017808001dfe0ef06002d013c090042014007c03901800831186cc25c06e01f00f4072030017803aaa04780dc05e028013c07c030017808003e00ed626232aa06cc23c05402780f804001f00774235896980dc064028013c07c02000f803b2f03fc1de0c005a02400a003e01c80c004000ed621410570278120072037014009e03e018008001d41057027812006e02800f806002000f62207f830010203e01c80c0041d08e2e5540a083940dc05002780f806002fc4655405d02d805e02b013d540a6027812006c02f816c0a004d01f00c004e02000f8047a084001e20e106b83001680b304f01f80f80780397883981a00cf065032015e08e0436b12aa02000fe07903701780a803e01b808003e00e8003041780b405802bc140040afc0fd07883841a00cd06082c00630007e83b01c20df06e03401820bc05982132f95f82000f107003401820b003881471115fe8008002080f8070030016808003b9782800ac04000f807003001000700315501dc0b604001f80d806a03401980a004f02080f807603701800b805202000f807002200ec4403400e0063c41920c105a82c01520a60447883841820b00488238111b20d203b81c20d0067824411c06002758010006102b814004001f00cda82aa044013809802800c005a020008803bb41700b505682a414d97825c0c105e02e016a0aa03700f807602f0075800e206102f015c09204101065f2bf04401e20e106881400600200077883a01920c105b82a410f9782f00ff07b839c1000790340160083e20e506e03341940c9ff078837819e0cd065021ec008003081540a00209781d80a003e01c00dc060026010004401c0079d01e807c03c01d80bc05a01a8003f41f40ec07083581797e04001fc0f406e02b80fae20d0058028012207103701b007c03c01800bc05a02ad6211107002000fe05402800f804001f00765e05d00ea2207f03901b80a805002780f804001f0075a62aa030010006e02800f806e03301800bc040011aa8141037014007c030017808002369818008002f014007c030010007c0320110076b104001c80dc06102a014009e03e010007c01d6104001c80dc06102f01500a004f01f008003e00eac04701b006002e00a9501a807402c015802a4c06601b00a004e006b0038010a068b003fc10a068ff070835810a068ff07082140d005f,0x1d111cef1ca31c231bbd1b231a8919f2197218d8184b17be1724167d15ff1599150c14b313f2134b12db123411d0115d10d21052103a0fc90f490e200dee0d8b0d350cb70c530bc60b7d0ae30a7f09ff09a9092908e0088a084007a8074406ed069605e40557053204a70400038d02f3025901b4016c012200d800a80078003c0000) else (if page < 22 then (0xb5055408802d40a0049018008002200ef107403941900b805a82c0152090d625a805a81e40c205d02c81537c1ac0be05e02ec16588caa811e07f83b81bc0c102f015007c02000f803b5895f819a0c105a02c010808003f81b80c2054028013c07c020cbe16007003041680b0050024411c08404001780a0020f106682d01600a0048823810955023c05e01f008003e00e0068026000ff078834019e0be04767830417c0b404f8213a11c0c0d406603278833c1820b405482441096a016a01c00c6232d306cc18008003f81b80c205e02800c0041ac4b4c11f06002000c205e02800f806002000fc001f20e806c02fc16e0b3d283f81c209f04081fc0e388c36617e04001fc0fa07b03b81b80a803e00fe232d315502000fd070834017e0b8058024410808003f81b80a8050027810007c02100fe232aa06cc23c05402780f804001f8003e41ec0e80708304133bbc2fc0f1066830414008003f81b80c005b02080f803fac42fc0f1066830414008003f81e40ee06e03001780a804101f5a805a810404201fd6255404f02000fe06e02a014009e03e010007ffc1e20ee074038419e0c105f022810e041ed674107403841820b504081c4083ac4b5055408f027813809804001fc0dc05401f008003e00e8003f81f20e807283841b20b805b02d70416c0b405981c4083e20c906082d012208e0425f010007f03e81e40d8065030816f1196983660fe07883a41ca08003f81c80e206102a014007c0208801c4092029010004401de20ee07603901bc0d00678334194084f807a83c41c80b4038e9428010007e83e41e20ef07203841ae0d006703341920c005882100f80600104001f20ef07203841a00cd0648304108070f907b03c41c20c906082d75896a02fc11e04802000fe06e02a010407c01f0077883941780b505802b4119ac42fc0f107083781a00cf06082d010808003f81b80bc05401f6230d985f82800c004001fc0dc05e01f00c004188c2fc10007883b01c20cd064830414208404001fc0dc05e02a00fb5883841b207f03b815006f88c2fc100070834019e0c104f823810007f037015003dac42fc0e106c82000fe06e02f81580a803e01beb10bf02000fe06e02f015007c03b01bf883901a00cf04f8213b81a00cf050027c1090007f83f01dc0de06e83641ae0d00678272000ff07e83b81c20d00678283641a407703841a00cf048821009ddacc4617e08003f01f00f107082f817a0b905a02cc15e08003701780a801fc4617e04001fc0fa07903701780a801ff9078838419e0c105a021358847c10007f03e81e40e806803081780b0054010570154062011e061a508003f41c80c105802b810806e030814404001f008e942fc10007883841a00c905802401120810370178080010d284001fa0f107203841a00c905f82c0112040d284001c00c1058024010806e010007c02000ef107703a01bc0cf0648318188084,0x20f4207420041f9e1f551eae1de01d2c1cc91c561bff1bb61b771b211aef1a5519bb1964190d1873175716e4168d15d9150b14cc143213a81335127411f611ad115710e610180fc10f440efb0dfb0d700d1a0c730c1d0b4f0ab509da098108cd083307b3076a07210696063205c104cc044c03f6034f0320025f01a0010800700000) else (0xe4068033c1920ba05782b015608e0427703781a00cf0648238109dc0de0678324122084de05f02dc1680a004f8238109dc0d006782f816c09f0427703781a00cf0668238109a00b405802b41400910470043401920b4058028012208e0087f83c41c80e105f02df3c1980c905a02c015a0a104882381100840087f83c41c80e105f02ec0fde20d006483101600a905002441099e0cb064831c1093e09104782133c12208f04267827c11e084f1076839819ba507883a41920ac0426782bc11e084d006082bc14009104657827c11e084e806803241880b005002441100840244001fa0f107703901a00b004201c3341680a00488234112084f107503a4193e20ed07302b7c41de0e4067f883bc1c80afaf048823c109140860427503981c96981820a104c0042000ff07d03b81ae0beddc6c52d4044416a08003701840bc050027808001d820b004281c4093ae09e02d007b4e84001e20e507003381600a004882380fe04101f003b5883940fe07103081780a004f02080f805e00ee8471709703940f607703881b808203e017803ab810a07f8003b817c0b0057828011c040e826232d305801980c806082e41600a004001fc0f607703081780a0021d2839413c09002800c32f83f41d80e10380144091fa0ec07203841a00cf06482c40e1fa0ec07283841a00900385a60d9850018008003e814407c0300105a60d2850018008003c814407c03001069422005002480c004001100769412004101880bf1184b81f40cf06082b815409e04d024410806e01800b403c00e003f8833c1820b4050024411c08401600a32f83c41ca0dc06803280e2061028cf0184042011e106082b810b0007c82f81680b00500210081d041fc07ec44055ae0177f83c419e0c105f0244109d08d6217e080830410007f03881840bc05401f00831196a0aa816108003b81c00df06b034019e0c905f02f01700b504201fc0bc05401f008003e00fd6217e08003c41de0e0068033c1920bc05c02d412208404001fc0e205e02a00f803fac42000e807003581900b804c01fc0ee054,0x179c171f16c91680161d15c71571150e14ab146213cb1375130512c9129a126b123c120d11c31194114b111c109f102e0fd80fa90f7a0f4b0f1c0eed0ecb0ea90e6a0e200d790d3d0d0e0c5a0bc00b260b040aa009b8096e091508a5084f07cf074f06eb06ae05d3055604e304b40485042103fc03e403cf037902d2019c008d0000))) else (if page < 25 then (if page < 24 then (0x1b141c00ce05702000e206e030813c06002000ff7030416e0b005782b411c084ba60bc05c02dc16a0b0050824410802c0147423629698aa8141072838019c071028008003e00ed8a5a62aa05041c00ce037014004001f0076c52d3155025e0e006701b80a002000f803a5c09104782100e206e02080ec05bffc03641ac0c8050e7027812000fd202d013c0900308087fc1ac0be05e02ec16409ac440ac0166b827813809b047f703041760b705802bc11c084c44085ee068033c18209f042013803d97c3480c105d82dc16a0aa04f82132f06cc16ba7019804c8003c41dc0cf066832416008e04201c7480b404f02400c202100867830416e0b404f82135883f815c09004001b8082030014808003e010003f703901960be05802bc11c0848003fc1c80d006782fbb81c80de068033c11c084f107703a41be0d0067833419208e038f883a01c20dc06c03401920b4050024410e0710087883901bc0cf0668238109e20ee07403941a00cf06683241220840247703781a00cf06682bc109e20ee06f033c19208e0427883b81bc0cf0668324109e20d006683101600ad050024411e084ce04800bc01f8881200108003c41c80cf06682c0108070d284001c80c105f02c0140084ec06e034019a0b00500244118084ae048013c01fe20ef068033c19a0c904882100e2048d006683241600a004882381090007883b81c80e106682c0108070d620ee076037c1a00cf066832412208403d81740a95c09000f803f8417c0bb05a027c11c084ba45a9ba05a7afe09c04c0070031a7019804cd380c802465e05b00dae9169c13c01eba009e00f5a904f007aaa8240021ac019c04ef1077038419e0b404f8213c41c20cf05a02441080710276482d012208d044c001e20ee068032416008403876038419a0c905a02c012208c04278833c1680ad050024411c084,0x1519147f141c138f12e8125b11ce115d1157111b10ec10a2104c10270feb0f880f700f0d0e9a0e750e500dd20d7b0d320c8b0c280bde0b880b0b0a670a110987093108db0885080807d907b4075006ec067c064d05d0056d04fc0455042603d003b803a00361033c031702f202c0029b02760251022c01d60173013700d300630000) else (0xb4e1b304f007bb81960c705f02c015e08e04276034019a0c40508277660e106002d4142080038814409ffe0f107083381920c105081463c0ce05d02400a802000f804001de20d006703241820a0048823010007103701a009c04101800bc05a01f00778834019a0c906082b41400910426222aa06cc18007102880c005e02d010007fc41c20df0670304122071028813808201ffd07d03c41c20d6066830416bac4c440f1070835c19a0c105a024410808003f81b80d8054020807eaa04b810007f03b01c40dc05e02080bc04001f0077883781a00cf066832411808b04201c6000e106f03381400900388147b81c80be05802bc15a08e0424001e20e406082f81680b00540294140084038d040d005e01c00c0052026010007c02c007aa812e03881b808202f00d805c01d0007e83941c00cc05afc038015006002080e7480cf065032414009f04d026011c086e006703200e2051f1072030416e0b00578238109c209f048e94123a74aa80e506701fc0e002fc461a50bf039010007903701900a801fcbe5d12aa06941e00e106f028010005001800bc05000ec461a50bf02000fa06e032017b2f955034a14e067033019009e037003b2f97e8ba255407883801820b4057028012208403f81c40dc05e01d80cc06000ed3a554070033815c08003f81c40dc05e01d80cc06000ef1070837c18209d04d82474016e0b0050026412e091042622066824411a06e03600f006002f016803bc41c20de068030417c0bc05b82d01600a004e8244109ac410007f03e81e40dc05e02c015c0a803801ae220d9830404300078838419e0be05a02c01400840206b109782000fe06e02f01500a004f0077c83c41820b00548298149888068021fe05a82c015c0a004f0103661a50bf04041e20e406081fc0dc06402f00bfc41dc0d005a02c015e0910448210081c5c1f00e603881a40930007883901c20d006603041720a004c82100e0060e821a508003901c20bc058028010207f0388103a115500c804f026812c08fa00c105e82e01600ad054829813209104255409701c40dc03b01780a401d0007f03c41ca0d006082dc1600a905002441080408002d41600a00206220880140068030016808002200ec441b306001c40a203001780b404000eaa812e03881b806e03001780b401d978180035c440c10588246000fd07c83c41b80d805e02e016a071f107282f01740b505802b815bc53766c4,0x1b881b561af31aaa1a3919d6196518731803177616ec168915ae1507148a142613c3132b12a0122d11e3119a111c10e0107d105b10450fec0f6c0eb80e520dd20cd00c1c0bc60b630ad60a25098b095908db085b080507e0078a06f206750629058404ea0491040703a102fc02bf024c01cc015901340102008400210016000b0000)) else (if page < 26 then (0xf1072834019e0cd06482a410ffe0f10678334192084c440cf06683240e0020f107703b41d00cf066832411c084c440e906783341920208f83b81d80eb06502000fe06e02f00c005e00ef1077033c19a0c90620213c41dc0e706f033c1920c404265e07f83c419e0afd204001fa0c105f02dc1600a00420103c41dc0e106f033c1600af0424001e20e106f0370182091bf057f42358840418208003f81c40c205e02a01400410007e83b01be0d605e4001e20ee070033c16009004702100e20510244001e20e106782bc140084be02000fe07d03a01b008203bc461b308f830010007f0370178060020d6216008f02000c205e028008003e00ef607883b81ce0cf064829ba11c5c1ca0c004001fc0f206e02f00ec0600290106230d9834419e0c004001fc0dc05e0180083c41c80b405982b014a071019f883b41a00cf06682bc14e084d6209e04281fc0bf888b4c0fe06002bc14209104502000bc037010007c03000ee106782d0122084cbe0ee06782c012208e04602100c2051ee06783341940b0050024411c084fe070017c03fc00cc06401c40a38883480fe07503981c00d7064030016c0ac045021010005e01d00c004001f00c003c019e20ee06f033c1960c1050024411c084fd078834019e0cc06082f81600af0540238109dc0d0067833018c0ab0477703041680b305802bc15208e0426b10bf03c41c20d0067830416808404001fc0dc05e02a57f07e83e81e20ce06082000e2051d9847822005e02800c004001f008803bf819c05f00fe6027012008f046ff0380102071020f603a81780ba05802b815a0a48003fc1dc0de06b0304177978c445a60d9850019e0c0057829c1160800180083f81e40e206e030817809203801bd540a7033019006e02f014009e02faa80ce03881b80bc05002780c005e020008803b5884a410007f03701840a00209b00e006e032007801f2f85801fc0d106782000c2020cbc55409702e816c06e01800bc01d4803401840a00490220064023ac4b5016007f038016a07103081500a004902080838016a0900208086aa053825c07102f014009e030017803aaa047822005e02800c004001f008803b4e98881fe0e106703034e833813c07f02ff703b01d00e406e034019e0cd0578213b81c80de068033c15e0849601b00ca03c01800b405200cc004f0184082021,0x1a9c1a3919f019a4193418e8185017fa1797175816da16771620160b15711527148f143813d4135412d4127e11d7114a10e7108410450f840f480ec80e580e290ded0cd10c540bbd0b670af70a4309d00952092308e708ab084807f1074a06db066805ce0568051e04b8044503e1033a02fe027e01fe01b2017300f600a0003c0000) else (0xcbc62207883941820a00388144098010fe06703200fc071028e2207883b81c20df06683201820a004701c40a39781e20c105081c40a204cf807003200f0071028c001e20ee06f834019e0cd065032016009c0488213b81be0d0067827813809b04765e07883240e20510264001e20ee06f834019e0cd06482c011c084038f883841a00cd064830416809104265e07883001680b103881440999781e20cc03881440999783480c005a02000fe071037017806002f00fe5e07883780e20510266901a00cf064830416009f04c0244109fc0e006401f80e20518f83b01800b0056823010006e01800bc04000eec074034019a0c906202c01400910478213b01d00e506202d4167bb8c4411e05a817803e00ec4412e06803241600a004881b806002f016803aaa04b825006e034010406e03001780a401fe20ee06803341920bb05802bc122084ee06803341600af05002441095501e20ee0680334140091042007c01f55019a0c8048823410804c02400bc0579783480e105082471103c41a00c9058028012208e017809fc40e2051008f4235895501ca08003f81c40dc05402080c005e02000f803b58955010007f03c81b80ae05401800bc04001f0077703841ae0d0067833019208f0427883901c20de06b034019e0cd0620213941be0d8068033819a0c9d6255404001fc0fa06e02d815006002f010007c01de20e5070834019e0cd06481c7a01a00c906202841335502fe06e02f00c005e02000f803ba11c5c1e20e006783341920c704802100fe07b03881980a3d08e2e0f107283801ac0cd065032412007f03d81c40cc051,0x126c11ec11a3110910b010670fc20f5f0f130e7b0e0b0da50d590cbf0c730bf50bac0b140a8a0a4109e8094e08c1084407e1076106e106a2062205f30532048b041b039e034802a1023e01f5018200c10000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1704 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3739 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x400000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002002000000002000000010000000000020000000210000000000000010000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3740 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3740 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3740 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3740 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3740 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3740 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3740 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3740 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3740 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3740 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3740 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3740 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3740 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3740 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3740 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3740 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3740 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3740 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3740 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3740 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3740 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3740 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3740 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<3740 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<3740 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<3740 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 40, refAt (1664+i.val)<3740 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1704) : refAt i<3740 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<3740, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1704) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3740, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1704
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4f00ecc228c03b304fd00ecc346c03b300f700ecc0d2403b30a4d00ecc156403b30b0d00ecc052403b3013d00ecc052c03b3045f00ecc0ce403b30bdb00ecc305403b30c2b00ecc156c03b30c6d00ecc33a403b305fb00ecc16fc03b302b300ecc0aa403b303c300ecc159c03b30d1300ecc0f1c03b302dd00ecc076404af0643012bc2d5404af031f012bc29fc04af051f012bc092c04af0ca9012bc130404af025701dbc11ac17d101d9827e8076617b601d982ad807661a2e01d982c280766176e01d9868d8076605d601d9817680766182a01d985f080766064a01d985a380766161601d981908076605ce01d981a68076603e601d9807580766051601d9814880766189e01d9845180766029201d9809e80766029601d980a380766038601d980ec80ede168a03b7863980ede08a603b784de82f9a064b0bf10192c0bb4064b02eb0192c07cc064b00eb0192c0d34064b0d170192c1614064b0bb70192c0a2c064b02910192c2e34064b0c4f0192c228c064b04fd0192c346c064b0a4d0192c1564064b0b0d0192c2f84064b01490192c052c064b01470192c19ac064b0b710192c186c064b06450192c146c064b03390192c2f6c064b0c150192c0c6c064b01c30192c30ac064b055b0192c2d14064b05570192c31b4064b01cd0192c33a4064b05fb0192c2f9c064b034f0192c0acc064b02a90192c0f0c064b08870192c159c064b008f0192c0f14064b001d0192c028c064b00ad0192c05dc064b00b10192c02cc064b06d90192c1b94064b040b0192c0f8c0d310291827e80a461a36029182c280a4617c20291827880a461712029185b180a4616f6029185ed80a4605d60291817680a460ab60291867480a460bf60291832280a4605520291814180a4610fe06608145c07cc051700f70145c03ec051700eb0145c0d24051705850145c2934051705590145c345c05170bb70145c2c3405170be10145c05240517013d0145c052c0517034d0145c13f405170cc10145c0edc051703bb0145c2e6405170c4f0145c346c05170b890145c2d8c051705a10145c0f54051708a30145c0ce405170bdb0145c1bdc05170c2b0145c275c05170a3f0145c0efc051702e30145c2d2c05170b0b0145c14ec1a2901f382c2807ce1a6a01f386a0807ce051601f380f980a4611460291827680a4609de0c528145c0a2c052304f10148c138c1a99028b862980a2e09ca0d3080f9c13f403e7029100f9c156c03e70bdb00f9c161403e70c0d00f9c15fc03e7057300f9c2e7c03e70d3b00f9c30ac03e70d4100f9c34e403e70d3500f9c0d4c03e70d1700f9c2edc03e70be100f9c052403e7013d00f9c052c03e7034d00f9c0d9c03e70d3700f9c2c2c03e70ce700f9c2d1c03e70af100f9c133403e70c5300f9c0b8c03e7060d00f9c333c03e703bd00f9c11ec03e7047d00f9c184403e7028700f9c21e403e7028b00f9c2d1403e70c7b00f9c10fc03e701f30192c1384064b06190192c2e5c064b03250405c0c7c101701d70405c12c410170cbf06654184605c6061182648184608920a588145c0a1c0517028b0308c2d140c23043f030c40ef619ce03bd82a880ef6179e08c88148c350405230d390148c34d405230d170148c161405230bb70148c2c3405230be10148c0524052301410148c04f40523034d0148c353c052305510148c0a44077b0c4f01dec13c4077b04e301dec228c077b0d4d01dec2b3c077b061101dec30ac077b0c3301dec0ce4077b09d701dec31a4077b03bd0405c2214101708770405c0b9c0c61061185f8818461a820611869a8184605220611827881846159e061182878184609c6061186a6818460b0a0611868b81846176e061186278184611460611818c8184606aa0611869c818461a92061186a7818461016061182a881846042e061181a981846149a061182ac81846161a061185f08184602920611809e818460296061181a68184610360611830882ec618da0bb181de82ec601de0bb1817382ec616920bb1858582ec61a0a0bb1836082ec615a60bb1868e82ec6112e0bb1844282ec20c230d170308c16140c230bb70308c2f840c23013d0308c052c0c23034d0308c275c0c230c150308c2bc40c230b470308c2eec0c230b0b0308c184417cd0acf81ea82b3e13a20acf807782e620c230bf10308c16140c230a4d0308c15640c2306c10308c303c0c23004b04e940ef60b0a03bd81a680ef617c203bd868b80ef6176e03bd810b80ef61a9203bd86a080ef61a9e03bd82a880ef61a7203bd869a80ef6052203bd86a580ef6177603bd85f380ef61a4203bd858580ef609e203bd827180ef61a9a03bd862780ef6114603bd818c80ef6101603bd858680ef6029203bd80a080ef6027a03bd80a580ef618da03bd807780ef6173203bd81ea80ef60c2203bd863480ef6110a03bd843b80ef60c4203bd847c80ef6187203bd805180ef20c230bf10308c16140c2305810308c15dc0c230ba10308c29340c2305590308c2c340c230be10308c2b3c0c23081b0308c2fcc0c230c0f0308c286c0c2306ed05cb40a4617e2029182c280a461a6a0291869c80a461a82029186a480a461a9e0291840580a461a2e029185db80a46042e029181a980a46149a029182ac80a4617c2029180a480a4602820291809e80a460296029181a680a4618a6029185b180a4609ca0291827680a4616960291830d80a460c8a0291857880a461a620291845180a461a420291866280a4603ae029180e780a4606720291858580a4618520291814280a4610f2029181488184617ce061185a28184618560611861c818461a0a061185a18184608f20611821f81846013e0611834a818460c220d1f815f8347e14360d1f817a8347e1a8e0d1f83768347e02ca0b968405c2934101705590405c345c10170bb70405c2f841017034d0405c202c1a3f0c53068fc13b41a3f0b4b068fc347c1145080b81908202e1a2e080b85db8202e189e080b82788202e1a96080b84518202e1692080a86a7c35241a9f0d1706a7c16141a9d) (ReplayFast.packedGroup 3 0x1d981a6807661a2e01d982c280766176e01d9814580766052201d985c680766189e01d984518076609fa01d9868d8076601ee01d981a480766149a01d982ac80766161a01d985f080766029201d9809e80766029601d981758076605da01d9817480766064a01d9819080766168e01d985858076603b2025782a08095e0e16025786578095e078e025782e88095e1a6e025782a78095e18da025785b48095e16aa025784eb8095e0a36025780e18095e1866025782ab8095e10360257801f81aea03b3058500ecc2f8403b30d1700ecc2edc03b3032500ecc2d1c03b30b0b00ecc0c8403b302e900ecc0b9c03b302ed00ecc0bac03b301f300ecc03ac03b3034d00ecc0a2c03b3029100ecc2e3403b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb8d012bc313c04af08a3012bc13f404af0d1b012bc293404af0559012bc2c3404af0149012bc04f404af014b012bc150404af0caf012bc0f1c04af0d37012bc0c6404af070b012bc31b404af09d7012bc0dbc04af0c33012bc341404af081b012bc1a4c04af0695012bc1aec04af06c1012bc025c04af008304e94076617e201d980f98076601d6) (ReplayFast.packedGroup 1 0x12bc2fc404af0585012bc2f8404af0d17012bc2edc04af0b47012bc2c2c04af0321012bc07cc04af00eb012bc0d3404af028b012bc0a4404af))))
def a0 : List (Nat × Nat) := [(236,0xcbc0f107783840e2051), (249,0x65e07881c40a204c), (299,0x19781e20e105a023c0e2051), (325,0x65e07883200e2051), (328,0x65e07883841a00cf06482440e204e), (776,0xf1073034019e0ca06402bc14e08e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d9810b8076603f601d985858076603b201fd8451807f6189e01fd869981e9a03f70d1700fdc2edc03f7021700fdc2f8403f7034500fdc02cc03f7058900fdc0d3403f70ce700fdc07cc03f7058b00fdc2eac03f701eb00fdc1e9c03f702e300fdc33dc03f70bc300fdc18a403f70d2300fdc318416fd01f38059807ce0b1201f381ea807ce0a1e01f38075807ce01f601f382b2807ce0ad201f38278807ce05c60cea80ecc345c03b30bb700ecc085c03b30be100ecc02cc03b3058900ecc0d3403b301d900f9c07ac03e70bab00f9c02d403e7058b00f9c03ac0ac901d985f880766149a01d982ac807660a7601d9868b80766176e01d9810b80766161a01d98059807660b1201d981ea807660a1e01d981eb8076609ea01d9844d807660b4201d980a480766027a01d980a580766069a01d982b480766149e01d9842680766061e01d9868280766160e0b0e805ac2fc4016b0a4d005ac1564016b053b005ac345c016b0bb7005ac2c34016b0be1005ac02cc016b0589005ac0f54016b050f005ac0f5c016b04f5005ac0524016b013d005ac052c016b034d005ac2eac016b0d19005ac162c016b06bb005ac03ec016b081b005ac15a4016b06f70587402ce17e200b3868b802ce029200b3809e802ce029600b380a3802ce069a00b3827e802ce0b0a00b385f0802ce149a00b385db802ce0ab200b380f9802ce069200b3807d802ce051600b3805a802ce099e00b382b4802ce16c600b380598076608b601d985ed807660ab601d9810b807661a6601d984518076602ce01d98585807660a7601d980ec807ee1a3201fb835d807ee00c201fb8694807ee06a601fb8661807ee05be0b7c80ecc300c03b30bf100ecc161403b304fd00ecc0d3403b30be100ecc345c03b30bb700ecc0a2c03b301f300ecc0d2403b300b500ecc133c03b300b300ecc2f6c03b3055b00ecc085c03b3045b00ecc34cc03b308a300ecc293403b3055900ecc051c03b3014b00ecc052403b300fb00ecc059c03b30b0b00ecc14ec03b309d700ecc0ce403b30c2b00ecc117c03b303d100ecc168403b3056b00ecc0f6403b30b6300ecc15a403b3013d00ecc099c03b3026b00ecc09b403b30b0900ecc0f4c03b30cc300ecc341403b30d2900ecc1a4c03b3069500ecc018403b3036300ecc2ccc03b306c100ecc2d2c03b3033100ecc2dec03b30a3700ecc350c03b3064b050d4059e1802016785f88059e042e016785ed8059e13ae016782c28059e0672016786158059e17c2016785b18059e0ad2016785268059e0ab2016786738059e19de016781718059e0c1a016783148059e1986016781968059e19720167813b8059e04f60167813c8059e0b1a016785a28059e0aae0167800e8059e089a016782928059e03fa016780fc8059e16b20167830c8059e1436016785a78059e1686016785f38059e04e2016781368059e0396016781418059e013e0167828d8059e138e0167862b8059e18ba00ac8059c300401670bf10059c345c016705850059c2edc01670be10059c07cc016703490059c02d4016704cf0059c2d8c016700fb0059c15a40167028b0059c2934016705590059c05240167013d0059c052c016701470059c0d34016704fd0059c2b040167055b0059c30340167036f0059c30ac0167057f0059c15cc01670b9f0059c059c016705430059c228c016701770059c02cc03b30b0b00ecc339c03b30cef00ecc0b8c03b3060d00ecc18a403b303d300ecc330c03b30cb900ecc09dc03b3027b00ecc163403b30b4500ecc155c03b3001d00ecc329403b301fb00ecc02c403b3019d00ecc286c03b3069700ecc02640d2500b385f8802ce17c200b385db802ce0a8600b38451802ce0a8a00b385b1802ce149a00b382ac802ce18de00b385f3802ce16da00b3818d802ce039200b380e5802ce038600b382c7802ce0a3600b382ab802ce011a00b3801f802ce0dae00b3805981b9202ef04fd00bbc156c02ef0a4d00bbc156402ef0d1700bbc2edc02ef014b00bbc083402ef021100bbc2c2c02ef0c6f05f34059e0b0a016785f08059e1a2e016785db8059e0516016780f98059e06920167805a8059e099e016785b18059e1582016786068059e18560167827e8059e0ab6016785268059e0ab2016780a58059e069a016785b88059e1702016781768059e041a016785f38059e1536016785858059e18de08a2805ac0a2c016b01f3005ac03ac016b0d17005ac1614016b0bb7005ac2f84016b0149005ac04f4016b014b005ac0d34016b04fd005ac313c016b0d1b005ac228c016b0291005ac0764016b00b500b3c2b0402cf054100b3c2dc402cf0caf00b3c0f1c02cf020d00b3c34dc161500b585f8802d60b0a00b5868b802d6176e00b58145802d609fa00b5868d802d603b200b58335802d60a3600b580f9802d601d600b581a6802d6052200b585c6802d60a1e00b581eb802d6078200b582d0802d6189e00b58451802d6161a00b585f0802d6029200b580a0802d6029600b580a3802d6067200b585ed802d6185600b584eb802d60ab600b58636802d6042e00b5818c802d6148200b58674802d60bf600b5830d802d6038600b581a8802d6069e00b58159802d6055200b5818f802d6168a00b581e1802d6110e00b582b3802d6039a00b58047802d6078a00b585f3802d6014600b58056802d602ee00b5805a8059e031e0167836c8059e0d7a016786418059e0d96016780b38095e085e0ae880ecc076404af01f3012bc03ac04af034d012bc345c04af0585012bc2edc04af028b012bc0a4404af0b8d012bc313c04af08a3012bc13f404af0d1b012bc293404af0559012bc2c3404af0be1012bc052404af013d012bc052c04af0147012bc0c8404af0b47012bc2c2c04af0257016ec0ce405bb0bdb016ec30ac05bb09d7016ec156c05bb0c6d016ec0c6405bb05fb016ec0d3c05bb02b3016ec0aa405bb03c3016ec223405bb0567016ec344c05bb03c7016ec230405bb09f9016ec329c05bb066d016ec096c05bb0a2f016ec05d4192d) (ReplayFast.packedGroup 3 0x46d005ac12a4016b0339005ac30ac016b0a4d005ac1564016b0d17005ac2edc016b0be1005ac02cc016b0589005ac0524016b014b005ac0d34016b0335005ac02d403fb0c4f00fec228c03fb017700fec31bc03fb0be700fec301c03fb01fb00fec159403fb00eb00fec31e403fb0bab02c5407ee09e201fb85a582df2016b01d9005ac0ce4016b0c2b005ac116c016b045f005ac345c016b0bb7005ac2f84016b0345005ac02cc016b0589005ac0f54016b050f005ac0d34016b0569005ac1e9c016b00fb005ac162c016b0bad005ac2dec016b04ed005ac228c016b0617005ac05dc016901d9819c80766185601d9822d807661a2e01d985db8076617c201d98059807660b1201d981a68076609fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x45f005ac116c016b01d9005ac156c016b036f005ac0dc4016b021b005ac02d403e70b0b00f9c339c03e7020d00f9c07cc03fb058b00fec2eac03fb01fd0108c1e9c042306170108c0b8c16ed01fd827e807f60ab601fd8059807f60b1201fd80a4807f6069a01fd863c807f60aca01fd8684807ea016b04fd005ac0764016b055b005ac0dc4016b) (ReplayFast.packedGroup 0 0x5ac345c016b0bb7005ac2f84016b00b3005ac1624016b034d005ac13f4016b))))
def a1 : List (Nat × Nat) := [(89,0x32f03c40e2051), (90,0x18881e20c905a82380e2051), (179,0x32f03c41c00d006783301920c105a82bc122080034018006001f), (187,0x31103c41800b1038814404001f), (253,0x7883901c20d0067832411c084)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3910106c0e0c041b077f0106c1374041b03190106c1e3c041b0aa70106c0d84041b02d70106c2ac4041b03970106c231c072901f385f8807ce03ae01f3868b807ce09fa01f380a3807ce13fa01f382ae807ce063201f380ec807ce070601f385c7807ce072201f3805a807ce016601f382c4807ce07aa01f38287807ce07ae01f3827a807ce029201f3809e807ce029601f381a6807ce03e6020d83858083606a6020d82788083609c6020d81c7808360fd2020d85f680836161e020d841a80836041a025783c78095e0d26025781b18095e1966025781cb8095e04220257856d8275a04230bf10108c0c64042303550108c0e440423050f0108c2b4c04230ad10108c225c042303950108c2214042302b302ff4083617e2020d82788083606a6020d80ca808361a0a020d834c808360d4a020d8424808361616020d8393808360ac2020d82b38083618a2020d81548343203e70bf100f9c075c03e70d1700f9c13f403e7014700f9c27f403e7055d00f9c0c6403e701d900f9c0e0c03e70b8f00f9c0e4403e700b500f9c02cc03e7058900f9c0f5403e7050f00f9c0f5c03e704f500f9c052403e7013d00f9c305403e701f30106c0e3c041b07e90106c2fb4041b0c630106c1dfc041b04e30106c2c3c041b01fd0106c0654041b08490106c31d4041b06ed02b0407f617e201fd81c8807f6070601fd83bf807f606aa01fd83c7807f606c201fd8568807f61562039480f9c345c03e704fd00f9c157403e701d900f9c0e0c03e7035500f9c2e3c03e7039100f9c02cc03e7058900f9c0f5403e7050f00f9c0f5c03e704f500f9c226c03e705a100f9c052403e7013d00f9c052c03e7034d00f9c07ec03e706f700f9c337c03e70b0f00f9c2c2c03e70ba5068a40766069a01d982798076609de01d9847a8076618c601d982f9807660bf601d9822d8076616c201d9815480766112a01d9843f8076618aa01d9813d8134203af01d900ebc313c03af0bf100ebc02cc03af058900ebc0f5403af050f00ebc0f5c03af04f500ebc076403af031900ebc07ac03af014700ebc27f403af01c300ebc2d8c03af056500ebc03ac03af058b00ebc13ac03af04e300ebc2c3c03af035300ebc0d3403af0d3d00ebc305403af0c7100ebc0d5403af014900ebc04f403af01d700f9c0e9c03e7039d00f9c05dc03e7019900f9c1e3c03e7036100f9c2b4403e70ab101d64070e03b201c3818c8070e03d601c380a38070e13fa01c380598070e0b1201c381a68070e148201c385d58070e0c3601c380e1807ce0b1601f385a2807ce01d601f38227807ce0aca01f38268807ce09e201f38141817ea03b3014700ecc27f403b300b500ecc0d1403b300b300ecc162403b303d500ecc143c03b3034d00ecc15a403b307a700ecc03ec03b30b6300ecc162c03b30ac100ecc2eb403b30bab00ecc13fc03b30b7b00ecc34fc03b3027104eb4075e028e01d784fe8075e016601d782c48075e069a01d780f58075e063201d780eb80766148201d985d5807660c3601d980e1807660b1601d985a28076601d601d98227807660aca01d982688076609e201d98141817ea03af0bf100ebc0c6403af01eb00ebc0d5403af014700ebc27f403af00b300ebc162403af03d500ebc143c03af03d700ebc13d403af014900ebc050403af013d00ebc052c03af034d00ebc0c8403af0b6300ebc2d1c03af056500ebc2c2c03af00eb00ebc162c03af0d3d00ebc31c403af04eb00ebc117c03af045b00ebc305403af035300ebc138c03af0b0f00ebc075c03b3017700ecc0ed403b3057900ecc2e8403b304d500ecc156403b30d0500ecc319c03b3036100ecc2b4403b30ab103b24075e17e201d782878075e07ae01d7827a8075e063201d780f58075e09d601d782718075e161e01d781a98075e02ea01d780c68075e033201d7840d8075e0f1e01d783498075e06c201d781b18075e156201d781e58075e094a01d780538075e0f6601d781e68075e0dd60c6a80bbc2fc402ef01eb00bbc0c6402ef034d00bbc051c02ef09fd00bbc02cc02ef058900bbc2d8c02ef056500bbc03ac02ef058b00bbc34f402ef0c1500bbc2d1c02ef0b0b00bbc0c8402ef00b500bbc04f402ef014b00bbc1aec02ef09b100bbc0cb402ef058700bbc1bb402ef056100bbc00f402ef0c0f00bbc156402ef04a100bbc2e8402ef055f00bbc072c148500b585f8802d6016600b582c4802d607aa00b58287802d607ae00b5827a802d61a2e00b580a4802d6027a00b580a5802d6069a00b582c0802d617c200b58586802d6176e00b582bb802d6174200b5805a805de0642017785b2805de16c6017785a3805de1146017783d3805de0aca01778585805de01d6017782c5805de02ee01d780eb8076603d601d9869e80766063201d986388076608be01d9822d8076609d601d9860a8076617ce01d982738076609c601d986938076610360b0e80ebc2fc403af017700ebc02cc03af058900ebc159403af00eb00ebc162c03af0b0d00ebc0f5403af077f00ebc1e9c03af0a4d00ebc156403af0d1700ebc2edc03af050f00ebc0f5c03af04f500ebc052403af013d00ebc052c03af04fd00ebc156c03af0c8b00ebc2c3c03af007700ebc30ac03af0c1100ebc341403af0be700ebc1e1c03af01d700ecc0b6c1a5d007781b8801de06de0077803b807660a9a08f680bbc345c02ef0bb700bbc13f402ef0c0b00bbc05dc03b3055b00ecc30ac03b3036f00ecc0dc403b3007700ecc153411ed00b5868b802d6176e00b585f0802d6069a00b5827e802d6016a01d98560807660ab601d981b78076606e201d980ec807ce189e01f38266807ce114601f385b8807ce02ee01f38615807ce00ee01f382a6823da03b30be100ecc345c03b30bb700ecc02d403b30ac100ecc151403b3034500ecc02cc03b3058900ecc0f5403b3050f00ecc0d3403b3056900ecc1e9c03b300fb00ecc162c03b30bad00ecc2dec03b30bc900ecc13b403b308f100ecc228c03b30c8100ecc2d1403b3017700ecc073c198d) (ReplayFast.packedGroup 3 0x58900f4c0f5403d3050f00f4c0f5c03d304f500f4c226c03d305a100f4c052403d3013d00f4c052c03d3034d00f4c07cc03d304dd00f4c13fc03d309d700f4c099c03d3002500f4c13c403d301fb00f4c2bb403d30b7d00f4c2c3c03d302e300f4c2c2c03d30ba5068a4009617e2002580f48009603ca0025868b8009609fa002580a38009613fa002582ae800960632002580ec800960706002585c78009607220025805a800960166002582c48009607aa002582878009607ae0025827a8009602920025809e80096071e002583f48009617da0025863b800960efe0025858780096106a0025810680096032a0025834c800960d4a0025839380096104a0025839280096004a0b9c8106c2fc4041b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f381ea807ce113601f382d0807ce029201f3809e807ce029601f381a6807ce106601f3840d807ce1a2a01f38633807ce169601f381b0807ce177a01f38558807ce1a2201f381ca807ce1a26056680f4c075c03d30d1700f4c13f403d3014700f4c27f403d3055d00f4c0c6403d301d900f4c0e0c03d30b8f00f4c0e4403d300b500f4c02cc03d3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f3805a807ce09ba01f3827f807ce13ae01f38278807ce064201f3868b807ce09fa01f382ae807ce063201f380ec807ce070601f385c7807ce072201f38059807ce0b12) (ReplayFast.packedGroup 0 0x1f385f8807ce028e01f384fe807ce004a01f385ad807ce1616))))))
def a2 : List (Nat × Nat) := [(18,0x1e20e106703241820a104801c40a2020), (59,0x6cc0a2035), (90,0x62207883240e2051), (187,0x4b81e20e1064830416009104781c40a202d), (225,0x7883241820b004882380e2051), (235,0x7883241820b004881c40a2020), (236,0xafe1a4080038419209f04802100e2051), (244,0xf107083241820b004701c40a2020), (249,0x3c41c20c9060828412008f03f81c40a2020), (254,0x6b10bf03c41c20cd064830416a0a004f024010007f037013c082010), (264,0xd6217e07883841a00cd064830414009004001fc0ee06e02f010403e010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b83d3805ae0aba016b80a3805ae13fa016b80a4805ae0282016b81a6805ae09fa016b828e805ae05aa016b813a805ae19e6016b8175805ae05c6016b85d2805ae117e016b812c805ae17a6016b84e0805ae1a56016b8115805ae03be016b85b3805ae04ee016b813d805ae02d60279858b809e60c66027985a2809e606a202798441809e6089a027980e9809e60f4a027985ee809e60ee206ca80b5c345c02d7055d00b5c02cc02d7058900b5c1e9c02d703d500b5c143c02d7056900b5c03ec02d7038d00b5c09d402d70cf300b5c0b8c02d70ba500b5c22fc02d7047b00b5c0f5c02d704f500b5c33f402d70b0f00b5c2e3c02d703d900b5c226c02d705a100b5c04f402d7014700b5c05ac04f3027906814077e09da01df83308077e122601df843c8077e08ea01df80ef8191a04f30343013cc09ec04f305ab013cc0f8c0aad016b868b805ae0166016b82c4805ae07aa016b8287805ae0ad2016b807d805ae071a016b83d3805ae0722016b81eb805ae07b2016b844d805ae0b42016b81b0805ae0c8e016b80ef805ae10f2016b82b3805ae02d60d00812bc2fc404af01f3012bc052c04af013d012bc052404af0d17012bc02cc04af0589012bc0f5404af0147012bc27f404af01d7012bc079404af07a7012bc143c04af0569012bc03ec04af038d012bc0e4404af0cfd012bc26ec04af01e9012bc0f5c04af04f5012bc2c3c04af055d012bc02d404af0345012bc0f6404af089b012bc168404af0b07012bc1a4c04af0695012bc338404af0361012bc0b9c04af02e9012bc0b8c04af0b4b012bc2e9404af0275012bc083404af08bf012bc158404af0259012bc2f4c04af0d2b012bc08ac04af0647012bc077c04af0879012bc159c04af016b0680407ce17e201f38059807ce0b1201f381ea807ce03ca01f3868b807ce03ae01f381c8807ce0f4e01f380a3807ce13fa01f38287807ce0ad201f3807d807ce071a01f3867e807ce137601f381eb807ce09ea01f38587807ce0a4601f382ae807ce016a01f381ec807ce113601f382d0807ce029201f3809e807ce069a01f380f98095e117e0257854e8095e17be0257828e8095e05aa0257813a8095e05c6025785858095e03fa025780cc8095e0d260257834a8095e06c2025781068095e0ac20257812c8095e17a6025786958095e0456025783238095e03be0257843c8095e0ace025780b583402041b050f0106c0f5c041b03d90106c226c041b05a10106c05b4041b016f0106c1454041b01810412407f617e201fd81a6807f6028e01fd84fe807f6153a01fd828e807f61a2e01fd85c7807f6016a01fd8059807f6027a01fd80a5807f609fa01fd835d807f60d8201fd80fe808360ac2020d852f80836007a020d8607808360086020d812a80836070a020d81c3808360aae020d857580836038a09c280fec2fc403fb06c100fec0cc403fb06bb00fec0cb403fb0b8f00fec2f4c03fb0bdd00fec08ac03fb038900fec12cc03fb073101c2407ce17e201f380a5807ce027a01f380a4807ce1a2e01f38059807ce0b1201f381ea807ce028e01f384fe807ce03ae01f380f2807ce0f4e01f38287807ce0ad201f3807d807ce071a01f381c8807ce19fa01f384dd807ce03d201f381eb807ce09ea01f38587807ce171e01f3805a807ce068a01f3840d807ce03e601fd80ca807f61a0a01fd8423807f6109201fd8585807f60b0e01fd82b0807f605c60be280f9c2fc403e700b300f9c162403e707a700f9c0f5403e7050f00f9c15a403e70d1700f9c0e4403e7014700f9c27f403e703d700f9c0f6403e7089b00f9c168403e7014900f9c04f403e7014b00f9c2c1c03e7069300f9c1a5403e70ce100f9c0b8c03e70b4b00f9c2c2c03e706bb00f9c1b0403e7042700f9c10bc0a2901e985f8807a60a1e01e981eb807a609ea01e9867e807a6161e01e985c7807a6072201e981ec807a6113601e982d0807a6064201e985b0807a616b601e981c1807a6161601e9840d807a61a0a01e9835d807a60d8201e983c3807a60d2601e9834a807a6065a01e98213807a6085e01e981b0807a60a2a01e985a5807a6177a01e9866b807a6052601e985af807a619ea0b4280f2c2fc403cb0d1700f2c075c03cb0b8f00f2c0e4403cb055d00f2c051c03cb09fd00f2c02d403cb00b300f2c162403cb03d500f2c226c03cb050f00f2c0f5c03cb04f500f2c168c03cb014900f2c04f403cb014b00f2c0d3403cb04fd00f2c0c6403cb01d900f2c0e0c03cb01e900f2c0c8403cb01e500f9c07cc03fb038f00fec1fa403fb0c6300fec171403fb077f00fec138c03fb0ce700fec2c3c03fb083500fec07f4041b00270106c0654041b078f0106c1a4c041b02110106c0d8c041b09d70106c2954041b0b110106c18e4041b0cb30106c2a4c06e1002785f88009e0efe0027834c8009e0d4a002784248009e0e4e002784128009e0e4a0027820d8009e004e020d850681aca03fb0bf100fec0e4403fb038300fec0e3c03fb077f00fec0c6403fb0b8f00fec305403fb01fd0106c0654041b08490106c31d4041b06ed02b0407ce064201f3818c807ce171e01f381c8807ce0aba01f3844d807ce16b601f38278807ce161601f38385807ce0be601f382fd807ce182a01f38250807ce056601f38154807ce072a01f38446807ce0ace01f3843f807ce1a2601f384ea807ce05be01f384fc807ce04f2065e80f2c2fc403cb01e900f2c0c8403cb031900f2c345c03cb01d700f2c157403cb014700f2c27f403cb00b500f2c02cc03cb058900f2c0f5403cb089b00f2c04f403cb034d00f2c137403cb01e500f9c009403e704ff00f9c128403e70b5b00f9c13c403e709d700f9c2c2c03e7026700f9c09ac03e7026d00f9c07cc041b09d50106c0b7c041b0cfd0106c2f34041b064d0106c32b4041b0d110106c1474041b03630106c21cc041b086d0106c2ab4041b03090106c0e5c041b03890106c1dc4041b03870106c1224041b04870106c26c4041b004b0106c18ec041b009b0106c0dcc0dc1) (ReplayFast.packedGroup 3 0x2798692809e604c2027981c2809e619fe027985a2809e60b8202798632809e6089e02798225809e60e020c548117c1574045f09fd0117c09d4045f0cf30117c0b8c045f0ba50117c22fc045f0b0b0117c11ec045f0b8f0117c2bac045f09c10117c3494045f03850117c08bc04f30cff013cc1704096501df868b8077e171e01df81a68077e153a01df85e28077e169601df81c18077e179201df83fd8077e19f201df86738077e179e01df86438077e099201df813b821f202d700b300b5c162402d707a700b5c051c02d709fd00b5c345c02d7034d00b5c05ac03bf0a9d00efc314403bf0ba501c1405ae034e016b868b805ae0166016b82c4805ae07aa016b8287805ae0ad2016b807d805ae071a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16b81c8805ae171e016b80f2805ae0ad2016b83d3805ae01f6016b81c6805ae19fa016b84dd805ae03d2016b80f9805ae04ae016b80cc805ae032e016b80b58077e0ac201df80ef8078608f601e1813a8078619e601e181758078605c601e1858580786174a01e1845f8078609da01e181178078603c20279812a809e6071202798258809e613ae) (ReplayFast.packedGroup 1 0x5ae028e016b84fe805ae016a016b8059805ae0b12016b81ea805ae0a1e016b868b805ae0292016b809e805ae0296016b81a6805ae09fa016b80eb805ae0aba))))
def a3 : List (Nat × Nat) := [(19,0xd625540a704780dc054027808003e00e), (181,0x3c41920c105801c40a2020), (244,0xd620f10678334192090047821010006e02f00c0040010), (254,0x9703c419e0c906082c013e090038814405e00e), (262,0x1ac41ca07f03d81dc0a8037)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x249815c8092605ae02498124809e619da091480afc009402bf00b300afc162402bf07a700afc0c6402bf01e100afc007c02bf0ce700afc095c02bf01f300afc069c02bf032b00afc159402bf00eb00afc162c02bf04eb00afc13bc02bf0d1700afc0e0c02bf039100afc157402bf035500afc0f5402bf050f00afc052402bf014100afc0d3402bf003100afc00b402bf027900afc057c050703970141c14cc05070cb30141c225c10dd02798012809e60166027982c4809e60f4e02798195809e60632027982b2809e601d6027982c5809e609d602798277809e61a2e027981c1809e6005a02798018809e6069a0279809e809e60282027980a4809e607aa0279805a809e603c2027980f9809e6034e0279800f809e619ce02798131809e60722027982ae809e60a1e027981eb809e609ea02798271809e6161e027981b1809e61966027981cb809e602fa027980bf809e6112e027982c3809e6110a02798123809e60bfe0279815a82e7204c703190131c095c04c7032b0131c13ac04c704ef0131c0e0c04c703910131c143c04c703d70131c13d404c704e30131c2c3c04c703530131c0d5404c705d90131c09cc04c707830131c00c404c7002d0131c02ac04c70ba10131c15dc04c70263013cc057c04f3017d013cc05fc04f30897013cc209404f30587013cc221404f30af9013cc17fc04f3046b013cc0d3c04f302b3013cc160c04f30c3501ca4098e0722026382878098e072e026382998098e05ae0263844b8338a02bf039100afc0d5402bf06c900afc1b2c02bf035100afc12ec02bf05ff00afc222402bf02b300afc1b9c02bf039500afc057c0b61025781958095e067e0257805481762045f0ce70117c21dc045f088f0117c2f3c045f060b0117c1154045f044305a2407161a1a01c5815e8071608e201c5843b8242201b70ce7006dc19fc01b707f3006dc2d2401b70d0d006dc0af41459001f85f88007e03e6001f80cf8007e0332001f80ca8007e0166001f82c48007e0f4e001f80128007e0656001f818c8007e0aca001f80758007e0b16001f82758007e09de001f85f68007e1a2e001f81c18007e171e001f81c88007e03c2001f81a98007e028e001f84fe8007e016a001f81ea8007e027a001f80a58007e1616001f82e28007e0d76001f83608007e065a001f81988007e045e001f83f78007e003e00db81ed8036e07ca00db81f38036e0aaa00db82988036e0d6600db81938036e07f200db81a38036e083600db82188036e0c5600db832c8036e01b601c580e980716097201c5802580e1a003f0bf1000fc0b34003f0353000fc155c003f04d3000fc28c4003f01c5000fc0fac003f0561000fc2574003f0531000fc007c0acd022f85f8808be0296022f809e808be0d82022f8198808be0d76022f868b808be171e022f80a3808be13fa022f8059808be0b12022f81ea808be0a1e022f81eb808be07b2022f844d808be0b42022f8197808be0e62022f80b5808be007a022f8020808be007e022f82c3808be070e022f82b0808be09a6022f8122808be05b6022f82ea808be04a6022f8376808be00aa022f828a8317a03e70bf100f9c02cc03e7058900f9c1e9c03e7002500f9c0cac03e7031900f9c159403e700eb00f9c162c03e704eb00f9c13bc03e70d1700f9c0e0c03e7039100f9c157403e703d500f9c143c03e703d700f9c13d403e704e300f9c2c3c03e7035300f9c02d403e7014900f9c04f403e7034d00f9c1e3c03e7069300f9c084403e7036300f9c275c03e70cb300f9c2b6c072d01e185f880786016601e182c48078607aa01e182878078607ae01e1827a807860f4e01e1801280786065601e1818c807860aca01e18075807860b1601e182758078609c601e185878078609de01e181a980786016a01e1868b80786029201e1809e80786029601e181a680786042e01e1810980786041e01e18105807860aba01e181c880786171e01e185d780786070601e181c280786070e01e185858078602d601e180cc807860f1e01e1834980786042201e181b18078613ae01e186598078615b6039680b5c2fc402d706bb00b5c1b0402d7003f00b5c013409a5002585f880096028e002584fe80096016a00258059800960b12002581ea800960a1e002581eb8009609ea0025868b8009602920025809e800960296002581a68009609fa002580b58009605fa0025810b80096042600258107800960416002582ae800960722002585c780096070a002581c3800961616002580f080096071e002583f4800960f4e00258012807ce177201f380ec807ce09d601f381c1807ce06a601f38271807ce1a0a01f38587807ce0f1e01f3840d807ce042201f383d4807ce0e6201f384288275a03c30bf100f0c05ac03c3020b00f0c2c2c03c3021700f0c345c03c3020f00f0c0e1c03c3021300f0c0e1403c30b8f00f0c0e4403c302fd00f0c0bb403c302f900f0c051c03c309fd00f0c02d403c300b300f0c162403c303d500f0c143c03c303d700f0c13d403c3014900f0c04f403c3014b00f0c0d3403c301d700f0c0e0c03c307fb00f0c07cc03c301e10117c15a4045f00fb0117c0e34045f0cfd0117c2c3c045f081b0117c1aec045f06c10117c00fc045f004d026940786042e01e180eb80786070601e1810980786070a01e185c780786041601e1827880786177a01e180f0808be03ca022f82a7808be179a022f827f808be1502022f84eb808be04f6022f85e88155a03e7016b00f9c082c03e7021700f9c345c03e70b8f00f9c0d3403e7014700f9c27f403e702ed00f9c075c03e7038300f9c1fec03e70b0b00f9c0e4403e7055d00f9c0bf403e700b500f9c02cc03e7058900f9c0f5403e7089b00f9c168403e7014900f9c04f403e7014b00f9c077c03e7058b00f9c03ec03e7039300f9c13c403e701e100f9c079403e704ff00f9c128403e709d700f9c345403e7026f00f9c277c13a901e5826e81c2a03c3026500f0c098c03c309d700f0c13fc0e1501df813a833ca03af034b00ebc0ca417bd) (ReplayFast.packedGroup 3 0x1f80e28007e03c2001f81ea8007e0a1e001f81eb8007e09ea001f82718007e161e001f80a38007e13fa001f805a8007e1136001f82d08007e1a2e001f80a48007e0282001f809e8007e09fa001f82ae8007e0722001f80f98007e034a001f80d38007e003e015f86738057e1692015f81178057e04ae015f81318057e02be023984eb808e6182a0239831c808e61622023981b8808e600ee0239819d808e6072a023982c1808e60aee023985d0808e60492023981cb808e604f20239836e808e60d96023980ae808e606c6023980bf808e602f6023982c3808e60b3a0239811c80a0e05a20652813cc0cac04f30351013cc0ffc04f304bb013cc12dc04f3070702b34092613ae024981b8809260632))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc1500afc143c02bf03d700afc13d402bf04eb00afc138c02bf0b0f00afc226c02bf05a300afc05f402bf017f00afc225c02bf082500afc161c02bf088500afc1bb402bf05ff00afc158402bf0aa500afc144c02bf01a503b04007e069a001f80598007e0b12001f83d38007e0aca001f80758007e0b16001f80128007e0656001f818c8007e09d6) (ReplayFast.packedGroup 0 0x2bf))))
def a4 : List (Nat × Nat) := [(15,0x3c419c0c906082400e2051), (18,0x1e20c906081c40a2020), (109,0x7883841be0d006703341920b0057829810c084), (175,0xd6262308003841a00cd064830416a0b005002000fa07b03881a00a804f), (181,0x2aa04b80dc03001780b405200e), (226,0x7883941c20df068033819a0c9), (235,0x1dc0d0067830413e084), (239,0x3c41dc0e50678334192084), (240,0x3c419c0c906082c40e2051), (242,0x8003841bc0d00648304168084), (279,0x7703901be0ce06582c015e084), (292,0xd203f41e20e1066830417c0bd0580280108040), (299,0x2000c105f02c007a021), (316,0x1ac4b5057f0bc04001c20d004001fc0f206802e8150070021)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17700aec0c8402bb0b5700aec2c2c02bb06bb00aec1b0402bb007900aec214402bb005100aec014c02bb0cdd00aec134c02bb015d00cdc011415d1007985f8801e60a8a0079803c8066e0106019b83678066e12be019b8052812da02ef055d00bbc13fc02ef007700bbc160c02ef057700bbc2e8402ef054500bbc151c02ef08bf00bbc13bc02ef032b00bbc0dd402ef037100bbc05dc03370ce700cdc2e8c03370b7902a9405de17e2017781ba805de0aba0177827f805de00ee017782c1805de0aee017785d0805de06de017782a2805de1616017785d7805de0d76017780bb8066e0fde019b80cd8078600f201e18041807860d9e01e184af80786014a04b680cdc2fc40337054500cdc151c033708bf00cdc13bc0337032b00cdc13fc0337037100cdc15840337085100cdc2de40337022500cdc087c033700a100cdc1bec033706cf00cdc0fd40b21017785f8805de0d76017785c7805de0e620177801e82012021f00350087c345c021f03750087c1574021f00b50087c13f4021f001f0087c156c021f04ff0087c01dc021f05830087c15dc021f0ba10087c1514021f034d0087c13c4021f010f00bbc0cac02ef054700bbc1c2c02ef08bf00bbc0bac1715010f85f88043e006a010f82788043e1a2e010f85c78043e0722010f81ba8043e016a010f827e8043e003e010f82ad8043e09fe010f80a48043e027a010f80a58043e069a010f80bb8043e021e019b85be8066e1716019b81908066e16b6019b81c18066e10ae019b80af82c2a021f034d0087c052c021f013d0087c0524021f0d170087c02cc021f05890087c0f54021f00b50087c007c021f04fd0087c156c021f04ff0087c01dc021f05830087c15dc021f0ba10087c00d4021f03750087c0444021f010f00cdc2e3c0337039100cdc15140337050f00cdc0f5c033704f500cdc226c033705a100cdc0bac033702e300cdc0b7c033708f500cdc2c2c03370b0f00cdc0e0c033707fb068a405de069a0177868b805de06ea0177801a805de022201778278805de07220177805a805de09fa0177800f805de0ab60177827f805de0166017782c4805de07aa01778287805de07ae0177827a805de02920177809e805de0296017780bb8066e177e019b81758066e05be019b847a8066e161e019b841980e0a02ef0bf100bbc2e3c02ef039100bbc0dd402ef036f00bbc0c8402ef0b6100bbc2d6c02ef038300bbc2c2c02ef083300bbc057c02ef039900bbc29dc02ef02df00bbc02dc02ef0d1100bbc1aec02ef06c100bbc159c02ef040d00bbc1a8c02ef03eb00bbc025402ef04d300bbc010c1009010f85f88043e09e2010f85c78043e0722010f81ba8043e06e2010f82a28043e153a010f85a58043e190a010f80fd8043e0a9e010f81c18043e1616010f81908043e1a22010f86788043e0f06010f82b38043e1686010f84f58043e04f6010f82ab8043e02be010f803a8043e14ee010f8087805de016e017781cc805de0d7601778186805de179a017784ff805de008601778159805de05920177856f8158202bf0bf100afc02c402bf0a75036b4044609e2011186848044616960bbc801ac345c006b0b8f001ac0e44006b0375001ac1574006b00b5001ac13f4006b001f001ac156c006b04ff001ac01dc006b0583001ac15dc006b0ba1001ac0dc4006b0545001ac02cc006b0589001ac0f54006b050f001ac0f5c006b04f5001ac0f64006b089b001ac1684006b0149001ac04f4006b014b001ac0d34006b0569001ac1e9c006b00fb001ac162c006b0cfd001ac2c3c006b09bb001ac0094006b0cdb001ac07a4006b0037001ac01d4006b08bf001ac13b4006b0a9d001ac00d40223051d0088c09d4022304e10088c341c0223011100afc21e402bf0a2d00afc220402bf065100afc19c402bf046103114044604ee011181588244a00eb0bf1003ac1fec10ad00378171800de178200378679800de03be003785e4800de19f200378643800de10fa00378144800de04ee04c8801ac0dd4006b0cfd001ac2c3c006b04ed001ac2a74006b047d001ac0b54006b0275001ac31ec006b0839001ac2d14006b027b001ac33fc006b0661001ac1c34006b0913001ac0e14006b0879001ac10f4006b02af001ac19bc006b0651001ac1d94006b023b001ac335407110025801b80096006a04b6800fc2fc4003f00b5000fc02cc003f0589000fc0f54003f050f000fc0f5c003f04f5000fc345c003f0149000fc04f4003f014b000fc051c003f034d000fc13f4003f09fd000fc0094003f032b000fc007c00eb034b003ac057c00eb055d003ac0e4400eb0b8f003ac05dc00eb0569003ac03ec00eb0111003ac162c00eb0cfd003ac2c3c00eb01c3003ac2f5400eb0329003ac2a7400eb0bd3003ac2a6c00eb072b003ac2bac00eb0561003ac0bb400eb0b0b003ac095400eb05cf003ac0e2400eb0371003ac2a7c00eb09d7003ac066400eb0197003ac066c00eb00ab003ac00dc00eb0035003ac07f400eb04b7003ac349400eb0ba1003ac0e1400eb0577003ac33fc00eb0583003ac155c00eb0075064d4070e09fe01c386488275a02ef0d1700bbc057c02ef055d00bbc007c02ef002500bbc051c02ef09fd00bbc02d402ef034d00bbc13f402ef031900bbc13c402ef01e500bbc117c02ef045b00bbc13fc02ef09d700bbc076402ef08bf00bbc00c402ef002d05ce4057e003e015f80a38057e13fa015f810b8057e16c601c2800fc2fc4003f0025000fc0cac003f0147000fc27f4003f00b5000fc02cc003f0589000fc0f54003f050f000fc0f5c003f04f5000fc0524003f0141000fc04f4003f034d000fc13f4003f07a7000fc1594003f0319000fc03ac003f058b000fc13ac003f0353000fc138c003f04ef000fc2c3c003f01e1000fc007c02bf01c300afc34f402bf0c7100afc117c02bf045b00afc305402bf00a900afc07cc02bf017700afc063402bf019900afc1a4c02bf015f011cc1d9c047302d7011cc235c047306eb06714057e0f66015e80f9c13e40739) (ReplayFast.packedGroup 3 0x17780ca805de033a0177856b805de0dae0177845f805de03b201778186805de062a01778188805de161e017783b2805de0ece01778404805de0112017783f68214202bb0bf100aec02cc02bb058900aec043c02bb056500aec00d402bb0d1700aec2e3c02bb039100aec0dd402bb055d00aec02d402bb04fd00aec007c02bb055b00aec13fc02bb007700aec160c02bb057700aec2e8402bb036f00aec151402bb03d500aec143c02bb03d700aec13d402bb089b00aec168402bb014900aec050402bb013d00aec052c02bb014700aec151c02bb08bf00aec076402bb030d00aec0c5402bb031100aec2c3c02bb076500aec1d9c02bb080900aec231c02bb01a500aec066402bb019d00aec069c02bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17785c7805de0722017781ba805de0aba0177827e805de003e017782ad805de0a8a0177805a805de07aa01778287805de07ae0177827a805de02920177809e805de0296) (ReplayFast.packedGroup 0 0x17785f8805de02ba01778059805de0b1201778087805de0aca0177801a805de1a2e))))
def a5 : List (Nat × Nat) := [(15,0xf106483040e2051), (18,0x5a82bf8184082021), (26,0x1e20e006482400e2051), (27,0xf1068033c19a0c90578238108071), (58,0xc465540d9847815c09002f015004001f), (60,0xb5057f0bc050018008003e81e40d003701980c004e021), (135,0x1e20cf06482400e2051), (136,0x7883841a00cf0668324108071), (174,0x1e20c904801c40a2021), (175,0xc461b308f830010006e01800bc04000e), (187,0x2fe0f106482400e2051), (225,0x62307002d4120021), (249,0x15809e04e0260058021)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb50087c13f4021f001f0087c156c021f04ff0087c00d4021f00fb0087c3324021f05650087c03ac021f058b0087c021c021f032b0087c0d34021f07770087c0bf4021f02f30087c0bd4021f0bab0087c2e0c021f0d2d0087c0754021f028f0087c1384021f02b503004021e17e20087801a8021e016a0087827e8021e003e008782ad8021e09fe0087803b8021e0b06008782a28021e0166008782c48021e07aa008782878021e07ae0087827a8021e02920087809e8021e0296008781a68021e021e0087836b8021e0da6008780ae8021e010e01a780cc8069e01f601a786648069e0a0e01a782b28069e01d601a782c58069e033601a780d38072602ee01c983bb8072605fa01c9817580726175601c9869080726064201c9853882c2a034f0bf100d3c02cc034f058900d3c02d4034f04fd00d3c007c034f055b00d3c13fc034f054500d3c00d4034f014900d3c052c034f010f00d3c1b5c034f06d300d3c0574034f00fb00d3c3324034f056500d3c03ac034f058b00d3c141c034f008700d3c0664034f013d00d3c0d34034f02f900d3c0ba4034f0bab00d3c3484034f032100d3c29c41615019b85f88066e0da6019b82a28066e05b6019b816b8066e0ece019b85918066e0146019b82ba82e7a02ef00b500bbc13f402ef001f00bbc156c02ef04ff00bbc00d402ef00fb00bbc02cc02ef058900bbc332402ef056500bbc03ac02ef058b00bbc0d3402ef01c500bbc059402ef050700bbc345c02ef017700cdc11dc0337087700cdc18c40337061f00cdc09fc033701cf00cdc2f1c168901778664805de038a017780b2805de02ee019b843b8066e0c3e019b85c38066e03aa019b832a8066e056a04e080bbc0aa402ef04bb00bbc1eec02ef02fd00bbc2d4417050165843e8059605760165815e8059608ee0165827080596039207ba807dc00d401f70345007dc02cc01f70589007dc0f5401f7050f007dc0d3401f70569007dc1e9c01f700fb00b2c2d8c02cb058b00b2c2eb402cb0b7b00b2c2f2402cb0cf900b2c23c402cb0b4500b2c073c02cb028700b2c132402cb061f00b2c09dc10f9008785f88021e003e008782a28021e09fa008782ad8021e006a008780a48021e0296008780878021e0dae008783698021e02ba0087805a8021e068a008780598021e0b12008781ea8021e0a1e008781eb8021e09ea0087809e8021e069a00878043805960ad2016583d38059601f6016582c58059619fa016585d680596161e016585bd8059606a60aa88043c2fc4010f001f0043c1514010f04fd0043c156c010f00350043c0524010f014b0043c043c010f06d70043c1b4c010f015d0043c02d4010f00b30043c1624010f03d50043c143c010f03d70043c13d4010f013d0043c021c02cb016503b3405760676015d821c80576086e015d84ee8057606f2015d810a80576059a04a28087c2fc4021f00350087c02d4021f04fd0087c007c021f055b0087c13fc021f00770087c160c021f05770087c2e84021f00b30087c1624021f03d50087c143c021f03d70087c13d4021f01490087c04f4021f01470087c046c021f00b10087c0674021f010f00aec1d9c02bb015d00bbc313c02ef016500bbc0dec02ef045d00bbc116402ef052f00bbc281402ef038100bbc278402ef037700bbc1564158d016585f88059606220165801a80596016a0165827e80596003e016582ad8059609fe01658059805960b12016581ea805960a1e016581eb8059609ea016580a480596027a016581a680596199201658283805960a82016582b2805960f22016583bc80596161e016580758059606a6016582c5805960d260165816b805960572016580e28059606c60165855b817b202bb0bf100aec02cc02bb058900aec0f5402bb050f00aec0f5c02bb04f500aec043c02bb076700aec067402bb011b00aec00d402bb034500aec052402bb013d00aec051c02bb034d00aec281c02bb056900aec1e9c02bb00fb00aec2d8c02bb058b00aec33f402bb0bad00aec0b5c02bb0b0f00aec2dec02bb0cf300aec2f2402bb035300aec23c402bb069300aec252c02bb069500aec2d1402bb0ba700aec0a1c02bb068d00aec132402bb028104134043e17e2010f80ce8043e0236010f801a8043e09fa010f800f8043e0ab6010f805a8043e068a010f80598043e0b12010f81ea8043e0a1e010f81eb8043e09ea010f80a48043e027a010f80a58043e028e010f81a68043e021e015d8503805760ad2015d83d38057601f6015d82c58057619fa015d85d680576161e015d85bd8057606a6015d8349805761296015d834a805760fda015d80be80576104a015d80b782142021f0bf10087c0674021f011b0087c0f54021f0c4f0087c021c021f037b0087c2814021f03810087c27dc021f037f0087c3334118d008785f88021e189e008781b28021e09fe008781ea8021e0a1e008781eb8021e09ea008781ec8021e1136008782d08021e1992008782a08021e161e008786448021e0d2a008783f68021e0d26008781b08021e10a2008780be8021e02f6008780b28021e02de008780b68021e0eca008784128021e0a2a0087818a8021e0566008781648021e0bca00878204813a2006b0bf1001ac02d4006b04fd001ac007c006b055b001ac13fc006b0077001ac160c006b0577001ac2e84006b00b3001ac1624006b03d5001ac143c006b03d7001ac13d4006b0d17001ac0524006b013d001ac052c006b034d001ac1574006b0375001ac0e44006b0b8f001ac00d4010f010f0043c1594010f07e90043c0574010f01770043c021c033700b100cdc2b5c033708bf00cdc07640337030d00cdc0c540337031100cdc2c3c0337076500cdc1d9c0337080904634021e17e2008781c88021e06ea0087827f8021e0a8a0087836b8021e0da60087819f8021e010e019b81cb8066e0622019b816b8066e0fd6019b847a8066e0706019b83bf8066e1552019b81cc8066e09c6019b84398066e055206668043c1574010f00a50043c0284010f04b70043c021c1009) (ReplayFast.packedGroup 3 0x878043803ae01d600fb822e803ee08b200fb84f3803ee09ce00fb82b4803ee189e03768075c021c01d7032b0075c00d401d700b50075c13f401d7001f0075c156c01d704ff0075c02cc01d705890075c0d3401d700fb0075c332401d705650075c03ac021f058b0087c043c02bb02f100aec0bd402bb02f900aec2e0c02bb0b8700aec075402bb071500aec0ad409c1010f81a68043e016a010f827e8043e003e010f82ad8043e09fe010f801a8043e01f6010f86648043e0166010f82c48043e0aca010f80758043e0b16010f808780576038a015d8043805760656015d80bb8057602ca015d8179805760976015d82ff8057610ee015d815a8057611e6015d80ea81382021f00b30087c1624021f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x89b001ac1684006b036f001ac0dc4006b04ff001ac12a4006b0c7f001ac11b4006b046b001ac086c006b0a4d001ac2c34006b0c2b001ac1784006b05db001ac1564006b053b068a4007e0166001f82c48007e07aa001f82878007e09fa001f805a8007e003e003582a2800d60ab60035827f800d600ee003582c1800d60aee003585d0800d6006a) (ReplayFast.packedGroup 0 0x1ac143c006b03d7001ac13d4006b0b0f001ac2c2c006b08a1001ac0ce4006b))))
def a6 : List (Nat × Nat) := [(15,0x7883240e2051), (26,0x6b10d984001fc0e505a82c015c09e04001c40dc030), (178,0x1d00e4070837c1ba0cd06482d0122084), (205,0x3a097e836614007883b419a0c00400144060020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1782ad8005e09860017818c8005e0536001782788005e003e0017819a8005e026a001785988005e00ee0017822f8005e08b6001780778005e0656001781378005e03c6001781368005e17220017800b804060fea0101840d8040602a20101835d8040606b60101809380406065a010182af8040609660101830280406178a0101818d8040608760626807bc13f401ef0ba1007bc15dc01ef0035007bc156c01ef0319007bc143c01ef03d7007bc13d401ef03d9007bc226c01ef05a1007bc0a6c01ef04f1007bc0dd401ef0b8f007bc03ec01ef0b0b007bc01b401ef0077007bc117c01ef00ef007bc0cac01ef026f007bc078c01ef0267007bc0e0c01ef07fb007bc03dc02030b0f0080c237c02030d1500ae403de09e200f7814d803de063200f781ba803de00ee00f7807582f3201df04fd0077c2e8401df05770077c00d401df055b0077c0c6401df050f0077c0f5c01df04f50077c226c01df029b0077c13c401df001f0077c17cc01df05fb0077c221401df02b90077c0aac01df07670077c1d9401df01230077c02cc01df09d50077c0b7c153100b385f8802ce026a00b38463802ce03460150803bc1374034d003582c0800d609fe0035844f8160a003f04fd000fc0d34003f0147000fc052c003f013d000fc0504003f0149000fc345c003f00b3000fc1624003f03d5000fc143c003f03d7000fc13d4003f001f001ac158c006b09f1001ac03bc006b0101001ac03dc006b0565001ac15a4006b058b001ac13c4006b0035003bc26fc00ef0391003bc2e3c00ef00fb003bc2c2c00ef010f003bc05dc00ef0383003bc1fec00ef018f003bc0c6400ef030d003bc0c5400ef0311003bc151400ef055b003bc2c3c00ef0765003bc1d9c00ef007700eac20cc03ab0a9100eac160c03ab0d0500eac15dc03ab0ba103c14063e17e2018f85c78063e069a018f82788063e01f6018f83fd8063e1616018f81c88063e0aba018f84df8063e034e018f81958063e09ba018f82a28063e0ab6018f803b8063e02be018f82c18063e10ae018f853b8063e0aee018f84198063e016e018f80c780756174201d581cc807560d8201d5816f80756014a01d582fa8075608c601d582708075608ce01d580e780756050e01d5843c807560aaa01d5823a8075600a201d5848b8161a039f061f00e7c1884039f02d502a84072608ea01c98239807260c9e01c9848c807260936065e8052c143c014b03d70052c13d4014b02bb0052c2214014b02b90052c1654014b08970052c1d9c014b00a503d84069e0be601a7827d817ea02ef010f00bbc02cc02ef058900bbc0f5402ef050f00bbc007c02ef056300bbc040402ef056900bbc03bc02ef056500bbc13c402ef00f700bbc162c02ef014700bbc27c402ef034d00bbc2e2c02ef04d700bbc0bac02ef05f300bbc13ec0bf5010f868b8043e006a010f81c88043e0aba010f84df8043e0166010f82c48043e07aa010f82878043e003e010f82b18043e0202010f82b48043e01de010f82b28043e028e010f84f88043e07ae010f827a8043e0292010f809e8043e069a010f827e8043e09fe010f84eb8043e0ab6010f818c8043e021e0177845f805de17be017785b0805de13ca0177854e805de0dd2017784f7805de05d2017781a7805de04b201778130805de161e017782b0805de158a01778551805de154a017783b2805de034a07048087c13f4021f0d170087c00d4021f09bf0087c13fc021f055b0087c275c021f055d0087c1284021f045b0087c117c021f034d0087c051c021f00b30087c007c021f05630087c27c4021f05890087c03bc021f05650087c03dc021f058b0087c0f54021f050f0087c0404021f05690087c13c4021f00fb0087c2c2c021f0b8f0087c0e44021f089b0087c1684021f01490087c04f4021f014b0087c00b4021f07fb0087c0574021f0d150087c043c02ef09d500bbc099402ef026f04ef40576171e015d82788057601f6015d83fd80576137e015d827f805760ab6015d818c8057613ae015d82ae805760942015d822f805761616015d81c8805761136015d82a8805761696015d868780576112e015d80ae805de13aa017785e6805de04ce01778334805de152e0177854c817ea02bb0bf100aec157402bb045f00aec116c02bb09bf00aec13fc02bb09d700aec00b402bb055b00aec0c6402bb0b8f00aec0e4402bb083300aec342c02bb0d0500aec0e5c02bb069300aec235c02bb02d700aec0d8c0fd5010f868b8043e006a010f85c78043e069a010f80a38043e0166010f800f8043e0ac6010f84f88043e0b12010f80778043e0aca010f807b8043e0b16010f81ea8043e0a1e010f80808043e0ad2010f82788043e01f6010f83fd8043e0aba010f822f8043e08b6010f84df8043e09fe010f84eb8043e005a010f827e8043e0ab6010f85858043e0722010f81eb8043e09ea010f844d8043e0b42010f80a48043e0282010f809e8043e0296010f80758043e1a2a0b0e807dc0b8c178100eb816a803ae08fa00eb823d803ae063200eb84df803ae09fe00eb84eb803ae08be00eb8278803ae05be00eb8184803ae090a00eb8240803ae058a00eb8163803ae0eca00eb84fc803ae070a00eb81b1803ae011e00eb8018803ae04d600eb8136803ae04ce00eb831d803ae0ce600eb8043803ae0cce00eb82fa803ae0ece00eb81a8803ae0a5a00eb811f803ae0baa00eb805a803ae01460386805ac2fc4016b06cb005ac063c01590087823a82fba006304f10018c19a400630a970018c17ec00630a990446400b60062002d801682e72006b00b3001ac1624006b03d5001ac143c006b001f001ac158c006b0101001ac15a4006b00ef001ac1594006b04f1001ac03dc006b058b001ac051c006b09f1001ac0524006b013d001ac052c006b034d001ac13f4006b0b63001ac313c006b0cc9001ac2dd4006b0bc5001ac0bac006b02ed001ac0b8c006b02df001ac00d4010f055b0043c07ac010f0ce90043c17ec010f061b0043c2214010f028d0043c11cc09a1) (ReplayFast.packedGroup 3 0xba1000bc15dc002f0035000bc156c002f0319000bc0a6c002f04f1000bc158c002f0101000bc2c2c002f0b13000bc01dc002f045f000bc005c01df01eb0077c01b401dd001782788005e05360017827e8005e1742001782bb8005e006a001782ad8005e0632001780808005e16260017803b8005e08be001785858005e0a1e001781eb8005e07b20017844d8005e0b420017800f8005e01ee001782618005e002e010f84ea8043e05be010f80778043e16ea010f81958043e04de010f81338043e0642010f85e68043e11a2010f816a8043e0612010f81ad8043e058e010f80a88043e0abe010f80a982aea0203020b0080c2cec01f5001785f88005e01ee0017827e8005e1742001782bb8005e006a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4fd007bc15dc01ef0035007bc156c01ef0319007bc03bc01ef029b007bc13c401ef02df007bc182401ef0bcd007bc193401ef0309007bc11f401ef0485007bc120401ef02c5007bc18ec01ef0087007bc199c01ef05f5007bc1d9c01ef052d007bc04c401ef023f007bc17540af100ef814d803be09e200ef8275803be13ea0110800bc13f4002f) (ReplayFast.packedGroup 0 0x7bc0d7401ef))))
def a7 : List (Nat × Nat) := [(11,0xd6265f2d483c41c20cf066832010007103601780a8041), (15,0x3c40e2051), (22,0xafe09c04c010404201f), (24,0x2000ff07d83b81c20d0067830414009c), (26,0xbf61b3), (59,0x8003841bc0d00668304168084), (67,0xf807b83641900a1), (82,0x35896a0afe17c070837419a080036017c0a8041), (89,0x6b104001fc0fa07903881b00d005e02a014006002f), (90,0x10007d03d01b00b804101e00e0060020), (117,0xe820ff07883941c20d006783341900c105a82c012008003600c0040010), (119,0x4001e20e10678334192071), (123,0x1d04ba60ff078838419e0cd05f02f01700b505802840e206d), (125,0x3c41bc0d0067833415e084), (128,0xf106f034019e0cd06082bc0e2049), (211,0x8003841bc0d006682d0140084), (228,0x10007f83f01dc0de06c835c1a00cf), (231,0x3c41b80d0066832819008c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x290075c017c01d701530075c064c01d700890075c09bc01d7026b0075c099c01d70bcd0075c2c3c01d708df0075c1e1c01d706c10075c228c01d70b950075c0cc401d700a70075c155401d707590075c014401d705790075c161c01d702db0075c175401d7046f02954029e169600a781438029e0c5a00a7855c8029e04fa0b5e8044c2fc4011304f10044c0a6c011303190044c040401130b130044c01dc0113045f0044c2c2c0113006d0044c143c011303d70044c13d4011303d90044c226c011305a10044c0d540113001f0044c17cc011305fb0044c14cc011302b90044c0aac01130a990044c1d9401130b0f0044c237c011301230044c05f4011306b50044c1b04011301510044c05840113042b0044c04bc15d10017844d8005e0536001782788005e09fa001785d08005e0aee0017801a8005e0ab60017818c8005e01de001782b18005e0202001785898005e00ee0017822f8005e002e008980448029e0aa200a7854e8029e169600a786878029e172200a784198029e13aa00a785e68029e04ce00a782f98029e0bf600a7854b82a62011304f10044c0a6c011304fd0044c2e84011305770044c00d40113055b0044c040401130b0b0044c0c64011300ef0044c143c011303d70044c0f640113089b0044c16840113047b0044c2344011300a70044c022401d701e30075c099c01d700eb009dc2e4402770435009dc20cc027709d5009dc0b7c02770609009dc14040c59008985f88022609e20089814d8022609fa008985d0802260aee0089801a802260ab600898080802260112013b8585804ee00da013b8589804ee0632013b8287804ee07ae013b827a804ee07b2013b81aa804ee003e013b82f9804ee0bf6013b8442804ee0556013b8239804ee112e013b8611804ee09a2013b832f804ee02a2013b85b0804ee05be013b80d1804ee1722013b856982c3a014f00a7009dc13c40277029b009dc13f402770ba1009dc15dc02770035009dc156c02770101009dc2c2c0277050f009dc0f5c027703d9009dc226c027705a1009dc234402770089009dc01b402770355009dc0a1c02770879009dc225c027700eb009dc04ec0a6500eb827e803ae174200eb82bb803ae006a00eb82ad803ae09e200eb814d803ae020200eb8589803ae168a00eb8585803ae0a1e00eb81eb803ae07b200eb844d803ae0b4200eb8468803ae011200eb8036803ae063200eb803b803ae01de00eb827a803ae003e00eb8195803ae03d600eb8137803ae03c600eb8133803ae172200eb85d2803ae106600eb84ea803ae05be00eb8075804f61596013d81ad804f6058e013d80a8804f60abe013d80a982aea02770417009dc21e402770347009dc11f40277047b009dc13c40277029b009dc13f402770577009dc00d40277055b009dc0c6402770101009dc2c4c02770077009dc2c2c0277001f009dc17cc027705fb009dc0a34027702ab009dc308c02770151009dc0644027705af009dc1ec40277004f009dc0cfc02770579009dc083c155900a782788029e053600a7827e8029e174200a782bb8029e006a00a782ad8029e020200a785858029e0a1e00a781eb8029e07b200a7844d8029e0b4200a784688029e011200a780368029e063200a785898029e00ee00a7827a8029e003e00a7828a8029e023e00a780a88029e02f200a780ac8029e032200a7807b8029e0be600a784428029e057200a783b38029e112e00a78053804ee0f62013b8146804ee067e013b8051804ee0af2013b810782ab201ef0bf1007bc2c2c01ef0ba1007bc07ac01ef026f007bc078c01ef026d007bc2e4401ef010f007bc2e940d7500a7818c8029e0a1e00a781eb8029e09ea00a7814d8029e09e200a782f98029e0bf600a784428029e069e00a781558029e112e00a782398029e0eca00a783d88029e0cbe00a78053803de05be00f7836c803de02c20b0e8044c2fc401130b0b0044c01b4011304f10044c0a6c011304fd0044c2e84011305770044c00d40113055b0044c0c6401130b130044c01dc011305810044c143c011303d70044c13d40113089b0044c16840113035d0044c04ec0113013f0044c03dc011305f30044c17ec011308850044c0ae40113034f0044c0aac011304730044c1d9c011307650044c04c4011301290044c04bc011305790044c2ba40113013d0044c083c0113024b0044c2ab401130c070044c07bc0113028d0044c1bb4011305d50044c1344011305610044c0cc4011303210044c02240283016900a0c1b0402830175036c4005e17e2001782788005e05360017827e8005e1742001782bb8005e006a001782ad8005e0632001780778005e0ac6001780808005e16260017803b8005e1616001782c08005e0a1e001781eb8005e09ea0017844d8005e0b420017800b8050606ba0141809d8050602860141807b805060be6014182fd80506110a0141815c80506055601418239805060ece014183b28050602620141809480506025e014182bc8050615d2014181078050604960141809e80506155a014186038050603de014180e980506051a01418376805060baa014185a28050609a2014182b080506066201418515805060642014180b4805060d82014185878050603320694809ec226c027b05a1009ec143c027b03d7009ec2d2c027b0ab9009ec0a140b3900f785f8803de028600f7809d803de06ba00f78278803de053600f7827e803de174200f782bb803de006a00f782ad803de063200f78589803de00ee00f78585803de0b0200f78287803de07ae00f7827a803de065600f780f5803de04de00f780f1803de04d600f78136803de04ce00f785c8803de174a00f7807b804f6161e013d840d804f60d76013d8360804f6065a013d8215804f6021e013d85a5804f6178a013d855c804f60612013d8143804f6050a013d85a2804f61686013d8220804f60586013d8249804f60abe013d8303804f6007a05608087c0cb4021f050f0087c0f5c021f03d90087c226c021f05a10087c12cc021f05150087c01040abd) (ReplayFast.packedGroup 3 0x89044b404ee17e2013b8036804ee0a1e013b81eb804ee07b2013b844d804ee0b42013b8468804ee0d82013b8198804ee0d76013b8196804ee1142013b85cf804ee003e013b8137804ee04d6013b8136804ee0612013b8259804ee06b6013b8242804ee02a2013b82ea804ee0856013b828a804ee0eda013b8020815f201d70bf10075c13c401d7029b0075c0c6401d701010075c2c4c01d700770075c128401d705590075c228401d7045f0075c2c2c01d7006d0075c03bc01d704cb0075c143c01d703d70075c13d401d703d90075c0d2c01d7001f0075c13f401d705510075c2a7401d70b4b0075c2f1401d70d0f0075c2a5401d703210075c2f9401d708970075c157401d708cd0075c2bfc01d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f10044c0a6c011301010044c2c2c0113050f0044c0f5c011303d90044c226c011305a10044c2344011303190044c2c4c011300770044c1284011305590044c01b4011304cb0044c0d2c0113001f0044c13f401130a950044c2dd40113055d0044c0c84011308cd0044c2bfc0113078b0044c017c011301930044c04ec011305f30044c22140113) (ReplayFast.packedGroup 0 0x44c2fc4011300eb0044c0b540113))))
def a8 : List (Nat × Nat) := [(11,0x1ac4cbe5a9078838419e0cd04001c40a8041), (68,0x6b12d403c41dc0e106783341820800388150092041), (83,0xf107203781ae0d00678334116084), (117,0x6b12d403c41c80e106783341820800388150092041), (123,0xd625a909703c41ca0e106082d415c0a103701a8082030), (135,0xd625d307883941700b505801a805e027)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf10045c0dbc0117068f0045c022c011b01950046c0664011b06a50046c1ab4011b04130046c0fec011b00950046c16e40cb5008b85f88022e0d1e008b81b78022e0d26008b84158022e0822008b81ea8022e09ee008b82c48022e093e008b850d8022e0132008b804b8022e0d4a008b803081ab200470bf10011c06dc004701350011c007c004705810011c15dc00470ba10011c2934004705590011c2c3400470be10011c01b4004700330011c1aec00470d050011c0464004700610011c017c004700b70011c1a4c0047068f0011c1a94004706a10011c0fec0047055d0011c291400470ae50011c1bbc0047009d0011c2b9c004700ad0011c022c0a35001d86008007617e2001d85f0800760282001d85878007609ea001d81eb800760a1e001d81ea80076053a001d80eb800761146001d81a580076189a001d826580076152a001d81e9800760066001d8661800760ada001d810b8007616c6001d8526800760ab2001d8264800760686001d823b800760b1a001d8011800760c36001d8322800760636001d825380076168a001d82ab80076089a001d800e8023600e2008d858580236025a008d834c80236022a008d82d380236146a008d868c82e6200e30ce703144008e1802002385f88008e17c2002380a08008e161e0023827a8008e07ae002382c68008e0a1e002381ea8008e0b120023814e8008e03ae002384518008e0696002386268008e09960023854a8008e07a6002380198008e0ada002386558008e19860023810b8008e16c6002385268008e0ab20023826d8008e04e2002381338008e0672002380a18008e022a0023808d8008e1a520023829d8008e1616002383068008e0c52002382248008e092a002385a28008e0aae002382e38008e0a4a002382268008e03f2002381f08008e14360023830c8008e17ce0023834b8008e013e002380e58008e00e20023801180236015a008d828d80236011a0a4480a1c00cc0287001f00a1c2f840287068f00a1c28d402870a3d00a1c2e6402870a4500a1c2f5c0287010d05cd4050616c60141814e805061612014182728050604ce0141865e81972025b0a4d0096c1564025b0be10096c14ec025b04d90096c228c025b055d0096c0a7403ad00eb8287803ae113600eb81eb803ae0b420ae88047c2fc4011f049d0047c15b4011f00690047c007c011f03390047c0d5c011f01010047c1614011f05890047c0f54011f050f0047c226c011f03d70047c1684011f008f0075c02e401d7005f0075c1aec01d706c10075c00f401d7003f0075c010401d705610075c2ba401d7022b0075c25d401d702430075c086401d5008f824e8023e0ada008f80348023e171e008f81c38023e011e016a805cc01a401730abb005cc158c01730275005cc162c0173083d005cc248c0173057905d04023e02b2008f805b8023e00c6008f82c28023e0b12008f81ea8023e0a1e008f81eb8023e09ea008f844d8023e0b42008f827f8023e13ae008f824e8023e0ada008f80348023e003e008f81ab8023e070e008f81c88023e0172008f83b28023e024a008f80de8023e011e012d809f804b602a2012d802d804b6025a0141833a8050600820ae8805cc032c01730119005cc161401730589005cc0f540173050f005cc0f5c017304f5005cc13fc017309d7005cc120c0173049d005cc15b40173001f005cc0c5c01730231005cc271c017300b900a0c0d3c028302b300a0c09d40283056900a0c162c02830c5900a0c06fc0283068300a0c042c0ecd00b9818b802e60b0a00b9824e802e60ada00b982b1802e6024e00b8809fc2fc4027f01bd009fc023c015900b982c2802e60ac600b9846c802e60b1200b981ea802e6113600b98287802e607ae00b9827a802e60b4600b9827f802e613ae00b98245802e6090600b981a0802e6093a00b982b6802e6003e00b9822d802e6046200b984e3802e60bf200b981a7802e608ea00b9834e802e60b9200b982b3802e6159200b9805c804fe01120564809ec1274027b056d009ec116c027b045f009ec0ecc027b055f009ec0e14027b09b1009ec2e84027b005f009ec1284027b0559051d404a6041e012981258301a02030bf10080c293402030bb70080c2f9c0203051b0080c156402030c130080c017c117500eb8247803ae0916063a8044c005c0113050f0044c0f5c011304f50044c0a6c011304f10044c0c64011300ef0044c158c011301010044c2c2c01130b130044c01dc011300eb0044c0224025302ed0094c0ba4025302df0094c2c3c0253013d0094c17cc025301290442404f617e2013d8287804f607ae013d81ec804f61136013d82d0804f611a2013d8250804f60ab2013d8450804f600da013d800f804f60656013d80f5804f603c6013d8136804f60aba013d857e804f609b2013d868a804f615fe013d83c5804f6172a013d81cd804f600be013d8093804f60d76013d8360804f602a2013d82158043a02530bf10094c225c0253050f0094c0f5c025304f50094c0224025302df0094c2c3c025302e90094c13c40253029b0094c040402530b0b0094c0f640253089b0094c1684025300eb0094c23440253047d0094c11ec025303190094c2c4c025300770094c1284025305590094c01b4025303550094c007c025305f30094c17ec025305330094c0d3c025302ab0094c11cc0253017d0094c1d9402530c230094c04a4027b0151009ec02cc027b0153009ec0644027b01a3009ec1054027b07b1009ec1ad4027b00a9009ec0584027b013b009ec1454027b0661009ec16bc027b0287009ec01540aa9012985f8804a605aa01298080804a6161601298287804a607ae012981ec804a61136012982d0804a611a201298450804a6173e01298036804a6003e01298098804a60252013d828a804f602c2013d835a804f6034a013d80c9804f60db6013d836c804f60a06013d8055804f6011e013d809d804f60cc2013d8144804f60bc6013d80f7804f603da057c809dc128402770559009dc0c8402770b63009dc2bfc0ab9) (ReplayFast.packedGroup 3 0x1b800f8006e0652001b85868006e17c2001b844e8006e13ae001b81b78006e1866001b834c8006e022a001b80308006e032a001b83498006e1056001b81ea8006e0b12001b85ed8006e00360023801f8008e00860023828d8008e13a6002385738008e0132002385db8008e00de0756800dc2fc4003701b7000dc1a3c00370411000dc16f400370135000dc022c003706bb000dc1ab4003704b1000dc019c0037042f05054006617e2001981ed80066036e0019809a80066003e00198586800660036001981f2800660032002381ee8008e0046008d844e8023613ae008d81b7802361866008d804580236022a008d808c802361052008d8352802360d5a008d81ea80236012a008d82c48274a0117))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b90011c1a4c004703610011c0454004700290011c01840047068f0011c1a2c0047082b0011c1aec004704110011c0f540047032d0011c00fc004700450011c010c004703df0011c16d40047051b0011c19dc004706a10011c084c004701090011c157400470b990011c2b9c004701cb05214006e17e2001b800c8006e07b6001b80db8006e026a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbf1000cc06dc00330135000cc007c00330367000cc293400330559000cc2c3400330be1000cc00640037001b0011c01b4004700330011c3414004707ff0011c1a640047) (ReplayFast.packedGroup 0 0x33))))))
def a9 : List (Nat × Nat) := [(12,0x622078833c18207f03881840bc056017807c01c007), (14,0xc440f1077037c19e0ca06082440fc041), (56,0xee05802bc15408e), (68,0x1ac4cbe0f1070833c19a0c104001c40a8041), (71,0xf107283141820b505602a012006e01780a404000e), (92,0x32f84401ca0c505601c40a002f014808002200e), (117,0x35881a80cc064), (128,0x18881580a804801b80a003401800bc04000e), (148,0x3c41ca0c105d02d415c0ad), (150,0x18881e20ee067830405e00f), (157,0xb5011006782d411e0840280124060020), (158,0xb505602a012006e028010407603001780a004000e), (159,0xa001e40e204101e00c0052020), (160,0x7f83c41dc0cf0608244108041)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2530045c0e84011708b70045c15b4011708a30045c1614011705890045c0f540117050f0045c0f5c011703d90045c237c011703b10045c007c011708bf0045c156401170b930045c1434011703770045c275c011700350045c0254011703370045c0bfc011702170045c084c0117020f0045c15ec011705750045c022c01330c19004cc0eb401330159004cc22f401330125004cc159401330151004cc13c401330133004cc01dc0b15009585f88025613ae0095801a8025619ce009585858025611420095804b8025606ee0095826e802560632009581298025607420095845b802560ada00958451802560b0a009582c48025607aa009582878025607ae009581ec8025611be009581d880256074e009585c9802560a1a0095833180256067e0095804a80266049a00998128802660aea009981d78026600ce009980258026602fe00998360802660136009980cc802660d56009983498026614420099820c82092012f08a3004bc1614012f0589004bc22fc012f0559004bc22dc012f056d004bc0ddc012f0509004bc1364012f0565004bc2e240705009585f8802561142009581bb8025609c20095818c8025609ba009583318025613ae009581b8802560446009581b78025604a6009581d08025604520095845b802560ada0095867380256161600958451802560b0a009582c48025607aa009582878025607ae009581ec8025611be009581d880256003e0095845f802560ab20095804a8025e0706009781538025e1992009781d28025e117a0097860c8025e0736009780e38025e18360097860b8025e19a20636804ac164c012b08a1004ac0ddc012b04e1004ac0dc4012b0225004ac088c012b0035004ac0dbc012b04dd004ac0c64012b0253004ac0e84012b0229004ac22dc012b056d004ac339c012b0b0b004ac228c012b0585004ac1624012b03d5004ac143c012b03d7004ac0f64012b08df004ac0ec4012b001f004ac0e9c012b0b93004ac1434012b006f004ac025c012b0099004ac0254013b03fd004ec15ec013b06e3004ec2384013b031b004ec0e8c013b02b5030140266116e009982b680266003e0099845f802660ab200998288802660ed2009981cd802660e0203a2804bc2fc4012f03d5004bc017c012f0193004bc1cd4012f06c1004bc0d4c012f0c89004bc025c0133029b004cc2884013305fb004cc0ab40acd009585f880256116e009582b68025619ce009585858025600de0095819180256067a0095831f80256042600958114802561146009582c2802560b12009581ea802560a1e009581eb8025607b20095846f802560762009582bb80256172a0095845080256074e009582868025606ee00958195802560a7e009583c4802560752009584eb802560632009581b78025606e2009583318025604460095811280256012a0099802f8026603260099839a802660d82009981a98026619120099804b8026600960099814d802661442009981ce8026600ee009983bc802660be6009982b380266049a0874804ac2fc4012b0323004ac15dc012b0b95004ac1e24012b09d7004ac0dc4012b036f004ac14fc012b03a9004ac0c64012b032b004ac22dc012b056d004ac01bc012b0213004ac2284012b001f004ac22fc012b0559004ac025401330457004cc1c0401330593004cc0e8c013303fd004cc0fe4013306e3004cc0c6c01330005004cc18dc01330605004cc180c013304d3004cc0bdc013302f1004cc0ba401330485004cc0b0c013302ad004cc0c7401330051004cc223401330cd1004cc2d0c013306c1004cc07fc013305a9004cc0d1c0ca5009585f8802560aee009585ca802560a7e009581d48025606320095819580256116e009582b68025600de0095845080256003e00958451802560b0a009585c9802560a1a009581bb8025609c2009582c780256049a009581288025607e6009582ba80256075e00958371802560096009580098025602fe009584b0802560b16009580cc802560dfe009581a981a4a011b03190046c084c011b02cb0046c30b4011b0ad50046c17e4011b04e10046c140c011b048d0046c094409d1008b85f88022e117e008b82ae8022e0ab2008b86738022e1616008b826c8022e116e008b82b68022e00de008b84518022e0b0a008b82c48022e07aa008b82878022e07ae008b81ec8022e003e008b82868022e010a008b812d8022e0762008b846f8022e1832008b802f8022e117a008b82b28022e151e008b81d48022e17d605108042c2fc4010b05450042c1e24010b07df0042c02bc0a9500818190802060a12008185c08159200ff03b5003fc093c079900338626825aa00470b630011c136c1631002182c2800860a3600218526800860ab2002185868008601ce0021819a80086166200218269800860aae002180e0800860042002382078008e02c6002380b78008e0d6e002381e18008e172e002380f8814da00430bf10010c039c004300610010c10cc004308250010c16ec004309d10010c1ac4004306b70010c0fb4004304250010c1ab40043008305044006e17e2001b809a8006e0ab2001b80198006e00360021808a8008602320021834c8008618b606a4800dc2fc400370135000dc0d9c00370033000dc15640037006d000dc3414003709b9000dc1684003701b7000dc1a4c00370695000dc134c0037001f000dc1a3c0037068b000dc20ac00370411000dc0f54003705b3000dc16d4003705b7000dc16240037001b0010c1aec004300610010c017c004300b70010c1a64004306a50010c3234004303f10010c18d4004300210011c157400470ae50011c020400470b630011c136c00470b8105244006e17e2001b80198006e00da001b800d8008e0d82002380308008e0d32002381f88008e010a0634800dc2fc400370427000dc104400370363000dc0d8400370033000dc01b400370051000dc10bc003703eb000dc1b5400370ae9000dc27340037012f000dc0624003700b1000dc055400370151000dc02b400370173000dc01fc0ced) (ReplayFast.packedGroup 3 0x9b81b18026e02fe009b80c28026e075e009b859c8026e05b2009b8443817da01330377004cc2284013304dd004cc0c64013308a3004cc161401330589004cc0f54013308b7004cc15b40133001f004cc0e9c013308bf004cc143401330023004cc13c40133029b004cc02240133055d004cc1e24013305fb004cc1c2c0133058b004cc1a840133034f004cc0e8c013300c703794025617e20095845080256012e00958451802560b0a009582c48025607aa0095845b802560ada0095800f80256074e0095845f802560a1a009581bb8025600be0095845e802560aca009585c4802560112009582ae802560f12009584c98162a01170bf10045c339c01170b0b0045c2284011700970045c0c640117))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5381d88014e003e005381d58014e0b420053845f8014e0ab2005381d38014e0a1a0053818c8014e012e005380458014e00da0053812e8014e012a0053860c8014e0d820053835d8014e1362005380288014e00a6009981ce8026609a6009981f380266008a009981ef8026615d20099804c8026e074a009b842d8026e191e009b80cf8026e0d26) (ReplayFast.packedGroup 1 0x5385f88014e1142005381298014e07420053845b8014e0ada005386738014e1616005384518014e0b0a005382c48014e07aa005382878014e07ae005381ec8014e11be))))
def a10 : List (Nat × Nat) := [(13,0xe065a82bf03c419e0c104201fc0e206102f01580a8041017807c01c006), (16,0x65e08f83c419c0b004881fc0ee06e02f01680a003301780a001c006), (17,0x78833c1820b40488210058028), (25,0x69425c0f005701b802000e), (41,0x5a607f03c41c20c105f82dc13c01e), (63,0xc105e81f00aa02c), (64,0xd3a55407882d015a0a0048821005e00f), (66,0xb4c0c004802000a003b01800a402200e), (70,0x7c83d81e20e106082f41700b40548298108071), (75,0x3c41c20b404f00bc03c00f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x981bb8002600ce0009846f8002600a6000981d08002610a200098045800260752000984dd8002601260009819180026042e000985738002607360009826d8002616e2000985c08002615e2000981d180026073a000982c580026026600098004802560a0a0095818980256062e009580d180256075e0095846380eb200130c7f0004c0ddc001304db0004c22dc0013056f0004c085c001303230004c2dc400130af10004c0024012b04cb004ac025402130241031c40256116e009582b780256042e009581918025609960095863f8025606ee009585b88025615e2009580048177201270bf10049c0ea4012708b70049c15b4012708a30049c1614012705890049c0f540127050f0049c0f5c012703d90049c237c0127056f0049c019c012703350049c0ec40127001f0049c22fc012705590049c14340127055d0049c2fac012704d90049c1d04012700950049c06641055000985f880026067600098451800260b0a000982c48002607aa000982878002607ae0009827a80026116e000982b7800260ada0009800f800260a1a000981d1800261946000981d68002604660009811a800260736000982c780026007a00098093800260012009383728024e022e009380cb8024e193a009383498024e165a06948045c22dc0117056f0045c132c011703710045c0d2c011708a30045c1614011705890045c0f540117056d0045c007c011703a70045c1434011703770045c0d54011703190045c137401170a8f0045c13c4011700770045c1de4011705fb0045c1c2c011707130045c0424011703ad0045c217c0117034f0045c2a94011703a30045c0bb4011702370045c048c011705dd0045c05440117033b0045c05e40db10053845b8014e0ade005382658014e18fe005381b88014e0ada005381bb8014e067a005382a98014e01160053818c8014e00a601088045c2fc4011708b70045c15b4011708a30045c1614011705890045c0f540117050f0045c0f5c011703d90045c237c0117056f0045c019c01170c7f0045c0dbc011703b10045c22fc011705590045c0e9c0117050d0045c0ddc011709bb0045c022c012704d90049c0e0c012702170049c136c012700810049c2b9c01270b710049c2bc40127039d0049c0e6c012703a30049c162c0127004b0049c04cc012705050049c068c01270a1f0049c024c0d25010981a58042606aa0109826e8042618620109817681c4a011708a30045c1614011705890045c0f54011703a70045c26ec011708b70045c15b40117050f0045c0f5c011703d90045c237c011703b10045c15bc0117008b004a4031e0b9a00c781b8824420163029d0058c2d8c01630cbd032e402be19ce00af8170802be167e0890804ec0b7c013b04e503274026617e20099845b802660ada009981d280266026e0099819580266114200998451802660b0a009982c48026607aa0099800f80266117e009982ac80266074e009982868026610b60099845e802660d820099835d80266191e009980cf802660f1e009983498026606c60099804c802760632009d804d802760096009d80bf80276030a009d81ce80276075e009d859c8027605b2009d812780276110e05f6804dc2fc401370383004dc0a9c01370319004dc228c01370585004dc1624013703d5004dc22dc0137056d004dc04dc0137050d004dc1e3c01370361004dc007c013708bd004dc1aec0137032d004dc1b0401370331004dc085c013708bf004dc1564013703a7004dc0ddc013703a1004dc020c0137036f004dc275c0137009b004ec2b0c013b0561004ec144c013b0c0f004ec010c013b0aa5004ec159c013b039d004ec155c013b05ff004ec0914013b0b73004ec1994013b0469004ec2f940bdd009b81538026e0632009b810b8026e04a6009b804d8027604e6009d830380276048e009d861d8138201370253004dc0a9c01370217004dc09a40137022d004dc192c013704e1004dc30f4186d008381d08020e06c2008381968020e1146008380418026e073e009b84288026e04a6009b810e8026e13ae009b82ef8026e04d20640804cc0e9c013308a3004cc161401330589004cc216c013308b7004cc15b4013303a5004cc04dc01330335004cc22fc01330559004cc1434013303a9004cc1f74013309d7004cc0dbc01330c3f004cc020c10a1009585f880256116e009582b6802561146009582c2802560b12009581ea802560a1e009581eb8025607b20095846f8025611420095819a8025607520095800f80256117e009582ac8025600ce0095803480256162a009583a08025200d300670034c22fc00d305590034c0ddc00d303830034c085c00d304db0034c2b9c00d3029d0034c2d8c00d3039b0034c2dcc00d3016b01ce4019e116e006782b68019e06ee006780378019e00d2006780338026600460382804ac2fc4012b08b7004ac15b4012b08a3004ac1614012b0589004ac0f54012b050f004ac0f5c012b03d9004ac237c012b001f004ac1434012b03b1004ac0ea4012b082b004ac064c012b03a7004ac26ec012b084b004ac0eb4012b08a1004ac22fc012b0559004ac0ddc012b06bb004ac0cb4012b0095004cc0e6c0133016b004cc1f7c0133039d004cc0e0c0133020f004cc136c01330b6305794025604260095857380256059600958119802560aba0095830280256063606a08045c2fc4011703770045c1434011708bf0045c22dc0117056d0045c228c011705850045c1624011703a90045c022c012b09d7004ac00d4012b036f004ac2284012b0335004ac0f54012b001f004ac1564012b0b93004ac0464012b0199004ac22f4012b082b004ac1594012b032b004ac2fac012b0ae7004ac3104012b006902bd4022e17e2008b84508022e07aa008b800f8022e0fba008b84a18022e01160095808c802560332082a8045c2fc40117006d0045c0cd40117001f0045c156401170c190045c1b04011706bb0045c26c4011700510045c008c011704d30045c1574011703df0045c1a84011707410045c064c1055) (ReplayFast.packedGroup 3 0x9584ed802560d0a009581fb80256002205188045c0dc40117020b0045c2d6c011702e30045c32dc01170ce70045c1834011704cb0045c022c012b0c7d004ac1124012b0843004ac1254012b049f004ac2ff4012b0221004ac2964012b05eb004ac176c012b0037004ac32ec0c91008b85f88022e16b6008b86738022e05c6008b83068022e00e2008b800f8022e0992008b865c8022e179e008b86678022e157a03088029c15bc00a7020b0029c339c00a7056d0029c007c00a70b2f0029c0bec00a70ce50029c2fac00a70c2503224002617e20009863f80026076200098451800260b0a000982c48002607aa000982878002607ae000981ec80026116e000982b6800260ade000981d3800260a1a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7381d8801ce1146007382c2801ce0b12007381ea801ce0ada0073800f801ce0756007382d0801ce117e007382ac801ce074e00738286801ce0752007384dd801ce00a600738195801ce09b600738672801ce0aba007380398022e01160095864c80256052a0095814c8025602260095808b802560b16009581d180256024e00958003802560dca) (ReplayFast.packedGroup 1 0x7381b8801ce116e007382b7801ce0416007381bb801ce16b600738171801ce196e007381cd801ce19ce00738306801ce065a00738265801ce18fe))))
def a11 : List (Nat × Nat) := [(4,0x3660fe068033c1820b404f023805e01e), (41,0x74235886901dc0c105a02bc14009e047021010007f03081780a8040), (51,0x78833c1820b404f00c405e01e), (52,0x4b81e20cf06082d013c06e017807802000e), (57,0x1b307f038019e0c105a02bc13c01e), (65,0xfa06082a813c07701d00cc04e01e), (73,0xb4c0fe070033c1820b404f024005e01e), (76,0x2d303c419c0c104f01fc06002f010807802000e), (77,0xbf03e81e20e106082d014009e03f813c074030017807802000e), (78,0x2000ff07d03d81e20cf), (87,0x2000ff07d03d81e20af), (88,0x7883b81bc0cf0608280122084), (99,0x3480ff06082fc17a0b4)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e080bcc2fc40dbd017785f881b5a02e70bf103ad405be17e206d28056c2fc40159016985f881b4202c70bf103674058617e2074280aec2fc40d8d015b85f881b1202af0bf103614055617e206c080a9c2fc40d7d015185f881aea02970bf1035c4052617e206b480a3c2fc40d5d014385f881ab2026b0bf10355404be17e206a88092c2fc40d4d012385f881a9202370bf103514045e17e206988089c2fc40d2d010b85f881a5202130bf10349402ae17e206908054c2fc40cf9009385f8819ea01170bf1033c400060aba000182ac8000609b200018350800060d0e0001846e800060022000182ab8000600020ae4802ec2fc400bb04d9002ec064c00bb0199002ec1a8400bb071d0343400f60012003d84eb800f604da003d8135800f604e2003d8137800f60656003d8451800f60b0a003d82c4800f607aa003d845b800f60ade003d82b6800f6003e003d85c8800f6074e003d8286800f606ee003d826d800f60a0e003d81d4800f61376003d801e801760342005d8649801760d1e005d8345801760746005d81a880176069e005d857d8017600e6005d81d6801760b16005d860480176021603ae801ec2fc4007b050d001ec22dc007b056f001ec15b4007b001f001ec228c007b0585001ec1624007b03d5001ec0ec4007b050f001ec0f5c007b03d9001ec237c007b032b001ec0ddc007b0507001ec0ea4007b0069001ec079c007b0323001ec2d04007b0b95001ec0e9c007b09bb001ec2d8c007b04db001ec0024007b09d7001ec09b4007b0267001ec09ac007b0271001ec09bc007b006d001ec22fc007b0559001ec1a4c007b0695001ec0d84007b008b001ec0cb4007b005d001ec1b04007b03e3001ec155c007b0093001ec0e84007b0095001ec1584007b003d0054c08340153016f0054c0e6c01530b4b0054c2f2c015305670054c070412b90095810c8190201270bf10049c0ddc012708bf0049c1564012703b10049c22dc0127056d0049c228c012705850049c1624012703d50049c143c012703d70049c0f64012708df0049c0024012709d70049c01b4012705070049c136c012702710049c09ac012702670049c09b4012703a70049c26ec0127050d0049c1a4c012706950049c022c0127056f0049c007c0127032b0049c0ea4012700690049c09bc012701e70049c0c8c01270b410049c2e540127005d0049c1b04012703e30049c155c0127032d0049c0d8401270b630049c2a7c012701830049c0e7c0127010f0049c181c01270b4b0049c2f2c012708cb0049c111c0991005d828680176116e005d82b7801760ada005d800f801761146005d82c2801760b12005d81ea801760656005d81bb801760a0e005d81d48017600d2005d85b180176117e005d82ac80176074e005d81988017600ba009380498025607420095852f8025618320095802582fea01170bf10045c1434011708b70045c15bc0117056d0045c007c011708a30045c1614011705890045c0f54011703a90045c0cac011700690045c0ddc01170b630045c085c011708bf0045c1564011703a70045c1afc011706bb0045c0cc4011703e90045c15540117008b004ac024c012b03a1004ac05fc012b004b004ac0ebc012b039d004ac0b641379009381b18024e08be009382c28024e0b12009381ea8024e0bbe009383258024e0432009382b08024e041a009385a58024e1a860bca8045c1434011708b70045c15bc0117056d0045c007c011708a30045c1614011705890045c0f54011703a90045c0cac011700690045c0774011701cd0045c2fc4011703630045c22dc0117056f0045c085c011708a10045c2e54011703350045c228c011705850045c1624011703d50045c22fc011705590045c15b4011703a70045c0ddc0117039d0045c022c012704d30049c15540127044d0049c112c01270b1b0049c192c012703e30049c0e840127004b035f4022e17e2008b818f8022e16c6008b822f8022e07b6008b818e8022e009a008b82ab8022e0c26008b835f8022e065a008b80398022e0116009385ba8024e12ba0093843c835120117045b0045c0ba401170b4b0045c2c040117010f0045c0604112d007385b1801ce068a007385d682f5a00d30bf10034c046400d3019904154019e0012006784eb8019e116e006782b68019e00da006784518019e0b0a006782c48019e07aa006782878019e07ae006781ec8019e11be006781d88019e0ade0067845f8019e0a1a006780348019e053a00668034c2fc400d303350034c15bc00d3056d0034c007c00d305590034c157400d30beb0034c136400d307410034c20ac00d301930034c066400d306a10034c1c740d0d006785f88019e0012006784eb8019e116e006782b68019e00da006784518019e0b0a006782c48019e07aa006782878019e07ae006781ec8019e11be006781d88019e0ade0067800f8019e0a1a006781bb8019e06460067810b8019e09b6006785738019e16c6006785b88019e1702006785788019e0c8a006781cd8019e0746006781ce8019e0b160067818d8019e024e006780998019e02a2006780ac8019e02ae006784168019e00d2006780548019e01560067850f8019e00ba06e48004c228c001305850004c1624001303d50004c143c001303d70004c0f64001308b70004c15b40013056f0004c0ddc00130c7f0004c13fc001300730004c2c2c001308df0004c019c001300930004c0a7400130b6300044019e17e20067845b8019e0ade006784518019e09fe006780338022e06de008b82b68022e003e008b845f8022e0ab2008b82c28022e0a1a008b81bb8022e0632008b826e8022e012e008b86648022e151e008b82788022e0536008b803b8022e0ef2008b82fd8022e0e16008b82ae8022e075a008b82c58022e10be008b81a78022e0746008b80918022e02a2008b80bc8022e02b6008b80a98022e02b2008b835d8022e0d82008b83878022e13da008b84288022e000a008b80288134a00e708b70039c15bc00e703770039c01cc011703190045c137419bd) (ReplayFast.packedGroup 3 0x22382cf8301204430bf103cf4087e17e207b8810ec2fc40e81021b85f881d62042f0bf103b64085617e207868109c2fc40f09020f85f881e3a04170bf103ce407fe17e2079a80fec2fc40e7d01fb85f881cc203f30bf103ab407c617e2073c80f7c2fc40e5d01ed85f881cea03d70bf1039c407a617e2053080f3c2fc40ea901e385f881cda03c30bf103964077617e2072880ecc2fc40ea501d585f881d42039b0bf103a74072e17e2074c80e3c2fc40e9501c185f881c92037f0bf10391406de17e2074880d1c2fc40de901a185f881c7a033f0bf103844065e17e2071c80c9c2fc40e8d019185f881c6a031f0bf1038c4062617e2071680c2c2fc40e65018185f881d1202ff0bf10388405f617e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbf102a44090617e207a0811fc2fc40f19023985f881e62046f0bf103ae408d60b1a0c008118c2fc40f2d022d85f881dd204570bf103c0408a60ad60c028112c166c1809) (ReplayFast.packedGroup 0 0x25185f881692049b0bf103ca4092e0b2e0c028123c2fc40ee5024585f881d7a0487))))
def a12 : List (Nat × Nat) := [(0,0x16a0afc11005a824010805002680c005e020), (4,0x3660fe067830413c01e), (30,0xfe068033c1820a104f024405e01e), (46,0x2aa05fc0dc05001800bc040011), (51,0x7f033c1820b404f018405e01e), (52,0x35884bc10007f03701840a0020), (57,0x2000f1068033c19a0c90580244108071), (69,0x26c07601b80c804c016), (73,0x26c07601c00dc064026), (74,0x3d817c0bb05c02dc16a0a6), (84,0x26c07601c00dc04c016), (85,0x2fc08003f81e80ec05e), (86,0x50010004101e00e0060020), (132,0x2fc08003f81e80dc05e), (133,0x2fc08003f81d80dc05e), (137,0x23c05e010007c034016), (139,0x23c05e010007c02c00e), (141,0x23c02000f806802c00e), (145,0x23c05e010007c03400e), (146,0x27407a01d80c805401a), (151,0x27407a01e00ec06401a), (154,0x27407a01e00ec05401a), (161,0x25c06e01780a804c00e), (163,0x2fc07f03d01d80dc05e), (164,0x2fc08003f81e80ec06e), (165,0x26c03801b80c804c016), (168,0x25c06e01800bc04c00e), (169,0x25c06e01800bc054026), (170,0x25c06e01800bc05400e), (171,0x25c03001780a804c00e), (173,0x2800c001e00e0060020), (174,0x26c07601c00dc064016), (176,0x15806c01e00c005e02d015009804800e), (177,0x2800c004000f0070030), (180,0x2800c004000f0070020), (183,0x2800c004000f0060020), (185,0x4441e20c005701c407003001780a804000e), (187,0x2800c004000e0060020), (188,0x27403c01d80c805401a), (190,0x27407a01e00ec06402a), (191,0xd2050018008001b80c0040017), (192,0x10007f03701840bc05b0280134076020), (194,0x6e02300c005e02600b0038010007), (196,0x3701780a004f013808003e007), (199,0x3b81b80ae050027807c03400e), (200,0xbf81b80b6050027808003e00e), (201,0x27412e05701e80dc03c01d80c005e00b), (203,0x2aa04b80dc030017803801a009), (207,0x155023c05e00f8074034011), (208,0xa781b80bc030017807c02c00b), (209,0x2800c003e80e0060020), (219,0xaa80ea03d01b00d604f02680bc054026), (223,0x2aa04b80dc06701800bc05a00e), (224,0x2aa04780bc05b010007c03200e), (227,0x29011e03401780b0050024808003e007), (229,0x18009002800f0070030010004401c00c), (230,0x28011006002000a0041018006402200e), (234,0xaa811f04801b80a0030017808002200e), (236,0x19c09004001fc0e206102780bc040011), (238,0x8f02d80bc03b010007c01c007), (240,0x2aa04b80dc04b01b80c005e00e), (241,0x8003f81b80c2057028013c04000e), (243,0x25e09e048014006002000f8068022007), (244,0x23c05e00f806802c00e), (245,0x8003f81b80c205b028013c04000e), (246,0x12f04001fc0dc05e02d814009e00e), (247,0x37014008e0300178080022007), (248,0xce03701780a004f01800bc012007), (252,0x13c09002800c004e02000f8068022007), (253,0x2aa04b80dc03b01800bc05200e), (254,0x6e02f014009e030017803801a00b), (255,0xc004001b806e03001780a404000e), (261,0x169818009004001b806002f014809404000e), (263,0x35885f813c08003f81d80dc04f), (265,0x35885f810007f03b01b80a804f), (266,0xd6217e08f02000fe06e02a008003e00e), (267,0x2aa04b80e206701800bc05a00e), (269,0x12006e02800c005e02d010004401c00b), (270,0x5540b082b80dc05001800bc040011), (271,0x1b30d284b81c806e01800bc05200e), (272,0xaa814e09701b80d605002780c005e00e), (273,0x74007503980d4066), (274,0x1cf81d406a), (276,0x1c081c0060), (277,0x5a6097830010005e018008003e00e), (278,0xb4c14104001e40c205e028008003e00e), (280,0xaa806e02f014009e02b013808003e00e), (282,0x1bb81ac056), (283,0x2400a003901800bc054029012808002200e), (284,0x2aa04b825006802080ec06e03001780a402200e), (287,0xb4c1400880300100050018008002200e), (288,0x2d3050018008003e80c0052020), (289,0x2d3050018008001b80c005a020), (290,0x2d3050018008003e80dc060020), (291,0x2d3050018008003c80ec060020), (293,0x1c581c8064), (294,0x1d08e0655409703900dc06401800bc05200e), (296,0xf7876a0be)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5581948015608b20055830b801560bce0055819a801561662005581c080156086e005581bd801560a76005581958015602be0055823e80156089e0055817180156016e005582b2801561402005580a88015613c60055817a8015606b6005581968015603b60055826380de200a3050f0028c15a400a30a290028c213419b1004d82ad8013602ee004d8247805ba007f08bf001fc1574007f0559001fc1364007f08b7001fc15b4007f006f001fc228c007f0585001fc1624007f03d5001fc0eac007f05a1001fc15bc007f045f001fc116c007f08a1001fc179c007f05e9001fc2e54007f026f001fc09c4007f0267001fc09b4007f003f0026c0d9c009b01370026c130c009b01550026c0544009b04d30026c0144009b00550026c0e84009b010f05b5400fe08b6003f822f800fe0bce003f8136800fe04de003f8450800fe172a003f845f800fe0aba003f82ac800fe09b2003f845b800fe0ada003f8037800fe1146003f82c2800fe0b12003f81ea800fe0a1e003f81eb800fe07b2003f82b7800fe11be003f80aa800fe02a2003f8196800fe009a003f8259800fe021e003f81cd800fe00aa003f801f8134a009b08b70026c15b4009b056f0026c1434009b08a30026c1614009b05890026c0f54009b045f0026c116c009b05e90026c0e9c009b05e70026c0cac009b08bf0026c1574009b039f0026c0224009b04f10026c1484009b006f0026c1564009b04d90026c143c009b03d70026c0f64009b08df0026c0554009b03310026c099c009b026b0026c09bc009b03770026c2d2c009b02190026c2f2c009b04d30026c155c009b0cad0026c0134073b005101cec1114073b039d01d2c0e84074b065f01d2c175c074b04af01d2c11bc0a55039f845b80e7e0ada039f845180e7e0b0a039f82c480e7e07aa039f828780e7e07ae039f81ec80e7e11be039f81d880e7e117e039f82ac80e7e09b2039f803780e7e0ade039f800f80e7e074e039f81d280e7e10b60c9e810cc22dc0433056d010cc22fc0433055d010cc01bc04330559010cc136404330151010cc010c0433039f010cc0ddc043303db010cc155404330155010cc0cc40433045b010cc117c043305e7010cc09b404330267010cc09ac0433026f010cc17a4043308a3010cc161404330589010cc0f540433056f010cc0e9c0433050d010cc1484043304f1010cc022404330b4b010cc2f2c04330cad010cc1144043304c1010cc0e740433004b010cc0e840433021902954130e114604c382c28130e0b1204c381d58130e0b4204c3845b8130e0ada04c382b78130e026e04c380a88130e065a04c3801f8130e008604c381cd8130e073e04c3825982dba026f03d5009bc143c026f03d7009bc0f64026f01370261c2344098705650261c1484179904c180aa8130602a204c1819881306065a04c1801f81306137a04c1851c80e6a09730bff0600412c617f20c008254c2fdc180104a785fa83002094b0bf105344128e17e20aee8250c2fc414b9049585f882a8209270bf105994123e17e20a708246c2fc414cd048b85f882cda09130bf1059a4121e17e20b228242c2fc41605048385f882b4a09030bf1054f411f617e20a76823dc2fc4148d047785f88292a08eb0bf1052b411ce17e20ad08238c2cf41801046d85f882c8208d70bf10524411a617e20a648233c2fc41599046385f88285208c30bf105304115e17e20a16822ac2fc41425045385f88289a089f0bf105364113617e20aae8225c2fc41431044985f882bda088f0bf105104110e17e20a628220c2fc41555043f85f882892087b0bf10570410ee17e20a6a821ac2fc415b1043385f882c1208630bf10539410be17e20af48215c2fc41439042785f8829ba08370bf1051b4106617e209f2820bc2fc413d1041585f88273a08270bf104e64104617e209ca8207c2fc4081f09c906004103617e209b88205c26dc180103ff85f8826d207fb09b3060040fee17e209ae81fbc2fc4135103f185f88247a07db0957060040fae17e2098881f4c2fc412c103e784a98300207cb093d060040f8e17e2090e81f0c2fc4128d03df85f8824ea07bb0bf104a240f4e12360c0081e8c2fc4129103cd85f88248207970959060040f1e17e2094081e2c2fc4127103c384c88300207830995060040efe17e2090c81dec262c180103bb85f88265a076f0bf101dbc263c180103b584ad8300207670bf1048e40ebe17e20a1081d6c2fc4128503a985f8824c207470bf104c640e6617e20a0e81c9c2fc41335038d85f88267207130bf104c240e1e17e2093481c1c2fc41259037f84298300206eb0bf1046a40dce17e2086481b2c236c1809036385f88233a06af0bf1046140d4617e2086881a7c2fc41149034b85f8822ca06930bf1045e40d0617e2085c819ec22641801033b85f8822c206730bf1047640c9e17e208fc8192c2fc4118d0323860080c8e17e208628190c2fc41215031d85f8823ba061f0bf1047f40c2617e2030984818300205ff0bf1045d40bf617e208c4817dc241c180102f985f8822d205ef0bf1047540bd617e208b88179c2fc4115902f185f8822aa05db0bf1043040bae17e208fa8174c2fc4120102e785f88213a05c70bf1042b40b8617e208e4816fc2fc4108d02dd85f88212205ab0bf1041040b1e17e208368162c2fc4101902c385f8820aa05770bf1015dc20ec180102b585f8820b205630bf1040c40abe17e208168156c2fc4108902a785f8820fa053b0bf1040f40a5617e2081a8149c2fc41051029185f8820d2051f081d060040a3617e207fc8145c2fc4105d028985f881fb2050f0bf1040040a160fb60c008141c1f141801028183e08300204ff0c01013fc2fc40fa1027d8600809f617e207c8813dc2fc40fc5027785f881f2a04eb07c30600409ce1802027385f881f3a04d30c010134c2fc40f99026585f8809960f7e0c008131c1f4c1801026186008098617e207e0812ec2fc404bb07d906004096e17e207d4812cc300404b30bf103eb4095617e207928129c1df41801) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14580768051616520145816b8162a026f056d009bc2164026f0061009bc25a4026f01d5009bc01bc026f0565009bc03c4026f00ed009bc2ca4026f02d702c5401be069a006f8278801be1696006f85e5801be0cce006f8688801be0b16006f807c8158a00db05450036c0ca400db03350036c0cac00db08590036c117400db04390036c116400db037d0036c2f8400db0b310036c0e0400db036d0036c185c00db05850036c15b400db055b0036c0c3400db05890036c0dc400db03d50036c143c00db03d70036c13d400db00550036c06f400db01450036c06ec00db0a5b05014015617c2005582c2801560b12005581ea801560a8a0055821c8015606da005582b68015600da005582ad8015608ba) (ReplayFast.packedGroup 2 0x377050f00ddc0f5c037704f500ddc267c03770b0f00ddc27140377083304bd405160b0a014582c48051607aa014582878051607ae0145827a80516133e014585878051610b20145827e80516138a0145829d80516066a014583fc805160aca0145862580516026e0145803a80516084e014581c88051601e2))))
def a13 : List (Nat × Nat) := [(31,0x9702d414209e048010405e01e), (38,0x188c348140097030010006e01800bc04000e), (40,0x6b10b004781c0080028008003e00e), (42,0x2aa030014208504001b805e01f), (54,0x2aa03001680a104281b805e01f), (55,0x197c1fa0f107203841b00d706782100a2011), (155,0x69d32f955023e0fd07203841b00d704802100e006e01800bc04000e), (162,0x188caa81a507e83841b00d7067024010806e01800bc04001f), (221,0x1ac434a11e02a008003e00e), (297,0x377017c09e01f), (298,0x6b10a082000fe06e02a008003e00e), (300,0x1bb8b4c11e02f008003e00e), (301,0x55408f81b805e029012808002200e), (302,0x1bb8b4c11e027808003e00e), (304,0x37706940c204f018008003e011), (305,0x1bb822208003701840bc050027808003a00e), (306,0x377155023c05e010007c03200e), (308,0x377155023c05e027808003e019), (313,0x377155023c05e010007c032011), (314,0x37701fc0c205f), (315,0x1698280110060020006002d012808002200e), (317,0x4d80ec03801b807c012007), (318,0x377155023c05e010007c03a00e), (319,0x377155023c05e010007c03a011), (320,0x37701fc0be01f), (321,0x37701fc0be04f), (322,0x37701840be01f), (323,0xbf02d810007f03e81e40dc05e), (324,0xc004001fc0fa06e02f00ec060020), (325,0x1c0c2fc17007802000fe06e02f0140060028), (326,0x34a12e07201b80b405601800bc05200e), (327,0x1bb80b4056), (328,0x6b10a782000fe06e02a008003e00e), (329,0x6b10b082000fe06e02a008003e00e), (330,0x6b109782000fe06e02a008003e00e), (334,0xd6208003f81b80c2054028013c04000e), (339,0x2aa047816c05e01d808003e00e), (342,0x5f82d306942800c004000dc060020), (343,0xb4c1b30a0030015808001800b0052020), (344,0x5f810007f03e81b80b601f), (346,0x35885c410007f03701840a0020), (349,0x37716982220810268104076039014808003e011), (353,0x6b10bf058010007f03701840a0020), (354,0x1b30d285f810007f03e81e40dc05e), (355,0xe0614f07802000fe06e02f0140060028), (362,0x1a50bf82000c205e028008003e00e), (366,0x6b12aa04780bc05401b808003e00e), (367,0x6b12aa04780bc05401d808003e00e), (368,0x10007f037017807a03b01980c005e00e), (369,0x6232aa06cc23c05e02a008003e00e), (371,0x69429c11e03701780a8050027808003e00e), (372,0xb4c11f060020006002d012808002200e), (373,0x1c0cc445540d2839018008003701900bc030017808003e00e), (374,0xe821b30d285f81f80f804001fc0dc05e), (376,0x74238195502fe0b405282100dc05002780c005e02d), (377,0xe846b12aa03901680a504202000fe06e03201780a805002780c005e02d), (379,0x1b30d284b81c806e01780a402200e), (380,0x3a11c0caa812e05a029410806e01800bc05a00e), (381,0x1a507f03800be01f), (382,0x8003b81a00cf06082b81580a804f02400fe06e028010406001e), (383,0x2aa04b812006e02800c005e02d014808002200e), (388,0x188834a0fe072030010006402f00c005e02d010007c02200e), (391,0x358969823c05e02a008003e00e), (398,0x2d3155023c05e02d808003e00e), (400,0x2aa04b80dc030017806c02e00e), (401,0x1c5ccbc1b30d285f81f80f804001fc0dc05e), (402,0x6b10bf02000fe07d03c81b80bc054), (403,0x31186942fc0e404001fc0f206e03201780a801f), (412,0x6222d306942800c004001f4060020), (413,0x742358974434a17e072021010007f03e81b80bc054), (414,0x1bb81ae05a), (416,0xd285f829c08003f81b80c805e02a014009e00e), (420,0x4bc13c07f028013c03c00e), (421,0x358850410007f03701840a0020), (423,0x1d08d6217d07202000fe06e03201500a004f), (424,0x1d08d3a171072033810007f03701900a8050), (427,0x5a60978300100050018008002200e), (433,0x50018008003880ec05a020), (434,0x3a003940d4066), (441,0x1d08e0617e07202000fe07903701b40c805e), (442,0x1ac4aa816106b81e80bc05c02a00ec04001f), (447,0xddc554035813c096047), (449,0xe066220d284b81fc0e401780b402200e), (451,0xd626220d283f805e029010007c02200e), (452,0x55409781b80bc050027808003e00e), (454,0x1ac4b4c11e070008003e00e), (457,0x1ac4b4c11e030808003e00e), (460,0xb082000e406e03081780a8050027808003e00e), (463,0x3f819c09e017808003c011), (465,0x1ac4b4c11e027808003e00e), (468,0x6b12d404780bc05401d808003e00e), (470,0x69d2d3033810007f030814005e020), (471,0x1ac410007203701840a8050027808003e00e), (473,0x3a11ac42fc14e07202000fe06402f01500a004f), (474,0xfe07003380e405f), (475,0x5a60a78380100050027808003e00e), (477,0x65f2d30380198080027808003e00e), (478,0x70017c09e01f), (479,0x2c009004001b80c2050010007c02000e), (480,0xddc5a60b002000c205e028013c09a020), (481,0x6ee2d3058010006102f0140092020), (482,0xe066220d283f818206e017808003e011), (483,0x1c0cc445540d284b81c806e03200c005e00e), (485,0x7003380fe05f), (486,0x38186cc34a17e07e03e01c808003f81900bc02f), (488,0x1a50bf039010007f03e81b80bc051), (489,0x1f00e006b83300f005d), (494,0x34e16981a20ce04882000fe06e030813c04000e), (495,0x1ac4b5014104001840bc05001d808003e00e), (496,0xbf02000fe07d03381780b601f), (497,0x311050018008001d80c0052020), (498,0x37701840be04f), (499,0x2d305801fc0fc04001f80e406102f014009e020), (500,0x4b80e206e01780b405400e), (501,0x2800c003c80f0060020), (502,0xddc5540278134096047), (504,0x2aa04780bc04b023808003e00e), (507,0x5a60a003001580a804001f4060020), (509,0xe847030b882d014a07f038812406e03001780b401e007), (510,0x7f038019c05f), (511,0x3111744aa812e074030416a0b004801b80a003701800bc040011), (517,0x2c014c07f03c41c0071037817c0a004d017808003a00c), (518,0x2fc0fe03981c40dc041), (519,0x37705f810007f0370178076037), (520,0x31104781820a1048817803400e), (521,0x4780c205e020807c03400e), (522,0x4780bc041017807c034011), (523,0x50018008003880dc052020), (524,0x5841fc0e0064830410a00e), (525,0x197825c0c105e02e016a0aa03700ec05e00e), (531,0x155023c06e02f014009e030017808003e00e), (533,0xd6211107002000fe054028008003e00e), (535,0x1ac4afc0cd06082d016008404001fc0dc06102a014009e020), (536,0x3fc1de0c005a027812008402800e4060020), (537,0x188cb505540b084001dc0e006f83581a00cf06482f81780b805a82100fe05e02a008003e00f), (538,0x6232d315502000fd070834017e0b8058024410808003f81b80a8050027810004201f), (541,0xe846b12d301b80c8050027808003e00e), (542,0x1ac4b4c11f06002000c205e02800c004001f), (543,0x4e80f403c01d80bc05a01a), (544,0x1ac42fc0f107083781a00cf06082d010808003f81b80bc054), (545,0x18881fe0c004080e4060020), (547,0x2fc08003f81e80dc057), (548,0x311955023c0ff077037818205e02a008003e00e), (549,0x22207f03901b80a8050027808003e00e), (550,0x35896a02fc11e04802000fe06e02a010403e00e), (551,0xd626232aa06cc23c054027808003e00e), (553,0x4bc0ec05001c00dc060026010004401c007), (554,0x169818008002f014006002000f806402200e), (555,0x2d31550180080037014006e03301800bc040011), (560,0xe847172aa05041ca06e028013c06002f), (561,0x2aa05040dc05001800bc040011), (563,0x1ac4aa809e04001fc0dc054028013c04001f), (564,0x141057027812006e02800c004001e), (565,0x65e0a002b01000380180080038018), (566,0x5a60d2850018008003c8144060020), (568,0x37716a02220b504001b80c205e028013c04000e), (569,0x1ac42fc0f1066830414008003f81e40ee06e03001780a8041), (570,0x358955010007f03c81b80bc05401b808003e00e), (571,0xa0020008203801800b404001d), (573,0xaa80ee05b02000fc06c03501a00cc050027810407603701800b805202000f807002200e), (574,0x188c36614008f0300100054018008003e00e), (576,0x6b10bf02000fe06e02f0150076037), (577,0x6ef0bf03c419a0c105002000fe06e030016c08201f), (578,0x35885f82000f107783801a00cf06482f01700b5048821010007f03881780a801f), (579,0x5a60d9850018008003e8144060020), (580,0x1ac41ca07f03881840bc050027810405e00e), (581,0x69d08003c41ca0e006702c014009104701fc08200e), (582,0x358850415c09e04801c80dc05002780c004000e), (583,0x6230d984b80dc03d01c80c005e00e), (585,0x1d08e2e12e07281ec0ee071037010405e00e), (586,0x1ac42fc0e106c82000fe06e02f81580a8037), (592,0xaa814c04f02400d805f02d814009a030013808003e011), (593,0x2aa04780bc02000f803801a009), (594,0x19781fe0ef06002d012005001c80c004000e), (595,0xb4c554097838019c06e028008003e00e), (596,0xb4c5540a0838019c06e028008003e00e), (600,0x3a11698aa8141072838019c071028008003e00e), (604,0x38019c0ae04001c40dc06102780c004001f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d7004fc2414013f08af004fc00e4013f003b004fc2e7c013f07b5004fc15c4013f0559004f4028e066a00a384d58028e134600a3842c8028e09fa00a384cf8028e0ef600a384098028e120a00a381eb8028e045200a382878028e020600a3807e8028e07aa00a385c68028e173200a3867d82f62013f099f004fc2164013f034d004fc0d7c013f09ab004fc01bc013f007d004fc24fc013f036d004fc10e4013f049d004fc1bc4013f02fb004fc13f4013f0c4d004fc2714013f077b004fc0dac013f0335004fc1614013f0075004fc1624013f018b004fc0f54013f050f004fc0f5c013f0569004fc13d4013f0905004fc040c013f0b0f004fc1074013f041f004fc1084013f0563004fc06b4013f0b85004fc0c5c013f0a7d004fc2afc013f0a8d004fc041c1049007d81ec801f60496007d81eb801f61026007d8287801f60b0a007d81ea8162200df036d0037c10e400df049d0037c1bc400df04fd0037c0c4c16a5005b842c8016e0626005b81b68016e0872005b827e8016e189a005b84d38016e1342005b81a68016e1506005b81af8016e13560b528024c2164009303130024c267c009302fb0024c0db4009304390024c13f4009309c50024c12740093053b0024c0cd400930049002dc00a400b7005f002dc0b8c00b70123002dc045c00b70855002dc29e400b70321002dc1bc400b7034d002dc0d7c16a50049842c801260626004984cf8012605f6004981b68012608720049827e80126189a0049824e801260a760049819480126066a004980248016e00b6006f8595801be0fca006f858f801be03aa006f8378801be0b0a006f82b1801be06be006f809c801be16a6006f814c825ca00b70859002dc0c4c00b7036d002dc10e400b704fd002dc127400b7034d002dc016c00df035f0037c26ac00df06f105a94016e00c2005b842c8016e0626005b84cf8016e05f6005b83bd8016e0b42005b81b68016e0872005b824e8016e06d6005b829d8016e066a005b812d8016e00b2005b81eb8016e0ad2005b817c8016e1062005b837882a2200b3050f002cc29ec00b303d5002cc16240b090049842c801260626004981b68012608720049827e80126138a004984cf8012609560049824e801260a76004981718012619620049842a801260afe004981a6801260de2004982b98012616a6004985cf8012606be0049812c80126078a03d68006c0db4001b04390006c3134001b09c50006c267c001b077b0006c1274001b053b0006c0cd4001b032b0006c2164001b04010006c100c001b076f0006c0e44001b03cf0006c2a2c001b028f0006c2e7c001b03d70006c24a4001b08af0006c13d4001b09050006c260c001b01190006c0184001b005f0006c0664001b000d0024c1374009306f10024c0bec009303c90024c309c00930cb10024c252c00930a890024c06b40ecd000d8626800360722000d819a800361516000d829d800360806000d820080036051e000d81eb800360ede000d85cf80036133e000d8494800360ef6000d845780036120a000d84c180036016e000d802f8003609ea000d8586800360b0a000d81e780036080e000d820280036093a000d8255800360b06000d82bb800361742000d81958003610b2000d827e800360652000d82a2800360b86000d8050800360ece000d802480036036a000d83b280036001a00598197801661266005982938016605b20059800580166063e0059802c8016e0b16005b800a827ea001706870005c1a7c0017000b0594401660572005984cf801660ede005985cf80166125200598201801660802005981478016607ae005983bd80166115e0059848280166189a005981c880166066a0059854580166161a005981b68016608720059842c801660c3e00598285801660aa2005981598016600de0059843b8199a001b08590006c100c001b04010006c0a3c001b03d70006c13d4001b07670006c0c44001b03550006c1dbc001b0b9f0006c24a4001b0b0d0006c1614001b0c4d0006c0e44001b049d0006c12ac001b05830006c0db4001b04390006c13f4001b057b0006c1edc001b02cb0006c0164001b031f0006c004c001b000d002dc162c00b70555002dc0a8c00b702b9002dc0b5c00b7061d002dc0c1c00b70301002dc187c00b70551002dc2d2c00b70ab5043d40166161a005982c280166189a005981c88016610b20059827e8016606da00598343801660d3e005981a680166063600598005801660772005985948016605660059816b8016614fe06228024c2164009303110024c1514009301990024c02dc0093005f0024c038c009304f50024c22bc009309290024c1614009309c50024c0dbc0093077b0024c16840093049d0024c12ac009305830024c0db4009304390024c13f40093099f0024c0dac009308e70024c05dc0093016f0024c0d4c009307f90024c0cfc0093029b0024c2d2c00930b530024c261c00930049002cc15ec00b307b7002cc07dc00b3009f002cc016400b7005b003ec0c1c00fb0851003ec066c00fb02cf003ec01f40147058b0051c1674014701490051c10b40d11004984948012610b20049827e8012606da0049821c8012606220049814d801261696004985a9801260a8a0049862680126138a004981b580126065e004980248028e0c7a00a383b18028e0d3e00a381008028e05b200a3824f8028e002a00a385938028e0b1600a382a88028e057200a383b581fc2014305850050c1624014303d50050c143c014303d70050c13d40143099f0050c2c3c014309c50050c15140143053b0050c06bc0143015f0050c06ec0143076f0050c2e7c014309830050c02dc0143016f0050c0284014700a3009bc2144026f01ff03da401be10b2006f827e801be0b0a006f82c4801be07aa006f829d801be028a006f814d801be00de013780dd804de026e01bd816982c9200df04f10037c162400df03d50037c143c00df03d70037c216400df076f0037c0e4400df0b9f0037c24a400df09830037c2d2c00df006f00dec017c130d) (ReplayFast.packedGroup 4 0x8c31340023036b0008c0db4002300390008c00ec002307ad0008c1ed4002308af0008c2e7c002305710008c1564002300b70008c1614002305890008c0f540023050f0008c15a40023099f0008c26ec0023032b0008c2164002304fd0008c0f5c002304f50008c2c3c002304390008c27140023049d0008c137c002306f10008c22dc002302e30008c2764002300e10008c0324002300e70008c0da4002301ad0008c06cc002307670008c1d94002300110066c25c4019b08d30066c1ac4019b06b70066c158c019b02c90066c0304019b058b0066c0a84019b02d7018040306019e00c180668030609a600c18060820920023036d0008c10e40023049d0008c1bc4002304fd0008c31340023036b0008c00e40023003b0008c1eb4002308af0008c2e7c002304230008c107c0023041d0008c2d2c00230bb50008c01bc0023058b0008c0a64002305630008c3254002305190008c004401c7010d0340402de0b0a00b782c4802de07aa00b78287802de0ad200b784cf802de137600b78195802de10b200b781eb802de09ea00b78587802de189a00b784e2802de06da00b781a6802de01e600b782b2802de12de00b785a5802de116e00b782e1802de00de00b78171802de0ece00b7808a802de032a00b780d682552013f099f004fc1dec013f036d004fc0dac013f09ab004fc028c013f0585004fc1624013f03d5004fc143c013f))
def a14 : List (Nat × Nat) := [(5,0x197c2200fd07603840e0030010004401c00c), (6,0xaa81a5050815405e01f), (8,0xc461a507203801820ae05081b80ca00e), (36,0x2aa06941fa0e006081fc0a8030017808003e011), (44,0x6ee0d281b80bc051017808003e011), (45,0x1a507e838018202f010007c02000e), (55,0x6941fa0f107703901a00c1), (62,0x1c5834a0e4), (79,0x1a507003040de051017808003e011), (80,0xc465540d283000fa06e01800bc04001f), (81,0x31106941c006f02880bc040011), (91,0x188caa81a5072038014206e02a014402200e), (96,0x1ac4aa80540278134096047)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d90005c1ed40017099f0005c1614001705890005c0f540017050f0005c0f5c001704f50005c2c3c001704390005c1274001708590005c00a40017006b0005c002c01cb03690072c039c01cb05450072c2c7401cb01b50072c075401cb07650072c06ec01cb08b70072c238c01cb029b0072c0a9401cb02a30072c28cc01cb05650072c216c01cb00e506504039e001600e780358039e005200e7842c8039e189a00e781b58039e06da00e7801c8039e007600e783d68039e115e00e785cf8039e0ae200e782ac8039e09b200e783da8039e133e00e782c28039e0b1200e781ea8039e0a1e00e781eb8039e09ea00e785878039e138a00e7819a8039e125600e784be8039e116e00e784198039e05c600e78073803ce03aa00f38079803e6053600f98152803e6054600f984b38159201e7099f0079c162401e703d50079c143c01e703d70079c13d401e70b0f0079c24ac01e7097d0079c22dc01e708330079c0db401e704390079c127401e706f10079c0da401e704fd0079c156401e700e10079c159401e708d30079c1ac401e706b70079c158c01e700c10079c2e1401e7058b0079c2acc01e70a530079c1d9401e701a903b340386133e00e185878038606da00e1821c80386093a00e1854780386126e09628005c01ac001700290005c21640017000b0070c313401c3036b0070c0db401c300390070c00ec01c307ad0070c22bc01c30b9f0070c15c401c305590070c136401c307b50070c267c01c305850070c162401c303d50070c143c01c303d70070c13d401c30b0f0070c10e401c309c50070c127401c303350070c038401e706f10079c0c6401e70bb30079c25f401e708b70079c119c01e708330079c0b8c01e709730079c065401e7029b065a40386189a00e181b58038606da00e1801c80386007600e183d680386115e00e185cf803860ae200e182ac8038609b200e184e2803860a8a00e1858e8038608c600e180bb8038602de00e181ab8123a00d700290035c216400d70c4d0035c0dac00d7036d0035c00e400d7003b0035c1eb400d708af0035c2e7c00d705710035c156400d704d90035c1ed400d7099f0035c161400d705890035c0f5400d7050f0035c0f5c00d704f50035c2c3c00d709c50035c0dc400d709bb0035c15a400d700e10035c06ec00d708b70035c038c00d703ad0035c25bc00d708e90035c334c00d7006b02a24038e06da00e3821c8038e138a00e3824e8038e037200e382a28038e0de200e384be824ba01c305850070c162401c303d50070c143c01c305690070c267c01c3036b0070c0db401c300390070c00ec01c307b50070c26ec01c300290070c216401c3000b0070c313401c307ad0070c22bc01c30b9f0070c15c401c305590070c136401c303d70070c13d401c30b0f0070c271401c301150070c065401c301d50070c038401c702c30071c0cdc01c7006b0071c06b401c701b30071c151401c707670071c1d9401c709a50497400a610b20029827e800a6189a002981b5800a606da0029801c800a60076002983d6800a6115e002985cf800a60ae2002982ac800a609b2002983da800a6133e002982c2800a60b12002981ea800a60a1e002981eb800a609ea00298587800a60872002984e2800a6069a002980148038e137600e382b48038e01e600e3807e8038e0aca00e382c58038e12de00e3845b8038e05c600e380708038e176a00e3819b8038e129e00e382a28038e0372015e8070c065401c301150070c216401c305850070c162401c303d50070c143c01c303d70070c13d401c30c4d0070c271401c3099f0070c0da401c309550070c1d9c01c303130070c151401c30b1d00af400a6069a0029842c800a609fa00298005800a6189a002981b5800a606da0029801c800a60076002983d6800a6115e002985cf800a60ae2002982ac800a609b2002983da800a6133e002982c2800a60b12002981ea800a60a1e002981eb800a609ea00298587800a60872002984e2800a6093a00298014803860aca00e1842d8038601e200e1807680386019200e182b1803860b1600e183b380386016e00e180ca80386033a00e180dd80386116e00e1847a8038606d200e1818c803860a8a00e1858e8121a016f034d005bc13f4016f099f005bc1624016f03d5005bc143c016f03d7005bc13d4016f0b0f005bc0db4016f0439005bc1274016f0015005bc0f44016f01af005bc06a4016f0545005bc1d94016f06f1005bc2acc1331002981a6800a610b2002984cf800a60b0a002982c4800a607aa00298287800a607ae0029827a800a6161e002981b6800a60872002984e2800a6093a002984b7800a609e20029845b800a6106600298171800a6032a0029800a800a612ca00298385800a60b160029807c8158a002b099f000ac2c3c002b09c5000ac0da4002b0315000ac0c4405d9000b86268002e06d6000b81b68002e0072000b801d8002e0f5a000b84578002e173e000b82b88002e0ab2000b826c8002e0f6a000b84cf8002e0b0a000b82c48002e07aa000b82878002e07ae000b827a8002e161e000b821c8002e138a000b824e8002e0656000b842c8002e09fa000b805b8002e09ba000b826b8002e0a8a000b845b8002e163a000b84198002e05c6000b80508002e0052000b80af8002e03aa000b83b38002e06d2000b80da8002e069a000b83b28002e0192000b82b28002e1696000b84cc8002e019a000b82c58002e14fe000b800a8002e01f2000b834f8002e001600e182b180386063600e1817780386056606228066c2d2c019b04f10066c0b5c019b06670066c2ae4019b02ab043c4032601e200c9807680326165200c9816b8162a016f032b005bc3134016f036b005bc0db4016f0039005bc00ec016f07ad005bc22bc016f0b9f005bc15c4016f0559005bc1364016f07b5005bc267c016f0585005bc1624016f03d5005bc143c016f03d7005bc13d4016f0b0f005bc2714016f0335005bc26ec016f0569005bc02dc019300110064c151401930b1d0064c06e415c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x39807a800e605e60039816381eba0017099f0005c1614001705890005c0f540017050f0005c0f5c001704f50005c2c3c001709c50005c0dc400170c4d0005c0db40017036b0005c0cd4001708af0005c00e40017003b0005c2e7c001707ad0005c1ed4001705710005c1564001704d90005c002c00d705390035c14fc00d707890035c1e8c00d705690035c151400d708e90035c25f400d705650035c216c00d709270035c00a400d707e70035c205400d700f50035c30bc00d702c70647400a612fa002984e2800a606e2002981b6800a608720029824e800a60de20029818c8253200170c4d0005c0dac0017036d0005c00e40017003b0005c1eb4001708af0005c2e7c001705710005c15640017) (ReplayFast.packedGroup 2 0x39819a800e612da00398626800e61772003982c2800e60b12003982b2800e6100e003983f3800e60016003984cf800e607aa00398287800e607ae0039827a800e6161e003983bd800e60b42003981b6800e608720039824e800e60ae2003983b7800e60ab2003982ae800e610b6))))
def a15 : List (Nat × Nat) := [(5,0xc461a507201b80ca02f), (10,0x3a086942fc10107883840dc05e), (20,0x6941e20e4070830415c09f), (28,0x6232d306941e00e406702000dc02f), (91,0x65f0d285f81e20e4070833419207d03701780a2011), (100,0x32f83f41e20e1038014409e011), (102,0xfd07c83c41c80e1068033c19a084), (112,0x7410d283c41c80e1068033c182081), (113,0x6941e20e404f82040fe061)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35b0003c049c000f01210003c158c000f05990003c0acc000f05170003c2b7c000f030b0003c154c000f023d05114000e049e000383f38000e0b12000381ea8000e0a1e000381eb8000e138a000381b88000e0ef6000382d08000e06da0003821c8000e133e0003824e8000e0006000782b18001e0aa2000780828001e000e004180a6801060b32004185748010608fe00418095801060852004182c580106009e0041815c801060fe20041828580106114e004183818010610e20041844581c82000707e70001c267c000705890001c0f540007050f0001c0f5c000704f50001c2c3c0007036d0001c10e40007049d0001c01040007058b0001c03fc000700610001c000c00cb04d30032c018c00cb04f10032c0a5c0df1006382b28018e19120063806781ac200c307e70030c267c00c303d50030c143c00c303d70030c13d400c30b0f0030c0db400c304390030c127400c3014d0030c1b8c00c300dd0030c013c00c306f90030c0a5c00c305650030c32240d61004f81a98013e09e2004f835881592008309c50020c0dc40083036d0020c10e40083029f0020c13ac008302b905284001e06b2000785a18001e0fce000781a28001e020a00078003801060aa2004180a6801060dc600418007801060b16004183f88010609360041815c814f2001f000f0020c037c008304d30020c02f40d35003382c2800ce0b12003381ea800ce0a1e003381eb800ce09ea003383f3800ce133e00338587800ce00d6003380d5800ce0ece003380d8800ce0eca00338495800ce06d200338626800ce06560033801d800ce0f460033845b800ce066a00338433800ce100e0033825f800ce00160033824e800ce0956003382c1800ce0aee003385d0800ce138a003381b8800ce06de003383bd800ce0b42003381b6800ce0872003382ae800ce171e003381c8800ce0066004184198010600c2004180318010601d2004180ac8010601ca004184a880106071e004182788010612ca0041837c801060b160041814b801060ac60041802780106065e00418093801060a52004180a680106049e0041809580106183e004180758010611520041812f801060082006583128019600ca007b825b801ee0b22007b81fc801ee15aa007b815b801ee03d2007b8113801ee0bfa007b82b0801ee101e007b803d80246063606e48032c0fd400cb03f303724013e0b0a004f86268013e0b12004f81ea8013e066a004f81958013e0076004f84338013e0722004f85c78013e133e004f82878013e07ae004f827a8013e161e004f80198013e01d2004f845b8013e0ef6004f82d08013e0016004f83f38013e00d6004f81b48013e0362004f83b28013e0356004f83b38013e01ca004f84a88013e071e004f81b68013e0872004f824e8013e09e2004f837c8013e052e004f82b18013e12ca004f82c58013e02b2004f80328013e00c2004f84198013e0aba004f84958013e0f46004f84038013e097e004f82558013e0b06004f82bb8013e1742004f84e28013e06e2004f81b78013e0af6004f83db8013e098a004f81198013e124a004f80998013e183e004f80a68013e03ea004f80fb8013e023e004f84078013e0b32004f85748013e0bfa004f823f8013e009e0091815580246056e0091830a8024614460091829a802460b2200918381802461116009181f7802460b0e009182f88024603d2009180488039e063e06bc8072c0db401cb04390072c313401cb049d0072c0d3401cb07910072c1be401cb04f101c7401ae189a006b8195801ae0076006b83d1801ae116e006b819a801ae10ce006b8403801ae133e006b82c2801ae0b12006b81ea801ae0a1e006b81eb801ae09ea006b8587801ae12da006b80358039609e200e580728039e171e00e781c88039e006600e786238039e106600e780cc8039e069a00e781e88039e100607668072c01ac01cb04f10072c313401cb032b0072c00ec01cb07a30072c0cd401cb096d0072c1edc01cb08b70072c219c01cb08070072c1f9c01cb000b0072c267c01cb05850072c162401cb03d50072c143c01cb03d70072c13d401cb0b0f0072c127401cb04ab0072c160c01cb05770072c2e8401cb077b0072c168401cb036d0072c10e401cb09c50072c00ac01cb002f0072c12dc01cb05590072c1eac01cb097f0072c056401cb018d0072c066401cb034d0072c1be401cb08030072c1d9401cb07670072c312401cb01310072c101401cb04090072c053c01cb06cd0072c047401cb017b0574401ae189a006b8195801ae0076006b83d1801ae066a006b84b6801ae0f6e006b845b801ae10ce006b8403801ae0fce006b84cf801ae0b0a006b82c4801ae07aa006b8287801ae07ae006b827a801ae161e006b824e801ae0956006b82c1801ae0aee006b85d0801ae0ef6006b82d0801ae06da006b821c801ae138a006b82b2801ae1912006b803580396005600e5807a80396005e00e5825b803960ab200e583d58039605e200e580ac80a2a00d7003b0035c161400d705890035c267c00d703d50035c143c00d703d70035c13d400d70b0f0035c322400d705650035c22dc00d703350035c313400d708670035c201c00d707e70035c002c00d7077b0035c168400d7036d0035c10e400d7049d0035c2e3c00d703910035c00cc00d702f30035c066400d703d10035c0c9c00d707670035c1d9400d7082303c8400ee0fce003b8005800ee133e003b82c2800ee0b12003b81ea800ee0a1e003b81eb800ee09ea003b8587800ee138a003b81b8800ee06da003b821c800ee189a003b824e800ee066a003b8277800ee11d2003b856e800ee0aca003b85dc800ee0072003b81a6800ee01ea003b83fb800ee0df2003b8401800ee0066003b842d800ee033203cc801cc0cd40073096d001cc00e400770b9f001dc1edc00770c4d001dc2ee400770807001dc002c0077099f001dc161400770589001dc0f540077050f001dc0f5c007704f5001dc2c3c0077077b001dc168400770c47001dc260400770559001dc12d406a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6182cc8018608fe0061830a8018612ca006182b280186191206b68020c267c008303d50020c143c008303d70020c13d400830b0f0020c2714008303710020c1dec008305a10020c0db4008304390020c145c00830adf0020c17f4008303610020c0d4c008304790020c013c008301470020c172c0083042d04544001e138a000781b88001e133e000781598001e15be07c68001c1624000703d50001c143c000703d70001c13d4000707e70001c267c00070b0f0001c06ac000707670001c06c4000707650001c24ac000703690001c12fc000709c50001c0dc40007077b0001c16840007049d0001c0db40007032f0001c14a40007024f0001c307c0007025f0001c080c000702010001c000c000f) (ReplayFast.packedGroup 2 0x580098001601a20005837180016000a04d28032c12f400cb09770269401860fce0061808280186133e006181ea801860a1e006181eb8018609ea0061858780186138a006181b8801860ef6006182d080186047600618381801860be2006181ae80186063e006180a6801860dc60061808f80186018a))))
def a16 : List (Nat × Nat) := [(1,0x65f2e8955034a1700a705202200f007203841820a004f02040dc06401800a402200e), (2,0x155022006b028013409604901800b402200e), (3,0x6942000f907403901c20c905f82e0152088), (7,0x155029006d034019c0a004d024804401a008), (25,0xc461a507803901c20c103700bc042010), (28,0x31186941e00e4070837819c0a004001b80a002f), (29,0xc461a507803901c20c1050027c0dc02f), (32,0xd3a5d10d285f829c10007c83a01c80e106e036017e0b805001b80a000e), (39,0x34e85381c20df037014009400e), (48,0x34e86942e014e08804001fa0f007203841b80bf05e02ec1580a004f02740dc06402480c002200e), (49,0xd3a14e06702780fe06e028013401c00b), (50,0xaa814e03701ac0bc050027812403e00e), (53,0xc461a507803901c20c104001b805e021)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4583858011605ca0045824b801160c5e0045832b801160c1e004582328011605520045815e80116040e00458104801160a6a0045844a817c20087034d0021c0cd4008700290021c22dc00870c4d0021c219c008703190021c0db4008704390021c1274008706f10021c13f4008703550021c12fc0087099f0021c1614008705890021c0f540087050f0021c0f5c008704f50021c2c3c008705630021c00cc00870b8f0021c0e44008708330021c010c008b0c430022c2d2c008b0a8f0022c258c008b03050022c1314008b02070022c198c008b05dd0022c30840ba5004386268010e06da004382c28010e09fa004382b18010e0066004384b48010e0722004385c78010e0aa2004381a68010e0016004382c48010e07aa004382878010e07ae004383bd8010e0b420043824e8010e0956004382c18010e0872004384b28010e1752004382b28010e0186004383598010e068e0043801d8010e0602004383188010e0c66004382488010e110a004382cc8010e112e0043806a8010e09a6004382aa8010e008a004380e98010e02860043802b815d200770551001dc0d1c007708f9001dc161400770589001dc259400770565001dc002c007703d5001dc143c007703d7001dc1dec007705a1001dc1274007704ab001dc160c0077036d001dc10e4007709c5001dc0b6c007702d1001dc15d40077059d001dc015c007700d7001dc034c00770143001dc134c00770555001dc225c00770043001dc221400770561001dc073c0077049f001dc198c007701d103244004e189a001383d18004e116e001381b68004e08720013824e8004e0de2001381958004e0632001385d98004e097e001384cf8004e0b0a001382c48004e07aa001382878004e07ae0013827a8004e161e001384e28004e06e2001383bd8004e0b42001380748004e03320013801d8004e0aca001386448004e0026006185c7801860722006184a880186069a0061802580186068a00618061801860aa200618621801860d66006181a38018611f20061842080186072e00618622801860352006180c3801860eca006180a38018606c20061802f801860dfa006182f280186154a0560802fc267c00bf0585002fc162400bf03d5002fc143c00bf03d7002fc13d400bf0b0f002fc1dec00bf05a1002fc0db400bf09ad002fc0afc00bf02cb002fc18cc00bf0599002fc14a400bf0205002fc05b400bf066302b04012e0b0a004b82c48012e07aa004b86268012e171e004b84cf8012e0a1e004b81eb8012e09ea004b85878012e0ef6004b82d08012e0722004b84a88012e069a004b818c8012e06da004b821c8012e093a004b83788012e097e004b81c58012e0056004b82c58012e14fe004b806c8012e0d66004b81a18012e005e004b81cb8012e188a004b85438012e0352004b83178012e059207648017c0db4005f04390017c0d34005f04fd0017c2e14005f0b290017c2a14005f02e50317400ae06da002b821c800ae0632002b81a6800ae093a002b8378800ae09fa002b85c2800ae189a002b81c8800ae133e002b82c2800ae0b12002b81ea800ae0a1e002b81eb800ae09ea002b8587800ae1566002b84bc800ae072a002b849b800ae0352002b85ae800ae0ece002b816b80c0200270c4d0009c1e8c002708b70009c13f4002705890009c0f540027050f0009c0f5c002704f50009c1274002704ab0009c160c002705770009c2e840027002b0009c00bc002704b70009c1564002700130025c158c0097004b002fc03b400bf00c9002fc162c00bf00b703b34012e06da004b821c8012e0632004b824e8012e0de2004b827e8012e054a004b85c28012e133e004b82c48012e07aa004b82878012e07ae004b827a8012e161e004b83bd8012e0b42004b835b8012e0d62004b860e8012e0b16004b85598012e0eca004b80208012e085a004b82ce8012e01d6004b824b8012e084a004b81808012e041e004b849b82d72008301090020c05c4028d0013845b8004e0632001381b68004e08720013824e8004e0de20013827e8004e0b12001381ea8004e0a1e001381eb8004e0ef6001382d08004e0026004184548010600660064801dc066400770175001dc0c640077036d001dc10e40077049d001dc1bc4007704fd001dc12fc00770585001dc1624007703d5001dc143c007703d7001dc13d40077029b001dc2d2c00770a8f001dc258c007700e1001dc0c0c00770305001dc1d9400770333001dc081c0077035b001dc3124007707b7001dc198c0f79003382c4800ce01e2003384cc800ce169605648009c267c002703d50009c143c002703d70009c13d400270b0f0009c1dec002705a10009c1664002700070009c1594002700f100024001e06da0007821c8001e093a000783788001e09fa000785a58001e12c6000785a6812b2000b05650002c3224000b00bb035b4000e097e000381958000e0016000384cf8000e0b0a000382c48000e07aa000382878000e07ae0003827a8000e161e0003824e8000e0956000382c18000e0aee000385d08000e0ef6000382d08000e189a000381b68000e066a000383f38000e100e0003801d8000e10ce0003845b8000e0f46000380358000e06d2000380d88000e0356000384958000e0eca000383b38000e0066000380158000e005e0003825b8000e0ab2000384c18000e01960003802f8000e01d2000380ac8000e033200038001800160af6000583db80016098a0005811980016124a0005860f8001603ea000580fb80016101e00058003800160ac6000580828001600820005815580016056e0005829a8001600c2000582c3800160096000580028004e1686001382cc8004e10d60013808f8004e0bee001381ae80532000b07e70002c0414000b00e90002c017c000b08b70002c267c000b05890002c0f54000b050f0002c0f5c000b04f50002c2c3c000b077b0002c1684000b036d0002c10e4000b047f0002c22a4000b08110002c060c000b05ad0002c00140027058b0009c2594002705650009c322400c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xed0022c0364008b055d0022c0e44008b09690022c012c008b06b30022c0694008b03430022c00bc008b00450023c0c04008f035b0023c0b24008f02cd0023c2d3c008f02c10023c2d74008f03950023c24dc008f03850023c1264008f05990023c011c00af00bf002bc09e400af0567002bc224c0975004581b68011614fe0045824e801160872) (ReplayFast.packedGroup 1 0x8b03d50022c143c008b03d70022c13d4008b0b0f0022c12ac008b05830022c15dc008b0ba10022c1dec008b05a10022c0dac008b058b0022c29fc008b))))
def a17 : List (Nat × Nat) := [(1,0x6230d283c01c80e106081b805e021), (2,0xd3a14e06702780fe06e033814009200e), (3,0x6941e20e6072038419e0c1), (9,0x311869425e0f1072038418209e037019004200e), (21,0x188c34a17e07883901c20cd06483040dc06402f014403e010), (23,0x197c34a10007e83c41c80e106483181880bf0580144090040), (25,0x197c2000f107203841600a50380144092011), (29,0xc465d12aa069425c10007883b41c80e106803341900b005001b80a804b02000c405e00e), (32,0x2fc07f03d01e40dc05e), (33,0xc465d10d2853825c0f107203841900c105001b80a202f), (34,0x1a74cbe6230d2853825c10007f03c41de0e407083401980c906082fc1680b0052828012008403801b80c805e028813c090040017808403e00e), (47,0x6232e886942000f907883a41c80d006683281880b005001dc0c8040)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1704 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1704 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1704 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1704 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1704 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1704 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1704 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1704 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1704 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1704 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1704 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1704 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1704 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1704 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1704 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1704 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1704 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1704 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1704 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1704 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1704 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1704 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1704 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1704 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1704 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1704 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1704 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1704 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1704 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1704 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1704 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1704 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1704 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1704 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1704 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1704 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1704 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1704 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1704 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1704 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1704 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1704 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1704 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1704 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1704 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1704 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1704 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1704 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1704 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1704 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1704 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1704 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1704 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1704 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1704 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1704 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 62, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1704 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3646) : outRef i%2≠0 → outRef i/2<1704 ∧ newAt (outRef i/2)=i := by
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
      · by_cases he49_53 : i<3392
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
        · by_cases he53_55 : i<3520
          · by_cases he53_54 : i<3456
            · have h := routePg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3646 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3646 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3646 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3646 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3646 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3646 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3646 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3646 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3646 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3646 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3646 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3646 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3646 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3646 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3646 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3646 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3646 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3646 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3646 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3646 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3646 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3646 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<3646 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<3646 → wantedMask (newAt (1472+i.val))=get4 s18 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<3646 → wantedMask (newAt (1536+i.val))=get4 s18 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<3646 → wantedMask (newAt (1600+i.val))=get4 s18 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 40, newAt (1664+i.val)<3646 → wantedMask (newAt (1664+i.val))=get4 s18 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1704) : newAt i<3646 → wantedMask (newAt i)=get4 s18 i := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := newPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
