import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x74037c0aa43471ca81c70a5c1c60cd829606fc2840d1435d06f82830d0c72906b826b0cc43301c987241c7c7151c500680a540670a4c29201982911c4c02c099002b098826100a8260095425405dc17905f817605e0712070c1ab00981a9011c07e01f407c016004a01240480064018 else 0x1c7048a0df837f1118380111c4881cf873a1cd872f1c6c3720d9c36910f036a10f44780d344731cd471a0854216074c4071cf07391cd07321cb87271c847190f7c72d1c6008602143d701b406c0fe03f71cb07251c5c04e00c03e100bc3dc0f6c3d61cac7201c5824108f823f0dc42aa) else (if page < 3 then 0x1a3c5eb19dc5dc18ec5d918e468d176c63a18d4660173c5bd18ac5ba19d862a1990675188c65e188865c16ac6210cf465518d0568185c61618545b5176056717245a8155857c15ec57a158c562156055714c45301d0c7421d0073b1ce07331cc47281c8c71d11487411cfc73d1cdc730 else (if page < 4 then 0x1270490122448311d0457112844110fc41f102c3fe0fd83890e043730dac34f0cac2b30a7028a09bc24a08801d406c41a50528088013c0311c306871bcc6801bbc7071c0c6e11bc86f51bc45e117746d317046c417006eb1b0c5fc0f143c60f303c80f346440f386451a185ed19e85e9 else 0x100840110003ff0fa83e80f983770dd83750dd03590d5c3560d543540a882a10a7c27609d027107b01eb07a81e907a01e507901e307881e107801d8075c16a05a4168059c16505901630588161057c15e055815105344ab127c45f10c84030fb435a0a8c27b07b816e12dc4b112a84a6))) else (if page < 8 then (if page < 6 then 0xa6848509b026e0f9026d0f6446f11b448711dc47207243fb07283fa0fe444406bc3e306c03e210e843910b83d810b042b10a834a0d1833409583330cc8082073c081013404c012c1aa0744069019005b00b801b00707521d4474e125445d116c45a116443010bc42d1048410103440c else (if page < 7 then 0x4d84f016b400d17e40130d241b810d06071a7036c152866f1ac06361890704186c6b71c187011bfc6ee1af46ea1968657195858015fc5cb17285be16e05a914785da14645bc14605b31598565159056114f853b14e853914cc53214bc51f147051514d85140ce4496124c2990a6c3fd else 0x12bc1cd07381bb12a0753101474d0de874c0d0474b09f02a51d282a41d144a1118c42410603ef0d6c27d05d074400500540cb43ee105c6b30d202000ecc13d05fc5df148c68b1710379152027e1a0c28600ec4751d3c1ed050c35817905f5101050e1b645f4180849807fc6f813ac502)) else (if page < 9 then 0x1a38600150467f14dc3a61ae458918cc05115bc6a817185d516905a515106130ea0611003855315c456b1a085a3169c54e169860818306091a106851a746e0182856d1a7c6f41bc061418c83a70ea83a915c056e18485b016bc5e7194405319cc67414a042210841b4094049211ac46a else (if page < 10 then 0x1ac84330df41ef07cc6700e2849710945cd18185cc17806e71b445d21b2c6e61ba055e1b305d61ba468a1a2469510a0620193c672108c41b1a603820e0c242090c1fd08504ff140059810d426a13f44ea131865d14345f800f0384110036f0db837011243850e1c38601dc03800e836d else 0x7c81f105cc41913404d312e06fd094867d0798289147405610d864b13d046906dc4d616c85b40654654098c5071d181b518745c5151c69a0dec00b002400c0028003108046606c8006001c004004047d11f847a1484520091c522052419414a826500441bd1a5867c084c4f713e824e)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x8b031806a01a607080c202f80c009742a011a04fe18401fe139023a0900658060069904f8364139814b087c14804fc21e15e069117ec6ab114c38816581fb08f44d5080434208f02490d3823b135c3a50d4060b0a9852413cc14405d44bc0fa421b13207491d1c1b610183f00d701f0 else 0xe6439e0e5c6781308074093c05514f06a716fc550073033f0cf84f9157432f158052b178c65b12b86b509205fd16486a11a4c4f602ec4b212d82270aac0bc0bf03260f9c4e70a3024613b82190f744560f784540f800cd10dc0d9037821808c422a089822410e046402fc28e08b8232) else (if page < 14 then 0x9cc39305b03980e5411312904800e905ae0ae40cf19084b90e3060519a0094138c33802cc16d0e58663118420216dc22116ec4f113c85091428653162c4f5161067e196451a133400116085ee17a85ec09fc491193032e0ec432c0d001070348590175c5730e7c3600660631065c076 else (if page < 15 then 0xbb06fc0bdc6ae1bec6d619002eb0c384a2128c3ba0ee44810ca46270bc43370ca03b80fcc46e0a2070218f46481c2070d1b8c70e129c0a30200525076c4840f046250c641df08d01450cd418f055c0b219a421d116035e130c24b09301370c5c48e037c1fa09d41160ec83920d3034b else 0xba462e0bf859c0b982ef18e0646191c649102440a0a04258068832711fc1a11c146301c006fa1ab070a192870f126410803f01211268120049c3d310200360f483f200fc3f10a1404101002b00aa02b10ab42a706702af0bb82e3113444f066407001e86dc0bd82ea0b802c00ba0643))) else (if page < 19 then (if page < 17 then 0x4084e513e04130b486aa0ed806b06744ad0b78581024406f017846004000620b242c70b703610f686d201a86c71b6c2f50b902e21a040c300a40150f283620c3c01e03042c61b005a10b7c03218f06d01b086d816882801b206c618b46e20bb46dd1c242f41b902dd11c048612a4476 else (if page < 18 then 0x35c15c19e42ba0b685fe16742ce02e43ad0b300840edc10d01c406004b06a509e80a410680e611302f217fc3cb051c12a031c12419406a4059840e123c42605c01da04ac4cb133c10c065810f0640482122c13c04ec0a2067844e02940dc03f80b70a4025f02d40a0045c0da107041e else 0xb5c38d140c6be16682e704e839b082c42703e41330c1812e039c0b102680a804b411507e009c07e40f805380d30ef06610ad05e802980b40c1021003d83f50c2c11d17c050c13f02fd082021219044c102a430010a403d048854615c80ce0ed0039024c09d06440e210f83c918702d1)) else (if page < 20 then 0x7428b054c30a04c428d024008a07f01a311b0601049805f04a003402d833a01741c50bcc39c0c5810104185930b20344088c3f4198812508243be0afc38b04d40f409104ec00cc07508444d805682cf04c00cb13742e104242c40b603af046c50815d83bf112c45c15303940b94270 else (if page < 21 then 0x4605ef0b0461f046854f02e87500d4447b0ca83030bfc19f07542d90b082c30b342d305180e104502450af02f90c1c16b114017105c82cb022c11f081c2b6060809e060c2d00af41a40140193068002205f40210b143250c8831d0c703240c7c31e0c683200c8432304c82f0056c154 else 0x1d502d508882b7080c0980a7420402644a50b580d504d01810b502b507642db081815902542b8026c2bb003c2be0b2814005041550758139050820a11943910e3c150)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x13e04f80d481ea13e00f903080c70b840c5045c1160324407016c0c808b832702b409e13e04f713e04f813e0154032816f03900c4034c4f80b744f80d2028e03000c107e04f8008400107dc17003c00c30448173031829402fc35a029417105e81990d400e305f01e905e018005f41cd else 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e008513e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e040f13e04f813e04f807d8235) else (if page < 3 then 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8 else (if page < 4 then 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8 else 0x13e04f813e04f813e04f813e04f813e04f813e04f80c0c4f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8))) else (if page < 8 then (if page < 6 then 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8 else (if page < 7 then 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8 else 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8)) else (if page < 9 then 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8 else (if page < 10 then 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8 else 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8 else 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8) else (if page < 14 then 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8 else (if page < 15 then 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8 else 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8))) else (if page < 19 then (if page < 17 then 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8 else (if page < 18 then 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8 else 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8)) else (if page < 20 then 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8 else (if page < 21 then 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8 else 0x13e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f813e04f8)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x4101e80b403bf408203d01dc101e80ec05b0407a03b01acec25fec07602b00dfb01d80cc057d80cc05601bf603d01d80cfd01d80cc057e408203900cf902080e4053e408203901af902080e406f0407203700cc101c80dc0530407203701acdc25fdc06e03300bf701b80cc04f6603701a80cfb01b80d40672f096cbc2532f08fcbc2232d088eb01780ac017ac07602f015f602f015802f580ec05a02bd602f01680aef01680ac017d80bc05a02b948447380bc04e007ce037017809f7017809c00f9c06e029013e701780a404f780a404e007dc05e029013e501a80b404b9405a029012c101080640230404201d008c1010807c0230807c0320118403e01d008c7c223d807c03a01bae03700f805f700f805c00fb807c0320178402200d004cd016804401b3403a011006da01d00880366804401a00b92029008802648064022009a4032011004c9008802400f48044012007,0xa970a690a3b0a0d09df09c9099b096d0940091208e508b70889085b082d07ff07d107a3078d075f0731070206d506bf06a90693067d06670639060b05de05b0058205550528051204e404b60489045b042d040003d303a503770349031b02ed02c00293027d0250022201f501c8019b016d013f011200e400b60088005b002d0000) else (0xbe8447e81ec0ea06dfe07b02d80eff81ec0d603bfe07b035816ff81f40f603bfe07d03d816ff81f40f606bbc853ef2149bc8506f212fbc8447c81dc0d2039fe07702b80dff81dc0ce037fe077033815ff81e40ee037fe07903b815ff81e40ee067fa07903a80d7e81e40ea065b08506c2111be057027807ef816c09e01ffa05d0268077e81740b604da785369e149a785069e137a784be9e12da7847e9e111be04f025811e9a12fa68446e813409600d9a04b022803768134096045b604f025802e7813409600bd604f026812ed813c09a04ba484be92129a484474812408e009ae04f023801f3815c09e0479e049023801f3813c092047ae04f024811f28134092045a084be8211fa0844704102041010e08104072021c102080f40438204101e80e7e810407a02d,0x944092e090008d208a408760848081a07ec07d607c007aa0794077e0750072206f406c60698066a063c060e05e005ca05b405860558052a04fc04e604d004ba04a4048e04780462044c041e040803f203c403960368033a030c02de02b0029a0284026e0240021201e401b60188015a012c0116010000ea00bb008c005d002e0000)) else (if page < 3 then (0xff06082fc177820bf05d827f0417e0bb05bfe830417a09dfd06082f415b820bd05682770417a0b5056fe830417a0bbc105e82ec13b820bd05d82b6fc1760b3055fd82f41760b3bd05d82cc137f20c105c8267e41820b9054e082e4152099f906082e416f820b905b82a7041720b705ae082fc1720b7f705b82cc14fee0bf05b82cefc16e0b3053fb82e416e0b3b905b82cc12f720b7059829eec16e0b3019dd82dc16a0b3bd05d82b4157760ad055822f9416a0ad052f282b41520a5b505682a414bc20c10508267841820a104edd827c13608bbb04f82741376e09f04c825e4411e08d044e682b412208dcd04e824411b5a09d04882373412208d045d6824411a08bc9054824411352099048822724122089043d48244112087bf85f6fe179bf853efe149bf8506fe13bbf84befe12dbf847efe111fe07b03b817efa179be853efa14dbe8506fa12f,0xa480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780162014c01360120010a00f400de00c800b2009c006e00580042002c00160000) else (if page < 4 then (0x3dc0efda06deb035f481a7940cbbe05fdd02eec81675c0af9e04fcd026e5812f240937a03dbb01ddc80e6dc06f6a035b1018d680b6ac05752029a7013d080867c03f3a01d9700bc880463c01f1a00d89004c3801ffc1fa0fb075fc83d41b20b9f907a83a41b3fe0f907b82dffc1f20f706bff83e41ee0e7fd07c83d41cbc20dd06c8346020e106f8366020e106f8377841be0dd06cfe83841ba09de106e833413bfa0e106e8337e41c20d904cfc83841b20c9e106c835c133f20e106c835f841b20d7064c001820be05e02e01600a0c105c8284083820bd05081070417a0b9020e082fc162041c105f82e4083820bf05c82c70417e0bd020e082fc17a0b1c105f82f4173fe0c105f827ffc1820bf05be082fc16e09f,0x8aa08950880086b08560841082c0817080207ed07d807c307ae07990784076f075a07450730071b070606f106dc06c706b2069d06880673065e06490634061f060a05db05ac057d054e051f04f004c1049204620432040303d403a503760347031802e902ba028b0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7f03300fc04ce006601800999805502667033009c04ce006401800919005502467032009c048e005d01800757405501d6702e809c03ac805d0120075c00b603000dad80aa036ce05b013806d980b602600db2016c04801b7002b00c002cac02a80b33815804e016540154051740a801d00a2b015002c0147f02780fc01efc04f01f003df009e03c007a780e601ee004f018003d3c05500f67027809c01ecc04f013003d9009e024007ae813c03a00f5b027806c01eac04f00b003d5009e014007bf812007e0087e02400f8010f804801e0021200730087002400c00109002a80433812004e008660240098010c804801200217409001d0042d8120036008560240058010a804800a00213c09000f0043f810a07ef804281e38010a0608502ae60214099900850245b021406d580850165402140513c08500f48021402101040ff81fff40fbf607b,0xa3b0a0c09dd09bb098c095d093b090c08dd08bb088c085d082e080c07dd07ae077f0750072e06ff06dd06ae067f0650062105f205d005a1057f0550052104f204c3049404650436040703d803a9038703580336030702d802a9027a024b021c01ed01be019c017a01580143012100ff00dd00bb009900770055003f002a00150000)))) else (if page < 8 then (if page < 6 then (0x3681ac057ec0da06bce047013f7033809fb819c08fa40ce027da065022f50368197a81a40cbcc0d7cc0cfcc0cb6c09601bf605b025df02d806ef816c097740b604bbe05d02dd7023805fb815c08f7c0ae017be057023f702c815ef81640afd40ab5408b740ab640ab5c0abd407a035ea03901af501a80cf50198097d01a80cf901a80cfd00e8036e808403bd00d8036c8064013c8064013900b8026100c805f500ecb015802eb00d802e580340171c04e0078e009003d801f8b1c0f811bbf581a77e00f0073fe07001f80c1f80e003e0183e01c00780307001cc0c1f807c02afc01e00abc006002aff03380fc04ef806701e009dc00ce030013b380aa04e,0x7ee07cd07ac078b076a07490728070706e606c506b1069d0689066806470626060505e405c305a205810560053f051e04fd04e904d504c104ad0499047804570436041603f603d603b60395037603550335031602f602e302c202a202810260023f022e021601fe01e601c4019501660137011500f300d100af0080005100220000) else (if page < 7 then (0xaa801f008803f841680a104f8212d415fc138098aa800a0034001fe0c105d82e016a0b00505180ee048023801af808003e81b00ca05c01e00d6d415fc038018afe0558003dc1c20d70680282000fd07a03b01b80bcbc02000f206802a80e3a01700b005482901116a0afe0b5e806c03401920c60627d83ac157ee0e7053fb83a41cfd20e5052f4839418bd60e7eb072f38397dc1be0d7df06b831f7c1b20d7f505a82cef416a0b3b905a82cf7413a08dbd04e82377413a09bbd04e826f64172099d90508266e4132097b5042da82767410b6a09999042ce82672c11e08bab047822e6c11e08b8f046822f1c14e087c7047821e9c11e08797047821e9c11208797044821e3c112087c5042d282162410b1608787042f3019fb039f5039eb02580afd81ac057ec0d604b,0x948091608da08a80883081f07e2077e074c073406ea06a00656060d05e8059f057d055b0539051704f504e004cb04b6049404720450042e040c03ea03c803a6038403620340031e02fc02e702d202bd02a80293027e025c023a021801f601d401b20190016e014c012a010800f300de00c900b4009f008b00770063004200210000) else (0x1dac1fc07eb5057f04e0072d302700396a0afe09800c76b07e01f3b51d0f2f8330099a70cbf88c17403acbc623bf60b401a6222fddfa2e882a005174c15802cbf45d3bf45d105600b2d315ffb583e00f1bbc1c0060d620d602b01534e833809d97c190048c460b601b5d305400a2bf02400215f8aab55010c0840035540450210015740b605980cabf83200915fc19c04ee40640316cc076035b5057f020808403f80040aa802f00f803ed3008403e0118003841bc0d80680276bf8217f01f60ea06e82eaf81780bb05902a81355fc17403af907082e014009904b02231102a00510007c83d81d00d805c6903280a65006501c00c005202600474238b83940d4066ddc6b19e040807aaa013c05e00fb602d015806d5fc1c20a104fff837c13f5fc19804cfd07083741b20b404270837c19fc20df04fc001c20de0668324141f80f507202d00e96a0138098020808403ffe0e106fda0270130084e106082d0142084,0xb090ae40ab20a8d0a5b0a360a1e09f909e109bc09a4097f09670935091008f808c608ae088908640832080d07e807c3079e07790761072f06fd06ce06a9068406620640060105ec05ba0588053e052604ea04a1047c0426040103b70396033f030002e802c6029402650233021101ec01a30181015f011500d9008d006b003c0000))) else (if page < 9 then (0x3fc1fa0ee07082f8177fe0e106e03401820a0d0058028012208b0447f83e81f20de06082df401600a0048823010f0005e02dc1600a00207703781a00cf065031bb81bc0d0067832811df40ee07603ac1940aa8d016803c01c00d802bb01600ad05502901190007f83e81dc0de05f7d02f81780bb055026bf017a0ba05a02b01397c0b805b82c814c096f605c02dc1640a604b6802c01400910460223d01780b805a82c81490005f02e01600a00207402e01600a905302922c05601b006002e006e8068032418c0c40447602f01600ad0550233401600a004882381190007c83d01d00d805c6f02f814009f04d025bd817c0b805b829812dd00b805802a414c088f605f02dc1640a604b4001c20dc06c03401410007083781b80d80504001c20de06c03401410007c83d81e80d805c4001f20f607a03a01710007e83e81d80dc05e4001c20de06e03601a10007083781b80d00506e02f014009d04d0232000fd07d03d01d80bc8003f41f40f40760372000f907b03d01d00d8f407603a01ca0c40527d02f81780bb05902aa000bc05c02c01400408002f81780b80500102000be05e02c0140040ec05e02c015a0a40465e02c015a0aa0520233b01780b005682a8149f00c005c82d8168098f805c82d81680a804c6082fc1680b304fff830417e0b4059d280f604c025802be01ee0e606b02dbf81ee0e606b02db20150098044821aea07202d01580a91b03901680ac054ba815006801c00c4bc0e806c0340194088024e86072e8470307503900d4064e8470307303900cc064,0x11c6117d113410eb10a21059100f0fc60f7d0f340eea0ea10e570e0e0dc50d7c0d330cea0ca10c570c0e0bc40b7b0b320ae90a9f0a560a0d09c4097b093108e7089d0853080907bf0775072b06e20698064e060405bb0572052804de0494044b040203b90370032702eb02af0272023601fa01be01810144010700b00098004c0000) else (if page < 10 then (0x66032018b6a016a055be02000fa07a03a017008203bafe09e00f62204f007ad302d7981035881cf58835c0b40548003841ac0d0050026e000fb07083581a00a0d605d827c137c20dd06b0277f41c20dd06b7083741ac0cddd06b026f741ac0cbdf06e835bec1ba0d6d704f027013608adf06b032ff01ba0d70660273fc1fa0fb06b7f03f01f60d705d7e03ec1d40d705d7f83ec1ac0bbd3a0ce03f817c0a90007f83b81bc0be05a02cc1560a78003fc1f20ee06f02f81680b3f807b831c16dac40b405602a6b103f817c0a804f8003f41f40ec07083341797c04001f40d805501e5f010007d036017c0b603cb505550480104043698120041010da8048010404201fd6205f02a013c03f0007c83841bc0d005a02801090007e83841bc0d005a02801090007e83841bc0cd0500246d30156f008003c81a00b0037019809e000e106f03401920b405002138417c0b404f826812c084e105b82d013e09a0470212000f907a03a017e0b7059fc83841bc0d006082d01090006082ec16e0b505802825006801c00c00520260045f010007d03a01b00b803cbc02000f207603a01a00b17804001e40ec07402c00e2f008003c81d80d005801c5e010007903b01d00d0038be02000fa07a03a01b00b97c04001f40f406c02e00f2f808003e81e80e806c01e5f010007d03d01d00b803c9601b007803001680a80192801c00c005202601200225006801c00c00520240045e010007903a01a00b0038,0x10bf109d107810140fef0fca0fb20f9e0f860f540f0a0ec00e910e620e330e040de20dc00d9e0d7c0d400d1e0ce20cb30c770c3b0c0c0bcd0b5c0af80ac90a970a580a0109b70960092108ef08b00871080d07a90752073a06d60672061c05c6056f051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0xba009e00f5a904f007aaa8240021ac019c04ecf048823c1099e09f04782122810c084ea0730393901680a80528092000f907b03a01b00c105beb82780b401ee104281a4053820b705482165803c01800bc05a024006002f1101577c1ac0be05e02ec1659e0c105f02d013e084e8470303501980c96a016a01c00c4001c20df06803301920a004c8244109ee0d705f02e814009f04e0267d817c0b805b82c813e099b5009c04c0104042011ff07e83e41c20b4059e232aa02e816c02f015809e000fd07603841be0dc06803041780b30426222bfe2201a0070031da0b805a82b41520a6fa06082ec16e0b5055026b601820a9050026412c0888003f41f40ec070835817997817403aa3802800d17005001a9600a00349c014006a803400e0060014006e406a03301900b405602a5740e406a0330193901a80cc06402a00d0038018b4056005001b901a80cc064005001b30158090047005001a4c06601b00a004e006b0035c10a068b003fc10a068c104281a3e41c20c9042f0835c19e0c9042e7830010a021fd07c839410bc2091042803ed40214082021008ec827812e086c44554074030416009904200dc05e027ba03580bc056006bc02000f207603400840330007f83d81dc0de05dc001fe0ee06f035c1820b79981c80be054027807e000e1068032416809f0424001f20e106802d013e0849401a007003701800bc052024,0x10080fe30fbe0f990f740f450f160ef40ed20e960e3f0e100de10db20d4e0d360ced0ca40c650c330bb50b520afc0ab00a670a0e0983096b093908f0089a084407ed07c807a50782075f073c06f4069f0662060005d2058a054204f804c8049804760447040b03dc03ad037e033f03100290025401fd01b3015c011200bb00640000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x14004001040780380180082800c004000f00700309b01d8070037019005a6c03801b80c804c0169d01e807803b019006a3c05e010007c03400e8f008003e01a00b003a3c05e010007c02c00e9b01d8070037019009b0417a07c02a80b35881a80cc0648003841bc0d006682d0140084f807b83641900a1afe09c04c010404201fe807203841be0dd06683241680910425602781380980160086000c105f02c007a021ec07403941880b5059e5e010807c0230007e83b01be0d605e57e048007c01f7803f81e40e806802080df8419e0b4048821358033813c00ffe070017c03f3c090042803f11024003e00ffe067017c03f9809c048023c11b0007f83b81bc0d606082ee000fd06082ec1700b705802834e98881fe0e106703034e833813c07f02ffe02e815804101ef0827c1238881c20ce06082dc13a09101d808403f88819c0c101d00d8043a00b7058028013209704882131103841bc0d006082f816e099010807e000e106f034016c0a0042020007803801b00d711033818209f01d00d80438881c20c105f02ec16e09f010f0830416209f04200d71100d0043a00c105e82e01600ad054829813209104240016a0b005001032f030006b0007d83dc1c20d005062205600b31102173c1820b705a027c1099c090017803f110240021d80dc06803341600a004882301099c0c803f817c0919c07f02f807f8417c0bb05a027c11c084ba45a9ba05a7afe09c04c0070031a7019804cd380c802465e05b00dae9169c13c01e,0x113110da109010460ffc0fb20f680f1e0ed40e8a0e4e0e1c0db80d7c0d300cb30c6a0c200bd70ba50b5b0b290ad20a960a640a350a0609d409a50969091208ae0862082307e707c5074506f906960616057e052504bf0476045103c7038a0365031b02f602de02950266024101d101950166011000f800e000a1007c005700320000) else (0x10005f02c015a0a00420102000f905f02c014008402040017c0b005482801080408003fc1dc0de06082ec16f9a0c9058028012208e0424440b803c010007403400ca781d007803801a80c80492f02500a803400e006002fe41b00c104c8258122087ff07e83e41dc0de05f7c83d81d00e10608267a01820b505682a41115c03001740b404c00e5d01e807c03a81900697407a01e00ea06401a7f833c16809f04266027012008d0454c807403601a00cfa81740ac055822b9816c0a8053821bfc1c20a104fdf82f416c0b3b520fe03f72033018b8009e0480087fc1f60f807b83d41c20b40507283301820b505802b4121fe0e407083381800beff07203841820bbe1066830416809f04262208800d006002d008803b778300108081dde16007f830010388c2800c004001e406002d0105f010007d02a810405b698aa811002080b402200eafe09102f80c005f4007f83841800b50186b106402780be04f024554070833c1820910424b00ca03c01a80c005a02ad6262206703040fe07b03b81ac043c20dc067828013e084d620fe02f815003fac4aa80540278134096047fe07003380bfbb8aa804f026812c08fc00ce03f817f7715500d604f025811f58955023c05e02a00dc04001f0076ee02d015b77169823c04f010007c01dbb8b4c11e02f008003e00eddc05f027807ed3050018008003c80ec060020b4c14006002000fa0370180082d3050018008001b80c005a020b4c14006002000fa03001480837703580adc081c00608f017803e01a00b003a7407a01e00ec06402aa003001000380180082800c004000f0060020,0x1269121211bb1164110d10b7106010090fb20f5c0f130eca0e810e370ded0da30d670d2b0cee0cb20c760c470c180bf30bd10ba20b3f0ae90aa00a640a1b09c20990095108eb08a10848080907bf0773072706d0065d061405d5057c054d050104d20486041303ee0395033c030a02a4023e01d80172014d012800de0094004a0000)) else (if page < 14 then (0x2bf82a00680288003401680ad05482801220840206803041780b905802b41520a00488210021fe0b005482801080408003fc1c20b00500244108040aa808003601a00bc04f01800bc01ddacdde0b0054828010808103cd002440f2069be05a82c01400408003e01c20d60680320140098ff06082c013e08e042010405dac41d40e605b015009e04d01d808003e00e8003b81d00e6070833416100077033c1920b0047022010e084c4610006082f816e0b005002100fe07b0204001c20d806b034014188c1800b5d380cc05d017806002d015008003e01100762206783341820b404882133816a0b302700ceaa044009a049018008002200e80038419a0c906082d01600a004882100210007e83e41b00bd05a02b01520a00420102000fe07c83a01ca0e105b02d7fc1fa0fb07c83841700a003057f07f838419e0c1010807ffc1c20d00670324142099c44140060020005a0290107f03841b20be05b82c8133c20d006082d016209f0427083401820b4059827c109c20de06803241820b40427083781a00cd06082d0109fe0fd07d83dc1c20b4059f083241600ad04c824411fc20d006082f816809f0424001dc0e1068033c14008e8003fc1c80de06082dffc1fa0f907082d41670007f839016609f042f203781a00cf0470212000ff07e83901bc0bee1068030417c09f0477083601a00cf060827e000ff07202dc13f0007f839017609fb405280b4053da8e06072c00596000cac808100065888ba20b401a4f025011806002f015003a3c0b602f00ec04001f0074001fe0ee06b03041760b50580278121fa0f907603841bc0bc05c828013bca0d006703341780b00568232000ff07083401600a00420102f008003c81a00ae04902080de5006802480e006e02f0148047f01d80dd06b83301600ad0554a00d004902080dc052026008cb00d806501e00b405200c,0x1546151414a3141913d0136c12f912931264122811c4116110d4107d100c0f7f0f350f100e830e2a0dee0d880cfd0c720c0e0bab0b520afc0aa30a4d09f709a1094b08f5089f084907f3079c0752070906bf0676062c05e3059a055d052004f104cc04b704a2048d0479044703f2039b031d02ad024a01e60182011e00bb00570000) else (if page < 15 then (0x1760ad05580ba020ff070ff83bc05d0107e8306020fd070fe83b419bfa0ed056d882a405dcc0b6053821805f0207d03cc081fc0f30207f020c081f40830206981018e082c4153820b10176082cc082033da0318103c8107c81a4093e40d2065f2069014fe83b41cbda0e5056f682c7b41d3de0eded068c041dbc0c1f807cb5055408802d4060029010004401da701980ac00880372012e090044821a000d006082d014009e04880c405e01eed674238b84001fa0fa07282f00fe0770357f833c1820910420107fc1dc0ec06f03041760b005682a81534f040019409a0490187f830413c03100f6230a0030010a0800180082bf024005e00fc460b301a80cebf053822009002f013c060020008d5407f00ec06002f016804311050416809e01b80d0060020008803b2f030016bc00ce02f807f800d40660320182000ec06f9e0c105a02b412208e0426002d4043978180021dde0c104f8210082034010804401f40060020006a030d380cf05a02c014009104201b7f819c0c8050024410807f03c80c005e02800f803b589a701fc0ce06402d014009104202000fe06d01800bc056027010807f2014009104201e4080028aa817f02f013c06002f00762305a8102d013e09104201032f010006b88c080035,0xe850e560e330e110dee0dcb0da90d870d650d290d070ce50cc30ca10c8c0c770c550c330c040bf00bce0bad0b8c0b6b0b490b270b120afd0ae80ad30abd0a980a2509e609aa092c089f085607d9078f075306fa06c80696062305ca054a052504f604ba04990443042103fc0389034c02e60242015a010400ab0086004a00250000) else (0x5b82a414e02ee907282a6080c405f820b1048d8824405d620ad0176082c415ba20b1e9058f782c7681ac09bf40da04d82031014e0829408202582031008e9018ed034e202f008fc83a41cff20e9054fc83a41cb0107c8386020e1060c041d301058c041dfea0759700c005e02a0074b806002f013003a9c05e027811801d7e04001fc0f4076a7013c0940460075380bc04f025003a9806c02e0134094044da065026c400600200088038011480340160092046022690338126900580248118088008d2065024e902480a69006802c0124088008a401a00920460220023681ac05b0406202dfa06d016ed02680b7101780b7101680476819405bd60bb05580baac14e08f0175f810007f03b017afc08003f81e80bd880a402310018008002200e00653019806c02a8033bc1ce0cfef07380bb9c1520a70177702c014c08e0177702c014c08604200bbb81600aa05300ba000ee07603a01a00b0,0xac70a980a760a550a330a1109ef09cd09b809a3098e096d094c092b08fc08db08c708b308930871084f082d080a07e707d107bb07a507900753071606d9069c065f062205d805b7056d0523050204b804970476042c03e203c103a0037f035e033e031e02fd02ce029f02620225020501bb017e015c013a010b00cf0086004a0000)))) else (if page < 19 then (if page < 17 then (0xaa812e01d80c005e0290077f83841920b40488213b81c20cf05a027c109c20cf05a024410804ee405b82ac14e0840177f83d81dc0e105f6ef066830414007c030016c0834e02f013c08c00ba603300b804d02500b4023fe0e407082f817607eee06082ec16008e04580bb241520a0048823a80110060020008203000c804401d8009001e00e006002000880380197f067017809e030010004401c00bff070833c14008e0305380ce04f025009c01d4f02f00c005e01f00b002f3c11e0840174f823c10802eee06082dc16008e04380bafc07f02b813c082037a401940b004d024811bf41c20de06c03367412e03d00f0076030017802fa81d20c9ef072033fbc1c802eee074030416e0b0054823c05ddc0c105d82b411c02e8003e41ec0e106482e3b815c09e01f00d003a9c05e027812403e0078c030017809802c00e004001f041740b40598106fc07f03b017809e04101bf502e815608a017e702400bc04f018008002e011003d380e405e02d015009e01b00b803a4411e084017688334193a20cf048d682ac11602e8800c002200e0060023b419a0ade10688337841a20c9e1068833f841a2091c405e029f90748327a41ce0c9e906482a7a41a3d60ad05580bbbc1d60cfef074f7833c05dde0d1a9053821c05df40da065fa06d035c081fc0fbe40d2067,0xf340edb0e920e490e000db70d7b0d150cd80c810c380be20ba60b350ac50a540a0b09c1096a093b090c08b6086c082207e607820760073e071c06b90670062605de0594053204f6049f046303f3038203530331030f02e00296027402520230020e01ec01cc01aa0188016601510122010000eb00c900b400850064004300210000) else (if page < 18 then (0x1d08d625a6032013c04001f00760828010a02f0087f83f41dc0de05f02de9c0ef070821409202ee8054829810a02eff070833c1820be0507083701ae0c1048f7039016e0b004f821005d888aa811007603a01820b505800c004001100740017c0b50580103b81600aa04f821005da701c20d10168036fc0fe03981065c04101d80bc05a00ea60440198055027812406001100700329c06b02f013c01c00bd6214e03d81dc0bc054027803bfc1fa0e406f02fbf81f00a804080a32f96a02200d101800a404001100774235885f829c0e404001fc0c805e02a013fa11ac4aa814e032015009e01f00774238185f81c808003f81e40da06402f7f83901c20c105b80ba000ff07703841a00c105f0283041740b60598106aa053029006c03401700b004d024803f58955029c06702f015009e00e9782780fe04f00f003b58955029c05e02a013c09200eff072038417c0b4059c001fe0eb06f035817df80cc04801b4021f80ce06601b409d97c1f80cc036eb10bf01fc0fa07902f0153a01c20dc06c03401920b4050024410e0108003b81a00cf06082b015009e04801fc082030017807b58955029c06b02f015009e00eee06f033c19208e0426803341880b0056828012208f042742381955025c0b405280c005e02d0075a808003841bc0d006681040420118003f817807a03b01980c005e00eaa817f067017809e0300100047e01900a8034e602b00fa06dce017807c01f2002f00f803ed4044009a030014808002200ea603300be05b02680b40237e05b01fc0fa07902f5a608800c0052020008803b58850410007f02a008003e00eaa814e033813c05e02b013803ad305002200c004000c004001100753c0f406c03581280554f03b01a00ce0460135a60880124060020008803a2004901800a40400110075540a704b80d604f01800bc01dac42fc11e04001fc0a802000f803b5885f810007f03b015009fac42fc09e04001fc0ec04f,0x162115bb157f153614ec14b01467142b13d5133b12fe12b51276124611fc117e113410ce109210560fe30f560ee30e630e1a0db60d7a0cfa0c940c4a0be40b9b0b510b150ad90aa70a4e09c4091208ac086307f3077307000690062a05fb05cc059d056e050804b10467040e03a8034202cf0285023b01e2018b012500b200590000) else (0x6f034019e0cd04200ba000fd07c82d01660b0056828010807c0207c83d81c20c105e82e01680a90530213941c20df068033819a0c9cbc0e10508247fc1c20d0060828005dc20b404f00bc03c00f80038419e0be05a02c014008402055404001fc0b603c01d80c005e01fd6217e070834019e0c105a021010007f02f01531104b82580d0066030415809c04c82440d804d010803aaa05381980c802f013c01d55029c0cc064017809e02faa814e070033819806002f013c01dd08c4414e06601900bc04f00f803b1104782200b404f00dc068030010004401d55023c11002f00c004001f008803b110440068030016808002200ed6212f04001fc0bc054027803aaa053825c05e02780c005e00eafe1600a003b81a00c0040017806002000fd540a783040bc041010007c02200ed625540a704780a804f010007f11847c18009e04802000fe05e027808001dac42fc0e106803341920c1050024010007f03b817808201f0086b10b081fc0a8041010007c01dfc0e00408107e01ea0e405a6082b41520310177f82fc16809f880124052020008803ad415502200b502480c00400110077f03f41f20e106802fc1680b002000bf1182000be054018807f2f95f82200e106880c004000ec10580214093c20c104280bfa11c5c25c0e503d81dc08202f0077f83841a20c104ffc838419e0c105a0213901a00cf04f8213841820bf05e0280080031017f6b31185f82000fc07c038417c0bd05c82d016608002f015005c01fdde17e066830414008003f81800b604100fc001dc0e506683241619a0b4058028012208e0425a82aa044013809801800b40400110075602a006202fc4617e070834019e0c104f823810007f02a4a00f204101800a404c008d625540a701780a804f026812c08e00ee106082c012208e0447282f016a0b0056823358955010007f03c815006e02000f803b5885f819a0c105002000fe07903b81800bc054020c0019407003001680a4048008ba05b013c08203a01800a404001f008803aaa044006002d014808002200eaa817f02f013c082020008eb12d405f823c09004001fc0a804100f803afc08003f81e80af820b605a02cc083ca0b805802b41520a6e405f02c015a0a9053029010802e,0x1977192e18a3182617d0179e1755170c169b1628158e14da1481142813b5134212b5124211dc11761110108310100faa0f1d0e4f0de90dba0d8b0d4f0d200cd60c630be60b9a0b340b050ad60a630a2709de09a2093f086407d7078d073706b7068805fb05a4052404db04920412036b0308027e021801bf013200f500b900700000))) else (if page < 20 then (0x7423819bb8aa814e032017809e00e003e9d067024010007f02a00bc05a02afe01800bc05a02a00867830413e09104200beaa05381fe0e106082d012208402f013c01d2f040019407803001680aaaa05382000e106f028012005e027804001d55025e100070824009e01f008003b5895fc2fc0e1067830410807f02f015008202100fe5f2aa05301c20d102a813c094047008f4231184001fa0f4072037018207f03d8192000fd070837c1a00cd06202834e853819c09e03f819c09200ed3a14e06702780fe04d007002f4e85381c20df025003aaa05200da06803381340920110068022aa047c0bc04f018008002200ee405a02cc1580a5019c4005a0200088038017fe0ce06082dc09c02e010006efc05d0007e830417c0b70580280108040c440e0067830414009d04882000c003801a80c2aa04b805e02d014803aaa04b807602f014803b841be0c104e826c123780ad053829011e0840176b103f81f40f205e02c015c070035a001e408203c01800a4041c5c1f00e60348127f01f00f505a6ee2aa05380bc04f024803a000fe05002100be02e00fff03e0102041c104080bb7783fc1820b405982c014008404081e40814e07f83941c00df06882040c005e00765f2bf03f01c20d104001e40600200075381a20c80240087fc1dc0e105a02cc14009f04244019009e04800c003c00e0060022820ce05d02781200300100032fc10007083401980a004e82000fe07702f015009803700fc001c20cd06082f41680b3058028013a0910426002d016009f048821005c010e1060827c10802eddc12f04001fc0bc04f0076ee32f053828011e056020009e041018008003e00ed006683241820ad0500244109dc0b0055023805d55025c03701800bc05a00ee406082dc16008e04200bb901bc0d0067821005d0005f02e816c0b002065e2aa04b81740b601800bc01dfe0fd070830417c0bb05a0213701a00cd0650320119fc0fc0408106fc10107003040c005e8083040fc060e505682a414c0888003f81ca0d006082dc1600a90500244108040e506402e016a0a904800bb3c1820b40488210058028,0x18171797172416db1692160515ae152114ae1407138712fa1296123011ca117e10fe1098104f10050fa20f8d0f1c0e820e360dea0da10d4b0cd80c810c420c130bba0b630b340b120a850a070987094a08e708760812075306bb0658061c05c3051c04b9047d042403ce0385033b02d50272022901fa01b00180014400ac00560000) else (if page < 21 then (0x74238b9978c4412e072833c18209f04200c005e00efe070034419e0c104ff702c015a0a9047021005dca0c105a82a414d978aa812e08003fc1c809f01800bc01d920c105a82a414c088d38554088030416a030010004401dda8d6369806b90085034480214063fe0ce06082d014009f02000be000c10500240108031017da80c405c011a0029c13c07902080f006002e010007bfc1dc0cf04200bbb81680b305802b411c0840177202c015a08e04200bbfc16e0b3058027c10802ee405d82ac14e08401770833816809e017803f589a702fc0c8058028012208404001fc0da06a03301780ac04101800bc03e00ee8465f2fd1744aa80c805a02c014009104202000fe07902f013c06002f0076b131105f819c0c104001fc0f205e02a0087b583040f207702b80ba5c067027812c08e030017f6b31183841ae0ce06082d412208e03f81e40a802fed60cf06082d40fe010bf03f41f20c105a82000fe05eb504800438416a0900086f02d01660a004f821005dfe0e1048013c082020008003ba11ac4aa80e504001fc0bc05402780dc01dfe0e106082a414208b02780b803f0007082a410807e02000bbb819c08403f813805c020008e9c2aa04401dc0c6058023811008401700a40400110076222aa03f81dc0b0054829c10802e01000473c13e08401769d070830016009f04302140fe05f017623060027810a07f008e222aa03f81cc0b0017004401588816009e017008402388806202e008e222aa03f81cc0b004580c005c020008801f58955023c08003f81780a8030010007c02355019c05e02780c004001f008801fb81c80cf06682e811c0840175fc10006c03400c29e08003601a00612d04001b00d00309482000d80680185f410006c03400c28208003601a00612f04001b00d00308882000d806801852410006c03400c29a08003601a00617904001b00d0030a7033019005e027803a000ee07403941a00ad01770833c16002e0085880b8058010,0x166315bc1573151d14e11461141813a5138d13751353133112ce1277124811ca118e112b10e2108c10430ffa0ef80e030d760d2a0cd30c2c0be00b7c0b5a0b2b0ad50a7209e50975091e08bb0807077a074b06cb067f061905cd059b050e0481040e03ab036e033102f402b7027a023d020001c301860149010c00c2006b002f0000) else (0xe0665e0a004001fe0e406f02f81740b6040010406002901065e07f83941c20c105a82b410802eed665e0a003fc1c80e1060810406002e0148083fc1c20c1056821008002ee106082b415002e01600a003f88caa80ff077037818205402780c004001f008803b8418208501700b3f81c20c104200b805801faa814e02f013c06002000f804401d88c1820bd05681fc0f7c20cf058021005dac410007f02f015009e02000f803a9c0e1068817809e00ea7838418205e02080c005c02c00f8047d81dc0e705802a410802ee106082000fe05e02000bb8419e0c1017007b8419c0c104280ba000fe05e02a010005c01fb0048013805c010d6208003f81c80bc05402780c005a02000f804401dde0e106082c014008404001fc0bc0410175540bf817806002000f804401dac41ca0c105c82dc10007f03d81dc0bc04f01756025806c00d6009104000bb2f039018009104200ba0005c00fc104000b801f8881c20b40500238058010c461400678300108080017008003d88818002e00f003ebf038418009f04200b801f88cafe17e067830011c080017007f0f7830413e08e0420102000c105982c013e08e04201033813c09004001fc040010,0xdb80cf70c840bea0b940b310a8a0a4e09f80985093908fd088a084007c2076c071606da069e0648060c056504db047503db03ad037e0332031002e10288021501d6017d010a010300ba00560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1382 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<1876 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000018000001040000000444000000000000100000000000000020001020100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<1877 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<1877 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<1877 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<1877 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<1877 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<1877 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<1877 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<1877 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<1877 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<1877 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<1877 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<1877 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<1877 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<1877 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<1877 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<1877 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<1877 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<1877 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<1877 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<1877 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<1877 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 38, refAt (1344+i.val)<1877 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1382) : refAt i<1877 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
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
  · by_cases he11_16 : i<1024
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
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
    · by_cases he16_19 : i<1216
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
      · by_cases he19_20 : i<1280
        · have h := seedPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<1877, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1382) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<1877, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1382
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26b855b809ae050a026b8133809ae0182026b814d8185203f707d300fdc058c03f701fb0135c05cc0331026781ee8099e052e06a080fdc0e1403f707d300fdc058c03f701b700fdc066403f704db00fdc05d403f7044300fdc068c070501b58412806d60e8e01b5855f806d6157a01b58562806d6010601b58011806d6006601b584a3806d60ebe01b583bd806d614f601b584eb806d60fa601b581c2806d608d201b58100806d610ea01b5855b806d6137601b5854c806d6152601b581cf806d609e201b58538806d6053601b58202806d607ee01b580a1806d604ce01b581e1806d604f201b58139806d6117a01b581e6806d60dae01b58507806d60f6a01b583ab806d60f6201b582ae806d607ba01b580fd806d602c601b580da809ae0ae2026b80cc809ae1206026b80a0809ae02ea026b83cc809ae0b8e046a8133c12cc0181014384128050e0596014381678050e06de014382b18050e07da0143845d8050e12760143807f8123a018300830060c00cc018309470060c2afc01830abd0060c2b14018309bb0060c2a4c01830ab105594020e0ebe0083855f8020e157a008383bd8020e00660083853d8020e158a008384eb8020e0fa6008381c28020e08d2008381008020e10ea008380ff8020e156e008384dd8020e1532008385498020e0b2e008385228020e045e008382bd8020e045a008381f68020e07020083851f8020e07e2008384ba8020e0bbe0083825a8020e010e0083814c8020e0e8e0083840a8020e104a008384118020e0b1a008385388020e0966008384238020e04560083827f8020e0452008381f18020e118a008381128020e07d6008380838020e01820083803c8020e07ee0083845f8020e091a008382458020e0192008381608020e09860083800c817ea00f30875003cc0e1400f3066d003cc237400f3064d003cc050408590033855f800ce157a00338562800ce0ef6003384eb800ce10ea003380ff800ce070a003383af800ce156e003384dd800ce153200338549800ce15860033803c800ce0fce003382cb800ce148a00338117800ce0af600338116800ce07da003381c0800ce07e2003384ba800ce053200338412800ce104600338259800ce045600338114800ce118a003383d7800ce143600338399800ce1176003383f5800ce11f6003382f5800ce044a003380198020e012a088c803cc2b0c00f30abf003cc2af400f30ac5003cc275c00f307d3003cc1dec00f30385003cc11a400f30875003cc1d7c00f30ab7003cc26ec00f30a93003cc1e4c00f30023003cc050c00f30975003cc1d1c00f30815003cc209400f30823003cc13fc00f300790041c0a64010705790041c0fc4010705870041c1614010703ed0041c2224010707af0041c0024010703e90041c00ec010700b90041c283c010703e30041c281c010707e90041c1634010706150041c13f40107029b0041c1d0c0107066d0041c2374010701770041c1934010701990041c10b4010701e10041c1f9409050079855f801e6157a00798561801e60286007984ba801e6104600798412801e6158a00798011801e60f26007980df801e60ef6007984eb801e610ea007981c2801e60ebe0079855b801e60fa6007984dd801e6153200798549801e6073e00798278801e614e20079814d801e6080a0079814e801e600f2008381eb8020e07860083813c8020e04e6008381f88020e079a0083836b8020e0f5e008380048020e0076008380458020e141e008385638020e117a008383f58020e0cda0083847d8020e0742008381428020e04ca008380198247200f30023003cc11a400f301cf003cc020c00f3026b003cc01e404cd01bf81c2806fe0fa601bf8323806fe06a6041e803cc13c400f30405003cc29c400f30023003cc01f400f303f7003cc237400f301bf003cc0d4c00f301f7003cc192c00f308ff003cc01e40b15026785388099e0046026783c98099e0bfe026784e38099e03c2026780308099e07ba026780cc8099e0372026780db8099e036a026780b68099e121e02678133809be04c6026f846081ba20107008b0041c030c010709430041c18cc140d00798041801e204d707930135c09ac04df026f01d6c0eb40cb30889032cc12cc0cb303cd032cc02e41575041f83bd8107e0ebe041f84228107e0efe041f833c8107e0f06041f818f8196200f30a71003cc008c00f30793003cc01e4083f007d020fc0fac083f0697020fc0fdc083f03e3020fc0fb4083f066d020fc23ec083f058d020fc0fcc083f03dd020fc2294083f08d9020fc1ba4083f00e701b44050e157e0143855e8050e158a014380118050e0f26014383bd8050e13ae0143843a8050e070a014383af8050e156e014380e78050e0fa6014384dd8050e1532014381c08050e032a0143827e8050e0b1a014381f18050e07d2014381f68050e07e20143814c8050e07ae014385388050e0d26014381a98050e0e9e014380a18107e0c96041f848b8107e124e041f83738107e083e09ad80e2826b60fae09ad83bf826b6135a0ac981ee82b260bce0ac981f782b26138e0ac9842882b2600fa03f68349c0fb40d2703f10349c0a640d270a710349c008c0d2707930349c275c0d2707d30349c1dec0d2703850349c11a40d2702010349c08140d2709bb0349c2a4c0d27086d0349c23440d2706ad0349c0fbc0d2703d30349c0fdc0d2700610349c01f40d2705ff0349c02340d2701030349c1a4c159304b30564c0b2c159302cf0244413f6157e04fd855e813f6158a04fd8011813f60f2604fd83af813f6156e04fd84dd813f6152604fd81b2813f6079a04fd83a0813f6011604fd827e82b2607ae0ac982bc82b2607e20ac9853882b2615920ac6827ec2afc09fb0abd027ec2b1409fb0023027ec1e4c09fb09bb027ec2a4c09fb0365027ec0f3409fb0741027ec02e409fb008b027ec007409fb04fd0565c0e14159702050565c1f4c159709d70565c2aec159709530565c1854159702990565c0a6c159703f10565c2b241597086d0565c23441595) (ReplayFast.packedGroup 3 0x4ff0041c2afc01070abd0041c1dec0107075f0041c00cc01070a7b0041c2054010708470041c1d1c01070ac50041c020c018300230060c251c018309d70060c21d4018301ff0060c1f4c018303850060c11a401830ab70060c26ec01830a990060c2a4c018301fb0060c09ac018300790060c06d4018302990060c15e4018303f10060c0304019b05830066c0334019f00cf0137c019404dd007983e9801e6070a00798234801e611ba00798325801e204df03f10137c161c04df05850137c0fb404df07570137c152c04df05630137c0f3404df06d70137c039c04df008b0137c283c04df04910137c17fc04df07e90137c1eec04df07cb0137c0c1c04df02c50137c10340cc9026b83af809ae157e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa7b0041c2b14010709bb0041c2a64010709d70041c020c018309750060c0e04018301950060c065c0183013f0060c260c018309cb04804020e0ebe0083855f8020e157a008383bd8020e00660083853d8020e158a008384dd8020e1532008383a38020e104a0083804180306070200c1809d80306032a00c1809f803060b8e04228041c20940107) (ReplayFast.packedGroup 0 0x41c1d7c01070abf0041c2af40107077b0041c00cc0107))))
def a0 : List (Nat × Nat) := [(25,0x3841820ad05400b805801f), (60,0x3fc1fa0ee07603a01c20cc062030417c0b005682a4140090), (65,0x3841900c105680b805801f), (161,0x1f80e106882000fa07a02a80c004000e), (223,0x3fc1c20c105d82b415002e), (253,0x7f83ec1f20f7070830417c0b005682a4140084), (307,0x1c0c1f0078)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39f00a6c0a6c029b023300a6c1014029b0a9d00a6c0574029b015f00a6c100c029b022100a6c08d4029b02fd00a6c1d4c143500bd83af802f613ae00bd83c1802f6085600bd80a682412005700bd0015c1e740057002b0111c18bc04470a1b0111c075c044702ef0111c10ac0447075d0339406d6137601b583af806d6153201b58501806d6045a01b58117806d60b2e01b581f6806d607e201b5814c806d6096601b58119806d6080a01b582bd806d6079e01b58019806d60fa601b58549806d6022201b5808d806d60f7e01b583e2806d611aa01b5848d806d60f3a01b58317806d6072601b5850e806d603ae01b580fc806d6074a01b583c1806d60dce01b583c48088202df022f00b7c165c02df03ed00b7c0fc402df029900b7c12cc02df023300b7c101402df057b00b7c05bc036b011100dac046c036b07bf00dac1f14036b08d500dac0b94036b062f00dac130c036b02a900dac026c06f1016f8117805be0b2e016f81f6805be07e2016f814c805be0966016f8104805be148a016f83cb805be03fe016f846f805be00ea016f8113805be02e2016f80b7806d6046e01b581c1806d60f4a01b5845c806d6143601b5811a806d603f2066a803ac12cc00eb08df003ac02f400eb00fb003ac03e400eb04c3003ac210400eb00df003ac01d4036b062f02f54065e0172019780868065e0f2a0197846f81e5a019f07d30067c26ec019f075f0067c2a64019f09d70067c116c019f04250067c2ab4019f00cf011c4020e0066008383e98020e1376008385498020e0ebe008384eb8020e0106019782798065e11da0197822d8065e084a019780668065e155a019780678065e07fe019785388065e0d420197814c8065e0536019781f88065e07da019782ed8065e0e06019783218065e0d2e0197800e8065e0b1606168067c1a6c019f09d70067c0e14019f077b0067c21d4019f04690067c0544019f016904ca403360fa600cd83af8033613ae00cd82128033608b600cd834d8033603ea00cd80668033e137e00cf83bd8033e10ea00cf82348033e02a200cf80b482652010700330041c1f4c010709bb0041c2a4c0107075f0041c275c010700230041c020c019f00cd0067c2adc019f09bf0067c1dec019f09750067c2094019f08230067c033c032f036f00cbc09ec032f027500cbc0f34032f07a300cbc0044032f06d700cbc02cc0f1d00cf84118033e104a00cf83e98033e03ea00cf82348033e004600cf80ec8033e019e019782598065e07ae019781e18065e04f2019781398065e11d2019781e68065e0f460197836b8065e0166019780258065e141e0197844d8065e0f6a019783d88065e09de019782f58065e0b8a019782698065e04da019782de8065e008604868067c2a1c019f07d30067c07d4019f04690067c0804019f08230067c2094019f08750067c008c019f02990067c15e4019f03f10067c23a4019f05850067c161c019f06150067c0fb4019f07910067c1e8c019f029b0067c012c019f008b0067c03fc019f0a0f0067c1ebc019f07b50067c1d5c019f07b10067c0ea4019f02670067c06e4019f01630067c1b3c019f01b70067c160c019f01990067c1d0c019f05c50067c0794019f048d0067c122c019f053f0067c17fc019f04870067c032c019f03070067c018c019f02c30067c010c0a5d00cd84eb80336042e00cd82ce80336155200cd81f68033611ea00cd81f8803360c5202988041c008c010709bb0041c2a4c0107075f0041c275c010700830066c085c019b03b30066c1674019b05210066c24e4019b0aa90066c0f34019b03ed0066c15a4019b02130066c23d4019b0a9f0066c0fc4019b020d0066c1474019b021d0066c0a64019b05670066c0f64019b07970066c038c04210083804180336004600cd801980336137600cd8549803360ebe00cd855b80336019a00cf84ba8033e104a00cf85598033e04f200cf81408033e078600cf82bc8033e002200cf81e68033e0f2200cf800e8033e0bea00cf830e8033e13b202648066c1d7c019b0ab70066c020c019b00230066c26ec019b0a930066c0334019f0abb0067c0f34019f036f0067c152c019f00c10067c0fc407d900cd83af80336156e00cd84dd80336050e00cd8550828da018302990060c0f5c01830a710060c2ad407fd008380118020e0066008384dd8020e1526008383af8020e01760083805c8020e12aa008382fa8020e0be2008383dc8020e0f22008381e68020e056a008381578020e0022008381b78020e0766008382a58020e06e2008381c98020e156e008381f68020e104a008381e18020e07e2008384ba8020e05320083855a8194a006709bb0019c1d7c00670a990019c2a4c00670abf0019c2adc00670abd0019c00cc0107025b0041c167c0107025d0041c088c010703ed0041c0fc4010702990041c12cc010700830060c25d401830ab30060c0304019b07e3055840306018200cd84dd80336152600cd80198033604ba00cd83af80336157e00cd855b8033604b600cd82cf8033607da00cd81f880336053200cd825980336157a00cd80418033612ea00cd855980336023600cd85388033613ae00cd83e9803360ef600cd81c28033608d200cd843a803360d3600cd822d80336084a00cd833e803360d7a092a8060c26ec01830a930060c00cc0183025d0060c1d7c01830abf0060c2adc0183025b0060c167c018303ed0060c0fc4018302990060c12cc01830abd0060c020c018309750060c2acc01830a990060c088c018309d70060c1bbc01830a6505584020e0066008381f28020e0b1a008384dd8020e0ebe0083854c8020e04460083812e8020e0b3e0083855f8020e156e0083812d8020e157a008383bd8020e070a008385498020e03a2008381c08020e14ca008381b28020e079a0ac08019c2afc00670abd0019c1dec006703850019c1f4c0067075f0019c2b14006700330041c29ec010700830060c208c018308170060c25d4018306c10060c1e04018301950060c065c0183013f0060c272c0a8d) (ReplayFast.packedGroup 3 0x430113400ae0106002b84dd800ae0ebe002b854c800ae1406002b8116800ae045e002b82cb800ae07da002b81f8800ae0532002b8259800ae019e002b81cf800ae0536002b8538800ae0466002b8202800ae0412002b82bd800ae148a002b8019800ae0fa6002b8549800ae13ae002b81ff800ae0182002b8550800ae0bbe002b825a800ae010e002b82c6800ae07c6002b81f5800ae036a002b83ca800ae0f2e002b8100800ae02de002b846f800ae00ea002b80cc800ae044e002b8015802f6017a014d83cd80536029a022381128088e147a0223842a8088e08060223807b8130a029b09bb00a6c1d7c029b0a9900a6c08bc029b0a9300a6c165c029b03ed00a6c0fc4029b029900a6c237c029b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5970015c08bc0057057b0015c280c0057022d0015c0fb4005703f10015c0a64005704b30015c00ac00eb0385003ac1dec00eb0875003ac25d400eb0469003ac27cc00eb0825003ac208c00eb0201003ac08ac00eb0229003ac1e8c00eb0733003ac286c00eb07b5003ac1d5c00eb05eb003ac08d400eb00a7003ac06dc00eb088f003ac171400eb) (ReplayFast.packedGroup 1 0x5700330015c1f4c005709bb0015c1d7c00570a990015c2a4c005709d70015c020c0057))))
def a1 : List (Nat × Nat) := [(21,0x1c20c105000c005c01f), (25,0xe106080b805801f), (96,0x69d07f033810005e02a008003e00e), (102,0x3841820a002f810005c01f), (103,0x3841820a002f010005c010), (203,0x358844410007f02f015009e00e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x627002fc13ac00bf0245002fc15ac00bf04d1002fc080c10e5002b80158017e1376005f83af8017e1532005f800a8017e1556005f85548017e134a005f810f8017e0f3e005f80ec8017e09f2005f81e68017e0afa005f83e98017e1526005f84eb8017e070a005f83bd8017e10ea005f80198017e00be00638031801ee0022007b8122801ee104a007b84ba801ee1156007b809d801ee027a09228031c13e400c703cd0031c1e4400c708290031c074400c705a10031c208c00c702430031c002400c700030031c08ec00c7080901e54017e0d36005f80ab82652005701d90015c005400570aab0015c2aa4005709a50015c13dc005703ed0015c0fc4005702470015c0924005707d30015c26ec00570a930015c1d7c005709d70015c010c005702530015c1dec005708750015c00ac00bf0033002fc1a6c00bf015704ca4010e0532004382658065a005700150015c2aac00570aa90015c2694005702410015c01ec005700b90015c012c005709bb0015c1d7c00570a990015c087c0057079f0015c0764005702010015c13dc005703ed0015c0fc4005702990015c1f4c005709d70015c1dec005708750015c00cc0057002b0021c0744008705a10021c2094008708230021c26cc008702450021c1e8c008700110021c283c008704870021c1ec4008707b50021c010c0bd5002b83bd800ae13ae002b843a800ae06be002b81c2800ae01fe002b8045800ae1376002b83af800ae1532002b800a800ae1556002b8554800ae134a002b810f800ae0f3e002b8124800ae0fa6002b82ff800ae14c6002b80158017e049e005f811d8017e0372005f80db8017e0cda005f83ec8017e047e005f84608017e04a2005f83738017e00c6005f802f801fe0ae2007f83d2801fe091a007f8245801fe048a007f80fb801fe0196007f83e5801fe081206628019c1e14006707830019c0c3c00670361032d400ae138e002b8030800ae049e002b80dc808fa002b07d3000ac26ec002b075f000ac2a64002b0a93000ac275c002b0033000ac0764002b002b000ac0744002b0075000ac1e7c002b0083000ac2adc002b0381000ac0774002b08ed000ac005400ff0299003fc15e400ff03f1003fc0fb400ff054b003fc190c00ff03cd003fc007400ff008b003fc02e400ff09a1003fc2aec00ff029b003fc07d400ff05c9003fc1dec00ff0875003fc11a400ff007f0066c0ea4019b00bd0066c14fc019b007b0066c17fc019b09c70066c0184019b02670066c06e40b0500bd843a802f6099a00bd823f802f6036e00bd83a1802f604ce00bd80408271a00ff09d7003fc1f4c00ff075f003fc020c00ff0ab7003fc26ec00ff0a93003fc00ac00ff01d1003fc2a6400ff0075003fc005400ff0299003fc0fc400ff03ed003fc152c00ff03cd003fc00cc00ff079f003fc15e400ff0381003fc077400ff0643003fc02e400ff0abb003fc172400ff077b003fc07d400ff0469003fc164400ff01d9003fc28ec00ff0573003fc202400ff0783003fc29e400ff0361003fc21b40cb5001583af8005601060015855b800560066001584dd800561532001580158005600ea001583cf8005603a20015854980056002a007f81b7801fe0502007f81e6801fe00fe00bd8486802f613b600bd812c802f6079200bd81bc802f6147600bd82e48288200ff0015003fc0dbc00ff03cd003fc1d7c00ff0083003fc2adc00ff0281003fc158c00ff02cf003fc0b2400ff0a71003fc1f4c00ff09d7003fc00ac00ff0381003fc23b400ff0033003fc26ec00ff0a99003fc01d400ff079f003fc074400ff0a93003fc039c00ff00b9003fc03fc00ff0abb003fc18ec00ff01f5003fc172400ff028d003fc1dec00ff0875003fc19b400ff08fb003fc07fc00ff03dd003fc0f4c00ff0065024a4005609e200158015800560106001581c08005603ba001583af80056156e001584dd8005615320015803a80056027a0015809d8005603a200158019800560fa6001585498005613ae0015805e80056070a001583bd8005610ea0015800a801fe079a007f81e1801fe0966007f800d801fe0f7e007f803f80336003a00cd82fa803360be200cd8173820ca00ff037b003fc163400ff079f003fc1f4c00ff07b9003fc1e4400ff01c3003fc004400ff000d003fc0e4c00ff0589003fc001c00ff0005003fc0f1400ff03d1003fc205c00ff0a75003fc0d7c0dcd001b83cf8006e0176001b805c8006e0be2001b84ed8006e0f72001b83c88006e106a001b81578006e001a0534800ac1d7c002b09d7000ac23b4002b079f000ac26ec002b0a93000ac0054003703d7000dc12cc00370955055d4005613ae001583bd8005608d2001583af8005611da001583cf8005613760015854c800561526001581f88005614e6001581f680056003a0015805c8005612a60015806680056002a001b81328006e13b2001b82848006e0be6001b816b80f62002b008b000ac0074002b01dd000ac1e7c002b01d9000ac006c002b05f3000ac0b5c002b0015003fc130c00ff0549003fc0b7400ff007f0067c00340ce9001b80ee8006e039e001b81718006e09de001b83488006e09a6001b81368006e0b7a001b800d8033e0bfe00cf803181522019b001d0066c02e4019b09530066c26ec019b0a930066c17d4019b061d0066c276404c900bd8538802f609e200bd83cf802f6137600bd8549802f60ebe00bd81ff802f60b9200bd8060802f6154600bd851b802f607e200bd81e1802f60e9200bd8407802f607da00bd81e6802f611de00bd800e8288a0107002b0041c0744010709bb0041c2a4c0107075f0041c275c010702170041c0c44010703150041c0ecc0107059d0041c1484010709390041c2aa4010703cd0041c0fb4010701f90041c15a4010702130041c2034010708210041c0fc40107020d0041c147c010704550041c0a64010705670041c086c010704c50041c0844010708750041c2454043900758522801d6041203808015c00cc0057002b003ac1e9c00eb079f003ac0334019d) (ReplayFast.packedGroup 3 0x5e7003fc10e400ff085101d840186002a00618555801861552006184d2801860e62006181c2801860fa6006184dd8018613ae00618468801860d5a0061811f8018604a200618030801fe00fa05fe803dc275c00f70a7b003dc04fc00f707fd003dc272c12010063827c8018e079a006382be8018e1282006383a08018e04860063840b808ea00bf0a87002fc080400bf0015002fc2aac00bf0aa9002fc269400bf04f7002fc0fb400bf03f1002fc0a6400bf0a71002fc0e7c00bf04f9002fc0f3400bf0247002fc26ec00bf075f002fc2a6400bf021f002fc092400bf07d3002fc2a4c00bf03ff002fc132c00bf0aad002fc1e5400bf011b002fc242c00bf0ab3002fc1f1400bf07bf002fc074400bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x23d003dc2b1400f7077b003dc275c00f70875003dc1cc400f70385003dc090400f709bb003dc1d7c00f70a99003dc087c00f7057d003dc1f4c00f70a93003dc209400f70827003dc1afc00f70975003dc22ac00f70781003dc13d400f70173003dc160400f70063003dc022c00f7007b003fc0f4400ff0061003fc0d5400ff07d7003fc249c00ff) (ReplayFast.packedGroup 0 0xf70015003dc2aac00f70aa9003dc017c00f709a5003dc00ac00f7))))
def a2 : List (Nat × Nat) := [(10,0x70830405c01f), (13,0xa7833812005e02a013c06802d010007c02200e), (21,0x3fc1f60e106082e805c02d), (25,0x7d83b81740b0056029810802e), (33,0x34e844419c08003f815009e00e), (47,0x1fc0fb070830417402e), (48,0x2800ff072038418204101d80b8052020), (49,0x11007482d413c030010007802200e), (58,0xe10608284120010), (61,0x1f60e1066830417402e), (94,0x7030a003fc1f60ee07082f817604101800b4052020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61800a8018615560061855480186134a0061827b8018607da006181f880186048e006184dd801860ebe0061854c80186043e00618124801861526006184eb801860996006180218018600c6006181c080186154200608031c1f8c00c704f90031c0f3400c7057d0031c0cd400c703310031c154c00c707410031c1ee400c70063003cc248c00f3023b003cc070c00f30669011e40186043e006183f180186104a006183e9801860d7e0061803c8018604a2006180308020e0f2a008380798020e00fe008382b581b8200c302490030c13e400c303cd0030c13dc00c303ed0030c0fc400c302990030c01ec00c3021f0030c046c00c3090b0030c22cc00c304b70030c17ac00c305810030c201c00c303e30030c018407d5007f8124801fe09f2007f81e6801fe09ee007f81f6801fe07e2007f814c801fe00f6007f8078801fe0bd6007f8403801fe00fe0083808d8020e143a008384628020e0eaa008381218020e0342024e803fc092400ff04f9003fc0f3400ff04f7003fc0fb400ff03f1003fc0a6400ff007b003fc03c400ff05eb003fc201c00ff0797003fc22e400ff08df003fc093c00ff0a1b003fc068400ff07b10121401ee1192007b808d801ee0f2a007b83cb801ee01e6007b806f8130a00f30825003cc069400f30775003cc27a400f30445003cc1e0400f30431003cc0d6400f301bb04a44018609ee006181f68018607e20061803c8018613c60061808d801860f2a006180798018600c2007b82b58135a00f30a87003cc009400f307d3003cc177c00f307e3003cc07ac00f304f7003cc0fb400f303f1003cc0a6400f304f9003cc0f3400f30249003cc093400f301e9003cc018400f30795003cc017c00f3011f003cc046c00f30a1d003cc0b7c00f30667003cc122c00f308c9003cc22cc00f302ef029840186010e006184128018609ee006181f68018607e20061814c801860afa00618124801860fa60061807a8018601e600618120801860ad6006182618018609ba006183708018603e2006184e480186049e006180d0801860346006184c7801860aa6006181a1801860332006182b08018602be0904802fc1e5400bf011f0246400ae150e002b800a800ae1556002b8554800ae134a002b827b800ae07da002b81f8800ae0532002b8538800ae073e002b827c800ae079a002b8123800ae1376002b83af800ae1532002b810f800ae0afa002b8124800ae0fa6002b8549800ae13ae002b8100800ae0056005f81ff8017e0996005f85568017e0f2a005f808f8017e0236005f84858017e1566005f83df8017e0f8a005f84648017e1166005f80e88017e0bbe005f825b8017e004e005f80128017e1236005f82f58017e09d6005f82c08017e0ab6005f81228017e0ad6005f81f18017e10e6005f816f8017e07d6005f840380dca0057002b002fc005400bf0aab002fc2aa400bf09a5002fc13dc00bf03ed002fc0fc400bf0299002fc0e7c00bf029b002fc13e400bf03cd002fc26ec00bf075f002fc2a6400bf021f002fc15f400bf07d3002fc2a4c00bf09d7002fc0e1400bf0731002fc1dec00bf0647002fc0d4c00bf005f0030c209400c306bf0030c1b9c00c309750030c23b400c307fd0030c074400c301bf0030c08ec00c307410030c08f400c3008b005e4017e002a005f85558017e1552005f84d28017e0ef6005f84eb8017e10ea005f80158017e099a005f80db8017e049e005f823f8017e04a2005f82b58017e0c8e005f81c28017e040a005f81008017e09ee005f81f68017e048e005f84dd8017e0ebe005f854c8017e043e005f83e98017e048a005f845d8017e014a005f80648017e00be0061851c8018600c20079811e801e60efe007983a781cd200c3086f0030c020400c3010502464017e13ae005f83bd8017e08fe005f800a8017e1556005f85548017e134a005f827b8017e07da005f845d8017e048a005f83988017e1376005f83af8017e1532005f810f8017e037e005f811d8017e047a005f83a98017e1416086e8015c0804005700150015c2aac00570aa90015c2694005704f70015c0fb4005703f10015c0a640057039f0015c0a6c0057029d0015c13e4005703cd0015c0934005704050015c091c005709bb0015c1d7c00570a990015c087c005707d30015c2a4c005709d70015c09040057005f0015c0e14005707310015c1dec005708750015c00ac00c3023d0030c2b1400c3007b0030c091400c30061003cc168400f30747003cc205400f30823003cc090c00f304ff003cc01e400ff023b003fc002400ff07af003fc01fc0107066d0041c23740107024f0041c192c010700690041c19340107042d0041c1f94010704830041c02840107003b0041c285c010709af0041c1fac010709e101d0401fe0486007f83d7801fe043e007f8004801fe048a007f827c801fe079a007f827b801fe07da007f8128801fe1176007f803e801fe141e007f850d801fe142a007f850b801fe0f72007f84d7801fe091a007f8043801fe0016007f8058801fe0936007f81bc801fe054607c0803cc01ec00f307d3003cc017c00f3077b003cc275c00f30875003cc005400f30aab003cc2aa400f309a5003cc090400f3002b003cc08f400f30061003cc168400f30823003cc13fc00f30243003cc205400f30747003cc2b1400f30731003cc13dc00f303ed003cc0fc400f30299003cc091c00f30249003cc26ec00f3075f003cc2a6400f30a93003cc29ec00f301fb003cc01e400ff0847003fc093c00ff0251003fc22ec00ff023f003fc1d5c00ff007d003fc286c00ff0a15003fc282400ff0ab3003fc1a2400ff04bb026140186002a00618555801861552006184d280186048a00618562801861376006183af801861532006184eb8018603a2006181c080186032a006183258018614ba00618030801fe0476007f809f801fe139609008030c005400c30aab0030c2aa400c309a50030c1cc400c309bb0030c1d7c00c30a990030c087c00c3057d0030c2a4c00c3089d0030c022c00c1) (ReplayFast.packedGroup 4 0x41c1d7c010707d30041c005401070aab0041c2aa4010709a50041c13dc010703ed0041c0fc4010702990041c29c40107002b0041c01e4010703ff0041c26ec01070a930041c2a640107021f0041c0924010704cb0041c2ab4010702470041c010c010700630041c0e04010707950041c1e5c010700b10041c0184010707e30041c0914010700a50041c020c0143024d0050c1014014309d70050c17ac014300f90050c03dc014300a1005ec0904017b056b005ec130c017b0751005ec05c4017b04dd005ec1b84017b0a4f005ec27ac017b0199005ec06f4049d00b1827b802c607da00b181f8802c6053200b18124802c601be00b18070802c601b200b18261802c6047e00b18127802c601f600b180af802c60b8602408052c13dc014b03ed0052c0fc4014b02990052c13e4014b03cd0052c0924014b07d30052c1d1c014b08150052c208c014b0ab30052c090c014b011b0052c1ccc014b07950052c1e5c014b01ff0052c01ec014b02510052c0284014b05eb0052c037c014b00e10052c0364014b03d90052c08fc014b024f0052c06740ad900a183e98028601f200a1807b80286048200a182b58028602e20540803dc01ec014300f102f54020e07020083827b8020e07da008381f88020e0532008381248020e0fa6008383608020e095e008382588020e140e008381288020e049e0083808d822e200f309d7003cc0e1400f3077b0234401860056))
def a3 : List (Nat × Nat) := [(21,0x7d838418202e), (47,0x4001fc0fa07a03601780b803c), (48,0x1c20cd06081fc08202e), (49,0x88030416a09e020807802200e), (60,0x10007f83e81c202e), (61,0x1ac4aa808003f81f40f606402f015009e00e), (63,0x70836413c08003f81f40f605e02780c003c00e), (65,0x2fc0fd07083040c802e), (82,0xfa070834418209e04001fc0bc04f02680c003c00e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b82c5800ee0e2e003b810c800ee0d3e003b84eb800ee0ef6003b81ca800ee14b6003b852f800ee133a003b83c3800ee0992003b8134800ee04be003b8103800ee0c86003b80458183a00570a870015c0a0c005703db0015c0e7c005702990015c0fc4005703ed0015c152c005703cd0015c1c84005709df030c4006e150e001b800a8006e0776001b83f18006e07b6001b81cf8006e0532001b81f88006e07da001b83918006e0b46001b834b8006e0b16001b82a58006e079a001b838b8006e0432001b80e38006e10b2001b842d8006e09ee001b81418006e0e42001b84ef81862002b0a87000ac1d7c002b09bb000ac2a4c002b0a99000ac0054003703db000dc086400370231000dc0e7c00370299000dc0fc4003703ed000dc152c00370a27000dc0f340037002b000dc0a540037077b000dc298400370283000dc006c00770859001dc13dc00770a29001dc1c84007709df001dc2aec007700b904af4006e150e001b800a8006e0432001b80158006e052a001b83bd8006e14c2001b81418006e1312001b81ed8006e073e001b814c8006e07e2001b81f68006e0a96001b81e68006e1376001b83af8006e1532001b81188006e144e001b81448006e1526001b84eb8006e133a001b83c38006e0076001b834d8006e11da001b83818006e14be001b85418006e0992001b82d48006e04be001b827b8006e03ea001b800d82aea00770a87001dc005400770219001dc00ac00770295001dc1dec00770a61001dc0a0c007703db001dc0e7c00770299001dc0fc4007703ed001dc152c007703cd001dc26ec0077075f001dc2a6400770231001dc289c00770a93001dc1bac007704f7001dc28a400770721001dc25541575002b8543800ae002a002b81ed800ae073e002b814c800ae07e2002b81f6800ae0a96002b81e6800ae1376002b83af800ae1532002b8118800ae144e002b810c800ae0512002b8549800ae040a002b8015800ee09ee003b8514800ee0b9e003b8553800ee12aa003b855d800ee0506003b8406800ee10b6003b84ce800ee03ae003b801d801860ae6006181e58018610d60061841580186144a0061812f8018606a60061850f81b7200770a87001dc0054007703db001dc0e7c00770299001dc0fc4007703ed001dc26ec00770a93001dc00ac007704f7001dc0814007705cf001dc1d7c00770a99001dc08c40077054b001dc0f3400770a27001dc28a400770289001dc2a9c00770955001dc2aec00770283001dc203400770219001dc216c00770787001dc28cc007703a9001dc074c00770a9f001dc262c00770857001dc0c8c0077031b001dc09a400770a35001dc1b940077003b0030c09dc00c307af0341400ae150e002b8102800ae002a002b81ed800ae073e002b814c800ae07e2002b81f6800ae0a96002b81e6800ae1376002b83af800ae1532002b8118800ae144e002b8304800ae053a002b8147800ae080a002b810c800ae1526002b842c800ae1462002b8312800ae0506002b80158018602220061808d80186114e006184b2801860f7e006183e2801861382006182d4801860c3e0061813b801860e060061841780186010a00618030802660526009983bc802660eea00998041802661456009981548026601560099830d802660132009b838f8026e0742009b83178026e14ba025e8041c1e2c0107081903c040186150e0061800a80186040a0061810c80186146200618312801860506006184dd801860ebe0061854c801860462006181ed80186073e0061814c8018607e2006181f680186144e006182a580186079a0061801580186114e006182d4801860e06006180428018615260061808d801860f8a006183df8018602220061842c80186051e00618202801860c12006180308020e0c36008380798020e01560083816f8020e00be008381bc8020e100e09fe8030c2a1c00c300150030c0f6c00c3039f0030c0a6400c303f10030c0fb400c3054b0030c0f3400c3061f0030c26ec00c3075f0030c2a6400c302310030c289c00c306090030c0a7400c3028f0030c101400c302190030c026400c3009b0030c1c7c00c303a10030c0de400c308070030c297400c302a50030c0aa400c30487012f400ae150e002b800a800ae040a002b810c800ae1462002b8312800ae10b2002b8304800ae053a002b8147800ae080a002b81ed800ae1376002b83af800ae0f2a002b83cb800ae0056006181498018601e600618078801860c360061806f8018601c6006181d080186133202688015c2a1c005709bb0015c0054005702050015c086400570a310015c1894005707950015c0804005707970015c262c005708590015c0a3c005706090015c1a840057029d0015c1014005703db0015c1d7c0057002b0030c186c00c300f70030c03ec00c302710030c05c400c307390030c212400c308eb0030c29640f0d002b8543800ae03fe002b800a800ae051e002b8304800ae0d42002b810c800ae0ebe002b8071800ae149e002b8134800ae0522002b80af800ae1332002b80d9800ae0fae043c800ac26ec002b075f000ac2a64002b0a93000ac1f4c002b00150015c2aac00570aa90015c2694005702490015c13dc005704f90015c087c005702470015c0fb4005703cd0015c0fc4005702990015c29c40057002b0030c01e400c303ff0030c132c00c30aad0030c010c00c300610041c1f8c010700630041c0914010703810041c0294010700a10041c046c010707950041c020c016302510058c01fc016300f30058c15ac0dc100a183df802860c4e07c48041c005401070aab0041c2aa4010709a50041c13dc010703ed0041c0fc4010702990041c29c4010707d30041c00ac010700790041c0ffc010709bb0041c0924010704cb0041c2ab4010700610041c09140107075f0041c2a640107021f0041c1f8c010702470041c2a4c010707950041c1e5c010701ff0041c237c010700830050c1ccc014307bb0050c090c01430a1b0050c1d54014303a50050c093c0143023b0050c058c1085) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b004cc0a540133094b004cc006c01330849004cc1e2c013301f7004cc28ac01330061004cc189401330863004cc238401330871004cc1e5c013302f7038f401860776006183f18018607da00618391801860b460061834b801860b160061838b801860172006180618224200370a87000dc0054003703bb000dc252c0037001b0030c1f8c00c303db0030c0e7c00c302990030c0fc400c303ed0030c152c00c303cd0030c1c8c00c305a30030c1c5c00c302190030c1a7c00c30a5f0030c1e1c00c3025f0030c28cc00c306430030c0ea400c3008b0364400ee150e003b800d800ee002a003b81dd800ee0fc6003b81ed800ee073e003b814c800ee07e2003b81f6800ee0e46003b82d1800ee0d2e) (ReplayFast.packedGroup 2 0x6e150e001b810c8006e0076001b84068006e14c2001a801dc2a1c00770015001dc0eec007707e3001dc0f6c0077039f001dc0a64007703f1001dc0fb400770723001dc168c00770697001dc162c0077054b001dc0f3400770717001dc0a0c0077002b001dc092c0077))))
def a4 : List (Nat × Nat) := [(10,0x18202e), (13,0xe005800b802200e), (21,0x2d3038019c030010007c02200e), (48,0xcbc14f060020002200e), (65,0x4001d80e7068032416002e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4230007c0f4c001f08130007c0504001f08770007c2124001f05710007c1124001f035d05574001e002a000781dd8001e0fc6000781f68001e07e20007804c8001e00360007855b8001e07ae0007814c8001e073e0007814d8001e04ce000783208001e14e20007836f8001e00560007834f8001e13ae000780038003e03ea000f804d8003e0b7e000f81ff8003e0efa000f83bd8003e10ea000f803c8003e0d7a000f81008003e0e86000f800780296136a00a580a180296096604f88007c0fb4001f03f10007c0a64001f039f0007c0a6c001f02670007c0264001f001b0007c2adc001f03d70007c001c001f00a500194001e002a000781dd8001e0fc6000780158001e0f22000783dc8001e07da000781f88001e0532000781cf8001e0132000783208001e0d3e0007834e8001e0e56000783df8001e0f8a000783948001e001e000781528001e0542000781b78001e039a0007829e8001e0a6a000784338001e056600078003802c6056200b18075802c606ea04928019c006c00670ab70019c0fb4006703f10019c0a6400670a710019c0054006706df0019c1a7c006709d70019c07d40067009b0019c16fc006703ff0019c1df40067077b0019c21d4006700790019c230c006705a10019c0d4c006700ab0019c0e0c006703b50019c179c0067019b0019c1334006704130019c055c006500ab800a802ae0dbe00ab800d802ae13ae00ab834f802ae118600ab81a9802ae0efa00ab83bd802ae10ea00ab803c802ae0b4200ab835e802ae005600ab81dd802ae0fc600ab83dc802ae0d3a00ab8395802ae07d600ab81f6802ae065a00ab8365802ae067600ab81ea802ae087200ab8445802ae001200ab826d802ae09aa00ab82c5802ae0dce00ab83fe80f9a014b00150052c0eec014b07e30052c00ac014b07910052c0714014b03ed0052c0fc4014b00990052c006c014b0ab70052c0f5c014b02990052c29c4014b06df0052c1a7c014b09d70052c02940157032d0055c003c015701f50055c026c015705bf0055c0ffc0157077d0055c1dec015708750055c01e4015708c30055c1af4015705a10055c0d5401570a050055c1d3c0157033b0055c0d6c015704390055c108c0157046b0055c051c0761000f800a8003e0776000f83f18003e0056000f83c88003e0f72000f81f68003e07e2000f814c8003e073e000f804c8003e0c82000f836f8003e0d3e000f834e8003e0e56000f81f58003e07c6000f82c68003e14e2000f800d8003e0f7e000f83e28003e0e52000f81528003e0542000f81ef8003e07fa000f829c8003e0572000f815a8003e001e00ab8300802ae082a00ab8046802ae022e00ab83ca802ae0bea00ab81ff802ae0b0200ab83bd802ae0cae09b08052c0054014b03bb0052c1f8c014b002b0052c1e44014b07b90052c0fb4014b03f10052c0f5c014b02990052c0e7c014b029b0052c099c014b00990052c1904014b06df0052c1a7c014b069d0052c1cac014b03eb0052c0f8c014b058d0052c0e0c014b00a10052c1efc014b07c50052c1ca4014b02a50052c0a84014b03f90052c14f4014b08670052c0acc014b00070052c0ac4014b00eb0052c0dd4092500a181f68028607e200a1814c8028614e200a1800a802860dbe00a1800d802860d3e00a184eb8028603ea00a1804d802860b7e00a181ff802860efa00a183bd8028610ea00a1803c80286118600a181da802860b4200a181aa802860bce00a18426828120137001b004dc00540137069f004dc0df414810099800a802660dbe0099834f802660d3a009983958026607d6009981f1802660b1a009981f68026607e20099814c8026614e200998015802660036009981dd80266042e0099819980266065e00998186802660766009981048026614d6009982a980266079a0099801d802660e5e009980698026601160099806180266022e0099849d80266124600998107802660fea0099804c8026e0436009b804d802860a4600a1829280286043a00a181ec80286145a00a1806d80286145e0796804dc0c440137032f004dc0c4c0137001b004dc0054013701f9004dc15a40137020d004dc23dc013707ff004dc107406cd009983fa802660766009981e68026600560099800d802660a3e009983ea802660426009985368026611f20099836b8026603f20099810a80266104e0780801dc006c00770015001dc0eec00770765001dc1d6400770a6d001dc147c07b9002b800d800ae002a002b834f800ae0776002b854a800ae040e002b83b4800ae0ece002b83ac800ae0056003b81f6800ee07e2003b814c800ee073e003b8538800ee0c82003b81ff800ee07ee003b81ee800ee0a2e003b82e6800ee0a3206b08015c2a540057001b0015c00540057059d0015c152c00570a8d0015c1904005703cd0015c2a2c005705d70015c0dfc0057039f0015c1744005707f705014006e150e001b800a8006e07b6001b81cf8006e0532001b81f88006e07da001b800d800ae0fee002b8015800ee0b960a8c8015c2a1c0057001b0015c1fdc005702310015c0f6c0057039f0015c0a64005703f10015c0fb4005707710015c0ea4005707f50015c097c005707ed0015c076c005700150015c1c8c005705a30015c1a5c0057058b0015c1c5c005702190015c0eec005709d70015c190c0057008b0015c1b240057094b0015c1d9c005707590015c2984005702930015c0a440057002b001dc19b40077039501254006e150e001b81ed8006e073e001b814c8006e07e2001b81f68006e002a001b83918006e0b46001b834b8006e0b16001b838b8006e0432001b81dd8006e13ae001b800d800ee0462003b84d3800ee1532003b854b800ee09ee003b8103800ee1296003b83b3800ee0eb2003b83bd800ee14c2003b8149800ee0522003b82e8800ee0506003b8390800ee0ea2003b8336800ee0fae003b830c800ee0f02003b805d826da00370a87000dc0f6c0037039f000dc0a64003703f1000dc0fb400370015000dc07240037001b001dc172c1519) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x781f58001e13ae000780038003e0116000f80868003e0c7a000f83008003e0c06000f80f08003e00d2000f80328003e07a6000f80a58003e07de000f83098003e00de000f82c58003e07c2000f81f38003e0ffe000f84818003e0c92000f84248003e11e2000f81ff8003e0b7e07948003c0054000f03bb0003c1f8c000f03ed0003c0fc4000f02990003c0e7c000f029b0003c099c000f00990003c1904000f06df0003c1a7c000f069d0003c1cac000f03eb0003c00ac000f07b90003c1e44000f01c30003c0714000f00070007c030c001f0a1b0007c2244001f063d0007c1804001f06030007c07f4001f058b0007c0794001f01e10007c01a4001f00650007c0f84001f03e70007c114c001f) (ReplayFast.packedGroup 2 0x1f001b0007c0054001f069f0007c0744001f064f0007c0e3414810007800a8001e0776000783f18001e01320007800d8001e156e000781f68001e07e20007814c8001e073e0007814d8001e04ce000783208001e14e20007836f8001e0d3e0007834e8001e0e56))))
def a5 : List (Nat × Nat) := [(3,0x31183e016009003400b8040011), (7,0xb4048021005c021), (13,0x1c002e), (21,0x5c00f), (25,0x188c2200f806802c015808402f80b8040011), (29,0x3b5821410202e), (76,0x311824010a02e), (77,0xde05a027c10802e), (80,0x62307c034019c0ad04e82100be02e), (85,0x188c2200ff06f034019c0b004c80b8040011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69d0000c1cac000303eb0000c0f8c0003058d0000c0fb4000303f10000c0a6400030a710000c0e7c0003002b0000c006c000303bb0000c0264000306410000c003c000300010003c001c001b07e30006c0044001b03ff0006c00cc001b080d0006c0e3c001b08210006c216c001b0ab70006c003400d7097f0035c11c400d707f50035c1dc400d703cd0035c0fcc00d701e90035c001400d700b30035c007400d7008b0035c043400d70a8f0035c242400d702cb0035c21bc04b90033800a800ce0dbe0033804c800ce00d2003381f6800ce07e20033814c800ce14e200338000800ce0022003381ff800ce077600338003800ce0fc600338007800ce073e00338320800ce0d3e0033834e800ce0e56003381f5800ce07c600338015800ce07ae00338019801ae0b02006b82df801ae0492006b827c801ae0086006b8394801ae018608908034c006c00d3038d004d400ce07da003381f8800ce07ae0033814c800ce14e20033800a800ce0dbe00338000800ce0022003381ff800ce077600338003800ce0fc60033804c800ce001e003381cf800ce0c8200338015800ce039e003382c8800ce0182003384a8800ce06de003381e6800ce15760033805c8257a0023001b0008c1f54002300150008c1a7c002309d70008c0e140023077b026340036002a000d836f800360132000d80378003609f2000d81dd80036000e000d83f180036001e000d81f68003607e2000d814c80036073e000d8320800360d3e000d834e800360e56000d81f58003607c6000d82c6800360056000d800d80036071e000d84108003610b6000d855b8003612fe000d8544800360ee2000d81f980036021a000d844e81bfa000f00150003c1b7c000f00990003c003c000f03ed0003c0fc4000f02990003c0e7c000f06410003c29c4000f002b0003c0eec000f03cf0003c08bc000f006f0003c13e4000f00070006c076c001b07ed0006c1fc4001b000d0008c2984002303ff0008c18a4002308950008c253412ad000d814c8003614e2000d8015800360036000d800a800360776000d81eb800361502000d851f80ffa000f002b0003c006c000f00150003c0eec000f0ab70003c2a94000f0a810003c28fc07fd0001800a800060dbe0001804c80006001e000181f68000607e20001814c80006073e00018320800060536000185388000600560001800d80006077600018133800060002000783a98001e000e000d81e7800360442000d8037800360ee2000d855b80036154a000d854080036147e03fe8003c006c000f03ed0003c0fc4000f02990003c0e7c000f029b0003c099c000f00010003c1d5c000f03d50003c208c000f07530003c07e4000f07e10003c0054000f06df0003c0264000f000f0003c1904000f069f0003c1a74000f072b0003c0fac000f03e30003c1634000f002b0003c0eec000f09d70003c001c001b036f0006c0f7c001b06ff0006c01bc001b04f90006c162c001b07710006c2adc001b03d70006c12cc001b00c10006c0e14001b077d0006c1dec001b08750006c01e4001b08c30006c129c001b06bd0006c2814001b09270006c1b2c001b07430006c0f84001b03f30006c0fe4001b00810006c0044001b006b04324001e0036000781f68001e07e20007814c8001e073e0007814d8001e04ce000780008001e0eae000781ea8001e1046000784008001e0ea6000783aa8001e0fc20007800a8001e0dbe0007804c8001e001e000783208001e14e20007834f8001e0d3a000783958001e07d6000781858001e080a000781dd8001e079a0007800380036001a0033831e800ce0c0200338301800ce03c200338032800ce07a6003380a5800ce07de00338309800ce00fa003382c5800ce07ee003381f0800ce07ce003383bb800ce0ee6003383ff800ce01060033848181002001b03ed0006c0fc4001b00990006c006c001b03cd0006c001c001b0ab70006c0f5c001b02990006c0e7c001b029b0006c099c001b00010006c1d5c001b03d50006c208c001b07e10006c0054001b06df0006c003c001b0a710006c022c001b00c30006c1ca4001b01f50006c00cc001b009b0006c0284001b05bf0006c0e0c001b00ab01ff4001e07da000781f88001e0532000781cf8001e0536000781338001e0002000783a98001e0fc20007800a8001e0dbe0007804c8001e001e000783208001e0d3e0007834e8001e0e56000781f58001e0fea000783b88001e04aa000780028001e0116063c8000c0fb4000303f10000c0a640003039f0000c0a6c000302670000c0054000306df0000c02640003000f0000c19040003069f0000c1a740003072b0000c0fac000303bb0000c001c000301db0000c1fd4000307710000c0294000300010006c0f34001b00050006c022c001b063d0006c180c001b0069012a400160056000580028003607c2000d812a800360b1608968002c00ac000b00150002c0eec000b06390002c2434000b03e702c540006002a0001836f800060132000180078000607da000181f8800060532000181cf800060c820001834f800060d3a000183958000607d600018015800060776000181b78000607be0001837f800060b16000180348000607c200018301800060116000183dc800060f22000184ed80006000a0001800080036001a05348052c1fb4014b01db0052c0054014b06df0052c0264014b000f0052c0fb4014b03f10052c0a64014b039f0052c1904014b0a710052c00ac014b069d0052c0c2c014b04050052c0f3c014b022f0052c15ec014b0a010052c18f4014b008d0052c030c014b01170052c284c014b079d0052c01bc014b021f0052c2354014b08850052c0f5c014b0a6101ff401be0036006f800a801be0d3e006f81c6801be072e0a408003c0054000f06df0003c0264000f000f0003c0fb4000f03f10003c0a64000f039f0003c1904000f0a710003c00ac000f001b0003c1a7c000f03bb0003c2adc000f03d70003c001c00df03cf0037c28fc00df03ff0037c2a0400df038d0037c0e5c1481) (ReplayFast.packedGroup 3 0xd81f8800360e46000d8034800360b46000d834b800360afe000d82c5800360e2e000d81dd80036000e000d82cb800360fc6000d82a580036079a000d8015800360c2a000d84ef81862000f00010003c1674000f002b0003c006c000f00150003c1a74000f030b0003c1014000f01c90003c1fdc000f0a990003c16ec000f08310003c280c000f06410003c13dc000f039f0003c0a64000f05790003c0fc4000f06150003c1c5c000f05a30003c1c8c000f09770003c2a5c000f06970003c2494000f01f70003c162c000f09630003c02ec0c310001800a8000607da000181f8800060532000181cf8000614e2000180008001e0fee0007854c8001e007606408000c0054000306df0000c1a7c0003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6410019c0e7c006702990019c0fc4006707230019c0034006705790019c20340067038f0019c208400670a610019c216c00670ab70019c25fc006708b10019c265c006709bd0019c26340067074d0019c1fbc006707f50019c1dc4006704ff0019c06cc0067059f0019c0ea4006706a30216400360002000d82ce80036002a000d81cf800360532) (ReplayFast.packedGroup 0 0x19c00040067059d0019c006c006700150019c0eec0067))))
def a6 : List (Nat × Nat) := [(0,0xc4602e), (2,0x5fa2aa04401580a801800b8040011), (3,0x12202e), (6,0x1bb809e02e), (8,0x7f83e416802e), (25,0x10202e), (52,0x5a027c10802e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x780028001e06de000781e68001e042e0007838b8001e07e20007814c8001e073e000781ed8001e0536000781dd8001e0ff60007838c8001e0172000780268001e03a2000781cd8001e12b2000784438001e0f8e000783e48001e03ea000784498001e0bd60007800380046001e00118133800460eaa0011850780046100e00118146800460eee04ae8007c1f540961000780008001e150e0007838b8001e07e20007814c8001e073e000781ed8001e0776000783fd8001e0172000784128001e1046000784d98001e07e6000783d88001e0f760a0e8002c2a1c000b00010002c1c64000b008b0002c0eec000b07fb0002c1c4c000b03eb0002c0f8c000b058d0002c1c5c000b03f10002c0a64000b039f0002c0f6c000b0a710002c0744000b00070002c1f54000b000d0002c0f5c000b00050007c193c001f0a570007c207c001f00430007c0ffc001f03850007c12c4001f03330007c0cbc001f0387010540036150e000d838b8003607e2000d814c80036073e000d81ed800360faa000d838c8003603a2000d81c7800361042000d828d812c2000f00010003c2a1c000f07170003c0fc4000f02990003c0e7c000f029b0003c0a74000f03db0003c0eec000f07fb0003c1c64000f01d10003c099c000f00070006c0e3c001b08210006c146c001b05d30006c193c001b087b0006c1f34001b078d0006c12bc001b05e90006c129c001b08bb0006c0f54001b09c505074001e150e000780008001e0e2e000781f88001e0532000781cf8001e07b6000785388001e0776000783fd8001e0e32000780688001e03a2000781eb8001e000a000783278001e14ae0007840f8001e0de2000780218001e141e000781ff8001e070a000783be8001e0a46000782f48001e095e08ba8002c2a1c000b00010002c1c5c000b03f10002c0f5c000b07190002c022c000b03bb0002c1fec000b07130002c0fac000b03e30002c1634000b02990002c0e7c000b029b0002c0a74000b03db0002c29c4000b069d0002c0c2c000b04050002c1a7c000b00b90002c0134000b05bb0002c12e4000b05990002c221c000b07c70002c1f24000b00430002c224c000b03ff0002c0e84000b0945046140006002a00018000800160b3a0005800380016000a000d838c8003a000b000d0002c0e7c000b029b0002c00cc000b00150002c0eec000b00010002c001c000b05970002c1f8c000b054b0002c0f34000b05630002c1674000b001b0002c1a7c000b069d0002c001400230ab70008c00ec0023001d0008c022c002300b90008c1c4c002306030008c00ac002300690008c1a5c002300110030c13dc00c3058b0030c099c00c309530030c184c00c300650030c099400c3014b0136400ae0076002b8045800ae0002002b82ce800ae0036002b8002800ae156e002b8006800ae14e2002b8019800ae002a002b81dd800ae000e002b82cb800ae0fc6002b82b1800ae00560061834f801860d3a00618391801860db20061831a8018607e20061802180ffa0023010d0008c00740023000d0008c29c4002300330008c001c002300010008c0fa4002303e30008c1634002305630008c16740023002b0008c0054002303bb0008c01a4002300110030c13dc00c3090901ff400ee0066003b800a800ee0776003b8000800ee000e003b82cb800ee0fc6003b8015800ee0f22003b801d801860e26006183008018610ce0061815c8152200770015001dc030c00770061001dc0fc4007705a3001dc00040077059d001dc0054007700c3001dc0184007703f1001dc1c8c00770069001dc02340077002b001dc001c00770597001dc0eec007707e3001dc1ee4007701c3001dc006c00770005001dc2adc0077095d001dc167c00770697001dc162c00770897001dc25840077003b01d4401860002006182ce8018600360061800280186156e006180068018614e20061800a80186077600618003801860b2e006183f1801860ac6006182a5801860b82006181eb8018607fe0061826581ca200770117001dc02340077000d001dc29c400770033001dc001c00770001001dc0fa4007703e3001dc163400770563001dc16740077002b001dc006c00770015001dc0eec007709d7001dc1c8c00770583001dc01a4007707ff001dc13dc00770987001dc24240077064901ff400360066000d800a800360776000d800080036000e000d82cb800360fc6000d82a580036079a000d82ce800360056000d800d800360d3e000d84eb800360532000d81f8800360e2e000d82d1800360e46000d8030800360d2e000d8034800360afe000d800280036156e000d82bc800361576000d82e4800360ef6000d843a800361186000d801d800360752000d83fe80036001a006b8045801ae0e4a006b83dc801ae0b06006b80e1801ae02a2006b80ab81122001b00010006c1674001b001b0006c0054001b02990006c0fc4001b07170006c0014001b0ab70006c15e4001b000d0035c0a6c00d707230035c01a400d705a30035c1a5c00d7057f0035c00ac00d700330035c001c00d705970035c018400d7054b0035c0f3400d703bb0035c1f8c00d70abb0035c172400d7077b0035c275c00d708750035c1a7c00d7077d0035c01e400d706bd0035c1d0c00d701f50035c131c00d702670035c1a7400d7030b0035c158c00d705070035c162c00d706130035c18440cb9003b8000800ee0b3a003b800d800ee002a003b814c800ee07e2003b838b800ee000a003b855b800ee0af2003b8006800ee0536003b8391800ee00d2003b82d1800ee0d2e003b82bf800ee0056003b8019800ee000e003b82cb800ee00c2003b82a5800ee079a003b81dd800ee0fc6003b855d800ee0b92003b83bd800ee13ae003b843a800ee0d3e003b83be800ee00f2003b835e800ee0e86003b82c5800ee112e003b804581832000b00330002c0054000b03bb0002c0004000b00070002c165c000b07e30002c152c000b03cd0002c0fa4000b07f50002c1dc4000b059f0002c0ea4000b0005001dc022c0d91) (ReplayFast.packedGroup 3 0x57b000ac1fe4002b093f033e4004600420011800f80dc2000f0a870003c0004000f02990003c0e7c000f03db0003c24c4000f03d70003c1a6c000f07f10003c207c000f067d0003c1664000f04190003c16fc1565000580688001607760005838b8001607e20005814c80016073e0005853880016000a000783b48001e0c7e03fe8002c0004000b0a870002c1c5c000b03f10002c0a64000b039f0002c0a6c000b029d0002c0f6c000b03bb0002c1fec000b07190002c0744000b00050003c085c000f00070008c0a04002308790008c0e3c002308210008c00340023064f0008c21ec002307cd0008c1e34002304af0008c129c002305e90008c0f54002308bb0008c2714141d000785438001e0002))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3ff000ac1dac002b0267000ac200c002b0743000ac0f6c002b0005000ac0224002b069b000ac1a64002b0765000ac1484002b0763000ac081c002b00b9000ac0134002b01d1000ac24c4002b03d7000ac001c002b06c3000ac0e74002b0a57000ac16fc002b0959000ac0f34002b054b000ac1cac002b03eb000ac0f8c002b058d000ac0044002b) (ReplayFast.packedGroup 0 0x2b0a87000ac0004002b0299000ac0e7c002b029b000ac29c4002b))))
def a7 : List (Nat × Nat) := [(0,0x2e), (2,0x444180021), (3,0x1a7429c10007c83441820b405002100fe040), (6,0x7c833c180021), (7,0x3e41c20de06802d0140084), (8,0x5a82bf808403e011), (10,0xd3a11107f02d0102021)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x690035c0f5400d701a10035c0a2c00d707550240401a6059a00698164801a60f62006983d6801a606d2006980e1801a6001200698133801a604b2006980b1801a60ec2006983ec8112200cf0a870033c008400cf02990033c0e7c00cf03db0033c004400cf00b90033c209400cf08230033c26cc00cf03f30033c1ec400cf07bb050740196150e0065800080196000a00658010801960532006581cf8019607b60065849b801960fa60065814d8019614e20065800880196021a0065805c80196009a00658073801960c8a0065801d8019607fe006580328019e07da006781f98019e00ce006983e3801a60f9200698034801ae07ae006b8030801ae06de006b81e6801ae110e006b8449801ae0bd6006b83dd801ae141e006b83aa801ae0f62006b8133801ae07aa006b84118140a00d300010034c0fb400d309370034c1f4c00d308210034c24c400d3087b0034c166c00d305750034c247c00d305050034c0a2c00d30a850034c0f4c00d302cf0034c0f5400d3075702ea4019e0002006782dd8019e038e006782cc8019e0e5a006784108019e06de091e8032c2a1c00cb00010032c008400cb02990032c29c400cb00050032c0e7c00cb03db0032c24dc00cb003b0032c0ffc00cb05bb0032c0e3400cb07d30032c004400cb004d0032c039c00cb01d10032c152c00cb05630032c16a400cb072d0032c018400cb08210032c157c00cb09310032c21ec00cb06a90032c15d400cb05050032c12bc00cb004b0032c0f7400cb0a850032c07c400cb03d50032c0fdc00cb00670032c1d5c00cb00d7024040186008603d68010c0004004300050010c0134004303f10010c0fb40043059d0010c152c004305a90010c0774004307030010c1fec004300210030c13dc00c300330030c16ac00c305bb0030c1cb400c307c70030c1f2400c301d30030c012c00c306b90030c205400c308230030c018400cb01df0032c16b400cb083b0032c019400d3055f02d7401960002006582a5801960e5a006581e6801960b3a006584e780196008a006581d4801960792006580ae80196061e00658224801960e7a04628030c000400c300050030c0fc400c303ed0030c16a400c301dd0030c1c0c00c307fb0030c008400c304f70030c00cc00c3059d0030c013400c3054b0030c16ec00c3072d0030c012c00c306b90030c205400c307c90030c075c00c307c70030c165c00c305ab0030c0fa400c303e30030c163400c303cd0030c264c00c305830030c241400c3099b0030c144400c3059f0030c154c00c3016d0030c04dc075d004b80008012e07da004b82a58012e079a004b80be8012e03020992801dc061400770933035c400ce150e00338000800ce07da003382a5800ce079a0033805c800ce009a00338147800ce0c1200338202800ce053a00338015800ce0506003381cd800ce12b20033800f800ce0c4200338312800ce13120a768015c2a1c005700010015c18240057029d0015c0a3c005704050015c0fb40057054b0015c1674005706610015c27e400570a7d0015c24bc0057072d053f4008600020021854380086000a002181f88008607da002182d4800860e0600218043800860ff6002181f48008607c6002182c68008603ba002182a580086079a002182ce80086002200218026800860096002180e880086096a002181dc800860ff200218010800ae0056003382bb800ce105a0033838d800ce0db6003384e9800ce04fa003381c1800ce0e22096a8015c2a1c005700010015c0ee4005700b90015c0134005702830015c1c8412b10021800080086009a002181f88008607da002182d4800860e06002183fd800860a96002181e6800860772002183e38008603a6002180028008607d2002181f1800860b1a0021825a800860ff2002180438008603ba002182ce80086002200218086800860172002180738008603a2002183e9800860c620021840f80086002a002182bc80086073e0021853880086053600218010800ae04ce002b824f800ae03ea002b81c2800ae07fe002b83cb800ae0f2a002b8316800ae05f2002b82f5800ae005600338507800ce03f2003381d2800ce0f62003381d4800ce0b0a003380b1800ce024e04488015c0004005700050015c0fc4005703ed0015c152c005703cd0015c0fa4005703e30015c1634005705a90015c1c0c005704b50015c1674005706310015c0744005700e70015c0134005700b90015c0044005707fb0015c021c005707d30015c0054005705790015c29c4005701dd0015c207c0057039f0015c0a6c005700210015c099c0057049f0015c0e14005703ff0015c07d40057010d0015c1e54005707970015c18b4005703b90015c1f1c005702f90015c17ac005707c90015c1fe4005700230015c1c34005707bb0015c1b540b0d0021800080086000a002181f6800860a96002181e6800860b3a00218318800860af20021853880086103e002183e9800860b5200218381800860ff6002180ee800860ac60021800880086021a002180e8800860de20021850780086003a002180fa80086070a0021852880ffa003b04af000ec17a411790015800080056103e001581dc8005603ba001584ac8005603ea0015830a80056001e001582578005608820015814d8005604ce001583a18005603e20015806b800560de204808008c0014002300890008c0044002b03f1000ac0fb4002b070302d440046150e0011800080046000a001180448004600360011827980046080a0011834d800460d32001183b2800460a42001183b180046040e0011805c8004603a20011814c80046073e0011814d8004607b60011814e80046002a0011820b8004611860011847a8004603ee001185348004607ae001181ce8004614ae0011800e800460e56001181f58004607c6001182c680046003e001181e6800460022002182bd800860ff206f6800fc0004003f004d000fc1f24003f07c7000fc02e4003f0887000fc224c0741001d82a5800760ac6001d81e682352003701dd000dc1c1c0b51) (ReplayFast.packedGroup 4 0x19e150e006780008019e07da006780268019e0f92006783e38019e03e2006781cf8019e07b6006784108019e071e0067849b8019e05360067814e8019e09e2006782028019e14e2006780738019e07a6006782a78019e006a0067801b8019e0796006781bc8019e0092006781d08019e0bd6006783578019e1096006783238019e0642006781ff8019e08e60067826f8019e0336006780ce8019e07aa006781ee8019e0f620067806e8019e141e006781788125a00cb0a870032c000400cb00050032c008400cb02990032c0e7c00cb03db0032c24dc00cb004d0032c16ec00cb00650033c0cd400cf03310033c077400cf001b0033c290c00cf05a90033c009c00cf00250033c1c5400cf05890033c1f1c00cf07c90033c0f3400cf00670037c208400df05750037c1aac00df017d0037c06040a9d006785438019e0002006780268019e00420067814c8019e073e006780328019e0036006780028019e07b60067849b8019e03ba006782dd8019e14860067838a8019e0f8e006780e98019e066a006780138019e0662006780128019e0b12006781e68019e0f92006782d48019e07da006780438019e071a006783e98019e05360067814e8019e09e2006782028019e14e2006780088019e01720067804f8019e01ce006780e88019e07ae006784438019e003e006784498019e0bd600678033801be0882006f8035801be00c2006f81ff801be0d4e006f83528153a00d702c90035c0b3c00d7))
def a8 : List (Nat × Nat) := [(8,0x444102021), (10,0x15502f014e09704001c20a0048821010004f01c00d406001f), (13,0x2d4080021), (14,0x2000e106f034019c0b405002100da04e), (15,0x3a11c5caa8111072813c06000e), (16,0x1a70222021), (21,0x32f04b81c00cf06082d013e030), (25,0x19782220e006082d013e030), (29,0x1fe0e106082d013e084), (37,0x197825c0c105f827c06000e), (48,0x1a742220ce04001fc0a800e), (50,0x88827c060021), (51,0x358988caa811106e836419e0c105b020006000e), (52,0x1c0c2f0148060829810006502a8124070011), (53,0x70332f85e02900e106c830414c0800328154070011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d80268016600b2006581e780196076e006581ce80196083200658361801960076006583f8801960cfa08da802cc000400b303bb002cc24dc00b307d3002cc1fe400b3081f002cc1bdc00b303ff002cc236c00b30803002cc19f400b3093f03a140136150e004d8000801360036004d83808013607d6004d81f3801360b16004d837f80136079a004d812c801360776004d80308013607e2004d814c80136073e004d81ed80136126e004d83e98013614e2004d834d801360d32004d80108013603a2004d8026801660476005981dc80166076e00598110801660ff20059837b801660ba6005982e48016607fe005981eb8016612b600598384801660f8e005983e4801660f2e005983ca8016600b2006580398019607a6006580a58095a009b0a870026c0004009b03cd0026c0964009b03bb0026c0184009b03f10026c0a64009b039f0026c0f6c009b09370026c1f4c009b0a710026c006c009b069b0026c0084009b01d10026c16ec009b04190026c1b0c009b06450026c00ec009b072d0026c157c009b07f10026c208c009b03f30026c0ffc009b03d70026c19f4009b067f0026c2294009b04cb0026c0954009b07a3037a40086150e002180008008603a2002183b1800860ff6002183ee80086103a002181dd8008600360021847e8008600c2002181f8800860532002181cf8008614e2002181ed800860042004d8026801960fa6006581d48019604420065812c80196127a0065838280196103e073a8030c0fb400c3070302d4401360002004d80e8801360ff6004d81dd801360fba004d847e8013603b6004d83e98013614ce004d837b801360036004d840e801360ec6004d83ad8013607fe004d8010801361242004d81d4801360cfe004d838080136125a004d81f58013603ca004d855c8013602ee004d80ba8013607ce004d81fb801360b16004d802f80136056e03fa8010c0004004307fb0010c0eec004307dd0010c23f4004301db0010c1f4c00430a670010c1bdc0043081f0010c1a6c004306990010c20740043067b0010c1bf40043092d0010c061c004306550010c2614004301530010c0554004309dd0010c25ec004304590010c0f740043081703854004604ba0011837e80962000b0a870002c0004000b01d10002c0014002300110010c0084009b02990026c0e7c009b0a710026c0f6c009b07d30026c24dc009b004d0030c076c00c307fb0030c299c00c307a10030c207400c3001b0030c1c1400c3081f0030c1bdc00c309810030c295c00c303ff0030c018400cb025d0032c1bf404b1004d8543801360002004d8002801360042004d814c80136073e004d81ed801360fa6004d8538801360022004d805c80136009a006580e88019600ca008180408022e07ae008b80418022e079a008b81b78022e0a96008b827c8022e07da008b84508022e0966008b83e48022e00c2008b85598022e0f7e008b83e28022e07fe008b823e8022e060a008b85268022e070a008b82f58022e00f204408041c2a1c010700010041c0f5c010702990041c0e7c010703db0041c1f4c0107029b0041c0a74010704f10041c101401070a710041c02e40107004d0041c0e6c010709590041c007c010707c70041c1f24010701f50041c16fc010703ff0041c191c010706b50041c153c010705630041c12cc09ed008185438020600020081803280206000a00818010802060532008181cf8020607b60081849b802060106008180408022e079a008b831881cb201030a870040c0004010300210040c0a6401030a710040c07440103039f0040c0f6c010301c70040c2184010303ff0040c0014010309370040c13e4010300810045c227c01170a4902e94020e150e008380008020e00ca008380028020e00420083814c8020e073e008381ed8020e126e008383e98020e14e2008380088020e021a008380e88020e0106008b804580236079a008d82bd8023606de008d827c802360d9a008d83fc802360c6e008d82e98023607fe008d84f78169201170a870045c00040117039f0045c0f6c011709370045c18c40117006702cb4020e0002008385438020e000a008380108020e0532008381cf8020e07b6008383e98020e03a2008381c78020e10420083821b8020e03e6008380328020e126e008385388020e00220083807f8020e0102008381e68020e00ce008382d48020e09ee008380ee8020e0046008382ed8020e0bd2008382578020e0d32008381fb8020e1176008381608020e057a04988040c000401030a870040c0084010302990040c0e7c010303db0040c2084010300050040c24dc01030a710040c00440103010d0040c0dbc010304f90040c1b34010300230040c18a4010303ff0040c006c12d9006785438019e0002006781cf8019e07b6006783e98019e071e006784108019e08820067821b8019e07da0067803c8019e009a006783e48019e0f8e00678033802060102008381f78020e008a008380238020e06f20083801c817aa01030a870040c00040103039f0040c0f6c010307d30040c0e3c010308210040c1104010304370040c01e40103004d0040c1f24010301d70040c1f1c010309370040c29c40103010d0040c05ec010308f50040c0ffc010300810041c17ac010700390041c0bd4010702f90041c0f2c01070a0f0041c1f0c0107030f0041c0804010700830045c0d04011704d902764020e0002008380bd8020e1042008381c78020e126e008383e98020e08ce008382a28020e02e2008382f4822ea010300010040c05ec0103004d0040c1f1c010301d30040c1f24010307d30040c0e3c010308210040c1104010309370040c0434010302ff0040c0c0c010300490040c283c010307c30040c0f24010301ff0040c0c3c010305130040c111c0103044b0040c05240103015f0040c0574010304a70452401e6150e007981ed801e6053600798037801e6141e007983aa801e60f6200798133801e6034203d48037c2a1c00df03db0037c0a6c00df08070037c1eec00df07430037c069407e5) (ReplayFast.packedGroup 3 0x4af0032c1a6c00cb04270032c153400cb01650032c06a40705005983f8801660fde005983a6801660fa6005980c480166031a005982ec80166069a005981b680e9a000f0a870003c0004000f00610003c0fc4000f02990003c29c4000f03ff0003c0eec000f039f0003c0f6c000f09370003c1f4c000f001b0003c1a6c000f00210003c0744000f067d0003c24fc000f08150003c001c00b300bf002cc1f1c00b3002d002cc0f4c00b30475002cc055400b30179002cc19ac0705004d8543801360002004d800d801360e02004d81f5801360776004d80308013607e2004d814c80136073e004d81ed80136126e004d83e9801360536004d8538801360d36004d80e8801360dfe004d81f3801360b16))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5981cf8016607b60059849b801660fa60059814d8016614e20059800d8016603a2005981ff801661006005983b5801660e8600598133801661262005982cc80166000e005983a6801660fde005983f880166095e0059802c8019600ca008180bc802060706008180d1802060cd6008181a881b8200cb00010032c0eec00cb07d30032c24dc00cb) (ReplayFast.packedGroup 0 0x598543801660002005981dd8016600c2005981f8801660532))))
def a9 : List (Nat × Nat) := [(2,0x222021), (3,0x62307f03f41f20b002000a404200e), (8,0x2000d005a028012208402a8100058028), (16,0x62021), (38,0x6230540100050021), (44,0x188c1fc0900408100052021), (48,0x1978080021), (51,0x1ac4c46554088833c1820a004f020006000e), (55,0x6ef32f83740da065), (60,0x377997c2220dd06c82000ca030), (65,0x1a74aa8111067030413c030)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d8016801b600da007181c7801c612620071835b801c6095e007182f4801c6094e007180e3801c6117600718452801c6142207c68036c2a1c00db00010036c0a6400db039f0036c0f6c00db03d70036c16fc00db0a570036c1f1c00db00bf0036c044c00db095b0036c1efc00db07c50036c1e5400db08810036c0b3400db02cf0036c097400db03010036c0bdc00db05eb0036c0e9400db079d0036c00a4080d004f838e8013a00b7041700324013e150e004f80008013e00c2004f81f88013e0532004f81cf8013e07b6004f800d8013e0d32004f80108013e009e005b81eb8016e0b7e005b852b8016e1152005b802d801b60f2e006d83ca801b600e6006d807c801b60f92006d805f801b612b6006d83e2801b604ba006d817b801b613ea05ea8027c2a1c009f00010027c0eec009f00610027c0fc4009f02990027c0e7c009f03db0027c24dc009f07d30027c29c4009f001b0027c1a64009f00210027c0744009f038f0027c24c4009f06b70027c12bc009f04370027c17a4009f04a70027c071c009f03f70027c07cc009f08bb0027c2294009f00f50027c2844009f0a150027c1f24009f006d02464001e150e000780008001e009a0007802c8001e0776000780308001e07e20007814c8001e073e000781ed8001e126e000783e98001e14e20007800d8001e0d360007834c8001e0042000780e88001e01160007820b8001e0832000781ff8001e009e000780ef8001e08ea000780a58001e02aa000780ac8001e03ca000781f78001e000e007181c7801c6104200718498801c6095e0071821b801c60bd200718253801c607ee007180f9801c6117600718452801c601ea0071850a81232000f0a870003c0004000f01e50003c0184000f03f10003c0a64000f0a710003c0ffc000f00590003c0e7c000f03db0003c006c000f06990003c0eec000f00210003c0f5c000f05bf0003c295c000f00070038c0f7400e3005b0038c1e5c00e307950038c036400e300db0038c01cc00e300f90038c03ec00e30ab90038c17ac00e307c90038c130c00e309f5012e4016e0002005b80108016e021e005b80898016e0236005b83848016e0f8e005b83e48016e0f8a005b81e68016e005e005b80228016e00e2005b827c8016e0a76005b83038016e055a005b816d8115a000f0a870003c0004000f001b0003c0184000f03f10003c0a64000f039f0003c0f6c000f0a570003c29c4000f03ff0003c16fc000f00590003c0eec000f07d30003c13cc000f00210003c210c000f0007002dc0f5400b703f7002dc1ebc00b700f5002dc1e5400b70113002dc045400b7011b002dc287400b707c7002dc1f2400b7084f002dc279c00b702ff002dc201c00b7002f02954013e150e004f80008013e00c2004f81f88013e0532004f85388013e0776004f834d8013e0036004f80458013e082e004f81ff8013e0832004f80268013e00b2004f81cf8013e07b6004f849b8013e0fa6004f834c8013e0042004f80e88013e07a6004f832a8013e005a004f82148013e03c2004f804c8013e1262004f81eb8013e0b7e004f852b8013e0f8e004f80278016e00a2005b805f8016e0226005b84ad8016e118e005b83df8016e0f8a005b83cb8016e0f2a005b81638016e0602005b817b8016e00b6009b82f58026e0c0e009b81d18026e05420a9a804cc2a1c01330001004cc0184013303f1004cc0a6401330a71004cc0eec0133069b004cc006c01330417004cc0ffc01330419004cc0e7c013303db004cc1f4c01330021004cc0744013303dd004cc106c013300dd004cc0cf40133008d004cc0f5c01330a57004cc22040133011303e340236071e008d84108110201170a870045c0004011703bb0045c0184011703f10045c0a640117039f0045c0f6c011709370045c1f4c01170a710045c006c0117069b0045c07440117067d0045c116c011704250045c022c011b008d004cc0ffc01330385004cc1a2c013308c3004cc202c01330353004cc0d5401330875004cc11a401330151004cc104c01330169026740236150e008d80008023600c2008d81f8802360532008d85388023603a2008d81dd80236073e008d81ed802360fa6008d849b802360116008d81fb802360cfa008d81ee80236084a008d822d802360036008d84b880236009a008d834d802360042008d804c802360b32008d804d80236132a008d820d80236011a009f80b38027e0672009f8252816fa01370a87004dc00040137001b004dc0184013703f1004dc0a640137039f004dc0f6c013701d1004dc0eec013707d3004dc24dc01370971004dc026401370599004dc29c40137008b004dc0fdc0137067d004dc0f7401370753004dc177c0137067f004dc10940137045b004dc01640137069b004dc1a64013704f3004dc00840137014b004dc1b8c0137014f004dc0fbc01370465004dc0cfc013704a5004dc16fc01370795004dc044c01370115004dc2874013707c7004dc1f240137084f004dc0bfc01370807004dc00c40137002f029540266150e009980008026600c2009981f8802660532009985388026603a2009981dd80266073e009981ed802660fa60099849b802660116009981fb802660cfa009981ee802660ea60099833f80266084a0099800d8026612e20099802c802660d360099834c80266004200998382802660b7e0099852b80266011a009980a5802660dc600998232802660f2a009984d48026611760a1c8046c0004011b08990046c0f4c011b01130046c00b40f8d008b82128022e0776008b84ea8022e02e20994802cc2a1c00b30001002cc0eec00b30061002cc0fc400b30299002cc0e7c00b303db002cc24dc00b307d3002cc0a6c00b30a71002cc006c00b301d1002cc020400b303ff002cc0164011708030045c1dac011707f90045c207c011707430045c099c0117093f033e40206150e00818000802060776008181ed80206126e008183e9802060d360081820b8020600ca0081833e80206137203dc8032c1f4c00cb07ed0032c1fc4119d) (ReplayFast.packedGroup 3 0x4f808d8013e0e12004f83e38013e0f92004f83df8013e079a004f801b8013e060a004f81fc8013e0bd6004f83aa81432009b0a870026c0004009b03bb0026c0184009b03f10026c0a64009b039f0026c0f6c009b09370026c1f4c009b001b0026c0084009b01d10026c0e3c009b008d0026c12bc009b05e90026c129c009b01f10026c22ec009b03d50026c1d5c009b0a0902494001e150e000780008001e0776000780308001e07e20007814c8001e073e000781ed8001e126e000783e98001e14e20007800d8001e0d360007834c8001e0042000780e88001e009a0007802c8001e000e004f83f68013e0fe2004f83628013e0fe6004f802d8013e07fe004f8027801b607de006d80a5801b607a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d81cf8013607b6004d83e980136000e004d83b08013603a2004d849b801360cf6004d820c8013614e2004d837c8013607fe004d83808013607d6004d81f1801360b1a004d80108013603be004d832a801360852004d80f08013602c6004d80b08013607ba004d806e80136009a004f81eb8013e0b7e004f852b8013e1102004f808e8013e0226) (ReplayFast.packedGroup 0 0x4d8543801360002004d81dd801360d36004d800d8013600c2004d81f8801360532))))
def a10 : List (Nat × Nat) := [(3,0x31182a0080021), (38,0xc460d0040010006e021), (50,0x1fe0e106082f81620a0), (64,0x1dacdde0ff05a0280102040), (70,0x100070836019e0a0)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e9003bc01cc00ef0193003bc01dc00f7099b003dc264c00f7016d01f0401de020200778089801de142200778245801de0f86007783ab801de0f96007780ff801de087a03dc8039c16a400e70a6f0039c162c00e703e90039c008400e701d10039c066400e700710039c284400e707570039c1ebc00e703dd0039c058c07cd00718000801c603be007182a5801c6079a007182ce801c60f8e007183e4801c6132600718288801c603ae007181d7801c6026e03828036c000400db004d0036c167400db06450036c152c00db05bb0036c1cb400db003b0036c0ffc00db00570036c1ae400db005b0036c205400db07470036c16a400db05ab0036c0e3400db01df0036c006c00db03cd0036c008400db01d10036c018400db07c30036c044c00db07c70036c1f2400db09930036c144400db01d70036c05c400db03830036c04dc075d006180ff8018601ba006181ee801860cd6006181c18018602f2006183478066200af0001002bc167400af003b002bc0ffc00af054b002bc16ec00af072d002bc16a400af05ab002bc191400af038d002bc073c00af004d002bc001c00af0087002bc021400af02ab002bc158c00af0021002bc074400af017d002bc062c00af00570030c0fdc00c304af0030c1d1c00c308150030c208c00c3005b0030c012c00c3053f0030c017400c300770030c02fc00c301130030c015400c308e70030c018400db06050036c1e5400db09070036c17dc00db00450036c0b8c00db040b0236401860002006182a580186079a006182b1801860b3a006181008018601f6006182a080186087600618277801860352006182bc801860706006184b3801860a2200618085817ba00b70001002dc208c00b7054b002dc0f3400b70563002dc001c00b70021002dc0fc400b703f3002dc0f5400b70299002dc0f5c00b704cb002dc1c2400b70ab3002dc20e400b70795002dc1ccc00b7062d002dc03840bd5005780008015e0b3a0057801d8015e07fe005782a58015e0b76005783968015e0c8a005780268015e079a005782b18015e00420057802b8016e07ba005b82818016e1046005b802c8016e07e2005b81f98016e07aa005b814c8016e07ae005b82658016e0e12005b85598016e0f2a005b8399801ea00b3017d002cc073c00b30007002cc021400b305a9002cc0aac00b30563002cc008400b3004b002cc14fc00b30077002cc044c00b30055002cc03d400b30907002cc239c00b305f7002cc181400b30795002cc0b8c00b302a7002cc102c08d9005780008015e0406005780be8015e0a96005782dd8015e0e5a005782d48015e00420057806b8015e01ba0057802b8016610460059802c8016e0096005b829f8016e0226005b807a81f0a00b30001002cc152c00b303cd002cc158c00b303f1002cc0f5400b308bb002cc0f5c00b304cb002cc1d5c0de9005781018015e071a005780038015e010e005780428015e0042005780e88015e08820057821b8015e03e2005780f98015e092a005780748015e0212005780258015e117604988026c0004009b00070026c021c009b00850026c0fa4009b03e30026c1634009b05a90026c152c009b059d0026c0084009b01d10026c0e3c009b08210026c174c009b09310026c0234009b04370026c17a4009b04af0026c12d4009b072d0026c0f74009b01f10026c07cc009b03f70026c13dc009b00d70026c00ec009b06b90026c166c009b03ff0026c16c4009b00dd0026c1254009b00e90026c0424009b004b0026c22ec0931001b81f48006e07c6001b82c68006e0b52001b82ce8006e000e001b84828006e1076001b81df8006e03be001b80bd8006e0b6e001b82d68006e0ba6001b825a813da000f0a870003c0004000f00210003c0744000f03bb0003c1a64000f069b0003c006c000f00610003c0fc4000f02990003c0e7c000f0a710003c0f6c000f07d30003c24dc000f00070026c16a4009b02c10026c0af4009b03bf0026c015c009b05b70026c0e3c009b08210026c24c4009b04370026c17a4009b04a70026c12bc009b03dd0026c07cc009b03d50026c0fdc009b08bb0026c1d5c009b076d0026c28540931000785438001e0002000781dd8001e00c2000781f88001e0532000781cf8001e07b60007849b8001e0fa60007814d8001e14e20007800d8001e0d36000780e88001e000e004d83b0801360df2004d81ff80136009a0059837980166100600598133801660e86005980b18016612fa00598214801660da6005980bc80166034603828026c2a1c009b00010026c0eec009b069b0026c006c009b00610026c0fc4009b02990026c0e7c009b03db0026c1f4c009b00070026c1d84009b01d10026c24dc009b067b0026c1064009b0a710026c1be4009b03ff0026c0084009b004d002cc208400b30825002cc208c00b303d7002cc16fc00b30a57002cc0fcc00b303d5002cc281c00b300bf002cc046c00b30733002cc1f1c00b307c9002cc1e5400b30881002cc0c0c00b302f902f5401360002004d8543801360776004d834d801360036004d80308013607e2004d814c80136073e004d81ed801360fa6004d8003801360ec2004d80e880136126e004d833d801360832004d8538801360df2004d81ff8013603aa004d834c801360042004d80268016607a60059823a801660296005980ae8016602a6005980aa8016603ca005981f78016612f6005981ee8016600b2005b81c78016e095e005b821b8016e0bd2005b82538016e07ee005b80f98016e1176005b81ea8016e01ea005b82468016e0eae0a14802cc2a1c00b30001002cc0a6400b3039f002cc0f6c00b303d7002cc16fc00b30a57002cc016400b707c7002dc1f2400b70073002dc011400b70795002dc046c00b707bf002dc1f1400b70a4d002dc0a8c00b70537029340166009e005980f280166017e005980898016612b6005983e2801660f2a005984408016605ee005980398016601ea005982f58016613ea05ec8027c0004009f00470027c03e4009f07c90027c044c0f29) (ReplayFast.packedGroup 3 0x7b80b8801ee02da007b81fb801ee1146007b8078801ee01e6007b8508801ee0f62007b83da801ee0a66007b82f5801ee10aa0578803bc000400ef01df003bc266c00ef0993003bc05b407c1006d8000801b6009a006d82ce801b60c8a006d82a5801b60b76006d8396801b60076006d81ff801b600ae006d835c801b600b6006d8411801b6102a006d82d4801b60b56006d80ef801b60036006d81e6801b60042006d8036801de07ee0077803b801ee0f2a007b8089801ee0e12007b84cd801ee1326007b8038801ee02da025a803bc000400ef01df003bc001c00ef0085003bc16a400ef0a6f003bc162c00ef054b003bc0f3400ef0563003bc0fa400ef0021003bc132c00ef0593003bc161c00ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x823002ac205400ab0747002ac16a400ab05ab002ac0e3400ab0007002ac021c00ab0a6f002ac162c00ab03cd002ac158c00ab03e9002ac008400ab01d1002ac01dc00ab005d002ac02fc00ab09b3002ac01ec00ab053f002ac015400c300f50030c0fdc00c300610045c05e4011705ef0045c14440705007b8089801ee0612007b8003801ee0042) (ReplayFast.packedGroup 1 0x2ac000400ab006d002ac013400ab059d002ac191400ab054b002ac16ec00ab072d002ac00ec00ab03ff002ac015c00ab06b9002ac016c00ab))))
def a11 : List (Nat × Nat) := [(3,0x80021), (13,0xc440e106082d0166021), (38,0x76b31104001c20cf06082d0100021), (39,0x2000fe06b02f00ec06000e), (42,0x1dacc44100070830417a0b404f820006e021), (43,0x1dacc44100070830417e0b404f820006e021), (44,0x32f18881fc0c105f827c10007f03e80dc04200e), (45,0x32f98881c20d1067033018208003f80dc04200e), (54,0x1dacc44100070830416809f04001e806e021), (56,0xcbc62209703a01820be05e02d01640b004f80dc06000e), (57,0xed665e31104001d00c105f02f01680b2058027c10006c02480dc04200e), (59,0xcbc5fa2e8955025c0c105e80dc06000e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x618399801861106006183e38018605f205ea802dc000400b70823002dc1d1c00b7059d002dc16a400b705ab002dc078c00b7001b002dc001c00b70087002dc152c00b703cd002dc008400b70005002dc074400b70181002dc016c00c301990030c057c00c3015d0030c0ea400c308a50030c21fc00c300510030c02fc00c309b30030c002400c308290030c120c00c301c50030c1f940845005b80c08016e0076005b81c68016e000e005b80e88016e0326005b80ba8016e0706005b809a8016e0d8e005b82aa8016e089a005b82218016e0aae04e0802bc0e3400af06b9002bc06040b610055800080156009a0055800b801560b6e0055800d801560b5200558537801560b16005582a580156079a005582ce8015607d200558003801560042005580e8801560392005583fc801560b760055840f8015609ee0055852b8015600aa005781ff8015e0b92005783938015e07c20057802b8016e02ee005b80ba8016e0316005b80c98016e07ee005b81c18016e01ea005b83ca8016e0226005b83848016e0f8e005b81328016e03a6005b82da8118a00af0001002bc072400af01d1002bc008400af054b002bc0f3400af05b7002bc1c9c00af0a91002bc16a400af0a6f002bc162c00af03e9002bc0f8400af0007002bc021400af05bb002bc13dc00af03ff002bc25bc00af05c9002bc295c00af081f002bc1fe400af059d002bc016c00af005d002bc015c00c303dd0030c018400db03250036c04b400db05730036c0e0c00db031d0036c068c0cdd006183fc80186000e006180428018603a20061823b8018608be006182b9801860652006181938018608a6006182108018603fa006183b9801860e9e006183f28018607ee006182b78018601ea006180928018600be006181c18018603e60434802ec22bc00bb0131002ec1a340781005b82dd8016e09ee005b840f8016e0ff2005b82db8016e0b3a005b80e88016e0d82005b835d8016e0706005b84e68016e025a005b821a8016e09ce005b82dc8016e03de0398802bc000400af05c9002bc152c00af03cd002bc158c00af059d002bc008400af01d1002bc1c3c00af087f002bc02fc00af0113002bc259c00af0a5102bc401560b760055827b80156103e005582db80156000e0055804380156010a005582d4801560b3a005580e880156070a005582d8801560b72005580c1801560b660382800bc0004002f004d000bc006c002f0007000bc021c002f0085000bc16a4002f0a6f000bc162c002f03e9000bc0f8c002f058d000bc152c002f03cd000bc1674002f0021000bc0744002f01df000bc0154002f04f7000bc295c002f04b5000bc207c002f0017002bc0ffc00af0385002bc11f400af05e9002bc127c00af04af002bc110400af01f3002bc0f7400af03f7002bc07c400af06f1002bc035c00af0481002bc03a400af0109002bc282400af07c9002bc122400af08bb002bc075c00af0201002bc264c00af0077002bc05fc0855001780008005e07d2001781f18005e0b1a001780038005e00aa0017827b8005e096a0017840f8005e0ff2001780118005e009a0017852b8005e010e001782d48005e14de001782c58005e0a96001781e68005e0b3a001780108005e03a2001782c88005e00b6001780c98005e00c2001780288005e00ba001780898005e00ae001783cb8005e0daa001784928005e03fe0017806e8005e07ba001780368005e0752001780168005e00e2001782b98005e07960017823d8005e002e007380e1801ce0bf20073815f8121200e3081f0038c11dc00e3031d0038c0c5c00e303430038c0eac0705006d840f801b60d7e006d84bd801b60fb2006d818f801b6074e006d82b9801b60356006d8095801b60656098e8030c000400c307f90030c1f1c00c3099b0030c074c00c3002d0030c0f8400c303e70030c05d400c305a701c14016e0002005b81028016e07d2005b81f18016e0b1a005b80038016e00aa005b827b8016e096a005b840f8016e0ff2005b80118016e009a005b852b8016e0b52005b85378016e0b16005b82a58016e079a005b82ce8016e0042005b80e88016e00b6006183e3801861336006180e980186005a0061801a8018607c2006181f38018607960061837d80186024200618224801860fb20061840b801860e1e03dc802dc013400b70055002dc13dc00b70591002dc0fa400b703e3002dc163400b70007002dc12d400b7081f002dc167400b701d1002dc044c00b70795002dc1e5c00b70201002dc07fc00b700dd002dc0f7400b7000f002dc015c00b7005b0030c0e0c00c301650030c19ac00c301a30030c10fc00c3074b0030c1f5c00c307cb0030c12fc0711005b84e68016e025e005b80d3810d200af0001002bc074400af03e9002bc0f8c00af058d002bc001c00af0055002bc13dc00af04b5002bc207c00af059d002bc013400af0591002bc044c00af0797002bc037400af03dd002bc003c00af00e3002bc038400af01ff002bc040400af0a57002bc021400af0563002bc015c00b701a1002dc206c00b70559002dc111400b7042f002dc0e0c00b701f3002dc06a400b707cb002dc26ac00b703f7002dc1fa40931005780008015e0b22005780898015e0f2e005783ca8015e017e005781f48015e07c6005782c68015e000e0057825a8015e0ff2005782a58015e079a005782ce8015e0042005780e88015e12ce005781eb8015e0af2005781398015e0c5a0057852a8015e0bd6005783d88284200ab0001002ac013400ab001b002ac001c00ab0087002ac16a400ab0a6f002ac162c00ab054b002ac167400ab03e9002ac008400ab01d1002ac16ec00ab0645002ac00ec00ab05ab002ac165c00ab072d002ac0ffc00ab0057002ac1ae400ab0747002ac205400ab0823002ac016c00ab006d002ac080400ab00550030c066400c300710030c03a400c300510030c02fc00c309b30030c01cc00c307df0030c1a1c00c303e70030c058c00c303dd0030c037400c304910030c1f2c00c300fd0030c10cc07ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d81e6801360ac6004d82ce8013603a2004d8405801361042004d8411801361366004d84d88013607ae004d846280136098203fe800bc0004002f03e9000bc0f8c002f058d000bc16a4002f0563000bc152c002f059d000bc001c002f0021000bc0744002f0085000bc021c002f004d000bc005c00ab05b7002ac015400c305970030c12d400c3072d0030c13dc00c306450030c00ec00c303ff0030c015c00c300610036c016c00db059f0036c239400db003d0036c014c00db09fd0036c161c00db073f0036c1e8c090d00618000801861046006182a580186079a006182b18018604c6006181308018604ca006182c18018607e20061814c80186099600618027801861566006183848018612b6) (ReplayFast.packedGroup 2 0x26c16a4009b00210026c005c009b07130026c040c009b00c30026c1c5c009b03f10026c1a74009b02bd0026c0b04009b069f0026c1674009b01d10026c0e34009b004d002ac12bc00ab0437002ac17a400ab03f7002ac22ec00ab01f3024c401360002004d82a5801360b76004d8396801360532))))
def a12 : List (Nat × Nat) := [(11,0x3b598882000e106082d0100021), (38,0x3b598882000e105a027c100021), (43,0x10007083401820b4050027c10808001e00e006c035), (45,0x62208003841a20c105b82d015a09f01d808402200e), (46,0x34019c0cd06402f01600ad050024411e084)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3000bc00e4002f05eb000bc0244002f07bb000bc1ec4002f0a0d03d54004e0002001384108004e0b32001381f88004e07ae001381ea8004e0042001380028004e016a001380518004e017e001385038004e0996001381648004e059a001381b78004e045e001384718004e079a001380098005e0f660017805b827b2002b0009000ac0fb4002b038d000ac0064002b03d5000ac0fc4002b0299000ac29c4002b003b000ac0ffc002b0645000ac1f4c002b0007000ac0214002b0021000ac0744002b0503000ac1ae4002b04af000ac10dc002b03dd000ac05f4002b03f7000ac22ec002b01f3000ac1d5c002b03ef000ac03d4002b0a15024640026000200098003800260042000980e88002607d2000982ce800260a96000982d480026079a00098537800260b160009800b8002614e20009814c8002607e20009838b80026010a00098043800260fa60009802a8002605360009800a8002609ee000981c6800260b7600098322800260b56000982cb800260e5a000982c38002600320009827f800260b0a000980048006e0af2001b84108006e1262001b82cd8006e10f6001b84978006e0abe001b83158006e00ae001b82578006e1386001b83a48006e101e001b84088006e0f1a001b82168006e02fa001b80c58006e031e001b80258006e0fca001b80288006e00a6001b800d800be0796002f81bc800be061e002f8005800be0aca002f841b800be07c2002f8229800be068a065e800dc000400370007000dc0fc400370717000dc021c00370021000dc0014003701c1000dc000c00370035000dc1dbc00370829000dc12140037073f000dc240c07cd00098000800260b3a000981f8800260e2e000981c6800260032000982c2800260c8a000982c3800260a96000982dd800260e5a000982cb800260036000982d48002614de000982c580026079a000981f480026004200098002800260012002f81e4800be06f2002f804b800be0006002f8414800be0e7e002f8017800fe007e005b829f8016e02fa005b809c8016e028a005b80b680eba007f0001001fc1674007f0717001fc0e34007f0019001fc152c007f05bb001fc1cb4007f0597001fc1914007f07d3001fc0f34007f0021001fc078c007f005b001fc160c007f0993001fc00d4007f00bf001fc20f4007f07c1001fc259c007f02d7001fc0b840c35002f81c6800be0e2e002f83e9800be0042002f80e8800be0d72002f8220800be0096002f80f8800be0146002f805f800be0f66002f805781f02003308230360400260002000981f8800260e2e00098322800260b0e0009801080026000a000980e880026053e00098005800260152000981e580026105200098004800660a7e00198022800660f920019834a80066017e00198338800660f7e001981718006605aa061a8004c070c0013038d0004c05f40013058f0004c1ae40013031d0004c208c0013044d0004c1614001301370004c13a400130009000cc0e0c003303e7000cc067c0a850015800080056002e0015802a80056053600158538800560532001581f8800560e2e001582d48005614de001582c58005607d2001581f1800560b1a001582a580056079a001582ce80056000e001580108005603a2001581dc8005600460015825a800560ff20015840f800560ba6001582bc80056002a0019805f800660f8e001983e480066005e001981e58006606f20019823b80066008a0019801f800660b6e001981f08006615220019801680066026200198096800660266001981f38006600320061830a8217200330383000cc072c003300190030c182c00c308f30030c150c00c30391026a400be0002002f82ce800be07d2002f81f1800be0b1a002f8003800be096a002f82e9800be103e002f838b800be0ff2002f82d4800be14de002f82c5800be0a96002f81e6800be03a2002f814f800be006a002f8017801860792006182db801860b06006181f38018608f6006182dc80186024a03828024c00040093054b0024c0f34009300490030c011c00c303790030c00d40b6d005581fa801560d42005581768015605d20055817581572009b01f50026c1854009b04af0026c1d0c05350015800b8005614e2001582ce8005607d2001581f1800560b1a0015800380056096a001582e9800560af20015840f800560532001581f8800560e2e001583e980056010e001582d48005603a20015800a8013601d2004d802a8013603ea004d830a80136009a0061814d80186095e0742802ac000400ab0015002ac044c00ab0017002ac29c400ab059d002ac0fa400ab03e3002ac163400ab0007002ac12d400ab05d3002ac15e400ab0299002ac0fc400ab0717002ac1fe400ab0023002ac152c00ab03cd002ac0ee400ab07d3002ac074400ab09f7002ac1efc00ab07c5002ac239c00ab06a1002ac0a6c00ab09c1002ac268c00ab0623002ac161400ab06d5013f40136103e004d83e98013603ea004d830a80136093e004d8220801360536004d81338013603e2004d83788013601ae0480800ac0004002b0017000ac29c4002b059d000ac0fa4002b03e3000ac1634002b0007000ac12d4002b05d3000ac15e4002b081f000ac152c002b03cd000ac0ee4002b0299000ac0fc4002b0717000ac1f4c002b0087000ac0214002b05a9000ac0084002b01d1000ac0054009b09590026c0424009b01f50026c1854009b049f0026c12bc009b04370026c17a4009b029b0026c099c009b07430026c07cc009b05870026c035c009b07e9024c4005e0b52001782b18005e0b3a001780108005e002e004d83e6801360fa6004d83be801360eee004d83ea801360e2e004d83898013607fe004d81fb8013607ba004d81f880136022e004d814c801361172004d8265801360c52004d843d813da002f054b000bc0f34002f05a9000bc1674002f0021000bc0744002f00170026c1a74009b07170026c1c4c009b02bb0026c0fc4009b00eb0026c023c009b00c30026c013400ab064f002ac13dc00ab05d3002ac005407ad) (ReplayFast.packedGroup 3 0x7c8800ac0004002b0009000ac0fb4002b03f1000ac0a64002b0a71000ac0084002b0005000ac0e34002b05bb000ac1914002b003b000ac0064002b03f3000ac0ffc002b03d5000ac0054006b0821001ac0f5c006b0599001ac004c006b07c7001ac1f24006b0017001ac0b2c006b02cd001ac0dbc006b022f001ac0f34006b001b001ac000c006b000b001ac02a4006b08e3001ac00bc006b00c7001ac217c0bd5002f83dd800be0f620a0a800dc0004003707c9000dc0bfc00370887000dc0c14003700c703de4005e1042001781eb8005e0532001782658005e15660017808d8005e0e66001783ca8005e1106001781818005e05f205ea8001c0004000703cd0001c0f3c000703790001c025c0007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7c7001bc00dc007303d3001cc0be400730039001fc1f24007f03ed001fc0fc4007f0299001fc29c4007f0893001fc0de4007f011b001fc286c007f0045001fc220c007f08bb001fc0fbc007f03ff001fc05ec132100358000800d60f6a0035804a800d6059200358166800d606de003583db800d6079a00358051800d6018a003583e3800d61126) (ReplayFast.packedGroup 0 0x1bc0004006f))))
def a13 : List (Nat × Nat) := [(1,0x1ac4afc09004001a809e04d02480c004e00a), (4,0x62207082d0100021), (9,0x65f09783841a20cc06402400fe021), (10,0x3841820b404f8210100021), (11,0x34e83841a208003f815009a04901800ac04e00e), (12,0x1c20de0648304168084), (13,0x55409701ac0b804f026811006000e), (23,0x29a0800328134092030), (26,0xce055027812406000e), (27,0x188caa812e07083301820b404202000d006702a013c06000e), (36,0x188819c0c103580ac04e021), (38,0x2000e106802d014008403e017c09e01f), (42,0xed4703)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10005c2a1c001700090005c0fb4001703f10005c0a640017039f0005c0a6c0017029d0005c13c4001704050005c29c4001700070005c0084001701d10005c1f4c001700150005c011c0017000b0029c209400a706bf0029c07d400a7038f0029c0e1400a703d70029c0ffc00a700450029c018400a705eb0029c0e8400a700530038c092400e304f90038c0f3400e307090038c220400e301ff0038c244c00e303dd0038c01b400e301a10038c206c00e304450038c10bc00e301a50038c1f2c0711006d8000801b607e2006d81c7801b607ae006d80fa801b6104a006d814c801b614e2006d8010801b603a2006d81ea801b60782006d83d8801b613d2006d837a801b6100e03f68029c008400a700090029c0fb400a703f10029c005400a700470029c002c00a708250029c1afc00a700610029c0a6400a701f50029c0e3c00a703d70029c29c400a703850029c0ffc00a700450029c1f4c00a700070029c074400a700230029c014c00db07f90036c1b5400db005701ea4018600020061814c8018614e2006181c28018607fe006181c78018607ae006180fa8018600b6006183e480186017e006180898018613c60061818081e5200b70305002dc0c0c00b707bf002dc046c0f29005780008015e150e0057814c8015e14e2005781c28015e07fe005781c78015e07ae005780fa8015e104a005783e98015e073e0057814d8015e053a005782788015e080a005780038015e0042005780e88015e0bd6005781d08015e0f62005781e08015e13d2005781fb8015e100e0057850d8015e14220057850e8015e13c6005783e28015e107e005783e48015e1252005781548015e0126052c8029c000400a70a870029c001c00a700230029c008400a703f10029c0a6400a700450029c209400a707d30029c0e7c00a701d10029c15ec00a7022f0029c27c400a707090029c256400a707c90029c1e5400a708810029c24a400a700c50029c0c0c00a7094f0029c130c00a705eb0029c0f5400a700930029c0b4c00a707b10029c1edc00a702f3050d4011e00020047852b8011e12e6004782e98227a001700010005c0024001703ed0005c0fcc001700150005c1f4c001703f10005c0a6400170a710005c00840017000b0023c0064008f01f50023c0e3c008f03850023c0f5c008f03ff0023c0114008f00410023c029c008f07bf0023c02fc008f011b0023c1f24008f030303ca401160002004580228011e0f8e0047817c8011e05f6004784408011e023607c48022c02fc008b01130022c1f14008b02f704404010600020041814c8010614e2004181c28010607fe004181c78010603ea004180f380106073e0041814d80106053a0041827880106080a004180108010603a20041801c801060bd6004181d0801060ca20041801f8010614220041801b81f1a007f0823001fc07e4007f0755001fc0f74007f01a1001fc1b84007f034f01b1400de05320037801c800de07ae0037850d800de143a003783e2800de13ca00378440800de05b200378151814a2001700010005c1f4c001700070005c021c001700850005c0024001703ed0005c0fc4001702990005c29c4001700210005c0744001703d50005c002c006f03d7001bc0e3c006f0821001bc24c4006f008d001bc12bc006f0437001bc0f74006f01f1001bc0fdc006f08bb001bc07cc006f0757001bc2844006f0a09001bc2854006f07c7001bc1f24006f0481001bc124c006f048d001bc0354006f02f9001bc0c0c0bd5000b80048002e07da000b81f98002e07e2000b814c8002e0042000b801b8002e0072000b8005800fe0596003f8166800fe06de003f81e6800fe007e004182f580106014e0041800d80106016a07bc801fc002c007f036f001fc001c007f0015001fc0924007f0023001fc0f3c007f081f001fc0024007f03ed001fc0fc4007f0299001fc0fcc007f0037001fc00e4007f03d5001fc1f4c007f0085001fc0084007f01d1001fc1ccc007f07b1001fc281c007f0a15001fc12f40099000b80008002e0012000b81f68002e07e2000b814c8002e07e6000b801b8002e0072000b80f68002e002a000b83e98002e073e000b814d8002e053a000b82788002e080a000b85388002e0042000b8005800fe0f8e003f83e4800fe0082003f850d800fe140e003f801f8011603ea00458265801160966004581d08011607fe0045827c801160d6a0045832380116079a054e8020c0004008300210020c0054008300370020c002c008307c90020c075c008300090020c0fb4008303d50020c1f4c008303f10020c0a6400830a710020c0744008307b10020c1d5c008307af0020c17ac008303dd0020c0c0c008300410022c011c008b03ef0022c00fc008b011b0022c011400a707950029c0ffc00a703850029c003c00a7080b0029c171400a701b702854011603da0045814c8011614e2004580fa8011609960045825980116001e004581ff8011604760045811e801160e8e004583f88011610160734801fc0004007f0a07001fc221c007f04b3001fc13e40799000b80048002e07da000b81f88002e0532000b81f98002e0072000b81ea8002e14e2000b80108002e000a000b80e88002e017e000b85038002e03ea000b82598002e09f2000b81e68002e1422000b83d88002e0eae000b82f58002e07ba000b80538002e001e000b83e08002e103e000b804b8002e013a000b81e78002e06f2000b8005826ba007307bb001cc1fac0bd500378004800de07da003781ea800de07e6003781f8800de053200378010800de012a003783da800de006a0037801b800e601460039805f800e6142200398503800e60f8200398170800e6015a00398261800e605a207b6801bc0004006f0015001bc1f4c006f0009001bc0fb4006f03f1001bc0a64006f0a71001bc001c006f0021001bc0744006f07c7001bc0be4006f0037001cc0f34007304f9001cc008c007304b3001cc15ec007307c5001cc207c0073011b001cc286c00730883001cc22ec007303ff001cc0e14095d) (ReplayFast.packedGroup 3 0x21000ac0744002b0061000ac17ac002b00150038c1d1400e307cf0038c1f4400e301ad0038c06bc00e309250038c165400e308b70038c0c940ae50015800080056104a00158005800560c9e001582e98005612f2001580048005607da001581f8800560532001585388005610fa001581ff800560b7e001581eb8005600420015834e800560d3e001583958005607d6001581f1800560b1a0015802980056079a00158384800560f2a0015810080056073e001580e880056002a0071837a801c603fa00718037801c6100e00718222801c607ee007180d0801c6129204308029c001c00a703bd027c40056104a001582e98005612f2001580fc800560eaa001582f18005607ba001580d0811120017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1581f8800560c9e001582e98005607ae0015841280056053200158538800560042001580e88005610fa001581ff800560b7e00158384800560f2a0015800a801c60bd200718007801c60eee007181ee801c607ee0071844c801c601ea007180a580fba002b000b000ac193c002b01c9000ac2094002b0009000ac0fb4002b03f1000ac0a64002b) (ReplayFast.packedGroup 1 0x15800080056001200158005800560d3a0015834f800560e56001581f58005607c6001582c68005600a6001581e68005607da))))
def a14 : List (Nat × Nat) := [(5,0x1c20c105a0210100021), (10,0x1c20cd06482d013c084040019804200e), (27,0x69d067027810007f03401980bc04d02400c004e00e), (28,0x35881b40cc04d), (31,0x76b08003841be0c906202800d2065), (32,0x69d08003841be0cc064827810006a033013404200e), (34,0x6b104f02000fe06702f013c06000e), (35,0xe105a027810800f), (41,0x2d415fc13c021), (43,0x69d070837c19a0c806082000d4066024808403e00e), (45,0x2000fe06b02f013c05600e), (48,0x1a741c20df04001ac06000e), (54,0x32f95502000e4070837c19a0c8040019404200e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5380038014e0012005380058014e0d3a0053834f8014e0e56005381f58014e07c6005382c68014e0972005383278014e009e005380208014e03ea0053800a8014e07da005381f88014e0532005385388014e03a20053803d8014e07ee00538029801de00ee007d83ab801f607fe007d81ea801f60efa0504803dc1ddc095d005380008014e000e005380048014e0d3a0053834f8014e0e56005381f58014e07c6005382c68014e0972005383278014e07da005381f88014e07ae0053814c8014e073e0053814d8014e053a005382788014e080a005385388014e0042005381fb8014e11760053803b8014e14220053850d8014e07fe005383e38014e0f92005384438014e128a005384498014e074206488027c0004009f00410027c07d4009f00150027c0024009f000b0027c1a74009f069f0027c1cac009f03eb0027c0f8c009f058d0027c0fb4009f03f10027c0a64009f04f10027c1014009f039f0027c0a6c009f0a710027c001c009f00210027c0744009f08210027c0034009f05d30027c0f74009f064f0027c12dc009f04b90027c21ec009f092f0027c18ac009f05750027c162c009f07490027c1f34009f07ed0027c203c009f008d0027c129c009f04af0027c07c4009f04ff0027c0f54009f08bb0027c270c009f07570027c2824009f0a110027c10b4009f07c70027c1f24009f08ad0027c12a4009f01d70027c0f84009f03d30027c1a14009f04ed02514010600020041800a801060016004180048010607da004181f8801060532004181cf8010605360041814e8010609e2004182028010614e200418003801060042004180e8801060082004f81eb8013e071e004f84108013e001a004f82e98013e07ba004f83278013e0cc2004f843d8013e125e004f81ff8013e0f9a004f82538013e095e004f81ea8013e1176004f83ab8013e143a004f85088013e0f2a004f849a81e5a008300010020c0054008300090020c002c0083069d0020c1a7c0083072b0020c0fac008303e30020c1634008303ed0020c0fc4008302990020c29c4008300070020c0084008301d10020c0104009f03ff0027c0e14009f077d0027c013c00a7064f0029c12e400a709b10029c202c00a7000f0029c129c00a704af0029c0f7400a703d50029c22ec00a70757037a4013e0002004f80048013e07da004f81f88013e0532004f85388013e0082004f81ff8013e0efa004f81c28013e002a004f80058013e0d3a004f834f8013e0e56004f81f58013e07c6004f82c68013e0042004f80e88013e0b76004f840f8013e10fa004f80298013e001e004f82578013e07aa004f81e68013e07ba004f845d8013e0eae06f48020c0024008303ed0020c0054008303f30020c002c0083069d0020c1a7c0083072b0020c0fac008303e30020c1634008303f10020c0a6400830a710020c0084008301d10020c01ec008305bb0020c207c008300530020c0114008303cd0020c013c008303dd0020c1f540083000f0020c018400830041003ec17ac00fb03d5003ec1ccc140d007b8000801ee0012007b81f6801ee002a007b81f9801ee0016007b834e801ee0d3e007b8395801ee07d6007b81f1801ee0b1a007b81f8801ee0532007b8538801ee000e007b8010801ee03a2007b8327801ee0972007b81c6801ee0e12007b8036801ee0f2a007b8027801ee07ba007b8007801ee1046007b8009801ee1566007b81ea801ee0f8e007b83e4801ee0e66007b817c801ee060605ea8027c0004009f006d0027c07b4009f069f0027c1a74009f03ed0027c0fc4009f02990027c01c4009f00dd0027c00e4009f03d30027c1bd4009f014b0027c1d54009f03ef0027c013c0bd50015800080056001200158005800560d3a0015834f800560e56001581f58005607c6001582c68005607da001581f88005605320015853880056000e001580108005603a20015841280056002a007b81c6801ee0b76007b82f4801ee001e007b825c801ee0f9a007b83be801ee0eee007b81ee801ee10f6007b81ff801ee07ee007b81eb801ee00ee007b8384801ee0f2a007b844c801ee01ea007b80a580fba00ef0001003bc008400ef03ed003bc0fc400ef0071003bc0f5c00ef069f003bc1a7400ef0299003bc001c00ef04cb003bc0b2c00ef02cf003bc01cc00ef00dd003bc042c00ef03d3003bc052c00ef03ef003bc13ec00ef007d003bc040400ef0103003bc041c00ef05fd003bc221c00ef00e5003bc17ac00ef0807050a401ce059e00738165801ce00e6007783ef801de0eaa007782f5801de01e2007783e1801de023e048e8039c000400e702cf0039c0b2400e704970039c03a400e700ef0039c282400e708870039c201c0bd500718000801c607ae00718400801c601b200718036801c6099600718164801c6059e0071824b801c601d200718077801c60f8e0071844981f2200db00010036c1c240f2d00158412800560016001580048005607da001581f880056053200158538800560042001580e8800560c9e001582e98005607ae0015800a801b600da007182f4801c60efa007181ff801c60b7e00448036c29c400db01f50036c0e1400db004501ff400560002001580048005600160015834e800560d3e001583958005607d6001581f1800560b1a0015802980056079a001581f68005607e200158327800560ba6001581eb800560532001581cf8005605360015814e8005609e2001582028005614e20015801080056002a006d81ea801b600e2006d80fa801b600c2006d82f5801b60742006d83d8801b600da0073837a801ce0eee0073840380fda00e300010038c002400e3000b0038c1a7400e3069f0038c1cac00e303eb0038c0f8c00e3058d0038c014c00e303cd0038c0fb400e303f10038c193c00e305d30038c0f5c00e308250038c0a6400e304f10038c101400e30a710038c008400e301d10038c17a400e3000f0038c1f3c00e3077d0038c1ddc00e303dd0038c0ffc00e303f70038c16fc00e307090038c294c00e308b90038c162c0955) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2990001c29c4000700210001c0744000700150001c0fcc000700410001c07d40007004f0001c0f5c000700030017c16ec005f081f0017c18dc005f05bf0017c003c005f007b0017c0f34005f03ff0017c0f74005f08bb0017c1df4005f087d0017c1bc4005f0a110017c1104005f04370017c0f54005f0a0b0017c2834005f0a1b0017c1f1c005f07c90017c07c4005f01f30017c221c005f08930017c17ac005f00910017c214c005f00b703de4000e0002000380048000e07da000381f88000e009e000381eb8000e0082000380fa8000e002a000381f98000e00160003834e8000e0d3e000383958000e07d6000381f18000e0b1a0003814c8000e14e2000380038000e0042000380e88000e0c9e0003825c8000e00a6000381ee8000e001e000384058000e1046000384d88000e07aa000381ff8000e0996000380098000e0596000381668000e06de0003801a8000e045e000383e38000e003600038001800be0bd6002f8054800be0e66002f8017801de13da07c08029c001c00a700090029c002c00a7069d0029c1a7c00a7072b0029c0fac00a703e30029c163400a704b90029c193c00a703ed0029c0fc400a7004f0029c0f5c00a700410029c005400a703f30029c0a6400a70a710029c008400a701d10029c014c00ef080b003bc208c00ef09b1003bc0f5400ef03ff003bc1d5c00ef0071003bc132c00ef0039003bc0b2400ef02cb003bc0b3400ef0a0b003bc283400ef07b7003bc02dc0f79) (ReplayFast.packedGroup 0 0x700010001c0024000703ed0001c0fc40007))))
def a15 : List (Nat × Nat) := [(1,0x1c20b4042020004200e), (54,0x2aa02000fe07602f013c06000e), (56,0x69d2aa033810007f03c819c06000e), (57,0x358955010007f03e81e40ec06602a813c06000e), (61,0x3f41c20de06802d0140084)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x150013c0ffc004f0023045a40096000200258006800960006002580ee800960b52002581f68009607e20025814c8009614e2002580058009607ba002581a38009606920025827880096073e0025838c800960fa6002580038009601120025804380096066e0025819880096066a002580108009603a2002581c6800960b760025821b80096148a0025801380096004a002f82a9800be0e2a002f82c4800be0b1a002f81e6800be005e004180cc801060d56004183f9801060ec2004180328010607ca004181e88010607fe004183a98010613a200418074801061422004181b4801060f5200418037801060a5e004182ba801c2005f01810017c05f41199000d800180036068e000d81a4800360e32000d83e980036000e000d80e8800360fe2000d841080036103e000d80cc80036002a000d80c08003602fa08cc8005c000c001703470005c0d240017034b0005c1c64001707d30005c001c001701d10005c002c001b07f10006c2054001b08210006c207c001b01990006c1284001b00150006c05f41199000b80018002e068e000b81a58002e0e32000b83e98002e03a2000b8005800360882000d821f8003606a206e08005c0004001700030005c0774001705a90005c0fb4001703f10005c0a6400170a710005c002c001b03f70006c1c64001b07d30006c001c001b00890006c0cc4001b03350006c0084001b01d10006c0684001b03d50006c0034005f047d0017c10dc005f03ff0017c07d4005f038f0017c0e34005f03d70017c00bc008308a10020c1794008300450020c0184008303cd0020c17ac008300570020c25a4008308070020c1ec41435002f8000800be09f2002f81e6800be0736002f8004800be00fe0794800ac0004002b0719000ac001c002b0005000ac2914002b0599000ac008c00c5000d8001800360e32000d83e98003603a2000d80ce8003609d6000d81a38003603ba000d82d48003607da000d81f8800360532000d853880036000e000d826e80036001a001581ff8005608f2001584668005606ee001583f681712001b01a10006c0674001b04e30006c13fc001b000b0006c000c001b01dd0006c16a4001b03ed0006c22ec001b04df0006c07cc001b03d50006c1c64001b07d30006c0744001b04eb0006c0fc4001b02990006c29c4001b03f70006c0d1c001b03490006c001c001b00890006c0214001b00210006c0034002b01c9000ac1fe4002b05bb000ac2924002b0199000ac16fc002b03d7000ac017c002b00f1000ac03d4002b03ef000ac1274002b016b000ac0054005f074b0017c203c005f07db0017c1f5c005f046f02b840056040a001581a38005606960015827880056080a001581cf8005605360015821e800560da2001580ff800560822001584408005606ae0015850e800560f6204028006c000c001b03470006c0d24001b07190006c001c001b075d0006c1f4c001b03310006c0cd4001b01d10006c2914001b00230006c154c001b057d0006c0054001b000d0017c1d34005f01990017c05f4005f018101e3400560002001580038005600060015852280056004e0015819880056066a00158012800560b120015839680056079a00158011800560aa6001582be800560b1a001581a38005606920015838c800560fa6001580448005603ba001582d4800560042001580e8800560fde001580fc800560fb2001580cc800561422001581e88005602fa0015843f80fba001b00010006c001c001b00030006c2914001b00270006c0cc4001b03350006c0094001b05890006c1cb4001b03cd0006c008c001b05530006c15f4001b01dd0006c16a4001b03ed0006c0fc4001b02990006c29c4001b000b0006c0fdc001b03470006c0d2c001b07190006c1f4c001b00890006c0214001b03370006c0084001b043d0006c1774001b01ff0006c24bc001b03d70006c01b4001b04cb0006c0034002b0035000ac12f4002b07c3000ac2854002b00f1000ac1ec40bd5000b80018002e068e000b81a48002e0696000b80ee8002e0b52000b81f68002e07e2000b814c8002e14e2000b838c8002e0fa6000b81988002e066a000b80038002e03a2000b83598002e07fe000b800580056148a00158011800560aa6001582be80056071a0015800a800be0882002f821b800be033a04e4800ac1d1c002b0815000ac0dac002b01b10227400360002000d8003800360006000d8522800360046000d819880036066a000d82a9800360afa000d81c680036004e000d8012800360b12000d839680036079a000d80ee800360b52000d81f68003607e2000d814c80036073e000d814d800360e32000d83e9800360112000d8043800360042000d80e880036023a000d808c800360226000d808d800360f8e000d83e480036110e000d80e9800361126000d82f58003600d2000d80358003607aa000d841181102001700030005c0774001705a90005c0fb4001703f10005c0a6400170a710005c001c001707190005c0224001703310005c0cd4001700210005c0724001705bb0005c2924001705bf0005c0f5c00170a470005c0024001703cd0005c179409f10009800080026073607088001c001c000700030004c0224001307690004c1d9c001307590004c1a7c001307170004c0fc4001302990004c29c4001303ff0004c0fdc0013055101ee4000e0002000380038000e0012000380018002e0666000b81978002e0766000b849b8002e0d3a000b834f8002e0e56000b81f58002e07c6000b82c68002e0a2a000b81c38002e079e000b82dd8082a000700010001c0024000703ed0001c0fc4000702990001c29c4000700070001c0084000701d10001c002c0007069d0001c1a7c0007072b0001c0fac000703e30001c1634000700030006c011c001b038d0006c16ec001b04b90006c1664001b08210006c0034002b087b000ac18ac002b007b000ac0f74002b07cd000ac07cc002b05e9000ac0234002b04a7000ac0fcc002b08bb000ac07c4002b03d5000ac1d5c002b0a0b000ac28341195) (ReplayFast.packedGroup 3 0x4f81f88013e0532004f80038013e0e32004f80448013e010e004f80108013e03a2004f85048013e143a004f850d8013e06d2004f84408013e12260a068020c0004008303ed0020c0fc4008302990020c29c4008309190020c292c008301c30020c0b24008302cd0020c0da4008300ed03d6400be068e002f81a4800be0332002f81bb800be030603c68013c0cdc004f0a490013c1cdc07fd002381988008e066a002380038008e0046002782be8154a002b0001000ac0094002b000d000ac000c002b01dd000ac16a4002b03ed000ac0fc4002b0299000ac29c4002b0719000ac1f4c002b0007000ac0084002b01d1000ac1fb4002b07f3000ac1d84002b07f9000ac0644002b0065000ac2914002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f0029c0ffc00a705bf0029c0f5c00a7000b0029c0f7400a706f10029c003400a704f10029c101400a7039f0029c0a6c00a700890029c021c00a703310029c008400a703d50029c1bb400a708f30029c010400a701c70029c011400a7004f0029c01bc00a708d30029c17ac00a701130029c016c0f91004f85438013e03ba004f82d48013e07da) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x30029c1c6400a701dd0029c16a400a703ed0029c0fc400a702990029c29c400a700250029c008c00a70a430029c009c00a701d10029c1f4c00a7075d0029c005400a7) (ReplayFast.packedGroup 0 0xa700010029c001c00a7))))))
def a16 : List (Nat × Nat) := [(1,0x384168021), (4,0x5540bf817809e030), (5,0x7c8384166021), (6,0x708344166021), (10,0x7082cc162021), (17,0x5a8278042011), (18,0x7082cc13e021), (19,0x1dac19e0c105a8244082010), (23,0x8003fc1820b505982c0140032), (32,0x188c1c20d7067030416a0b0048823810007f03c81a0092038), (39,0x32016a09e03f81e40d806802f013c04200e), (41,0xe40708320166021)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1580e180056103e001580e88005608a2001580ee800560b52001581f68005607aa001583d7800560b76001580038005607e20015814c8005614e2001580e480056004e001581eb80056001a0015804480056010e0015819880056066a0015801080056002a002f81ff800be0b7e002f8012800be0262002f82f0800be005209108012c0f54004b03f30012c1ccc140d00158000800560006001580ee800560b52001581f68005607e20015814c80056073e0015838c800560fa60015800380056011200158043800560042001580e880056070a0015823e800560d6a001580378005607a60015850b80056005a049a8006c0004001b08a10006c0e6c001b04f901e64002e0002000b80018002e03ba000b82d48002e07da000b81f88002e0532000b85388002e0e32000b80038002e004a000b80118002e1486000b80138002e07ae000b80058003600ee000d8450800360736000d827c80f32001700530005c001c001700030005c1c64001701dd0005c16a4001703ed0005c0fc4001702990005c29c4001700250005c008c00170a430005c009c001701d10005c1f4c0017075d0005c00540017002f0005c0ffc001705bf0005c0f5c0017000b0006c0f74001b06f10006c00340083039f0020c0a6c0083029d0020c13c4008304050020c0224008300870020c0cc4008300210020c0f54008306ed0020c0104009f01c70027c0114009f004f002bc0e8400af0039002bc018400af0805002bc0fcc00af04ad01fb4014e0002005380038014e00060053838c8014e03ba005382d48014e07da005381f88014e0532005385388014e004a005380118014e1486005380138014e03a2005380298015e00ee005780e38015e1142005784348015e00ae023a803bc2a1c00ef01e7003bc001c00ef0003003bc1c6400ef01dd003bc16a400ef03ed003bc0fc400ef0299003bc29c400ef0025003bc008c00ef0a43003bc009c00ef01d1003bc1f4c00ef075d003bc005400ef002f003bc0ffc00ef05bf003bc0f5c00ef000b003bc0f7400ef06f1003bc003400ef0089003bc021c00ef0337003bc0cc400ef0335003bc008400ef0045003bc00dc00ef03f3003bc0e2c00ef099f003bc018400ef05e1003bc17ac00ef079d003bc282400ef0a1d003bc0da400ef09130440400de00020037814c800de0b7e003781eb800de008a0037801b801de00720077850881f1a00af0053002bc001c00af0003002bc1c6400af01dd002bc16a400af03ed002bc0fc400af0299002bc29c400af0025002bc008c00af0a43002bc009c00af01d1002bc1f4c00af075d002bc005400af002f002bc0ffc00af05bf002bc0f5c00af000b002bc0f7400af06f1002bc003400af04f1002bc101400af0089002bc021400af0337002bc0cc400af0335002bc008400af0919002bc114400af0677002bc048c00af01c5002bc0fcc00af0573002bc04a400af05e1002bc1e8c00af0a0b002bc287400af0a19002bc286c00af078f002bc1a0411ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x298000800a6002a00298001800a603ba002982d4800a607da002981ea800a60f5e002981e0800a60b7600298003800a60e32002981f8800a6053200298538800a6039200298013800a607ae00298006800a6103e002983fc800a60fa600298044800a6010e0029819b800a606620029819a800a60042002980e8800a6005a002981ff800a60b7e00298012800a6115e002982f0800a613f6002983ce800a600520031801e800c6142e003181f7800c60a020031824e80f4a005b00010016c16ec005b00070016c000c005b07190016c0774005b05a90016c0fb4005b03f10016c0a64005b0a710016c0724005b00270016c0f5c005b000d0016c207c005b039f0016c1f4c005b00890016c0084005b01d10016c0e14005b047d0016c1ad4005b006f0016c0f4c005b0a110016c00b40f8d00158000800560006001580ee800560b52001581f68005607aa001583d78005603aa001582dd80056000e0015838c8005607e20015814c8005614e2001580e480056004e001581eb80056001a001583fc800560016001583e980056011200158043800560662001580108005603a20015848c800560386001582078005603820015818c8005606360015800a800c6005e00318016800c60062004181e9801060bd6004180ad80106093a00418231801060a1e00418230801060306004183e48010603fe004181ff80106022608808017c0004005f07c70017c0144093500158001800560e32001583fc800561232) (ReplayFast.packedGroup 0 0x16c07f4005b07e50016c1e04005b045d0016c1f2c005b01bb0016c120407b9))))
def a17 : List (Nat × Nat) := [(5,0x384166021), (6,0x67027809e00f), (10,0x3901c20c80488238052021), (18,0x65f066032010006502f013c06000e), (20,0x3901c20c80488194052021), (22,0x1dac2f010007703641a00c105e02e016a0b205802000da06802c0104070025), (23,0x1a0070030014809801c008), (27,0xd3a0ce04f02000fe068026812006000e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1382 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1382 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1382 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1382 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1382 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1382 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1382 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1382 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1382 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1382 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1382 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1382 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1382 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1382 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1382 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1382 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1382 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1382 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1382 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 56, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1382 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<1272) : outRef i%2≠0 → outRef i/2<1382 ∧ newAt (outRef i/2)=i := by
  by_cases he0_10 : i<640
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := routePg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := routePg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := routePg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := routePg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := routePg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := routePg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_17 : i<1088
      · by_cases he15_16 : i<1024
        · have h := routePg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · have h := routePg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
      · by_cases he17_18 : i<1152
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<1272 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<1272 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<1272 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<1272 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<1272 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<1272 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<1272 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<1272 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<1272 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<1272 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<1272 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<1272 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<1272 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<1272 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<1272 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<1272 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<1272 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<1272 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<1272 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<1272 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<1272 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 38, newAt (1344+i.val)<1272 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1382) : newAt i<1272 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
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
  · by_cases he11_16 : i<1024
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
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
    · by_cases he16_19 : i<1216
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
      · by_cases he19_20 : i<1280
        · have h := newPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
