import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xb7c5410b782e50b902eb17502e914f02dc163c2e33ba8edc3b38ebc13280f615900f503c855f3ae854002ac06901a006613c44d013102d40a982ae0a94eb903c037b03b437303ac321017805d0c5c316017009f01480e7012c0e104a812704980d603540d4028c0a2028403e00f403c else (if page < 2 then 0x3ec7943b48ec001c80711d6c06f1d547493c20f023bdced13afc441122c60b12406991a6049118306c80fdc0011a0c3f617706b60fe45df167c397190c59919006b30e6859b18fcef63b403830df862a0e045650d705450d5863d19f4358150cef53b3c6260c984fc188462018342ef else 0x17d87ee17c87ea23005f31fb08d7169c7bf16908ac169854c1e3c78b22a4f283c8cf133beced53b0c7fd104840f104041110643a21ef085f1e287890d8c84c1e203000be07860bf02fb1ed02f61e042fe0bf47d60bdc7841e0c2fa1ec87803c48efa3b50ec23be40ff03f879603f40fc)) else (if page < 4 then 0x224472b224c72c225094c3ce0f373cd4f323cb0f173c1ceff3b64ec73cd8f163bf8ed83b1894f1aec6bd21906bc1af88662368f153b5c93a1a3068e214468f214c8c3191c8af3ca4f243c78f143bf0ee43b1060418506182020615200c61620108cc185c80523a48cd23707eb1fb45ea else (if page < 5 then 0x35d8bac2e84d0c34f4d072e94d532da0d282da8cd42c28cd32b34d232b2cd222a4ca923330a9133d0a4c33bca4a33b8a4933b4cd91380cce3334b9b3140b833044bd72f2cbca29e8a3a28dcb582bfcafb2accab02ab8aad2ab0a8d2a1ca832a08a28288871e1c9088f1c948901c80726 else 0x294ca4f3858e153820c771cd07381cc073a1cc47361cec73232307351cdc739322cd5c31a4d5d3174da63190d593730c66356cda230e4c3e3510c383630d3f371cc3b3500d8a3734d8334a8d813078d803450bf73620d0f3680bfa3444d85369cd9f2f74d7f2f70cf82f78d7d35f0631))) else (if page < 9 then (if page < 7 then 0x24749192478921246891f24989222490d603590e523a7cea93ab0d47352ce4a3520e483a58d4a3924ea73a90d173470e323464e933468e313a70c8e3118c41391cc043000e2f300cc0239a0e2d2ef8bb738b0bba3908e292ef0e4b38ace402db8e1d3868e0c2c40e352a70a983814e14 else (if page < 8 then 0x21bc85c21508131fd87921d8c74f1bb86cf1afc6a01a4064b18645aa15b054f14184af10983a30e283660cbc30909a814204000b501d0df837f0dfd3a2ceb037f8e8c3ac4ead378cdd636e4e7939e8ea536b0dae36bce713a84d90363cd913a60d6624088fe240490023fc917246c920 else 0x15f457c15ec57a15e057715d857115bc56d144c5092588955251488b21047ce1eac77a1ab867916145310edc3aa0ea028f0a3828d0a302890a1c2840a0c28209fc27e09ec27909e029e09c45c527d44d81348d6f1874cc712f497225a095b254494e24f08f0238c8db23408b0226487f)) else (if page < 11 then (if page < 10 then 0xe701320e583760d780a90c6839f0e6435703e00e603680d8035c05f014004100fcf543d4cf4f3d38f412508940221c886221083e20f483c20e07cb1f247c81f147c31e987a01dd076f1db46ab1aa86a91aa06a71a906a31a8867419a466719845c317085c116f05b616cc5b216b4580 else 0x32ccb082c18b022ff8a8f2a38bf42fc8bcf2a24a0030e8bf92fb8abd2ad4ab22aaca4e28f0a3928d8a29289ca242880a0127d89e62790aca2920a2b18bc92f15ac8d81d848c11d384dc136c3861e68388218879921807981d7c32d213c32c213875d212c83720d4865214883618f0622) else (if page < 12 then 0xac08b019057031fc3402110dda1a0866e32b4d130ba864c362c0731a48a6805fcc6b2c88a1525ccd952cfcda43648e00267ce3d38f0eaa34bcea63888ea03a6cce23394e0f338ce9432fccbe32f4e953a48be22f7ce202f84e6b387cbe039a4e1e3624d7a3374d7835dccb832d4cb4 else 0x580f500f18af223d825626809b5241ccab268c5cd36505e12b8499d26949d5249c9e1091866a3d54dde302c29808449a231c07ae32ece4d31bcc6e31f093924d83e53938e8526f89c027509b324d4231270402226d073e2d44a6632a0c931cf4d0832b8cac14d8c9a0bc0c721cfc7c0)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x3abc906223488e209c7d11f4877d19ec5ce162429f0a80df620ccf40003c02d031874335c077c1f40e07382c64110b071726989a826388f22640b452628af009002c2327ca6a2df4c432520be425e071c284c2343018adb183c5ca10143ea1abcaba14ac53514e434136cc54a22d4686 else (if page < 15 then 0x9c0c6035d0d572a9874b366ce633894beb172ca0c2868d562860d211d1c3310ce43360ce833b0cdc55313984b50c4010803300c8032403224a892b22dc8a22284964229c33f0e3c34b0d3084a3d4477e1ebcf4c1ec0f4d19e86b03d2cf4a16ac6393d2463814cc5883d205873d1cf44 else 0x3478ae737acbc22f18a5c2964ce9331470e2990cc2380802a2d4cad22bac61e2958b2a2d18b400258aee2b70a58324055b36c8ceb34d8b43339cbc12c98a6b2f10a5f3208c85320cdb5376ce533210ae3301cdec3770e7c2dc4e733318c4912ecc08347470d1c3cae92b98cc437d0be8)) else (if page < 17 then 0x1a5069711146361a9444a11508681b106c60c3c44207a81ff138c1eb04481ee08646e3087c6db0da4368062c17e01d807c01d47400244092060c30a1b706df1b884741fe047d11cc118040c47125d430e19b0ded2d34c052c84e892c6cc7b3918a552d10a2d1c2cb4f3844b542aa8e01 else (if page < 18 then 0x220168052445607a499c08503b526c496014bc1f71f1c05905209860a6c29c24700621f103220d6898c2718c2726b49d0265c9b2260097916947001a249470f280e918380fa2d28bf530d09bc35f89da2524bbf278088926e4750276c70636c0c752c9cb973084b31085808e0d9c855 else 0x2ff02b712501ae06f4b3a0f505fb2cb8a6f21cc5493a4050d1b0050f09dc80d12b442b0f6c42e07bc20d078c7de10c81b81b5016b242c49c06d818a1b4c3e410389d124cc9d21f60448184049f211415905c0959252835d1a7015010d88850a40c481bfc6f40f001d803740570160101))) else (if page < 22 then (if page < 20 then 0x6d02263554e9a35c85be096866207504172ce447b1c6c3d9079819d0994266067c3ba32945a01700e913320bae068426c06e441810dc50c141c1e70ff845a20945bf076884610a442822c85b9202424f35947df0534df70608238093024b147842009347fc375c80a2414174328c472 else (if page < 21 then 0xf44c9d0f40add23c49d623cc2ec31cc4d627309cd088c8b117c417c0f4897d27649b736583e719386f824d0f3a32e87120dc885d20acde72560d2c31f8c233094c26219cc183110e5e3910c2438e0e5d397caa32aa0ad638e4c2e3998dbe38e8e6137487f7045cb7612a48311220d73 else 0x39a8dd31ea847f3840de035c4a6326901432440184389c29d1094241055845c2e68b9906d43fc2e3826b100c7dc380c28127286531dc067611342ed17684ab1960c6226d8c862e149cb18045842280f453300e0606ccd97258cd8e3a0c21b265898210e02cd26446d71b9899905b0c79)) else (if page < 24 then (if page < 23 then 0x2004bb3046cb8f20c02d00af082f16e81610b482bd2290c5616ecc7d34cc07d0d50a9012a075712044781fa06f019641662e345b71f501d2315c40905442b80a1440c1ff847c1b583fd1f949ce2cf82b625981a025bce9924385e210e85c817305c707442c6011c167398084839c847e else 0x2ec4d86215cf3929b009b01a871527082a12ba8832271464d364c87e0818aa50ef87c212185b8114043916c0bbd3a3cb0409d093d20a87f30710baa1bf0eb62e701c10c0830106b047905a81ad104c23e070c3dc0f6844907281a91210c6a11a8ca4077c22407384150724a85037cbb0) else (if page < 25 then 0x32dccbc37606d932d8cc123847f2180c57e22f84fb1c441af1ac44080b1c2ca113c1a6068c6371928c9e32c85c932c0cb132bc3cc00248140cc800d086818521d0e6223181e0016c15a101c2f32820da531844312ccc9f81bf89f411e8719008c66319707d33774b1f3684c6d19fc3b6 else 0xf592540049109cf432c5ccb9)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x26f05f71804317132c23710985e91980a3617542da20ac799117447a3eccaae1eacdc8035498d12a4600008ccd514e447b12f840712a8aad17b42fd052cfb33e9c60419847013ecc154169c0bb18c065b2bd00013e98fa33e7cd0f121c5fa05cc4c3038846d18085f802805ee0568177 else (if page < 2 then 0xa58fb312501fa12ec40a2a98d5d1d34aba2310a0f264cfb305e0fb30b6097603940e426e895e22bca9d2374cc91b144391da83d10efce7c0a9474e026c5ae3b24a3a34bc4c00d6868837e415c184463e0b781f613202e523401ab35704121b0c0480d9c481250422e19441a70530de2 else 0x1948fb3253446e2874a35129c1f50d2415605547472b18ab807d01eb3ecc4671950fb327a0fb33ecc44b391c0253e740262040a343ecc4b83ecc0492354fb30de866212e423e3eccfb321581793eccfb30bd0dfe3eccfb33eccfb30918fb33ecc1b03eccfb334d423308d0c633ecc8cb)) else (if page < 4 then 0x6b8fb33eccfb33eccfb30714fb307e43d23eccfb302b0eb93eccfb32668fb3262ca3328b0fb33ecc4b63eccd343eccfb3378c1c33eccfb33eccfb332f8fb33eccfb32e6c44c3ecca6a3ecc3d928841b41b4c3da120870207e081919141ad05787580fb86ca297c2b83a88fb33ecc90f else (if page < 5 then 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33ecc3fa3ecca1917a060818282092d201dc05d8fb31c88c8b33709623ecc31c0b981b33ecc723 else 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3))) else (if page < 9 then (if page < 7 then 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3 else (if page < 8 then 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3 else 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3)) else (if page < 11 then (if page < 10 then 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3 else 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3) else (if page < 12 then 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3 else 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3 else (if page < 15 then 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3 else 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3)) else (if page < 17 then 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3 else (if page < 18 then 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3 else 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3))) else (if page < 22 then (if page < 20 then 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3 else (if page < 21 then 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3 else 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3)) else (if page < 24 then (if page < 23 then 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3 else 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3) else (if page < 25 then 0x3eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb33eccfb3 else 0x3eccfb33eccfb33eccfb33eccfb3)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x7101880a4023c4082031014c101880a4023c406202d008c101880b4023c406202f008f102080c405f0406202f008f101880bc053880bc052011e203101780b7101780b40232f096cbc2532f08fcbc223880b4056025d602f015802f580ec05e02bec05e02b005de02d015802fb01780b405729088c101c80c40534809c04a009ce02f013801f7017809c00f780a404e007dc05e029013d2819405a025ca02d0148097081040420118202100c80460808403a0118403e019008c7c2236c07601b005db01d807c037d807c03600bec03e01d00dfc03a01b005d701b807c02f5c03e017003ee01f00b801eb807c032017dc03e01900bfc032017003e20110068026780bc01e0079e02f007802ef008803c00f7804401e00b9a02d00880366807402200db403a011006cd00880340176804401a00be804401a00b92029008802648064022009a4032011004c9008802400f48044012007c8044012007,0xad30aa50a770a490a1b09ed09bf099109630935090808da08ad08970881086b0855082807fa07cc079f07720745072f070106d406a60679064c061f05f005c2059405660538050b04f504c70499046c043f041303e503b7038a035c032f030302d602a8027a024d022001f201c401970169013c011000e200b400870059002c0000) else (if page < 2 then (0x27813409600bb604f026812e9211fa484473813c08e007ae04f023801f3815c09e047ae049023801f3813c092047ca04d02481168213ba084de8212fa0847e82111a0020008203e01e00e0060020c102080c40438204101c80c70408203d010e0810407a0398102080f40738204101f80870408203f018e0810407e03dfe03f01b807ff810407e02ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d807e080fc07602ffa04101e80b6080f405a01dfa04101e80d6080f406a02dfa03d01d80d7e810407a03b8203d01d8076080f407602d8203d01d80d67612f9d847fd80ec06601bec06602b00dfb01e80ec067e80ec06601bf4076033015f902080e4033e4082039014c101c80a4033e408203901af902080e406f0407203700cc101c80dc05337097cdc23fdc072037019f2037019805f901b80cc04f6603701a80cfb01b80d40670207102080c788104062011,0xab20a840a560a400a2a09fc09ce09a0097209440916090008ea08d408be08a80844081507e607b707880759072a06fb06cc069e06700642061405e605b8058a055c052e050004d204a404760448041a03ec03be03a8039203640337030902dc02af02810253022501f701c9019b016d01570141011300e600b9008a005d002e0000) else (0xfe07103780bff81c40de04fe206f03380bf881bc0ce04ffe071037819f881bc0d602fe206f035813ff81c40de06bfa07103680b7e81c40da04de206d03280b7e81c40da065e206d03580b7c81c40d2029f20710348127881a40ca049f20710348196c214fb08536c2141b084bec211fb08447081740b2051fe05f027807ef815c09e01fbe05b027807f0817c09e01fc205f02b807fe81840ba01dfa06102e8137e81840ba05bf206102c8127c81640ae049c205902b8067c81840b2057c205902b8127881840a2011c20510248047881840a2049e205102680470814409a011e2061028813688134092011c205102681278814409e011c20510278047881840a204fa204f02480478814409e049c205102781268813c09a011e205102781368813c09a049a785069e12fa7847e9e111a684bf5813c09600bb604f025802f5816c09e04bd604d025802ed813409600b,0xa780a4a0a1c09ee09c0099209640936090808da08ac087e0850082207f407c60798076a0754073e0728071206fc06e606b8068a065c062e060005d205a405760548051a04ec04be049004620434040603d803aa037c034e032002f202c402960268023a020c01de01b001820154013e0128011200fc00e600b8008a005c002e0000))) else (if page < 4 then (0x4081fc0e20618103f81e40830207f03c8186040fe07d020c081fc0fa0618103f81f40f37f0bedfc2f37f0b8dfc2c37f0a7dfc2837f09bdfc25f7f08fdfc2237d0bcdf42837d097df423f7d088c081fc0fa07bfe07b02d80eff81ec0d603bfe07b035816fe81ec0d603bfe07d03d80eff81f40f605bfe07d03d81aef2141bc847e040fe07903bff03b815c06ffc0ee06701bff03b819c0affc0f207701bff03c81dc0affc0f2077033fd03a819406bf40f2075032dc429f710a6dc4293710a0dc425f71094dc42237004001c40dc06c0340140061e207102880c7c4102071018f882040e2051f103881a4063e20710348147c40e206d018f881c40da051f103881b40d3e207103780c7c40e206f028f882040e206ff103881bc0d3e207103781b7f81bc0ce04ffe06f035813f881bc09e02f,0x98b095c092d08fe08cf08a00871085b0845082f0819080307ed07d707c107ab0795077f07690753073d072706f806ca069c066e0640061205e405b605a0058a055b052d04ff04d104a304750447041903eb03d503bf03a90393037d0367035102ed02be028f02600231020201d301a401750146011700e800b9008a005c002e0000) else (if page < 5 then (0xbb05b82d4167e20c10588247c41620a9048f883041620a9f106082c415be20b105682a7c41620af048f883041620afbf057829c11fde0bf05782aefc15e0ab047f682b41560a5ad055829411b7a0ad0558297ac15a0ab045f582bc15a0abaf05682ac117760af05682aee41520a5044d882a414a089e9054829c14b520a70528226fc16e0af053f382bc14e087e705b82a414f6e0a9053821f9c15e0a9053d782a414e087b705782a414fca0b50568297941520a5012f282b41520a5b505682a414bc20c10508247841820a104fe0828413e091bb04f8274137ae0b704f825f5c13e09904bdb827c1320979104782341139e0af047821ebc13e08f043e7827c12208fcd056824411b5a09d04882373415a08d045d6827411a08bcd04882341175a091046822e7412208d045e482a4132089c90548244113920990488226a4132091044e482a4112087a9048822410f020710308106040f2071020c081e40e20618103e81c40830207d0388186040fe061020c081fc0e2041,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1ce0cf063821f3c1920c7043f3833c1920c7d7067832418fca0cd0648316000c105f02f01700b00504041820a1020c041820b9020e082e414204180830417a041c105e8284083820bd05c8106020c105f81070417e0a1020c041820bf050e082fc162041c105f82e4083820bf05e81070417e0bd050ff82fc1760afff06082fc13ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc17609fc105f82ec15f820bf05d82dff417a0ad04efe830417a09dfd06082f415b820bd0568277f41820bd05ae082f416a0adfd06082f4177820bd05d82770417a0bb056e082f41760b5ff07d82fc177f60bf05d82cefc1760b3055fd82f41760b3bd05d82cc1377e0bd05d82cfe41820b9054e082e4152099f906082e416b820b905a82a7e41820b905be082e416e099c105c82dc153820b905b82d7fc1ee0bf05be082fc1720b7f705b82cc12fee0bf05b82cefc16e0b304bdf82dc1660a7f705c82dc12fee0b905b82cefc1720b7059db82d4166033,0xbed0bbe0b8f0b600b310b020aab0a7b0a4b0a1c09ec09bd098e095e092f08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x7883a41a2071f107682c40e3e20ed06881c7c41da0e9038f883bc162071f107783440e30107883bc0e3e20ef07481c7c41de0ed038f883bc19e0afff07883bc15ffe0f1077833ffc1e20ef073ff83c41de0eb8083f41e20edf1076833415bfa0f107682b7f41e20ed066f883b41ca0adf1076839419bfa0f10768397c41da0eb056f883b41d60cdfd07883b41d70107c83c41d3e20e906482a7e41e20e9054fc83c41d20c9f10748394153f20f10748397c41d20e7054f883a41ce0c9f907883a41cfc20df06c8287f41c20dd04ef0837419a09dfd070837419bf20e106c8267841b20c904cfc83841b20c9f906c835c133c20d906b8267e41c20d906bf083641ae0c9f10708344123e20d10648247c41c20d1064f8834419a091f1070834419be20d10668327c41a20cf048f883841a20cff1068833c193e20d106783377c19e0c7047f7837c19e0c7df067832c18fda0dd0668317341960c5046f5833c19a0cbe9064831c113920c70628227a41920c7062e8833c1920c7,0xbc30b940b650b360b070ad80aa90a790a4a0a1b09ec09bd098e095f0930090008d108a208730844081507e607b707880759072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x6e8177640b3ae057d1028e7813f240938e047c5022df80fef407b7603bb901cdb80ded406b62031ad016d580aea40534e027a1010cf807e7403b3601b9900ccb805e440231e00f8d006c5802e240130e0078083c41c20c18083e41e20c18083f41e20c18083f41e20e18083f41f20f18083fc1e20c18083fc1e20e18083fc1f20f1ff07d83dc1dffa0f507682f7fc1fa0fb05dfc83d41b20b9f907b83a41b3f20f707a8367e41ee0f5074ff83dc1ae0b7ff07b839c16ffe0f907b82dffc1f20f706bff83e41ee0e7fd07a839416bf20f507282d7f41f20f505afe83e41ea0e58003c41dc0ec07403401610007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b00387883441620718083c41620718083c41a2071,0x993097e09690954093f092a0915090008eb08d608c108ac08970882086d08580843082e0819080407ef07da07c507b0079b07860771075c07470732071d070806d806a806780648061805e805b805880559052a04fb04cc049d046e043f041003e103b203830354032502f602c70298024101ea0194013d00e6008f006000300000) else (0x3e01580780165601cc059c00ac03000b2b00aa02cce0560138059980ac02600b3201580480165d02b007402cb605600d80595c0ac01700b2b815002e0145602a0058028fe05181fbf014607cf805181e380146060a302ae7028c09d980a302664028c091740a301d5b028c06d580a301654028c0519c09e027007ab813c02e00f56027805801efe04801f8021f809003e0043e01200780084801cc021c00900300042400aa010ce0480138021980900260043201200480085d0240074010b604800d80215c0900170042b012002c008540240050010a304800427812001e00857021405d46085f106082940e2041012f882cc14a0710198097660b2d980cb4a0a4d2809202081ff03ffe81f7ec0f7f2079f703bf781bfb40dbd606be9034f28197840c3be05f,0x92e08ff08dd08ae088c085d082e07ff07d007a107720743071406f206d006ae068c067706550633061105ef05cd05ab0589055a052b04fc04cd049e046f044d041e03fc03cd039e036f0340031102e202b3028402620233021101fc01b3016a0154013e0128011200fc00e700d200bd00a80093007e00690054003f002a00150000))) else (if page < 11 then (if page < 10 then (0xba03d00efa01d006dd0108077d00e806ec80e4033c8064013c806402f5403ba8077500ccb015802eb007802e5803401758034017b006802e700b801e7007801e7004801ee009003f16381f02377ec4358eb034ed7e2b5ff03e00fc078fc07c01f00f1fc0e003f0183f01c007c0307c03800f0060fe03f0157f00f8055f803c0157800c0055fe06701f809df00ce03c013b380e604ee0067018009d9c0550277f03300fc04ccc02a8133f019007c0247003200c0048c802a8123f817407e01d7e02e80f803af805d01e00757407301d7002e80c003aba02a80eb3817404e01d6602e809803afc05b01f006d6c05501b6702d809c036ba05b00e806dfc0ae03f00bbe015c0780175701cc05d5c0550176702b809c02ecc057013005d900ae02400bad815c0360177f02b00fc02c,0x96409430923090208e208c108a10881086d085a08470826080607e507c507a60786076607460727070f06f706df06c706af06800651062205f305c405a20580055e053c050d04de04bc048d046b043c041a03eb03bc039a036b033c030d02eb02bc029a026b023c020d01eb01bc018d015e012f010d00eb00bc008d005e002f0000) else (0x14a0a3bd04e82368413a08d9d04d823764172099d904c8226e4132089d90508266e4142099d904c825e6412e089b5042da8276d41333a099ab047822f2c11a08bab046822e3c11a08bc7053821f1c11e087a7047821e5c11e087c7044821e9c11208797044821e3c112087c5042d282163410b12085a3045d1821e2c10fcc067ec0e7ec0d602bf606f035ef033811fb81bc0cfd40ca045da065012e90328096d812c037ec0b604bbe05b00dfb02f816ef816c097ec0ba05bba05b025f702b811ef815c02fdc0be057b205700bf702c815ec815c08f7c0b2057ba055b2055e605be6057b6055f4072035e406a033,0x76907540732071006ee06cc06aa0688066606440622060005eb05d605c105ac058a056805460524050204e004be049c047a04580436041403ff03ea03d503c003ab03960381036d03590338031702f602d502b40293027202510230020f01ee01cd01ac018b016a01490128010700e600c500a40090007c00680054004000200000)) else (if page < 12 then (0x28c077024011c00d2803400c005202601200229c06e02f014009e04900f801fb01980c1058027011a08a04300e80590007083701ae0d00505a82bf80700315fc0ab0007e83d01d80dc05e6cc0760378003fc1e80e807002e00f006001b7503981c80a28003e41e80f106c02e01535406202f008e9406bb305d82d69c06e02f014009e04a003de01000790340154071d00b805802a41480888f017804001f00d005801d0007083601a00cf060827ef814009f04d025811dac0b604c025c10d4408a0430212d415fc16b7c0b005782a814c08ed982ec16fa505af403601a00c90630312bc1440910478213ec1d60cbef075832fec1de0ebed07582afbc1da0ebef073831fdc1de0e7ef074839f9418a0a5f50728297d41ca0c5e90728297d41d20e5eb051f3828f94147d60e5e7072fb835c12fae0c704bfb835c18fbe0d704bfb837c1afbe0d7063ec835c12fee0d906bec835c18fea0b905afa82d41676a0b3052de82d4167720b5059d9828eac1474e0a3,0xb8a0b4d0af60a920a1509cb099909810937091408a30874081d07ef07d907b6075f071506cc0675061e05d50599056a054504fc04d904c3047a043e041c03fa03d803b6039403720350032e030c02ea02c802a60284026f025a02450230021b01f901d701b501930171014f012d010b00e900c700a500830061003f002a00150000) else (0x1698aa81100388140052020008803b771ac67810201efd07603841a00cd0620232000fd07883b81c80d00580288108070aa804f017803f3c14409104782131186901c20a10488213d41e2075038f883b41cc0cd0516782bc14408f04257f05700bb1186cc16ba4050026407e03b017e8030415e0a205002441194409f048823c109bc0be051028013e09604882134a0f107483241580a20426941e2071e106e836419a0b4042554027807c01f6c05a02b00dba01c0e000fd07d03d01d80bcfa05f02f01760b204d7883841820850085380e206102f013c08c02f00767828813e08f0427f837c13f5fc19804cc8062828f841be0cfe106f827f7c19e09f8003841bc0cd0648283f01f00f507201d3f01ea0e405a01d2d40270130041010807ffc1be0cfff070837ed01380980426082d014209f0427083041680a10426082d01420910427c03d41c80b403a55400f804401fc20b4050827c109550014006e105a0284122084d983c4182041ee068033c1940c60477402c01520a60520223c41d40e9064828bc41da0e6056828a020e106081074a0ad054ff83c41de0e40517883bc1c80cf0516202d014f883bc1c80af0516081040620118003fc1820bc05b82c01520a0d28304083820b005181c40da04d,0xe850e120dfa0dd80d820d040cd20c960c4a0c1b0bdf0ba30b7e0b590b0f0ab90a7d0a1a09c309a00957092508f608de0894084b080f07ab076f074d0728070606e406c206a00656061a05de05920570054e051f04e304a7046b042f03fd03c1039c0360033002e7029e0262022601f601d30197015b013b00ff00d0006c00490000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x3480f0d201c3811bb41c0060dde0e00306b106b01580a9ac0d360ce02769d067013b2f832009188c16c036bf60ae0175f805600b2b51554120010afc0900086c83480c0d8869b02a57e2aad6a045021810800a003554043021000d55011408400572033018a044ba05b02d01675fc190048afe0ce02772032018bda0cc062d980ec06b6982800c004000f8076030014808300081a00be05b02c01440a004f825c122084b4050827c122084e105f02ec1680a204f82381090007883b81a00c90580288108070ee07202f816e0b0057828811c084ee05b82c015e0aa0476f02f816e0b4051028013e08e04276037019a0ca0620232aa00bc03e00fb4c02100f8046000ff07703901bc0be05b828be41e20b705802a414c088d805b82a414009904b0246000e106f03601a009dd983e01740b603c694138098d806803301920c604402137783c419a0c105001f00c005b020f303781ac0d0067832013608e043554027804401f7c0bc05d82c815409ad0058028012208e0465602a00e2041018e9415c0ac05400bb1186cc08203f00fda6030808403f5fc17403aee06082ec1600af047022fa01600a303c00a31102a0051a501680a6d300700310007c83d81d00d805c6903280a7a11c5c1ca06a0335f80fe07102b813c082037,0xec60eb00e9a0e680e430e110ddf0dba0d950d700d4b0d260cf40ccf0cac0c870c6f0c230bf10bbf0b900b610b3c0b170af50ad30ab10a3e0a2909ac0970090d089c082c07e30773072a06f806c60662060c05b6056c052f050c04b6044303d303a10358030f02d3029602570225020001aa016e01490126010100b7009600570000) else (if page < 15 then (0x38011e06000f00430417e0b4059827ffc1820bf05a02cffc17e0b405982bfa81740ae055822a880c4032013008bf00f7073035816dfc0f807b83981adf00e006c8358191f00d906b0320131740b605982b805d900a804c022410dcc0d6064031c10d820bf05a02cc15fcc0b6057029c10d960ba05602ae8804c0240117901680ac05401a00700317502a00d0038018a2815006801c00c5dc0a803400e0062f605401a00700314702a00d00380189783a80f406e03601ac09402a9783980ec06e034019c08c0268f81d00d806803281100491f06b01d80bc05802b811802d1104e017007802000e80680192f045012805401a007003001711045012805401a00700300171f045012805401a00700300171f043011804c016007002000fda8e82072e86072e8471707503980d4066e8470307503900d4064e8470307303900cc064ed60fe03f71637683900c96a013809800e0062d415fc13801cb5057f04c0062d30260031bb8d8a0d602b6ec362e9c339832009197c19804cd3865fd3867306601334d19cf2f188416c036c460ba01d65e311e72310df905a02b806802ebf60b401a6222fde222fc82d00697e8ba20a80145d305600b2fd174efd174415802cbf05d1b4c57f,0xe2a0dee0db20d760d3a0cfe0cc10c850c490c0d0bd10b950b590b1d0ae10aa50a760a4609f109b40977093a08fd08c0085c07f807a1073d06d90675061105ad05490524050c04c004740428040303d103920360032e030902d702bf028d02680250021e020601d401af0197017f0140011b010300d1009f007a0062003000180000) else (0x7d03b81d80eb06502abb01600ad05502901190007f83e81dc0de05f5f02e016e0b2053025bd817c0b805b82c812da00b0050024411c088d0058028012208c0447b02f81700b7059029bd01780b805a82c81490005f02e01600a00205c02c01520a60520223a01700b00548298149d80dc06803341940c4a301980ac048023801bb81bc0d0067831811ddc0de068033c18c08bec05e02c015a0aa0464c80e403a01b00d0067600a00488238118088de05f028013e09a0477702f81600af055023bb81600af055029811d90098048022410c008dc06803341940c40466802c01400910470233401600910470230111c80b405602a014a0a2ea05d02b015608a0154001f20f40740360171ec0ee074039c18c0a6fc07683a81c80cc0567702f81600af053023bb817c0b005782a814dbc0be050027c134096de05f028013e0960477402e01600a90530223d817c0b7059029812db00b8050026412c0888003841b80d80680282000e106f03701b00a08003841bc0d80680282000f907b03d01d00b88003f41f40ec06e02f2000e106f03701b00d08003841bc0dc0680283701780a004e8268119f40bc05d82c815409a8003fc1f40f606f02fa000fd07d03d01b80bc8003f41f40f407603730014209e04e02601210007c83d81e80e806c7a03b01d00e506202930017e0ba05b02b813dc80b40540294144024fa05f02ec1640aa04d7d02f81780bb05902aa000bc05c02c01400408002f81780b00500103b01780b00568290119780b005682a814808cec05e02c015a0aa0524041fc0fc07c0380181f00b905b02d0150098,0x1253120a11c11177112e10e5109c1053100a0fc10f770f2e0ee50e9c0e520e090dc00d770d2d0ce40c9b0c520c090bc00b770b2e0ae50a9c0a530a0909c00977092e08e5089c0853080a07c10778072e06e4069a0650060605bc0572052904e00496044c040203b9036f032602dd0294024b020201b8016e012500dc009300490000))) else (if page < 17 then (0x2f008003c81d80d005801c5e010007903b01d00d0038a0030010003e01c00c00417407a01f00f007503900d2f40fa03e01ec0d405a01d50018008001f00f0060020a0030010003e01e00e00417c04001f40f40740360172f808003e81e80d805c01e5f010007d03d01d00d803c9b01d807c03801b80c802d4006000f807803801800825c03e01800bc0540260074b80dc03e01800bc05400e9701b807c03001780a804d2e03700c005e02a013003a5806c01e00c005a02a0064b80dc03e01800bc04c00ea701b80bc050027811801d7e04001fc0f407603700fa9c06e02f014009e04a0075f80fe07a03b01b80bc03e9d01e807c03c01d80a80353a03d00f8076032015006a3c05e01f008003e01a00747807c02000f806802c00e88014004001100700300111002800c0040011007002220030010004401c00c0045200d0058028012408c044a401a00b005002481100114803401600a004902300223c05e01f008003e0160074780bc03e010007c034016bf02000fe076037017807d7e04001fc0f406e02f00fafc08003f81e80ec05e01f58010006102f01700a0020b002000c205e02e01600a16004001840bc05c02c0082c008003081780b00500105300d805c028013409400c88014006002000880380196004001840b80580280083b817c0b0057829810c0849b01d807c03801b809802d7607b01e00ee06602b00dbfc1ec0f1077038417dfe0f1070833c17c08ef706b82f814009f04d77038419e0c6048823bfc1f40f607883b81c3e20c9054828012208eff07083701a00c10507e83c41c20de06c0337401600a0048822c111e20e705782a815208ed0058028012208c043c001780b70580280081bc0d0067832818c08eee06f034019e0ca0637703781a00cf065023b2815409a0470230117d00d8068032418c0c4,0x14d2147b142413cd1376131f12c81271121a11c3116c111510be106710100fb90f620f0b0eb40e5d0e060daf0d580d010caa0c530bfc0ba50b4e0af70aa00a4909f2099b094408ed0896083f07e80791073a06e3068c063505de0588053104da0491044803ff03b6036d032402db02920249020001b7016d012400db009200490000) else (if page < 18 then (0x155011606e02f013c09a04901b809803e008aa811f04801b80a003e01800bc0400110075002200c0040014008203e018006402200e8003f81b80c205e02d814009a03e01d8082b00d803e01e00c005e02d015009804800ee106803241600ad051026412208f0424bc10007f03701780b605002780f801ddc0d006782f814409f047021009c01ef106803241880b005482881400910427f83f41f20f707703841680b305101fbb81d00c105b82c015e0a9047821005155025c06e01f00ec06002f014803bc41c20cf05a0288122084038813b7014008e03e01800bc040011003d54088014006002d010006402200ee406802d01600a5050024411c084d005a02c015a0a2050024411c010d006482d01600a2050024411c010ff07e83d01e20de05f02f0176071dc05e028013c07c027010007c00f0007703841a00cf05002380c004ed2050018008001f00dc06002000bde010007903b01a00c203700cf7034019e0a2050027c11c084f1077038419e0b4051027c1090007e03841b00d00660280139bc0be05b82d014409f0488212000e106f03401920b40500213b81bc0d0067833414408e0426802d015e0ad0510280122084ff05b82d014409f04882381099a0b4051028012208d0448213a11c0c1680a504201a80cc02d80036417c0b805a02c0108040bc02000f207603401600820378003fc1f20f407882dc1520788003841a00c105f027c11c01ea601b00b8050026803c017e20bc05002140e2041018d380dc05e028013c08c00bff078838419e0b7057823bc41920b805802a414c0998003c41c20de066828013bc20be05a027c1340960424001f20f407402fc16e0b3f107202d01620af0528213fc1f20f4070835c170078e106482e01520a004c825be41c20de0680304168084ff078838419e0a00470183c41c80b40588294122084a401c40ca058026812408de20e406082d01620a50424001fe0b705802a41400408003e41ec0f107083241710006082ec16e0b50580283b81bc0d0067826c12e08efd07883841ae0cd0500246000ff077037817c0b704dc001fe0ee05f028013e08ea701780a004f025011801d2803400e006002901300227403e01e00ec06402a00d5e010007903b01d00d0058,0x197518e8185b17d0174616bc163f15c1154414c7144a13cd135a12ea127b12081198112810b810480fd90f680ef70e930e300dcd0d690d060ca20c3f0bdc0b790b160ab00a4c09e80984092008c90873081c07c60770071906c3066c061605c0056a051404be0468041103bb0364030d02b60260020a01b3015c010500ae00570000) else (0x3fc1bc0d806b831816e099ddc6c50d2818409e03e018008003e011b4c0610208087771b14b4c11e02780f804001f0076ee362969823c05e01f008003e00e8003fc1c80de068033c14408ee807172aa053825c06e02f014009e03e017808003fd00e2e07f03780bff81dc0c005b02c015e0a604f023a000fe07c83901b00c905c02d8152088ddc6c503f81840bf7805b02000f206802a80a7661a507c03d41c974434a02c0145f010007d036015407988834a02c01469412002c01400434e838019c071028dd00d28278120021d285001800ae04000f806002e0148082c008003e81840b6050010007ed3050018008003e80f80600290105540a7019c0a004f01780ac04e00eaa814e09701b80d605002780f806002f0076b10b0053810006e03081500a004f010003b5881840be054027da60d985001800ae04000f806002e016808358850410007f037015007c02000f803b5885f813c08003f81d80dc04f01f5a60a0044018008002800f8060020008803b7c19e0c004081c6d30240082021d6217e08f02000fe06e02a00f804001f0074001fc0ec06e02f00f804001f00d003b5885f810007f03b01b80a804f01f5a8048010404201fd6205f02a013c03f0007c83841bc0d005a0280109a5039c001fa0e106f03401680a00424001c20de05a0280108071028813ed3050018008003c80f80760300105702b00e2041018dd00d28278082021b4c0558801c4092030014808002200eb4c1100388124060020008803ba083f00f9d041f0078b60540104072019ba21a505b02a0082039b4c11e088014007c037018008003e0110076942800fc06002d810003e01800b4041b30d284001fa0f907b03c41d80ea07403901c20d0067032418c0b105102100f8060cf06603241680b0056828814209104702201080108003fc1ec0e907383781b00d706002d01660a204f4001f20ec05f82f01680b305802b41440910420102000ff07e83e41e20b405102100fc07c03c01c40810007f83c41c80e106b82f81440a004f818003d11078830015c07101f00e006002f015008001d2006e02800f806002f016808002200e005cf02400a003e018009c04001f00d004400f2f04f02400a003e018008003e01a008801fc412007103780f005a02a010004401c00c,0x19ee1998191818e618731800179c16f516b6164615c81589153214f514c314791447140a13cb138c130e12aa123711c4113710aa106b0fde0f5e0eeb0e5e0e220df00d630ce60c730c340bf50b910b7b0b170aa60a3309f709b809a0093c08d608b1088c08500804077706f905ec054804a303fe035902c10229019f0115008a0000)))) else (if page < 22 then (if page < 20 then (0x311955036611e02f015007c02000f803ba11ac4aa814e07281b80bc054028013c01d0007f83e419e0be05a02cc15f88834a0e58003fc1f20ee06f02f81680b3d282b80ca02ead40ce04800bc01f88c36603a01b6b132f869429c0ce06603200dc05400f803b5881840be05400fc001fe0e406782f814408ed625d00d2858013c08003e81840a0020d625a60be03841ba0cd04001f40d805f02a01075896982c008003e81840a8050010007f58858029c0e004001b80a8050027808001dac4aa811e02f015007c037010007c01d5a815c090027803ebf024009e00fd6255408f01780a803e01d808003e00ece04f02400e205100f7f83f41f20f6072033c18e0a2fc05d010407a02dfc06602b80e206d0176cc34a0fc07a83939019e0cb05782a414e0a5d283901a00cf0608246aa047816c05e01f00ec04001f00769419c0ae04f003f58853c10007f037015007c02000f803b5881fc0be05400fdd00d2844013c09002800c005a020d28394058028d282b805c02c0146ee36285c410006e03081780a004f010003b81988c34a17e07202000fe07b03b81b80c805b01f007f5885f82c008003f81b80c205001f00835881680ac054c105e82b80fe07b03580bb5882000fe06e03081500a004f01f008001dbb8d8a05a02b5a60d985001800ac04000f806002c0148082d306cc2800c0054020007c03001680a004188834a065c805702400e2051017670320120071028e702b803e00fd283f41c80e106082f8161ac40fe05f02a013f771b14b4c06e02f00f805e029012808003e0110076941fa0e106f03401830007f03b01b80bc03e010007c02c00ed285001800ae054020007c030010007c01f5a815c09000f803eaa02b812001f007e5e0d282e808203d01469b06701fc0be01fad40ce048007c01f9c09003881540a30007e83e81d80e106682f3381980900388147c00e188834a11002800c00400110074001fe0fd07703901bc0be0515800fa06102f01600a0020,0x168a160a157d151914f414901460142113ef1362132312cc124c11b2113210a510250fe60fb40f340eeb0e880e4c0e030dc60d700d260cb30c760bf60bb70b440b140ad70a4a0996091608e4088e080107cf074206b506900647060b05dc05850546049f045503d8034d030e02cf02830244020501c901720136012100bb00570000) else (if page < 21 then (0xafe09e00f7f83c41c80e105f02d01660a2d2827803da507e83b01a00cd06202c01420910470233c41dc0e8068033c19a0c9058028811c0840386941e20e406782f815e0a20424001e20e406783341600a204201c2e8869406202f008e942000f907a03841820bf05c02cc1600ad0507c83d41e20e407083401820bf05a02cc15a0a5051028010807002000974a0fd07c03c41c80e1068030415a0a20500212e886942000e4070830417c0b00510280109ac4aa814e03701ac0bc054028013c01d74434a065e8470307201fc0de064017da60d284401e20e40588278108050024804401d88813c01ed006082f41600ad0548244118084f1077037819e0cd0648288109dc0de06783241440910425a605ada6020808403f88c366035e6040d62073bf61a5c0051d18102fe0d703d01780b805b025006b771b141ae05ad620d702d0152000ff07b03b81ac0beff07e83d01c20d605e01f35c1980cb055c001f60e106b0340141ac0cb04def8358137f60d604deb016f5817609f04df083741ac09dfd07083741adc20dd06b0337741ac09bdd06b032f7c1ba0d6fb06e835b5c17409c04d822ba81ae0cc065822b5819e0cb045ef8358197f80dd06b8330139fe0fd07d835bf01f60ea06b82ebec1ac0cbfb06f835bfc1f60d605dd8010006102f01540a14c03881ac0b80500268128019e00e004f0242d302400c2021d3a0ce03f817c0a9e0020ff07e83ec1ee0ee07082f81680b3,0x109c107710140ff10f660ecf0e6b0dfa0dbb0d230c3e0ba60b190a990a740a1b0981095c08ec08890833081b07e907c407b007980780076b075606f206c0068e064405ee05bf057505530531050f04fa04cb049c046d043e041c03fa03d803b6037a033e030f02ed02b1028202460224020201d30189012500f600c4008500700000) else (0x4001fe0fc07b03b81d40de06bc001fe0f60770378177a701980a20267f83b819e0c904001f00ba020e506c034019a0c90636c83480bf05edf82f416c0b4059f883a015a0a90530290111dc0e806f034019e0c9063031014408f04258012008003701840a003e010007c02000e8003c41dc0cf06683241600a204702100e355025c06e01f00c005e01b00b803bc41ca0dc06803341940c9c440a204800436286941fc0e002f807f4a0f1072033c12003a01b007c01f69823e0c004000f806002d012808002200ed283c41c80d006702b812208003f81900bc04e02080834a0fd07c03b81d80e9072037c1a00cf06402f01600a80508246020f107703b41be0d006782c015a0a80528284123ac4b4c11e02f015007c02000f803b1186942fc0e404001fc0f206e03201780a803e00fe941e20e4068027c123a507883901a00ce057024401ffc0ae02080fc03f97c1e20e407083301820bd05a0294140091047814409ffa0f1070834019a0ca0624001c20d006683241820b4058028814009104201200210007083401920b404f82136605102700e806de20ef068033c19a0c905102441080710246cc34a0f107203841a00cf06082c0108036c445a60d2850018008003e80f8060020c441a501880bc0233303f81bc0c8033017dd00d283901a00cf0510278108021d983800c003a01b69419e0c1059827fc41c80de06782941440910426002f41740b40560287401680b0054828813e0918003e41c20d005a027c1097003f81c40d8068028013c082030f1066828c11802ca303501980c9880aff550147980c8062eb12aa04781740b602f015007c02000f803b2f18843660ba05b6cc1fc0ba05b01fb480fd05e82d6000ff07e83d81dc0eb06f6b12aa05380dc05e02a014009e0490077883b81bc0cf064828811c084f106782d01520a2050024411c084a0030010007101f00ec05a020d3a55406702000fe07d038816c0a805002780f8060020008f703901960be05802bc14408e0426b10bf02000fe07d03c81b80bc05401f6230d981fc08203fee07203781a00cf051023810969825e0c0040014007c030010004401d0007f83c41dc0e1068030417c0a0,0x18c71863181917e71784173b170b16cf167915ef156414d91466141013de13921321129411e2111610710ffe0f570f0d0ea90e6d0db90d630cb10c5a0c1d0b930b080a880a4909ff098c094f091208af0866081007b90748070c06dd06c506ad068b05fe05bf0582055204fb047b041803a80344028302130193015400f100710000))) else (if page < 24 then (if page < 23 then (0x35806942000f10720304122061028e942000f9070837c1ac0d006683101234c036017c0b605002680334a0f1072038413e091d3a0f1072029412207f02f81534a0fe06702b80a004e01000474a0fe067030415c06e027008003e011d620fe07001c80be054e006702b812005101769423e06e032014406002f016808002200ee066220d283f815c05001000478186941fc0ce06082b80dc04e010007c023c0c1fc0e406702b80e406f0327883901a00cf052827f4a11e057027812005e02a00bb4a100070833c19a0a0d283c41c80e106783041597e02200fd076814009a02000880380117804001e40ec0680108066000f907b03a0132089d28278120061010eee362955009e04d025811f5886942fc16007f039010007d03701840bc020cbe160070033019008002f0140041c0c1fc0e403901bc0c804fd280ff660f803c00e806d698aa8110028010405a020008803b4a0f1072033413e091e846b12aa05841c80cc06402b810007f03e81e40c806102f01500a004f0176b12aa069429c0fe07202b812006402f01500a004fe846b12aa05381c807f03201500a004f00f803b4a10006082f81660b0057027f660fe05700fc03f6982c205e02800c004001f008803ad305840bc05001f00c004001f008f030d285f81e20e8072032418209003201840bc051027804381988c34a17e08083c41c80c103201780a804f00fe9d32f86941fc0f9078839018206102c8146c008003081780aa020d285f81c808003f81f40dc05e02880fafc08003f81f40ce05e02d80f803fbb8d8a06102f813f4a100072030417c0b00510280109e20ee072038419e0a504770331106941fc0c103700f805e02000f8047a086941f00f107203841a00c105682040ffac4b5011e02f015007c03b010007c01db30d283c41820be0580206e886941cbd041f80f804081c78186cc34a17e07e03e01c808003f81900bc03e017ecc34a0fe07c03801900ae051027812005e01700834a0f106782b81580910176941ca0ae0176941e20cf057028012202ee846b12aa05380dc06402a014009e01f0076942200ae04f014008203101700800234e08803c410207102f014009e020008803800f69834a11005702780a0030017008002200eff07e83d81e20ee06f035b2f838019805d02b4001fa0f907b03c41ca0d8ff077035c19e08a04001f00ba020,0x1aca1a5719d91982193818d2186e17f017a4175b16d0166a15dd1577152e14ca1480142913a91352130812cb127211d81165110c10f610b910460ffc0f070e600dc60d620d250cb20c3f0b7e0ad70a4a0a000982091108d20861080b077e06f10671061a05f505b6050f046a041303e3038c02ff028101e9015c010600c700700000) else (0xf107083701ae0c1048c001f20e807283601700b5e606b82ec16e0b5051028413e07903081740b3b20d2f4030416a0b005682a4111888aa80ec06082d4160011006802c0138881d00b8058029005e027003e902000be05a82c0081dc0be05802bc1540a204f8213110240021d80c105a82c015a0aa0466b107f03800be054cf06082dc1680a204f82132f1884366035cbc6210d982d76283f81c00ce02fcb80e206e02080ec05e02d0077b835c17c0ba050027c13808acbc6210d204001fe0ee070027c12206000f55407f83801a209102f815009da507883901a20c00570244041ac434a17e0a7039015c08002f014009e02ed284001dc0e405782a412205001800834a0ed072034019c0ae05482440f806e030015005c020fe07e02b81020410176942000f1072033c123a507c83c41da0e90726602b013608dd283040a00200086942000fd07c83c41c80c105f82c014007c03c6b132f869429c0f107203841a00ce06082c012208103701680a9a507202b80de04fd284001c80c105802b814008003701780a004f010007c01da507883901c20d00668304160091dde1a507883901c009104081fc081a507fff83c41c80cf052824758969823c0e001f008003e00ecbe10007883b81c80e105802940e0051008e5f07883b81bc0cf05281840a2011cbe5a6070033010004f01f008003e00ecbe5a60b0038019808002f0140041698220084028013408202f010004401dac4b4c11e02780f804001f0076c5070017c09e01fd283c41c80c1017807c01fac434a09004001840b0054028813404001f0076b10b002000c205c028008003f97c2c00e00660320100058028008003f4006001e407c03c018008358955034a11e02f01500a202000f803aaa04bc0dc05e028013c07c02000f803b4a0fe06702b812007e03080834a0c105f827f5896982c008003e81840a004f0107f83f41e20e406f02f8145a507f034015c09104001b809e041010003b5885380f607703701780a8050027803b5886cc34a11e02f015004001f00774131186942fc0f1072034019a0c905802000fe06e03201780a805100fe5f0d28380190080037015009e02000f803bb81d60e9068033c1920a504882269c06e03581780a004f007002f4a0f1072033c182091,0x19cc1983192c1895187f182917a9174316f916961671161b15dc15861554152214e3147f141c138f132912c5123811ba110810bf1075102b0ffc0fbf0f270e590e1c0d5d0cec0c790c630c1a0bb40b270ab40a3409c1094108db089c084507ab074506c5066e05ee056e050a04da0467041103860306029301ab011e00ae004a0000)) else (if page < 25 then (0x57828f841470007e83e81d80e106b02f2fc08003f81e80dc05701f6682f015a0a3e060a3bc05181f40db600a3037813ee00b005182000dc06c035014009a030ec05181f0059d00b005181a40cf7007402c014608003701a80a004d018009f2f0384142040d6211107002000fe05402800f804001f00765e05d00eb2f01fc07e01fb4c55406002000dc05001f00dc066030017808002355028206e02800f806002f01000472f9698afc11007083440a004f01800835882000e406e03081500a004f01f008003e00eb082000e406e03081780a805002780f804001f0076222bf82880695fc3660a201ad6b05a028b10028b1102b814402eba45a90515ab0515d02d3828ae9169c14409e00f5401a007003000a0037203501980c805a02b0153901a80cc06402a00d0038018b4056005001a9c0ce03901b80bc054027813409200ea701c80dc05e02d01500a004f00d805c01dfe0e104281a00bffe0f807883b81d60e106b6082140d1a40b005380c205e02b814009e04a010003a5006801c00dc060029008801eaa04400a004d01800a404001100762303f80fc03f0a031008fe83841a00cd042ff83f41e20ee06f02f816ffe0bf05a02cc13f4006002000e203e01b80a40410007f83b81cc0de05f02d016609f0476082c015e0ad0548217401680b0054824411c08402062205102172f85801e20e0068833c10005e028008364040b403a00d803400d97836603a01b6940fc03a01b6b0067013a000fd07d03e41d80e505e4001fe0f1077037819e0be048823a000ff07703781820be05d82de000ff07b03b818209fddc6c50bf02000fe06e02f00f8076037ee068033c1820a204f821009c01e,0x1333131e130912b2125b122c121411e511b61138110910cd104210100f830f5e0f2c0e850e120d920cf80c530c210bef0bca0bb20b800b5b0b430b1e0adf0a970a4209e009b2093408a9086d081707f5076a070606930661063f060305ad0571050d048f044603e303be033e032802ed02bb028b0266020f019e013a00f000700000) else (0x6ee36282f015c0a304001fc0fa06e030817808202f016803af014607f03e81ee020b0051803800f4601fc4456bd0066830416009d048823a000fd07d03b01760a3,0x2070146010a00cd00b800a0004a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1607 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3929 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x4000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000400800000001a0004002400000020000a00000004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3930 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3930 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3930 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3930 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3930 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3930 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3930 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3930 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3930 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3930 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3930 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3930 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3930 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3930 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3930 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3930 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3930 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3930 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3930 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3930 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3930 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3930 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3930 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<3930 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<3930 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 7, refAt (1600+i.val)<3930 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1607) : refAt i<3930 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_19 : i<1216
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
    · by_cases he19_22 : i<1408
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
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<3930, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1607) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3930, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1607
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18d006cc31c401b30c05006cc1fec01b306d3006cc1fc401b3042d006cc036402d302ef00b4c05a4045f04550117c222c045f028703de405a6149601698524805a605de016981f4805a618fa01698230805a600820169863a805a609ae0169833e805a609a601698390805a60e2e01698643805a614be016982bf805a6083a0169837e805a6154601698370805a618fe01698334805a600e6016982d5805a6084e016982d4805a607ce0169809e805a608a201698151805a605420169814e805a60ee601698317805a6103a0169811b82852027b0003009ec30bc027b0053042440366191200d98232803660ee200d98551803660dc200d98638803660da600d983f880366085a00d9863a8036609ae00d9833e8036609a600d98390803660e2e00d986438036614be00d985258036605ae00d9832380366081a00d983fd80366082600d98602803660afe00d9820e803660dfa00d9837f80366031200d9807c8036618e600d985248036618fe00d983348036600e600d9863e8036608c200d9810680366084e00d982d3803660b0a00d9817a803660f2200d983168036600a600d980eb803660fde00d98337803660c7200d9843680366082200d981cf80366074a00d9806c804f608aa013d861781a3a01f30c75007cc135c01f3067d007cc134c01f30721007cc1c5c01f30c87007cc297c01f30a4b007cc1dc401f302d7007cc191c01f30c89007cc292401f3057f007cc107401f306fd007cc2a8c01f306e1007cc31fc01f30669007cc01cc01f30c7d007cc118401f3020d007cc117c01f30aa5007cc1c5401f3071d007cc1b8c01f306ff007cc0fb401f302eb007cc0ba401f30231007cc05a401f3040d007cc061c01f30c71007cc05ec01f30175007cc222401f30c05007cc1fec01f306d3007cc2a9c01f30413007cc08a401f3042d007cc010401f30791007cc03e4027b00e3009ec075c027b00e1009ec21b4027b086f009ec06c4027b0141009ec118c027b09b1009ec0e7c027b013d0117c1154045f00930228405a618ea0169826b805a60cfa01698269805a60e420169838b805a6190e0169852f805a61496016983b8805a605ae01698118805a61492016982bf805a6083a0169837e805a6154601698370805a618fe01698334805a600e6016980b4808be045e085c8118c292404630a4b0118c0ba404630c750118c135c0463067d0118c134c046307210118c1c5c04630c870118c297c04630aa30118c1b8404630c7f0118c19a4046305810118c109c046305850118c031c046300c10118c1154046304570118c1fe404630231015ac0ad406ff02b10317408be1492022f8525808be05d2022f8175808be18ea022f826b808be0cfa022f8269808be0e42022f838b808be190e022f852f808be05ae022f8323808be1912022f8551808be0dc2022f863f808be0cd2022f82bf808be083a022f837e808be0dfe022f82c0808be0a7e022f8213808be0b0a022f8025808be09ba022f8024808be17e6022f822a808be08a2022f81b8808be06fe022f8603808be0ff2022f8118808be0fd6022f81a6808be1112022f8349808be0fa6022f81178210617be0841852e8114a02d30a4900b4c292c02d302e900b4c0fb402d3077100b4c322402d30aa300b4c1b8402d30c7f00b4c19a402d3057f00b4c107402d306fd00b4c31f402d3046100b4c083402d30c7500b4c135c02d3045f00b4c2a9402d3071500b4c1c7402d306e300b4c018402d3011100b4c076c02d3079100b4c10b402d307f100b4c117402d3012100b4c2cac02d305e100b4c03d402d3064b00b4c26c402d300f700b4c050402d3052700b4c041402d3086f00b4c05a4154d07f1863a81fc609ae07f1833e81fc609a607f1839081fc60e2e07f1864381fc614be07f1852581fc605ae07f1832381fc60afe07f1820e81fc60dfe07f181b481fc604520c08809ec31f4027b0461009ec15fc027b041d009ec1bf4027b06ff009ec1604027b07e9009ec1fac027b0407009ec0d34027b034b009ec0f14027b0459009ec118c027b0131009ec04f40fe300f1042041e461492079182bf81e46083a0791837e81e4615460791837081e4618fe0791833481e4600e60791863e81e4608c2079182c081e46026a0791802081e461092079181e281e460006079183f58114201eb0aa3007ac1b8401eb0c7f007ac19a401eb0c7d007ac118401eb057f007ac107401eb06fd007ac03d40c950771863a81dc609ae0771833e81dc609a60771839081dc60e2e0771864381dc614be0771852481dc60afe0771820e81dc60dfa0771855181dc60dc20771863f81dc60cd20771803981dc618fa0771823081dc6041a0771822f81dc6154a0771838a81dc60e3a0771837181dc61496077182c181dc60b0a0771823381dc602fe0771806681dc612d60771864581dc605ba0771817481dc60b420771842e81dc603ca0771841c81dc60826077180e481dc603960771852281dc608ae0771851881e420b430aa302d0c1b840b430c7f02d0c19a40b430c7502d0c135c0b43067d02d0c134c0b43072102d0c1c5c0b43057f02d0c10740b4306ff02d0c16040b4305a902d0c16140b43004b02d0c01240b430bf302d0c11540b43045102d0c0d2c0b4307f102d0c1fe40b4305a103b84322e18fa0c8b82308322e18ea0c8b826b8322e08be0c8b85518322e0dc20c8b85528322e0e2a0c8b838e8322e0dc60c8b84b58322e18fe0c8b83348322e14920c8b80668322e0afe0c8b820e8322e0dfa0c8b80bf8322e00e60c8b81068322e0cfa0c8b82698322e0e420c8b838b8322e0dfe0c8b85258322e0b060c8b86458323610720c8d80f28323610ba0c8d80258323600920c8d86468323e08aa0c8f82288323e08a60c8f814b8323e0f0a0c8f81bc82fca191b057f0646c1074191b06fd0646c2a8c191b06e10646c31fc191b06690646c05fc191b0a490646c31f4191b04610646c0834191b0c750646c135c191b045f0646c2a94191b07150646c1c74191b06e30646c25ac1919) (ReplayFast.packedGroup 3 0xc75006ac135c01ab045f006ac2a9401ab0715006ac1c7401ab06e3006ac181401ab029b006ac114401ab0463006ac012401ab0165006ac05a401ab042d006ac1fc401ab045d006ac048401ab0b2b006ac068401ab01a7006ac26f401ab00d5042e405a6154601698370805a618fe01698334805a6009201698524805a60afe0169820e805a60dfa01698039805a618fa01698230805a6041a0169809a805a60006016980d0805a6034a0884806cc31d401b304d7006cc19f401b304d3006cc1c8401b30717006cc321c01b30a5f006cc292c01b30465006cc1dc401b302d7006cc191c01b30c89006cc15fc01b3041d006cc1bf401b306ff006cc2a8c01b306e1006cc292401b3040d006cc062401b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x165852580596024201658595805960bc20165807a805961362016580a0805960a4e0165841a8059601b6086e806ac292c01ab0a49006ac0bbc01ab03e9006ac036401ab0465006ac03e401ab0c73006ac1dc401ab0c89006ac15fc01ab041d006ac1bf401ab0aa3006ac1b8401ab0c7f006ac19a401ab0073006ac31f401ab0461006ac083401ab) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1658524805960afe0165820e805960dfa0165863e8059608c2016581068059618ea0165826b8059608be01658551805960dc201658552805960e2a0165838e805960dc6) (ReplayFast.packedGroup 0 0x59603b6016580888059602ae))))))
def a0 : List (Nat × Nat) := [(106,0x3f01720b7058028c01c007), (108,0x1f80b005181bc01c007), (122,0x53814605e02b813c01c007), (124,0x17a0b005181f401c007), (158,0xd005001c00dc060029010004401c007), (178,0x97828c0fa06e036013c01c007), (280,0x5f02f414603f), (720,0x3f817c0b8058028c04e007), (952,0x1fc0b005181f401c007), (968,0x4401700b0051804401c007), (1016,0x10007f833c146091)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10500d2c104c034b0c81022b405a61492016982bf805a6083a0169837e805a6154601698370805a618fe01698334805a600e60169863e805a608c2016982d4805a60fe2016980b2805a6085a01698207805a600820169847281d3a02cb0c7500b2c135c02cb067d00b2c134c02cb072100b2c1c5c02cb0c8700b2c297c02cb057f00b2c107402cb06ff00b2c292c02cb03690602403de154600f78370803de18fe00f78334803de18fa00f78230803de18ea00f7826b803de08be00f78552803de0e2a00f7838e803de0dc600f782bf803de083a00f7837e803de165600f7807b8192a020b0a490082c15fc020b041d0082c1bf4020b0c7d0082c1184020b020d0082c31d4020b04d70082c117c020b0aa30082c1b84020b0aa50082c1c54020b071d0082c1b8c020b096b0082c20e4020b083b0082c074c020b01bb04d8403e618ea00f9826b803e60cfa00f98269803e60e4200f9838b803e6190e00f9852f803e6149200f982bf803e6083a00f9837e803e618fa00f98230803e6041a00f9822f803e6154600f98370803e6154a00f9838a803e60e3a00f98371803e6149600f9816b803e6059200f98167803e608ce00f98349803e608aa00f984b58300a01eb0c75007ac135c01eb067d007ac134c01eb0721007ac1c5c01eb0c87007ac297c01eb0a49007ac15fc01eb041d007ac1bf401eb0aa3007ac1b8401eb0c7f007ac19a401eb0073007ac31f401eb0461007ac1bfc01eb0a4b007ac109c01eb0585007ac0fe401eb0121007ac065c01eb0131007ac04ac01eb0135007ac1b4c01eb06d5007ac191401eb042d007ac08e401eb0229007ac205c01eb07f5007ac320c01eb0451007ac0f1401eb0215007ac221401eb062f007ac0fa401eb009d007ac0aec01eb07ef007ac0e5408c500d9863a8036609ae00d9833e8036609a600d98390803660e2e00d986438036614be00d98551803660dc200d9863f803660cd200d982bf80366083a00d9837e803660dfe00d98525803660b0200d9802580366009200d9822a8036608a200d9816780366052e00d982d0803660fd200d983238036606e20c248056c0344015b00d50056c31d4015b04d70056c19f4015b04d30056c1c84015b07170056c321c015b0a5f0056c2924015b057f0056c1074015b06fd0056c2a8c015b06e10056c31fc015b06690056c01cc015b0c7d0056c1184015b020d0056c117c015b0aa50056c1c54015b071d0056c1b8c015b0a4b0056c160c015b05850056c2174015b01a70056c0794015b01a10056c101c015b0c6b0056c03e4015b0aa70056c02b401b30467006cc25ac01b30839006cc073c01b301d1006cc291401b30457006cc28c401b302c9006cc0adc0d3d00ad8524802b60afe00ad820e802b60dfa00ad863e802b608c200ad8106802b6154600ad8370802b618fe00ad8334802b600e600ad8068802b601aa00ad842e802b6034e00ad80d0802b6080e00ad8635802b601f200ad8553802b6022200ad8644802b618ea00ad826b802b60cfa00ad8269802b60e4200ad838b802b6190e00ad852f802b608be00ad8552802b60e2a00ad838e802b60dc600ad837f802b6149600ad82a0802b60c8e00ad816b802b6015a00d983d0803660ff600d9806c803d606d200f58175803d6058200f5815b803d608ba00f585ee803d6165600f5807a81ca2015b01570056c0354015b0aa30056c1b84015b0c7f0056c19a4015b0a490056c15fc015b041d0056c1bf4015b0c7d0056c1184015b020d0056c31d4015b04d70056c117c015b0aa50056c1c54015b071d0056c1b8c015b0a4b0056c16ac015b04130056c285c015b03ad0056c2914015b06930056c016c015b00ad0082c1d44020b00db0082c1484020b051d041a403e6080e00f982bf803e6083a00f9837e803e60d0a00f980af81a3a015b00ad007cc2a8c01f306e1007cc31fc01f30669007cc16ac01f3005b007cc214c01f3052903a84036618ea00d9826b803660cfa00d98269803660e4200d9838b80366190e00d9852f80366149600d9816b803660c8e00d98524803660afe00d9820e803660dfa00d9863e8036608c200d9810680366154600d983708036618fe00d983348036600e600d980688036601aa00d9842e80366034e00d980d080366080e00d9863580366022200d9820a80366191200d9822f80366154a00d9838a803660e3a00d98371803660dfe00d982c1803660b0a00d983fd803660f1e00d981b78036606d200d98349803660f0a00d986368036608ba00d9802a80366016200d98595803660bc200d9847b8036601ea00d9829580366136200d9808282a9a01ab0aa3006ac1b8401ab0c7f006ac19a401ab0a49006ac160c01ab0585006ac0fbc01ab00cd006ac030401ab0231006ac119c01ab0457006ac0eb40f1d00d186448034618ea00d1826b803460cfa00d18269803460e4200d1838b80346190e00d1852f80346149200d182bf80346083a00d1837e80346154600d183708034618fe00d183348034600e600d1863e8034608c200d18106803460dfe00d1852580346084e00d182d3803460b0a00d18232803460ee200d1816b8034601f200d186398034601b200d1806a8034605ea00d1811c803460c5a00d18216803460fde00d1809a803460f2200d183378034600c200d180d18034603ae00d1831c80346034200d1820880346080e00d18635803460d1e00d185f9803460d0a00d1842e8034610c200d185538034601a20165829b821b201ab00d9006ac119401ab00f9006ac31cc01ab0771006ac322401ab0c75006ac135c01ab067d006ac134c01ab0721006ac1c5c01ab0c87006ac297c01ab0a49006ac15fc01ab041d006ac1bf401ab0aa3006ac1b8401ab0c7f006ac19a401ab0073006ac31f401ab0461006ac1bfc01ab0a4b006ac0fa401ab00d500b2c115402cb00c700b2c012c02cb085d00b2c018402cb009100b2c059402d306d300b4c0da402d307f100b4c301402d3042d00b4c103c02d3013500b4c010402d3084900b4c136c1049) (ReplayFast.packedGroup 3 0x7fb0056c10b4015b040f0056c1154015b0a170056c0eb4015b00410056c0e74015b06930056c118c015b00970056c0244015b08670056c0154015b04530056c0d7c18d90091803080246012200ad8424802b609b608248032c034400cb00d90032c035400cb04150032c322400cb0a490032c15fc00cb041d0032c1bf400cb0aa30032c1b8400cb0c7f0032c19a400cb00730032c31f400cb04610032c083400cb0c750032c135c00cb045f0032c2a9400cb07150032c1c7400cb06e30032c1bfc00cb085d0032c0194015b01110056c0794015b00f50056c02b401ef040b007bc064401ef0c6d007bc059c01ef016b007bc2a9c01ef00f700d2c1b4c034b016900d2c119c034b096b00d2c20e4034b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc870032c297c00cb0a490032c15fc00cb041d0032c1bf400cb0aa30032c1b8400cb0c7f0032c19a400cb00730032c31f400cb04610032c1bfc00cb0a4b0032c322400cb00d10032c105400cb00d50032c036400cb00650056c1034015b018d0056c31c4015b017f0056c1b4c015b04670056c18f4015b02d70056c1fc4015b01650056c3094015b) (ReplayFast.packedGroup 0 0xcb0c750032c135c00cb067d0032c134c00cb07210032c1c5c00cb))))
def a1 : List (Nat × Nat) := [(50,0x58028c01c007), (72,0x9781d80a003e01c00dc060026010004401c007), (124,0x17e05f828c0dc03e), (130,0x5f814607f037019c07c03b), (180,0x9784001fe0cf05181b80d006702800f804c007)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f85248007e019a001f82bf8007e083a001f837e8007e02fe001f829f8007e0a82001f82138007e18ea001f826b8007e0cfa001f82698007e0e42001f838b8007e190a001f800d8007e0dbe001f86438007e14be001f80398007e18fa001f82308007e041a001f837f8007e1496001f82c08007e04fa001f811c8007e0452001f800f8011e0d260047802c8011e00860047816f8011e059e0047807c8011e08aa004780f88011e03ca004784318011e008e005382288014e102e005383f48014e08b2005382038014e0696005382318014e03720053809f822ea0087001f0021c15fc0087041d0021c1bfc00870a4b0021c09f400870c750021c135c0087067d0021c134c008707210021c1c5c00870c870021c297c008702390021c08a40087031b0021c1fd40087069d0021c18f4008706fd0021c15040087053f0021c109c008705a90021c1f64008707bb0021c15e400870a210021c15ac0087088f0021c175400870a290021c28e4008706a30021c18bc0087036f0021c0dcc008708090021c0a54008703050021c0bd4008707e70021c0ae41791001f82bf8007e083a001f837f8007e1496001f813e8007e18ea001f826b8007e0cfa001f82698007e0e42001f838b8007e190e001f852f8007e0472001f81148007e0636001f83fa8007e0d3a001f831e8007e0dfa001f82d58007e0a82001f829f8007e084e001f81648007e0fb2001f83dd8007e046e001f85188007e0ad6001f84478007e0b3e001f82ca8007e0c5e001f81b98007e06e2001f84048007e0562001f850f8007e0616001f817a8007e0b92001f814e81da200370aa3000dc1b8400370c7f000dc19a40037057f000dc1074003706fd000dc016c00370467000dc05fc0037005b000dc119c00370c75000dc135c0037067d000dc134c00370721000dc1c5c00370c87000dc297c00370aa3000dc1b8400370c7f000dc19a400370043000dc007c003706d3000dc18f40037057f000dc1074003706ff000dc292c0037001b0029c10b400a7027d0029c0c6c00a703cb0029c08e400a7069d0029c1bf400a705410029c14fc00a700650029c114c00a702270029c089400a700530056c115c015b05f90056c0b24015b036f0056c1f64015b088f03dd4016e1546005b83708016e18fe005b83348016e0086005b800f8016e0da6005b800d8016e085a005b82bf8016e083a005b837f8016e1496005b81db81fc200a7057f0029c107400a706fd0029c31f400a704610029c2a8c00a706e10029c31fc00a706690029c010c00a7001b0029c10b400a706ff0029c292c00a7027d0029c007c00a706d30029c0c6c00a703cb0029c31d400a704d70029c19f400a704d30029c1c8400a707170029c321c00a70a5f0029c08e400a7069d0029c019400a704530029c089c00a7045b0029c04ac00a706010029c014c00b7063d002dc137c00b70a49002dc01cc00b7020d002dc117c00b70aa5002dc1c5400b7071d002dc1b8c00b7096b002dc02b400b70863002dc016c01a30c6f0068c07bc01a300f90068c20e401a307d90068c1eec01a301cb0068c223c01a3036f0636402b618fa00ad8230802b618ea00ad826b802b608be00ad8551802b60dc200ad8552802b60e2a00ad838e802b60dc600ad84b5802b60afe00ad820e802b60dfa00ad863f802b60cd200ad8021802b6003600ad8216802b60dfe00ad8525802b604fa00ad800f802b60da600ad818d802b6079600ad833e802b609a600ad8390802b60e2e00ad8643802b614be00ad811c802b60d3a00ad8032802b608a600ad8113802b608b600ad8095802b60c0200ad8029802b6149200ad8039802b6041a00ad80d3802b603ca00ad8637802b603a208388032c014c00cb057f0032c107400cb06ff0032c292c00cb0aa30032c1b8400cb0c7f0032c19a400cb00430032c006c00cb042d0032c09f400cb001f0032c1b4c00cb031b0032c0f2c00cb0c750032c135c00cb067d0032c134c00cb07210032c1c5c00cb0c870032c297c00cb02390032c1a7400cb03c90032c137c00cb0a490032c1bf400cb00730032c0f8400cb00650056c1a4c015b00550056c02c4015b08630056c019c015b01e50056c217c015b01910056c064c015b016f0056c059c015b016b0056c1194015b0aa70056c0ef4015b01690056c041408cd006582bf80196083a0065837f80196149600658551801960dc20065863f801960cd200658021801960036006582168019604fa0065863a8019609ae0065833e8019609a600658390801960e2e006586438019614be0065811c8019607960065800f801960da60065818d801960fea0065831e801960d3a0065837e801960a7e00658213801960592006583ec801960f760065811b801961462006585e4801960466006582cf801960b2a00658447801960c5e006584048019606e6006581b8801960562006581858019605ea006582e480196053a07688029c31d400a704d70029c19f400a704d30029c1c8400a707170029c321c00a70a5f0029c2a8c00a706e10029c31fc00a706690029c010c00a7001f0029c1b4c00a7063d0029c292c00a7001b0029c10b400a702390029c0f2c00a70a490029c0fbc00a700c70029c030400a707d90029c1eec00a704550029c115c00a7023505184010e18ea0043826b8010e0cfa004382698010e0e420043838b8010e190e0043852f8010e1492004382bf8010e083a0043837e8010e1546004383708010e18fe004383348010e00e60043863e8010e08c20043837f8010e1496004380328010e0706004381bb8010e04ee0043813c8010e04fa004381708010e08a6004382288010e085a004380248010e00060043809a8010e0082004384248010e00a6004380308010e008600ad85ef802b610ba00ad822b802b6019a00ad8063802b608ce00ad822a802b60c8e0c068021c29240087057f0021c1074008706fd0021c2a8c008706e10021c31fc008706690021c01cc008706ff0021c06240087017b0021c05d4008705fd0021c010c154d) (ReplayFast.packedGroup 4 0xb70aa3002dc1b8400b70c7f002dc19a400b7053f002dc150400b70427002dc31d400b704d7002dc19f400b704d3002dc1c8400b70717002dc321400b7001b002dc1b7c00b70053002dc007c00b7045d002dc007400b7057f002dc107400b706fd002dc31f400b70461002dc048400b7045f002dc2a9400b70715002dc1c7400b706e3002dc25ac00b70a49002dc033400b7017f002dc321c00b70a5f002dc083400b70a4b002dc160c00b70585002dc016400b704eb002dc115c00b70857002dc0b2400b702b3002dc07ac00b7078f002dc104c10710053863e8014e08c20053863a8014e09ae0053822f8014e1546005383708014e154a0053838a8014e0e3a005383718014e12d60053863f8014e0cd2005385248014e019a005382bf8014e083a0053837e8014e02fe0053829f8014e0a82005382138014e0cfa005382698014e0e420053838b8014e190a0053800d8014e0dbe005380398014e041a005382168014e026a005380208014e0032005384838014e008e005384158014e02a6005380f08014e105e0053841a8014e10720053841d8014e0a3e00538289826c2008f053f0023c1504008f04270023c31d4008f04d70023c19f4008f04d30023c1c84008f07170023c3214008f001b0023c1b7c008f057f0023c1074008f06ff0023c2a8c008f06e10023c0f24008f00110023c2aa40c89001f85518007e0dc2001f863f8007e0cd2))
def a2 : List (Nat × Nat) := [(13,0x146007), (15,0x67828c12207f), (33,0x6782f8146091), (35,0x5180b002200d), (41,0x28c12007f), (45,0x56828c0fe02b)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4130029c301400a7040f0029c1bf400a70aa30029c1b8400a70c7f0029c19a400a701750029c05ec00a70aa70029c062400a701870029c292400a70c7d0029c118400a7020d0029c117c00a70aa50029c1c5400a7071d0029c1b8c00a70a0f0029c301c00a703ad0029c291400a7039d0029c115400a704650029c050400a704630029c025c00a701b10029c21f400a701df043840076003a0053800c8014e00ae0052800ec31d4003b04d7000ec19f4003b04d3000ec1c84003b0717000ec321c003b0a5f000ec292c003b001f000ec119c003b02d7000ec2a8c003b06e1000ec31fc003b0669000ec2924003b0581000ec160c003b0585000ec031c003b00c1000ec08c4003b0455000ec115c003b078f000ec283c003b0235000ec0e8c0f6d0019863a8006609ae0019833e8006609a600198390800660e2e001986438006614be0019852580066003e001982338006605ae0019829f800660a820019821380066190a0019800d800660dbe00198551800660dc20019863f800660cd20019800e800660032005b83698016e0086042c802bc018400af005d002bc31d400af04d7002bc19f400af04d3002bc1c8400af0717002bc321c00af0a5f002bc292c00af001f002bc119c00af02d7002bc14fc00af0541002bc109c00af0c85002bc006c00af06df002bc292400af057f002bc107400af06fd002bc2a8c00af06e1002bc31fc00af0669002bc01cc00af0c7d002bc118400af005b002bc015c00cb06d30032c010c00cb042d0032c010400cb000f04154015e00ba0057802d8015e034e0057802b801960222006580338019602ae0065829f801960a82006582138019618ea0065826b801960cfa00658269801960e420065838b80196190a0065800d801960dbe00658524801960afe0065820e801960dfa00658551801960dc20065863f801960cd2006580398019618fa0065823080196041a0065822f80196154a0065838a801960e3a00658371801961496006585958019611620065842b801961706006580838019609ce006584d8801960a220065807980196105e006585538019601b6006580b58217a00bb0c75002ec135c00bb067d002ec134c00bb0721002ec1c5c00bb0c87002ec297c00bb0a4b002ec007c00bb0467002ec0b5c00bb0c7d002ec118400bb057f002ec107400bb06fd002ec2a8c00bb06e1002ec048400bb0135002ec1b4c00bb004302164016e1546005b83708016e034e005b802b8016e08a6005b802d801760d26005d82bf80176083a005d837f801761496005d813b8017600c2005d8524801760dfa005d863f801760cd2005d80398017618fa005d82308017600ba006581f680196057e006582328019600ca00ad8322802b6155200ad81e4802b6044e00ad8216802b60082082a8032c076c00cb01a70032c292400cb057f0032c107400cb06fd0032c2a8c00cb06e10032c31fc00cb06690032c01cc00cb0c7d0032c118400cb020d0032c292c00cb06010032c31bc00cb01430032c073410dd005d82bf80176083a005d837f801761496005d813b80176034e005d8085801760a7e005d82a080176084e005d863a8017609ae005d833e8017609a6005d8390801760e2e005d8642801760036005d836f801761492005d837e801761546005d83708017618fe005d83348017600e6005d863e8017608c2005d8106801760b06005d83c3801760f0a005d863b801760792005d82058017606be005d822d8017608ca005d8637801760286005d80818282a00b7057f002dc107400b706ff002dc292c00b70277002dc31d400b704d7002dc19f400b704d3002dc1c8400b70717002dc321c00b70a5f002dc007c00b70467002dc0b5c00b7053f002dc150400b70427002dc321400b7001b002dc1b7c00b7045f002dc2a8c00b706e1002dc2a9400b70715002dc1c7400b706e3002dc160c00b70585002dc0acc00b7078f002dc1a7c00b70787002dc31dc00b70a35002dc0f4c00b703c9002dc116c00b70a45002dc04040e8d0057829f8015e0a82005782138015e18ea0057826b8015e0cfa005782698015e0e420057838b8015e190a0057800d8015e0dbe005785248015e0afe0057820e8015e0dfa005785518015e0dc20057863f8015e0cd2005780398015e18fa005782308015e041a0057837f8015e1496005782c18015e00b20057802b8016e00ba005b822b8016e08a6005b81598016e04ee005b83c28016e18ee005b82058016e08b6005b8095831ba00a70c750029c135c00a7067d0029c134c00a707210029c1c5c00a70c870029c297c00a70a4b0029c007c00a704670029c0b5c00a7053f0029c150400a704270029c321400a7001b0029c1b7c00a70a490029c15fc00a7041d0029c1bf400a70aa30029c1b8400a70c7f0029c19a400a700730029c31f400a704610029c083400a706ff0029c160c00a705850029c219400a7085d0029c016400a704eb0029c139400a700570029c017400a704570029c114c00a702b30029c09dc00a7078f0029c1e1400a70c770029c0eb400a7040b0029c0de400a7045b0029c119400a7012b0029c31a400a701430029c06b41059001f829f8007e0a82001f82138007e18ea001f826b8007e0cfa001f82698007e0e42001f838b8007e190a001f800d8007e0dbe001f85248007e0afe001f820e8007e0dfa001f85518007e0dc2001f863f8007e0cd2001f80398007e02fe001f80668007e00a6001f800f8016e08ba005b800e8016e00ca005b84328016e00ae005b802d8114a00cb0aa30032c1b8400cb0c7f0032c19a400cb053f0032c150400cb04270032c31d400cb04d70032c19f400cb04d30032c1c8400cb07170032c321400cb001b0032c1b7c00cb00530032c007c00cb045d0032c007400cb057f0032c107400cb06fd0032c31f400cb04610032c048400cb045f0032c2a9400cb07150032c1c7400cb06e30032c25ac00cb0a490032c033400cb017f0032c083400cb01110032c079400cb08f30032c22c400cb083b0032c146c1361) (ReplayFast.packedGroup 3 0xaa5001bc1c54006f071d001bc1b8c006f05ab001bc2914006f0a15001bc00dc00af0415002bc2c0400af0745002bc148410690047863a8011e09ae0047833e8011e09a6004783908011e0e2e004786438011e14be004785258011e003e004782338011e05ae004785518011e0dc2004782bf8011e083a0047837e8011e18fe004783348011e003a004780c08011e0da6004780218011e085a0047829f8011e0a82004782138011e190a0047800d8011e0dbe004780078011a00a7057f0029c107400a706ff0029c292c00a7001f0029c119c00a703b70029c31d400a704d70029c19f400a704d30029c1c8400a707170029c321c00a70a5f0029c0b5c00a706470029c007400a7040d0029c1fec00a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa4b001bc007c006f0467001bc0b5c006f001d001bc0604006f06d3001bc010c006f042d001bc31f4006f0461001bc0104006f005d001bc011c006f082b001bc054c006f053f001bc1504006f0427001bc3214006f001b001bc1b7c006f0053001bc1a4c006f0059001bc1bfc006f03b7001bc191c006f040d001bc1fec006f020d001bc117c006f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x57f001bc1074006f06fd001bc2a8c006f06e1001bc31fc006f0669001bc01cc006f0c75001bc135c006f067d001bc134c006f0721001bc1c5c006f0c87001bc297c006f) (ReplayFast.packedGroup 0 0x6f0019001bc2924006f))))))
def a3 : List (Nat × Nat) := [(12,0x14600f), (14,0x14606e), (15,0x14607f), (27,0x1ae0a3), (35,0x14600d), (41,0x1760a3), (46,0x146051)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe30083c1b94020f07170083c1c3c020f06f50083c19f4020f04d70083c194c020f06fd0083c01cc020f00630083c2194020f03df0083c295c020f0c470083c1bfc020f01e30083c18c4020f03c10083c12f4020f02010083c20ec020f08390083c06fc020f071b0083c0414020f0c630083c2f7c020f01cb0083c1c14020f09210083c0ae4020f035f063d4041604fe0105815881e8a01f70137007dc04c401f7020d0417403c6069a00f181c8803c6100200f1818681b3a01db02a103da4005e003e0017801b8005e003a0017800c8005e0c820017825c8005e0e7a0017837a8005e0cfa0017826b8005e09b2001783418005e0da2001783928005e1406001781388005e07820017801c8005e01f6001783698005e0dc20017838b8005e0c7e0017852f8005e18320017850d8005e144a001780828005e047a001783318005e0b8e001783fa8005e0f66001781e28005e07fa0017800b803b6108600ed860a803b601da00f185f1803c611820afa800bc00dc002f001f000bc2894002f0a03000bc0f04002f0717000bc1904002f063f000bc297c002f06d3000bc1b84002f0039000bc1c94002f04b9000bc1cf4002f06f5000bc19f4002f04d7000bc1364002f0683000bc1b44002f0a1b000bc0414002f023d000bc1ecc002f04b5000bc1bdc002f0a11000bc18c4002f04bd000bc3184002f0401000bc03c4002d0105800c80416003e0105864280416131e010585728041610560105842480416079201058002804160fa201058310804160022071e800bc0064002f0037000bc1904002f04b5000bc1bd4002f06f7000bc28dc002f0a11000bc2894002f0a1b000bc280c002f0271000bc0f04002f008f000bc1c5c002f063f000bc297c002f0631000bc12f4002f0c61000bc3064002f0401000bc0cf4002f00170082c0bd4020b03e90082c15dc020b076d0082c0a6c020b029f0082c1254020b01050083c06fc020f002d0083c0f2c020f08250083c0f6c0f810017800f8005e003a0017800c8005e07fa001783688005e0e4a001785018005e04e2001781e08005e01ca0017801c8005e0386001786308005e0e2e0017860c8005e0dfa001781f68005e01c20017800b8041e020e0109831780426066a0109848f80426036e0109845d8042611020109804e804260e360109833780426036201098346804260d7e010984908042611d6010981bc81e72020f03ed0083c0ac4020f049d0083c041c02130a9904904041e03c6010780ec8041e01f6010780e58041e106e010784368041e0a360107829782112002f0019000bc007c002f0c85000bc0af4002f057d000bc11dc002f0663000bc1f44002f098f000bc2b94002f071f000bc005c10550105800c804161406010581388041601ca0105801c8041605ea010581f4804160aee01058070804160c5e010583b6804160f4a010581d5804160792010583cf8041610560105849080416087a0105805d80416017e01058462804160e1a06ea8078c187401e303fd0078c1b4c01e306e10078c194c01e304d90078c30cc01e306fd0078c078c01e301c30078c0b1c01e30af50078c0b3401e3049d0078c125401e301bf0078c00b401e308bb0078c20dc01e3074b0078c247c01e301cb0078c0fcc01e300f10082c2484020b06dd0082c1eac020b079f0082c0de4020b03510082c0e9c020b073b0082c09440f8901018269804060cfa010185278040609ae0101837c804060ca601018318804060c820101839f804060e6a010180be81bca01f306e1007cc0c9c01f3031f007cc0c8c01f306e7007cc1c8c01f306f1007cc20ac01f30849007cc004401f300050310403de003200f785dc803de0dfe00f7837e803de031a00f780c5803de008600f78417803de07fe00f781fe803de026e00f7809c803de0de200f7848f803de069200f781cd803de0f8e00f782f5803de0cde00f7831b803de06a207aa807ac007c01eb0927007ac1c9401eb04af007ac12b401eb09e50269403ce04f200f38108803ce049a00f3814b81ee201df001d0077c2ee401df06fd0077c284401df0a230077c1b2401df0c150077c319c01df04210077c2f8c01df0a9d0077c28ec01df07b10077c1dec01df03850077c22f401df028504104036e149e00db839e8036e02a600db80298036e177200db837e8036e021a00db85018036e129a00db86188036e129e00db84178036e021200db80bc8036e07fa00db809c8036e0e7600db83418036e016e091e806cc00e401b30153006cc00cc01b30147006cc176c01b305150417403560a8a00d582a4803560fa200d581bd81ae201a308890068c154c0f7900cd81db83012018f001d0063c103c018f03a10063c22ec0e3500c1818e82b9a016f0bb9005bc1bf4016f03b3005bc0cfc016f039b005bc1a1c016f0799005bc19bc016f058f031b402b6016e00ad80d9821b200cf01790033c05cc1881006581f881dd200bb036900204016e003e005b81f98016e01de005b83928016e063a0af6802bc05b400af00ff04164014e0a1600538286820a2008f0a030023c0da415f10043841a8010e0a1e08288020c0c54008308070020c155c10090037838e8007e0e2a001d800c8313a00370c49000cc15fc00330427000cc14fc00330541000cc2a8c00330a49000cc292c0033041d000cc1b84003306ff000cc1bf400330c75000cc135c0033067d000cc134c00330721000cc1c5c00330c7d000cc11840033020d000cc31fc00330669000cc01cc00330c85000cc321c00330a5f000cc006c003306df000cc007c00330467000cc0edc00330647000cc0b5c0033005d000cc0064003b001d001bc1034006f0187001bc0604006f07fb001bc1b4c006f0413001bc010c006f042d001bc0104006f0053001bc1a4c006f0059001bc011c006f082b001bc075c006f0037002bc284c00af0a23002bc285c00af0465002bc02d400af086f002bc240400af0143002bc114c00af0645002bc09dc00af0361002bc0c5400af07e7002bc0e4400af0807002bc0c0c0c85) (ReplayFast.packedGroup 3 0x13b83b6804ee074e013b8372804ee0752013b8210804ee0bc6013b82c5804ee0f2a013b83cb804ee04e6013b81ad804ee0ec207d4809bc051c026f013b04174004e1056001384718004e002607308007c003c1055012181688048607420a408085c172c021706ff0085c1bf40217037d0085c0de40217023f03f44042600320109800e8042617c60109860a804260b960109837e8042600e6010981f2804260e2e0109862a804260dc2010983878042614ae01098623804260dfe0109842e8042611d2010985ef8042607b601098346804260e0a0109813c80426047e010983c28042606f207e88083c0064020f00370083c0074020f0a370083c2844020f04010083c172c020f06f30083c1c84020f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x13b82e9804ee0ab2013b8513804ee1426013b8463804ee14b2013b8550804ee150a013b82e5804ee076a013b840c804ee103e013b844e804ee0f52013b8149804ee047a) (ReplayFast.packedGroup 0 0x13b800c804ee0ad2013b8339804ee1036013b8193804ee0c82013b8402804ee143a))))
def a4 : List (Nat × Nat) := [(7,0x88014006002d010004401c00b), (9,0x16a0aa811004e02600a0030016808002200e), (11,0x1d04d3865e0d2047c1dc0e106f83581a00c806082bc10006c03501a00cc0650280138060020), (12,0xa3), (13,0x5ab), (14,0x620), (15,0x672), (27,0x69a), (32,0x3c41dc0de0678334194087), (33,0x58010006102e015c0a0020), (35,0x3fc19e0c904001f00ba020), (41,0x2c008003081540a0020), (43,0x14c03e81c40b8050027813401800b), (45,0x34e03c41ca0d8066819c09e047), (46,0x3fc1e20de0678334194087), (50,0xa20190098045), (51,0x3901c40de06402d01580a804f), (86,0xbe02000fa07a0360194076035), (91,0x3fc1f80f9078839c1c80d8), (96,0x1e20e506e03341940c9), (99,0xcbc17807f83dc1ce08003c81a00b0041), (102,0x1fe0f607883b818209f), (104,0x10007f83b81bc0be050027c134087), (106,0x1e20dc066832810a071), (108,0x222080030815c0a003b010007c01c00b), (109,0x1d04e2e6b108883fc1f80ea04001840ae050027808001c00b), (118,0x3601820a9050026412c088), (119,0x19782000ff07d83c41dc0e106b02e8108040), (120,0x2000f107703741b00d006483181600a9), (121,0x3c41d00c906082dc152087), (122,0xb4c16007e0380190080028012004001f), (123,0x3a0997c2c010007f83e81ee0e405e02e016806f03081780ae020), (124,0xcbe57e08803c41c20d102800c004000e), (125,0xb001c40c205e02b8124082020), (128,0x69d06f81c40de060), (130,0x3e81820bb05b82d415409a), (131,0x11f070837c1ac0ce05a81b80ae04e02080f805e00e), (132,0x32f04b81820bc05c02d415406e01f00ec05e00e), (133,0x1da0b805a82b41520a6), (144,0x4001fe0ee07383581820b7), (155,0xb002000c2057028008003e019), (157,0x3fc1e20ee070835819e0b504f0260122060)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x181833e8060609ae01818329806060e7e018182f9806060782018183d5806060f3a0181815d80606058201818337806060c56018183178060612620181840a806060bee018183d980606066a01818320806060c7e0181839a806060dee018181fe80606123e018183698060614fe0181861580606036e018184a38060603e2088080bfc30a40c99017b837e805ee070e017b85fc805ee0b5a0966809ac0064026b03c1009ac309c026b0337009ac0d74026b013500bdc05ec02ff06fd00bfc0e1c02ff038b00bfc107402ff0bf900bfc16dc02ff05af00bfc108402ff05eb00bfc05d402ff05c300bfc0afc02ff0acb00bfc19740da1017b81e0805ee184e017b819b805ee06ba017b809a805ee0cb6017b80bd805fe0dce017f811e805fe17fe017f83d9805fe1436017f8508805fe1596017f83d5805fe0f3a017f82d8805fe1532017f8337805fe0da2017f81988189a02f7008100bdc01d402f7007f00bdc01e402f70c1500bdc108402f7017500bdc0afc02f70a9900bdc0adc02f7046d00bdc11a402f7062b00bdc1b5c02f702cd00bdc0a5c0fd9017582f8805d60f56017582c6805d6142201758315817da026b099d009ac1e9c026b06fd009ac18ac026b023d009ac0aec026b06e7009ac17c4026b0081009ac1634026b0421060a404c600320131842d804c602f2013180b9804c6081a013180be804c6020201318341804c60e6a0131816881aca025700190095c1c84025704d30095c19f4025706f90095c065c025701350095c04c40257012b00bac257402eb0c3300bac1b9c02eb06f100bac1c8c02eb067300bac2b0c15d5016f8598805be12ae016f84c0805be0a2a09b680a6c0064029b014900a6c1c84029b03cb00a6c3064029b014b00a6c1b84029b062500a6c195c029b06b700a6c1884029b06dd00a6c2fb4029b06f300a6c3134029b03c700a6c13a4029b054f00a6c1fd4029b07cd00a6c1f8c029b061b00a6c18a4029b02f300a6c0b8c029b0a1b00a6c2a2c029b0c1500a6c1f5c029b0a3d00a6c1694029b05e300a6c089c0f91014b800c8052e0e1e014b83838052e1896014b862a8052e09da014b8277817d20293001900a4c1c5c0293070f00a4c1c1c02930c4b00a4c0524029706e100a5c3154029704ed00a5c13bc0be90149800c80526003a0149838b805261832014981e5805260c4a0149836e8052617da014982a7805260fea014983148052605e6014985f18305201d704010075c1f8c17c100c3805e8038201730019005cc1c3c01730705005cc1bac01730c47005cc295c0e1900af800c802be003a00af838b802be0e1e00af8344802be011e00af8623802be17ca00af8382802be182a00af805c80382015702c50055c18cc015703b706034021601860085842780216107e008580198021609c206208027c023c009f07170027c1c84009f04d30027c310c009f09370027c00cc109d002d8049800b6027a002d82f7800b617f2002d837e800b60dca002d8501800b60c42002d8019800b6005a004f84e58013e109a004f82008013e0296004f80a48013e029a004f80128013e0156004f80708013e01c6004f80758013e03ba004f84158013e185a004f84928013e0792004f82728013e1106004f829d8013e010a004f83ae8013e12c6004e8055c0064015704010055c02bc015700b50055c023c015707170055c1c84015704d30055c13540157067d0055c293c015709370055c2e9c015704d70055c1cf4015704c50055c130c0157048b0055c184c015704d90055c1a0c015702d504c14023e0032008f83448023e188e008f83818023e0e1e008f83868023e0e0e008f82b38023e0aca008f862581cc2005b00930016c04f4005b06210016c00cc005b05ef0016c2fe4005b06fd0016c1b94005b0a030016c00e4005b00ab0016c0394005b082b0016c30b4005b08490016c2494005b00e10016c0f24005b04e50016c139c005b00070016c02bc005b00b50016c00b4011f04010047c052c011f01490047c0534011f004f0047c1d74011f053b0047c14e410a1004f800c8013e098a004f82618013e0916004f82588013e0956004f825f8013e05aa004f81ae8013e1722004f818f8013e05ee06788016c043c005b01550016c070c005b08870016c00b4009f04c50027c130c009f0a0d0027c122c009f04b10027c25a4009f04ab0027c0edc009f035d0027c12fc009f02710027c0c7c009f04c10027c0d240721002d8047800b60386002d8049800b60eb2002d83a9800b60eb6002d83af800b60fca002d82ff800b60a0e002d80168013e0a22004f845d8013e104a004f861f8013e009e016f83a6805be0cde08788001c0064000700c90001c280c000703dd0001c127c000706930001c1c6400070c630001c128c000704930001c1b84000707210001c1cf4000700930001c134c0007067d0001c24dc000704d70001c2a7c000704d90001c00e4000700e50001c043c0007082b0001c30b4000708490001c2614000703c90001c126c0007000300b7c1bf402df062100b7c003c02df04e700b7c11c402df085700b7c0d8402df018b00b7c05cc02df017900b7c21ec02df00e100b7c1a0c02df027700b7c0fb402df0bf500b7c1e2402df042503c9403260192016f80618124a02d7001900b5c13bc02d704f100b5c05ac02df003100b7c02cc02df016f00bac1b8402eb0c5500bac1c5c02eb06ef00bac1c8402eb009300bac134c02eb00e100bac24dc02eb00e50427405be0166016f80b6805be0072016f8071805be1396016f8070805be0296016f80a6805be0126065480b6c20ac02db084900b6c003402db00030310405ae09e2016b8349805ae18c6016b8249805ae0dc2016b8390805ae0126016b809e805ae09a6016b8310805ae126e016b8006805ae153e016b801c820aa02d305cb00b4c305402d30bf100b4c178c02d302d500b4c0b3415350167814e8059e069a07b880b2c0c9c02cb023d03fa4055e00320157816681afa028f0c1500a3c1b94028f061300a3c08f411ad) (ReplayFast.packedGroup 3 0x1ad84e2806b6078201ad81f1806b6032201ad806f806b601a601ad8303806b618a201ad80cf806b6031e01ad80ce806b602fe01ad80c3806b60dd201ad80d3806b60da601ad84c7806b613c201ad84e3806b603c601ad84a3806b6171a083880d3c0064034f040300d3c0fdc034f036d00d3c19ac11ad01a5800c8069600fa01a58217806960d3601a581938231203230c1500c8c1e2c0323076502104062600320189838080626188e018981f18062600e60189803780626182a018983c68062618a601898150806260e22070a80c3c0064030f017f00c3c0f8c030f03c100c3c171c030f08c500c3c0594030f021300c3c15cc030f069b03c64060602960181838b806060e420181826980606149e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19d00d6c17cc035b014b00d6c29fc035b071700d6c1bbc035b072100d6c134c035b067d00d6c293c035b04d700d6c194c035b073f00d6c1cd4035b09c500d6c06b40367032700d9c0c640367031f00d9c0c8c036706d300d9c263c0367064500d9c1b54036709c7061d406b6003201ad82f9806b614fe01ad80a5806b60e2e01ad8390806b609a6) (ReplayFast.packedGroup 1 0xd6c0064035b02cd00d6c0b54035b02d300d6c0f04035b03e300d6c0644035b00df00d6c034c035b0c5100d6c063c035b))))
def a5 : List (Nat × Nat) := [(1,0x5d02d80a004f02080e8060029010007c02200e), (22,0x15501dc0b604001f80d806a03401980a004f02080f807603701800b805202000f807002200e), (39,0x8f015009e03e01d80d004001f00e006001c006), (66,0x55408f017808203b013808003e00e), (71,0x31100d0038018), (85,0x3fc1e20ee06783041760b7), (87,0xcbc140056020007c0380180080038018), (92,0x31102b006802c), (97,0x140040010407c03801800b404001d), (100,0xba05b010407e01f), (117,0x36283f81dc0e0068031811c05f), (149,0xcbe57e08003c41c00d006082c00e2051), (152,0x1dace8471734e85382000c105b81c40c005e028013c08c00e), (154,0x57e07e83c41c20d00668304160031), (163,0x3641a407703841a00cf04882380c004e), (164,0x65e08083401820b0053807c01e006), (165,0xc4457f), (166,0x18882020ee06803181820b0053807c01e006), (171,0x7703901820b705802bc11c084), (178,0x3c41c20c1058024411c088), (179,0x7883241820b505802a414c088), (180,0x4001820b505802bc0fc040), (181,0x2e816c080034014009e04101f00c005202000f807402200e), (182,0x5540880140060029010007402200e), (183,0xd6216004001f40c205e028008003e017), (186,0x4001fa0ec070837c1b80d006082f0166084), (189,0x8003e01ea0f10760340160070), (191,0xf1070830410a031), (192,0xafe0fd07d03c41d80e106e034018208404001c40dc068), (195,0x7883841a00c105e02d015e0a004c82440e2031), (196,0xafe10006082f01680a004c81c406202f), (200,0x8003041780b405802bc140040), (210,0x3c41c20b405782a01400840388104062010), (211,0x8003c41c20d006782bc140084), (214,0x2bf83c41c20c105f82f01680af05002640e2031)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15d8626805760e2e015d83908057609a6015d833e805760cd2015d8370805760916015d8301805760dfe015d81938057606ea015d81c080576064a015d818d805760642015d837c80576090a015d824480576090e015d84a68057616a2015d80ae8062603da0189854a8062607960189832b80626089a018980c4806ce05ea01b38444806ce052e01b38151806ce092201b38241806ce091e01b380dc820ea0313001900c4c122c03130c4d00c4c1c5c0313072100c4c134c0313094d00c4c0b5c031302c900c4c0b3c0313049100c4c1c640313048300c4c23e40313068104db4056e0032015b86268056e0e2e015b83908056e09a6015b833e8056e0cd2015b83708056e0866015b82458056e0c06015b837f8056e0542015b81098056e01fe015b81938056e0702015b81928056e0636015b81908056e0df2015b817a8056e090a015b82448056e090e015b84a68056e16a2015b80ad8062602ba018980f680626152a018981e5806260cae018983ed80626089a0189810e8062605ae01898167806260db6018982488062609060189845a806260d020b04807fc006401ff0433007fc084c01ff0565007fc123401ff0c4d007fc1c5c01ff0721007fc134c01ff067d007fc135c01ff0653007fc1cfc01ff0669007fc1b8401ff048b007fc237c01ff0aaf007fc1fcc01ff0811007fc0f2c01ff0673007fc113401ff0227007fc174c01ff06db007fc122401ff0487007fc155401ff0553007fc316401ff0937007fc03fc031307b900c4c1ed4031306f900c4c215c0313037100c4c0d1c0313034300c4c0d2c0313032d00c4c271c031305eb00c4c30d40e69017f800c805fe0782017f80bf806260cb6018980ca80626033a018980c78062603320189801280626064e018981f180626182a01898405806260f1a0189820f806260842018982c3806260dae0189815680626055601898043806260ac601898150806260ae6018982bb8062600de018983f980626044e018984668062606be018983c2806260ca2018982d980626084607928043c0064010f0c150043c1084010f03e30043c202c010f078d0043c161c010f06d70043c0aac010f077d0043c1dec010f041f0043c0fbc010f065b0043c0654010f019d0043c063c010f01990043c0094010f019f0043c18bc010f008700c4c1e040313006f00c4c08940313090f00c4c1e1c0313035b00c4c108c0f25006f8035801be08da006f8037811a200d7060b0035c01ac08d50087800c8021e182a008782108021e0b0e008783178021e07d2008781f18021e1836008781518021e035a008781e58021e0ce60075800c801d6006e0075803a8021e00d6008783348021e189a008782458021e0906008782488021e089a008782478021e0dc2008785298021e1322008780dc8021e0312008783898021e1076008783818021e03e2008786238021e16b6072a803ac006400eb0421003ac107c00eb047f003ac1bac00eb0477003ac11bc00eb044b003ac120400eb01b9003ac053c00eb0087003ac20ec00eb0711003ac1c3400eb01f1003ac1c1400eb0717003ac311c00eb0721003ac1c0400eb072b003ac134c00eb06e1003ac2d6c00e901ad8112806b60fe601ad812d81e1a00eb067d003ac135c00eb0653003ac247c00eb007500d6c12d4035b05df00d6c125c035b01f100d6c06e4128d0075801b801d6003a007584c8801d607c6007584e3801d600ea01ad8035806b6034a01ad838d806b608de01ad824a806b6044a01ad854a806b60fe601ad810b81bc2034b01b900d2c2784034b01e3041d406260dde018984ff806260372018980f1820ea00eb0037003ac006400eb0991003ac313400eb0483003ac122400eb09ff003ac06e400eb01e304a3400960032002581f180096031200258268800960dce002583038009600ea0025803f8009600f20025852880096182a00258626800960916002582358009608da00258210800960cce00258529800960e2e00258389800960e42002583818009609a600258623800960cfa0025826b800960ca60025839f80096034a00258405800960f16002583c6800960906002581f7800960ef6002583be80096054200258151800960e6a00258226800960e560025848f800960d6a002584cb80096138a00258012806b60372099a80d2c0064034b0a5100d2c3134034b071700d2c1c84034b04d300d2c19f4034b04d700d2c194c034b073f00d2c3054034b066700d2c294c034b071300d2c1c0c034b0c4700d2c1084034b048b00d2c0afc034b02bd00d2c0acc034b092100d2c18bc034b06d700d2c1c64034b02a100d2c2254034b07ed00d2c1cd4034b03ef00d2c1df4034b01cb00d2c1134034b06b500d2c265c034b09c500d2c2b5c034b01e3041c406260032018981f1806260be6018980a5806260cd20189838b8062600e6018980378062600ea01898035806260e420189860a80626085e018982188062609a601898210806260cce01898629806260cfa01898628806260e220189826b806260e0e01898329806261896018980c48069607da01a5815f80696057a01a5815980696124201a58317806960e5e01a5836b80696086e01a5815080696112a01a58332806960fda01a58224806960efa01a580e580696085601a584cb80696006201a584e280696107201a580f18069603e601a584278069609f6086e80c4c00640313014b00c4c19a40313007300c4c30540313066700c4c314c0313071100c4c1c1c03130c4b00c4c1c5c0313072100c4c134c0313067d00c4c135c0313065300c4c31440313042100c4c01d40313006f00c4c10bc031305f300c4c0f8c0313080b00c4c1e2c0313078d00c4c0624034b043500d2c0fbc034b077b00d2c1df4034b02a300d2c1cb4034b044900d2c10ac034b091f00d2c0094034b09c500d2c265c034b01b900d2c20ec034b099b00d2c07c416b5018780bf8061e07c6018781e08061e0322018783038061e034a018780c3806b6054201ad8373806b6035a02f480c3c0c9c030d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15b80ad8057602ba01b380c4806ce036601bb83e7806ee0fea01bb810e806ee041e05d280d9c00640367048d00d9c31340367071700d9c1c84036704d300d9c19f4036704d700d9c194c0367073f00d9c1cf40367066900d9c1b840367043300d9c122c0367060300d9c1bfc036703cb00d9c19cc0367066100d9c12240367044d00d9c24dc03670c5900d9c1be40367061300d9c0bd4036701ad00d9c2a54036709fd00d9c1bc40367034d00d9c085c036708ef00d9c2fdc036703f100d9c2b240db101ad838b806b60e4201ad8269806b6021e01ad84e3806b613c201ad839a806b605a206ee80c4c00640313029d00c4c18bc031308df00c4c0894031301ad00c4c15840313080d02e9405760032) (ReplayFast.packedGroup 2 0x2bb08d900aec17ec02bb065700aec23fc02bb01ad00aec1bbc02bb024702e74056e0032015b83018056e0dfe015b84598056e033e015b80c78056e032a015b806f8056e01a6015b80418056e00e6015b803e8056e0102015b81f18056e1256015b82198056e08d6))))
def a6 : List (Nat × Nat) := [(18,0x1a4080030415c0a0048021010007103701b00d0031), (53,0xae05401c406202d), (55,0xae05602a00e2031), (58,0xd983f81f00d006702d81680ae05602a414009e04e826012208003881b80d005001f00e006200e), (67,0x10007883401820bf05e02b814009804201c4080031), (127,0x1e20d005c02c015c0ad054828013208404001c40dc05001f00b8040010), (173,0x3041780ae05001c4082031), (174,0x1dacc4655406082c015e0aa054823811608003701780a8050027813409203e010007c010007), (191,0x1e20e106082fc1780ae05001c4080031), (195,0x1e20e106082f01680af05002640e2031), (196,0x6803041780b905802b41520a004c0244108010), (210,0x6b12aa02000fe07903701780a803e01b808003e00e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33837f800ce07c60033860e800ce006600d381ad8034e048200d381a38034e039a00d385788034e052e00d3814e8034e054200d383178034e057a00d383c28034e0f1200d3812e8034e04be00d381128034e0af600d3836b8034e0ba600d382108034e0a9600d3806e83052006700190019c1844006706fd0019c1bfc006703e30019c3074006700330069c075c01a701bb0069c305401a704210069c1d9401a705890069c0a7401a7010b0069c1fa401a707850069c0d0c01a7026102f5400ce003200338308800ce0dfe00338304800ce0dfa003380cf800ce031e003380ce800ce07c60033860e800ce07ba0033811f800ce18a2003380198034e104e00d383e08034e0f7e00d382a58034e045600d381168034e079600d382e38034e04ba00d381308034e04d200d382f58034e068600d384758034e0f7200d3836b8034e084200d3860a8034e010200d380698037e01be014f81788053e087e014f82218053e15ca014f821e8053e086e014f82158053e0dd2014f81c88053e0e2e014f83908053e09a6014f833e8053e126e014f862c8053e13b6014f837c8053e021e014f81918053e152a04388019c00640067023f0019c3144006706110019c1bf4006706ff0019c067c0067018f0019c0674006703e30019c3074006703ef0019c0b4c006702d50019c0b34006702c70019c1d94006704210019c305400670af50019c0204006700df0019c00cc029f01b300a7c0f2c029f066b00a7c171c029f043f00a7c2b94029f043d00a7c10dc029f042b00a7c1124029f06e900a7c1c5c029f014f00edc1c8403b709cb00edc134c03b7010f00edc078c03b7083b00edc2e3410710033800c800ce047e003383b2800ce08420033860a800ce05ca00338308800ce15ea003381f7800ce0dfa0033860e800ce04d60033812f800ce006601db81338076e0ba601db810781f6a0377001900ddc06ec03b7060300edc1bfc03b701d700edc0b7c03b707e900edc0de403b7034300edc1e1403b7026102f54075e003201d783048075e104e01d783e08075e0f7e01d782a58075e04c201d7830c8075e068605ea80ddc00640377060300ddc1bfc0377061d00ddc2bd4037702e900ddc07340377060900ddc209c037707c100ddc1efc0377054b00ddc09940fd50083800c8020e0e42008382698020e149e0083833e8020e09ae008383298020e0e7e008383018020e0dfe008380cc8020e1866008380cf8020e031e0083806f8020e01a600838041806ee010201bb81f1806ee049601bb8124806ee0c2a01bb82e9806ee04be01bb80c3806ee037601d781b98075e06ea01d781b88075e0c1201d781b58075e048201d7839a8075e0f0a01d783fe8075e057e01d7815e8075e057201d781758075e056601d781748075e043a01d781118075e124201d783178075e086e01d782ee8075e039601d782ba8075e043201d7841c8075e119a01d780f682d420377001900ddc0924037705d300ddc097c0377060300ddc1bfc0377024b00ddc18540377024700ddc293c0377067d00ddc2fbc037707d700ddc0f2c0377066b00ddc171c0377055b00ddc10f40377043f00ddc10d40377042b00ddc1f7c03770c5900ddc0bb4037706f900ddc1ff40377001900ddc10fc037706e700ddc08fc0377025700ddc3144037706e900ddc27840377010f00ddc0e4403770a9500ddc0c8c0da90187800c8061e0c060187837f8061e0332018786198061e0492018782e98061e04be018781258061e0c2a018781f18061e05ca0187816e8061e04de018783ef8061e043a00dd800c8037602b600dd8301803760dfe00dd845980376033e00dd80c78037601be00dd806e8061e01a6018780418061e0102018781f18061e087e018782218061e15ca0187838b8061e0e42018782698061e0066018784078061e03660187830a8061e07b6018781238061e0492018783c28061e0fbe0187821a8061e0ba6018781208061e047e018782af8061e0446018781108061e0c12018782f58061e18a20187821d8061e0c5e018783488061e0fae018783ff8061e0dd2018780c3806ee086e01bb8169806ee05aa01bb8209806ee0dba01bb8220806ee16e201bb8215806ee089201bb841c806ee005201bb847c806ee03ce01bb84db806ee037e08248019c006400670ae50019c1c5c006707210019c134c0067043f0019c180c006706ff0019c0974006702610019c097c006704370019c174c006703c30019c0924006701bb0019c1f04006702e70019c0b4c006702d50019c0b7c0067042b0019c1124006709c50019c0734006705eb0019c0d0c006707e90019c1ee4006702690019c08fc006705510019c0e4400670c510019c1f14006706e90019c103c006706210019c20ec0067003300ebc07b403af093d00ebc263c03a30319060b40736048201cd81a381fa20377001900ddc097c037705d300ddc092403770ae500ddc1c5c0377072100ddc134c0377044300ddc1cf40377043f00ddc0dbc0377037300ddc0dc40377060900ddc09b40377036d00ddc0dac0377040500ddc0904037702f500ddc10f40377044900ddc1e2403770af100ddc0a5c0377029d00ddc0a8c037702a100ddc28140377054d00ddc10d403770c5100ddc18bc0377044500ddc1ba40377057900ddc06e4037705d700ddc20ec0377042b00ddc07ac037706570587406ce003201b38407806ce0faa01b3830a806ce0c1201b3812081e1202bb001900aec205c02bb07cf00aec1fd402bb03c500aec084c02bb020f00aec174c02bb021f00aec157402bb055f00aec087402bb021b00aec11d402bb080f00aec11f402bb047900aec1c2402bb047300aec18bc02bb0c4b00aec0f9402bb0a5700aec174402bb00b900aec1b8402bb071700aec1b7402bb072100aec134c02bb067d00aec135c02bb065300aec1cfc02bb01ad00aec1bcc02bb015d00d9c3114036702d300d9c0bd40367037305f7405760e2e015d83908057609a6015d849b80572035b036d00d6c186c035b080500d6c165c0ecd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x83800c8020e0c220083837f8020e01a6008381208020e0c12008381f18020e183a008380198020e0492008382e98020e04be0083837e8020e0102008380c38020e0fae008385f78020e0cd6008382e38020e08560083821e8020e087e008385728020e0e2e008383908020e010600dd849b8134a01a700190069c0f8c01a70c1d0069c00cc01a702490069c174c01a7025f0069c184401a706ff0069c092c01a706150069c091c01a706fd0069c1e1401a707fd0069c0ae401a702b30069c156c01a7021d0069c1b5c01a704210069c305401a70af50069c020401a707d70069c10fc01a70ae50069c0db401a7036b0069c1c5c01a704490069c1c8401a70a050041400ce003200338308800ce0dfa) (ReplayFast.packedGroup 2 0x6700190019c0f8c006706110019c3074006706ff0019c00cc010702470041c092c010702490041c1854010705d30041c097c010700d30041c09040107023f0041c182401070083006ec305401bb0421006ec1d9401bb06d7006ec1f5c01bb02b3006ec156c0fbd))))
def a7 : List (Nat × Nat) := [(25,0xc105782b4152031), (174,0x3c41a00c105e02e01600af054828012208e04202000e206e02800f8058020), (214,0xf1073034019e0ca06402bc11c086), (217,0xf105e02c015e0ad05502a414c08e), (230,0x3c41ca0b805802b41520a6), (232,0x65f0b003c41a20cf04001780a0020), (235,0x1e20e405f02c015e0ad0548298148084)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14b002cc1b8400b300590053c195c014f06b70053c12dc014f09fb062640166006e0059800f8016600320059800e8016600aa005985dc801660dca00598364801660dfa00598106801660df20059833e8016609a6005983908016617ca00598386801660e060059862380166097e0059837180166040e0059826480166041600598263801660dfe005980c58016603360059820c801660842005980a5801660dc20059860c8016603be0059803180166021e0059802480166189a005981b5801660b8e005984fd8016604e6005984fb801660dea005982008016610b60059842b8016616aa0059838f801660642005981ae801660722005981a580166068a00598346801660d7e0059804981c6a009300190024c0074009306c90024c2ee4009306fd0024c0834009306f90024c19f4009304d30024c1c840093020b0024c131c009306ff0024c062c009306e50024c107c0093014b0024c1b8400930c190024c21940093085d0024c0f7c009303db0024c02240093071b0024c30440093039f0024c2f7c009300590024c029c0093047b0024c1b6c0093004903104077e006e01df800c8077e097e01df83718077e0df201df85dc8077e0dfe01df84bc8077e12ee01df825b8077e080201df81b48077e0ce60c08802ac00dc00ab001d002ac006400ab0bb9002ac1b9400ab06c9002ac1bf400ab020d002ac1be400ab067d002ac134c00ab0721002ac2f9400ab070d002ac1c0c00ab0c47002ac12fc00ab06e3002ac081c00ab04c9002ac082c00ab04c7002ac1bfc00ab018b002ac106400ab0421002ac052c00ab06e1002ac306400ab01bb002ac1de400ab0a5f002ac313400ab06b7002ac015403bf03eb00efc00ac03bf079500efc219403bf028d00efc018c03bf097900efc25dc03bf04b700efc2f6403bf040100efc0da403bf067300efc2c1c03bf07e300efc25d403bf0591058140156006e005580a5801560dc20055835b8015607d20055825f801560dc60055837c801561772005583728015608420055820f801560d920055837f80156156e005582508015601120055804a8015601260055815780156054a0055842e801560e56005583468015600c6005581098015606960055813d8015612f2005582ee80156096e005585db8015606ae0c0a8015c00dc005700190015c0f7c005706c90015c2ee4005706fd0015c1b94005704210015c1de400570c4d0015c01cc0057014b0015c1b8400570a5f0015c1adc0057041f0015c1bfc00570c190015c0fbc005703eb0015c0164005700550015c1b34005700a10015c029c005707950015c1b6c005706210015c1c34005700b90015c0a34005702890015c1c0c00570c470015c249c00570a550015c1b8c005700490015c2174005700630015c0184005700e70015c213c0057084d0015c21d4005708690015c2e74005704010015c00ac03bf04db00efc13cc03bf041900efc066c03bf020700efc083403bf072b00efc212403bf06e700efc076c03bf06f900efc132403bf04c700efc2e9c03bf072900efc12dc03bf032f00efc25fc03bf0b0304eb401260032004983648012617720049837e8012600e6004980a5801260dc20049835b801260dfe0049860c80126009201df826e8077e09c201df83468077e109a01df813a8077e007201df80728077e10ea01df85ce8077e083201df80cd8077e040e01df81068077e109201df83738077e043a01df80ed8077e099201df82638077e06be01df81a58077e0d6201df83ef8077e16b201df8161818ba03b70bb900edc1bfc03b7063100edc187c03b7032700edc24c403b709350266406ee184601bb816b806ee084206e48025c1c64009706ef0025c01640097004b0310400c6003a0031800c800c60e2e0031860c800c6190a00318318800c60dfe003181da800c60f5e003183d4800c60d5a003181ec800c618ce003181ff800c605ca00318372800c60842003185f1800c617ca00318611800c60ef20031830f800c60c5e00318386800c614be00318626800c6132e003185f6800c607a200318381800c6011e00318623800c6002a00318059800c6006201bb83a482eaa033b001d00cec0064033b071700cec3064033b0c8500cec18c4033b06ff00cec0ed4033b06fd00cec0fdc033b031900cec1ebc033b07a900cec1ab4033b03d900cec319c033b03ff00cec0b94033b06e500cec1084033b0be300cec2f94033b0c2300cec1de4033b08e700cec18bc033b070d00cec297c033b0c4d00cec265c033b0bed00cec0f44033b070300cec04bc033b008f00cec311c033b001500cec02cc033b003100cec1d2417550187818c8061e0b3a018782c98061e0fc2018784038061e10260a1e80a7c2c1c029f029303b94037e0a4a00df85bd8037e120a00df80088188201bb0019006ec1cfc01bb091f006ec248401bb0735006ec0cac01bb039d006ec18c401bb0b03006ec183c01bb0b91006ec2a5c01bb0afd006ec17ac01bb06d7006ec244401bb028303434034e003200d3820c8034e146600d382848034e0dfa00d3838b8034e0e4200d382698034e0cfa00d3826b8034e0ca600d3839f8034e00fe00d383178034e0ade00d382b88034e019e00d3837c8034e0c5600d383648034e0dca00d381008034e041600d381038034e084200d3839a8034e123e00d384908034e0c6200d384518034e073a00d381c98034e0d0e00d383078034e122200d3854b817aa019f00190067c1064019f01ff0067c0834019f02050067c0824019f07350067c2484019f090d048f401fe0e2e007f8390801fe09a6007f833e801fe09ae007f8329801fe0dfa007f8333801fe182a007f8372801fe05de007f8100801fe041a007f8105801fe040e007f839a801fe0df2007f848f801fe1242007f81ca8228a00f30079003fc01fc019f046f0067c00cc0d190029832a800a6187a00298067800a60052083e8041c00dc0107043f0041c10d40107042b0041c10f4010704410041c1124010706e30041c033c01070ba70041c315c15d9) (ReplayFast.packedGroup 3 0xe783868039e0e0600e786238039e183200e784348039e07da00e7846d8039e094200e7836b8039e014200e780598039e119600e7845c8039e121200e783448039e17da00e783468039e000e08488053c19d4014f00e70053c044c014f08650053c2174014f09510053c254c0d050059800e801660032005983648016617720059837e80166041a0059837c801660cfa00598269801660e420059820c80166029600598373801660dfe0059860c8016600aa0059802c8029e14be00a785ed8029e0efe00a783628029e118600a783238029e06ee00a781ba8029e0d8e065e802cc006400b30055002cc1b2400b30bb9002cc1bf400b3020d002cc082c00b304c7002cc106400b306e5002cc108400b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe7837f8039e033600e780c58039e0d9200e781068039e097e00e783718039e0e4e00e7837d8039e09b200e781038039e099200e782108039e184600e783238039e172200e781058039e098e00e7820c8039e13ee00e781b58039e189a00e7837c8039e0cfa00e781b48039e0dea00e780538039e0cea00e781c98039e09a600e783908039e17ca) (ReplayFast.packedGroup 1 0x39e003a00e7801b8039e003200e780a58039e0dc200e785dc8039e0dca00e7820f8039e0a7600e7839e8039e0dfa))))
def a8 : List (Nat × Nat) := [(20,0x23c0b603f81780b4056010007c01c00a), (21,0x62207f830017e0b404f01b807602b), (24,0xcbc1a407f83841b00d005f814009a03b), (36,0x188825c0ff070030016808101f00f0072030017808003e00e), (37,0x188caa80ba05b00bc056027), (42,0x31103fc1c00c005f82d012208101f00e4060020), (44,0x31103fc1c00c005a020407c03c01c80c0040010), (60,0x311030416c0af03880d8062011), (63,0x1dacc461a406b82d4142081), (65,0xfe070033816c09e04802000e406e028008002000e), (83,0x1d08e2e5540a083940dc05002780f806002f), (103,0x3b59d041e20b404202040e2061), (105,0x6230d203c414209e04e021010205b), (110,0x74108003c41c20d706002d016609e03f01f00f0072), (111,0x155029809e04801b00be05b028013407c030013808003e011), (115,0x18881fe0e006002d013e08101f00e0060020), (167,0xff07e83e01e20ee07303781ac0bf), (195,0xfd07b83c41dc0ea07083781ae0cf), (206,0x65e0d203fc1c20d806782fc09a03b), (221,0x1a407f82fc16809f), (237,0x8003fc1c20b404882100f8078)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7836b8039e050600e784518039e0cde0636802cc006400b30631002cc2ee400b306ff002cc0ed400b300590073c0cac01cf039d0073c2c0c01cf060f0073c2e4401cf0afd0073c2a5c01cf01bb0073c1dec01cf06d70073c17ac01cf02830073c24440d0d00d7800c8035e0d9200d785dc8035e0dfa00d781068035e040e00d781058035e083200d783728035e083e00d7829d8035e084200d7837f8035e082e00d7826b8035e0df200d783298035e123e00d784908035e00aa00d7802c8035e01ba00d781958035e073a00d781eb8035e0c4600d786118035e1606090a802cc006400b30bb9002cc1bf400b306ff002cc016401af036f006bc183c01af039300f2401660032005983188016617720059837f80166082e0059847682c1a00ab058d002ac162400ab0587002ac228c147d0049800e801260d92004985dc801260dfa0049810680126040e00498105801260dca0049821080126083e004981f4801260092005585f1801560bc6005582c6801560b1200558140801560e42005583558015609a60055833e8015609ae0055837c801560ca60055845180156147e09208024c0064009301e70024c039c00930bb90024c1b940093041f0024c1404009306fd0024c1b24009302070024c082c009306ff0024c062c0093019b0024c10640093053b0024c1084009304170024c052c009306e10024c30640093070d0024c06ec009307790024c1c0c00930a5f0024c313400930c470024c1adc00930049002ac076c00ab0bed002ac23f400ab0055002cc134c00b3067d002cc2ea400b304d7002cc1bcc00b30653002cc0da400b3091f002cc037400b30921002cc23b4160d0055800c80156029600558370801561772005580f38015601ce005580dd8015614be00558372801560842005583bc80156189a0055835b8015618320055837e801560d920055810580156083200558103801560092005580ed801560dfe005580c5801560336005585f68015611fa0055820f801560a0200558386801560e0600558623801560e420055802a8016600c2005984328016610ba005980158016601120c10802ac007400ab001f002ac1c8400ab06e5002ac107c00ab0501002ac0fa400ab0421002ac1b2400ab06fd002ac1bfc00ab014b002ac1b8400ab0b49002ac246400ab0849002ac248c00ab067f002ac02e400ab071b002ac13d400ab0725002ac1a3400ab0275002ac0a2400ab08ad03954012600320049800e80126029600498370801261772004980f38012601ce004980dd8012614be00498372801260842004983bc80126189a0049835b80126083e00498280801260e1a0049838180126188e004983648012601ae0049837e80126041a00498105801260dfe004980c580126033600498263801260df20049802a8012600b200498024807b60cfa01ed847e807b600c201ed8269807b6169201ed848c807b6109201ed833f807b60e4201ed823d807b60e3601ed81e2807b60d1a01ed813a807b6051206b080f3c00dc03cf001d00f3c006403cf0bb900f3c1b9403cf041f00f3c140403cf06c900f3c035c03cf06fd00f3c083403cf06ff00f3c062c03cf019b00f3c052c03cf06e100f3c100403cf063100f3c191c03cf094300f3c1be403cf04bf00f3c297c03cf04b700f3c19f403cf06e300f3c195c03cf04d300f3c1c8403cf0be300f3c1c3403cf005900f3c1c0c03cf0c4700f3c25e403cf003900f3c043c03cf082b00f3c2c2c03cf085700f3c139c0c4100e7800e8039e003200e7801b8039e177200e783728039e083e00e782808039e0d9200e7837e8039e041a00e781038039e041600e7837f8039e031600e780cd8039e083200e782108039e029600e783708039e183200e786428039e01ce01e782618079e124201e782668079e099201e783718079e0ca601e7826b8079e0cfa01e782698079e0e4201e785f18079e0e1a01e784fb8079e03b601e783818079e06ea01e781b58079e06d201e785f68079e188e01e785568079e189a01e784f98079e0dea01e7852f8079e11fa09788073c006401cf03e90073c2ee401cf06fd0073c1b2401cf020b0073c106401cf06e50073c108401cf041f0073c1bfc01cf0b910073c0d5c01cf00e700f3c178c03cf0a9900f3c0e6403cf028100f3c194403cf06ab00f3c285c03cf034500f3c0e740f5900e7800c8039e177200e7837f8039e172200e783728039e083e00e782808039e07d200e7837e8039e0d9200e781038039e041600e780c58039e033600e7820c8039e084200e7860c8039e0e1a00e783818039e188e00e780738079e03b601e780ef8079e03ce01ed8410807b6140207fa80f3c00dc03cf001900f3c247c03cf065300f3c135c03cf0bed00f3c249c03cf06e300f3c2ee403cf06fd00f3c1bfc03cf014b00f3c1b8403cf0c1900f3c321403cf037500f3c0dac03cf036900f3c24c403cf0c4d00f3c12ec03cf09f300f3c188c03cf08fd00f3c25e414bd01e5850b80796145a079c80efc2ee403bf06ff00efc0d5c03bf039300efc228c03bf0a1700efc28b40f3900e7800c8039e006e00e785dc8039e0dca00e7820f8039e0a0200e783868039e0e0600e786238039e124e00e783718039e0d9200e7806b8039e0dfa00e781068039e041600e7837f8039e031600e780cd8039e083200e782108039e029600e783708039e01ce01df82638077e0df201df802c8077e14be01df84fb8077e0cfa01df81e68077e0c4a01df81b58077e06d201df86268077e0dea01df847e825e201cf001d0073c006401cf0bb90073c1b9401cf06c90073c1bf401cf020d0073c1be401cf067d0073c134c01cf07210073c2f9401cf070d0073c1c0c01cf0c470073c081c01cf04c90073c082c01cf04c70073c106401cf04210073c1bfc01cf0c230073c191c01cf0b910073c27dc01cf03570073c0e4c01cf03450073c039c03bf03e900efc1f1c03bf05ed00efc1eb403bf009500efc0ec403bf039d00efc1cac03bf079d00efc28a403bf056d00efc15c40f79) (ReplayFast.packedGroup 3 0x93700f9c2b9403e706e904ff407be022601ef8072807be03da01ef80f7807ce126e01f38427807ce107e01f3842b807ce0a520c3880f7c17cc03df048b00f7c10fc03df06e1062e407b614fe01ed8215807b6089a01ed83708317203cf001f00f3c007403cf072100f3c1c9403cf071700f3c2f9403cf0bed00f3c0024011d018b82a38062e0a9207968073c016401cf06310073c2ee401cf06ff0073c0ed401cf06fd0073c0cac01cf039d0073c039c031705a500c5c0d1403170aff00c5c1a1c0317037500c5c2ab40317093500c5c227c031706ad00c5c187c0317056f03cd4039e003200e781ce8039e00b200e783188039e177200e7837f8039e076a00e7837e8039e0c1e00e7853e8039e15fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ff826b807fe0ca601ff8521807fe136e01ff8515807fe0a1e01ff828b807fe0f5201ff843f807fe0662091e80f9c006403e70bb900f9c1b9403e7041f00f9c14ec03e706ff00f9c0da403e7036b00f9c103403e706fd00f9c134c03e706f300f9c19f403e709df00f9c035c03e7087b00f9c039403e701ef00f9c276403e7098d00f9c049403e7) (ReplayFast.packedGroup 0 0x7fe0cfa))))
def a9 : List (Nat × Nat) := [(36,0x31103fc18008101f00e4060020), (42,0x7f83f41f20e105a82cc0f8078), (44,0x1fe0fd07c83841680b3), (107,0x6ef07f8300108081), (115,0x7f83e41c20d705a02cc108078), (197,0xf407603a01ca085), (239,0x8003fc1fa0f90728384170078), (242,0x4001fe0fd07a03b01c20d6), (243,0xd381b30640240038009), (246,0x2820ae04f02400dc05001f00c004001e), (247,0x6b10a082b813c09003901b80a004f01f00c004000e), (249,0x34e95a81fe0ef060027812008401f00e0060020), (255,0xd6217808003841bc0d0066832410006802f81680a8038)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9783908025e0772009782698025e0716009785e68025e138a009783738025e15c20097859d80742011b00190046c21ec011b08750046c1c5c011b07210046c134c011b0a4f0046c19f4011b04d70046c194c011b073f0046c2ee4011b07350046c0804011b040d0046c1074011b05470046c294c011b06670046c1084011b041f0046c1cf4011b06c90046c280c011b07030046c2994011b0b1d0046c298c011b0b4f0046c1c4c011b06f30046c2294011b066b0046c29d4011b008d004bc28cc012f03fb004bc025c013706ef004dc27c40137028d004dc0294013700b1004dc02cc01370837004dc259401370531004dc02740137009b005fc1d5c10450097800c8025e163a009785018025e0cb6009785dc8025e10f6009783648025e07ce009780498025e012e00bf848d802fe12de00bf84b2802fe123e00bf81a5802fe049600bf848b802fe077200bf82f5802fe06a2038e8046c0064011b041d0046c151c011b0b1d0046c1c0c011b0a530046c199c011b07170046c1c84011b04d30046c293c011b073d0046c19f4011b04d70046c194c011b073f0046c2ee4011b07350046c0804011b0a650046c298c011b07130046c2d3c011b06f30046c29d4011b08a50046c1084011b041f0046c26dc011b02070046c0f9c011b05ef0046c0254011b00930046c0234017f06d7005fc2594017f0837005fc0ab4017f00bd005fc02fc041305350104c1d5410ed0207800c8081e0e06020785298081e0cce0207838b8081e0e42020782698081e149e0207839e8081e0cfa0207826b8081e14c6020783898081e0cd6020782068081e0e22020782108081e083e020783298081e0dde020784f88081e04a60207835e8081e051a020780528081e01620207841b8081e0e0a020782988081e036e0207812f8081e0e6e0207848f8081e0ba60207817f8081e067e07c48100c107c040308390100c20ec040300a50100c023413e10111838b804460e420111826980446149e0111833e8044609ae01118329804460e7e01118088808061772020185c580806138a07348088c00640223087b0088c0fa4022308750088c199c02230a530088c1c44022307070088c312c022304210088c107c022307170088c1c84022304d30088c293c0223067d0088c135c022306530088c1cfc022306c90088c280c022306fd0088c0444040302010103c1bcc040f04010103c2714040f09ed0103c1cd4040f06f90103c0da4040f03b50103c0c64040f02050103c1bbc040f09f10103c2a3c040f00a30103c02cc040f00b50103c2134040f09210103c13cc040f00590103c3094040f06890103c247c040f028d0103c0a24040f0c470103c0274040f0a970103c1c14040f070b0103c09d4040f035f0103c0734040f03910103c0d0c0bd50205800c808161406020581da808160d92020581f38081618420205804580816012a0205804b808160dae0205842680816123e0205857e8081609f20205802c808160736020583448081612420205862380816017e02058382808160e160205813a808160c2a020581a580e42040300190100c199c04030a530100c1c44040307070100c312c040307170100c1c84040304d30100c20fc04030b210100c235413e10111838b804460e420111826980446126e0111841f8044616420111846a827c2014300630050c039401430089043a401860032006185dc801860dca0061820f801860a0200618388801860e0e0061837f8018606d2006181b580186081a006186288018600c200a1852f80286085600a1833d80286089e00a182268028603da00a186228028610ea00a184ef80286150600888030c006400c30bb90030c1b9400c3041f0030c140400c307110030c1c1c00c30c4b0030c14ec00c3073d0030c1b2400c306ff0030c183c00c304050030c0d9400c303670030c0da400c3036b0030c1bf400c303710030c0ddc00c3036f0030c103400c30c510030c263c00c3019b0030c1c8400c304d30030c1bcc00c3067d0030c07bc00c300d70030c21d400c301c50030c311c00c307030030c1c3400c307130030c022400c300610050c0284022306e10088c1ba4022308fb0088c20ac022304fd02fa40286003200a1820f802860a7600a180f78028610ea00a1804480286022200a1839e80286038a00a186238028601420201821f82c3a0143041f0050c14ec014301ef0050c21d4014300890050c0184014303e90050c23f4014301f30050c1414014308490050c20ac014303c50050c0f24014300a10100c0f9c04030c210100c17bc0403008b0100c1c2c0403084d0100c1ee404030c130100c0f0c0ec500a1843a8028607da00a1820f802860dde00a184f8802860b9a00a1854780286014600a1838280286120600a183ef802860dba00a1829e81dda0113041f0044c21940113085d0044c02840113008904f8407fe173201ff8427807fe15d2083e80f9c24dc13fd01c5838080716124e01c585d4807160dc201c5808782c3a0337001900cdc2ee4033706e500cdc107c0337050100cdc1bfc0337036b00cdc10340337071700cdc052c03370c4d00cdc2fb40337004900cdc1c34033706e100cdc31740337087500cdc1c0c03370c4700cdc317c03370a8300cdc3044033700a104324065e003a0197800c8065e006e0197830f8065e0c46019781ec8065e1772019783728065e0c620197837f8065e06d2019781b58065e0dfa019781ba8065e06e6019782068065e18a2019780f98065e0e420197838b8065e17ca019780a58065e189a0197852f8065e17da019783868065e0dc20197835b8065e0e06019786238065e124e019783718065e03260197847e8065e18ba0197843d8065e01ae0197833e8065e12f206f480c9c249c032706c900c9c1bf4032706ff00c9c064c032f019700cdc066c038b012500e2c2624038b09a700e2c21ec038b0c0d00e2c071403ff00e500ffc077403ff067d00ffc2b5c03ff04d700ffc194c03ff01ff0100c28cc040303290100c204c040307a90100c279c1241) (ReplayFast.packedGroup 3 0x9b85708026e18ca09c2804bc0064012f0927004bc2fe4012f041f004bc1074012f0547004bc280c012f065b004bc2ee4012f0933004bc21d4012f087b004bc1b24012f0097004dc264c01370961004dc1c84013709f1004dc134c013700a3004dc02cc013700b5004dc24b40137067d004dc1a24013704d7004dc13cc013704f7004dc194c0137073f004dc24840137091f004dc1cd4013703b9004dc271401370677004dc29cc0137083d004dc0fe401370317004dc0c640137015505cf4025e07ee009784938025e0e02009785018025e0cb6009785fc8025e17720097843d8025e0d92009784aa8025e013a009783658025e135e009782548025e18c6009782538025e094a009785628025e06be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4585dc8011612660045820d8011610f60045843a801160a06004583648011607ae0045850180116012e0045834580116017a004580228026e0162009b84ea8026e135a009b84c98026e0d12009b82548026e0e32009b83ee8026e158a009b83908026e013e009b855d8026e09a6009b82528026e189a009b81dc8026e0cd6009b85e98026e164e) (ReplayFast.packedGroup 1 0x1160032004581fb80116188e0045849380116081a004585fc80116083e0045820e801160a8e))))
def a10 : List (Nat × Nat) := [(34,0x174034a140072033c1800ba05802000de03e01b00c004001f), (48,0x7f83bc1800b404f024010805001f00e4060020), (68,0xc461b309701b807c03d01c80c005e00e), (70,0xc465d10d986942fc140060027810005e02a00f8060020), (80,0x31186cc23e0c004001b807c03901800bc04000e), (136,0x31186cc28011e06002000a803e018008003e00e), (201,0x5a60d204001c20de068033818009002880f8070030010007c02200e), (203,0x1fe0ef07083001680a104200f8070030), (205,0x32f03fc1de0c005a02400a003e01c80c004000e), (226,0x1d08d625a603701900a004f01f008003e00e), (249,0x1ac4c465540d984780a804f01f008003e00e), (255,0x2aa04780dc05e028013c07c030017808003e00e), (256,0xc461b30bf02000fe06e02f00f807a039), (258,0xe825fa0a004781fe0ee07083781a00c005a02cc10007101f00f4072037019808003e00e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20785dc8081e07f2020780918081e0cee0207830682da2028b05cb00a2c18ac028b004d04d1402fe003200bf82a1802fe0d9200bf8373802fe0e0200bf8623802fe163a00bf82e5802fe0c5600bf8534802fe15ca00bf838b802fe0e4200bf8269802fe0cfa00bf826b802fe0ca600bf85dc802fe089200bf85fc802fe169a00bf805e802fe13a200bf8223802fe03ea00bf80ea802fe123e00bf842a802fe066200bf81a4802fe081e0798805ec0064017b05cb005ec1b24017b0543005ec18ac017b041d005ec0134017b0a6b005ec1f2c017b025b005ec0864017b078d005ec0b040d51004d820a8013608220bc4801dc006400770bc7001dc0fe400770ae5001dc1c5c00770721001dc134c0077067d001dc135c00770653001dc2fe40077043f001dc2ee400770449001dc271400770b8b001dc078c007706e7001dc1c0400770c47001dc2c7400770a65001dc280c0077065b001dc11040077003b0026c07ec009b01f70026c247c009b09210026c19dc009b060d0026c1b4c009b011b0026c1b54009b0349059b400ee0032003b81fc800ee0e2e003b8390800ee09a6003b833e800ee09ae003b8329800ee17f2003b84e2800ee1716003b80f1800ee02aa003b8380800ee188e003b858e800ee14ca003b8501800ee0cb6003b85dc800ee169a003b856a800ee16a6003b848f800ee1242003b8599800ee0cee003b85d1800ee0c1a003b8322800ee0da6003b85c482e1a004f0bf90013c2d34004f04190013c0ef4004f03bf058c4008e0032002385268008e0e0e002386258008e12660023839e8008e0b96002386288008e0c7a0023853d8008e17f20023820e8008e08360023817e8008e0a86002382e98008e060e002381e28008e06220023817c8008e146e002381898008e061e002383208008e0802002385198008e06020023817d8008e07e6002381ee8008e04860023812c8008e042e0023810c8008e04aa002382f58008e1412002383548008e08120023832d8008e071a002381c48008e14ee002381ea8008e06a2002382df8008e0832002383ea8008e1006002384cb8008e0792002380118009e0e2e002783908009e0e46002782698009e0cfa0027826b8009e0df2002783298009e16ae002784908009e02860027801d8009e0dce0027821f8009e0dd2002784af8009e0866002782fa8009e136e002785c58009e0dba0027845f8009e004e004d802681d020077012d001dc2e840077015304254008e0032002382e58008e18a2002384cb8008e169a002382f28008e0a86002381e28008e0296002385f68008e189a002380478008e0dc20023855e8008e00760023836e8008e108e00238011802f60072083e805ac0064016b0317005ac2bbc152500b381f8802ce0b6a06d88058c0064016300370058c19f4016304d30058c1c84016305cb0058c17940163070d0058c1c0c01630c470058c249c016306e30058c2fe401630b4d0058c20dc016301c90058c072c016309b10058c3044016301390058c234c016308310058c0514011d00a5848f8029612e204ce8051c0064014700370051c172c014705e50051c1c34014707030051c311c014709270051c1b8c01470b4d0051c052c014706e10051c1adc014709770051c2af4014709ab0051c106c0147099f0051c2db412c1009f801b8027e0032009f82088027e0b96009f85fc8027e0842009f83b28027e189a009f85ca8027e14f6009f820e8027e0a8e009f84fc8027e1406009f844b8027e0cb6009f82f28027e0e1a009f83818027e188e009f84938027e0dc6009f83938027e1772009f85a68027e082a009f85e28027e0c56009f83148027e15c6009f85f68027e013a009f81fc8027e0cee009f82068027e0c1a009f85928027e16e6009f809181bea013b0037004ec0064013b0c4d004ec2af4013b014b004ec1b84013b06b7004ec172c013b05e5004ec1c34013b0703004ec311c013b0927004ec1b8c013b0bb9004ec2d34013b0b6b004ec2614013b04d7004ec00e412ed009b82e58026e083a009b82a38026e0c52009b85dc8026e0996009b837c8026e0c06009b85fc8026e0842009b83c68026e054a009b85798026e0582009b82508026e0516009b83548026e03a6009b83578026e115a009b852281dba012f0bf9004bc1084012f05cb004bc2bcc012f065b004bc0d2c012f08a7004bc0e1c012f03af04e840256006e0095800c80256189a009582e5802560bca00958386802560e060095862380256124e00958371802560e4e009585dc80256169a009585e38025616d60095855e8025616ea0095826b8025612fa06fa8031c00dc00c700190031c27e400c70c4d0031c2e9400c70bb90031c172c00c705e50031c1c3400c707030031c311c00c709270031c1b8c00c70ae30031c107400c705470031c225c00c709ab0031c1c9c00c707330031c052c00c706e10031c2d3400c709330031c1cd400c704cb0031c1cfc00c706950031c194c00c704d70031c19f400c709770031c00e400c70063004ac043c012b0095004bc2e5c012f0c0d004bc2dfc012f0bc104b9402560032009584fc802560cb60095820e802560a8e009585dc80256179a009585398025617da0095825980256157a0095809682612012703e90049c025401270093004bc1cac012f068d004bc0cd40bd10045800c8011607ee0045862380116124e0045838080116081a004585fc8011608420045820f80116083a004582a3801161772004584998011610f60045843a801160a06004583648011607ae0045850180116008a009781f58025e0b9a009786088025e13e2009786078025e0fba009785628025e0e42009784d58025e157e0097855d8025e09a60097824c8025e189a0097833e8025e138a009783358025e14ea009784b78025e164e009781558025e055a0097837c8025e012e009b83468026e123a009b804e8026e011e009b85a58026e09fe009b81dc8026e106a009b85e68026e167206e6804bc0064012f09cf004bc092c012f05eb004bc0d440ffd) (ReplayFast.packedGroup 3 0x60d00a8c1bcc02a3011900a8c047c02a3072300a8c1bc402a3013500a8c274402a3092100a8c2cbc02a301f500a8c075402a3091f00a8c215402a3034900a8c0cc402a3040f03cc4048e0032012385dc8048e1266012383908048e09a60123833e8048e09ae012383298048e0e7e0123839a8048e03c6012380ec8048e14060123832d8048e0836012380968048e024601518391805460de601518539805460832015181de80546077e015180138054612420151848f805460a5601518296805460362015180a08054602a2020d809c8083610e2020d80e4826da0283015500a0c070c0283083100a0c2204028301410106c06dc136d020b803882c32041305e702454081e0032020785018081e0cb6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f90034c0f8c00d30a030034c196c00d30bf90034c2ee400d30b4d0034c24cc00d3041d0034c01c400d3006d0034c01a402a30abd00a8c29c402a306c900a8c270402a3071700a8c311c02a3072100a8c1c0402a304d300a8c19f402a304d700a8c194c02a3073f00a8c1cd402a309c500a8c048c02a306f900a8c0f0402a30bb300a8c103402a3) (ReplayFast.packedGroup 0 0xd300190034c078c00d3))))
def a11 : List (Nat × Nat) := [(17,0x6941be0cf064831c152089), (19,0x1c0c34a17e08083c41c80c103f81900bc02f), (29,0xd284001c00c1058024010806e010007c02000e), (34,0xba01a50a0039019e0c005802000de03e01b00c004001f), (38,0x34a10007e83e41e20e406082fc1600a0), (49,0x6220d284001e20e006082b80fc01f), (52,0x34a11f04201500a2031017808003e011), (73,0xc445a608003e41e80f10708104072037), (74,0x6220d2838019c0c1057014004001f), (75,0x34a10007c83c41c80d005f82f41600a9), (77,0x36286942000fd07c03c41c00c105f82e01600a905302440f6060), (78,0x311069415c05e028008003e011), (79,0x31106942000fd07c830417e020), (81,0xddc6220d281b80bc051017808003e011), (82,0xe2e0fe07c01e00de02f), (88,0x1bb8c441a50bf05e02c008003f81f40f207603401840bc020), (89,0x33018a0a5), (90,0xf107703a01bc0cf0648318188084), (94,0xd284001fa0f107203841a00c905f82c0112040), (95,0x6942fc10007883841a00c905802401120810370178080010), (145,0xcbe1a508f83901820b004201840bc05402880bc040011), (160,0x6b108f82000fe07d03c81d00d006102f01600a8020), (162,0x34a10007e83e41e20e40708304160084), (259,0x1c0c34a10007e83901820b005702100dc061028808003e011), (260,0x570154062011), (261,0x1a508802b813c05002080c4040011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22383d38088e1262022384648088e123e0223832c8088e0de2022380b18088e13a601a08110c0064044304290110c3134044306670110c188c044304210110c1aec044306c303b54087e0032021f86268087e0cce021f82108087e0852021f83308087e1196021f836181daa043b06f3010ec0434043b0153010ec134c043b095d04f14086e0032021b80868086e02a6021b85018086e189a021b838b8086e0e42021b82698086e0916021b82148086e07c6021b80c78086e033e021b80408086e00fa021b82198086e08d6021b83628086e0cc2021b85578086e1522021b81938086e13c606f2810cc280c0433061d010cc038c04330039010cc1a5c043309ff010cc044400e7018f0039404a6003201298501804a6063201298214804a601d201298226804a6189a0129838b804a60e4201298269804a60cfa0129826b804a60ca601298320804a60d920129860a804a6084201298333804a612620129849a804a61636012980948086600020219801c80866032a021983bd82a02032b001900cac3134032b071700cac1c84032b04d300cac19a4032b06e100cac122c032b049100cac2cf4032b09c504ff404a607ee012980c78065201c300190070c280c01c303190070c10a401c300e90070c113401c304330070c313401c307170070c1c8401c304d30070c19f401c304d70070c194c01c3048d0070c1cf401c306690070c1b8401c3048b0070c190401c305cb0070c179401c30b4d0070c2ee401c30bf90070c196c01c309f50070c2c4c01c30b610070c24c401c308c90070c24d401c307130070c124401c307230070c248401c306f10070c247c01c307030070c271401c301290070c07d401c30c470070c27fc01c300390070c078c01c300e1010cc298404330ad5010cc1b240433038b010cc2d7c04330ac1010cc0d54043301b9010cc1ce404330535041b403860cd200e1826880386085200e1850180386063200e1807480386089a00e184cb803860c8200e180728038601c2021982e5808661772021981098086608320219849882f3a01c300190070c039401c300390070c19a401c304d10070c10a401c30a030070c0c6401c300e90070c113401c309970070c10cc01c30c4d0070c1c5c01c307210070c134c01c3048b0070c190401c306fd0070c020401c300150070c000401c304190070c0ed401c303c10070c124401c30acf0070c2714042d0015800c8005608660015821480056025e001584d48005614b604868000c0064000306410000c280c000303190000c1e9c000307af0000c1bb4000307070000c312c00030c4d0000c1c5c000306690000c1b84000304290000c20ac000308490000c02ec000306db0000c1884000307e10000c0004002b0005000ac1644002b0485000ac28bc002b0a2b000ac0ccc002b0723000ac00540e6100bb800c802ee0dda00bb8383802ee189600bb8626802ee0e2e00bb8214802ee001a00bb8008802ee090e00bb831d802ee115600bb832c802ee0de200bb82b2802ee00120730804cc006401330a03004cc0f0401330319004cc313401330717004cc1c84013304d3004cc19f4013304d7004cc194c01330429004cc19040133006d004cc24c401330713004cc247c01330921004cc0264017700bb00704085e0032021780f18085e00720217837e8085e189a021783728085e10f60217843a8085e0cce021785298085e0402021783898085e031a021783818085e188e09448109c00640427044d0109c122c04270c4d0109c1c5c042707210109c134c042704910109c271404270acf0109c1bb4042707070109c312c042709390109c10cc042706030109c2d8c042701dd0109c01dc0427007b04df40776003201dd82e5807760bca01dd8389807760e0601dd862380776083601dd84ac8077615be09be8074c006401d306490468402a6182a00a985fc802a60dfa00a98040802a60cd200a98370802a6091600a98527802a60cfa00a9826b802a60ca600a9839f802a60dfe00a98070802a601ca00a98071802a601d200a980ee802a603d200a980548084e0e6a021384e28084e127e021384278084e107e021380c68084e1056021384248084e09c60213826d81882015300190054c190401530bf90054c1b9401530c150054c184c015306ff0054c0c64015307a70054c1ebc015306690054c1b8401530c4d0054c122c015306fd0054c2a04015302cb0054c0b44015307190054c2a7c015306ef0054c083c015300a90109c1644042705930109c201c042708190109c171415fd00a9833e802a609ae00a98329802a6124200a981ff802a6091600a9837b802a6145600a9828b802a60a3200a984e9802a6109a00a98435802a60152086e8108c1644042305930108c2864042308070108c0c2415fd020f83208083e0f4e020f83d78083e066e020f85168083e0b22020f82c98083e100e020f83f08083e152e0a1e80ccc00640333040300ccc19cc028d0073800c801ce03320073832d801ce0e2e00738390801ce09a600738527801ce0cfa0073826b801ce0ca60073839f801ce138a0073849b801ce13da0073839a801ce0de60073837c801ce076a0073818c801ce06d20073861b801ce03b200738106801ce032a00738333801ce182a00738040801ce00e6020f82198083e0ce6014680cac0064032b019900cac0654041f065b0107c18ac041f08e70012408360032020d838b808360e42020d8379808360cb6020d8364808360dca020d80408083600e6020d83338083611ce043280ecc006403b3066b00ecc207c03b308af00ecc0b6403b302d500ecc1bbc03b3071900ecc17bc0dc901b1800c806c60e2e01b18390806c609a601b1833e806c609ae01b18329806c6123e01b18490806c602a201b1839a806c60c6201b181b5806c614fa01b183fd806c6104201b182d1806c60b4a01b18154806c6050a01b1850a81dca02a3071700a8c1c8402a304d300a8c30ac15110071800c801c60dfa00718626801c6004a00718333818aa00db06410036c0c64113d) (ReplayFast.packedGroup 3 0x190114c191c04530c230114c2ee4045306fd0114c0fdc045303690114c1924045308f10114c0e04045309eb0114c168c183d0163800c8058e0c8e016382108058e189a016383338058e1846016385dc8058e0dfa016380d18058e14060163838b8058e0e42016382698058e0cfa0163826b8058e0ca6016382458058e0852016383798058e043a016381da8058e0c46016384978058e0446016381ba8058e06460163818f8058e1042016384fb8058e0ff6016383788058e123e016385008058e02c6022984e980682044b06470112c308c044b088b0112c0a3c11510223800c8088e0852022383118088e189a0223838b8088e0e42022382698088e0cfa0223826b8088e0ca6022385568088e0f5e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16383908058e09a60163833e8058e09ae016383298058e09b2016382468058e0e7a016383348058e0dc2016382458058e0852016385dc8058e01ae0163837e8058e0432016382268058e1846016383238058e0436016381148058e0de6016380b1805ce02e6017980c6805e602f2022b8341808ae14fa022b85c8808ae0df2022b85c9824820453) (ReplayFast.packedGroup 1 0x163800c8058e189a016383338058e14a6016383898058e0e06016386238058e14060163830e8058e0842016380a98058e0e2e))))
def a12 : List (Nat × Nat) := [(0,0x11008003b81c20cf05702800a0030017008002200e), (10,0xf1077037819e0ae04801c40a202e), (54,0x3e41e20e10678304168084), (56,0x3661a408003841820ae048021010006e03601a006202e), (57,0x31183c410007102f815006201f), (76,0xbf2140070833c1820b4057028010004101f00c005c020), (84,0x35886c81dc0e106782b814008001f00f007002e010007c02200e), (93,0x10007883841bc0dd06c82b814002e0088034016009), (112,0x6942000ee070833c15c0a004800b804000e), (116,0x1dc0d0067828013e084), (148,0x100077038419e0ae05001c40a0040017008002200e), (168,0xc4617e04001fc0fa07903701780a801f), (177,0xd984441fe0ae02080b804000e), (202,0xd984781fc0ae017008003e00e), (204,0x1b20d203b81c20d0067824410804e), (216,0x1dacc4617e08003f01f00f107082f817a0b905a02cc15e08003701780a801f), (236,0x31186901fe0f1070833c15e084), (238,0xd2850023e0c0057020007c030017008002200e), (262,0x62307883841800ae04201c409c031), (263,0x8003fc1fa0ee070834019e0a0), (264,0x4001fe0fc07703781ba0d906b834019e09c), (265,0x34a14007f02b813c090040010405c00e), (267,0x69028011f078830015c08003f817807c030017008002200e), (268,0x188caa81b308882000e2054020808003e00e), (270,0xd3a1110700338100071037015004000e), (271,0xd983841bc0be057027c12202e), (272,0xd983841bc0be057027c11c02e), (273,0x2e010007083781a00b4057027c100071037014006002e), (274,0x2000ff07b83b81c20b705a02cc13e084), (276,0x7f83c419e0b4059827c10801e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cb0097c0724025f01c70097c045c025f091f0097c1c64025f09b70097c1ce4025f029f0097c224c025f06810097c146c025f05130097c1bc4025f06ef0097c2264025f01610097c2244025f01ab0097c0684025f023d0097c02040865000d800c800361406000d81e0800361072000d841d80036189a000d838b800360e42000d8269800360dda000d8383800361896000d8334800360dc2000d8268800360916000d821480036025e000d80a9800360352000d8100800360ace000d82e5800360aca000d8333800360dfa000d80f080036182a000d821980036132e000d8040800361092000d8415800360026000d81e2800360792000d82368003604ee000d815c80036041a000d810d80036150a000d80038003606f2000d81b08003617ee000d839180036185a046a8003c0064000f02b90003c0f24000f05650003c159c000f06ed0003c1c1c000f0c4b0003c19a4000f06e10003c10a4000f0beb0003c1e24000f05610003c08fc000f06db0003c11ac000f000d0003c001c0e61021b81ad8086e048a07888106c0064041b036f0106c1834041b024503c44080607820201833e8080609ae02018329808060c56020180368080612620201848f808061512092080d4c006403530c4d00d4c122c0353042900d4c11340353064900c74038e003200e3837e8038e140600e3841c8038e107600e386268038e0e2e00e383908038e09a600e382458038e0cd200e382148038e0d9200e383728038e010200e383338038e033e00e38071806a6022601a980d48080612920201807c80806171a02018226808060912020184678080606e6022280cfc21ec033f0201043a404be0032012f8501804be1072012f841d804be189a012f838b804be0e42012f8269804be0cd2012f8268804be0916012f8214804be041a012f837e804be03c2012f80cf804be1352012f8219804be002a012f80978086e06de021b81b98086e090e021b831d8086e0426021b83728086e0cce021b85638086e089a021b84cb8086e127e021b84a48085a042708390109c104c0427083b0109c103c042707170109c1c84042704d30109c19f4042704d70109c194c0427062b0109c199c04270c150109c0bbc042702eb0109c224c0427098b0109c247c04270a890490408360032020d850180836082e020d8626808360e2e020d83908083609a6020d833e8083609ae020d8329808360cd2020d8268808360916020d821480836083a020d858980836165e020d85b2808361566020d849080836089a020d84cb80836133a020d84a480836042606c880a9c006402a70a0300a9c00e402a701530106c105c041b0c4d0106c1c5c041b07210106c134c041b067d0106c19a4041b06e10106c122c041b04290106c05cc041b01790106c1134041b09c50106c30ac041b083b0106c20e4041b09b90106c24fc041b06f90106c2654041b06410106c0784041b041d0106c2c4c156501e1800c807860c8201e181fb807860e2e01e183908078609a601e1833e8078609ae01e18329807860dfa01e183388078611ce01e18333807860dca01e181e08078604fa01e183d7807860f4e01e180d1807860dde01e18448807860e3201e180e58078603a601e184908078614860a2c80d1c19f4034704d700d1c194c034701b900d1c06fc0347091f00d1c0cac0ded0179800c805e6091601798626805e60e2e0179820b805e602a6017980b9805e6140601798214805e607ae017980bb805e616260179837e805e602f200c5800c80316089a00c5831e80316085200c583248031607ee00c580f080316034600c58501803160cb600c5862680316091600c581b48031606e600c581bb8031606ea00c581b880316092200c5806280836031e020d837280836041a021b83338088a031f063d00c7c1c5c031f072100c7c134c031f067d00c7c135c031f065300c7c1764031f023b00c7c22dc031f02c900c7c0b3c031f07a700c7c0fbc031f071900c7c1bbc031f00cb00c7c0634031f03fb00c7c31e4031f0a2d00c7c072c1241018d833e8063609ae018d8329806360dee018d84db806360656018d829180636123e018d80dc821620197083b0065c20e4019701bf0065c074c136d00c5800c80316085200c5850180316091600c58626803160e2e00c580a980316082e00c580b98031602ee00c582d18031603c200c583908031609a600c5833e8031609ae00c583298031617d200c5837c80316137200c5841780316106a00c581fe80316031a00c5860a803160dca00c580628032e0196018f838c8063e0dde018f85f38063e052a018f84488063e17fa018f848f8063e0272018f85fd81bda031b001900c6c0fbc031b063d00c6c10a4031b064900c6c3134031b042100c6c199c031b0a8700c6c1b24031b062d00c6c2f9c031b07d900c6c1e2c031b02a703b5405e6003201798324805e607ee017980f0805e602a601798501805e60e2e01798390805e609a60179833e805e6180201798478805e60dca017981f7805e60cce017984dc805e6119e06f880bbc006402ef063d00bbc192402ef060d0542405c60032017180a9805c614060171832d805c6092201718626805c60e2e01718390805c609a60171833e805c609ae0171826c805c6091a0171839e805c6091601718214805c6081a017180c6805c6031e017180be805c602e2017780bb805e6091201798341805e602e60179804c805e6089a01798324805e60c7a0a84804cc0064013301e1004cc038c01330039004cc124401330c4d004cc1c5c01330721004cc134c013306ed004cc1c1c01330c4b004cc19a4013306e1004cc122c01330195004cc271401330c2b004cc319401330c15004cc1b940133084f004cc2c84013309e1004cc20fc01330ad7004cc0f4c01330719004cc1bbc013303cf004cc311c013302c5004cc1c0c0133009900bcc0ac402f3029500bcc09fc02f3064f00bcc1fdc02f3041300bcc103c106d00998214802660c56009880b9c280c02e7072100b9c134c02e7031900b9c2fa403a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x48b00d0c10a40343044d00d0c18fc0343066100d0c1ebc034308b700d0c068c034302cf03774054e0032015386268054e0cce0153860a8054e0b960153837e8054e1256015383768054e14ae015386238054e0e0a015382b28054e0ace0153838b8054e0e42015382698054e0e0e015386258054e0cd2015383708054e09a2015382458054e0866015384ef8054e024a015385c68054e021a00128097c0064025f05cb0097c1bf4025f037d0097c102c025f0c4d0097c199c025f0c150097c0f04025f083b0097c103c025f08390097c1c5c025f07210097c134c025f067d0097c135c025f06530097c1234025f073d0097c122c025f035f0097c0d84025f03550097c2484025f07230097c2a24025f) (ReplayFast.packedGroup 2 0x6ae003201ab82e5806ae0dfa01ab8245806ae189a01ab838b806ae0e4201ab8502806ae107601ab8207806ae0de601ab81e0806ae09a601ab833e806ae09ae01ab8329806ae022e01ab808e806ae090e01ab8242806ae06ba01ab8490806ae151201ab848f806ae053e089280d0c006403430c4d00d0c1c5c0343072100d0c134c0343))))
def a13 : List (Nat × Nat) := [(3,0x3b01820b505802b815a08f017004401a009), (6,0x2fc0e106f034019e0c105702000fe06e02f00f805c020), (76,0xd204441fc0cf05702000a0030017008003e00e), (98,0x4441de0cf05702000e206e02800b804001e), (101,0xd6217e04001fc0dc05e02a00f8076037), (113,0xd205f81c20de06002b810007f03701780a003e017008002200e), (151,0xbf03c41da0e4070830416a0ae05682000fe06e02f013c07c02e), (169,0x2d415c0ac04801ec0ee06e02f013c05c020), (184,0x11107f02b810007103780b804000e), (185,0x65f0b003f81a20cf04001500a0020), (187,0x1e20e4068033c13e084), (188,0x2220cf057027c10007f037014005c020), (198,0x35885f81c20d904001fc0dc05f02b015007c037), (199,0xc4617e08003841a00cf060827c11c08003f81b80a801e), (207,0x31186cc2fc14006002000fe06e02f00f8060020), (208,0x4001c20d006082b814009103f81dc05c01e), (209,0x1ac41c20d903f81dc0a8037), (212,0xbf04001c20d0067830415c08003f81b805c01e), (213,0x2fc0f1076838419c0c105a82b810007f037014407c02e), (240,0x31186901e20e1068033c12208403f81ec0ee054), (256,0x35885f81e20e106f034019e0c105a021010007f03701780a803e), (262,0xf1077833c1780b505802b4118071), (265,0x6230bf04001e20ec07083341920c1050821010007f03701780a803e), (269,0x3c41ca0bc05a82c015a08c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd8589803f6083a00fd844b803f6165200fd85ca803f6089a00fd82f2803f60e2600fd8381803f6188e00fd85fc803f6169a00fd8208803f6189a00fd838b803f60e4200fd8269803f60cfa00fd826b803f60ca600fd8334803f60dc200fd8245803f6064600fd8360803f60b7a00fd81c3803f6080e00fd832e803f6164600fd841d803f603e200fd80f1803f613fe00fd85b1803f616b600fd8470803f611ea072a803ec006400fb0c4d003ec1c5c00fb0721003ec134c00fb067d003ec135c00fb04d9003ec123400fb073d003ec05f400fb0183003ec061400fb06fd003ec1a0c17810035800c800d6085200358315800d6078200358191800d6119200358318800d6092200358626800d60e2e00358390800d60c8200358379800d609a60035833e800d609ae0035826c800d6091a0035839e800d6036a0035801a801f602fa007d80c1801f60dfa007d834182f02006b0019001ac0f04006b0429001ac18ac006b0323001ac3134006b0717001ac1c84006b04d3001ac122c006b08c9001ac18c4006b0491001ac06dc006b06f7001ac17dc006b03ff001ac26dc006b01b9001ac0704006b0641001ac2b1c006b044d001ac2694006b0c2b001ac1bcc006b0401001ac0fd4006b007d001ac3054006b0a53001ac27c4006b0713001ac074c006b0035007ec1c0c01fb0839007ec291c01fb0c47007ec078c01fb00fd008ec2b5c023b0487008ec1ad4023b0433008ec09f41591007d800c801f60852007d8315801f60782007d8191801f61192007d8626801f60e2e007d8390801f609a6007d8245801f60c62007d8248801f6036e007d837b801f60b36007d82fb801f60652007d84db801f60372007d8377801f60382007d8320801f6158e007d8226801f6134a007d8615801f60de6007d8200801f60806007d833e801f60dda007d8383801f61896007d8334801f60dc2007d8301801f60dfa007d808e801f603d6007d808b801f6090e007d8352801f60672007d8317801f60532007d8450801f60f6a007d8235801f6042a007d803e8049608660125849c80496024a0a8c808bc045c025f00fd042b404760c06011d837e804760c56011d81e0804760646011d8464804760e2e011d83908047609a6011d80db804760dee011d82cb804760bee011d819480476136e011d80e0804761856011d8320804760de6011d8200804760806011d833e8047609ae011d83298047602a2011d841c804761242011d8352804760676011d8391804760d4e011d831780476022e011d810a80476171a011d808780582007f0019001fc20ec007f040f001fc20e4007f03c1001fc100c007f0c4d001fc1c5c007f0721001fc134c007f067d001fc135c007f0653001fc1bb4007f0707001fc312c007f048b001fc10a4007f0567001fc172c007f0565001fc199c007f06fd001fc3054007f015f001fc1bcc007f003f008ec0c9c023b0671008ec0684023b09a5008ec18d4023b09c7008ec2e34023b0117008ec0474025f04870097c1214025f00810097c247c025f0a890097c06dc025f06a504db4020607820081814f8020606920081819881a1a007f0019001fc3134007f0717001fc1c84007f015f001fc1bcc007f012f001fc199c007f0c15001fc172c007f06fd001fc1594007f0567001fc20e4007f083b001fc0f04007f04d3001fc1bb4007f0707001fc312c007f0669001fc1344007f048b001fc10cc007f09df001fc0494007f0081001fc2e34007f010f001fc0434007f0161001fc1134007f063f001fc08ec007f003d001fc03e4007f0153001fc1ebc007f08b7001fc068c007f02cf0377400f6007a003f801f81cc202a7001900a9c122c02a705cb00a9c1bf402a7043300a9c049402a70c4d00a9c1c5c02a7072100a9c134c02a7066900a9c134402a709df00a9c2e3402a7010d00a9c199c02a70c1500a9c020402a7015300d5c21240357082b00d5c09dc000d0161849c824fa02bf001900afc313402bf066700afc305402bf05cb00afc20e402bf083b00afc0f0402bf06ed00afc1c1c02bf0c4b00afc122c02bf042900afc190402bf031900afc06a402bf000d00afc07841271012f800c804be189a012f8333804be182a012f82e5804be0dfa012f841c804be1076012f81e0804be0dda012f8383804be1896012f8245804be0852012f81bd804be025e015f82448057e0c82015f80d48057e001a015f80f0824e2025f00190097c172c025f06fd0097c0dec025f08390097c20ec025f03c10097c3134025f07170097c1c84025f04d30097c19a4025f06e10097c122c025f04290097c0fdc025f01ab0097c04bc02bf01af00afc2e3402bf065700afc277402bf067100d0404be0032012f81fb804be0356012f82e5804be0dfa012f81bc804be0816012f8626804be0cce012f860a804be1076012f8207804be1072012f81e0804be0e2e012f8390804be09a6012f833e804be09ae012f8329804be091a012f839e804be0916012f80b0804be025e015f81ab8057e06be015f81a88057e1256015f85558057e038e015f848f8057e036e015f80af80726136e01c980e781ce2038f029f00e3c0e540f59012f800c804be0b96012f837e804be06f2012f8626804be0cce012f860a804be1072012f8209804be1076012f8207804be0782012f838b804be0e42012f8269804be0cfa012f826b804be0ca6012f8245804be1242012f8544804be0396012f80e4804be123e012f838c804be136e012f814f804be0f5a012f8158804be0d02012f81cb804be0b1a012f8377804be025e01c783e18071e058a01c782df81e3a02c3001900b0c0fdc02c301ab00b0c102c02c30c4d00b0c199c02c30c1500b0c172c02c306fd00b0c20ec02c3040f00b0c20e402c303c100b0c1c5c02c3072100b0c134c02c3067d00b0c135c02c3065300b0c123402c3073d00b0c122c02c3035d00b0c0d8402c3035900b0c0d4c02c3092100b0c24ac02c30a8900b0c071c02c30aab00b0c247c02c3073900b0c0a7c02c301610115c224c0909) (ReplayFast.packedGroup 3 0xfd803e803f6091600fd8626803f60e2e00fd8390803f609a600fd84d0803f607ee00fd833e803f609ae00fd8329803f6085200fd81e0803f6112e00fd8315803f6165200fd85ca803f6139200fd807e80496023a0125849d8049610aa012580fa804960826012584908049606a201258328804960f3a0125815280496145a0125838c8049603a60a42808ec0064023b06fd008ec10a4023b05cb008ec18ac023b0987008ec0f04023b0b13008ec1074023b0897008ec2ca4023b0b95008ec2724023b044d008ec3134023b0717008ec1c84023b04d3008ec122c023b01e3008ec07ac023b0b63008ec27bc023b032705de403f6003200fd837e803f6085200fd82e5803f60c5600fd84c3803f60782))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5e50092c1c4c024b07030092c2c4c024b09870092c01f4024b048b0092c3134024b07170092c1c84024b04d30092c2684024b04170092c19a4024b06e10092c2a54024b03f90092c047c024b04330092c2b4c024b092905c7403f6003200fd837e803f617f200fd8210803f6162600fd8208803f612ce00fd85a6803f60b9600fd820e803f6130e) (ReplayFast.packedGroup 0 0x92c0064024b06fd0092c172c024b))))
def a14 : List (Nat × Nat) := [(26,0xf107083241820b405701e40ee02e), (30,0xb5009c04c0104042011), (31,0xbf03c41c20c105a82b810007f037017807c02e), (62,0xae03f81bc09e02e), (64,0x3e41ec0f107083241820b5), (126,0x1d60e106082b80fe07903b01c009e02e), (139,0xa701c40dc05e02d813c09a00e), (142,0x2fe0e106703201820ae03801b80bc02e), (146,0x29c0ae04001fc0e004f024810405c00e), (176,0x6b12d405f823c09004001fc0dc05402080f803e00e), (227,0x4001fa0f907b03a01820b5)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12d8626804b60e2e012d8390804b609a6012d833e804b609ae012d8246804b60916012d81f0804b600ee012d8219804b617ae012d85bb804b6162a012d856e804b616ce0b8e808dc0064023705cb008dc179402370713008dc1c0c02370c47008dc2fe402370b4d008dc25640237094b04df40146003200518626801460e2e00518378801460e4200518269801460cfa0051837c8014609160051837e801461772005185f4801461626005185a6801460b960051820e80146130e005183348014609a20051821480146025a0051808d801460912005185b28014600a2012f8226804be07c6012f844b804be1136012f8219804be16c6012f84cb804be01ca01dc808dc00640237012d008dc1bf402370bb9008dc124402370b13008dc2d3402370987008dc313402370717008dc1c84023704d3008dc122c02370669008dc0fdc0237007d008dc046c025f012704d9404b60032012d837e804b60b96012d82f2804b60e26012d8381804b6188e012d8589804b6130e012d834a804b6140e012d856981132024f0ad104ee4014600320051824580146189a0051838b801460e42005182698014617d20051837e801460b96005182f2801460e2600518381801461626005185fc80146169a0051820e80146130e005182148014616ca005183068014615720051822680146025a0051836480146024e005180aa8014602b2005185b180146032a0051858880146179a0051855980146162a005181f0801460c22005184df8014613320051856c8014600a2012f81c6804be10e6012f81a7804be07da012f856d81e0a024f00190093c10a4024f06fd0093c1074024f09870093c2c4c024f0b650093c172c024f05e50093c1c4c024f07030093c2ae4024f0c4d0093c1c5c024f06f10093c1c84024f04d30093c19f4024f06f90093c122c024f0be90093c04bc024f07230093c049c16a1012f800c804be025a012f8214804be0dfa012f820e804be130e012f8589804be16ca012f82e5804be0bca012f8389804be0e06012f855c804be0da2012f8626804be0e2e012f8378804be0e42012f8269804be0cfa012f837c804be0916012f85f4804be17f2012f8539804be025e0139858b804e60f0601398339804e616220139858a804e606c601398113829e2025f00190097c10a4025f06fd0097c2c4c025f09870097c29cc025f041d0097c2d94025f05cb0097c1794025f07130097c1c0c025f0ab90097c1834025f0c4d0097c1c5c025f07210097c134c025f067d0097c135c025f06530097c0d3c025f03b90097c0e34025f09210097c0d84025f09e90097c2c54025f01330219404b60032012d8214804b60dfa012d820e804b6130e012d8589804b616ca012d82e5804b60bca012d8389804b60e06012d855c804b6189a012d838b804b60de2012d8390804b609a6012d833e804b60df2012d8245804b617d2012d8623804b617f2012d84e6804b60866012d85b1804b6162e012d8099804b602aa012d81df804b614e60bac8045c0064011706fd0045c1074011704290045c2c4c011705cb0045c261c011706c90045c225c0117048b0045c3134011707170045c1c84011704d30045c1134011709c50045c1794011707130045c1c0c01170c470045c2fe40117041f0045c27d401170b4d0045c19f4011704d70045c194c0117048d0045c1cf4011706690045c1b840117012f0045c1be4011706950045c057c011701530045c0efc011703bd0045c247c011709210045c05f4011704890045c27340117060d0045c10cc01170b630045c070c011701550045c078c011709e90045c2a2401170bb10045c04b4011704870045c060c011704070045c0d04011707370045c06d4011705330045c2cb4011708370045c290c011709b70045c072c011701390045c1d2c011709f10045c022c10fd0183800c8060e130e0183837e8060e1626018383068060e13ea018385a68060e189a0183838b8060e0e42018382698060e0cfa0183826b8060e091a0183839e8060e0852018381c68060e14ee018381a98060e06c2018383368060e06260183839c8060e0d320183829a8060e106e018382078060e0372018383e28060e049e06ee80bec1c5c02fb072100bec134c02fb067d00bec1be402fb069500bec2d3402fb04d700bec195c02fb0b3500bec078c1769015f800c8057e0dfa015f82e58057e0bca015f83898057e0e06015f86238057e189a015f838b8057e0e42015f82698057e0cfa015f837c8057e0d2a015f85a68057e130e015f83348057e09a2015f81928057e062e015f818e8057e132e015f85d781bca02a7001900a9c1bf402a705cb00a9c179402a7071300a9c1c0c02a70c4700a9c113402a70c4d00a9c1c5c02a7072100a9c134c02a7067d00a9c1be402a7069500a9c122c02a709c500a9c2c4c02a709f500a9c2d3402a7098700a9c135c02a7065300a9c10a402a706c100a9c103402a7060d00a9c1bcc02a709c900a9c26cc02a70bb500a9c2ebc02a701e305c4404be0032012f837e804be083a012f8214804be1626012f82e5804be130e012f8364804be112e012f85fc804be189a012f838b804be0e42012f8269804be0cfa012f826b804be0ca6012f81e0804be0c56012f8191804be1192012f80978054e123e015380a28054e0692015381988054e13a2015383d98054e0f32015382cc82892025f00190097c1bf4025f05cb0097c10a4025f06c90097c261c025f03c10097c0c8c025f062b0097c2324025f06410097c2724025f0c4d0097c1c5c025f07210097c1bcc025f041d0097c2c4c025f08970097c1b04025f040d0097c122c025f04d30097c1134025f09c50097c27d4025f0b4d0097c19f4025f04d70097c1234025f073d0097c19a4025f06e10097c1044025f00350097c2b54025f00fd0097c078c025f01eb0097c17ac025f07390097c185c025f0b630097c299c025f05bb0097c0e1c025f03cd0097c2374025f0bbd0097c1b3c025f0acd0097c23bc025f08010097c1e34025f080b0097c0ccc0f01) (ReplayFast.packedGroup 3 0xc4d0097c1c5c025f07210097c134c025f067d0097c135c025f048d0097c122c025f04330097c2f1c025f0b810097c0fe4025f0b670097c2b4c025f044d0097c022c025f09c70097c0144025f0bbd04f7404b60032012d837e804b61626012d82e5804b6083a012d84c3804b60852012d8364804b60236012d81f1804b6025a012f84df804be08da012f81ee804be00f6012f8219804be17ae012f8097804e6091201398306804e60ce601398588804e6179a01398559804e6164e0139856c804e600a2013981c6804e60c2e013985c2804e60f9a013981138244a025f0bb90097c1244025f007d05c7404b60032012d8364804b60dfa012d85dc804b60922012d8589804b613ea012d820e804b6130e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1398248804e6140a01398379804e6025e0139820e804e60852013982e5804e6130e0139844b804e60c06013981e0804e60c5601398594804e6172a01398226804e60116013985df804e6023e06f08097c0064025f06fd0097c1074025f04290097c2c4c025f05cb0097c261c025f08970097c180c025f0bb90097c1244025f09f50097c2d34025f) (ReplayFast.packedGroup 1 0x139800c804e60dfa013984fa804e6189a0139838b804e60e4201398269804e60cfa0139826b804e6177201398246804e61626013985b3804e60916))))
def a15 : List (Nat × Nat) := [(40,0x3801a00c805702000e002e), (69,0x6482b813c08003f81c008002e), (141,0xd285001800ae04000c005c020), (147,0x57e0d283c41c80d006702b809e00f), (150,0xa0030015c08003800b804000e), (151,0x6082b8100070017008002000e), (156,0xe1067030415c08003800b804000e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5cb003bc179400ef0713003bc1c0c00ef0c47003bc2c4c00ef0987003bc313400ef0717003bc1c8400ef04d3003bc19f400ef00e5003bc01dc0117097b0045c24a401170b79037c401de00320077837e801de0b96007784c3801de162600778214801de083a00778072801de1136007784fa801de189a0077838b801de0e4200778269801de0cfa0077826b801de177200778246801de00ee008b85b38022e0916008b82488022e140a008b81ec8022e00a2008b820c8022e17f2008b82108022e0836008b83298022e0d92008b85dd8022e163e008b81938022e177a008b80598022e011600fd80f5803f6023a00fd85e1803f6119200fd8477803f6146600fd834c803f60b3200fd8194803f6164600fd8536803f6069207988045c0064011706fd0045c2c4c011709870045c039401170bb90045c124401170c4d0045c1c5c011707210045c134c0117067d0045c014401170bbb0045c1b24011705cb0045c10a40117041d0045c226c011709f50045c135c0117048d0045c01dc01170b670045c122c01170a050045c1bcc011704190045c2fe401170b4d0045c194c0117073d0045c022c01fb0145007ec247c01fb0967007ec070401fb00fd008dc215402370739008dc104c023701cf008dc26d40237079f008dc290c1459008b800c8022e0dfa008b85898022e130e008b80728022e1772008b82488022e189a008b838b8022e0e42008b82698022e0cfa008b80288022e1776008b84fa8022e09ae008b82468022e00ee008b85b38022e0916008b85028022e0832008b85fc8022e169a008b83298022e0e7a008b84908022e13a2008b80fa8022e03aa008b848f8022e10aa008b82078022e0116011b83778046e037a011b80d18046e0e6e011b819f81e62011700190045c3134011707170045c1c84011704d30045c19f4011704d70045c194c011700510045c1bf401170bb90045c1244011709210045c07d40117091f0045c2c4c01170bf90045c2744011709870045c039401170bbb0045c0c9c011705cb0045c10a40117041d0045c226c011706c90045c2c7c011703d90045c1064011704210045c202c011702910045c025c01170a6f034c4014600320051837e801460b96005182f2801460e260051838180146188e005185dc801460922005185898014613ea005185fc80146169a0051820e80146130e00518626801460e2e005183908014609a60051833e8014609ae0051832980146091a00518245801460852005180288022e00ee008b83798022e140a008b85b38022e01ca008b844d8022e0236008b82268022e1252008b834a8022e0d92008b8045804960df20125808e80496166a0125856a8049612760125841c80496123e012584dd80496028a012584db804961242012580df80496039609f0808dc0064023706fd008dc172c02370987008dc2c4c02370429008dc107402370051008dc03940237089b008dc122c02370c4d008dc1c5c02370721008dc2ee402370491008dc01dc02370a05008dc1bcc023705e5008dc1c4c02370703008dc311c02370bf9008dc1084023709f5008dc134c0237067d008dc135c02370653008dc12340237073d008dc19a4023706e1008dc2b4c02370b79008dc2d1c023703f9008dc0c94023706f9008dc1c8c023706f1008dc25ec023706c9008dc1df402370b3f008dc0efc023703bd008dc247c02370921008dc04fc02370b45008dc050c106500e5800c803960dfa00e582e5803960bca00e58389803960e0600e586238039617f200e5821080396162600e5820e80396130e00e58626803960e2e00e583908039609a600e5833e80396085200e584ad80396128200e58503803960d9200e5837c80396112e00e583be8039607820b3e803bc006400ef03d9003bc1bf400ef05cb003bc179400ef0713003bc1c0c00ef0c47003bc2fe400ef0421003bc261c00ef0b11003bc256c00ef0941003bc2ad40d910051800c801460dfa00518589801460b960051820e80146130e00518334801460dc2005182148014601ca005181e58014602260051830680146164e0051803b8014616ca005180288046e150a011b82268046e132a011b83128046e1136011b858a8046e1622011b85e68046e0c22011b856c8046e071a011b830b8046e170a011b83e68046e044e0912803bc006400ef00e5003bc044c00ef06fd003bc2fe400ef0421003bc2ee400ef0987003bc313400ef0717003bc19a400ef04d1003bc122c00ef03f9003bc0c6c00ef0173003bc10cc00ef0997003bc056400ef044d003bc2ad400ef06c9003bc046c00ef00770092c01ec137d0113800c8044e0dfa011385898044e130e011386268044e0e2e011383908044e0cd2011383708044e0de6011380938044e0d42011384ee8044e07f2011385e382f5a01cb00190072c1bf401cb0bb90072c124401cb0b130072c27d401cb0bf90072c2d3401cb05cb0072c261c01cb0c4d0072c1c5c01cb07210072c134c01cb067d0072c135c01cb06530072c123401cb048b0072c10a401cb012f0072c1b2401cb012d0072c056401cb00e50089c044c024b01e90092c0654024b044d0092c04cc024b06f30092c2814024b0b670092c049402730bd5009cc2cbc02730485009cc0fe402730921009cc2b4c02730b6f009cc0eec158d013380bb804ce07f201728097c0064025f06fd0097c2fe4025f04210097c2ee4025f04910097c261c025f0c4d0097c1c5c025f07210097c134c025f067d0097c122c025f06030097c04bc026703cd0099c04e4026700e10099c2ad402670be90099c1be40267008b0099c2d8c026706f10099c0144026701550099c04cc03a100e1800c80386130e00e1837e80386162600e18306803860b9600e1821480386078200e183158038202730019009cc04bc027303cd009cc1bf402730bb9009cc124402730b13009cc27d402730b4d009cc313402730717009cc1c84027304d3009cc19f4027304d7009cc12340273048b009cc1bcc02730b67009cc04e402a706f900a9c2dbc1365) (ReplayFast.packedGroup 4 0x70c006401c306fd0070c107401c304290070c2c4c01c305cb0070c261c01c308970070c2ee401c304910070c122c01c30c4d0070c1c5c01c307210070c134c01c3007b0070c113401c309c50070c01dc01c300510070c106401c309f50070c19f401c304d70070c194c01c3048d0070c1cf401c306690070c1b8401c304330070c2d8c01c309950070c038401cb010f0072c1bcc01cb0b410072c0fe401cb011f0072c2ecc01cb01190072c121401cb04870072c022c01cb091f0072c2c8c01cb01f50072c197401cb09210072c0d74070d008b800c8022e0dfa008b820e8022e0b96008b84c38022e112e008b85fc8022e028a008b81a48022e0662008b84e88022e070e008b83cc8022e0b72066c803dc014400f706fd003dc2fe400f70421003dc2c4c00f705cb003dc107400f70987003dc10a400f7007b0045c1b24011708970045c1df4163d007b800c801ee00ee007b8028801ee0832007b837e801ee0b96007b82f2801ee0e26007b8381801ee188e007b85dc801ee0922007b8589801ee13ea007b84c3801ee189a007b838b801ee0e42007b8269801ee0cfa007b826b801ee0ca6007b8334801ee0dc2007b8245801ee0852007b80fe801ee0406007b848f801ee0df2007b8556801ee16f2007b81fc801ee0632007b8219801ee0de6007b8502801ee0226007b85a1801ee021a007b862d801ee1692007b803d826fa00ef0019003bc1bf400ef))
def a16 : List (Nat × Nat) := [(40,0x5702000e002e), (59,0x5701c005c021), (61,0x57027c0e002e), (69,0x4001f20ef07203841a00cd0648304108070), (112,0x1c20c105702400e002e), (137,0x19c0ae03800b804000f), (153,0x197c2c00fe078839019e09f04202000a8020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9c50004c01dc001305cb0004c1794001307130004c1c0c00130c470004c19a4001306e10004c0f34001306250004c2d8c001300390004c082c16110005800c800160dfa000585dc8001609220005824580016189a0005838b800160e42000582698001600f60005822680016138a0005803b8001600a20005820c800160b96000582f2800160e260005838180016188e000585898001613ea0005820e800160836000584c3800160cfa0005826b800160ca600058246800160e7a00058334800160dc200058214800160d920005844b8001601c20005837c800161776000580fb800160866000585b180016132a00058490800160072000580878001601ca0005833b8001607f2000585a0800161612000582448001614e60005818b800160e4600058378800160016000581c78001606a2000585ae8001606be0005839c8001600420005800480016000a00118375800460d12001183108004600be001181e380046005e0011808181d0a001700190005c3134001707170005c261c001706fd0005c1074001704290005c2c4c001705cb0005c1b24001708970005c0144001704190005c1c84001704d30005c19f4001704d70005c194c00170bb90005c1244001700e10005c1be4001701f70005c2484001700e50005c19dc0017007b0005c11340017048b0005c271400170bbb0005c2d8c0017010f0005c19a4001706e10005c2654001709f50005c12340017073d0005c0fe400170b410005c1224001703170005c1bc400170a730005c1c8c00170bf90005c2c7c001701fb0005c247c0017004d0005c0b6c001700390005c10cc001700770005c2f2c0017034b0005c0cfc001706990005c11ac001705eb0005c002c0023084b0008c0f2400230011007ec1f7c01fb0263036d40396003200e5837e80396177200e5824880396091600e58626803960e2e00e583908039609a600e5803d80396089a00e584e280396162600e584c3803960cfa00e580288039601c200e585dd8039616c600e580878039609ae00e58329803960df200e580fb80396124200e58334803960dc200e584ca80396086600e5820e80396085200e582e5803960d9200e5844b8039600ee00e5820c8039613ea00e58246803960e7a00e58206803960c1a00e5810380396161e06f28070c006401c306fd0070c107401c304290070c2c4c01c305cb0070c261c01c306c90070c225c01c30bf90070c014401c30b1f0070c2ee401c304910070c122c01c30c4d0070c1c5c01c307210070c134c01c3007b0070c113401c309c50070c01dc01c304190070c108401c309f50070c106c01c3067d0070c135c01c306530070c19a401c306e10070c123401c3062b0070c038401cb03cd0072c2e0401cb03270072c2ef401cb0bc70072c1bcc01cb0b670072c044c01cb07230072c02cc01cb0b9b0072c045401cb010f0072c121401cb0bc30072c232401cb08ef0072c28cc01cb06990072c166401cb03290072c2c8c01cb0a6d0072c0d240f31) (ReplayFast.packedGroup 4 0x4910005c0014001701fd0005c247c00170bcf0005c106400170b130005c261c001704290005c19dc0017060d0005c1bcc0017000b0008c10cc0023011f0008c0464002304850008c121c002303490008c0d74070d000b800c8002e0dfa000b85fc8002e00f6000b82268002e1772000b803b8002e130e000b85898002e00a2000b820c8002e0852000b80028002e179e000b80048002e07f2000b833b8002e0c1a000b80898002e032a000b80878002e081a000b86268002e0e2e000b83908002e09a6000b833e8002e0922000b81018002e0df2000b826b8002e0ca6000b80fe8002e123e000b82e58002e0916000b830f8002e126a000b800580046070e001181a4800460da2001184f780046111a0b7c8005c0064001709870005c1bf400170b130005c18340017040d0005c0024001703f90005c014400170bb90005c001400170bcf0005c1244001701f90005c080c001700770005c122c0017035f0005c2f440d310009800c8002600f6000982268002600ee000980288002608320009837e800260b96000982f2800260e260009838180026188e000985898002613ea000985dc80026169a000984c380026189a0009838b800260e4200098269800260cfa0009826b80026091a0009839e800260012000b82198002e179a000b83798002e16ce000b808980712001300190004c0014001306fd0004c2ee4001304910004c122c00130c4d0004c1c5c001307210004c134c0013007b0004c11340013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2590010c173412d90011800c8004606ba00118198800461026001181a48004607c6001185fc80046169a001182cc800460b2e0011844980046122a001181f4800460b82001184348004607da098a8005c0064001700090005c0fe400170c4d0005c1c5c001707210005c134c0017067d0005c135c001706530005c0144001706fd0005c2ee40017) (ReplayFast.packedGroup 0 0x430ab10010c0fa40043))))
def a17 : List (Nat × Nat) := [(2,0x5701c008002e), (4,0x5701c00a002e), (5,0x5802b80e002e), (8,0xd285002000fd07c83c41de0e4070835c1a00ce06683241800b104201f00c0020), (16,0xd984001fc0f907203601920c005e82d01620ac0548294142039)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1608 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1608 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1608 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1608 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1608 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1608 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1608 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1608 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1608 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1608 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1608 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1608 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1608 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1608 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1608 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1608 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1608 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1608 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1608 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1608 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1608 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1608 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1608 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1608 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1608 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1608 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1608 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1608 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1608 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1608 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1608 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1608 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1608 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1608 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1608 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1608 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1608 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1608 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1608 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1608 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1608 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1608 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1608 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1608 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1608 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1608 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1608 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1608 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1608 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1608 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1608 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1608 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1608 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1608 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1608 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1608 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1608 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1608 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1608 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1608 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1608 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1608 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 51, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1608 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4019) : outRef i%2≠0 → outRef i/2<1608 ∧ newAt (outRef i/2)=i := by
  by_cases he0_31 : i<1984
  · by_cases he0_15 : i<960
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
      · by_cases he7_11 : i<704
        · by_cases he7_9 : i<576
          · by_cases he7_8 : i<512
            · have h := routePg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := routePg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
          · by_cases he9_10 : i<640
            · have h := routePg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := routePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
        · by_cases he11_13 : i<832
          · by_cases he11_12 : i<768
            · have h := routePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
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
    · by_cases he15_23 : i<1472
      · by_cases he15_19 : i<1216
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
            · have h := routePg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
        · by_cases he19_21 : i<1344
          · by_cases he19_20 : i<1280
            · have h := routePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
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
      · by_cases he23_27 : i<1728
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
  · by_cases he31_47 : i<3008
    · by_cases he31_39 : i<2496
      · by_cases he31_35 : i<2240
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
      · by_cases he39_43 : i<2752
        · by_cases he39_41 : i<2624
          · by_cases he39_40 : i<2560
            · have h := routePg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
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
    · by_cases he47_55 : i<3520
      · by_cases he47_51 : i<3264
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
      · by_cases he55_59 : i<3776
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
        · by_cases he59_61 : i<3904
          · by_cases he59_60 : i<3840
            · have h := routePg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4019 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4019 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4019 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4019 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4019 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4019 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4019 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4019 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4019 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4019 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4019 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4019 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4019 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4019 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4019 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4019 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4019 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4019 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4019 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4019 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4019 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<4019 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<4019 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<4019 → wantedMask (newAt (1472+i.val))=get4 s18 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<4019 → wantedMask (newAt (1536+i.val))=get4 s18 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 8, newAt (1600+i.val)<4019 → wantedMask (newAt (1600+i.val))=get4 s18 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1608) : newAt i<4019 → wantedMask (newAt i)=get4 s18 i := by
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
  · by_cases he13_19 : i<1216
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
    · by_cases he19_22 : i<1408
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
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
