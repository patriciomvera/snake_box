import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xf885fc1bb03e417f4ece3ad83cd0f3c5db19a83ce0eb85bf0ea86b40eb05bd0de837619a03791990663194033e16ec32f17e8334175c0fe16e857e01a4560157855a15544490c243a20f6ce9f0f240f803dc3c30f080f50dcc05f017836b0da81313a7804e03bc04903a80d802a403c else 0x11e847c11ec8a80fb03e720103ea22988020ec87d60ed07d40d4434a0d247d20d3434c1ff43471f3834f0d388200d207d11ff0efe3be0ef03b48eba3aa07ab3bbced13b18eb9051c1061f847e03bb8ee83b40ec53ae00701e9079b3b9cee13b3cec43adcea5149851b147c5210f94601) else (if page < 3 then 0x1dd07753c48f103c34f073bd4eed3b98ed53afcf0c3af87051bcc6f422b06f522b8f0b3bccebd1b206ca22586cb225c9063c10ef21924654214484b195c84c243c658213492b244091f20dc83920e8836240c8382468603181880617007da1f5c5c41f60f033bfcef93bc4eea3aecea9 else (if page < 4 then 0x3184d3b3188d3634f0c6634dcd3a35a4c2d342cd663594be935846702f08ced3468d3d34bccdc3424cd73418b562d60d072c8cd083410b1f32c0cae3368ab23350aaf15b0cb32ef0ae02e68b952d2cb492d20b0c2c28b092c20af92ba4ae82b94a932a44a902a3c7611d9c7681d8c769 else 0x25c897325e8e4925d8e483a3497425ec97725e4d423520d45351ce953498d2b38ecd273a00e3a3a40e8e33e4cfe3888cfb39f4cfc3880e863144e472f38bca386cbcc38c8e182f34e3c3868e303820e0738ccb5a2d70b5b2ca8b282c98e242ae4ab83824e05381078c1e0c788319cd38))) else (if page < 7 then (if page < 6 then 0xb002bb22187c810542dc1598562000066032b054f26f49b5268099e26389312490913241c8f623808c622d48a1226485e21087ea1ecc7061bd86dc1b30688197464017845c8163454312303ed0ed83580ad414a042c0ba01dce7239cce983964e82352c9442500943250896925d496a else 0x3c949a12658994233c885221088321f8814204c812204480e1fc47ed1fb07eb1f107c21ee47b81b9c6e61b946e31b806df1b786ad1aa06a51a906a31a885ea17a45e8178c5aa16a45a416885a1104040f103840d1030408100c4000ffc3fc0fec3f60fd42d40b4c2d20b2c2ca0b102c3) else (if page < 8 then 0x2bb4bdd29bcc462988c082984bfc2c90b112c38ab42aaca972a54a662970a99296c66e1fa091b245c901159c56b15a85690f543800df87ae220879d21f487b21f087a19943e60f7c3c60f143b00e9c3a50dbc36e0db03e90ecc39e03ec0f203c00ed0354060014c04f01300393ca8f29 else (if page < 9 then 0x31f444c38fca2117bc289008485828586d11e40b8d33acd281e441280198c910e4c88a1ae4887049c12a1a28d7701d8a9816b4acd365837c360892a38a8ce13388e0f3314e00331ccc637fce7e3a20e7f39f0e0d2fb8e0c382ce53330cd5f3300d5d3570b52310cc402d3cc223008c00 else 0x17c0f203c6ce9725288d5235886e206c7cb1ac05af0b98de93c6802a032cce535487ca2068dfa37f467f123c4970e5c44e1d5cb802b447c92668bf11d7c19f148ca79194cdc922206e93158b2c16c039436a009023e86be05dcf2610485b733ccd8325f04460a5cf2b37382e01fdce3e)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2b005d22fc012f3344d152b48ac73250c953698dcb2cc4dcf3730ba432ac5782cd4b3232a0de72fcc7f42064d343848c5829eca8934ccba9340886121ac3670da0113045008902200d200d098123f08e923a08ed0e443d90f6839c0e748901fe0f241ba8f2319d8f2219d45ae3c84593 else 0x1bf06fe0d8811d09b47a109d060e1e543b906b419e02087930258095068435a1c587191c704f814304f70498122048410d01f04f50d805721a9c6740230b612dfcbd82e38b902c18df434000bb2cccac3315cca40094b3d37d4ad72e3cb3704b4abe2a30b7b02680992b6cb3c2d08b2d) else (if page < 13 then 0xaf884f21648ea10f452c07809931c30188254052d1c2c44b11ac470262488b06349a6266c4b90f2815413209ee0440a4419b41af0dd0adc2e10d6a0eb460712b06bf03cc1053590a4023487a02a6cda5116c0c209a80be001809117283b70e586d21b4c4a91b844b21318644151c11a else (if page < 14 then 0x389cc3936c8e28394071b248881f21dc51a076ce840cac69e083047614144ea06d42b10710405128ccd239eccad0aa4cbf07844770cdcc60133c83d32e84ce13ac6fa21b422122344671238ae420a8295068048805a44ae149448007943410bccb390bb0b6b362448539e85951638596 else 0x3740d53124017b1ffce14122480005accaf07706932a7069c0d186961a504dd19386910e3064823e4df92e141d926b427012643170ff47942e283f410603f1107441b13348f709e091420d43401084d86113c68c1cbc98a346c3c121c8d0d30cc8af3894e263928c1d38b8b042ca4e23))) else (if page < 18 then (if page < 16 then 0xb9c8781c208c52ef4e7811141f03a741e9074850207401d311bc1c007bc43e139419709e81fe03a435521d8baf2a34af12de03501ea089e144c5012e0893b14601fc07ec19820d01d8082850b15a046610b8196070cd3e2de44860714e83216c4de2238de3397894721244062004e01 else (if page < 17 then 0x2ce04b71b186b628d84ed2894af833106b5109c4b607449b826445033324a8328dc8553c7038d2b103a1135c8c813bcdc81c4caff1bac3f305487cd0a60014004c01e0064020002885f239800f02fc26f29d092f0d104db124c3de29802990acca5d0798759008869f2070dcd1adcf14 else 0x278c9ef27c82e42844e3927fcb3024dce2134a4d432cbc9f826f8cb11538e77153453a1f7040922886f70a1893924e818b059493f1e4854121289d612cc0a226bc88c11740920628bad135043f13f050001644e109b89d424a48e7024c4bd24a0d6311944320c7044d10c43631428324)) else (if page < 19 then 0x3c9c4371a8495b255448d10a039f0fb842612c0b3a10d071f13c82b6002cca617c815e29e8b4114a0a351a34d841fe895922d07f5255848127d0965274868b29289f10ba0d8724d093227549360a704822838f1f3c743901fe47cc1ac441e108041f0b9481d27ac81024d493326fc9d3 else (if page < 20 then 0xa0416337984c2110c231230851713244c31454de51458a492920a4b102c3fe0e0c3951d8052413e8375087c41c231c419061c7023108c9c1304458284838e205c05c13c48572ee0bcf22dc43809dc44119342710dc89d0191451e1510238147092c1e9c6c31d3082605e853e3cb0f28 else 0xf300a3848b27687780a5029e11802922e0c16208684871db0acf34fc48308042ff2700442194406512ec9c80188bb70fc822e05b02721ac805214508db0bc04c513544e4)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x123c5e03b581423b58ed61b60ed63b58c903b58ed6108041e26bc1ed0af82270a48ed63b58ed61144ed63b58ed60570ed612141e43b58ed626044b03b58ed63b5821d194ced63b58ed63b5810d3b58ed63b581ea06e019d3b58ed600044482838299269444e14c85180c186d533c8194 else 0x3b58ed60ddc2af2ddc2b43b58ed63b582b93b58ed60e5ced63b58ed63b583ff3b58ed627d0ed63b58ed63b5882d3b58ed63b58ed63b58ed63b58ed61a9ced61098ed63b58ed63b5827e245ced63b58ed63b58ed63b58ed60560ed63b58ed608904b13b58ed63b58ed63b58ed607b8a1b) else (if page < 3 then 0x3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b5874e3b58ed63b58ed63b58ed63b58ed63b58b300acced63b586ac3b58ed63b589a03b58ed63b58ed63b58ed63b58ed63b584533b584cb3b584bc3b588a13b58ed63b582173b58ed6 else (if page < 4 then 0x3b58ed63b58ed63b58ed63b58ed63b58ed6133ced63b58ed63b58ed63b58ed63b58ed63b5810e3b582b03b58ed60adced63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed60e58ed63b58ed63b58ed63b58ed63b58ed61208ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed6 else 0x3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b581081db8ed63b58ed63b58ed63b58ed63b58ed629c81073b58ed63b58ed6))) else (if page < 7 then (if page < 6 then 0x3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed60a18ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed6 else 0x3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b5847d3b58ed63b58ed63b588393b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b586363b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed6) else (if page < 8 then 0x3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed6 else (if page < 9 then 0x3b58ed63b58ed63b58ed63b58ed63b58ed60084ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed62948ed63b58ed63b58ed63b58ed63b58ed63b58ed6 else 0x3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed60018ed63b58ed6)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed626c0ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed6 else 0x1d80ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b5828d3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed6) else (if page < 13 then 0x3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed6 else (if page < 14 then 0x3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed6 else 0x3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed6))) else (if page < 18 then (if page < 16 then 0x3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed6 else (if page < 17 then 0x3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed6 else 0x3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed6)) else (if page < 19 then 0x3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed6 else (if page < 20 then 0x3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed6 else 0x3b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed63b58ed6)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x2080f405a01d8203d01a80b7e810407a03b8203d01d8076080f407602d9d84b67611ff603b015806fd80ec06601bf603b01980afd80f4076033f407603300df902080e4033e4082039014c101c80a4033e408203901bc101c80dc03304072037014f701b80cc02fb80cc04e017ee03901b80cf901b80cc02f6603701a80cfb01b80d40670207102080c788104062011e204101880a6080c4052011e204101880b6080c405a011d603b01680afb01680ac01704072031014e701b80a404fb80a404e007a503280b404b9406a02d012d28194052025d405a029012e1020808403f0404201f008c1010807c0330404201f00ec7c2236c07601f00ddb00f806c017d807c03600bb601f00e806fb00f8074037f00e806c0175c06e01f00bd700f805c00fb807c02e007ae01f00c805f700f806402f8804401e00d8784367807c01e0079e01f007802fe011007801fe011007802e6804401a00b92029008802648044012007,0xb120ae40ab60a880a5a0a2c0a160a0009d209a409760948091b08ed08bf089108630835080707d907ac077e0751072206f506c60698066a063c060e05e005b205850557052904fc04cd049f04700443041503e703b9038b03750347031902ec02be029102650237020901dc01ae01810154013e011000e200b6008a005c002e0000) else (0xfe05f02b807ff817c0b601fc205f02d807ff81840be05bfa06102e80770817409a01dfa06102e8137081740b601dfa06102e816f081740b604dc20590248067c81840b2049c205902b8067081640ae049e2061028804788144092011c20510248047881840a2049e205102680470814409a011e2061028813688134092011e205102681278814409e011c20510278047881840a204fa204f02480478814409e049e205102781369e14da785269e141a784b69e11fa784477813c096047a685069a12da684a69a11fda04d02280367813409600bd604f026812ed813c09a04ba485069213ba484b692129a4847e7812408e007ae04f024811f28134092045a084ee82137a084b682129a0847e82111c1040810404382041018808704082039010e0810407a021fa04101e8077e810407a02d,0x98c095e0930090208d408a60878084a081c07ee07c0079207640736070806da06ac067e0650062205f405c60598056a053c050e04e004b2048404560440042a041403fe03e803d203a4038e03780362034c031e02f002c20294027e02680252023c022601f801ca019c01860170015a0144012e011800e900ba008b005c002e0000)) else (if page < 3 then (0x4081fc0f20418103f81f40837f0bcdfc2e37f0b0dfc29f7f0a0dfc2777f09bdfc25b7f08fdf42c37d08ffd03d81d407bfc0f605b01dff03d81ac077fc0f606b02dff03e81ec077fc0fa07b02dde42c3790a0de423ffc0ee05701bff03b819c06ffc0ee06702bff03c81dc06ffc0f207702bff03c81dc0cf710a7dc42837004001c40dc06c0340140061e207102880c7c4102071028f881c40d2051f103881b4063e20710368147c40e206d034f881c40de031f103881bc0a3e208103881bfc40e206f034f881c40de06dfe06f033813ff81bc0d604ffe071037813f881bc0ce04ffe071037819f881bc0d604ffe07103781af881b409a02de206d03280b7881b40d604de206902480a7c81c40d2049e20690328127881a40ce029e20690338126c214fb08536c2149b08506c213bb0847ec2111,0x99b096c093d0927091108fb08e508cf08b908a3088d08770861084b081d07ef07c10793076507370721070b06f506c70699066b063d060f05e105cb05b50551052204f304c4049504660437040803d903aa037b034c031e02f002c2029402660238020a01dc01ae01800152012400f600c8009a0084006e00580042002c00160000) else (if page < 4 then (0xbf05b82bc13ffe0bf05d82befc1760af04fdf82ec16e0afff06082fc15f820bf057827f0417e0b7057e082fc1760affb05f82ec1677e0bb059826efc1760b3055df82f41760b3f705f82dc1677e0b7059825efc1720b7059db82d4166033f105882bc123e20b105782a7c41620af056ff83bc17e0afc105f82c415fde0bf057829fbc17e0af055df82bc1560a7bf05882bc157da0ad0528237b415a0ab046df82ec15e0abeb05782ac117d60bb05782afac15e0ad055d782b415608be9054829c14b720a90538296fc16e0af053f382bc14e087e705782a414f5e0a9053821f941520a5012f282b41520a5e10608284123420910468226fc15e09f047e782bc12208fcd056824411b9a09d0488236b413a091046d6827411a08bcd04882341175a091046822e7412208d045f48324152089d10648244113920a90488226a4132091044d48264112087c9048822410f52091044821e64122089043c081c40c20418103c81c40830207d0388106040fe061020c081fc0e2041,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf107483440e3e20ed06881c6020f107681c6020f10768347c41da0e9038f883b41d20d18083c41da0e9f107783440e30107883bc0e3e20ef07481c7c41de0ed038f883bc19e0afff07883bc15fe20ef07382bfc41de0eb057c041fa0f1076f883b419a0adfd07883b415bfa0f10768337c41da0e5056fe83c41da0e5f107683ac19bfa0f107683ae020f907883a7c41d20c9054fc83c41d20a9f907883a4193e20e907282a7e41e20e9072f883a41ce0a9f1074839c193f20f1074839ff41c20dd04ec041e20e1068f883841a2091f10688324123e20e10688327c41a20cd048f883841a20cdf10688334193e20d10678247c41c20d1067f8834419e0c9f1068833c19bbe0cf065831f4419e0cb063f883b41a20cddd066831411bba0cd06582374419a0cb046f5833c19608beb066832c1179e0cd065822fac19e0cd065f3833c18e087d7067831c10fce0d7067831f9c19e0c9063eb833c1920c780830417e041c105f8284083820bf05c8107fc17e0af04fff82fc16e0af,0xbc80b990b6a0b3a0b0a0adb0aac0a7c0a4d0a1d09ee09bf099009610932090308d308a408750846081707e807b9078a075a072b06fc06cd069e066f0640061105e205b305830554052504f604c704980469043a040b03dc03ad037e034f032002f102c2029302640235020601d701a80179014a011b00ec00bc008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0x15809001600427812001e0084281572010a0489e042807a4010a010f106082940e2041012f882cc14a0710198097660b2d980cb4a0a4d2809202081ff03ffd81efe40f3ee077ef037f681b7a40d3ce067e5032f081877c0bfba05dd902ceb815f440a39e04fcb025e3811ef407b7603bb901cdb80ded406b62031af017d580aea40534e027a1010cf807e7403b3201991008c7803e3401b1600b89004c3801e020f90788386020fd0788386020fd07c83c7e41ee0e706bfe83e41ea0e58003c41dc0ec07403401610007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c3c41a20b1038c041e20d1038f883a4162071,0x82507f607c707b20790076e074c070306ba06a4068e06780662064c06370622060d05f805e305ce05b905a4058f057a05650550053b0526051104fc04e704d204bd04a80493047e04690454043f042a0415040003eb03d603c103ac03970382036d03580343032e02fe02ce029e026f024001e90192013c00e5008e005f002f0000) else (0xd6069dfe07e01f80f9fc0f803f01e3f01f007c03c7f03800fc060fe03f0157f00f8055f803c0157800c0055fe06701f809df80ce03e013be019c0780276701cc09dc00ce030013bf819807e0267003300c004ccc02a81333819804e0267f03200fc048f806401e00919c0c802701233019004c0247f02e80fc03afc05d01f0075f00ba03c00eb8017406001d5d01540759c0ba02700eb3017404c01d7f02d80fc036e005b018006d6c05501b6702d809c036cc05b013006d900b602400db801580600165601540599c0ac02700b2e815803a0167f02a00fc028f805401e0051500550146702a009c028cc0540130051fc09e03f007bf013c07c00f7c02780f001e9e039807b8013c06000f4f015403d9c09e027007b3013c04c00f64027809001eba04f00e803d6c09e01b007ab013c02c00f54027805001efe04801f8021f809003e0043e01200780084801540219c0900270042e812003a0085b024006c010,0xb000ae80ab90a8a0a5b0a2c0a0a09e809c609a409750946091708f508c6089708680846081707e807b9078a075b072c06fd06ce069f067d064e061f05f005c1059f05700541051204e304c1049204630434040503e303b403850356032702f802d602a702850256022701f801c9019a016b013c010d00de00af008d005e002f0000)) else (if page < 8 then (0xa104c822684132097b5042da82767410b6a09999042ce82672c15608bcb046822eac11a08bc7053821e9c12e087c7044821e9c112087a5042c682162c10f16085e6033de06b025fb03781af781b40d7dc0d2067ca045012f503280976819404ba40ca025f605b00df702b805ec815c02f640ae047ea055aa045ba055b2055b6055ae055e406a033ba03d00efa02100edd00e806fd00e806ec80e403364042019e4042019b201900bf201900bc201900bd500ed500cf40332c03600b9600f005d600f005ec01e00bf006802e700b801e3803c00f3803c00f7007801fc012007e2c703e046ef,0x728070606e406cf06ba06a50690067b066606440622060005de05bc059a05780563054e05390524051004ef04ce04ad048c046b044a0429040803e703c603a503840370035c034803340320030c02ec02cb02ab028a026a02490228020801e701c701a70193017f016d014c012b010b00ec00ce00ae008d006d004e003000180000) else (if page < 9 then (0x1be0cf04fda804e026008202100fff837c19f6809c04c02134a0f907883a415802caa801f008803eaa002800dc00ce06601c40a3c20b405082441097804001e40ec07402c00e3660f10608107b81a00cf065031811da505682a74a0e5056e94182041a601ec0d805b028013c09a00ca701b80bc050027812403e0078003841b80d70680282d415fc038018afe055d980ec06f9e0af0478156980cc02a814009400ca603300d805502800334a035d982ec16b4e03701780a004f025001fb81a00cf065022410fb305a82a0051d00b805802a4148088d982ec16fc80cc05a02a012008e017d282d7a11c5c1d40e603f81c40dfda0eb065f3831c14fd20e7053f4839c18fca0c5052fa839418bda0e5052f4839414bd20e5062fa83a41cbd60e7eb072f38397dc1ae0c7df06b825f7c1ae0c7d906b831f7c1b20d7f505a8297d416a0b3b50598296f416a0b3b905a82cf7413a08ddd0508276f414209da104e82368413a09bd90508266e4142099,0xb610b3f0af30ad10aa20a580a260a0109c509890932090208b908960873085007ec0788073e070c06f406d106a20658060e05f805d5057e0535050504bc04990444042e03d503b30391036f034d032b030902e702c502a30281026c02570242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x17e8ba20ac0165f82e8da62bfe901e1a403870237683800c1bbc1c0060d620d602b01534e833809d97c190048c460b601b5d305400a2bf0240021b20d20302bf1556aa0218108006aa808a042002abf86941580a8ba05b02d01675fc190048afe0ce02772032018bc80cc062d980ec06b6982800c004000f80760300148082d3050018008001f00dc06002d0105a82bf830015803d00c5a82bf810404201fc00207702dc1600af055023be41e20b705802a414c088d983201740b60246cc1f00ba05b01e34a09c04c6ef07883341820a003e01800b60418f017807c01f00d005801d3c09003081040435fc10b580a80388104063fa0fa07a03b01b80bcd282b0150055afe0ba01d7f030017e0ba05b027bc41920b004c824411c08cc440a80145a600e0062000f907b03a01b00b89401940700300148098011d08e2e0e5035019afc07f038815c09e04101bda62aa04400e2050014808002200eddc6b19e040807ae008003881b80d804d02480c00530007f03e41e80f107302e016c0a9c461b305ae941e2071ac04e026005802100fd54027807c01fd00e070007e83e81e80ec05e78838418208500857f0660133841be0cf,0xd910d5f0d470d2f0d190d030cd10cac0c7a0c550c300c0b0be60bc10b9e0b860b540b220af00ac10a9c0a770a550a330a11099e092b08df08a0088b084207ec07af0772074f06dc06850649063105f505ac057c0557050e04b80493046e042403cd038e033702c402ac028a021901a801830160011700e500cd0083004700220000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x1a00b00488238118088ea05d02b015608a01570030014209e04e02633015809c0468228019ec0ee074039c18c0a6fc07683a81c80cc0567402e01600a90530223601700a004c82581110007083701b00d00504001c20de06c0340141f20f607a03a01b00b88003f41f40ec06e02f3701780a004e82681190007e83e81e80ec05e4001fa0fa07a0370179800a104f0270130090f407603a01ca0c40527302d81500a7043009bb01780b00568290119780b005682a814808cec05e02c015a0aa0524041fc0fc07c0380181800b905b02d0150098cc05d02d816604cce05d02d816604eff05f82d01660aff807003641ac0c8fe070037c19c09ec80540260112086e606b032018e086c105f82d01660afe0060028413c090cb05d02b01571703901680ac054bb81c80b405602a5841ac07602f01600ae04600b5e41ac07602f01600ae04600b50413805c01e008003a01a00658413805c01e008003a01a0065fc13005801c008003201600450413005801c008003201600458411404a015006801c00c005d3410c046013005801c008003f4303974238b83a81cc06a03374238183a81c806a03274238183981c806603271637683900c96a013809800e0062d415fc13801cb4c09c00e5a82bf8260031698130018ddc6c506b015b2f8330099a70cbf88c17403acbc623bf60b401a6222fde222fc82d00697e8ba20a80145fa2e9dfa05602a0058028,0x10390ff00fa70f5e0f150ecc0e830e3a0df10da70d5d0d140cca0c810c370bed0ba40b5b0b120ac90a800a3709ed09a40968092c08f008b40878083c080007c407880759071c06df067b061705b3054f04eb0487042303bf03a7035b030f02c302910252022001fb01c901a40172014d0135011000f800d300bb00890057003f0000) else (0xbe02000fa07a03601700797c04001f40f407403600f26c07601f00e006e03200b4b00d803c01800b405400ca701b80bc050027811801d4e03701780a004f025011a9c06e02f014009e04a0075b80e006f035019809c02ea601b00b805002681280893a03d00f807803b015006a3c05e01f008003e01a00747807c02000f806802c00e88014006002000880380114803401600a004902301129006802c01400920440045200d005002481180880088f017807c02000f805801d1e02f00f804001f00d005afc08003f81d80dc05e01f5f810007f03d01b80bc03ebf02000fe07a03b017807d6004001840bc05c0280082c008003081780b805801058010006102f01600a0020a601b00b805002681280194c036014009a04a02200329805c02801340940440064400a0030010004401c00c88014006002000880300116004001840b805802800826c07601f00e006e02600b4d80ec03e01c00dc064026bb03d80f0077033015806d7407a01f00ea07203200d25003801800a404c0240047883241520a0048823bc41ce0af05502a411dec0de06c035c18c096ee06f033c1940c60477703781a00cf065023b2815409a0470230117d00d8068032418c0c4fa07703b01d60ca05543005801c0080034015d80b005682a814808cd0058028012208e0447f030017e0ba05b027ba01700b005482981491602b00d803001700376034019a0ca0620233b01b80d00668328189b00d00648318188088ee06f034019e0c60477602f01600ad0550233301380900468228019600a00488238118088c6053025811c088043f702c015e0aa053023b20150098048022401190098048022410c008e806c03401920c40446e034019a0ca0620233b01b80d00668328119a00b0050024411c08c,0x142c13d5137e132712d01279122211cb1174111d10c6106f10180fc10f6a0f130ebc0e650e0e0db70d600d090cb20c5b0c040bad0b560aff0aa80a5109fa09a3094c08f5089e084707fe07b5076c072306da0691064805ff05b5056c052304da0491044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 13 then (0xd282400580280087e038019c07c03881474e838019c071028f4238183900fe0710378192c008003e81840b6050010007ed41554120041010eb10a082000fe06e02a00f804001f00774108083840f8078d6217e04f02000fe076037013c07d69828011006002000a003e018008002200edf0678300102071b4c09002080875885f810007f03b01b80a804f01f5a8048010404201fd6205f02a013c03fbb8d8a05f027807f4a073b4c055b4c1100388124060020008803ba083f00f9d041f0078d285001800b605402000fa03e0180082fc14004001fc0bc04101f00ec06e033018008003740088030010005002080f8060019008803a000fe06e03081780b605002680f8076020ee07683a01a00cf064831811c084f606e036016c0a004f0268038019e20ed075034019e0cd057829c109e20e405a02cc1500a504201c4067dc0dc057028013c07c01f00d003b48140060020007c037018008002fe20ea072834019a0c90630223f81ee0ee073034019e0b60476cc34a0fd07d03b01b80bc05a5e010007f03c81a00ae03800cf4238182d014a084035019805bb30a0030016a03e01d00c00417e03f81d80e205e027810406f4c03601700a004d007802e9c06e02f014009e046005c001f20f407402fc16e0b3f107202d01620af0528213fc1e20e1067828011c060a401c40ca058026812408d9e0c9053025812208e043c001f20f607883841920b89d01fc0b603c01d80c803fec0ac05401d007003600aa701780a004f025011801d0e02700b803c010007802a1c04e017004001e00a0034a00d003801800a404c0089d01e807c03c01d80c80553a01f00f0076032015006a7007801c80d806802800c5e010007903b01d00b0038bc02000f207603a01a007140060020007c0380180082f40fa03e01ec0d405a01d50018008001f00f0060020a0030010003e01e00e004140060020007c03c01c00c25806c01e00c005a02a0124b00d803c01800b404800c,0x1660162315da159b154214de149f141f13e0136d12e012a4127211ff11c011811142112c111410ae108910640fe60f410eb60e2c0dbc0d4d0cdd0c6d0bfe0b8d0b2a0ac70a6309ff0999093508d1087a082307cc0776072006c90673061c05c50570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 14 then (0x37c1ac0cbe006e835c19809cfe07d83a81ae0bafb06b032ff41f60eb06b7410d986942fc0fc07c02000fe06e02f00fb2f83f0198071036eb10a701fc0f607703701ac0bc054028013f4e83380fe05f02a78008311955036611e02f015007c02000f803b1106941cb28034012408203701800a404c011c461b301d00db58997c34a14e067033019006e02a007c01dac40c205f02a007f58974034a16004f02000fa06102800835896982c008003c81840bc05402800834a11e05b013c07c02c014008003e00eafc090027803f58955023c05e02a00f807602000f803b3813c090038814403d7e0b4c1a50a0030010003e01b80c00418e0b6054029f661a507e03d41c9c80cf06582bc1520a7052e702e813c03a007f203781a00cf057829758853c10007f037015007c02000f803b5881fc0be05400fd3019807102f816c09a02d008df82d01660af04feb10b882000fe06e030814007c020e8071703881bc09fc80d7067831c15e0ab052eb10bf058010007f03701840a003e0106b12d415fc2c008003e81840bc0540280082f808003f81f40d806102d80f35881680ac054d6208003f81b80c2054028013c07c0200076ee36281680ad7e04001fc0fa06e02d80f803f69836614006002b010003e01800b0052020c8054029c120089d6207f02f815009f9c0cc026007c01f0007f03b01b80bc03e010007c02c00ed283f819c05f00fc7c18008002800f8060029012808002200ec004001fc0fa06e02f00f80760300105a60308104043bb8d8a06102f807f771b14b4c11e02f00f804001f0076220d28104062011ddc6c52aa04780bc03e010007c03a011fd07582ec1600ad0466ee362955023c05e01f008003e019008ff03b81800b605802bc14c09e0477f03dc18e0b6ddc6c503f817c03fb30d283e01ea0e4ba21a501600a34a05501600a3110694058028,0x153a151814dc14a0147e144f13c2138312f612b712a2122211fd118c115a10cd108e100e0f8e0f100ede0e5e0e150d950d660d290cd30c970c4e0bce0b8f0b2b0aef0a7c0a3d09e7096708da0876084407b70785072106940658061905dd056005230498041b03e903aa033702f80278022f01af013f011000d10094006200320000) else (0x3641a405f82f6fc17a0b605a02cf11050018008001f00ec060029010710268128088030016808002200ee006401c40a204df107283701a00cd06503276286941fc0e002f807f801900900288136d3047c18008001f00c005a025010004401de20ed07403901b00d6068031c1520a7052eb12d304780bc05401f008003e00ed98144074036ee074037c1a00cf064824411c087d982d4074036cc06402e80a203a008ecc1fc07e01d00db660e003000e806dac4b4c16004001840bc0540280134041b305d01c4074036018ecc19c04e01d00db11030006801c00c5c00fe07103601a00a004f02080c3a01c541ca06a03366032018bfc0f907b83b81a00cf05b023b58955023c0ba05b01780a803e010007c01db307f02e816c07ed625540a701b80bc054028013c09200ea0030010007101f00ec05a020aa817f06701b80bc05002780c0040011e406f833c1960c104f010403d4c03601840b60500268128089dc0ec06f834019e0cd065031011d9e0cd05802780c2041010807b9016209e00f6cc2800c0058827807c02000f57f04f007b4a09e00f6b10a082000fe06e030814007c020ba21a5032eb12aa05380dc06702f01500a004f007742381974434a0e707202100d5d08e060e403f81bc0c804fba21a502080c402388813c01eb4c0b5b4c041010807f1186cc06bcc081ac40e7d80ea06b83301960bc05802b6fe0d703d01780b805b025006b58835c0b4054d7066032c157be0d604deb016fac1ac0cf065ee8358197be0dd06b7d03781b80d6065026bf01c00dd06b8333a81ae0cc065822b5819e0cb045eb033c19a0cb,0x126a123a11fe118b111c10e0108a103e10020f750eeb0e780e480dd80da80d5f0d220ce50c650c1b0bde0b9f0b2e0aef0acd0a6a09dd09a0092008bc083c07d90775070506a20673060f05ea05c70554052f04af044903f003b1038c03740342031d030902f1028e022a01f801c901a7019201630141011f00d6009a005e002f0000)))) else (if page < 18 then (if page < 16 then (0x3110240021ac41fc0e002f8152fc0fe03981c40dc04101f6c507f038019c05f8003e41ec0f107003581900b805b82c01520a6048e941f20f107683a41c9a508f039419c02000feb10d2839010006e02f014009e02000f803b4a0ffd625a608f038007c02000f803b2f96981c00cc040013c07c02000f803b2f96982c00e006602000bc0500106c52d3053c1c0080028013c07c02000f803b58969823c04f01f008003e00ed8a0e002f813c03fac43661a508f02400c205e02800c004001f0076b10d2824010006102c01500a204d010007c01dac42c008003081700a002000feb12d3058010007d030814009e020d284401ca050020808002200ed6214e03d81dc0dc05e02a014009e00ed621b30d284780bc054010007c01d4e03701ac0bc0500278038017a50670330190051008eb107f03800e405f02a6941820bf05782437c1ae0a6047022010f0007c83d81d0099044f883b41d00e406c03401920b005782b414a08ed284001c80af028813c023bb8d8a5540278134096047cbe0f107703901c00cf05d02c015e0ab05281e40e005d02ce942800fe070033c1800af040018004197c2c00e0066032010005e0280083b81d60df068033c19a0c4055823bc41dc0e4068033c19a0c905d02c015e0ab05281c358988834a11006782bc120020d621a508f02e80bc054010007c01da508f02fc16c0af02f015004001f0076220d284400a0041010004401dc0c1fc0e403901bc0c804fd6211e02f01740b205401f008003e00ee846b12aa05381c807f03201500a004f00f803ac008003081780aa020be02000fa07a032817004b7e04001fc0fa06702f016c07c01fd2833812008002f013808203e01b808003fac4b501b30d283f016809e04001840bc05002080f806c020008803b5896a028208003081780a003e01d808003e00ed284001e20e4068033c15fe20ee072038419e0a50476220d283f81e20af02f807f5896a023c05e02a00f807602000f803ae886941cbc00cc06402400a397cb5057f0b0033010006102f014009a020cbe0e006601740adb208003f41e20ee07283701a00bf8003f41f20f607883941b10007883b81d80e506801c3201200710308147b81bc0cf04f02400a201ed620e002e815809bca0d806803341920c6,0x19ca19a51966190f18d0182b17e11797170a16f4168e160e159b150e14a8146913cf133512cf125c11f81178110510a11057100b0fce0f850f3b0ea40e4d0df40d330cb50c420bd20b2e0ac80a5509d709710918089807fe07b4075d06ec0661058604ec0495043f03e60366034103050278023901c80171011a00de008800490000) else (if page < 17 then (0xf107282f016a0b005682331186cc2fc14006002000fe06e02f00f8060020d620e106c81fc0ee05401beb10bf02000fe06e02f015007c03b01bf883901a00cf04f82132f85801fc0d106782000a805001077034019e0a004f82134a0df067832418e0a9044e6031414b888b4c10007c83d01e20e102080e406f74034a140072033c1800b004001bc07c036018008003f88cba21b30d285f82800c004f02000bc05401f00c0041ac4c465540d984780a804f01f008003e00edde0ff0600210103fe0fd07c838416a0b303e01e32f85801e20d106782000bc0500107883941700b005682a414de20e6068033c1940c8057823810d0007883841a00cf057828010997cafc10007883801a00c105801c40a3888aff88806801c00c7883841820b004882381116004001840ae050010007c0336003881840bc0570248104041a741be0710378182c008003081540a00208003f41f40ec07083581797e04001fc0f406e02b80fb30138090046822b2f02e8075b30a002d814209e04881b404001eb4c0c004001780a003e018008003e019008803aaa053813c06e02f01540a004f0268127380aa01f007c5c01400687802800d6f005001a7200a0035ec014006a803400e0060014006e406a03301900b405602a5d40e406a0330192d0158014006ac04701b006002e00aa703380e406e02f015009e04d024803be41c20c9042ff024410a06f8501880469c0e106002fc15e08502f0140092020a0030010007101f00dc052020d205302800c004001bc0b8050026812807c02000ee782bc122085b0048821403e00fe1048821401fa00af048823810bb308f02140c203e010007c01db20205a01d006c01a006cbc1b301d00db58033809d0007e83e81f20ec07282f3771b142fc08003f81b80bc03e01d80df641a5,0x148814321398133f12bf1276120311ba1163114110c1100d0f590ecc0e8d0e2a0db70d610cf10c8d0c0d0bf50bc30b6d0b090aa50a660a1c09c5096e0932090d089c0802078207530730070d06ea06c706a4065c060705ca059c055404d604a70478045603d8037402cf02a00264023501f90195017f0144011200ed009600160000) else (0x1c80d006783241740af05602ac11c084ee06f034019e0c90470213b81bc0d0067833411c084d006482d01600a00488238021a00b405782b41400910427883b41cc0cdcf057823c109a00c1057828012208c8003f41e20ee07203401600840387883a81d20c9f1076839815be20ef07202bf401600af05002441195e09104782122810c084e405a02b01500a5e405a02b014a024ea0730393901680a80528092d40278120061010e082c010a071024eb82780b401efe06b81f80b57c04001f40f40710308134079a741ca0ce03f81c001d0007e83941620900387e83b01ca0e106802400e1a50880140092030010004401d97c1a20cf04801c00c205e018008003e0110077703941a00b00385200d006102b8140092046022623070030013c021cbe0f107283701a00ca03881840a3e20d0065831c1820a0048823810988c3660e0066032018008003f81b80bc05001f00c004155029c06e02f014009e00e0068027a083f80fd8880abac42fc08003f81f40dc05e02a00f806e01f9401e40e204101800a404c008b5055408802d40a0049018008002200ef107403941900b805a82c0152090d625a80b002d40e206102f01500a004902080832f96a02c00e006602d410005d028008003f97c2c00e0068033c15a0a1048823410e08404001780a0020cbe160070034412208002f01400414808801a00a004902200c0040011003f4232f95501c00cc06402000e206e02b01500a004f0106b12aa05380e206e02f015009e04d025811c01de20cd05a02c01400910470213a11c5c1e20de067824410807f03881bfa11c0c0d40660324001c40dc04d02480e006a03001680a401188cb4c1b306002000fe06e03081780a003001074238b83781a00cf04702100fe071037c001f20e806c02fc16e0b3c461b30bf02000fe07d03d81dc0dc05401f007f11955036611e02a013c07c02000fd540bf81c40dc05e0278104040011b500b5020808403fac4aa809e04001fc0dc054028013c07c02000feb01fc0e205e02c015c09e04902080dc02d97c2c00fe078839019e09f04202000a8020b5009c04c0104042011,0x182517a8175216fc16991643161415e5159c152b14fc14cd149e14551426140413c8138c136a132e12ef12b31284125511f111a5115b110510a110070fcb0f670f280eb50e450d910d1e0cf90ce10c540bf00b700b000a6609d9091808a50827077306d9067605f605b7052d0493041303bc032202af023c01fd016300d9004c0000))) else (if page < 19 then (0x3626b12aa02000dc06102a014009e02000ff003381800a104881c4082036e006002dc1600af05682a414209e04882100e3e20b705982c015e0a90520238110084038e9d2fd06cc1c00ce05a02a013c09104201c408202801069d2d4038019c0c005a024410807102a0104076030010007f58858018008003081780a8050018008003e019c465a60a0034018009e04881c40c205e0280104076030010007b2f83801a20ce060024410005002080ec068033018008003f8882800e506002dc1600af04001c40760300107603941a00ce06682f01600ad04669d2aa06cc1c00ce05a024410807102a010404001ffec007903881840bc05702800833813c090007da01d007003600a0037402e016e0b005782a414988815802cc4416106002d010005e02800cc06002000f804401d88810be20e606e033c19a0ca04662205a8270120041010f703781a00cf063027c109978366035cbc1b305ae9c0660132000f1077033c19a0c90580238108071e040e006b83300bbca0cc06002e816c04cf1077033c19a0ca06482c011c08904201c7f81f807c02f807fb81c80de068033c11c084f107703a41be0d0067833419208e038f8833c1680a9050024411c084afe1b301af703781a00cf06682bc109e20ee06f033c19208e04262204800432f06cc1740b68003c41c80cf06682c0108070f107703a01a00cf066832416008e04201c34019a0c9058028012208e0424001e20ee072038419a0b004201c33812001f007e701fc0be01fee070833c13e0910425d22d4dd02d3d7f04e0260038018d380cc02669c06401232f02d806d748b4e09e00f5d004f007ad4827803d554120010d600ce0277703901bc0d006782c015e08e04278838419e0b404882100e204e8003c41dc0e406803341600840384001e20ee06803241600840386803201600ab054024411c08604278833c1680ad050024411c084,0x15921587150714a4140d138312cf120e117410a60fe50f4b0edb0e340e2e0dca0d9b0d530cfd0cd80c310c190bc30b770b210afc0ad70ab20a3409f509ac092208e60890081307b0078b073506df06ba06880624059a053704c604970468041f040703ef03b0038b03660341030f02ea02c502a0027b020b01a8013700d300630000) else (if page < 20 then (0xaa814e06603200dc05e028013c01d55023c11002f014006002000f804401da74c440ff070833818140060020006a03301069d31106cc28010107f8338180080010007f1186cc2c20ce060027812008003f81c404000ed3a0ce04f01fc0bfb30a003b01d00c005f82d41600af05682000e2020c4616105d02d810007f03e81e40e204101e0083a0988828010106002e815807101b00cc041b30a0030016a0ac04001c4041b20d2040417f9782800c005d02b01000710107703b01d00e406e034019e0cd0578213b81d80e406e034019e0cd06382bc109dc0e406f034019e0af0427703901a00cf05802bc13c06000f7883b81c80cf05782100f8078038813009001eb005041e20cf06001c40de06102f010406802000e00632f969c3661600a084581e20cf03881bc0c205e02b0080031ac423e0f1067830013c07103781840838009e0308104043ac42c010007d03b01ae0bc04001840bc05001057f0d20500180080018008002fb3088032016a09002800c004000eb4e1b304f007bc41ca0e006f01c40de060b4e1b305a027803d88823c11005a02780a003701a00c00400110077e02e815804101ef6034019a0c40508277fc1c20c005a8286800ff070830016a0300107e83c41c00ce03f81c40b6051027010405a01f8003c41dc0d006683241600ad0500244109e20e106703041680a004882380e20510270070031e20ce06082fc15e0900275040d005e01c00c0052026010007c02c0078003f81e40e206e03081780ae050010700338190071028f0827c123a5048e230d285f810007d03701900bdac434a17e0a7039019c08003201780a004f010007f8186942fc14e07202000c805e02a014009e00ed283901c00ce04001800a002000fe5e31106942800c005f82bc100030d625540bf82000dc06102f014009e0490076220d2830010c01f00e005fc41c00d006683241800b0056828413c09104702134e188825809d04882340e203c01d80c311033818203a01b00871106cc182021aa814e03701780a004f015809c01d888068021d983f819c0ba05b01c40dfd08aa806402781340960478003f81b80ce05e028013c09404901bc0016a0b0050010330190071028813f1104400a003401800b4040011007702078830416a0b004200878a6ec,0x19f0197d18fd18b1186717da17401701165c15c2153514d114a1143b13be134112eb127b11e4113210710ff10fb50f1b0eb50e440e120dbc0d7d0ce30ca70c5e0c220bcb0b340aa90a0509af092408a7086b0849083307cd0726068c061b05a8051b04c2041e039e0352032002ad0288023101d8015b011e00e2006f0016000b0000) else (0x3a106cc1fc0ec067832c1820ba05b02d415e0aa048807c01fd08cbe6220d203f81e80d006783341960c105e02e816c0b0057829c10807f010007c01f9e0cb06082fc15e0ab048823810801fd2035c1a00cf066030017e0ba05b02bc14e09e0470213401960c105f82bc14e0910470210083fc0e006b83301820bf05b02bc12005e025007c01f88812001f007eb107f03801ae08002f01700a8050025010407601fba04800e803e00fee068033c1980c6055823b6611e08801780a0030010007c02200ec461b30bf01fc0e205e02a014009e04101b80c004000efe067017c03ffc0e004081c4083e20e505682a414c088cbc0ff078837819e0afe003f817c03f9782820cf057824404001f0075a62aa04400e2049018008003e011f1067832016e0af054024410c084d626220a0038019e0c806002d014e08604001c404001fc440f106782d01660a704581c4082031d6214104001c40c2054024810404001f003e5e31105001c00c806002d81520a704f021810007102480c0041e20cf05e02ec1660af05682a414e08b0426002000e205e02480dc052026010007c00f9783480f107702bc13e091d621b30b002d013c06102f014009a02000f6ee0d9847813c05e027808001d55012008b03701780a004f02480c004c020008803b77155029c06e02f014009e0490074001fc0f206e03401840bc04901c00de6c03801b80c801e007cbe16007f034419e0800308083f81740b604081c40c34803401840a004902200640238882c008003081780a004d02480d0041ac4b5016007f038016a07103081500a0049020808358853c0fe071030814009e020,0x12b211f110d510580fa60f290e850e530dac0d700d1a0c9c0be80bb90b7d0b340ae80ab90a5309e0097008bc083c07af06e1065705cd057404e7048103da036702ea02a0023a01f1018d010d00660000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1319 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3888 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000004000100000008802046084000002000000000000000000000000000080008000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3889 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3889 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3889 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3889 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3889 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3889 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3889 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3889 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3889 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3889 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3889 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3889 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3889 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3889 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3889 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3889 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3889 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3889 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3889 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3889 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 39, refAt (1280+i.val)<3889 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1319) : refAt i<3889 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he15_18 : i<1152
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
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
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<3889, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1319) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3889, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1319
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22d0105c13b4041704f30105c1ff4041704b70105c282c0417064f0105c042c0417012d0105c048c0417011f0105c1d0404170099044c4082603ea0209807c8082608d6020983e68082609f2020980eb8082603e6020980fb8082603e20209816280826147a02098520808260a1a02098275808260a220209822b8082606fe020984068082613d2020983bf80826093202098103808260702020980828082609120209807680826116e0209811680826145a0a42807cc12d401f302f7007cc0bd401f304e3023a403b608c600ed827c803b604d200ed827b803b603ae00ed8151803b605e600ed82cb803b6041600ed8076803e6127e00f9846b80be201db04630076c13e401db02690076c0a8c01db02f30076c165c01db020b0076c081c01db02090076c106c01db056d0076c1e4c01db01f30076c075c01db07150076c163401db06d10076c108401db04f70076c081401db01f70076c07c401db01f50076c0b1401db04250076c092401db07050076c0a3c01db04a30076c0f6c01db02590076c095c01db09c50076c03b401f30a41007cc15d401f30a43007cc143401f30a2d007cc13b401f3011501bd403b6146600ed818c803b611aa00ed8193803b60e4e00ed8488803b6063e00ed8191803b6064a00ed8076803e611b200f9807c8105e13de05d48179c259405e704630179c13dc05e701f30179c07dc05e701f10179c07d405e702c50179c0b4405e704810179c28cc05e70a430179c0c6405e707430179c235405e703270179c1c9c05e709110179c0bf405e703210179c0c5405e7031f0179c0b5405e7050d0179c236405e700db0179c14a405e7064f0179c144405e701230179c047c05e7037f0179c226405e70381024c4041608c60105827c8041604d20105827b80416059601058162804160546010581148041611f60105810b80416042a010584a48041610b6010581688041611c60105837d8041614660105814d8041605e60105829f804160b1a010580dc804160c920105846e80416051e01058214804160aca0105839e80416020a0417851e8105e1482041781c98105e0a1a0417826f8105e1052041782888105e09da041784878105e076e041781bf8105e01c20417824c8105e147e041781c08105e09e6041780778105e0cb204888179c085405e706fb0179c118c05e704f90179c08a405e702690179c0a8c05e7025f0179c0a3c05e7021f0179c041405e702b30179c163405e705570179c06e405e7042d046e4087e08c6021f827c8087e04be021f827b8087e090e021f82b48087e0852021f810f80bce11ba02f382ad80bce048a02f3820b80bce05e608da8082c2594020b04630082c13dc020b0a330082c0854020b06fb0082c0b44020b04f90082c1cf4020b0a3d0082c2904020b050d0082c13ac020b05110082c0dfc020b04990082c0e04020b04f30082c1224020b00310082c1e1c020b09d30082c22dc020b06590082c04140ca701070329c05dc0ca7007b0329c05740ca706170329c17b40ca705d90329c04d40ca5073d823181cf609ee073d851981cf605a2073d827c81cf60e86073d846a81cf6064e073d839381cf605fa073d818a81cf6063e073d819281cf60e7a078d812381e3601c6078d803d81e3601de078d819181e3613de05d482ffc118c0bff04f902ffc09a40bff020702ffc075c0bff01f102ffc08bc0bff0a4502ffc23c40bff08bd02ffc16340bff053f02ffc069c1475046b8151811ae0e02046b837f811ae035e046b8406811ae040e046b8235817fe100205ff827c817fe04d205628235c1c0408d701af0235c203408d706f90235c1c3408d701f70235c07c408d701f50235c1f3408d704f90235c13dc08d709e90235c1dfc08d7046b02ffc09f40bff022d02ffc15a40bff0a3302ffc17140bff031902ffc0c9c0bff072702ffc24440bff031502ffc0c7c0bff032502ffc14340bff08d902ffc282c0bff007b02ffc05740bff0169046841716146605c5851e81716148205c58286817160a2205c58289817160de605c581bf81716093205c581c08171609e605c5824481716006205c5850581716116e05c5832c8171602d205c5803d8171602ba05c58079817fa08d707cd0235c13e408d702690235c1c0408d701af0235c203408d702070235c1c0c08d708e30235c1c3408d706ff0235c075c08d701f10235c0a8c08d709e10235c165c08d703e90235c163408d7053f0235c096408d501af80fa806be05de01af80d7817160a8605c584e681c9208d707cd0235c13e408d702690235c278408d702a30235c24d408d704f70235c075c08d701f30235c07dc08d701f10235c07d408d7046b02e2c08240b8b078d02e2c0a3c0b8b085b02e2c0b640b8b024702e2c28cc0b8b079302e2c15d40b8b031f02e2c0c640b8b032702e2c1c9c0b8b031502e2c0c5c0b8b032502e2c0c8c0b8b04b702e2c01ec0b8b00f302e2c03a40b8b09ef02e2415d6146605758151815d6148205758286815d609d605758288815d609da057581bf815d609320575838e815d6070205758279815d60a52057581c1815d609120575845b815d60cae05758449815d6145a057580308283a0ac7022f02b1c22f40b2d01af80eb806be03e601af80fb806be03e201af8151806be05da01af8177806be0e9601af8498806be07b201af82a1806be082a01af8209806be0aa201af8288806be0a5201af81fc806be087e01af815c806be082201af8248806be06fe01af827c806be09ee01af84c9806be10ae01af845a806be148201af824c806be04d201af8235806be045e01af8524806be0b1a01af8526806be04f601af84c5806be035e056382798158e10b2056385048158e0ac60575837f815d60e06057582cb815d607d208e282b1c25940ac7049902b1c13cc0ac7043b02b1c0e040ac7048902b1c0e0c0ac706c502b1c0b2c0ac7071702b1c1c140ac706fb02b1c1bf40ac7078302b1c0fb40ac7056302bac17540aeb055902bac19640aeb05750527c05dc149f04230527c10f40d59) (ReplayFast.packedGroup 3 0xed807680416135a0105840b8041609f2010582ff8041604d201058117804160e3e01058406804160a5201058177804160e960105849880416035e010582a180416082a010583928041608220105824880416139a010584cb804161492010585258163201db09650076c075c01db01f30076c07dc01db01f10076c07d401db02c50076c0a8c01db07cd0076c03e401db04f90076c13dc01db046b0076c09a401db02090076c0c4c01db08d50076c0c9c01db031d0076c1c9c01db04970076c0c8401db03150076c115c01db050d0076c14a401db080d0076c27a401db077f0076c144401db02070076c0dfc01db01050076c126401db02f30076c03b4041705130105c0e04041709350105c1e140417))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f90082c08bc020b02690082c23ec020b041f0082c11ec020b04e50082c0bbc020b02ed0082c077c020b05a30082c0784020b04c50082c06ec020b089d0082c14fc020b07cb0082c189c020b01a70082c097c020b03ff0082c11e4020b09c30082c1024020b04d50082c10cc0ab500ed8151803b603ea00ed80f8803b603ee00ed80f9803b603ae) (ReplayFast.packedGroup 0 0x82c205c020b02170082c238c020b07010082c26b4020b))))
def a0 : List (Nat × Nat) := [(118,0x19e0cb06082fc15e00f), (124,0x4f024010a00f), (130,0x19e0cd065830017e0ba057827812208e), (271,0x8003f41f40ea07483341960c105e02c015a041), (689,0x1e20ee06f033c1960c1050024411c084), (738,0x7f03f01c00d10678330174090038810403e00f), (767,0xcf065830417e0af0488238108041)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f70198c131c066302bb0198c0784066302010198c2424066304790198c28cc066302a70198c0cc408510487841b8186a06c3097f01b0c28b406c308b701b0c0ddc06c3048901b0c0e040d31033184bf80cc6135a0331827b80cc606aa0331826380cc614660331827c80cc604d20331811780cc6102e033184f080cc6055a033180ef80cc6090e0331845b80cc60662036181ad80d8606ee0361824480d860096036181c080d8609320361835780d8606fe0361842780d860a220361808380d860a1a096a81aac1ddc06ab035501b0c037406c1048784b28121e0576048781508121e0536048784d68121e09f2048781348121e045e0487840b8121e13c2048781568121e09ca048781768121e07b2048780ef8121e09ee048782638121e08c6048784538121e0a1a0487845a8121e094e048780258121e12d6048780478121e02e6048782ee8121e08d6048781e28121e0786048782ed8121e0ba209ca8235c14f40b3d046384b28118e09ca046381768118e07b2046380818118e0216046382ee8118e08a60463821d8118e078a0463829e8167a08770965021dc05dc08770107021dc1394087702ed021dc13dc087704f9021dc176c087705d7021dc04d40877006b0304410a612ca0429814d810a6055a042984d6810a609f204298117810a605da042981ec810a60a520429827b810a6095a042981a5810a61086042981a9810a60ed204298271810a60a2204298516810a6114e04298239810a606fe04298081810a602ee042981c8810a6093204298278810a60bba042981c0810a6078a042981c1810a6087a05da807dc26b401f704f9007dc09a401f7022f007dc205c01f703db007dc278401f702d5007dc109401f702a3007dc24d401f70597007dc0ab401f7020b007dc0b1401f702c7007dc139401f702ef007dc077c01f704f7007dc1c5401f70211007dc1c1401f704c5007dc163401f7029f007dc0fb401f70a47007dc1b4401f7057f007dc0afc01f701fd007dc113401f701e9007dc287401f703ff007dc242401f70479007dc0aa401f70429007dc28b401f708d3007dc03ec06ed042984b2810a609ee04298263810a6146604298165810a609ca04298176810a607b204298294810a605de0429827c810a605e60429842b810a6116a04298190810a612b604298271810a6084204298270810a6020e04298047810a602e6042981c3810a60bba04298310810a60852043b81a2810ee06c6043b81ad810ee06ee043b8029810ee0eee0a0481edc259407b702ad01edc082c07b702c501edc26b407b704f901edc08bc07b7026901edc205c07b702a301edc139407b702ed01edc0f6407b7052901edc0bbc07b701df01edc13dc07b704c701edc0b4407b7048101edc11ec07b7022701edc1bfc07b7041901edc19ac07b70a3b01edc0b2c07b704c501edc163407b704ab01edc0afc07b7044d01edc07a407b702f301edc215c07b708b501edc138c07b7032101edc0f6c087708e3021dc13840877029f021dc086c087703ed021dc0e1c0877057f021dc0ffc08770479021dc0aa408770417021dc06dc08770195021dc2874087708dd021dc256c087702d5021dc108408770107021dc023c08770173021dc177408770621021dc10a408770345021dc0d8c0877035b021dc0ddc08770053021dc1ddc1409042984b2810a61302042982ec810a6026604298091810a6023e0429844c810a609ea042984a381752084309650210c1394084302ed0210c13dc084304c70210c2894084301af0210c18340843037f0210c017c08430511048b4105e055e041782a38105e0aba041784768105e084604178269816b207b709ad01edc13e407b7026901edc077c07b702a301edc163407b7022f01edc205c07b704f701edc0f7407b701b501edc0f8c07b7070501edc137c07b7057f01edc109407b7043b01edc0e3c07b7040701edc15e407b7064702ab40c8600960321851180c86094e032180da8238a05e709650179c0b2c05e704e50179c0bb405e704f70179c13e405e7050d0179c13ac05e705110179c144c05e7078f0179c0dfc05e704990179c0e0405e704f30179c122405e700d70179c22dc05e705d50179c040c05e701070179c042c05e701770179c0bcc064301350190c04ec064305d90190c176c064305ef0190c016c064303bd0190c1774064303c7038b40bce12ca02f3827280bce05da02f3827b80bce09f202f3830680bce0c8602f3843e80bce00ae02f382ee80bce025a02f3840c80bce0bae02f381c880bce0bde02f381de81882041709650105c26b4041704f90105c08bc041702690105c205c041702a30105c1394041702ed0105c0f64041705290105c077c041704f70105c131c041708fb0105c085c041707010105c0854041702d10105c12040417047b0105c089c041704190105c19ac041708e30105c0414041702bf0105c1134041704430105c22740417068d0105c0ab4041701b90105c06d4041703e30105c23740417057f0105c1e04041702a10105c101c041701a70105c11e4041704b30105c0a9c041702090105c1434041704eb0105c1c84041705110105c13b40417050b0105c0dfc041704990105c0e04041704f30105c0e0c041704890105c0374041708b70105c10f4041707330105c22540417081b0105c1414123d020984b28082609ca020981778082605da0209827b8082609f2020982638082610ae020984ad8082609c60209826f808260722020981c980826035e0209808380826011e020982ee808260412020b81a28082e11a6020b81ad8082e06ee020b80298082e01ba020b842a8082e01e205d48104c2594041301730104c024c041302ed0104c08240417037f0105c14440417094f0105c245c041708550105c016c0417007f0105c176c0417012d02fc4082612ca020980b98082605da020981ec808260a520209824c808260702020982798082607060209821e808260e66020982ed8082600b6076880d7c2594035f04c700d7c27e4035f060900d7c01fc10a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4e5007dc0bbc01f702ed007dc077c01f704f7007dc0f6c01f70597007dc24d401f709e1007dc108c01f700fb0198c1514066303e90198c0f940663058d0198c15fc066301eb0198c14fc066304070198c134c066301e10198c08040663033102a1c242406c104d384d68134e09ca04d381778134e09f204d380ef8134e0d1a04d3826d8134e07ea04d384e0815ea066302a50198c0ad4066302c70198c26b4066304f90198c09a40663022f0198c205c066309e10198c108c066302a30198c24d4066305970198c15140663029b0198c121c066303910198c0fa4066303e50198c28c4066301df0198c15fc066304070198c1394066302ef0198c1634066301eb0198c1c44066304250198c0bb40663) (ReplayFast.packedGroup 2 0xfb84d6803ee09f200fb8117803ee04d200fb840b803ee054600fb80ef803ee041600fb807d80cc60b4a033182c080cc607da0331847180cc607c6033181f280cc61476058c807dc082c01f702c5007dc26b401f704f9007dc08bc01f70269007dc205c01f702c7007dc0a8c01f7))))
def a1 : List (Nat × Nat) := [(125,0xcf065830017e0af04f024403e00f), (215,0x6220a0030010003301800b4040018), (260,0xc441a407f03a81cc0e006b83201800b6056022810808002f00e806002000f806001e00c), (377,0x188c3480fe070035c1980c005b02000bc04a01d008003e00f), (400,0x18881e20cf05a02cc15e0a704201c4082031), (426,0xe006603200e2051), (432,0x7f03800be01f), (523,0x7883a81b00d0066031816c0a80538260112086), (528,0x31106902800e006783201800b605a029c10c08001800b404001f), (532,0x6cc1fc0ea07303801ac0cf05d02b4142091046821c10808001d00d803e00f), (541,0x1a40b0830010007f03b0178076020), (561,0x348161066030010007f02f01680a004a01d80d804001f00d0060018006), (565,0x3901680ac05401b006002e006), (579,0x9c02e008003c014006)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29b0031c0f9400c702130031c121c00c7057f0031c0e4400c703950031c0e3c00c704070031c11e400c705790031c0a9c00c701c30031c237400c702d50031c018c027b013d0165c10a40629013d84b2804f611ba013d84d6804f609ee013d81aa804f60576013d8272804f605da013d81ec804f60a52013d8263804f60222013d8286804f60a22013d83de804f606fe013d824c804f60702013d8244804f60706013d845b804f6087a013d8231804f61176013d802580c3a022309ad0088c13e4022301df0088c13dc022304c70088c129c0223004b04b54018e1302006384b28018e07ba006382038018e0af20063814d8018e055a006384d68018e09f2006381178018e09ca006381768018e07b2006382948018e09ee006382638018e020e0063805b8018e011e0063804b8018e02e6006384538018e08a6006382868018e129e006384048018e0e4e006383ab8018e0bba0063803c8018e08d6006381e18018e0bda006381e28018e0ba2006381bb8018e09ea006380b08018e0bb60063809182262006709810019c25fc006709650019c26b4006704f90019c09a40067022f0019c0a8c006705b10019c11a40067041d0019c1c2c006707110019c13dc0067066b0019c11fc0067047b0019c1204006702d10019c205c006702c70019c1394006702ed0019c0f64006705290019c077c006702a50019c0ad4006706270019c0834006708e30019c0a7c006701c70019c0fac006701c10019c121c0067057f0019c12a4006703890019c0e14006703870019c0654006704790019c0aa4006700330031c0ddc00c704f30031c0d3400c704f50031c0c7c00c703390031c1abc00c703830031c1d1c00c7043d0031c023c00c701730031c211c00c7006f02ee400ce09ee00338263800ce09660033846e800ce09ca00338177800ce09f2003380198018e027a0063806b8018e0ed20063845f8018e06520063818c8018e09a2006382868018e13ce006384da8018e00c608548019c2594006704f70019c131c006704b30019c1394006702ed0019c0f64006705290019c00cc0223050d0088c1c84022306e50088c14440223050b0088c0dfc022304990088c0e04022303830088c1224022308b70088c10f4022307330088c2254022307470088c13fc123d0033827b800ce098e00338259800ce09ca00338176800ce07b20033827c800ce116a00338393800ce12b600338253800ce033600338048800ce116200338088800ce0eae0033801980b2e076605ba8088c25fc022309650088c05cc022301070088c1c44022300630088c2144022309b50088c14540223053b0088c04bc022301110165c0e04059705bf0165c1224059705db045b4066e12ca019b82638066e035e019b80318183201f709ad007dc13e401f70269007dc08bc01f705b1007dc11a401f7041d007dc1c4c01f7047f007dc11ec01f70817007dc077c01f704e5007dc1a3401f705a3007dc074401f703e9007dc1b4401f70439007dc113401f708e3007dc217401f7093b007dc16bc01f7024f007dc065401f7019b007dc11e401f70401007dc100c01f70445007dc21bc0b0d000f84d68003e09f2000f81178003e04d2000f840b8003e0546000f82728003e05da000f81ec8003e0a52000f81778003e03be000f827b8003e098e000f8007803ee143200fb8101803ee124600fb823f803ee10e600fb843b803ee0d8200fb80ff803ee03f600fb8288803ee146600fb849b803ee126a00fb8156803ee084a00fb8208803ee092200fb820a803ee082600fb83a5803ee06fe00fb83a8803ee06aa00fb845a803ee093200fb83fe803ee0f7a00fb81c0803ee09e600fb8083803ee070600fb84f5803ee113600fb812c803ee0e3600fb82af803ee09e200fb8123803ee136604be8007c2594001f02c50007c26b4001f04f90007c08bc001f02690007c205c001f02c70007c0a8c001f04e50007c0bbc001f01df0007c13dc001f02a50007c131c001f02b50007c03ec001f031d0007c1c9c001f04970007c2734001f050d0007c1244001f05110007c2424001f054d0007c0dfc001f031f0007c2304001f07fd0007c089c001f08e30007c0a7c001f07030007c085c001f03ef0007c0fb4001f061d0007c0b2c001f03190007c1314001f08e70007c15fc001f000f0198c1e0c066300d70198c0c4c066303ff0198c1754066304790198c145c066301070198c042c066302a90198c017c066308410198c1834066305cf0198c011c0b51022783938089e0a1a022782888089e06fe0227824c8089e0702022781c18089e135a022782728089e05de022782488089e0a9a0227840b8089e058e0227827b8089e09f2022784848089e063a022783fe8089e064e022784608089e063e022784e68089e092e022781178089e04d2022781768089e07b2022782948089e03be022782638089e06620227847d8089e0e020227810a8089e020a0227811380f6e083203db822180f6e0d1a03db80dc80f6e036a03db846e80f6e087a03db818780f6e0f0203db802580f6e062e03db806e82252066309650198c26b4066304e50198c1c9c066304910198c082c066302ef0198c1534066308170198c0b1c066304f70198c13e4066309090198c0c740663050d0198c14440663037f0198c1ff4066308c10198c0c7c066309cd0198c125c066302690198c077c066303190198c035c066307e90198c041c0663033101edc131407b7058d01edc0c4c07b701b501edc206c061d0331840b80cc6058e033184d680cc609ee0331827c80cc609ca0331839380cc609220331848480cc611820331817780cc60a9a0331818e80cc60a1a0331828880cc606fe033183fe80cc6139a0331824b80cc6063e0331818c80cc601ae033183f480cc6020e0331811780cc603be0331826380cc603d60331818a80cc609b60331829f80cc612de033184bc80cc60096030e8105c26b4041704f90105c08bc041702690105c205c041701df0105c16940417089d0105c0f8c041703e50105c28ec0b19) (ReplayFast.packedGroup 3 0x499009ec0e04027b04f3009ec1224027b08b7009ec04f4059707470165c10ec059703370165c13c4059700e50165c053c059706290165c22640597011f0165c05840bb1013d84b2804f6135a013d827b804f609ca013d8221804f613ce013d8288804f606fe013d824c804f60702013d8244804f60576013d8176804f609f2013d8263804f60a1e013d83ad804f60666013d84f6804f60c1a013d80d7804f60fee013d80338195a00c709ad0031c13dc00c703550031c0ab400c704f90031c09a400c701df0031c0a8c00c704c50031c0acc00c704e50031c0bbc00c702ed0031c078400c704430031c0aec00c707110031c08bc00c708170031c0b1c00c702a50031c0ad400c709030031c0f7400c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2cb84bf80b2e0e2202cb81ec80b2e0bb202cb82ed80b2e00de02cb82ee80b2e070e02cb81e280b2e0a2a02cb829e80b2e0b3e02cb827980b2e074605d0809ec2594027b09ad009ec13dc027b0355009ec1394027b0443009ec0bb4027b03d9009ec14a4027b09e7009ec1444027b0513009ec1ef4027b04ed009ec0dfc027b0109009ec05dc027b) (ReplayFast.packedGroup 0 0xb2e12ca))))
def a2 : List (Nat × Nat) := [(7,0x33c1960c005f82bc12200f), (25,0x7b033c1980ca06483001740b405782ac14c09604880d804000f), (49,0xfe070035819e0cc064031c1800b705782a014209e04882000bc00f), (125,0xcf06603281800bf05b02bc12208e), (136,0x18882800e506002dc15e0a80488200076020), (158,0x5001fc0f607003581980c806002e016e0b005602a414c091040017808c020), (205,0x6220a0030010003301800b4052020), (261,0x33c1680af050024411c087), (275,0x19e0cb06002fc15e09e048823810e01e), (357,0x17e0b004781c00d604001fc0dc05e02a0140076036019808003e00f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c700f5c153403d7046f00f5c1b0403d7047900f5c25ec03d7040500f5c0aec03d704db00f5c1a3403d701c900f5c0f8c03d705af047140716054601c584d68071609f201c5811a80716102201c582728071605de01c580ef80716033e01c580d38071611c601c580e2807ae084e01eb80dc807ae0066058c80e2c07ac038b01a700e2c0a8c038b09ad00e2c13e4038b023500e2c2044038b000f00e2c1394038b02ef00e2c077c038b04f700e2c131c038b08f500e2c0b54038b08dd00e2c166c038b04d500e2c24ac038b02ad00e2c0cc4038b046f00e2c25ec038b02bb00e2c136c038b01c50199c07bc0b5501eb8151807ae135a01eb827c807ae046a01eb8408807ae033e01eb8471807ae034e01eb80d2807ae001e01eb8272807ae05de01eb80ef807ae09ee01eb8263807ae059e01eb8110807ae03d60333849580cce031e0333815680cce0662033382a680cce08de0333836080cce08f2033384bd80cce08060333815d80cce0b32033381f481a32066309650198c003c066309ad0198c1394066302ef0198c0bb4066304f70198c131c0663044d0198c0784066304910198c25340663054f0198c215c066305110198c138c0663037f0198c122c066304990198c1c9c066302030198c26bc066309910198c1d2c06630a330198c19ec066304f30198c1ccc13d501eb8151807ae135a01eb827c807ae046a01eb8408807ae033e01eb8471807ae034e01eb80d2807ae03be01eb8272807ae03d60331844e80cc605720331824880cc61326033080f5c003c03d702a300f5c26b403d704e500f5c0bbc03d704f900f5c077c03d704f700f5c131c03d702ad00f5c0cc403d7054d00f5c11bc03d706c100f5c25ec03d70a3300f5c0aec03d701eb0199c1a34066701b5019540cc6135a0331827280cc605de0331817680cc609ee0331826380cc6089a033180f080cc6129a033180f580cc60a22033180c080cc606fe033183a580cc610ca0498816ac26b405ab04f9016ac23d405ab02a3016ac08d405ab0811016ac067c05ab08e3016ac069c05ab01a5016ac139405ab02ef016ac077c05ab04f7016ac131c05ab0425016ac00cc05ab04c5016ac163405ab03e9016ac0f8c05ab01b5016ac169405ab02ad016ac0b54066306410198c0b3c066302210198c0cac066304db0198c07ac066304150198c104c066301870198c157c06630247025f40cae12fe032b815680cae135a032b827b80cae098e032b825980cae001e032b827280cae05de032b817680cae03fa032b822680cae03f6032b823780cae08f2032b83fc80cae1362032b84bd80cae1466032b815380cae00a6032b828580cae0a06032b849080cae0652032b819580cc609c60331824580cc60e4e033184e680cc6064e0331818f80cc6024e08948195c2594065708570195c132c0657050d0195c1824065705110195c041c0657037f0195c1754065704f3024c40ca612ca0329818d80ca6100e0329819580ca606ca032983ee80ca6020e081a816ac25fc05ab09ad016ac13e405ab01df016ac0a8c05ab0235016ac204405ab019f016ac238c05ab04e5016ac0bbc05ab01a7016ac109405ab0033016ac163405ab03e3016ac169405ab02ad016ac13dc05ab04c7016ac06d405ab04b3016ac0f9c05ab03e9016ac131405ab08f5016ac069405ab02a1016ac003c05ab02ed016ac166c05ab0775016ac10c405ab042b016ac0a3c05ab02e7016ac07ac05ab02bf016ac07f405ab044d016ac07ec05ab01e9016ac07bc05ab01ed016ac11bc05ab0479016ac12c405ab07f9016ac152405ab09b1016ac25ec05ab02a7016ac100c05ab0709016ac014c05ab05b5016ac142c05ab02df016ac140c05ab0921016ac0b540653031b0194c13bc065302090194c14440a1902d584b280b56098e02d5825980b5605aa0329830480ca610360329826580ca6061e032982718122a05ab0107016ac05cc05ab0635016ac0c9c05ab08d3016ac0ddc05ab067701be407ae001e01eb84d6807ae09ca01eb8177807ae09ee01eb8263807ae0a9e01eb826d807ae098201eb8498807ae092201eb84f5807ae019201eb8288807ae0a1201eb842b807ae116a01eb8083807ae06fe01eb8281807ae09c601eb824c807ae124201eb8245807ae0e4e01eb8101807ae135e01eb8501813ca006702b30019c07ac0af9000f81518003e135a000f82728003e05de000f827c8003e03be000f81528003e056a000f81638003e102e000f81348003e045e000f8007800ce0b6200338234800ce083a00338385800ce006602d5809680b56033e02d580d380b5611c602d5814d80b5607d202d5810980b56090e02d582c680b5611ea02d581c980b5603d602d582be80b56084a09e28096c26b4025b04f90096c08bc025b05b10096c11a4025b041d0096c1c2c025b04f70096c15fc025b09550096c1614025b09430096c108c09a9006384d68018e09f2006381178018e0b4a006382c08018e0892006380cf8238a0067000f0019c26b4006704f90019c08bc006702690019c205c006702a30019c1394006702ef0019c0bb4006701df0019c0a94006700fb0019c0784006704c50019c06ec006701e70019c0794006701e30019c00cc00c7093b0031c23e400c7020b0481400ce135a0033827c800ce04d2003380ef800ce054600338262800ce09ca00338177800ce05da003380f0800ce08860033815d800ce045e003382d8800ce08d20033820e800ce05860033827b800ce0cd60033823f800ce08f600338240800ce05a20033840b800ce098e00338156800ce0066006381aa8018e00c6012d84bc804b6027a012d8083804b6011e012d8049804b602e6012d83de804b60a1a012d8404804b6116a012d8393804b612b6012d8023804b600ee012d816a804b6025a0329808e80ca605960362816ac26b405ab04f9016ac09a405ab01df016ac131405ab02b3016ac08bc05ab0469016ac13dc05ab05f9016ac180c05ab02a1016ac0bc405ab057f016ac257405ab0449016ac10d410b9) (ReplayFast.packedGroup 4 0x1eb811a807ae102201eb8007807ae09ca01eb8177807ae05da01eb80ef807ae098e01eb8156807ae035a01eb8198807ae08de01eb8360807ae08f201eb83fc807ae0a9201eb84bd807ae146601eb8153807ae080201eb815d807ae08ae01eb8029807ae0ae601eb83be807ae09b601eb8285807ae096601eb80f7807ae03da01eb80f5808860eea022183848088613620221811080b560a1a02d5828880b5606fe02d584ba80b56093202d5840d80b5609e602d580838274a044304f70110c131c04430a330110c08240e4d01eb84d6807ae09ca01eb8177807ae03a601eb80d3807ae055a01eb8198807ae098e01eb8007807ae09ee01eb8151807ae09f201eb811a807ae102201eb8237807ae12f601eb815d807ae09b601eb80e2807ae03aa01eb8136807ae035a01eb80ef807ae034a01eb823c807ae080201eb82b9807ae080601eb8167807ae044201eb82c380caa03a701c500e9c074c03d709ad00f5c13e403d708e900f5c13dc03d7026b00f5c0a8c03d7023500f5c204403d701df00f5c239c03d7057f00f5c160c03d7059d00f5c0ab403d703ff00f5c102c03d7043300f5c11e403d705a7019840716054601c584d68071609f201c5811a80716102201c582728071605de01c580ef80716038a01eb8473807ae0afe01eb8156807ae03d602d5820880b56082602d5819880b5604be055a80f5c0ffc03d7000f00f5c0a8c03d709ad00f5c139403d702ef00f5c13e403d701df00f5c13dc03d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1c580d280716033e01c5815080716038a01d580ea807ae135a01eb827c807ae04ca01eb8474807ae04ce01eb8131807ae09ee01eb8136807ae04d601eb8137807ae0546) (ReplayFast.packedGroup 0 0x1c584bf8071612ca01c580e980716034e))))
def a3 : List (Nat × Nat) := [(7,0x19e0c005f82bc12200f), (25,0x1d40bf05982b015608a), (49,0xee06783341940b0050024411c084), (150,0xee06783341940b00488238118084), (226,0x6683281800bf057828412200f), (233,0x6683281800bf057824411800f), (404,0x7003381800a804f02000e205c028013806e020), (408,0x6002fc16a0af056024404000f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4db00d1c07240347059500d1c15640347026b00d1c0964034708eb00d1c191c034701b70346404ee135a013b827c804ee03be013b811d804ee1026013b82378239a01eb02a3007ac26b401eb04f9007ac0f7c01eb02a1007ac067401eb01a3007ac238c01eb0479007ac062c01eb00f5009dc11bc0277023b02d2403d612fe00f584b2803d608f200f58153803d6039600f5824c803d6070200f58244803d6116e00f584d6803d609ca00f5827b803d6098e00f583fc803d608e200f58519803d609e600f584ea803d6027600f58083803d60e6600f582ea803d6024e00f58277803d606ba00f58288803d601ea01d1828680746129e0854809dc131c027701cb009dc1264027704f3009dc2754027709ad009dc13dc02770471009dc11e4027702a7009dc238c0277029b009dc1394027704f9009dc07440277050d009dc144402770513009dc13bc02770127009dc075402770737009dc273402770a17009dc138c02770895009dc146c0277010b009dc137c0277013b00f5c03d40c6501d584b280756135a01d5827b807560a1a01d582888075609de01d580938075608e201d5824c8075609e601d58500807560a2601d582728075605da01d584fc807560a1601d5828180756124201d5827c80756098e01d5841d8075612ce01d580058075609c601d5841980756106201d58417807560f2201d580858075602ee01d583338075610fa01d582ec80756009601d5809d8075605c601d58447807560de201d58230807560c1601d583598075608ae01d5803c80756029601d583098181a03a3096500e8c139403a302ed00e8c131c03a309d500e8c27e403a3085700e8c1c9c03a3075700e8c138c03a306a500e8c03d403a3048b00e8c137c03a305d500e8c0e4403a3039500e8c040c03a3010b00e8c05dc03a3053300e8c177403a3081900e8c176c03a3007900e8c016c0eb101cb81bf8072e121a01cb82888072e0a1a01cb842b8072e0e4e01cb82718122a034b097f00d2c2594034b007f00d2c003c034b02a300d2c26b4034b04e500d2c0bb4034b03d900d2c14a4034b02ef00d2c13e4034b01df00d2c13dc034b04c700d2c0fec034b02b900d2c1134034b01e100d2c1044034b049100d2c2534034b041300d2c153c034b055100d2c215c034b08b500d2c264c034b051100d2c031c034b04e300d2c0dfc034b048b00d2c1264034b072700d2c080c034b09af00d2c2644034b074b00d2c1fe4034b0a3300d2c13cc034b073300d2c2804034b01a500e5c0674039708e300e5c137c0397063100e5c07140397055700e5c27c4039701c300e5c23b4039704c100e5c026c114101c584d68071609f201c580ef8071609ee01c5813580716039601c58475807160372058c80d2c2594034b02b900d2c26b4034b04e500d2c1244034b099300d2c0bbc034b041300d2c103c034b041100d2c13e4034b01df00d2c13dc034b04c700d2c156c034b055900d2c09f4034b027700d2c0744034b08e700d2c1684034b097b00d2c206c088d007f84d6801fe09ca007f8177801fe09f2007f80ef801fe00fe01a580d28071604be01c580e280756082201d582098156a038b09ad00e2c13e4038b01a500e2c097c038b023500e2c077c038b007f00e2c239c038b02a300e2c15fc038b03ff00e2c2044038b000f00e2c1394038b02ef00e2c1b04038b047900e2c11bc038b099d00e2c1024038b09c300e2c25a409a901a584bf8069612ca01a584d68069609f201a5811a8069603be01a5803f8069611ce01a58151806960afe01a581ff80696053a01a5815680696038a01a5840880696001e01a582728069605de01a581768069609ee01a582638069603a601a582a6806960d8201a5823c8069608de01a58154806960ff201a584bd80696146601a5815d8069600a601a5826d80696039201a580d2807560a1a01d5842b80756116a01d584ad807560e4e01d5842a8075609c601d5802380756002601d5802f80756091601d58306807560a5e01d584038075606da01d581b280756020e01d580b98075601ce01d584b8807560d6601d5809980756137a01d58356819f2034b097f00d2c2594034b09ad00d2c1394034b02ef00d2c0bb4034b005300d2c142c034b050300d2c2484034b04f700d2c131c034b0a3300d2c1fe4034b029d00d2c0b14034b04f900d2c08d4034b081100d2c0f64034b052900d2c1444034b037f00d2c13bc034b067b00d2c1264034b038100d2c13cc034b038300d2c1224034b08b700d2c049c034b0a0100d2c1ccc034b05f500d2c112c034b081b00d2c25d4034b05b700d2c0654034b018d00d2c13b4034b08e300d2c1384034b098d00d2c026c034b029f00d2c0864034b04e300d2c149c034b082900d2c1cdc034b051900d2c057c034b001300d2c017c034b00eb00d2c14c40bb1007f84bf801fe12ca007f80e2801fe058a007f8151801fe135a007f827c801fe046a007f8408801fe001e007f8272801fe05de007f8176801fe03be007f827b801fe098e007f8150801fe033e007f80d2801fe034e007f8471801fe03a6007f82a6801fe0d82007f844e801fe08f2007f8156801fe035a007f8237801fe054e007f81fe801fe0ff2007f84bd801fe1466007f8029801fe0a16007f803f807560a1a01d582888075606fe01d58277807560cf601d5824c80756070201d5827980756091201d5845b80756024e01d58500807560e6601d582fa80756103601d581618075612ea01d580da8163a00ff0965003fc139400ff02ef003fc0bb400ff0053003fc13dc00ff04c7003fc215c00ff08b5003fc256c00ff0727003fc215400ff04e3003fc011c00ff007f00eac122c03ab04df00eac06bc03ab080700eac0d9403ab039100eac023c03ab053500eac177403ab00f100eac006c0d6501d384d68074e09ca01d3815c8074e092201d384c980cc2038b02a300e2c26b4038b04f900e2c08d4038b081100e2c077c038b04e500e2c074c038b01a700e2c071403ab089d00eac0ae403ab049100eac264c0661) (ReplayFast.packedGroup 3 0x1d1826380746001e01d180e580746093201d1827c8074603be01d1803f807460a9a01d1807a80746027601d182798074613aa01d1827b8074608e201d183fc80746070201d1824480746116e01d180c080746070601d181518074605da01d181ec807460a5201d180d180746057601d1822180746037601d180f38074612f601d18365807460b0201d182c88074609a201d181388074604fe01d180cb807460a1601d182c680746038201d180e18074611c601d181f280746031a01d182bb8074611ba01d1821e807460e6601d18088807460a1a01d1845d807460a2201d18025825d2034709ad00d1c1394034702ef00d1c1b040347054d00d1c0bb4034704f900d1c077c034704f700d1c1df40347))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2ef00f5c134403d7050b00f5c140c03d7092100f5c0bb403d704f700f5c131c03d7096d00f5c25cc03d7050d00f5c279c03d7091900f5c041c140901d1840a80bda034b09ad00d2c1394034b02ef00d2c13e4034b01df00d2c069403a306c100e8c074403d70815017b4074612fe01d184b280746135a01d182728074605de01d180d2807460d82) (ReplayFast.packedGroup 0 0x3d709ad00f5c139403d7))))
def a4 : List (Nat × Nat) := [(63,0x19a0c005f82bc12200f), (122,0x3f819c0cc06002d01600ad04f024411a00f), (157,0x1c20b4057824411800f), (209,0x1800bf05b02d015e0ad0488238118084), (210,0x1800bf05782b412200f), (226,0x3b415e0ad048823811a087), (229,0x358033813c00f), (232,0xb004f024410a00f), (233,0x30017e0b505782b012200f), (234,0x1ac4c4614007003381980c005a024410808003f817804001f00c003c018006), (245,0x70034419c0c806002e81680ac048821010006102f01500a004d01d80c004001f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3810036c122400db08b70036c0c6c00db01270036c01fc00db03190036c0c4400db011d0036c131c00db00470036c0c7400db06a70036c273400db09130036c060400db02ed0036c0c4c00db06e50036c079c00db00770036c075400db006d008ac1814022b03a5008ac145c022b018b008ac064c022b0903008ac1414022b04c5008ac0194022b026f008ac09b4022b07c9032b401b612ca006d8049801b602e6006d82fc801b600da05d88006c26b4001b04f90006c077c001b04e50006c0bbc001b01a50006c074c001b06c10006c0744001b054d0006c003c001b01cb0006c1264001b03810006c1224001b08b70006c01fc001b02a30006c13dc001b02a50006c28d4001b06a50006c065c001b02a10006c0034022b023b008ac11bc022b08f9008ac045404bf00d3012fc031c06ad011584b280456032e011581508045600fe01158007804560d4a0115841d80456135a011582728045605de011580d28045603a6011582a680456146a011582638045609ee011583608045603960115824c8045607020115824480456116e011580c08045605460115827c8045603be011581108045609de0115819a804560a220115802380456023a0115828680456129e011584c980456022a025f83ac8097e067e025f83a38097e00ee025f80ea8097e0376025f80498097e0bf2025f816e8097e0566058c808ac2594022b01a5008ac074c022b09ad008ac1394022b000f008ac0bbc022b06c1008ac072c022b054d008ac1264022b0381008ac1224022b08b7008ac28d4022b083b008ac01fc022b06a5008ac065c022b02a1008ac0884022b04ef008ac1444022b094f008ac1434022b0507008ac13f4022b091f008ac264c022b04f7008ac0cd4022b011d008ac131c022b0047008ac135c022b04e3008ac0a94022b02a3008ac13e4022b01df008ac0744022b000d008ac08ec022b046f008ac23e4022b0357008ac1694022b029d008ac0604022b02ed008ac0f64022b0529008ac0aec022b04cd008ac136c022b00a7008ac0514022b0173008ac0724022b0115012fc0b7404bf012f012fc048c04bf011f012fc1a3404bf0899012fc0f8c04bf0099012fc138404bf038b02f04045612ca01158277804560a2201158286804560932011581c08045609120115824a80456028601158459804560bb6011582538045602260115808780456022a025f81b58097e05be025f843d8097e0b6e025f82918097e0ce2025f83c580da2044309650110c131c044304f70110c0604044304e50110c049c0443048b0110c138c044304fb0110c215c044309390110c247c0443050b0110c13fc044305030110c011c0443011d0110c2484044304c90110c0754044306e50110c08640443060d0110c18240443005f02654086612ca021980938086603020219805b8086602e60219824e808660bb20219823081aca03ab096500eac131c03ab04f700eac011c03ab018100eac139403ab02ed00eac1d1c03ab007700eac024c03ab017300eac17e403ab006d02ec4003612ca000d8352800361076000d826380036135a000d827b800360302000d80e5800360932000d82728003605da000d82388003609e6000d84ea8003603d6000d809380036001a01d58245807560e6601d582718075613f201d5827d8075610ae01d5828580756123e01d580ea8086609fe021981cc808660e8e0219810c81b9203d7096500f5c139403d704f700f5c131c03d704ef00f5c0cd403d7051100f5c011c03d7050d00f5c253c03d7050700f5c13f403d7091f00f5c1d7403d7010700f5c1d1c03d704cd03ac4065e12ca0197803f8065e001e019783528065e1076019784d68065e09ca019781778065e034a019780e98065e0a9a0197851a8065e09f2019780ef8065e0d82019780e88065e098e0197827b8065e03960197824c8065e0702019782448065e116e019780c08065e0546019781768065e0276019782388065e09e6019784ea8065e032e01eb815d807ae00a601eb83be807ae09b601eb8285807ae03de01eb80e4807ae03da01eb80f58088611ce022182bf8088607fe0221823c8088605520221810c8088609de0221819a808860a2202218023808860a1a022183ab8088600be022184b880886020e060c810cc2594043304c7010cc060404330127010cc00340433048b010cc002c04330733010cc138c0433082f010cc13ec0433005f010cc247c0433060d010cc011c09fd01eb84b2807ae057601eb8263807ae039601eb824c807ae09e601eb84ea807ae135a01eb827b807ae08e201eb8352807ae146a01eb827c807ae03be01eb80e8807ae070201eb8244807ae116e01eb80c0807ae054601eb8272807ae056a01eb8141807ae04e201eb813e807ae047201eb8346807ae03d6021980da8086609660219810c80886024e022182458088611760221842b8138a043304c7010cc275404330329010cc0b3c043300f3010cc15a406d501eb8157807ae135a01eb8272807ae08ae01eb815d807ae098e01eb80e5807ae093201eb8279807ae13aa01eb827b807ae08e201eb841d807ae146a01eb81c0807ae091201eb845b807ae030201eb8151807ae054a01eb8471807ae053e01eb82d7807ae058a01eb80f58086609de0219819a80866090e021981ab808660a220219802380866143602198510808660a1a0219850f8129a03d7049900f5c13cc03d704c700f5c13dc03d7038100f5c122403d708b700f5c060403d70a0100f5c049c03d7048b00f5c17d403d704e300f5c215c03d704d900f5c0bcc03d7009b02784065e03a2019781518065e135a019782728065e09ee019782638065e12f6019782c08065e0b22019780cb807ae03d60219815f808660eb2021983728086609160219842b8138a03d704c700f5c072c03d7049900f5c13cc03d709d500f5c20ec03d709ad00f5c139403d702ef00f5c13dc03d704f900f5c1b2c03d704d100f5c142c03d701eb010cc011c04330135010cc0cd4043304ff010cc25f40433091f010cc13ec09c5) (ReplayFast.packedGroup 3 0x499002ec0e0400bb0489002ec22dc00bb031d002ec1a9c00bb09cd002ec13e400bb01df002ec074400bb0181002ec0a8c00bb02a5002ec08ec00bb046f002ec169400bb08f9002ec0c5c00bb006d002ec086400bb04cd002ec0174010306050040c0ebc01030081008ac146c022b04a5008ac0c94022b023f008ac0e9c022b039f008ac0a5c022b045d008ac221409e1005d81d28017600ba0115828b804560326030e8036c259400db02a50036c0a8c00db01a50036c074c00db09ad0036c13e400db01df0036c08ec00db04e50036c0bbc00db06c10036c074400db046f0036c23e400db05a50036c003400db07270036c1c8400db050b0036c13dc00db054d0036c003c00db01cb0036c126400db))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x311002ec0c6c00bb06a7002ec011c00bb0127002ec031c00bb006d002ec04ec00bb02a1002e401b609e6006d84608225200bb0965002ec01fc00bb09ad002ec139400bb02ef002ec069400bb01d3002ec1b0400bb000d002ec0c6400bb04f7002ec003c00bb031b002ec031c00bb0311002ec047400bb04c7002ec011c00bb054d002ec072c00bb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7f0006c0694001b01d30006c1534001b06c10006c072c001b04990006c0e04001b04890006c22dc001b01810006c003400bb031d002ec1c9c00bb09cd002ec0c6400bb) (ReplayFast.packedGroup 0 0x1b09ad0006c1394001b02ef0006c13dc001b04c70006c003c001b))))))
def a5 : List (Nat × Nat) := [(6,0xc005f82bc12200f), (54,0x6ef31196983660e0060027810007f03701780a0030), (234,0x3480c003f81b80d805e01d80b404000c), (245,0xd621a406703001680ac04001840bc054028013809a020), (272,0xd621a406002d015807f02f01500a004f026807c01e00c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd827c80376098e00dd828680376092200dd8390803760a2200dd82a6803760a1600dd81bf803760a0600dd824c80376124200dd81c080376091200dd845b80376030200dd806e8039e05f600e781fb8039e07e600e7825a8039e104200e7840b8039e0d8a00e7823e8039e09c600e782778039e10ce00e783398039e110e00e780b58039e0282087c806ec143401bb0511006ec124401bb09ad006ec13e401bb023b006ec0aac01bb01df006ec13dc01bb02a5006ec239401bb046f006ec003c01bb00d7006ec227401bb08f7006ec23e401bb02a1006ec13bc01bb09f3006ec144c01bb04ed006ec049c01bb0989006ec037401cf04590073c0cdc01cf04e30073c047401cf083d0073c031408a100dd84b2803760a1a00dd82888037609de00dd809380376055600dd84f980376030200dd81bf80376093200dd81c080376092200dd8390803760a1600dd81768037607b200dd829480376104a00dd806280376028e00dd80ba803760d8e00dd82ec803760e4600dd848f8037609fe00dd802380376023a00dd83aa8037608c200dd808980376021e00dd835980376113200dd824e8037602c206e48040c25940103000d0040c26b4010304e50040c0bb4010303d90040c14a4010302ef0040c13e4010301df0040c13dc010302a50040c131c010300e70040c0f7c010302a10040c2394010301150040c1cdc0103031d0040c1c9c010304970040c138c0103050d0040c1244010305110040c15340103037f0040c0c9c010304990040c0e0401030081006ec08ec01bb046f006ec227401bb08f7006ec23e401bb0319006ec0c4401bb0317006ec047401bb0047006ec034c01bb00d7006ec0c6c01bb06ef006ec049c01bb09ff006ec031401bb0147006ec05d401bb0755006ec176401bb0113006ec043c01bb0461006ec226401bb06b3006ec058401bb049d03724035e135a00d7827b8035e09f200d7816382422010300e70040c0454010309ad0040c1394010302ef0040c1c9c010304910040c1534010303270040c1434010305110040c0dfc010304970040c0c74010303df0040c23940103000d0040c13dc010304f90040c0c7c010308c10040c01740103031b0040c09a40103022f0040c020401af00d7006ec037401ef0513007bc13b401ef08fb007bc067c01ef093d007bc1d9c11c5008184d68020609f20081807380206022a0081827b80206001a0081818e80206092e00818393802060a1a008182888020606fe008182728020605de00818248802060a9a008181938020611820081818f8020600ba0081818d8020604d2008183fe802060932008181c0802060706008184e68020607be008181768020607b20081829480206098e008180cb802060622008180238020600fe00818040803de00da00f78083803de094a00f78091803de023e00f782ea803de0eba00f7836e803de01e200f7807b80696093e01a5835980696109e09dc80cbc26b4032f04f900cbc039c032f011500cbc13dc032f000d00cbc0c74032f049700cbc1c9c032f050d00cbc1444032f037f00cbc1394032f02ef00cbc1244032f054d00cbc0c9c032f08c100cbc0c7c032f005d00cbc0c6c032f022f00cbc1ff4032f072100cbc142c032f09cd00cbc244c032f03df00cbc2394032f01df00cbc131c032f01a700cbc2404032f019d00cbc1fa4032f08e300cbc041c032f022700cbc03ec032f02bb00cbc25e4032f06e500cbc1414032f004b04b74045612ca011581ef8045611ca0115815080456001a011584d68045609ca011581768045607b2011582948045605de0115827c8045603be0115827b80456098e01158101804560d82011580ff8045603f6011584d78045607f20115815c8045608220115824880456129a0115820780456082a011583a58045614660115845a804561326011582888045606fe0115824c804560702011582798045607060115802e8045609de0115813480456045e0115823f8045610ee011584a880456126e011582d880456126a0115844d80456084a011584a28045607da011581aa8045609da0115835f8045611c6011582bc804560e0a011580e28045607d20115842f804560e1a0115837c80456096201158223804560de6011580258125201cf09650073c003401cf09ad0073c139401cf02ed0073c0f6401cf05290073c0bbc01cf04f90073c077c01cf04f70073c131c01cf00e7008ac080c022b01ab008ac1b04022b01ff008ac07ec022b09af008ac0fec022b02b9008ac1044022b0491008ac2534022b074b008ac28cc022b08b5008ac264c022b0511008ac0dfc022b0499008ac0e04022b04f3008ac0e0c022b005d008ac13bc022b0269008ac08bc022b047f008ac21dc022b00cd008ac226c022b087f008ac1ccc13d500e780068039e135a00e782728039e05de00e7827c8039e03be00e7827b8039e05ee00e7818e8039e0e4e00e7824b8039e139a00e784728039e0a1a00e782488039e0a2200e782a68039e06fe00e781938039e093200e780078039e0ffa00e782798039e118200e7802e8039e063600e781348039e045e00e784738039e0afe00e781ff8039e0a2e00e780668039e010200e781888039e034600e782628039e038200e784718039e044e04488066c26b4019b04f90066c08bc019b057f0066c13dc019b00d70066c0374019b05130066c13b4019b012d0066c063c019b02170471402060e4e0081824b8020609ca008184e68020611820081803f80206020e008182638020609ee008180238020609f200818134802060a1a008182888020606fe0081824c8020609e6008181c08020607060081818e8020605ee008181768020607b2008182948020600da0081809180206023e0081824f802060ba2008182ea802060eba0081836e8020601d6008180738020613ba0081807781aca00ff0965003fc131c00ff04f7003fc011c00ff04e5003fc1d1c00ff04cd03724017612ca005d809380176019a06b08007c26b4001f04f90007c077c001f023b0007c11bc11cd) (ReplayFast.packedGroup 4 0x73c259401cf00dd0073c22d401cf09570073c26b401cf04f90073c08ec01cf00810073c0aac01cf000d0073c139401cf02ef0073c13dc01cf04c70073c03dc01cf054d0073c11bc01cf00e7008ac28d4022b08f7008ac13bc022b0807008ac0db4022b0335008ac1444022b0181008ac011c022b094f008ac264c022b0507008ac13f4022b091f008ac1dac022b008f008ac1d1c022b04cd03ac403de05de00f78176803de089a00f780f0803de129a00f782d1803de13f605108073c259401cf00dd0073c215c01cf04e30073c255c01cf08e50073c26b401cf04f90073c08ec01cf00810073c0aac01cf000d0073c139401cf02ef0073c0bb401cf01df0073c13dc01cf02a50073c131c01cf054d0073c11bc01cf0a350073c227401cf08f70073c23e401cf095b0073c262401cf00470073c039c01ef08b7007bc0d6c01ef0489007bc0e0401ef0499007bc0dfc01ef0511007bc253c01ef0993007bc141c01ef0a15007bc13f401ef008f007bc02f401ef091f007bc284401ef0131007bc1d1c01ef04cd03b04039e12ca00e782638039e008e00e784c48039e10ae00e782718039e030200e780938039e13fe00e7805e8039e018200e7803e8039e132600e782ef8039e0c1a00e781d0806ba00fb0965003ec131c00fb007d0073c0ecc0c0900dd84b280376010200dd815580376001a00dd84d68037609ca00dd81778037609ee))
def a6 : List (Nat × Nat) := [(7,0x1c20b40578244118084), (46,0x6b104001fc0e206102a013c04000e), (62,0x50018008001a80cc06002d), (63,0x3119698348140060020005a020), (64,0xc005f82bc12201e), (102,0xcbe0ee06782c012208e04602100c2051), (107,0xe106782d0122084), (110,0xc460e106002fc15e091), (115,0x1c20ce06002fc15e091)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89d00c5c0d8403170a3300c5c14440317047100c5c253c0317050700c5c13f40317091f00c5c04f40317010500c5c1fb40317069700c5c24340317038100c5c1f9c031709ff00c5c122403170127045b404f6135a013d827c804f6054a013d811c823e2020b00bd0082c040c020b094b0082c11c4020b08570082c138c020b09190082c2814020b03650082c0ddc020b012704ff403ee12fe00fb84b2803ee004a00fb800c803ee0a1200fb8281803ee124200fb842b803ee09c600fb845a803ee12ae00fb806e803ee010200fb8155803ee001a00fb84d6803ee09ca00fb8177803ee05da00fb827c803ee03be00fb827b803ee098e00fb8226803ee03c200fb84a6803ee0a9e00fb8255803ee0a2200fb83f1803ee03b200fb81bf803ee0cf600fb824c803ee0e9a00fb8279803ee10ca00fb8081803ee011e00fb83ee803ee115600fb8452803ee13d600fb84fb803ee115200fb84dd813b2004b00dd0012c0204004b02ab0012c009401f703f9007dc0fd40af5002584b280096135a002582728009605de0025817680096098e0025806e8009600320025827b8009612f6002580298009605760025842b8009609c6002584ab8009611ca0025804080096001a002582a6800960a0e002581b08009614660025827e80096123e00258012803ee003a00fb814f803ee08e600fb800b803ee0bbe00fb8047803ee01ce00fb84ad803ee033a01a28073c139401cf02ed0073c13dc01cf04c70073c011c035d002584b280096135a0025827b8009601ba002582638009609ca00258177800960a9a00258519800960102002581b0800960032002584bd800960576002584ab8009611ca0025800680096054e002580098009600be0025823c800960bbe0025820380096011e002580d1800960c1a002580238256a003b0965000ec215c003b04e3000ec255c003b04df000ec238c003b09ad000ec1394003b02ef000ec0bb4003b0053000ec0aec003b08e5000ec0aac003b04f9000ec077c003b04f7000ec145c003b0855000ec062c003b0401000ec0074004b05eb0012c023c004b081b0012c129c004b01b50012c15cc004b026d03464006612ae0019847280066116a0019806e8006601020019815580066001a001984d68006609ca001981778006605da0019827c8006603be0019827b80066098e001981348006601ce001982a68006606c2001985198006601ee0019815680066004a0019815d800660886001980dd8006603ca001982628006605660019800c803ee054200fb8203803ee035a00fb81f5803ee08f200fb8471803ee054e00fb8313803ee0b1e00fb8108803ee0e2200fb807d80416022a0105851580416020a013d84f3804f612f204a6808ac1444022b04ed008ac0dfc022b0499008ac1acc022b084f0279403ee12ca00fb842b803ee09c600fb84ab803ee09be00fb8081803ee01f6011581cb817aa020b09650082c131c020b09ad0082c13dc020b004b0082c1394020b0a2b0082c1dec101100fb842b803ee09c600fb84ab803ee09be00fb8083803ee0a5a00fb84fc803ee003a0854800cc26b4003304f9000cc09a4003301df000cc255c003308e5000cc0094003304c5000cc1394003302ef000cc078c003301e7000cc06ec00330443000cc03dc003302ad000cc0204003302ab000cc0374003300e7000cc15340033022f000cc00340033057f000cc006401f70449007dc0f9401f70105051d4006612ca001984ab8006611ca001984d68006609f2001980ef80066045e001982bf8006604d2001982628006609ee00198263800661466001981b08006610ae0019827180066116a001982728006605da001984718006609c2001980e08006607de001984ad8006608d2001982d880066025a001980238006605860019820e8006601f60019825380066033600198047800661456001982ef800660a220019800c8045609e2037e807dc26b401f704f7007dc131c01f70a33007dc0d8401f704f9007dc077c01f70195007dc0d5401f7013d007dc041c01f707bd05154009612ae0025807b80096055a002584d68009609ee0025806e80096098e002582728009605de0025827c8009603be00258040800960556002584728009604d200258073800960a9a002585198009606c20025811780096001a0025826d800960d1a002580e48009603da0025819080096004a00fb82bf803ee034600fb81ff803ee07c600fb84ad803ee11c600fb82d7803ee042e00fb8381803ee043600fb807d80456032a011581aa80456084201158083804560f7a0a2a807dc0f8c01f706d1007dc165c01f70419020b4009612ca0025826380096135a0025827c8009609ee002582728009605de002584ab8009603be002580408009605560025806e8009611ca002581348009601ce002582a6800960d1a002581908009609b6002580e4800960efa0025807b80096055a002585198009606c2002581178009610ae0025827180096116a002580068009605da002582038009608f2002581538009601f6002584718009609be002581f4800960372002580da8009608d2002582cb800960dfe0025808a80096034e002584ad80096035e00258047800961456002582f5800960a22002580128065e0e2e037e808ac0a84022b0579008ac1c14022b08eb008ac1094022b064702ab403ee033e00fb81f6803ea01ef09ad007bc13e401ef01df007bc020401ef02ab007bc037401ef08e5007bc09a401ef00e7007bc08bc01ef02a5007bc160401ef089d007bc23e401ef093b007bc082c01ef08e3007bc289c01ef03ed007d4039e135a00e7827c8039e045e00e782728039e05de00e781768039e07f200e781fa8039e089a00e780f08039e0af600e782d18039e0b0200e782d28039e08f600e782d88039e0b2e00e781f68039e07ca08e2806ec020401bb02ab006ec26b401bb04e5006ec0bbc01bb02ed006ec13e401bb02d3006ec037401cf09570073c239401cf00e7007bc035c01ef044d007bc078401ef05a3007bc27040c55) (ReplayFast.packedGroup 3 0x8b70012c0374004b04f30012c1c84004b050b0012c140c004b09210012c13dc004b04c70012c28cc004b00810012c0d84004b02ab0012c2304004b000d0012c177c004b05eb0012c1e5c004b080f0012c008c004b039b0012c0ed4004b07a90012c03dc004b08270012c0434004b04ef0012c19ec004b012702fb4006601ba0019804080066135a001982728006605de0019817680066098e0019800c800960062002584c98009609a20025802981d7a0033097f000cc2594003300190012c215c004b04e30012c255c004b08e50012c22d4004b00dd0012c0204004b000d0012c26b4004b04e50012c0bbc004b04f90012c077c004b04f70012c131c004b0025007dc03ec0317054d00c5c259c0317))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x25845b8009601ba002582798009609ee00258263800961466002580408009606c2002581558009611820025800680096004a00f78081803de0f5200f7802e803de09de00f7840b803da004b09650012c0064004b09ad0012c1394004b06e50012c0bbc004b04910012c1534004b050d0012c1444004b037f0012c1264004b03810012c1224004b) (ReplayFast.packedGroup 1 0x2584d68009609ca0025817780096003200258248800960a9a00258286800960a22002581bf800960932002581c0800960912))))
def a7 : List (Nat × Nat) := [(12,0x62206002fc15e091), (14,0x1888b4c0fe06002bc14209104502000bc037010007c03000e), (18,0x1800bf0578280122036), (110,0xe106002fc15e091), (115,0x31106902800c004000b4040018), (130,0xd3862208f83f81c00ce066032010007102f00d004000e), (138,0xcbe16007003200e205e02d0150082020), (158,0x1920b4058028012208e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3810086c0af4021b00610086c0724021b09e10086c16dc021b058d0086c165c021b09350086c1224021b06570086c0924021b063f0086c06d4021b05450086c106c021b02990251403de010200f78169803de05a200f78376803de091e00f78272803de05de00f78006803de0a1a00f78248803de0a1e00f78288803de0d8200f783be803de039200f781bf803de13e600f78134803de045a00f7806e803de0d8a00f781dc803de077600f781de803de05f600f78183803de08aa00f7849b803de0b2e00f7849a803de0b6200f78289803de058600f78276803de058a00f7806d803de0bde00f7809b8179201bb0965006ec1bb401bb0269006ec139401bb0491006ec272401bb0739006ec0c3c01bb007f006ec277c01bb0311006ec06c401bb025902ab4020605ca0081837680206091e008182728020605de008185168020600420081828680206092200818288802060d82008181bf80206063a07fc8012c2594004b00190012c023c004b06ed0012c123c004b04e50012c115c004b02ef0012c0034004b04c70012c015c004b09330012c0084004b00250040c0134010303610040c18dc0a99001984b280066011e00198081800660dda001982478006609ca001981778006605da001980298006608ae0019800680066098e0019800c8020600ae0081849980206004a00818026802060c6e00818306802060c12008182a68020600be008181bb8020610aa0081807180206076205d4802bc0bbc00af050d002bc124400af0511002bc153400af037f002bc22dc00af0499002bc12240701002584b280096011e0025840d8009600520025837680096091e002582728009605de002581768009600a60025822b80096001a0025826380096126600258253800960042002580268009603ba00258520800960c6e00258306800960c12002582a6800960a0e0025802f8009600c20025827e8009610aa002580738009606f60025848f800960106002584ad8009605320025843680096049a002583368009606fa002581488009605920025812e8009611d2028e800cc25940033008f000cc00a4003306ed000cc123c003304e5000cc0bbc003302ed000cc014c00330457000cc0aec0033000d000cc131c003302e5000cc0064004b0025002bc0aac00af05a3002bc113400af0081002bc290400af0933002bc141c00af004d002bc13f400af060d002bc190c00af091f002bc015c01bb066d006ec04cc0d45008184b2802060dda008182478020609ca0081822b80206003200818012802060556008180b580206001a00818263802060a1a008182888020606fe0081824c8020607020081824480206010200dd80a080376009a00dd809a8037605ea00dd818380376121e00dd82ed80376116600dd84438037605be00dd80a68037610f600dd8185803760ce200dd8277803760cae00dd813480376090200dd8116803760f1609e08040c25940103050d0040c14440103037f0040c1264010303810040c1224010303830040c0064010302d30040c05ac010300bd0040c023c010306ed0040c123c010304e50040c0bb4010303d90040c14a4010304c70040c18340103087d0040c0184010302dd0040c04cc010301270040c2134010301230040c047c010306570040c13bc0103049f0040c08b4010309e10040c207401030823017c4009612ca002581698009602d6002580478009600520025837680096091e002582728009605da002581ec800960a520025817780096001a002582638009600420025828680096092200258288800960d82002584e48009606fe0025817b8009605fa0025824c80096009a002581c08009610fa002581c18009605ba0025809980096024e002584268009602460025808f800960cda0025818d80096093e0025815180096045a093e800cc023c003306ed000cc123c003304e5000cc115c003302ef000cc0034003300190012c0084004b04910012c1b040025002184b2800860dda002182478008609ca0021817780086001a002182638008612660021839380086009a0021831b81b0200330965000cc0b940033008f000cc00a4003306ed000cc123c003304e5000cc0bbc003302ed000cc014c003302bb000cc131c003302ab000cc168c0033044d000cc004c00330a41000cc24cc00330507000cc0134003304fd000cc183400330643000cc247c00330057000cc19b40033013303514004e0206001383768004e091e001382728004e0a1a001382888004e06fe0013824c8004e09e6001383d48004e01ee001384b08004e00ba04ee8006c131c001b09ad0006c13e4001b04f70006c1394001b02ef0006c0034002700810009c0aac002700dd0009c00640027050d0009c1244002708c10009c14440027054d0009c0dfc002703610009c28cc002704990009c0e04002704f30009c1224002708b70009c0094002700130010c040c004300f70010c1ea40043005d02774004e12ca001382728004e0922001383908004e0a16001382818004e1242001382868004e0a22001381bf8004e0bbe001382f58004e00260021800d8008601f6002183d4800860dd6002183598008609c6002180108116a01f70965007dc139401f702ed007dc016c01f704f7007dc13e401f70107007dc05dc01f70643007dc04d40bb5002584b280096135a002582728009605de0025800c800960922002582a6800960a1a002582888009606fe0025824c8009607020025824480096116e0025806e8009609e600258390800960a16002582818009612420025827b80096098e00258519800960102002581b08009605560025846080096001a0025827c8009603be002583728009609d6002580dd80096004a00fb84bd803ee035200fb840b803ee04d200fb82c6803ee01ee00fb82f5803ee0f2e00fb8011803ee08b200fb83d4803ee09c600fb8083803ee09be00fb83a3803ee03820336807bc259401ef050d007bc144401ef037f007bc131c01ef0103007bc023c01ef016b007bc275c01ef087d007bc05040d71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd0012c131c004b09570012c22d4004b09330012c0134004b00210012c029c004b008d0012c0514004b00250086c1c9c021b01ab0086c1b04021b01fb0086c2534021b040f0086c1444021b037f0086c1bbc021b04990086c09a4021b022d0086c2544021b08770086c0e04021b09350086c24dc021b02c30086c108c021b04250086c2514021b03830086c13b4021b07630086c10f4021b00f70086c111c021b00030086c045c021b04950086c171c021b00af02f0403de03ba00f78124822b2004b04c70012c0034004b09330012c0134004b08b50012c255c004b02e50012c0b44004b06ed0012c123c004b04e50012c0bbc004b02ed0012c014c004b02bb0012c0aac004b0a410012c2494004b06c50012c168c004b02690012c08b4004b037f0012c1134004b09370012c271c004b00db04a54008612ca0021826380086001a0021849980086009a0021800c800860dda002182478008609ca002181778008605da002180298008608ae00218010800960c1a00258304800960c86002585208009600be002582f48009607560854800cc25fc00330965000cc1bb40033048f000cc139400330457000cc0aec0033000d000cc131c003300b1000cc027c0033008f000cc206c003300190012c0b44004b0025007bc0b9401ef0081007bc03dc021b09570086c24cc021b04a70086c0084021b004d0086c0774021b02ab0086c2494021b06890086c1834021b05a30086c09a4021b022d0086c23cc021b) (ReplayFast.packedGroup 1 0x12c0b44004b00190012c1bb4004b048f0012c1394004b02ed0012c0f64004b05290012c115c004b02ef0012c0aec004b))))
def a8 : List (Nat × Nat) := [(6,0x6002fc15e091), (9,0x188c23e0e0060027812008003f81c40bc020), (12,0x8f830017e0af04001c406e020), (16,0x6220a0030017e0af04001c406e020), (18,0x18881c20c005f82bc10007f038817c06e020), (43,0x6230d982fc15e07e), (64,0x2800e006002fc15e07f038817c074020), (110,0x188c348140068033c1800bc05782a813c08003000a004001e), (123,0x7883941900b805a82bc152090), (125,0x1a40b0830010007f02f00dc040017)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e50036c0bb400db03d90036c14a400db04c70036c041c00db01730036c21d400db01350036c120400db04f30036c01b402a307e900a8c285c02a305d100a8c175402a306dd00a8c048c02a3011f00a8c0b3c02a3032300a8c127c02a3073b00a8c03bc02a3011500a8c092c02a3094900a8c09ec13c900ef8134803be01e200ef807780546094a0151807582772026b0965009ac1264026b0381009ac0e0c026b09e1009ac224c026b05db009ac1764026b0153009ac0544026b06b3009ac057c093d00dd8393803760a1a00dd82888037606fe00dd824c8037605fa00dd8071803760f0a00dd8240813ca010309650040c0034010302bb0040c1bb40103048f0040c1394010302ef0040c0bb4010300530040c0064010300250040c00f4010302e50040c0aac010305a30040c1134010301e90040c142c010305030040c248401030081006ec143401bb0511006ec0dfc01bb0007006ec0bd401bb04e7006ec0c1c01bb090f006ec223401bb06eb006ec0c1401bb02a3006ec017c01bb0173006ec02dc01bb0133006ec176c01bb05d9006ec016c01bb0153006ec177401bb03c70359402de12ca00b780b9802de020e00b78288802de06fe00b7824c802de05ca00b78376802de091e00b78272802de05da00b781ec802de0a5200b7843a802de023200b78279802de0e6600b782ea802de026a00b784b8802de08b600b781d6802de01e200b782ee802de003606b2802fc259400bf06ed002fc09a400bf04e7002fc13ec00bf091f002fc0bd400bf048f002fc139400bf02ef002fc0bb400bf0053002fc113400bf050b002fc140c00bf0921002fc0aec00bf04c7002fc206c00bf0505002fc077400bf068d002fc06d400bf08e3002fc287400bf02ff002fc011c00bf060d002fc182400bf005f02654001e12ca000782888001e06fe0007824c8001e0556000783768001e091e000782728001e05de000781768001e00a6000782638001e009a0007805b8001e0546000784b08001e01f20007823a8001e000e00dd80048037604d200dd82718037608b200dd827d8037601ba018b80c5806560c1a01958304806560c860195802f806560bba019581d5820ba0317096500c5c20e40317051100c5c0dfc0317049900c5c0b94031706ed00c5c123c031704e500c5c0bb4031703d900c5c14a4031702ef00c5c014c0317010700c5c05cc0317087500c5c0464031704f300c5c25c40317073300c5c17540317082f00c5c2764031703ad00c5c006c0bb9011984b28046604d20119824c8046607020119824480466070601198172804660576011982408046613c2011982cb80466112601198345804660bb60119845980466029a0119843d804660cb201198338804660f160656806ec0b2401bb00db006ec038c01bb0483006ec13cc01bb0481047d402de12ca00b78263802de009a00b78376802de091e00b78272802de05da00b782ef802de00b600b78321802de011a00b780b9802de147200b780998176a010309650040c0034010302bb0040c1bb40103048f0040c1394010302ef0040c0bb4010300530040c0064010300250040c00f4010304c70040c24cc010300210040c29040103004d0040c0234010301730040c28e4010305df0040c04cc0103005b02ed400f612ca003d84bf800f600ae003d842b800f61266003d8271800f6007a0081845b802060e96008182448020603f6008181c0802060e4e00818347802060d260854801ec2594007b0857001ec138c007b08b5001ec080c007b01fd001ec1c9c007b0931001ec2904007b074d001ec0dfc0a210025837680096091e002582728009605de002581768009600a60025815d80096001a0025826380096004a003d802b800f612ae003d845a800f61266003d8010800f6009a003d8046800f6007a008181fc8020607ea0081822680206129a008183a5802060a22008181018020606fe00818393802060ac20081824c802060dc2008183318020609e6008182778020611e6062a801ec215c007b04e3001ec255c007b02d1001ec1bb4007b054d001ec1b04007b0507001ec0c9c007b04fd001ec28d4007b091f001ec09a4007b08f3001ec28a4007b093501ad400960dda002582478009609ca0025822b8009605de002580068009605ca00258012800f6145a003d8040800f6020e003d801e802de06fe00b78288802de0a1a00b784a6802de0d820726801ec1264007b07fd001ec13cc007b0307001ec038c1095002581728009605a20025837680096091e002582728009605da002581ec800960a520025822b8009605de0025815d80096001a002582638009605a600258012800f60a1a003d8248800f60a1e003d8288800f60d82003d83be800f60392003d81bf800f613e6003d824c800f604d2003d8116800f60702003d81c1800f6021a003d8479800f613c2003d849b800f6126a003d82cb800f60b62003d8449800f60846003d8289800f609da003d8162800f6007a00b7805b8037601ba0119836280466077a0119822c80466060e011981968046609c6011980268046603ba0119823a804660d1a011983bc80466036a0119819b80466143a08e2805bc0b0c016f02d1005bc09a4016f010d005bc23cc016f0935005bc0b94016f048f005bc1394016f02ef005bc02dc02330091008cc1b14023302fd008cc0c3c023301dd008cc1a34023301b5008cc238c02330545008cc2874023308d5008cc1b0c06210091805380246016e00918069802460772009181dd80246077a009182f780246026e05e4801ec2594007b06ed001ec09a4007b09e1001ec206c007b0091001ec05140079010d817d804360d8a02f6801ec131c007b004b001ec0ac4007b0511001ec0dfc007b0499001ec0e04007b0383001ec09a4007b048f001ec1394007b02ed001ec0f64007b0529001ec0aec007b08f3001ec24dc007b0935001ec165c007b0513001ec13b4007b06d1001ec045c007b0495001ec1a34007b011d001ec0464007b01db001ec127c007b02ff001ec00f40dcd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6d900afc041c02bf017300afc0dfc02bf04ef00afc09a402bf047f00afc04d402bf02c904304054612ca01518151805460102015180068054605760151837680546091e015182728054605de015181768054600a60151800c80546004a0151801e8054605ca0151822b80546098e0151839380546062a0151817b805461226015184e68054605fa015184b0805460922015180f480546009a01518134805460a160151806e8054600da0151840d805460e720151803f805460a0a01518346805460622015180da80546143a08e28036c1c9c00db050d0036c144400db037f0036c126400db03810036c0e0c00db06ed0036c09a400db048f0036c139400db04910036c273400db031d0036c0bdc00db) (ReplayFast.packedGroup 2 0xa8c003402a302bb00a8c1bb402a3048f00a8c139402a302ef00a8c0bb402a3005300a8c006402a3002500a8c00f402a303d900a8c14a402a3045700a8c0a8c02a3015100afc1b0402bf01fb00afc0fec02bf049100afc253402bf034b00afc12b402bf002100afc144402bf))))
def a9 : List (Nat × Nat) := [(3,0x65f08f030015e09004001fc0e205e01b808003e011), (18,0x6002fc15e080038817c06e020), (30,0x36611e05f82d815e09003f0178068020), (47,0x5001fc0cf06002f01760af04f024011c08003880dc040010), (54,0x50419e0c0057827811c08003f81c40bc05001b80c004001e), (64,0x6002fc15e08003880dc04001f), (72,0xa083c40e20550268128092046), (91,0x197cb5057f0a0847819e0c0057823810808003f81c40bc05402800dc04001f), (110,0x3b819e09e04801c40a201e), (119,0xb4c0f1072033c15e08403c01c40c205d02d816409801e), (134,0x6b104f02140fe05f), (140,0x74235885f81e20e1068033c15e08e04202000fe07102f015006e01f), (154,0x3a11ac42fc0ee06f034019e0af047021010007f03881780a8037), (168,0x6002fc15e08003880dc04000f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53814c8014e0dea005381b88014e02f6005380308014e029a046c801ec2594007b0019001ec13dc007b043f001ec0aec007b0801001ec0bbc007b04db001ec0724007b01ef001ec1b04007b0735001ec1df4007b02eb001ec0f84007b07ef001ec1bb4007b000d001ec131c007b0269001ec23cc007b003d0029c04c400a7068d0029c04fc00a708c50029c01b400a7079d0029c1b2400a7079b0029c014c02a3008100a8c098402a302d100a8c009402a3050d00a8c144402a3051300a8c0dfc02a3049900a8c0e0402a304f300a8c122402a3065900a8c03cc02a305d500a8c040c02a307b300a8c1fb402a307e100a8c0c1c02a30729048f404fe12ca013f801e804fe0032013f827b804fe087e013f8400804fe05de013f8360804fe0e6a013f83f7804fe0576013f8376804fe001a013f8263804fe0592013f8115804fe0452013f8116804fe0042013f8012804fe145a013f8286804fe0f7a013f8288804fe0206013f8083804fe06fe013f83d9804fe0fda013f83df804fe060e013f848f804fe0e5208c68098c25940263043f0098c2004026302ef0098c1b04026307350098c113c0263050b0098c0bac026303e10098c0ba4026306ed0098c0034026302b70098c07740263062d0098c076c026306e90098c1e54026304af0098c13740263050d0098c015c0263091f0098c139c026305110098c0dfc026306c50098c1f540263008f0098c1dbc026306ab0280401b609ee006d8175801b607c2006d8479801b604d2006d821f801b61002006d8177801b609b6006d83f7801b60d1a006d8462801b60512006d8145801b6055e006d83cd801b604a2006d821b801b6037e006d82aa801b611ba006d82ae801b611c2006d831e801b60b56006d8348801b607ba006d810a801b6081a08448029c0b2400a7003d0029c006400a704f70029c0bac00a703e10029c23cc00a706ed0029c09a400a7043f0029c200400a702ef0029c1b0400a707350029c1fbc00a702bb0029c003400a7042f0029c1e7400a706c90029c1e6c00a7062d0029c09cc00a702d10029c1a3400a700810029c1e4c00a7006d0029c014c026307bf0098c0dbc0263008f03d94014e09ee005381758014e07c2005384798014e0dda005381348014e087e005384008014e05de005383608014e0e6a0053806c8014e00a6013181af804c6123601318286804c60f66013181bf804c6005207b68036c1ffc00db04e70036c0c1c00db050d0036c01b40263037f02884020604aa06488036c13dc00db02eb0036c1bb400db042f0036c1e6c00db04990036c13cc00db02c90036c0f8400db064d0036c24b400db041d0036c1b4400db04830036c1db400db02cd03ef4014e05920053827b8014e05d6005381f08014e01b20053806f8014e0a2600538496813b2007b06ed001ec09a4007b0019001ec13dc007b02eb001ec0b9c007b003d0029c0b2400a7079d0029c10bc0f11003d8173800f60032003d827b800f605d6003d81f0800f611e6003d8376800f604d2003d8400800f605de003d821f800f60576003d826d800f603de003d83be800f6098e003d8010800f602fe003d80be800f60306003d8012800f60a1a003d8288800f606fe003d824c800f60702003d8279800f60912003d83cd800f60cae003d832c800f604ae08048012c0064004b04f70012c10fc004b08010012c0bbc004b06c10012c1cd4004b07ef0012c0aec004b06ed0012c0034004b04c70012c22d4004b09330012c1e64004b07b10012c00a40f650021800c8008609ee0021821f80086100200218177800860d820021839a800860fde002182278008605760021837680086001a002182638008600ae00218186800860f32002183d8800860052003c800cc0aec003306ed000cc0034003304c7000cc123c003304e5000cc0bb4003302ef000cc115c00330053000cc00640043013f0010c013c004301810010c061c004301850010c04c4004301890010c015c0043006d0010c1d2c004301fb0010c0c9c00430a410010c00840049006d80fe801b60a9a006d81a7801b606a2006d843180d32004b00570012c215c004b04e30012c24cc004b036d0012c28d4004b003d0012c00a4004b00bd0012c1724004b08b902f34008612ca0021837680086091e0021827280086098e002180c08008600ae002184ab80086030a002180c380086009e0021809f8008605ce0021817780086001a002181348008611e60021833580086126a0021801080096011a0025831b800960a9a002583be8009609b6002585198009606f6002581be8009603de002581168009613c20025812b82012004300570010c24cc004302ef0010c1bb4004309870010c1724004309cf0010c256c004302a10010c15340043077d0010c136c004301db0010c0df4004301c90010c09740b29001984b2800660dda001982478006609ca001981778006605da001980298006608ae0019815d80066001a001982638006600320021801280086007a00218172800860102002180a8800860042006d8393801b6062a006d817b801b61226006d84e6801b605fa006d8248801b603d2006d8026801b60a16006d80af801b604d2006d8479801b601ba006d80368062e1036018b839c8062e00fe018b82828062e0d1a018b81888062e036a018b850e8238a02bf02fd00afc013402bf073700afc138c02bf031d00afc1c9c02bf031b00afc1b5402bf012700afc222c146d002184b28008602a2002180068008605760021837680086091e002182728008605de002181768008600a60021800c80086004a0021801e8008605ca0021822b80086098e002180d5800860d82002180fd800860922002184a680086069600218181800860042015f82888057e009a015f80468057e0182015f80b98057e06fe015f80af8062e09de018b84c88062e01a2018b831a8062e0fae05d880afc253402bf051100afc0dfc02bf03fb00afc0bb402bf03d900afc14a402bf06ed00afc09a402bf047f00afc24d402bf013500afc0b24139d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17b814c805ee0cb2017b84d2805ee0e6206de80afc018402bf014d03074054612ca015183f78054607020151824480546116e0151817580546085e01518400805460cbe0151817480546019e015183e28054609e6015181308054605320151837a805460cae015183d78054600c2015180a6805460792015181e68183a027f0965009fc2004027f04c7009fc1ca410d1005384bf8014e12ca005381758014e085e0053832f8014e0a52005384008014e0fde005383768014e076a005381db8014e0772005381df8014e0cba0053845a8014e06ea005383578014e123e005382868014e0702005383988014e0a22005382448014e0e56005381bf8014e0fe2005380678014e0f8a005382798014e04c2) (ReplayFast.packedGroup 2 0x151827b805460e6a015183f7805460d42015180298054605d60151821f805460dda015181f080546085e015183168054611d201518174805460932015181c08054609120151845b8054602a2015f84d38057e0792015f81e68057e02be017b832b805ee0fea017b8143805ee052a))))
def a10 : List (Nat × Nat) := [(12,0x1800bf05781c406e020), (16,0x6002fc15e07e02800dc04000e), (18,0x311030017e0af02800dc04000e), (30,0x33c1800bf05780dc04000e), (41,0x1a507682bc10005e02a813c082037010007c02200e), (54,0x1f40f1076034019e0c005e02d81600af0550278120070), (64,0x7883b41a00cf06682bc14e084), (152,0xd2830017e0b1057820004000e), (159,0x311974434a17e0a0030013c08002f0150040011), (168,0xd6217e0bc058029c0ed068033815e09e04001c009e04101b808002200e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ed0012c0034004b04c70012c009402ab00ad00aac23a402ab062d00aac02ac02ab028900aac0a2c02ab036900aac195c02ab030900aac0b9c02ab048900aac033c02ab00cb00aac13d402ab035900aac0a5c02ab024f00aac0de402ab032f00aac01240ca900ad827b802b6119e00ad8374802b60a22050c8055c13dc015702eb0055c0f840157043f0055c23a40157062d0055c0a240157025101454009612ca002580b580096011e002580aa800960136002580298009600320025827b80096087e002584008009605de00258360800960e6a002583f780096007a00258350800960cbe002582278009605d20025837680096001a002582638009605c2002580bf8009600c2002580a6800960262002583d1800960bb600258303800960bae0025816e8009602560025809480096118a00258145800960d0e0025816c800960c1e002581e68009602ca00258415816f20043016b0010c02f4004301550010c026c004300530010c00f4004300190010c13dc0043043f0010c0aec004308010010c0bbc004304db0010c0724004301ef0010c1b04004307350010c0bac004303e10010c0ba4004306ed0010c131c004300210012c00940157050d0055c14440157037f0055c13bc015708cf0055c1264015708e90055c18b4015703810055c0a240157028b0055c02ac015b04890056c0b64015b02510056c0f34015b00bb032b4026e00a6009b801e8026e0032009b827b8026e087e009b815d8026e1002009b81778026e09b6009b80e48026e03de009b83608026e0e6a009b83be8026e05d6009b81f08026e05d2009b83768026e098e009b81648026e0042009b80128026e0a1a009b82888026e06fe009b82778026e119e009b824c8026e11d2009b83168026e0702009b82448026e013600ad80aa802b6020600ad8058802b6017a00ad80b5802b6015600ad8398802b6079200ad81e5802b6007200ad81e7802b6079a00ad848f802b6017600ad832b802b6015a015f81468057e05ce015f811e8057e052a015f84d28057e0fb60658805dc05fc01770061005dc05340c1d00ad8164802b6048200ad823b802b611ba00ad82ca802b60b5600ad8150802b6058a00ad810e802b60b9a05128055c1264015703810055c1224015704f70055c1fbc015706a10055c197c015705290055c1bb40157072b0055c26a4015705f30055c0b9c0157017f0055c0b140157028d0055c195c015705ab0055c090411b9009b84b28026e004a009b82868026e0a22009b81bf8026e0932009b81c08026e0042009b801e8026e0032009b84678026e09de009b827b8026e087e009b84008026e05de009b83608026e0e6a009b83f78026e0d42009b822b8026e0cbe009b82948026e0576009b80068026e098e009b82ef8026e0fca009b83d98026e0bd6009b800b8026e123e009b81ce8026e076e009b81838026e12be009b84058026e0e62009b83948026e072e009b83958026e0b92009b805d817ca00a709650029c006400a704f70029c10fc00a708010029c0bbc00a706c10029c1cd400a707ef0029c00f400a706a10029c115c00a7065f0029c14a400a702eb0029c0f8400a702e90029c0aec00a706ed0029c003400a704c70029c0b6c00a7042f0029c23a400a70053004dc0b2401370223004dc09d401370021004dc00940137050d004dc144401370513004dc0dfc013704ef004dc126401370381004dc1224013700ad004dc05fc0137017d004dc060c01370657004dc1964013704f3004dc097401370253004dc08dc013708e1004dc2374013704ed004dc0ac4013701b7004dc0b5c0137009b0055c177c015707b30055c17ac015706db0055c005c0157039d0055c0edc015703070055c0114015700390055c18e40157095f0055c23240157072b0055c02ec0fa5009b846e8026e05ae009b824c8026e0702009b832f8026e0a52009b81758026e07c2009b821f8026e05d2009b804f8026e017a009b804d802ae0156015f82928057e0e5a015f831c8057e0792015f81e78057e123e015f819b8057e05fe015f827d8057e104a015f82718057e01720000804dc126401370381004dc1fbc0137065f004dc0bac013702e9004dc187c013705f3004dc0b0c0137009b00afc1ebc02bf057700afc00e402bf029300afc0cdc09e100ad84b2802b60a2200ad81bf802b6093200ad81c0802b60a2600ad8164802b60cbe00ad8294802b605d600ad81f0802b60fde00ad821f802b605d200ad8376802b60fe200ad8095802b60f5e00ad8094802b60c7200ad8398802b6079200ad801a802b6079e00ad848f802b60db600ad833f802b609f600ad83f5802b6016200ad804f802b6017a00ad8271802b6046e00ad8276802b6000200ad804e802b6017200ad8239802b6000a05cc8000c187c000305e10000c02b40003000102394014e12ca0053800c8014e09ee005381758014e087e005383768014e07c2005382178014e0c5a005384748014e1002005381778014e0d820053839a8014e0fde0053801e8014e0d420053832f8014e0a520053815d8014e001a005382638014e00a6015f83ff8057e09ce015f81838057e061a015f81828057e0a1a015f827d8057e0f66015f82888057e123e015f80b58057e06fe015f83988057e0932015f81c08057e0912015f83958057e02a2015f84598057e0cb2015f8130823ba02a304f700a8c0bac02a303e100a8c0b9c02a3017d00a8c23bc0cb10053800c8014e09ee005381758014e087e005383768014e07c2005382178014e0c5a005384748014e007a005382638014e00a60151817380546050e0151848280546120e01518477805460fea015183e8805460042015180bf8054602fa03788029c259400a700190029c13dc00a7043f0029c200400a702ef0029c1b0400a707350029c1fbc00a7003d0029c1a8400a702bb0029c003400a704c70029c1e8c00a7005300a8c1ecc02a3015500a8c040c02a3008f00a8c02f402a3016b00a8c054402bf037f00afc144402bf050d00afc1a541345) (ReplayFast.packedGroup 3 0x6ed0010c0034004304c70010c00f4004306a10010c014c0043009b0010c0084004b05df0012c1fcc004b07b30012c016c004b00550012c23a4004b062d0012c02ac004b03b90012c0efc004b065d0012c0c1c004b02890012c0dc4004b091f0012c0b9c004b07290012c1844004b015703064008612ca0021801e8008600320021827b800861002002183f780086089e0021821f80086001a0021826380086011e0021801080096004a0155802b80556061a015581b6805560dd201558283805560d2a015583e28055609fa0155817380556123e06d28012c2604004b09650012c0084004b008f0012c026c004b00530012c00f4004b00190012c13dc004b02eb0012c0f84004b043f0012c0aec004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x25824480096141600258036800960d92002580408009604c2002581398009610de00258289800960cb200258079800960baa002582e9800960f2600258166800960c9a002582c38009610e206d08010c2594004300190010c13dc0043043f0010c2004004302ef0010c1b04004307350010c0bb4004302eb0010c0f84004307ef0010c0aec0043) (ReplayFast.packedGroup 1 0x960a22002581bf8009609320025827b8009605d6002583768009604d2002583cd8009609e6002583f780096087e002581f0800960c5a00258346800960702))))
def a11 : List (Nat × Nat) := [(0,0x5540a705200d005e028013c09a049023011002200e), (16,0x1800bf05780dc04000e), (18,0xcbe16008083e81c80cf06002f016c0af055027812008e04001c00bc020), (85,0x3e41e20ec072034015e070), (86,0xe506701fc0e000e), (93,0x5e00fe07903a01a0082037), (168,0xe820f107703901a00b004081fc0e0041)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1030019c041c006701770019c04fc006706070019c121c006703a10019c0e440bb900158362800560932001581c080056091200158161800560d76001581f28005609e2001582b9800560986001580a780056002a0033816c800ce0cae0033829b800ce00ce063a8012c09a4004b058d0012c1e6c004b01910012c163c004b04c30012c15c4004b06bb02a54008612ca002182338008605660021817580086087e002183768008609f60021848f800860f2a0021831680086089e00218285800860a060021849080086100200218177800860d8a0021838e800860a520021824c8008607020021813480086084e00218122800860e5a00218019800860ae6002182bb8008602c2002181ee80086053a0021835d80086041a00218278800860b12002181f8800860a3a0021800f800860bda002180398008602e2002182ee80086078a05d6800cc2594003306ed000cc09a40033062d000cc1634003302b3000cc140c00330921000cc13ec0033091f000cc1224003304c7000cc238400330505000cc070c003301c1000cc237400330525000cc238c00330213000cc05840033058f000cc15dc0033029d000cc23b400330241000cc162c00330657000cc0fc400330065000cc14740033001f000cc01e400330607000cc025c0bd9001182718004608ea04e68004c0034001302bb0004c0064001304f70004c0ba4001302eb0004c10fc001308010004c0bbc001306c10004c1df4001304db0004c1cd4001301ef0004c0724001301ed0004c008400130a410004c015c001300090008c1194002301b30008c1374002304e30008c11d409cd000984b28002609ee0009839a8002600b600098520800260a1a000982888002606fe0009824c80026070200098244800260dda000984938002604d20009815180026089e0009821f800260a1600098281800261242000981758002607c2000983f780026057600098263800260c5a000983cd800260d1a00098516800260a820009827980026030600098004800460f3a0011849780046059200118115800461416001182898004609da001180ac80046020e001180858004602d2001180bb80046004a0011816d80046007a001180dc800460b6e001184718004611c20011812e80046039a0011832c800460b5e00118079800460caa00118162800460e06001182e7800460e2e001183838004600220055835a801560ace00558273801560106051c801ec2594007b04c7001ec060c007b0801001ec1fbc007b043f001ec0bac007b02bb001ec1bb4007b08eb001ec2374007b08e1001ec094c007b01bd001ec1b3c007b0659001ec124c007b0657001ec0184007b014d001ec03a4007b0607001ec175c007b016502364009609ee002583ce8009605920025817580096087e002581f0800960c5a002584978009604d2002581468009600da0025821b800960b5608dc8004c2594001304c70004c13dc001307350004c29040013050d0004c14440013037f0004c1264001302eb0004c249c001306ed0004c09a4001302a30004c1e6c001304f30004c060c001305410004c28b4001302bb0004c1fbc0013043f0004c0f840013062d0004c1a340013005b0004c0e04001304890004c197c001305290004c0ba4001300250004c042c001301690004c05dc0013003d0004c0b240013022b0004c08a4001302790004c13b4001305130004c01540013006d0004c16ac00130009004dc2374013700e9004dc0394013701b9004dc195c01370783004dc1acc013708e3004dc0a54013705af004dc1964013702a1004dc22cc0137015b004dc1e9c01370525004dc0f5c013703d302e7401b612ca006d824c801b60702006d8244801b60cbe006d8294801b605d6006d81f0801b61002006d821f801b6058a006d8366801b611c2006d82ca801b60542006d81f6801b60b26006d8471801b6081a006d80dc801b60c7a006d846e801b60cb2006d8387801b601e6006d838b801b60b96006d83d2801b6013205228004c2594001301070004c131c00130a410004c1434001305110004c0dfc001304990004c13dc001302eb0004c249c001306ed0004c09a4001302a30004c1e6c001304f30004c060c00130a2d0004c016c001303810004c1224001302c70004c113c0013043f0004c142c001305030004c2484001303e10004c2004001302b50004c16ac001305b30004c2374001302d70004c06e4001305b70004c238c001308e10004c1aa40013029f0004c16bc001301a10004c12f4001302a70004c01b40013041f0004c1064001306fd0004c15c40013063d0004c0af4001306590004c181c001300830004c14740013082f0004c002409cd006d84b2801b602ee006d824c801b60702006d8244801b609ee006d8400801b6087e006d8385801b60c7a006d832c801b61166006d8278801b602a6006d8029801b60bae006d81c5801b607aa006d841a817c200b70459002dc0c1c00b704e3023a40156044a0055821c801560b5608dc801ec0aec007b02a3001ec13dc007b0735001ec249c007b0a41001ec1434007b02eb001ec1bb4007b0269001ec1e6c007b0a2d001ec131c007b0511001ec0dfc007b0499001ec13cc007b0183001ec0094007b07ef001ec10fc007b03e1001ec18b4007b068d001ec0e04007b0489001ec113c007b050b001ec140c007b0921001ec2004007b006d001ec1b24007b0081001ec0984007b0273001ec144c007b06cf001ec1964007b0555001ec03cc007b074f001ec00f400ab02cd002ac106400ab0711002ac1bfc00ab0469002ac0b0c00ab03e9002ac238c00ab029f002ac014c00ab06b3002ac20a400ab000901834014e02a60053800d814e2007b0965001ec0b6c007b010b001ec041c007b06ed001ec09a4007b02a3001ec1e6c007b03e1001ec18b4007b04c7001ec15ac007b02bd001ec06f4007b0607001ec1834007b08e1001ec1b44007b0553001ec020c007b07c7001ec11a4007b03f1001ec1dc4007b02c5001ec1474007b05cf001ec004409cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1582858005605de001580f38005603ca001580f1800560e62001583ca800560c5a001583cd800560b1a001582a08005609e6001580c1800560032001581588005608ce00158342800560a7e0015803b8005600420015846e800560a46001580e38005611c60015800a80096045608fe800ac2594002b029b000ac131c002b050d000ac1444002b037f000ac1264002b0381000ac1224002b08b7000ac0bac002b06ed000ac09a4002b02a3000ac13ec002b091f000ac1e54002b079b000ac13cc002b0183000ac1634002b044f000ac10fc002b050b000ac140c002b0921000ac1b14002b02c7000ac0aac002b02b5000ac13b4002b0025000ac1464002b00eb000ac0054006704690019c282c0067) (ReplayFast.packedGroup 2 0x1580068005600220015827d80056123e001580048005614820015827580056040200158286800560a22001581bf800560932001581c08005609120015845b800560e3a001582948005603f2001582878005603760015837680056124e001581348005605560015807c8005600b60015815180056098e0015817580056087e00158227800561002))))
def a12 : List (Nat × Nat) := [(4,0xc005f82bc06e020), (8,0x2bf024003e00f), (10,0x6941800bf057808003e00f), (12,0x1d08e065fa2bf83d81c80cf06002d015e0a8053029412c090047021010007f03200ec04001f), (16,0x6b12bf86941ec0e706782fc1700af05582a414c09004202000fe05401e00ec04001f), (41,0x16106b01fc0bc05802b811806e01f), (45,0x48015403e00f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91f001fc181c007f0609001fc23cc007f0025001fc00fc0a09008384b28020e0f52008382e88020e0f5a05d48030c259400c304c70030c062400c306ed0030c123c00c304e50030c0bb400c308570030c24cc00c300610041c138c0107004d0041c1744010705d50041c012c010709f90041c1834010706090041c0ea4010703b1042a401ce12ca00738263801ce031200738376801ce091e00738272801ce05da00738275801ce06820073848b801ce06020073842b801ce0a2200738026801ce09c6007381bf801ce0dc200738025801ce13f200738304801ce00ca00738080801ce020609fc8032c1b8400cb05d50032c25c400cb03b1042a401860dda006182478018609ca0061817680186098e0061849980186009a09588025c023c0097008d04fe4005612ca001581558005600120015837680056001a00158263800560546001584938005614820015802d8005601f200158134800560a1a00158275800560a22001580dd8005603f2001581008005606fe001582878005609320015838e800560702001582948005607060015824480056116e001583628005600220015827d80056123e0015800a8012e09ee004b82728012e0302004b81768012e05de004b82488012e0e42004b80f38012e03c6004b82858012e004a004b82828012e00960061802a8018600c20065846e8019600ca007384f0801ce090200738279801ce002600738033801ce020e00738036801ce0f0e0073808a801ce0e66007382ea801ce12e2007380788276a00db02430036c08340aed006784b28019e09ca006781768019e0c12006784e88019e00d205dc8032c131c00cb01810032c143400cb05110032c0dfc00cb071d0032c14a400cb04990032c0e0400cb06ed0032c0b2400cb027f0032c08ac00cb02290032c08b400cb003d0032c218400cb05770032c13b400cb05130032c13cc00cb012f0032c19e400cb01090032c0b0c00cb020f0032c026400cb08c302784018612ca006180068018600220061827d80186123e0061852080186002a00618272801860e4200618248801860a160061815180186124e006181558018601f20061828680186001200618275801860376006180fc801860a1e006182888018606fe0061802d8018604020061824c8018607020061824480186116e006183628018609ee00618263801860302006181768018605de006180f38018603c600618012801860a0a006183768018604d2006180338018602660061803080196050a00658430801960b1a00658083801960386006583a3813fa00c309650030c002400c3000d0030c290400c304eb0030c07e400c3050f0030c143400c305110030c0dfc00c3071d0030c14a400c304990030c0e0400c303830030c122400c302010030c22dc00c3005b0030c1b1400c300150030c13dc00c304e50030c0bbc00c300110030c13ec00c3091f0030c1c8400c304910030c142c00c302a30030c249c00c302ab0030c03e400c301bb0030c131c00c301810030c0bb400c301e70030c078c00c300250030c141400c300550030c012c00c306ed0030c09a400c309e10030c120400c300130030c018400cb01070032c182400cb09d10032c01a40bb90061800a8018609ee0061815180186001a006184938018614820061802d8018605560061807c801860a1a006182888018606fe006180048018609d600618100801860932006181c08018609120061845b801860d8a006182728018600220061827d80186123e0061839080186092200618285801860376006180fc801860a1e00618263801860302006181768018605de006180f38018603c600618012801860a0a00618033801860dda00618134801860e3a006182948018607060061802a8018613c2006184268018609020061828180186124200618032801860cae006180998018600960061835b801860baa006184b8801860cb20061822d8018600c2006d8078801b6049601148032c259400cb06ed0032c04cc00cb04c70032c012c00cb05110032c0dfc00cb02690032c019400db060d0036c041c00db08610036c278400db084d0036c258c00db05d50036c25c400db06b30036c03c408b5006784b28019e0012006782758019e03f2006782878019e0a1a006782888019e06fe0067838e8019e0a520067824c8019e0702006781c18019e0912006781008019e116e006781778019e00aa006782638019e0096006780c08019e0dda006781348019e007a006784f08019e00ce006d832b801b600ca006d8306801b602e6006d82ed801b60bb2006d80a5801b602c606b28033c259400cf050d0033c144400cf037f0033c126400cf04810033c13cc00cf03810033c122400cf00090033c13ac00cf02010033c22dc00cf04c70033c060400cf01f90033c143c00cf069d0033c196400cf003d0033c0bbc00cf01bb0033c1bb400cf02690033c003400cf00610033c0a0400cf024b0033c163400cf04d50033c1e1c00cf07bb045d40186052a0061812980186051e0061844880186039e0061820c801860dfe0061837b816aa00ab0965002ac131c00ab004b002ac060400ab06ed002ac108c00ab0425002ac10f400ab069d002ac196400ab0047002ac195c00ab0295002ac091c00ab029103174011e12ca004782638011e00ca004783068011e02e6004782ed8011e0bb2004780a48011e02c2049e801ec2594007b06ed001ec0b24007b022b001ec08a4007b022d045d4009612ca002583768009604d2002582638009603ba002582c680096056600258012800f60492003d842f800f612ba003d827f800f60a7e003d8178800f6085e003d8219800f6008e003d83a3800f600ee003d8083800f60126003d8301800f6023a003d809c800f60a26003d8430800f60e7e09368012c09a4004b01dd0012c1634004b0025001ec14fc007b0033001ec25dc007b095d001ec0664007b027f001ec0914007b0449042e400ce05e208de8012c09a4004b01c30012c0704004b08dd0012c238c004b02450012c084c0aed) (ReplayFast.packedGroup 4 0xfe12ca003f8009800fe0a1a003f8288800fe06fe003f824c800fe09e6003f8376800fe091e003f8272800fe0922003f8390800fe0a16003f8281800fe1242003f8004800fe0dca003f802b800fe05da003f81ec800fe0a52003f800a800fe001a003f8263800fe04d2003f8240800fe045a003f801f8024e0f2e009380148024e011e009380b58024e00e6009381fb8024e07e60093817a8024e103e009383048024e0ca20093803c8147a00e709650039c126400e703810039c0e0c00e708f30039c278400e708930039c176400e705db0039c058400e701630039c127c00e7014f0359400fe0dda003f8134800fe0a1a003f8288800fe06fe003f824c800fe0702003f8244800fe0706003f8247800fe09ca003f8248800fe0e42003f8285800fe05de003f8004800fe09d6003f80f1800fe03ce003f80fc800fe0376003f8372800fe00ae003f8176800fe07b2003f8294800fe05f6003f832e800fe08aa003f84f0800fe123e003f802a800fe004a05048009c2594002706ed0009c123c002704e50009c0bbc002702ed0009c0054002702ab0009c00240027000d0009c131c002702d30009c0624002700730009c06ec002701f90009c0804002701e10009c079c002701e30009c0d84002700610009c1434002707210009c015c002706e50009c14440027050b0009c004c007f037f001fc17ac007f080f001fc020c007f07ed001fc01a4007f0107001fc27d4007f))
def a13 : List (Nat × Nat) := [(9,0x6002fc15e071030814004001f), (10,0x1800bf057808003e00f), (18,0xcbe5fa2e883d819e0c005d02e016e0b405982bc1520a6047021010007102f00ec066020), (25,0x7883901680b305602940e2033), (30,0x188c3660d1067830010007f0370178060020), (31,0x188c19e0c005f82bc10007102f014004001f), (35,0x74238b839418008003f81e40dc05e01d80c0052020), (37,0x5540a081780a0030010007c02200e), (42,0xe8474138b83941800bf05b82cc0fe07102f00ec052020), (48,0x18881800b404801c40c205e028008003e00e), (50,0x6b1311058018008003081500a003d01a00c004001f), (51,0x15fc34814008f030010005e01d80c004001f), (54,0x3d81e20ee073833c1920a6), (57,0x1d08d6217e07703781a00cf057821010007f03881780a803b), (65,0xd6216008f02000c205e028008003e00e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d50010c008401c708f5039f4037e0a2200df81bf8037e093200df827b8037e05d600df83768037e04d200df81f08037e11e600df83cd8037e09e600df81c08037e091200df80278037e089e00df821f8037e0a1600df82818037e124200df84008037e01b600df82738037e060e00df83ea8037e020600df82e88037e0baa00df835b8037e0f8200df832c8037e052a0656806dc259401b70499006dc13cc01b70381006dc122401b7044f006dc10fc01b7050b006dc140c01b70921006dc200401b702ab006dc1bb401b70729006dc012401b70045006dc1e8401b7091f006dc1a0c01b70295006dc1fb401b70657006dc040c0db900d984b2803660a1a00d982888036606fe00d9824c8036609ee00d98175803660dda00d981348036607c200d9847980366118a00d983cd8036609e600d98400803660dca00d9802780366089e00d9821f803660a1600d9828180366124200d9817480366098e00d980348036600f200d98037803660fc200d983cf803660d3e00d983048036610d600d9803b81a1200f30965003cc143400f30511003cc0dfc00f30801003cc0aac00f304e7003cc0c1c00f304fb003cc1f5400f3091f003cc023c00f3016b0434401be0a22006f81bf801be0932006f827b801be05d6006f8134801be07c2006f8479801be118a006f83cd801be09e6006f806f801be01b2006f8276801be0f7205128027c25fc009f04f70027c0bac009f03e10027c1fbc009f06a10027c1dcc009f02690027c23cc009f022d0027c23140f350013800a8004e0556001380048004e0dda001380068004e091e001382728004e009e00138009801be0592006f8099801be0282006f83b4801be00f2006f8286801be00ae006f8288801be06fe006f8034801be05a2006f8492801be0d8a006f8086801be04d2006f8183801be126e006f806d80d7a00d309650034c0bb400d300910034c17ac00d300690037c01bc01c706090071c05cc0bb1009184b280246011e009180b5821f200f30965003cc1bb400f3048f003cc139400f30009003cc013c00f30013003cc1da400f30141003cc04cc00f302ef003cc0bb400f30015003cc003400f30857003cc22d400f30933003cc138c00f300e3003cc01e4012300910074c126401d306d70074c0e0401d304f30074c023c01d3016b0074c122401d306090074c01ac01d305d90074c22dc01d309bf02a64024612fe009184b280246009e0091800980246001a009184998024601c60091803c8024601a20091806d8024612ae0091837680246091e009182728024605de00918004802460ed200918268802460282009180998024605920091817680246002a009181bf80246100e009182888024612360091813480246129a0091849b802460a9a009182838024609020091827e8024609e6009181bb80246123e0091834b80246011e009180b5802460c120091803581762009f09650027c25fc009f06ed0027c123c009f04e50027c0bbc009f00150027c0024009f000d0027c131c009f02e70027c013c012301810048c061c012301850048c015c012309570048c24cc0123003f0048c12640123037f0048c14440123094f0048c2534012309170048c141c012301e70048c078c012304fd0048c247c012300910074c1a5c01d3054d0074c00a401d30a330074c0dec01d3065b0074c189406b5009184bf802460932009181bf802460a2200918168802460cc2009184038024604d2009185178024606c2009181bd802461282009181168024613c200918123802460522062e801fc0e04007f0865001fc22dc0911001384b28004e0026003f8376800fe091e003f8272800fe002a003f8155800fe0012003f8006800fe098e003f801f8024605a20091803c802460a1a0091802b802460dca0091828880246124a009185168024601fa0091807f8024606fe0091813480246045a0091835980246021a009184f080246077a009181838024608aa0091849b80246084a0091802680246126a009182cb802460b62009181af8024609da0091816180246058a00918048803a60ef200e98304803a6066e00e98160803a600f600e980ed803a604b200e981b9803a60e3600e9814b803a60df20848803cc1bb400f3048f003cc139400f302ef003cc255c00f308b5003cc01e401d3037f0074c126401d306630074c1b1401d303810074c13cc01d304ef0074c122401d308f30074c22dc01d3054d0074c27040c5500798263801e6001a00798499801e6009a0079842b801e609c6007984ab801e605a200798376801e6091e00798272801e605de00798004801e60a22007984a7801e6129a0079848b801e61012007982a6801e60a0e007980fc801e606c20079851a801e609fa00798134801e6045a00798479801e6123e007984f0801e6126a0079848c801e6145200798046801e613ce007980ed825aa007f0965001fc004c007f06ed001fc123c007f04e5001fc0bb4007f0015001fc0024007f000d001fc131c007f003f003cc215c00f30933003cc138c00f3004d003cc012c00f309f9003cc182400f3009b003cc0dfc00f30511003cc253400f30809003cc141c00f300790074c13f401d307570074c247c107d009b81768026e10ae009b82718026e0096009b84fc8026e116a009b81778026e0556009b824c8026e09e6009b804d803a6123e00e9827e803a60a0e00e98226803a603c200e984df812aa01370965004dc1dac013700290336400fe12ca003f8376800fe091e003f8272800fe05da003f800a800fe0556003f8004800fe001a003f8263800fe0a1a003f8248800fe0e42003f802b800fe0dca003f8288800fe0a16003f81bf800fe0a06003f8490800fe007e009b82778026e024e009b80498026e0bd6009b83cb8026e00de009b822c8026e060e009b82ec8026e09c6088a8049c2594012701270049c1434012705110049c0dfc012706ed0049c123c012704e50049c131c0127008f0049c02f40127016b0049c21f40127066f0049c17640127004d0049c0c1c0fad) (ReplayFast.packedGroup 3 0x21816480086045a002184308008609e600218081800860f6a002183f0800860fda00218183800860e52091e800cc0024003304eb000cc06ec00330013000cc13dc003302eb000cc0f84003308f3000cc005400330131000cc1bb400330269000cc16340033050d000cc14440033037f000cc126400330381000cc2004003302ef000cc078c003301e5000cc079c003301f9000cc1b9400330057000cc197c00330529000cc113c0033043f000cc142c0033000d000cc131c003308c5000cc1e6c003309e1000cc1e74003300d9000cc037c0033006f000cc139c00330307000cc13ec0033091f000cc1cc4003300190010c0ac4004304670010c1a140043053f0010c23fc004300770010c1e4c0043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1030010c0b24004304990010c1bb4004304f30010c1fac004305d10010c1754004302310010c13b400430a070010c0394004304a50010c03c40d65001984b2800660a1a001982888006606fe0019824c800660012001982758006603f2001983768006600260019827b80066002a0019809880066009e0019840080066001a00198263800660032) (ReplayFast.packedGroup 0 0x10c2594004305110010c0dfc0043076b0010c027c0043))))
def a14 : List (Nat × Nat) := [(9,0x1800bf05781c404001f), (12,0x311833c1800bf057820004001f), (16,0xcbe5a6070034410006802f015009e044010007c02200e), (31,0x6ef060021010207e), (39,0x1e20b005781c00be01f), (52,0x31186cc18008003f81b80bc03b018008003e00e), (60,0x188c34a0c004802000bc030010007c02000e), (72,0xc461b308f830010007f0370178060020), (73,0x62308f830013c09004001fc0e205e028013c04000e), (77,0xd626220d9830017e08003001780a0030010007c02200e), (109,0xd621a5080838010005e028010406c031010007c02200e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19817b8006605da001981ec800660dda0019800c800a605a200298377800a60f9e00298134800a611e600298116800a611fa002984f0800a6062e0029832d800a6011a0029839c800a60e8e00298267800a606220029842f80c3a00330965000cc1c9c00330721000cc142c003304c7000cc0bf40033004d000cc1cdc003304e3000cc1434003309cd000cc244c00330497000cc0bdc003302ef000cc0bb4003306ed000cc0064005308f30014c00940053030f0014c133c0053008d0014c09a4005300dd024d4006612ca00198393800660a1a001982888006606fe001982638006605fa00198026800660e6e0019827180066063a0019824b800660daa0019827780066024e001983a2800660bb6001982ec8006610fa0019806081f5a002b043f000ac2004002b0735000ac1b0405dd001380048004e0dda0013800a8004e00260019827b800660fde00198014800660032003983cc8007a00330965000cc00a400330019001cc0b9c00730013001cc13dc0073044f001cc10fc0073050b001cc140c00730921001cc2004007302ef001cc0bac007303e1001cc1fbc0073065f001cc005400730009001cc1bb40073000d001cc131c0073050d001cc13ac00730057001cc1b9400730511001cc079c007301e3001cc05fc0073017d001cc060c0073037f001cc126400730381001cc13cc00730489001cc196400730657001cc1894007304ed001cc0124007308e9001cc18b4007308ef001cc013c007300390034c08b400d305df0034c17ac00d307970034c13bc00d300270034c008c00d303b50034c116400d3065d0034c0c1c00d308290034c138c00d3091f0034c0e3400d304df0034c1cc400d307290034c1ebc14250049827b8012605d600498376801260fe60049821780126085a004984668012604d2028c8014c0064005302e70014c004c005304f70014c2004005302ef0014c0bac005303e10014c10fc005300150014c0024005306ed0014c0034005304c70014c02c40053009f0014c00a4009300bd0024c00d40093050d0024c13ac009300570024c1444009301e70024c078c0093017f0024c05f4009301830024c0dfc009304990024c0e04009304f30024c1224009306590024c195c009306250024c0114009308cd03164011605ce0045801a801160a1a004582768011602fa004582888011606fe0045824c80116070200458244801160cb2004580c18011609e60045827b801160cbe004582948011605d6004581f08011605d20045837680116009e0045801c8011600d2004583ec80116119200458474801160e520045802480116008a006f8494801be11de006f848f801be0d06006f8289801be045a006f827d801be09de006f8371801be09c6006f83d5801be0792006f81e5801be079e00008034c13dc00d3065f0034c14a400d302eb0034c0f8400d304e70034c0c1c00d3090f0034c13ec00d3091f0034c1cc400d307950034c23a400d307ab0034c23bc00d3022d0182400e602fa00398288800e606fe0039824c800e6070200398244800e60cb2003980c1800e609e600398173800e609ee00398164800e6007200698273801a609f60069848f801a60f2a0069847480542007302c9001cc1444007304f7001cc0354007300cb001cc144c007304ef001cc096c007308cb03ce400d609ee00358175800d607c20035821f800d60dda00358374800d61266003583d8800d611d200358316800d6059200358482800d60f3a0035848381f4200330965000cc004c003304f7000cc20040033044f000cc10fc003302e9000cc005400330009000cc1bb40033000d000cc131c00330131000cc013c00330019001ac24cc006b0695001ac141c006b04fd001ac247c006b001f001ac00a4006b008f001ac1dbc006b07b1001ac1a04006b077b03b44007e12ca001f821f8007e089e001f82838007e09fa001f848f8007e10ae001f82718007e116a001f84008007e0bbe001f82f58007e0ed6001f81bf8007e0a22001f84048007e0046001f800f800d608e60035814d8267a00330965000cc1bb400330013000cc13dc00330015000cc04c40033004f000cc2004003307ef000cc197c00330009000cc0034003304c7000cc1434003304eb000cc015c003306e5000cc1444003301f9000cc0dfc00330499000cc0e0400330019001ac02b4006b04ef001ac23a4006b0021001ac01bc006b0035001cc1ebc00730069001cc00e400ef016b003bc1ed400ef07e5003bc0c1c00ef0729048f400e612ca00398286800e60a22003981bf800e60932003981c0800e609120039827b800e60cbe00398294800e605d6003981f0800e61356003982ec800e60bb60039832c800e602c200398477800e6052a0039844c800e602920656801ac2594006b0499001ac0e04006b0489001ac0bac006b02e9001ac1bb4006b0731001ac0f2c006b0035001cc00e400ef03cd003bc247c00ef067f003bc1a0c00ef076b003bc033c00ef07c5003bc059c00ef04f3003bc001400ef0297032c401be12ca006f824c801be0702006f8244801be09ee006f832f801be0a52006f8175801be07c2006f821f801be05d2006f8376801be098e006f83f8801be0256006f8094801be0e56006f831c801be0e62006f81e5801be006a006f81e6801be123e006f833f801be0d06006f83b5801be0052006f8047801be02ce006f8336801be000a006f832c801be11de006f814b8036a000b007b0002c05740bf9000180008001601720005804e800160b9a00058002811ca004309650010c14440043037f0010c1264004303810010c197c004305290010c0bac004303e10010c10fc004302e90010c1bb4004302c90010c1fc40043012b0010c04a40043072b0010c18e4004307310010c0f24004303cb0010c00d4004303cf0010c247c0043067f0010c1a0c004304fb0010c1dac004304e30010c02c40043009f0010c02f4004300210037c08dc00df02330037c13b400df05130037c000400df00b90037c027400df05cd0037c001408e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1982948006605de0019827b8006600120019837680066001a00198263800660a9a001983608006605ee0019819380066092e0019839380066063a0019848980066139a0019817e80066062600198286800660e420019837280066009a001980dd8006603f2001980f38006603c600198288800660a16001981bf800660932001981c080066070600198244800660032002581518009612c2002581348009601ba0025801480096004a00398187800e600aa00398267800e60e7600398083800e610c2003984f0800e613be00398240800e6142e003982e8800e60baa0039836e800e60fd200398167800e601de00398191800e6022a00398125800e612920039813d82792005306ed0014c09a4005307270014c1434005305110014c0dfc005304990014c0e04005303830014c131c0053004d0014c0c74005304970014c0c9c005302f70014c0bb4005303d90014c14a4005302d10014c1f3c005309350014c08b4005303170014c23ec005309e10014c224c005305970014c16c4005303190014c0b0c00530029001cc029c0073008d001cc0514007300390024c0c3c009304950024c045c009300030024c1784009300af02e3400e603ba0039842f800e60a7e058c8014c2594005309cd0014c125c005306ed0014c1ce4005307470014c133c005303110014c217c061d001984b2800660e4e00198286800660a22001981bf80066098e0019817e80066009a001984e680066063a0019824b80066064e) (ReplayFast.packedGroup 0 0x1984b28006600260019800a8006609ca001981768006607b2))))
def a15 : List (Nat × Nat) := [(0,0x155029c14c0a401bc0d806802f014009e04d024811002200e), (2,0xbe02000fe07d03a01b008203b), (9,0xc005f82bc04001f), (10,0xd282fc15e01e), (12,0xc005f82d015e020), (15,0x6220d2847818005e01b008003e00e), (16,0x32f86941c80d104802000fe05e027808003e00e), (26,0x622088040015e090038010404000e), (34,0x53829814808803201600af04802040fe070020808003e00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d9000ac176c002b0015000cc04740033091b000cc0cf40033087901bf4005612ca001580b18005602c2001584008005609ee0015809380056101a001583aa800560bf200158300800560792001581e88005600e200158322820b2001709650005c2034001700030005c021c0017008b0005c0214001702070005c2004001704f70005c13e4001709e90005c075c001701f30005c07dc001701f10005c14340017050f0005c13ac001705110005c0dfc001704990005c1c74001703810005c1224001708b70005c0064001702a50005c006c001700310005c00b40017002b0005c13cc0017023b0005c1214001700d70005c003c001708f70005c23940017089d0005c28d4001704ef0005c0a840017013d0005c144c001701270005c2624001704ed0005c00a4001708790005c009c001701750005c00540017045f0005c2094001700510005c002c105d002984c4800a608b20029841d800a6066e00298271800a6023a002984ff800a6018a04508013c2594004f01530013c21e4004f087b0013c1acc004f04f10013c15bc004f00a90013c009c005301630014c0b3c0e31001b84b28006e0032001b80018006e03ee001b82868006e0a22001b81bf8006e0932001b81c08006e0912001b845b8006e03e6001b82758006e03e2001b82878006e101a001b80438006e0116001b80428006e040e001b84008006e09ee001b827c8006e03ae001b80fa8006e05ee001b839b8006e063a001b84728006e113a001b82718006e027a001b818c8006e062e001b80698006e004a001b83778006e09de001b80938006e10f2001b80b78006e02ea001b83a48006e0052001b811d8006e063e001b834d8006e122a001b82818006e0a16001b80288006e003600398506800e602a600398239800e60d6600398278800e60f1e003981c8800e6072a003980b181c62005309650014c000c005301f70014c1434005305110014c0dfc005304990014c0e04005304890014c22dc005301f50014c0c74005300190014c0bdc005300250014c1bbc005301f10014c143c005301f30014c13ac0053080d0014c022c005308010014c13dc005304ef0014c049c005308790014c05b4005301790014c075c005302070014c23940053013d0014c0c5c005304f90014c2274005303190014c034c0053071d0014c14a4005300850014c0224005308f10014c23dc005302a10014c0c440053011d0014c1d54005305f90014c044c0053010f0014c010c1131002580018009603ae0025840680096040e0025847280096027a002584008009609f2002580f98009604d20025811780096127600258105800960bfe002584818009608d2002583688163200370965000dc2004003704f7000dc203400370127000dc18d40037016f000dc05c4003709a1000dc283400370473000dc0e4400370393030a4006612ca001980018006603ee00198286800660a22001981bf800660932001981c08006609120019845b800660e3a001980f98006609d6001980f8800660a1e0019840680066010e0019804580066010a0019810380066040a001984008006609ee0019827c8006613d2001980fa800660cd20019825b8006609e60019800c8006e005e001b848a8006e05ee001b84888006e063a001b82818006e0026001b833a8006e0a16001b84b08006e136e001b836a8006e0dde001b80288006e024e001b843c8006e02de001b80b88006e02ea001b82fb8006e0e92001b82f98006e0e5e001b818b8006e113e001b818c8006e0036002582e0800960bf6002584ca8009608820025830b8009602b604ba800dc0b7c0037014d000dc18940645001984b2800660a1a001982888006606fe0019824c80066101a001980018006603ea0019825b8006609e6001980fb8006607020019824480066116e001980f98006609d6001980f8800660a1e001980438006601160019804280066040e001984008006609ee0019827c8006613d20019817a8006609ce001981838006605fa00198264800660d8a00198490800660a06001982858006600a20019800980066136e0019809380066002a0019843c8006602a6001980b8800660c4606b2800ac2594002b06c5000ac2004002b04f7000ac2034002b0635000ac05bc002b0171000ac17ec002b0623000ac006c0d65001381168216a001b09650006c0254001b00970006c188c001b06b30006c054c001b001b02fd4000e0006000d840081392000704c70001c0034000700030009c19a4002702ef0009c0024002706c10009c27340027002f0009c1994002707ff0009c2484002707210009c142c0a05000981fc80026092209528001c25940007000d0001c131c000700090001c004c000700150001c13dc000704e50001c0bb4000702ef0001c0064000707250001c1134000701e10001c12440007094d0001c1d94000709cd0001c0d04000703010001c215c000705110001c080c0007004d0001c138c0007037f0001c0d14000701810001c000c004b06ef0012c13bc004b09910012c1b64004b00d10012c1d14004b05d90012c176c004b006b0012c1f5c004b00c103044000e098e000380098000e002a0003827b8000e09ca000381778000e05da0003800c8000e03c2000380048000e0e4a000384e68000e0406000381a28000e0302000380d58000e001a000381808000e0682000383b28000e081e000384a68000e0922000381fd8000e07b2000382948000e0dda000381348000e08fe0003849a8000e06760003800180096094e002580ee8009601ee002584858009611060025813e8009604fe002580838009613e209ea8001c2594000700e10001c1bb4000702690001c14440007037f0001c1264000703810001c0e0c000704c70001c0604000705090001c140c000709210001c215c000704e30001c0134000703fb0001c1dec000701170001c000c004b01070012c029c004b008d0012c0514004b05c70012c21d4004b08af0012c0e3c004b08930012c24dc004b04730012c050c004b05130012c02bc1145) (ReplayFast.packedGroup 3 0x19808e8006607020019824c8006606fe0019800c8006e025e001b80928006e0242001b835e8006e0ea6001b82908006e0132001b801b8006e0c02001b805a8006e0146001b82e68006e0f8605e0800cc0a7400330989000cc215c003304e3000cc255c003309ff000cc225c003300bf000cc129c0033099b000cc064c08f1001584b28005610ae00158271800560916001584008005609ee001584c480056146a0015845a80056101a0015804580056010a0015804480056024e001584ff80056028e001580ba80056017e001583fd800560bb20015800a8006613320019842180066068e0019824e800660a220019808e8006606fe0019832581aca002b0965000ac2004002b04f7000ac049c002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15840680056040e00158017800560ffe001584728005603ae0015827c80056113a0015809e800561312001580fb80056004a0015851a8005613260015804380056011600158042800560112001580f98005603e2001584788005611ee001582d2800560542001584ad80056053a0015800a80066116e001981ad8006606a6001981b1800660912) (ReplayFast.packedGroup 1 0x561306001584c08005612fe001580018005603ea00158005800560e4e0015842b8005609c6001582458005610020015827b8005612ae))))
def a16 : List (Nat × Nat) := [(1,0x30017e0af), (4,0x1b305a8240082021), (5,0xc461b205f82d015e021), (6,0xd6214103f815007803b01c00dc06401f), (9,0x4001e20e106782bc140084), (10,0x6c81a00bf05a02bc09e021), (18,0x6c819e0bf05a02bc122084), (19,0x35884001c20d005002000fe07703701780a804f02680ec06e01f), (20,0x6703301900ac03881b80bc055027813403e00c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x393000bc17b4002f098d000bc17e4002f0161000bc046c1131001584b28005600160015815c80056132600158286800560a22001581bf800560932001580018005603ee001581fd8005610020015827c8005603ae001584c28005609120015845b8005603e6001582758005603e2001582878005607ea001581fc80056101a0015804380056011600158042800560112001581038005609ee001584f480056005e0015801880056005a001580158005611120015827980056123a00158490800560026001582718005609ce0015851a8005609de001584728005604760015824580056024e001584298005611e20015814e80056002a001784958005e034e001780cf8005e09da001782468005e11c60017826f8005e0192001780c68005e0082001780118005e09d20017808b8005e002e001981dc80066077a001982f180066013e0019805080066014a0019825c800660c320019802c81852002f0965000bc21e4002f017503a44005612ca0015815080056053a0015827b80056024e001582458005609f20015811d800560a22001581bf800560e3a00158294800560a260015806380056002a001782dc8005e031e001782748005e11c6001782708005e033a0017800b8006600760019824680066023a0019800c8006e08a2001b843c8006e004e001b80b78170a003300b3000cc03140033052b000cc12840033098f02f94005612ca0015827b800560a260015806380056024e001582888005606fe0015827c8005609da001584ff80056018a001580618005602ea0015843c800560772001581de8005608a20015809b8178a0017080d0005c000c001700870005c022c001700850005c0224001702070005c2004001704f70005c13e4001701d70005c07cc001701f70005c07c4001701f50005c002c002b0957000ac22d4002b0727000ac264c002b002f000ac00c4002b002d000ac00ac002b07ff000ac2394002b089d000ac0094002b013d000ac28d4002b0015000cc0d9400330349000cc13bc0033033f000cc26e40033035d000cc0d9c0033090d000cc0db400330357000cc08ec0033000f000cc214c00330051000cc14a400330499000cc23dc003302a1000cc0a7400330381000cc256c0033011d000cc00640037012f000dc048c0037011f000dc226400370099000dc00dc00370601000dc028c00370075000dc1784003705e3000dc188c003703c103594006612ca0019814e80066116a001984ab8006610f20019844b8006602da00198253800661336001980c9811e2002b097f000ac2594002b0003000ac07d4002b000b000ac1c9c002b01f7000ac255c002b080d000ac00bc002b07ff000ac0094002b0a35000ac075c002b0207000ac2394002b013d000ac2004002b04f9000ac2274002b0031000ac215c002b04e3000ac022c002b04f7000ac07cc002b01f1000ac2624002b048b000ac00540033023b000cc0d34003304f3000cc0ddc00330343000cc049c003309ff000cc05d41005) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4eb000bc2034002f008b000bc13dc002f0127000bc21e4002f0175000bc1cdc002f04e3000bc0324002f0749000bc05c4002f016d000bc0fe4002f03f5000bc2444002f0881000bc139c002f071d000bc14a4002f0085000bc0224002f0207000bc08d4002f08f1000bc0a84002f01a7000bc067c002f0311000bc137c002f0391000bc0e54002f) (ReplayFast.packedGroup 0 0xbc07cc002f))))
def a17 : List (Nat × Nat) := [(5,0x1b205f82d015e021), (10,0x1b205f82bc04201f), (11,0xe066b131186c83480f1066830417e0b5057827810807f02f015009e04901f00ec04201e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1320 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1320 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1320 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1320 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1320 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1320 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1320 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1320 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1320 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1320 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1320 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1320 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1320 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1320 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1320 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1320 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1320 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1320 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1320 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1320 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1320 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1320 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1320 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1320 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1320 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1320 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1320 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1320 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1320 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1320 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1320 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1320 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1320 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1320 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1320 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1320 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1320 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1320 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1320 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1320 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1320 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1320 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1320 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1320 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1320 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1320 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1320 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1320 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1320 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1320 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1320 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1320 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1320 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1320 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1320 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1320 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1320 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1320 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1320 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 22, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1320 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3798) : outRef i%2≠0 → outRef i/2<1320 ∧ newAt (outRef i/2)=i := by
  by_cases he0_30 : i<1920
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
    · by_cases he15_22 : i<1408
      · by_cases he15_18 : i<1152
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
      · by_cases he22_26 : i<1664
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
        · by_cases he26_28 : i<1792
          · by_cases he26_27 : i<1728
            · have h := routePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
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
  · by_cases he30_45 : i<2880
    · by_cases he30_37 : i<2368
      · by_cases he30_33 : i<2112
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
        · by_cases he33_35 : i<2240
          · by_cases he33_34 : i<2176
            · have h := routePg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := routePg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
          · by_cases he35_36 : i<2304
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := routePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
      · by_cases he37_41 : i<2624
        · by_cases he37_39 : i<2496
          · by_cases he37_38 : i<2432
            · have h := routePg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := routePg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
          · by_cases he39_40 : i<2560
            · have h := routePg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := routePg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
        · by_cases he41_43 : i<2752
          · by_cases he41_42 : i<2688
            · have h := routePg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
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
    · by_cases he45_52 : i<3328
      · by_cases he45_48 : i<3072
        · by_cases he45_46 : i<2944
          · have h := routePg45 ⟨i-2880,by omega⟩
            rw [show 2880+(i-2880)=i by omega] at h
            exact h
          · by_cases he46_47 : i<3008
            · have h := routePg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := routePg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
        · by_cases he48_50 : i<3200
          · by_cases he48_49 : i<3136
            · have h := routePg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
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
      · by_cases he52_56 : i<3584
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
        · by_cases he56_58 : i<3712
          · by_cases he56_57 : i<3648
            · have h := routePg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · have h := routePg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
          · by_cases he58_59 : i<3776
            · have h := routePg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
            · have h := routePg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3798 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3798 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3798 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3798 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3798 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3798 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3798 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3798 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3798 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3798 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3798 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3798 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3798 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3798 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3798 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3798 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3798 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3798 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3798 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3798 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 40, newAt (1280+i.val)<3798 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1320) : newAt i<3798 → wantedMask (newAt i)=get4 s18 i := by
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
    · by_cases he15_18 : i<1152
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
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
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
