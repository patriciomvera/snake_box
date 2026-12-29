import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xb1443a0b0849e13a82c410e449a122029a1034297125c40b12f829910304950fbc48612084810960251102825410e0257114040910d4a5e10dc0ce03340aa10800a902a041d029c41c01cc07401283e801243e501203e40f543d2091021f0890033025c0c8031808701b806d00a8027 else 0x133c4d117fc4d21804654128c64e11dc4751974476197043d110844016b064a16b440e1044593164064810405912a5ca912a2ca8129d0a6317245c60b282c716ac2c918382a10a7858f0a805fb1638a8a2a00a7329880d102c059a02bc59915c404f15c056f29f4a71297c3ac0eb44da) else (if page < 3 then 0x25387fd25307fb252c7dd1ea89321ea492f24b87a824b491a0f70918245c861226488422148b21fdc8861e8c7a2220087f1e847d0214484e208081b1fb07d51e5879314e863b18f0aa02a7ca9d2a68a8e2a24a872a10a7a29d4a662a64a8313b84ef13c061213c46141990a8229904db else (if page < 4 then 0x28108752814a161eb87ad27f49fc27d88f8156855615785571580558157055f23a08e327308e52344960233895e27288d0257c99622e88bd25408b922f08a425048a024f89ac228c94026409b2222088a222c989222448f123848d21bc86c24f486d257493b21b896924f095a24c07fe else 0x9e426007a40d402c4077014c9ef27c0a5827c4a5929689d327049b826e4a3526e8a3726889a1268ca4e25d068c1a406981a346951a6c68e1a5869d1a6468f1a5c69e1a6869c25b0971289896f2890a5225c0a55258896628789632870a4c29509432518a0d2510a4925148a721cc874))) else (if page < 8 then (if page < 6 then 0xb942e00b782dc0b682d20b44210083c20e0834204080c20208041fe07f41f807d41ef1ae06b51abc5f216ec58913984b910c44020ba82150f646be1adc6b31aac66c198064f18f862c186060918105ce16bc5a0165c57c13f44dd134c4a611ec45a1110427104c3f30f142cb0adc2a2 else (if page < 7 then 0xf68649191c2b6167457a17f05fa184c4850f5c2c603300cb0a740720b0c2980a3c09b023408b021803700d002900b8ab42accab11ad06ae1ab46a61a946a316e45b816dc5b616c45a4160858015fc4e5138c4df12c04af12ac43010b842c10ac42810044000ff03fb0fd82e80b9c2e6 else 0x223088e28d088d28c8a30266491d2470993261c91b261098320848cc22d88b520708b422947d91f6088222047d61dd88cf1dac8a21da88981ffc7fa1fd47f41fcc7ef1fb87ab1e947a41e7c79e1e747951e507901ddc76e1d987641e607651d8c48c10984250fc857b0fc43db15ac64b)) else (if page < 9 then 0x1bf424b1f046ca14ec1c41df48ac11cc4e71fc8a0a101428626f440f19444c52ac82e9076467424fc4b106648f016988ee1aa0a221c9872b1c441c2006457e1ef04d410188f523c47bb007c28517d0925276497701487bd20b078621409a4255c93a2800a50247c92227e8a4b292088f else (if page < 10 then 0x1f989a926a887e225878d1f9c8951e2c78a09ec5d9176c5dc175c56e13e845b196c67106f46a019106bc0a0c2bb0a3428e1ad85a72ac04e82abc4932ab840310ccaad10c8aa81afcaa62a94aa42a8caa21ac45de16f858b12e84040868aa7008008125e858a16f49f527e049c0a28532 else 0x22ac82522bc7991ef87f021f484a1fa47cc2020a4027a08ae231c87822c07b524a4914149490f01e080e27cc3d1000c7c721247c6202c7b120c0782204c80f1ecc9bc24ac9e621dc82d20bc87b1f087b826fc9da20189e927708572160a392454948149880a20249122248243259c8e1)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x284ca2e27445cf19a45c106c497c0e181e024b090e269c2251774667197838c03d03b102e07cd05945c203c429c214c4470de08320b7c7ca1e1093502b883720f479b23d054822f80611fd84f618140bc0f280be068056d06a40591590065019c38e174438d02cc0560e2c3c81d1482e else 0x14ac3e906185c416c03960e041af025401e1e3c7db0e540f817e0a38274892a2508a010dec35215249f426681a4244416608e42ec0bb41ae06b42f126949c5140c6a725705df278895427848c21fe48c318548b722cca19235ca2b28b47e41f8c8ca1fa08012838a1228bc9c32710a36) else (if page < 14 then 0xdf89721b508451cd01e1190c7150e1406320d028401b0372151c6d803d86cf2320691203073c0e1c1711d708e20f9c47a248c4742aa428003887c003e809026cc49b0e204e9272400f005c0100050012002000d1964656097c0f2164825926c03ba1da077a1dc49db20ac8ed042804d else (if page < 15 then 0x2850aac2aa828216a058c12ec2ee0bbc21916fc6f91b4c6e81c8c6db1ba87091c1c6ed1bc06f3220ca1d1bd46f12590a4725b88041bbc6c40f40a460f3c0fb0eec2d822c45950b8460a13cc1b208f024917d851e02d036e23648aa11181b923d84ca01887c5041037125e00ee2380394 else 0x1b9042906946d0066c6dc05dc3a9165021105f86fc1488181129c294265471015385cc0d2c23a0d4c0fd256071612b03920b3423e0e3c3550e281ea26a07850d7c6cc244009317403fd10d008e1b8c107200c77e1b7468723980ef2790733277c6eb1ba475f1bb81db076021b21886ce))) else (if page < 19 then (if page < 17 then 0x20a03740d4016e05b4815227c9131efc04c273870005ac83323dc4ff12f445223c854511640fc1b685401a2853511544c416344cc11580381304193092818a11203670ecc5860e0872706d018e0e941ed0d988df0e406931d484fb1c6870b022437d155461b0e2499e10f80bf153c550 else (if page < 18 then 0x3b439a059011827b03570420235023c183021417a05a016708e018201a80210db04170d703630d6436a06003dd05d42a5187061e099c35108dc3980b5070f03542d00768841155064203c0347256415720443b00f0c3ae1cec4cd26143ec1d7416c1a10679145452d25ac3840b3c39f else 0x1f707e11f8048020f077f1e007e520f87890ef49370ee48bb1f486bb27dc85e0d284b504303a315441591bf8774037470208248ea2498670152c703174c673295caa115c815a06781960afc16909e82ce08d844a0d7437f0d2453c08c862b0d885ca185c62617003540d3c1090e6460c)) else (if page < 20 then 0x118446711a869f25e447f14bc47c1248a2706dc185075c6031b181a31d885341e98611178009e28cc1bc13b01791b8499118187251448518280851a14409af1cbc61d20ec2a80f2c41909a441b20987041820507267c72d0b5c701210c7a700104e112c828b0ae48630ef073908585e4 else (if page < 21 then 0x1c346aa08285360dd44451b7c1981ca015c067439b07c42400a1c2411cc01c002dc25e0970364266c07a093003009683a10e8878803b07cb1b9c74c19404990a6c24d122810313f86c914248361c507ce1bc883125ec9b61db06ec12a88670da48e4239c2a611b4469119046311b0466 else 0xab60b9063d11e472e08f423b1bfc1fa19c839c26703761d1854d1c147f1268099712fc2cc07582d51b2c5080f188270f1c45e001800517206410fe819214c42db142c70a12803f814304511444190197c70607ec708142852111240c208202890e783af)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xcac75008bc3fb265c29e12f064d06c8326083c21318d87251c80997265c997265c261108066703886d21ef80e31bdc997265c7890a6020b0aac62b00001c507104a618e40fc084441300d00e103ec29a02fc215055862c03f43e803c4214087c1c608cc0ab170c2aa1c280d40aa4001 else 0x265c191265c997265c572265c997265c997265c997265c997265c99717149970a54997265c997265c997265c997265c57f265c99720e4997265c997265c4d4265c6aa265c496265c9970d40997265c29f265c0de265c29d265c997265c997265c99719b099718f029c265c997265c997) else (if page < 3 then 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9970cb0997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997 else (if page < 4 then 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c66f265c997265c997265c997 else 0x265c997265c997265c997265c997265c997265c879265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997))) else (if page < 8 then (if page < 6 then 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997 else (if page < 7 then 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c99718f4997265c997265c997265c997265c997265c997265c997 else 0x265c997265c997265c997265c997265c997265c9970a20997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997)) else (if page < 9 then 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997 else (if page < 10 then 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997 else 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997 else 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997) else (if page < 14 then 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997 else (if page < 15 then 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997 else 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997))) else (if page < 19 then (if page < 17 then 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997 else (if page < 18 then 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997 else 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997)) else (if page < 20 then 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997 else (if page < 21 then 0x265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997 else 0x997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x3e810407a01dfa04101e80b6080f405a01dfa04101e80d7e810407a03b8203d01d8076080f407602d8203d01d80d7d80f4076033f204101c8067c8104072029820390148067c81040720358203901a80a7c81040720378203901b8066080e406e0298203901b80d7b80dc066027ee03901b80cecc06e035019f603701a80cf88104062011e2031014804788104062029e203101680478810406202de203101780478810406202fe203101780a7880c405e02d978446080f406202dda02d0158037d01680ac01bac05e02b005eb01d80bc057d80bc05600bec05a02b005eb01780b4057780b405600bec05e02d015f202901280279014809c0139c05e027003e701b80bc04fb80bc04e007ce02f014809ef014809c00fb80bc052027a503280a404ba80b4052025c2041010804708084032011c202100e80467804401e0079e011007802e680b402200db403a011006f402200d005c900c80440134806402200992029004801e48044012007,0xb5a0b2c0afe0ad00aa20a740a460a1809ea09bc098e09600932090408d608a8087a084c081e07f007c2079307660738070a06dc06ae06800652062405f605c805b205840556052904fb04cd04a004730445041803eb03be039103630335030802da02ad02800251022401f601c8019a016c013e011000e300b70089005c002e0000) else (0xfe07702b80dff81dc0ce037fe077033815ff81e40ee037fe07903b815ff81e40ee067fa07503280d7e81e40ea065f104081c4063e207103480c7c4102071034f881c40da031f103881b40d3c40da04d016fd03881b405bc40da065016f1036819409bf40e206d032f103681ac09bc40d2049014f903881a4053e40e2069024f10348194093e40e2069032f1034819c053c40d2067024d8429f610a4d8428361097d8425361088ff030817c09f840be057027fd030817403b840ba04d00efd030817409b840ba05b00efd03081740b7e40c205900ce102c8124033e40c2059024e102c815c033e40c205902be102c815c0934f0a0d3c25f4f094d3c22334096045006db027812c017ac0b604f025cf026812c017ac09e04d025e902c812408f3c092047003e7027812408f5c09e049023d0425f41094d042238204101c80870408203d010e0810407a039,0xa500a2209f409c60998096a093c090e08e008b108820853082407f507c70799076b073d070f06e106b306850657062905fb05cd059f05890573055d05470531051b04ed04bf049104630435040703d903ab037d034f032102f302c502af02990283026d023f021101e301b501870159012b00fd00cf00b900a3008d005e002f0000)) else (if page < 3 then (0x1d60bb05782aeec15e0ab045f582bc15a0abaf05682ac117760af05682aee41520a7044f382bc14e087e705b82bc14f6e0af053821f9c16e0a9053f382bc1520a7af054829c10f6e0af054829f9416a0ad052f282a414a025e505a82a414bca0ad05482970414209f048e0828413e099df04f826c12fbe0a104f825eec13e09d04dcf827413608bd705b827c12fae09f04b821edc13e097043eb827c132097b704f826412f3e09904b821e8412208f044e782bc13e08fcf04f824411f9a0ad04e82373415a091046d6824411a08bc90548244113920a9044821f24122089043c081c40c20418103e81c40c30207f0388186fe17dbf85e6fe161bf853efe141bf84eefe137bf84befe12dbf84a6fe111be853efa12ff606b02d80eff81ec0b603bfe07b03580eff81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef212fbc8447c81dc0b2039,0xa410a1209e309b409850956092708f808c9089a086b083c080d07de07af07800751072206f306c4069506660637060805d905aa057b054c051d04ee04bf049004610432040303d403a503760347031802e902ba02a4028e02780262024c02360220020a01f401de01c801b2019c016e0140011200e400b60088005a0044002e0000) else (if page < 4 then (0x78834419a0c9f1068833c123e20d10678327c41a20cf066f3835c18e087d7064831c10fce0cf064831f5c19e0c9063f283341920c580030417c0bc05c02c0141010608284083820b10508106020c105c8107041720a1020c041820bd020e082f4142041c105e82e4083820bf05e8107fc1820bf04fe082fc16e09fff06082fc177820bf05d827ff41820bd04efe830417a0adc105e82b413b820bd05a82b7f41820bd05de082f417609dc105e82ec15b820bd05d82d7ec1760ab04dfd82ec16609bbf05d82cc1577a0bb055826ef41760b304dfc8304172099f906082e4153820b90548267041720b5054fc83041720b7c105c82dc133820b905b82a7041720b705aff83dc17e0b7f705b829c12fee0b7059825fdc1720b704bfb82e416e0b3b905b82cc12f760b705980ceec16a0b3019db82d4166033f106082c4123e20b10548247c41820b1054f882c415a091f106082c415be20b105682a7c41620af048f883041620aff105882bc153e20b105782b7bc15e0ab053f582bc15608b,0xbeb0bbc0b8d0b5e0b2f0b000ad10aa20a730a4409ed09bd098e095e092f08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x12e01791008c7803e3401b1600b89004c3801e020f90788306020fd0788306020fd07c83c6020ff0788306020ff07c83c6020ff07e83c7fc1f60eb05dfc83d41b20b9ff07b835c16ffe0f707382dffc1ee0e706bff83e41ee0b7ff07c83dc1affa0f507282d7e41ea0e505afe83e41ea0b5fd07c83d41cb0007883b81d80e806802c3c41a20b1038c041e20b1038c041e20d1038f883a4162071f107483440e30107883a40e3e20ed05881c7c41da0d1038c041e20ed038f883b41d2071f107782c40e3e20ef06881c6020f107781c7c41de0e9038f883bc1da071f1077833c15ffe0f107782bffc1e20ef067f883bc1ce0aff1077839c19ffe0f1077839fc41de0eb057ff83c41de0ebf1076833415bfa0f107682b7f41e20ed066f883b41ca0adf1076839419bfa0f10768397f41e20ed075f883a41920a9f907883a4153f20f10748327c41d20e5054fc83c41d20e5f1074839c153f20d90648267c41a20c9048f8834419a091,0xb3d0b280b130afe0ae90ad40abf0aaa0a7a0a4a0a1a09ea09ba098a095b092c08fd08ce089f08700841081207e307b40785072e06ff06cf069f06700641061105e205b305830554052504f604c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x4f01cc03d3c05500f67027809c01ec804f012003d7409e01d007ab013c02c00f54027805001efe04801f8021f809003e0043e01200780084801cc0212005500867024009c010cc0480130021900900240042e812003a0085b024006c010ac04800b00215009001400427812001e0087f02140fdf808503e7c02140f10a055ce042813b2010a048ba04280ead810a036ac04280b2a010a0289e042807a4010a010f106082940e2041012ff81fff40fbf607bf703bf681b7a40d3ca065e1030ef817f740bbb2059d702be7813f3409b9604bc9024e3811ef407b72039b701bda80d6c40635e02fad016d580aea40534e027a1010ce80766c03732019,0x7d707b5079307640735070606d706a80679064a061b05f905d705a80579054a051b04ec04bd048e045f043d041b03f903e403c203a0037e035c033a031802f602d4028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 7 then (0xd2065012f5034819738197d816c037ec0b604bee057023f702c815ef81640afcc0b7d406a033d4066025ba03d00edd00e8037d00e8036c80e403364032009d403ba8067a019ac01e00b9600d005d600d005f80340173803c00f7007801e7004801ec00fc58e07c08ddfac0d3bfc0fc03f01f3f81f007e03c7e03e00f8078fe03f01cff00f8073f803c01cff819c07e0277e03380f804ef806701e009d9c07302767015409dfc0cc03f0133200aa048ce0640138091980c80260123f817407e01d7c02e80f003ace05d01380756c05501b6702d809c036ba05b00e806dfc0ac03f00b2b00aa02cce0560138059980ac02600b2d81580360167f02a00fc028f805401e0051500550146702a009c028ac05400b0051fc09e03f007bf013c07c00f7c02780f001e,0x92c090b08ea08d608b50894087308520831081d07fc07dc07bb079a077a0759073807250712070006e006bf069f0681066106420622061105f905e105c9059a056b053c051a04f804d604a7047804490427040503d603b403850356032702f802c902a702780249021a01f801c9019a016b013c010d00eb00bc008d005e002f0000) else (0x1ae0c704bef835c12fee0df06bec835c12fee0d906bef83641afea0bd05ade82d414b720b5052de82e416bea0b5059da82cc14b7a0b5059dc82d41677a09d046de828413bba09d04dde82741373a09b046d08274137b20b904cdc826411342099044ec826412f7209904bcc825c1136a085b504ece8216d4133320859d04ce582ac1175609b045e5823c1175608f045cd823c1175608d045cd82341178e0a7043e3825c10f4e097043e3823c10f4e08f043cb823c10f4e089043cb822410f1e089043e282169410b1a08589042c5821e2c10b0e085e6033f606b015ed03580afb819c04fdc0ce047d2067013ed03280976819408bd40da065,0x7c1079f077d075b0739071706f506d306b1068f066d064b0629060705e505c305a1057f055d053b051904f704d504b30491046f044d04380423040e03f903e403cf03ad038b036903470325030302e102bf029d027b02590237021501f301d101af019a01850170015b01460131011c010800e700c600a500840063004200210000))) else (if page < 9 then (0x1680a104f82441096980c2021008fc83c416e0b00548298111b00d0066032418c0880426082e410a07f0308106aa013c02200fafe085be05e02ec1640aa04d5602a00e2041018d7f05d00ebb81820bb05802bc11c08be907283271102a00516980380188003e41ec0e806c02e348194053d08e2e0e5035019afc07f038815c09e04101beee358cf020403d55009e02f007fa83c40ea0718003f81f20f407883981700b6054db01680ac036a701c40c205e027811805e00eff06f827ebf8330099be0cf04ffe03d41c80b403a7f837c19f6809c04c0213041680a104f8213041680a10488212aa00bc02200faa800a00378834412204c0247402c01520a60520222f008003c81d80d006102480e3101680a6000ff06082ec1700b50580282000ff06082f016e0b00548283c41920b00548298148088a301dc0900470035a82bf80700315fc0abe20e505c02d41600a90534001fa0f40760370179be0d705f02e016e0b2a701b80bc050027812800fd00b805802a4148088be050027c1340960476b02d81300970436b0278130097047da82bf82d7ec1d60abf7073829fdc1ce0c7f7074839f9418a0a5f50728297d41ca0c5eb072f38397dc1ae097,0xdd50d990d670d110cbb0c720c400c280bdf0ba30b7e0b280b060ae10abc0a720a510a1209bb09a30981094f092008af0880081c07fa07d507b307770755072606ea06ae067c0657061b05d2056e054e04ea0486043003f303c103a90353030902c00269022001d7019b015f013a011800f600d400b20090006e004c003700220000) else (if page < 10 then (0xea05d02b815608af807b83981ac0b6fe07b83981ac0b6d605b0278130097f807003641ac098e606b033818e086ea067033019608af80700364190098e606b032018e086e605b02b814e086e405a02b015006801c00c5740e405a02b0152ee07202d01580a97b03901680ac054a381c80b405602a40a1ef832818c04a02376838b05e00f38a1af82c81600320184ac24183a00d135895a0ee0375cc08e00774303974238183981c806603276b07f01fad4027013001c00c5a604e0072d415fc130018b4c09800c76b07e01f32f8330099a70cbf88c17403acbc623bf60b401a6222fddfa2e882a005174c15802cbf45d3bf45d105600b2d315fe6b840010120888f118817af0cdf36187e1c2e7ed60f803c6b106b01580a9a7419c04ecbe0c802462305b00dae982a00515f8120010afc555aa8086042001aaa022810800aba05b02d01675fc190048afe0ce02772032018bda0cc062d980ec06b6a0afe0c005600f403180040,0xb300af40ab80a7c0a400a0409c8098c0950091408d808830846080907cc078f0743071206c706950663063f062705db05b605770552052004fb04d604b104990474045c0437041f03ed03c803b0037e036603410329031102fa02e302cc02a702750250022b020601e101bc01a401720140011100ec00c700a50083006100150000) else (0x7b835c17c0a004f826bc41920a9050024411dfe0fd06082ec15409ad0058028012208c043e082d415a0a90530222f81780bb0590234117ec0de06c035c18c096ee06f034019e0ca0476502a813408e046022fa01b00d00648318111d80b005682a814808c8003fc1f40f6077037a000ff07d03b81bc0befa05f02f01760aa04d7e02f41740b40560272f81700b7059029812df40be05e02ec16409ad0058028012208e0447b02f81700b7059029bd01780b805a82c81490005f02e01600a00207402e01600a905302921804c016007001a00aec06803341940c40467603701a00cd0650312480a403200d0050025840120050018004801ba01b00c90630310111dc0de068033c18c08ee8068032418c0c40447602f01600ad0550232c01400910470230111bc0be050027c13408ece057024011e08a0437603701a00cd0650233b01b80d00668310119a00b004882381180888003e41e80e806c02e3d81dc0e8073831814d0007f83d81dc0de05f6f02f814009f04d025b7817c09f04d025811dbc0be050027c12c08ef605f02e016e0a604b7402e01600a90530223601700a004c82581110007c83d81e80e805c4001fa0fa0760370179b80bc050027413408c8003fc1f40f606f02fa000fd07d03d01d80bce0050827813809804870030014209c04c0242000f907b03d01d00d8f407603a01ca0c40527d02f81780bb05902aa000be05e02c0140040ec05e02c015a0a40467602f015a0aa0520233b01780b005682a8149f00b905b02d0150098ac03080b0042011fe077839419c0aec105f82d016609f,0x122711de1195114c110310ba107110280fdf0f960f4d0f040eba0e700e270dde0d950d4c0d030cba0c710c270bde0b940b4b0b020ab80a6e0a2509dc0993094a090108b8086f082607dd0794074a070106b7066e062505dc0593054a050104b7046d042403da0390034702fe02b4026b022201d8018f014600fd00b40078003c0000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x1f60d6065fd837c1adfe0fb06b02eec008003081780aa050cbe0fc06601c40dbac429c07f03d81dc0dc06b02f01500a004fe846b12aa05381ca06e02f01500a004f0074001fe0f9077037817c0b4059eb12d3058010007903081780a805001057e048013c01f8e0b6054029ff01f60e006e8287e01ee0c705b4b00d803b01800b405401d008eb102d01580a9980ac03e81c40dbf00c805401c40d36003e81840bc0580280082d304400a0030014808002200eb4c06102080867010006102f01700a003c010007403400ce807203601920c60446b109782000dc06102a014009e0200076b1030817c0a804f8801c4092030014808002200eb60540104072019f705b02b814e08faa812e05702000fe07103701840bc04f01d80cc06002fed616008083fc1e206102801340920208003e41d00b7059829c14009f04778834019e0c1057828013e04e00f7883a81ca0d0066832418c088be05b028013e09a04c023810d0007c83d01d00b7059829e9c06e02f014009e046005c001fe0ee05b82cc13e08eff07882dc1600af053023bb81820b705802bc11c0878003041760b705a82c0141e20c105d02d0166071020c001fe0ee06f02f816e09b9401a00700300148098011a00cd058028013e091045df010007d03a01b00b803cbc02000f207603a01a00b12c01e00c005a02a01200325806c01e00c005a02a0124b00d803c01800b405400ca701b80bc050027811801d4e03701780a004f025011a9c06e02f014009e04a0074400a0030010004401c008a401a00b0050024811808948034014009204602200229006802c014009204600458010006102f01700a0020b002000c205e02e01600a16004001840bc058028008220050018008002200e0064400a00300100044018008b002000c205c02c01400412803400e006002901300939016e0af055829c109b20be050027c12c08e,0x157515531531150214b8147913ec135f12fb127b1249121a11de11af114b111910dd10a1104a0fe40fb20f280edf0e5f0e200dbc0d800d440c900c100b9f0b2f0acc0a690a1209bb0964090e08b80861080b07b4075d070706b00659060205ab055404fd04a6044f03f803a1034a02f3029c024501ee0197014000e9009200490000) else (0xd2040017c0b505801031115501d00c10580264108037017809e5c071037010407602f016803b5883800be054027d5407f83801a209102f815009d97cb4c160070033010005e02800835896982c008003e81840a004f0106b10a701ec0ee06e02f01500a004f0075380dc06b02f014009e00e005dd01ac05e02b0036f835c14c08e044021e000f907b03a0132089cbe160070033019008002f014004110028013405e02d010004401d97c1c00cc02e815a000fd07c83d81e20e506c4001fe0f60770378177fe0ee074039c1ae0c60537f83c41dc0ec07403401820a9f107283701a00cd06503275896982c008003081780a80500268082bf0440120087028013406002f0107883041740b605981c4083980c8062e901fa0bd05aeb12aa05380dc05e02a014009e0490074001f20f407883a01c00c806082a4149ac428208003701840a8050027808001d5502fe0ce03701780a004f0180080023c80b104f007abf827803dac4aa814e03701ac0bc054028013c01dac4aa814e037019c0bc054028013c01d88813c01eb4c0b5fc07d83b41ae0bae6040d62073ec075035c1980cb05e02c015bac41ae05a02a4001fe0f6077035817dae0ce06582ae000ff07883ac1bc0d605f6f8358137ac09f04d822fec1ac09bd602deb02ec13e09bd604f8274137fa0dd06b0337f41ba0d604eef83741adf60dd06b6b82e813809b0456b827813809b0457e03801ba0d704e75035c19c0cb0456b033c19608bd60678334197be0d6065ff83f41f60d6fc07d83a81ae0bafe07d83a81ae0bafe07e03ec1d40d7,0x120411ba113a10d6109710310fbe0f4b0ecb0e670e2b0de20d980d250cc10c820c2b0be10b8b0b280ad20a5209df09890967093708b7083907b90739070a06e5066505e505c005a8056c0558054004dd04ab0461043203db03b9038a03680353032402f502c6029702750253021701db019f01630134010500e300b40078003c0000)) else (if page < 14 then (0xe8465f2aa03801980c804001c40dc05602a014009e0208003c41dc0e50668324161e20cd05a02c01400910470212000ff078834019e0be04767830417c0b404f8212bf03401680b0056828009e00fe8470303501980c9e20cf06082d01520910426b10b002000fa07903081780a80500104001c40dc04d02480e006a03001680a4011a408003fc1dc0b4050027c11d6a016a01c00c5a60b002000c205e028008001a009d6216004001f40e206102f01500920410106082d81680b30388107c41920c105a024411c0848801c4092029010004401de20ee072037819e0cd06502341090007e83d01d80e006602f0139f00f50788390168071f107282f016a0b00568233c41c80d0067827c10997c2c00fe068833c10005402800834e84441c00ce04001c40dc054010003bc41dc0e806f033c1920c60620213480ff05f82d013f88caa80ba05b00bc056027c105782b4152031f107282e01600ad054829b4810006082b814009004202000e206e03601a0063888aff88806801c00c5540880140060029010007402200ef1064830416a0b005482981116a0aa811004e02600a0030016808002200e88014006002d010004401c00b8003fc1dc0e706b030416f7c04001f40f406c03280ec06b6004001840aa05001065e05d00ea000ff07e83b81d80be05e02ee1200a00356401400686802800d33005001a4a00a0035401a007003000a0035a02b002800d6007002140d1820850347f83e41920c10428046aa04400a004d01800a40400110074281a00930a031008ff83f41e20ee06f02f816f8008503080870415e09f0488217e01d00e0068032410be20e705802bc1520858003f41f40f907603941790007f83c41dc0de06782f812208e8003fc1ec0ee060827f1115502200ec074030416a0b002800c004001100762207883941700b505800bc04e007,0x1520146c141513b2135b131212ac126d12171197110d10a9107710040f770f2e0ed80e810e110dad0d640d0e0cc50c520bd20b620b250acc0a900a3a0995097d094b08d8087507e80784072d06c9067f065a05f605d305b0058d056a054704ff04d104a1047f043603c303a1037f032902fa02be0275022c01d50164011a00730000) else (if page < 15 then (0x1fe0fb07b8390197748b53740b4f5fc13809800e00634e0330099a70190048cbc0b601b5d22d3827803d6a413c01eaaa0900086b0067013b4017c0b6058028013e0970488213c419e0b4056828012208e0427703781a00cf0648238109dc0de0678324122084de05f02dc1680a004f8238109dc0de068033c19a08e0426802d015e0ad0500244109e20d006483101600a905002441093e09104782133c12208f04267827c11e0849f04e826c12fe20ed07303373c15e08f04257827c11e084f1076839815bfe0f10778393c41de0e4057e802c015e0a00488232bc12208f042450218109c80b40560294049d40e60727202d01500a50125a62aa04400e2050016808002200eb5009e0480184043fe0bb04f010406201ed705d02ac13809bc105802140e2049d704f016803dfc0d703f016af808003e81e80e206102680f3a11c5c29c0e503d81dc0dc05e028013c01d5c06e03081780aa05001800800233c0610108047110156000ff073034019c0c105f02d01600ae050027c081a741c00ce04001c40dc054018008002200e0066b12d306902c010007f82d010808003081780a805002781000410007f83dc1dc0be05b02d01660a004ffc03dc1cc0de05f02cc14009f04d5700bba11a74aa814e07f83c41de0e003881780a800efd078830417c0b805a82c014188c2fc0f106082f816a0b005002000fe07103701780a804f01bca00f207102080c00520260047403941820b505802a41116a0aa811005a8140092030010004401dac4b5016005a81c40c205e02a01400920410106f835817c0bc05d82caaa04400a003001680a40400110076082fc1680b104fe5f0b003801a209104001780a0020,0x1349130d12f512dd129e12791254122f11fd11d811b3118e111e10bb1065101c0fb90f630f0d0e9d0e6e0e3f0e100de10db20d830d540d250cf60cc70c7e0c4f0c2d0bf10bcf0b930b200ae10a980a5c0a2009f109c2095e08d108610832081a077506db060d058f051f050a0470040d033f02db02850205016b012200af00730000) else (0x1e20e406082dc1600af0470213f01c00ce06602e815808003f81c40bc03c0166b12aa05fc10006e03081780a004f024803bc41c00d006683241800b0056828413c09104702134e95501c00ce05702000fe0710370178076033018003b7817c0bb05a028013e08e0425540a701b80bc05002780ac04e00ec44034010f1707c03980e2069024e802f81680b0057828013e0910420042aa04b80e206e01d80bc05200e80030417c0b3058028013e09104240016a0b00500102aa04b80e206e01b80c005e02d00765e06000d6d413e08003081780ba0590280104040019f905c82d6000fd07703941c00c105e02e01640b00508244109fe0e006f02dc16a0ae056828413e0900420106bf83800be04f8003381820bc05a82c015c09f04802000e206e030817809e03601800b004155019c0ae04802000e206e030817809e030010004711033812007103701840bc04f01800bc0415502200ce03701780a004f01800bc0400110077883941780ba05a82c015c0adff078830416e0b005782b4122084e00670300142091038810406d6a02c00e0048821410005e02800831196982800d0060027812207103081780a004101d80c004001eaa816103881b80bc0500278104040011d385a60b003f81e20ec07503a01ca0d006702000fc06102f0140041a74c440ce06002400e206e03081780a004f01980c00416003c81c40c205e02b81400419c09e048003fdc1e20e906b032416d7c0b605a82ac14009f047021bf81c00ce05d02b015009004001c40740300104001ac0c105f02dc1680b0055029c13e08e0458213a01700b705802bc1520a4d204401ca0dc06502b0150050018008002200e005eb10b003801ac08002f01580a1ac0a802b00a31102b00591405002500c005a02a010006802200e005f703041760b705802bc11c084aa816103701780a004f018008002200ed0058028013e091046622042e082ec16e0b404f82381090007f83c41dc0ec07403781880be05a029014009f04e0260114086038c001fe0f107202ec13fa701900b603881a008203001780a40400110077f83f41e20e406f02fb3c1820b705a027c1090007f83901a00cf05f7883901bc0cf0668238109e20ee06f033c19208e0427883b81bc0cf0668324109e20d006683101600ad050024411e084ce04800bc01f2004f017803f110240021a00b405802a413e091ec06e034019a0b00500244118084,0x1b651b021a6b19de193a1886182317b0178b173f16c2165c15eb15ae153b1516148c146a13c5132e12fc1209116210d5103b0fd80f680f050e920dc40d440c690bb50b510b220ad90a7609df093a08e4083f07d907aa078506fb0698061805cf05b70561047b04310397034e030502bb0265020f01b9013c010d00de00b900700000)))) else (if page < 19 then (if page < 17 then (0xc905a02c014009104765f0b0038019007102f01680a80410106232d306902800c004000b4041ac410007f03881840a804f010003b0416e08503f814009e02000766027012008f046f282b41520a604cf603a81780ba05802b815a0a4f107282b41520a604465e07883941820ad017809c00f0007f83b81bc0d606082efc41dc0c1057827c122084ddc08003f81b80c2050027808001dfe0f106082f815e0a004f823a000fd06082ec1700b705802835884001e20ee070033015e09f04801c40a004f0207f03c81c40dc06102f0124070037afc0fe07883801a20c805b01c40bc04f024810406c02f8003b01820be05a82c015a0aa0507003441900c105f02d815609f04882380e2041aa814e06603200dc05e028013c05f55019c07103701780a004f01800bc0400110074001820bb05b82c014009f0470213f81c00d1064030416e09f04881fc0e2041c460fe07003441900c104f81c64010007103701840bc055028013c08397cafc0f106883200fe071030817809e04902080bf1185f81fc0ee07003041600af055829c11c08403881780a804f02080df1195501fc0e005f02d815e0ab04f823811607102f01500a004f024e230bf03f81dc0e006082c015e0ab053823810808003d81b80cc05602a00df5895502fe08003701840bc050027812405f3601c00dc06400f003eb10bf03f81c00800370150076037cbc55409702e816c06e01800bc01d8881820610108046aa04b80dc03b01b80c005e00ec440ec07403801820b505802400dc05002080dc06002fc4416004001840bc0500268124068020e005a8240082021fe07003441900c104f81c4091ac4afc0f1068832018209f04201fc0e206102a013c041dc0de06082c015e0a004f8212aa05381980c803701780a004f0075540a704b80e205e028013c06002f00769d31103fc19c0c005a027c041a74c441a4078838019c0c005a027c01fa74c44160070033818008003880f40720340104001fe0fd077035815e09fd6216008003e81d80d705e02000c205e0280082000ff07e83c41dc0c105d81c6020ff07883b81bc0cf0578213f01740ac02080f6000ff078834019a0c906082bc1220848003c41dc0d006683241600ad0500244109e20ce05e02c015404e00880340170106703041600a004f81c409c020f907883601820be05c02a414c09f0420106000e807283801980ba05c02d410007f03e01c40dc05e8003f81e40e206e03081780ae0500104001fa0e5070033016bf00cc05d02000fe07d03c01b80d806102f00b7480fe07e03d01c00cc06082d41600ac054021010007e03201780a004802080f00190006803381820b605802b01500a004f82441080418003901a00c105802b01500a004f8244108041,0x1f141ecb1e4b1de51d721d0f1cd31c971c341beb1b851b2e1ad81a651a02199e18f7188817d4176316cc165915bf154e14c4145e13e1133a1252117710820ff50fab0f380ec50e860e200d6c0cec0cb00c4d0b990b360ac30a4309dd095d08c3086c07d2076e070a06ce065005c5055504e4045a03a8032b02e1024a013d00980000) else (if page < 18 then (0x2aa04b812006e02800c005e02d014808002200ed6217e0b002000fe06e0308140041ac410007f03701840a8050027808001dbb822208003701840bc050027808003a00ef7876a0beb4c14006002000fa0370180082d305002200c00400140060020008803aaa058415c06e02800c005e020008c801b80a003001780b4040011007002eaa04b80e206701800bc05a00edc05e028013c06002f007003401755025c06e01d80c005e0290074001fc0dc06102d814009e0200074001fc0dc06102b814009e02000767024010007f038818409e02f0100046aa04b80dc06701800bc05a00eaa812e03700c005e00e00680277011806002f013005801c008003c001fc0dc06102f016c0a004d01d80827407a01e00ec06402aa003001000380180082800c004000f0060020a0020008203c01c00c00414006002000780380104b80dc03001780a801d2e03700c005e02a0134b80dc030017809801d3a03d00f007602a00d5f810007f03b01b80bd7e04001fc0f406e02f4d80ec03801b809802d6a0afc11005a824010805002680c005e020aa817f037014006002f01000475884bc10007f03701840a0020fe067830416809e03080bc03de20ee06f033c1820a00488212d303c419c0c104f01fc06002f010807802000efa06082a813c07701d00cc04e01ed3a55407882d015a0a0048821005e00fee05802bc15408eff07883b819e0c10488210083ac40d406603265f088039418a0ac038814005e029010004401d4003c81c408203c01800a4041e20e506082e816a0ae056e2205602a012006e02800d006002f010003bc41b80d0066832819008cb5057f030810404388c1c00b50480086000c105f02c007a021ee068033c18209f0426b107281fc0f607702a00dfb01d00e506202d41678881e20d006482c014009104700bc04fe20ee073837819e0c9062021358858029c08003701840a004f010003a000ff06782bc108071c105782040e3a408003f41820be05b82c01400840206902000be05d02d8160040bf057f42358840418208003f81c40c205e02a01400416007003401820b0050027812208e03881780a0041010007b2f85801e20d104882000bc020,0x18d2183817c5174516b81694162e15ae153b14be145813e91383131312a3122611c0115a10eb106e10240fda0f900f390eef0ea50e5b0e110dc70d7d0d330ce90c5c0bf60b900b2d0aca0a3009c00940090408a1086f07d50771071b068e063805f905ba0570052704ce0485040503a2032202d802a9022b01d401bf012500660000) else (0x3bc16c0a8053822730138090046822ab0138090046822a6403a01b00d0067600af055029811d50098048022410d90098048022410dd40ba05602ac115dc0b0057829811dcc0b6054029c10d8009e03080877c19c0c7053d782140c2021fe07d82ac137720a70480226d483f80fdc80cc062f283301820b505802b41218880dc03001780b4054020c105c82a40f0036c4411001a00c005a0110076b109681fc0dc0610104001a00ce06082d015809f048821008355025e0e006702780dc05e01800bc04000ecf06082b813e0910427f02b810b2f07f038018009104201b806002f016804001dfe0bb05a027c12208497834019e0c104f82400dc010c460fe070034419e0c104ff2830416a0b0054829b801800b505601fc0dd0006803381820b5056029813e091047021c108041cf05a027c122084a3c3c34bac4aa80540278134096047c461a40a004b818008003700c005e02000769d08003c41ca0e006702c014009104701fc08200ed620e503f81c40c205e028013c08202f00750010004101c00c005a02000eeee2d4044416a08003701840bc050027808001d9782800ac04000e006002000e0062820ae04f02400dc050018008003d55028206e02800c005e020008f4238b95502820e5037014009e030017ff83bc1800b404f024010805001c80c0041ac4afc0cd06082d016008404001fc0dc06102a014009e020a0030010007101b80a40417e07f01cc0e206e020e222e8955025c0e806082d4160090037014006e0300178080023fc0e0067017e800c003c80f0060020ddc06102f813fe01c00d706601e00bbc00ce03f817fa11ac42fc14e07202000fe06402f01500a004fd3a5a606702000fe06102800bc0414006002000e203b0168082d304bc18008002800c00400110076b10a082000fe06e0308140041bb81ae05a,0x14e214a6146a142e13f113b51379133d130112c51289125a122b11fc11cd119e11791157110110a8106c10130fc70f490ebc0e730e510db90d700d0c0cb30c6a0c210b7c0b400b390b320b2a0b210ac80a3b0994090708a308090796072506bf063f05b504f4049d045303850356030c02da0291026201c8015500fe008b00250000))) else (if page < 20 then (0x22208003701b00d0030a482000dc06c03400c2c208003701b00d0030ed47030396002cb000656404080032c445d105a00d3fc1de0cfa7033019006e02f013c01dd08e0655409702d014a06e01800bc05a00eaa812e09401b80d004101b80bc05200fc4610007002f81700b504b01fc0ee057be05c82ac14e0a004f823810c084a701c80dc05e02a013c09a0490077703b01d60de068033c19a084fe068830413e09104201380830007f83b817c0a004f826810f7c03f81f40f206c03281840b7ac42fc07f03e81e40dc05e02a6e02f013c09a02a00d00440170007f83f01dc0e706f035f4e84bc1c00ce03f81b801d7c03f81f40e806c02080eeaa04b80dc02f01680a401ddc0e405802bc15a08e0424001fe0f907702f816e0b5d625a805a81e40c205d02ce082ec16e0b404f825c1090005f02c015a0a00420102000f905f02c01400840207283601ac0d006703341930007702c015e0a00470102000be05802a41400840204001fe0ee06f03041760b7ee07202dc1600af04f8212fc0b603f81f40f206e02f7703901600af054829411d7f03d01780b805b025006a9e07401e00e006a03201253c0f406e03601ac09402aa781d80bc05802b811802d7f03d01b80d806b02500ab401680b0056828012208ec105d82dc13e0910426b107f83dc16e06102cc0016a0b005781f80810007c83a01ca0d805af702c015e0aa04f8213fc16e09e02080c403dfe0b705a027c122084ee06082ec15e0ad0477702dc1600af04f821e700b803c00f005001af407c03d81a80b403abb01e00ee06602b00dab007802c8158090018ae01f00ba05a0260073fc1820ae04f8247118278120061010ff833c16809f0426082b81400850086b107f03800be054,0x13ce1384133a12f012cb12b612a1128c12781246122411cd114010c010400fd00f5f0efc0e990e350dd10d6b0d090cb20c590c020ba90b530afc0aa30a4d09f6099f094908f2089b084407ee0797074106ea0693063c05e5058e053804ef04a30459040f03c6037d033402eb02a2025a021001c6017c013200f600b7007b003f0000) else (if page < 21 then (0x33c1600af0500244109dacc460c105c82d40fe077b504801b8021d08c4617e0a703041600af047021010007f03701780ae0540278106bf858016a09f03081780b60410107f830416009f047021008202ec460e4070033c18209f04702125c0f606f03041680b3050027c10806e02080bc01dbc0b405982bc14009f0426230a7830010006e02080bc04000ee846b12aa039410007f03701780a804f01b803b58997c1d40e607003301740b604001fc0bc0540105802bc15a0ab053823810808003f80a0040010ee06702bc10807f027008002397828010005a82c015e0ab04000dc06002901000631115501fc0ee05802bc1520a704200800239e0af04f8212aa04402000fe070033c1820af042015009c020008803e20049014808002200cc4655407303801820af04281fc023ac4aa808504001fc0c204f008e230a0030010007b03b80c004188c1800b5c4455407f03981600af008802b1101840420118003f81b80bc05702780dc01c007c440af018804758844410007f0370184041ac429e08003f81b80c2020e6067031c12e086aa80fe064022c10006102f015009e030013008002200eea07283341920c604477039019e0cd05d02bc11c084ee072034019e0b00578213b503940e406a03365e057829c072035cbc0af0538104072019cbc06101080473816a0b302700ceaa044009a049018008002200ec465a605802800fe07b03b81840ba04d0206783301920b405802b41420910440212000c105a02cc16009f04702100810007f83b81cc0b4059827c11dd00cd06483041680a904882137817c09f048823811a089c105d82dc16a09f04782137c1820bb055027c13a08e8003fc1c80de05f02d01670007f83901bc0c105bc001fe0e4059827c10bc80de068033c11c0848003fc1c809f01d00dbb815e0a9052828012340060020006a0208003fc1c80b704fc001fe0e405d827e000f406e03601a00bc05c02d812806001abf82000dc06c03400c29e08003701b00d00309682000dc06c03400c25208003701b00d0030be82000dc06c03400c28208003701b00d0030,0x17da179117381709162e15bb155814f2144d13f7138412ea124311ac114910a210150fe60f320ee80e750e0f0da90d840d1e0cec0c7c0c4a0bf10b980b5c0aa80a5f09fc09a60967092808dc08aa086e0808077b06fe068d062905c60570051a04c4046d042303d90390034602fd02c00283024601bc0172012800de0094004a0000) else (0x1978c445a62aa05002200fe060027c12008404001840a003001069c060018403d9782800c004f82440c38881800b404f80c7fc16e0b305802bc13e084afc14107f033812008003080c0040011afc14e08802400bc04f0180080023800b4057827c122084aa80fe01d80c005e02d0086fd6216006b02000c205c01065e06002d6d4058016a09f04001f40c205e0208083901760af055829c109dc0c105a02cc1600af0470210083a00c105782ac14e0a004882139816c0b0055829c14009904882381170007e83941b80b58003f41f20dc06c02f016b00076037d620e0067030416c0b405802bc15609e048823811a08402080a404c02000f6883381820b405802bc13c08d04200a404200fd006082d01600af050027812208e04200f0070035018007ad015209104682241090005a02c015e0a00468224108040c005a8087401680ad050024411d978180021a003001000350186b131182c015e09f04702000fe06102f01740b6054027808002200a00350018008002c815004001c008802800d97829c0c805a02c014009f04882100dc05e027f6a03901a80cc064c8050024410807902000a2aa05fc0bc04f01800bc01d88c16a040b4e0b4048821008001eb404f8244108040cd06202d01600ad050024410988c080035afe0a801a00a2000d005a02b41520a00488210081ac4cbe55407f03801980c803f81e40a804f02480c405ffe0b00548280108040aa808003601a00bc04f01800bc01d4009103c81a7e01d00c905b02c01520a00488213701ac06002f0168043a01920c105b82a41400910425802bc1520a004702100817c0b505802800812e037019c09e04b02380c005fac42fe0cc03701780b805a027813409400ced60cf06082d40fe06e0084001fa0bc03d81840ba05602a00d0031fa0f906082d410007f03701840bc020b504f0184082021,0x152d145f142d13e113a2134c12cc1259121011b711b01157113210b210690ff90f960f190edc0e850e640d6f0cd80c1a0bd10b600b3e0af50ad00a9309ab092d0893085407fe07a50780073406f806950670063e05cd051904d0045d042e03be0376031302bd0281021d0190013700b9003c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1401 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<2742 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank) i else 0x400000000000000400000000000000000000000000000040000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000100004000000000000001000000008001001100000002000100000001000100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<2743 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<2743 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<2743 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<2743 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<2743 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<2743 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<2743 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<2743 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<2743 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<2743 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<2743 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<2743 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<2743 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<2743 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<2743 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<2743 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<2743 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<2743 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<2743 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<2743 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<2743 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 57, refAt (1344+i.val)<2743 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1401) : refAt i<2743 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<2743, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1401) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<2743, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1401
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x770052c1c5c014b0a6d0052c244c014b00c704484022e14a6008b84fa8022e0722008b81a28022e08b6008b81a38022e13f2008b84fb8022e011600a5826880296129200a584cc8123a011709390045c24dc0117093b0045c2b7c011709350045c120401170a530045c2b8c011707170045c011c0117093d0045c127c011709f50045c27dc011700570045c12f4011704b50045c1df4011703450045c04cc011702bd0045c022c014b01910052c0654014b01990052c22f4014b09030052c029404cf09310133c235404cf08d70133c1dec04cf04570133c12e404cf04950133c01a409050199849c8066615be0199824080666008e0199813e80666096a019983be80666055e019982ec806661142019983bd80666092a019982598066609720199822b80666129609cc8045c24dc011709390045c2b7c01170a530045c24f4011702af0045c2434011704810045c2b8c011707170045c011c0117049f0045c1d640117047f0045c27d4011709f70045c015c011704bd0045c12d40117077d0045c12fc011703450045c1bec0117087f0045c12740117008b00ccc17640333077b00ccc22840333049500ccc212c0333045700ccc2af40333078300ccc2744033304b300ccc27340971005782428015e00ae0199826080666033a049a8045c24e40117093b0045c2b7c011704bf0045c1204011701330045c0abc011709030045c199c011701290045c231c01170a5504624022612720089856f80226126e008984fa8022607220089857780226068a0089822d80226068e008984fc802260902008980998022613ee00898157802260f4200898391802260c7a008983f1802260112008b84c08022e09a2008b804580666052a019984a08066603360199855f806660332026781f38099e0482026783ac8099e03220267813380f96104603e5838b80f96063603e5820180f96080a03e5836b80f96027a0a68818dc24dc0637074704e54099e126e026780c88099e14be026780fe8099e0f9e06d48120c24e40483093b0120c2b7c048301330120c0d1404830a490120c291c048306c30120c1254048307a10120c1e14048300530120c2b940483049f0120c297c048307170120c23c4048308bf047e4022e1272008b856f8022e1276008b849b8022e126a008b84fa8022e0722008b81a28022e08b6008b81a38022e13f2008b80448022e09a2008b83618022e092a008b83d08022e0902008b80998022e055e008b85758022e011602418524809061206024185098090613de024183bd80906014a024183c28090611e60241821e80906104a0241852f81c5a014b09390052c24ec014b04810052c04cc014b093d0052c2b8c014b0909038b4022e126e008b849a8022e1272008b849d8022e15d6008b83918022e055e008b81a28022e0112008b84c08022e0d86008b824a8022e0f42008b82408022e0266008b85278022e0fe2008b83c28022e1572008b849e8022e15c6008b804580296014a0241824f80906104a0241841481c5a011307a10044c27dc011309f50044c022404830a4f0120c2afc048307f10120c1e14048304850120c015c048309490120c266406350089849c80226126e00898226802260fc6008983d080226068a0089822d80226068e008981a4802260902008980998022613ee008981578022604ce008984c2802260eaa008984f6802260f1e0089824e8022601120241812080f96048e03e5812680f960daa03e583af80f960ca208968044c2b7c011309370044c24e4011304810044c1e8401130a5f0044c1c5c011300470044c27dc011303e70044c0fa4011303e50044c0fac011309f50044c06640113019b0044c0f24011306c30044c1254011303910044c1354011304010044c14b4011307ab0044c256c0113002d0044c00c40113002f0044c0c6c011304910044c10ec011303970044c008c011306db0044c100c0113045f0044c13b4011300cd0044c1094011304670044c246c0113005f0044c000c0113008902d641b6e127206db849b81b6e127606db856f81b6e090206db83d081b6e14be06db838b81b6e008e06db83aa81b6e0d8606db824a81b6e0daa06db83c881b6e047e06db812481b6e03fa06db836d81f060f0a07c1840c81f06124608d48296c24dc0a5b09390296c297c0a5b07cf0296c14240a5b023f036a4100615be0401849c81006126e040181e4810060f420401852f810060e2e040183aa81006051a040184ad810060f56040183e7810060daa040183c881006047e040180fe810060a1a040181da825f204cf09370133c24e404cf07a10133c120404cf08270133c0a5404cf08230133c1c5c04cf074d0133c08b404cf02670200c0a4c0803004b0200c013c0803099d0200c25bc080307ab0200c119c080301790200c05a40e810267849d8099e15be0267849c8099e126e026784138099e052a026784118099e0e2e026781168099e0f42026783a68099e13ea026784fb8099e0332026780cd8099e0792026781a28099e0e46026781578099e093e0267833c8099e09760267825a8099e0efa026781c88099e08b6026781a38099e13f2026782408099e0266026783e08099e0316026784ce8099e04ce040182638100615b2040180638100611aa0401855d8235a04cf09370133c08b404cf08870133c113404cf02670200c2084080305310200c10040a5b0733029642aee00ee0abb803f82aee06360abb803081b0210470adf0411c24ec104709390411c0d14104707230411c0abc1047049f0411c19e4104706c30411c1254104704810411c04cc104700470411c115c104706490411c174c104708d50411c235c104708290411c032c104507e383d081f8e068a07e3855d81f8e15b607e383f182bb6130a082683f1c24e40fc70adf03f1c24ec0fc707e30576c2b6c15db09ef0576c1dec15db0aeb0576c2aec15db06c30576c125415db07a10576c27d415db03910576c116c15db03470576c27e415db04810576c04cc15db04d10576c292415db09030576c2bb415e1) (ReplayFast.packedGroup 4 0x14b09350052c24dc014b09390052c24ec014b04810052c294c014b09f50052c27dc014b00570052c12f4014b04b50052c1df4014b008b0052c0664014b03910052c0d14014b045b0052c0d1c014b09f90052c04cc014b02af0052c1134014b09850052c1b34014b049f0052c099c014b07170052c08b4014b00a50058c06740163049b0058c09a4016304a30058c018c016303e70058c031c016303e50058c1acc016305ed0058c19e4016307bf0058c1634016305910058c178c016300b101f4c02d4085103e7849c80f9e090203e7846880f9e11ae03e7801f80f9e052603e7802980f9e05ba03e780bb8267207cb0adf01f2c24ec07cb00c701f2c1acc0c910269849b809a604d205f08052c294c014b09f70052c123c014b00a505744099e0902026785298099e13ea026784fb8099e00ae0267825e8099e096a026783be8099e0332026783c4806520333001700ccc2284092d0195849c8065612760195856f80656126a0195824080656008e019580998065614da0195844880656018a01958063824c2014b09350052c24e4014b09370052c24ec014b0adf0052c1304014b09f70052c294c014b048f0052c1b34014b044d0052c27d4014b03910052c116c014b03470052c27e4014b04810052c04cc014b02930052c092c014b02390052c287c014b05310052c17c4014b06930052c16bc014b05b90052c100c014b04a30052c1c64014b04c70052c09ec014b074d0052c0a1c014b))
def a0 : List (Nat × Nat) := [(43,0x31182cc06a033), (68,0x31103000c201e), (69,0x1a74c460c004f8244108061), (82,0x1a74c460ff060027c108061), (202,0x358988c18006102780bc04000e), (204,0x5a80480184082021), (288,0x69d311027c12007f0308178082020), (307,0x358988c19c0c0048018409e02f), (308,0x3fc1f20ee06f02f81680b3), (397,0x1c80b005782b411c084), (498,0x1ac4282080030813c04000e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c3003ac294c00eb09f5003ac27dc00eb0057003ac12f400eb04b5003ac1dc400eb04bf003ac0d1400eb0391003ac135400eb0481003ac04cc00eb02af003ac08dc00eb01fd003ac080c00eb0201003ac0bec00eb049d003ac131400eb06ff003ac19e400eb008d003ac195c00eb00cb003ac215c00eb082b003ac16ec00eb0717003ac09ec00eb0491003ac05e41161003f849c800fe126e003f8529800fe13ea003f84fb800fe00ae003f825e800fe096a003f83be800fe0722003f81a2800fe08b6003f81a3800fe13f2003f8240800fe0266003f801f801d60d220075803a801fe00fe008b80368022e0526008b80768022e009e008b834b8022e058a008b81668022e04060782803fc2b7c00ff093b003fc24d400ff0939003fc24dc00ff0473003fc125400ff039b003fc0e6400ff02d1003fc0abc00ff00c7003fc240c00ff07c9003fc134400ff02ad003fc174400ff06cd003fc0b3c00ff0677003fc27b400ff0141003fc14dc00ff024b0343401d615be0075849d801d612720075849b801d608e60075824a801d60d22007581cf801d6072a007581c9801d60786007581ce801d6078e00758529801d613ea007581c8801d608b6007581a3801d613f200758240801d60266007584fb801d6055e00758160801d60a2e00758029801d600da00758063801d6124600758481801d60d3e0075838b801d609a200758159801d6110e00758116801d6089a00758134801d605a60075806a801d6059a00758346801d6047e0075812481e7200db09390036c24dc00db03990036c0f0c00db039d0036c0f1c00db0a530036c27d400db09f70036c015c00db04bd0036c12d400db077d0036c120400db08d70036c235400db02990036c01d400db04cf0036c018400db00690036c01b400ff02c9003fc0b1400ff02d3003fc067400ff020f003fc130400ff041d003fc241c00ff018d0163401d612720075849b801d60536007581cd801d6073a007584fb801d609020075803a801fe00fe008b803d8022e0596008b816a8022e058e008b810e8022e0a1a008b82858022e0496008b811c8022e030a008b80df8022e0d5e094c801fc24ec007f0939001fc2b7c007f0935001fc294c007f09f5001fc27dc007f0057001fc12f4007f04b5001fc1df4007f0391001fc0d14007f045b001fc0d1c007f09f9001fc1204007f0133001fc0abc007f008b001fc0664007f00a5001fc1344007f08bd001fc240c007f003f0058c127c01630a5f0058c1c5c016300470058c235c016309310058c23540163006f0058c109c016309810058c0f9c016300590214401be092a006f821e8125a00b30939002cc24ec00b30adf002cc04cc00b30061002cc0d8c00b3049b002cc163400b3019d002cc04a400b304c1002cc01bc1189003f849d800fe1272003f856f800fe126e003f8240800fe14a6003f84fa800fe13ee003f802b800fe097a003f825a800fe0efa003f80cc800fe0266003f81c8800fe08b6003f81a3800fe13f2003f8268800fe1206003f8523800fe097e003f8157800fe054a003f8133800fe017e003f838b800fe109a003f83a6800fe10f2003f82f6800fe007e0059814c801660162005982f180166026e005980c2801660636005980c3801660852005981f380166016a0059846a801660b220059802980166009e005980948016605b600598463801660416005980af8016600b203e983d98126a07cf093901f3c24ec07cf0adf01f3c04cc07cf036901f3c01d407cf059101f3c130407cf012901f3c067407cf08c701f3c016409350187849b8061e030a0187814c8061e00c2018780348061e00da0187824d8061e1542018782518061e041e018780af81eca026f0939009bc12c4026f077b009bc294c026f09f5009bc27dc026f0057009bc12f4026f04b5009bc1df4026f0481009bc12cc026f004b009bc241c026f08d5009bc1304026f0483009bc0674026f0061024d402c6127600b1856f802c6127200b1849b802c60bda00b18258802c60ef600b18268802c6017e00b18240802c614a600b184fa802c613ee00b1802b802c6097a00b1825a802c60efa00b180cc802c6026600b18153802c6101600b18251802c601620137846a804de026e018780c28061e030e03e7824180f9e00d204b8809bc24e4026f0adf009bc24ec026f0481009bc294c026f09f5009bc27dc026f0057009bc12f4026f04b5009bc1df4026f0199009bc04cc026f05ed009bc02c4026f08d5009bc0a6c026f0299009bc02fc026f084d009bc0f9c026f000f009bc0044026f06a7009bc0fa4026f031b009bc04dc080301770200c1304080300750200c01bc08030ab50200c23140803012902c640fa6096203e983bd80fa6096a03e983be80fa613ea03e9824080fa6096603e9824180fa600e603e98030825e207cf0a5301f3c27d407cf09f701f3c015c07cf04bd01f3c12d407cf077d01f3c120407cf03e701f4c0b7407d3048301f4c01cc07d3006101f4c130407d3019d024d40f9e126e03e7814d80f9e053203e7818d80f9e026e03e780bb80f9e02f203e7824780f9e098203e783a080f9e00ea03e780b780f9e085203e7836380f9e00d202da809bc24dc026f0939009bc0864026f0209009bc100c026f08b1009bc25dc026f0509009bc08d4026f0409009bc16f4026f04fb0291402c6126e00b1849c802c6053200b18149802c600a600b18025802c6009e00b1816e802c605b600b1818d802c6041e00b18201802c602be00b18363802c60f6600b1820e802c614ce00b1824d802c609f600b18458802c600c200b1811a802c60cd204ca801fc24dc007f0adf001fc24e4007f093b001fc27d4007f0391001fc1354007f0481001fc2344007f08d7001fc0a6c007f003f0058c0a4c016300530058c013c016302dd0058c0c6c0163076d0058c0b6c016302190058c057c016305090058c143401630a670058c05e40163086f0058c21cc016307410058c1244016304430058c04dc016305bb0058c04fc0163049d0058c02340dfd) (ReplayFast.packedGroup 4 0x75003fc064400ff0643003fc125400ff02fd003fc0b0c00ff0345003fc031400ff00c9003fc032c00ff007f0052c0ab4014b05d10052c127c014b07570052c1d7c014b008b0052c2864014b05710052c151c014b07170052c100c014b04050052c0864014b029d0052c011c014b09310052c235c014b08d50052c0a64014b029b0052c18cc014b04a10052c13bc014b060d0052c0dc4014b03b10052c1244014b06c70052c0d64014b02f30052c2334014b00d90052c00a40b25007f849a801fe1276007f849c801fe126e007f8577801fe0112007f801f801fe14a6007f84fa801fe13ee007f802b801fe097a007f825a801fe0ee2007f8240801fe0266007f84b5801fe10f6007f817a801fe00ea007f80c8801fe05fa007f8321801fe0586007f81a2801fe055e007f803f80296093e00a583ab80296011600a5838b80296008e00a5846b802960f8e00a5817b80296033a00a5824d80296123600a5847a8029600c600a5817980296060600a5818080296043a00a5813680296041e024e8045c25bc011708b10045c05dc011701790045c123c0117016f03a0401fe126e007f856f801fe1276007f849c801fe0322007f824a801fe13ee007f8240801fe054a007f8326801fe04f6007f822b801fe0dea007f838b801fe0f96007f8458801fe052e007f80bb8123a00eb0937003ac24e400eb0adf003ac24ec00eb0191003ac2bbc00eb0089003ac00fc00eb0643003ac125400eb02fd003ac25ac00eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4bf003fc127400ff0aef003fc00fc00ff0a53003fc27d400ff09f7003fc015c00ff04bd003fc12d400ff0771003fc120400ff0133003fc25ac00ff087b003fc0bd400ff) (ReplayFast.packedGroup 0 0xff0935003fc24dc00ff0adf003fc24e400ff093b003fc022400ff))))
def a1 : List (Nat × Nat) := [(31,0x69d311830013e061), (44,0x188c16607f030817808203d01c80cc040019), (54,0x188c2800c00428200060020), (55,0x2bf024005e00f), (58,0x1a20c005682440c201e), (63,0xb085001dc0c806002440c201e), (69,0x7702d01660b005782b411c084), (155,0x31195fc2800c00560200072020), (499,0x188c16607f030817808203d01c80cc04001d)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa583ab80296088a00a583b2802960ebe00a5850c80296093a00a5805880296098a00a582e380296014a00b9817a802e6152600b98072802e608be00b9806682802014b09370052c24ec014b07570052c07f4014b01910052c1d9c014b02190052c02940173024f005cc0f8401730209005cc1334017304a3005cc02e4030f00ad02c340616126e0185849d8061615be0185832180616092a01858116806160456018583a4806160e2e0185849080bea028b093900a2c2b7c028b093b00a2c24dc028b09f500a2c0e44028b0aef00a2c0d14028b045b00a2c0d1c028b09f900a2c0224028b003f00a2c25ac028b048100a2c04cc028b007500a2c240c028b04d100a2c031c028b02fd00a2c0b0c028b0a5300a2c27dc028b005700a2c12f4028b04b500a2c1dc4028b04bf00a2c0abc028b018b00a2c02d4028b02fb00a2c19e4028b067300a2c17bc028b067500a2c02c4028b088100a2c0c0c028b030100a2c086c028b026d00a2c0834049d00b5849c802d6126e00b58222802d61036088e803ac24e400eb093b003ac2b7c00eb0935003ac24dc00eb0aef003ac022400eb003f003ac0bf400eb0643003ac25ac00eb02c3003ac294c00eb09f5003ac27dc00eb0057003ac12f400eb04b5003ac1dc400eb0345003ac120400eb0133003ac0abc00eb087b003ac0bd400eb0075005ac0b64016b0053005ac235c016b00b500a2c2604028b05d100a2c247c028b049f00a2c0514030b090500c2c24c4030b071700c2c1d3c030b0185004540516126e0145813d8051600de0145838b80516030a008a805ac24d4016b0939005ac2b7c016b093b005ac24dc016b0aef005ac0224016b003f005ac25ac016b0481005ac04cc016b0075005ac0b64016b0053005ac2354016b08d7005ac294c016b09f5005ac27dc016b0057005ac12f4016b04b5005ac1dc4016b087b005ac0bd4016b0643005ac1254016b02c3005ac01fc016b00c1005ac04a4016b07c5005ac23cc016b049f005ac09ec016b006f005ac02d4028b071700a2c06140115007f849d801fe0b22007f82c6801fe06d2007f81b18119200eb0939003ac24d400eb093b003ac24dc00eb0aef003ac022400eb003f003ac294c00eb09f5003ac27dc00eb0057003ac12f400eb04b5003ac1dc400eb0481003ac04cc00eb096b003ac21ec00eb02f5003ac0bf400eb02c3003ac12fc00eb0345003ac0abc00eb0191003ac01d400ff007f00a2c0654028b018700a2c1644028b058d00a2c17bc028b067500a2c0aac028b02a900a2c0c04028b021f00a2c04f4028b078100a2c14ec028b020d00a2c1fe4028b03bb00a2c05140353074100d4c0eac0ad9019581a280656055e01958156806561302019582e880656093e019584f681d8a030f0adf00c3c24d4030f093900c3c24ec030f093700c3c04a4030f00c500c3c01fc030f0aef00c3c0224030f003f00c3c294c030f09f500c3c27dc030f005700c3c12f4030f04b500c3c1dc4030f048100c3c04cc030f096b00c3c21ec030f02f500c3c01d4030f019100c3c190c030f049500c3c0b0c030f034500c3c0abc030f018700cac0634032b071700cac011c032b093100cac0504032b08d700cac1f1c032b027b00cac22cc032b049f00cac0bdc032b07f900cac28b4032b019d00cac04e4032b03d300cac17340991018d849b806360322018d83a18022a030f093500c3c24dc030f093900c3c2b7c030f0aef00c3c0224030f003f00c3c294c030f09f500c3c27dc030f005700c3c12f4030f04b500c3c1dc4030f048100c3c04cc030f096b00c3c21ec030f02f500c3c01d4030f019100c3c190c030f049500c3c0bf4030f02c300c3c0d14030f02af00c3c02d4030f02fb00c3c0504030f071700c3c1d0c030f075d00c3c0c6c030f022d00c3c1f2c030f030500c3c231c030f089904624050608ae0194805ac24dc016b0adf005ac24e4016b0481005ac27b4016b022f005ac0c14016b0717005ac231c016b08c5005ac011c14a9007f849a801fe126e007f849c801fe15be007f8577801fe0112007f801f801fe14a6007f84fa801fe13ee007f802b801fe097a007f825a801fe0ee2007f8240801fe0266007f84b5801fe10f6007f817a801fe05fa007f825f801fe068a007f8157801fe00fe00b5805a8050613da0141811780506060a014184c0805060e2e0141805880506008e0141809480506118e0141852a82312016b093b005ac24e4016b0937005ac2b7c016b0089005ac12fc016b049d005ac01d4016b0191005ac2bbc016b003f005ac190c016b0495005ac0bf4016b096b005ac0b0c016b0a53005ac27d4016b09f7005ac015c016b04bd005ac12d4016b0771005ac0d14016b0481005ac04cc016b02af005ac0bec016b0679005ac02c4016b00cb005ac04a4016b064d005ac09ec016b0457005ac1bd4016b0717005ac1f2c016b031b005ac08b4016b0305005ac231c016b08990462402c6127600b1849c802c6093a00b18099802c6055e00b182c8802c60b1a00b1843e802c6016a00b180578119200ff0935003fc24ec00ff0939003fc022400ff04bf003fc127400ff0aef003fc00fc00ff0a53003fc27d400ff09f7003fc015c00ff04bd003fc12d400ff0771003fc120400ff0133003fc25ac00ff087b003fc0bd400ff0075003fc0bf400ff02c3003fc0d1400ff02af003fc01fc016300b100a0c0bec0283067900a0c16440283058d00a0c21f4028300b500a0c02bc08c900b1849b802c6127600b1849c802c6093a00b180c8802c613ea00b181c8802c608b600b181a3802c613f200b18240802c6026600b184fb802c6055e00b183ab802c6011600b1838b802c6008e00b1846b802c611aa00b1814d802c6014a00b182c8802c60b1a00b1843e802c6016a00b181b181192014b093b0052c24dc014b02af0052c0ab4014b09810052c1d7c014b0a190052c15c4014b05470052c1314014b04050052c0864014b06330052c171c014b05ff0052c093c014b06f90052c15a4014b02090052c06a40bcd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9f50052c0e44014b0aef0052c0d14014b045b0052c0d1c014b09f90052c0224014b003f0052c25ac014b04810052c04cc014b00750052c240c014b04d10052c0b0c014b03490052c1354014b01850052c0294016300b50058c0514016302fb0058c1ef407c900a5849d80296126e00a5856f80296127200a584fa80296072200a5826a8029615de00a581a28029608b600a581a380296069200a5804480296007e00a5803a8029613f200a584b580296090200a5809980296120600a5826880296030a00a58063802960c8600a5824a8029605fa00a581618029614a600a584fb8029600ae00a5825e80296096a00a583b880296097e00a5838b80296124a00a5849180296028200a5824f8029603fa) (ReplayFast.packedGroup 2 0xfe1272003f856f800fe1276003f8240800fe13ea003f84fb800fe0266003f81c8800fe15de003f81a2800fe08b6003f81a3800fe13f2003f8044800fe14a6003f801f801d612d60075803a80296120600a5826880296014a00b184cd802c60e6a048e8052c24e4014b093b0052c2b7c014b))))
def a2 : List (Nat × Nat) := [(31,0x3000c201e), (63,0x2d3058010006102f00f4072020), (90,0xff077033c15e084), (198,0x3b81680b305782b4122084)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa93005cc00dc017302f5005cc0bdc0173021f005cc04f4017301c702a140286127200a1856f80286126e00a1822d80286068e00a181a480286115a00a1822f8028601a600a183a480286141200a1815a8196a013b0937004ec24e4013b0adf004ec028c013b08cf004ec18f4013b04bf004ec130c013b0345004ec116c013b0347004ec0bfc013b04d5004ec190c013b0495004ec1164013b02c3004ec0acc013b020b004ec2824013b0489004ec0e34013b0aa5004ec0bd4013b00e1004ec23840de5008f849b8023e04220a268012c2b7c004b093b0012c190c004b04950012c115c004b063d0012c12fc004b04c30012c0d14004b02fd0012c0094011f059b0047c24cc0b3d0025849b8009612720025856f8009605460025832180096092a0025822b8009604fa002580528009604d60025822c80096014600258467800961196002580128023e0112008f806d8023e1526008f801b8023e0072008f854c8023e05ea008f817b8023e0876008f854b8023e03ae008f80e38023e0046008f84ac807b2011309370044c0a8c0113063d0044c12fc011304c30044c0d140113045b0044c0d1c011303490044c0bfc011304d50044c1164011302c30044c22b40113045f0044c01e40113095f0044c0be40113020303ad40096126e0025856f80096127200258052800960146002584658009604d60025832180096092a0025831e80096097e0025822c80096004a008981c38022611da0089824d8022614120089817a80226085e008980e8817da00f30939003cc2b7c00f300d3003cc037c14110003849b8000e15be0003849d8000e12720003801f8000e014a000381358000e05fe0003831e8000e097e000382618000e068a0003822d8000e068e000384fc8000e0c860003824a8000e08b20003817e8000e0586000381578000e110e000381168000e016a000380c48000e05f60003833c8000e01120003803c8000e0e860003821f8000e12de000384588000e0dc20003837d8000e15a60003824e8000e098a000383288000e047e000381228000e0006008f850a8023e02ce008f80b58023e02d2008f83a08023e0926008f82358023e0302008f80bc8023e076a008f85688023e0982008f839e8023e05ea008f82a08023e0886008f80398023e0562008f82898023e01ca008f80ba8023e08aa008f80f68023e03a6008f82638023e016e008f82d48023e022e008f85018023e083e008f80668023e012a08ac8001c24dc00070adf0001c24e40007003f0001c0b0c000700790001c10fc0007022d0001c0624000707430001c25bc000708b10001c2b4c000702450001c18f4000704bf0001c1bec000704c50001c1b840007049d0001c0a24000700890001c2b54000704c30001c0d14000702fd0001c0abc000700b50001c0bec000706790001c11640007026b0001c12bc000704d90001c221c000700a50001c116c000703470001c0bfc000704d50001c190c000704950001c0bcc000700d90001c136c000704ad0001c12ac0007009d0001c126c000705eb0001c017c000700a10001c16b4000705850001c09d4000700030047c1504011f043b0047c2b24011f0ac70047c0ed4011f00970047c2274011f05d90047c135c011f09eb0047c1dc4011f04a50047c2824011f04b50047c129c011f00df0047c0394011f00db0047c17dc011f04bd0047c12a4011f02f50047c1bcc011f036b0047c05ec011f01d10047c023c017304dd005cc13cc017304e1005cc23dc09bd00a1849b8028615be00a1849d80286127200a1831e80286097e00a18161802860e8600a1837080286093a00a1806c80286087e00a180c4802860df600a182628028615a600a1817d80286098600a181a2802860c8600a1824a8028608b200a1817e80286018600a18050802e6140a00b98440802e60c9a00b98072802e6158e00b9817a802e60a8200b980bc802e6074a0740804ec24dc013b0939004ec2b7c013b093b004ec0364013b0189004ec08b4013b02c3004ec1d0c013b08b1004ec0a34013b00b5004ec0bec013b00a5004ec190c013b0495004ec1164013b063d004ec1e9c013b05b5004ec1f34013b04c1004ec124c013b02f5004ec01cc013b0003004ec0244013b00e5004ec27f4013b0a07004ec2824013b05a1004ec1654013b009d020f401e6126e0079856f801e612720079849d801e601120079831e801e6097e00798261801e6068a0079817e801e6055e00798161801e6045a0079805a801e605f60079833c801e6007e007980c4801e6014a00798321801e6092a0079822c801e60ede0079816c801e60e6e007983de801e60f8a007981f2801e60da2007982cc801e60b160079813a801e60dce007983b8801e6096a0079825e801e600f200b98469802e600ba00b98033802e6093600b98180802e60172014180328126201730937005cc059c08f50079849c801e6126e00798135801e600e20079803c802e605ee00b9840e80c0a011309370044c2b7c0113093b0044c18f4011304bf0044c130c011303450044c0bf4011302af0044c0b0c0113022d0044c02d4011302fb0044c19e40113003f0044c02940113026b0044c190c011304950044c11640113076f0044c2a8c011304bd0044c12d4011307710044c02c4011302d90044c1cdc011307bd0044c1e94011100b1849b802c6031200b183a1802c6087e09bc8052c24dc014b09390052c190c014b063d0052c0b0c014b00750052c27cc014b0aab0052c0294016307170058c08b4016300b1005cc0bcc01730051005cc10cc01730497005cc063405e900b1849c802c6014a00b1838b802c60c7a00b1803a802c6155600b18149802c6058600b18364802c6153600b1817a802c6087e00b1802680b62014b09390052c18f4014b00750052c2aac014b02930052c190c014b02c30052c0114014b00490052c0bcc014b04970052c10fc15350089849d80226126a00898157802260cf2071c803ac24e400eb004b003ac013c00eb0047003ac0bd400eb02f3003ac1b240e2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x207039e402e6126e00b984f6802e6088a00b983c6802e603f200b9810d802e6042e00b983a8802e613a600b9856e802e60c1600b98155802e60dba08a28050c24ec01430adf0050c027c014300a30050c1664014308df02c54009e126e0027849d8009e15be0027849c8009e014a0027831e8009e097e002782618009e068a0027817f8009e09aa002783218009e092a0027822c8009e05fa002781618009e0de20027821f8009e05f60027833c8009e08ae002780128009e098a002781008009e011e0027824e8009e0c9a002780518009e119e002784658009e013a0027805c8009e0142002780138030e11da00c382498030e05ea00c3809e815e201730adf005cc24dc0173028d005cc09f40173) (ReplayFast.packedGroup 2 0xc3849c8030e126e00c3856f8030e088a00c381358030e097e00c381058030e048a00c381088030e0f2600c3850e8030e093a00c380eb8030e093600c385188030e098200c38020820e201730937005cc27b401730445005cc07e4017300b90061c093c018709df0061c082c0187))))
def a3 : List (Nat × Nat) := [(1,0x1fe0b405782780c201e), (18,0x7f83041600a9050027812205e027813405e01e), (19,0x1fe0e006082d01600a904f024405e01e), (58,0xc104f010406201e), (60,0x29e0800328134092030), (68,0x53c1600a9050027812206a033013406001e), (71,0x3341920c105a02a4122084), (78,0x29e0e906683201680b0054828013c09101800bc03c00e), (80,0x155029e030017808002200e), (82,0xff060827806201e), (88,0x8003b81820b40578244108040), (92,0x35885802000ff06783341600a904202000c2020), (97,0x6232aa03fc1d20cf06082a409a030017808002200e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x679006dc254401b70adf006dc24e401b7093b006dc24dc01b7063d006dc12fc01b704c3006dc0d1401b702fd006dc0abc01b7003f006dc0b0c01b70003006dc2aac01b7002d006dc02e401b702fb006dc19e401b70a81006dc029401b7026b006dc190c01b70495006dc116401b7076f006dc233c01b708cb006dc0a3401b707f3006dc032c01b70709006dc164401b7058d006dc0be401b702a9006dc271c01b70301006dc1f7c01b7020d006dc118c01b70535006dc096c01b70259006dc0fac01b703f3006dc1b2c01b705fb006dc075c0a2100b9849b802e613da08ae8016c24dc005b093b0016c2b7c005b003f0016c0294005b00030016c18f4005b0aab0016c2a04005b00270016c0a44005b03c50016c0f24005b026b0016c12fc005b04c30016c0d14005b06430016c1254005b04590016c0abc005b02d90016c1464005b08f10016c0284005b08910016c127c005b04450016c27b4005b002d005cc0104017308cf005cc232c01730289005cc00c4017302f3005cc06cc01730943005cc10c401730a1d0365400c615be00318465800c60c860031824a800c60c7a00318474800c6003a0031817b800c60b66049a8016c24ec005b09370016c0b64005b06430016c1254005b063d0016c12fc005b076f0016c0b0c005b070b0016c2304005b02f90016c1e3409890027849b8009e12760027856f8009e0c860027824a8009e032e002780c98009e031e0027816c8009e05e60027817a8009e0e0a00278020823fa000709370001c24ec00070adf0001c00fc000700a50001c18f4000704bf0001c130c000706430001c12540007076f0001c0b0c000700030013c1c5c004f002d0013c009c006301970018c064c0063018f0018c0b64006307370018c0bcc006302f50018c1c1400630041047f400b6126e002d824a800b608ae002d8037800b6093e002d821f800b6088a002d84f6822e2004f0adf0013c24e4004f09370013c009c005b02f30016c000c005b07170016c00fc005b00a50016c09ac005b06430016c1254005b063d0016c0b0c005b002d0018c2734006308cb0018c006c006302f50018c0a240063001d0018c007c006302310018c08ec0063074b0018c126c006304930018c1adc0063025f0018c07dc0a65002d849d800b615be002d801f800b6014a002d8001800b60e2e002d8013800b6005a00318179800c60c7a0031825f800c60986003181a2800c60c860031824a800c608b20031817e800c6055e00318020800c601460031805c800c605f60031833c800c6006200db83208036e0c7e00db815a8036e115a00db823082a6201730939005cc24ec01730937005cc00fc017300a5005cc190c01730495005cc18f4017304bf005cc0b0c01730445005cc27b4017300b9006dc036c022f02d9008bc1b7c022f0699008bc0be4022f078d02624036e126e00db821f822e201730937005cc0a1c017308b904c3400c612760031856f800c6126e0031849c800c601460031801f800c6014a00318135800c60c7a0031825f800c60986003181a2800c605fe0031826a800c60c860031824a800c608b20031817e800c6058600318157800c60cf2003182e9800c60b360031838a800c60c9a003182cf800c60c820031831f800c6050e003184c3800c6049e0031817c800c6126600318456800c6056600318262800c615320031840a800c601c202f48016c24e4005b0adf0016c24ec005b09370016c0bcc005b063d0016c12fc005b04c30016c0d14005b06430016c1254005b02fd0016c00fc005b02af0016c08fc005b002d0018c0bec006306790018c115c0063001b0018c028c006309510018c166c0063064d0018c167c006309870018c24cc0871001b856f8006e05e6001b831e8006e097e001b82618006e068a001b822d8006e068e001b81a48006e05fe001b826a8006e0c86001b824a8006e119e001b84e68006e1196001b84748006e051a001b817a8006e0042001b800f8006e05ee001b821d8006e038e001b801c8006e0a12001b822f8006e115a001b800d81cea005b09370016c24ec005b0adf0016c24e4005b063d0016c12fc005b04c30016c0d14005b045b0016c0d1c005b02ff0016c1354005b06430016c1254005b04590016c1dbc005b01f90016c07f4005b01fb0016c1314005b02d90016c1cdc005b006f0016c1274005b06990016c0364005b00410016c27fc005b08cb0016c037c005b00db0016c00840de50027849d8009e126e0027856f8009e1272002780018009e0e2e0027801f8009e014a002781358009e0c7a0027825f8009e0986002781a28009e0c860027824a8009e08b2002783b78009e0586002781578009e004e002d816c800b60e6e002d8037800b611e2002d8050800b61122002d824f800b6088a002d84f6800b60172002d8262800b6005a0031811f800c603f60031824e800c6146200318020800c6119e00318465800c6022e0031817a800c601ca00318470800c60062014184ff8050601a608ac808bc24dc022f0289008bc0a34022f026b008bc030c022f06cb008bc06b4022f06c7050e4030e126e00c381358030e03ae00c380e38030e0cbe00c384358030e0ace00c382848030e04ba00c381328030e02be073c8016c2b7c005b09390016c24dc005b063d0016c190c005b04950016c0294005b04bf0016c1314005b00c30016c27b4005b04450016c09ac005b04c30016c0d14005b045b0016c0d1c005b02ff0016c1354005b04590016c196c005b02b50016c121c005b01170016c0104005b09ff0016c233c005b08cb0016c0a24005b03870016c00b40283049d00a0c034c028300d500a0c1bcc0283030100a0c00c40283003700a0c06dc028302f500a0c0bdc028306c700a0c075c0f25002d849b800b613da002d8222800b604d6002d831e800b60586002d8449800b60d9e002d83a5800b603e2002d817a800b610d6002d801681302022f093b008bc24dc022f0643008bc1254022f02c3008bc28c4022f0665008bc0be4022f02f5008bc224c0e95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x933008bc080c022f081702624036e127600db849c8036e126e00db81618036e0e8600db831e8036e097e00db82618036e068a00db817e8036e055e00db81168036e016a00db817d8036e0cf200db801f8036e031200db80018036e155600db85408036e04d600db817f8036e08b600db81a38036e13f200db822c8036e0ede00db83848036e110200db82c88036e0b1a00db84418036e05f200db81558036e055200db84e38036e03c200db840b8036e060200db85668036e098a00db805b8131a005b0adf0016c000c005b063d0016c2aac005b0a810016c00fc005b00a50016c12fc005b04c30016c0d14005b06430016c1254005b02fd0016c0b0c005b02af0016c00b401b700b9006dc0bec01b7) (ReplayFast.packedGroup 2 0x22f0adf008bc24ec022f0937008bc18f4022f04bf008bc130c022f0345008bc0bf4022f02af008bc0b0c022f002d008bc1c5c022f022d008bc02d4022f02fb008bc19e4022f003f008bc09ac022f0643008bc1254022f00db008bc032c022f059b008bc1934022f059f008bc0be4022f))))
def a4 : List (Nat × Nat) := [(1,0xff05a02780c201e), (13,0x4b81d80c105a02c015009e01800bc03c00e), (19,0x6082c413c030017808003c00e), (22,0x1fe09e03080bc03c00e), (24,0x9704001820b5058028013c03001780a403c00e), (92,0x1fe0cf0608244108041), (97,0x1fe0ee07603781820bb05802b41540a9), (109,0x5801fe0af04f02440c201e), (139,0x1fe09e048818403c00e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d81a3800b613f2002d826a800b608b2002d83b7800b60586002d801f800b6078a002d8555800b61502002d8442800b60102002d8443800b60312002d8016804e6098e0139809c8050601560141809480506118e014184628050614fa014180858050602120141817b805060e5e014182f18050613ca0141827c80506082e07a68055c24ec015705910055c1634015700b30055c02ec015705e30055c02ac0dd10139849c804e6126e0139856f804e612760139817f804e60c7a0139825f804e60986013981a2804e608b6013981a3804e613f201398016804e6098e01398040804e6000601398182804e608b201398555804e6150201398523804e605fa0139826a804e6007e01398157804e6130201398442804e60c860139824a804e6058601398119804e6045e013983a3804e605f6013982f9804e604f60139808b804e60252013982c6804e60dde01398154804e6133e0300808bc24dc022f0adf008bc0624022f04bf008bc130c022f0345008bc29e4022f08c5008bc04240bc5002d849a800b61272002d849b800b61276002d856f800b60102002d822c800b605fa002d817f800b609aa002d831e800b6097e002d8261800b6068a002d801f800b60006002d8182800b6055e002d84c0800b61556002d8540800b6110a002d8327800b6005a011781188045e0e8e011785678045e04ae011781558045e0a36011782c88045e057201178094823120103093b0040c2b7c0103063d0040c2aac01030a810040c00fc010300750040c000c010303050040c0bfc010304bf0040c130c010303450040c116c010303470040c27e4010306430040c1254010304590040c0bf4010307170040c01ac01030a870040c0bec01030457047d401ae1276006b856f801ae0e2e006b8478801ae117e08fc8016c24e4005b063d0016c2aac005b0a810016c000c005b03050016c12fc005b04c30016c0d14005b04590016c0bf4005b02c30016c00b400d7027b0035c1d3c00d70879017d400b6126a002d849c800b615be002d849d800b6126e002d801f800b60312002d817e800b60c7a002d825f800b60986002d81a2800b61556002d8540800b608b2002d8157800b60006002d84c0800b6060a002d817f800b608b6002d81a3800b613f2002d8541800b60946002d8405800b60bc6002d8327800b61206002d8524800b6148e002d826a800b6110a002d803a800b6078a002d81e4800b60c86002d824a800b60ede002d8161800b612de002d806d800b60102002d8016801ae00d60117816c8045e00fa011782608045e15ca011782c58045e0d760117846d8045e093e0117813c8045e05ea011782628045e0dae0a3e806dc24e401b70459006dc18f401b708d3006dc22a401b70063006dc0bcc01b70167024d400b61272002d849d800b615be002d817f800b60c7a002d825f800b60986002d81a2800b608b6002d81a3800b613f2002d8001800b6060a002d801f800b605fa002d8157800b61302002d822c800b61556002d8540800b61506002d8251800b609aa002d8442800b60586002d8040800b6005a00db803580bda00fb0643003ec125400fb02fd003ec0b0c00fb02d9003ec1ef400fb05ed052e401ae126e006b849c801ae15be006b80c4801ae1162006b84b7801ae097e006b8157801ae0f4e006b856b801ae0936006b8404801ae0dfa006b842f81272005b09350016c24e4005b0adf0016c24ec005b09370016c00fc005b01890016c0bf4005b063d0016c12fc005b04c30016c0d14005b0aab0016c2a04005b04590016c0abc005b00030016c2604005b03050016c0bfc005b045b0016c0d1c005b09f90016c2a0c005b04a30016c202c005b05e30016c193c005b02c30016c236c005b00730016c1314005b02f50016c04f4005b06d7018d4000e12720003849a8000e126e000383218000e092a0003822c8000e0c7a000381618000e007e000381578000e04d6000380528000e0006002d8555800b61502002d8016801ae04f6006b808b801ae032e006b805c801ae05f6006b822b801ae0e2e006b8116801ae01b6006b8063801ae00fa006b840e801ae0c9e006b8260801ae00d601398469804e600e60139817a804e606360139836b804e6027a08088035c24e400d709370035c09ac00d7022d0035c207400d701970035c25bc00d708870035c18f400d70aab0035c0bfc00d704bf0035c130c00d703450035c116c00d703470035c27e400d701390035c059c00d709c90035c0bcc00d7006b0251404e6126a0139849b804e61272013980cb804e6110e0139814c804e60e2601398327804e60c7a01398555804e605860139824d804e60ca60139802f804e600c6013983ee804e605e601398180804e61366013981298156200fb0937003ec065c00fb022d003ec22c400fb096f003ec18f400fb0aab003ec029400fb026b003ec0bfc00fb04bf003ec130c00fb0345003ec116c00fb0347003ec27e400fb0459003ec0b0c00fb04c7003ec050400fb049b003ec01f4027308d3009cc017c02730063009cc0bcc02730301009cc083c0273016b009cc05a402730741009cc06040273073d009cc05840273070d009cc0954027301390325401f600ee007d803e8051605ee014584cb80bd20283093700a0c24e40283022d00a0c065c0283096f00a0c221c0283063d00a0c2aac028300a500a0c09ac028302ff00a0c12fc028304c300a0c0d140283045b00a0c0d1c028309f900a0c0b0c028307a700a0c059c028307cd00a0c2724028302f300a0c2064028308a902514045e1272011780378045e0f7a0117844781c5a005b09370016c2b7c005b09390016c24ec005b00030016c18f4005b0aab0016c2a04005b003f0016c0294005b04bf0016c130c005b03450016c190c005b04950016c1164005b076f0016c0bf4005b02c30016c0abc005b002d008bc1c5c022f022d008bc02d4022f02fb008bc1b44022f0679008bc045c028302d900a0c1e940283071f00a0c16640283059100a0c16340283036700a0c0d840dd1) (ReplayFast.packedGroup 4 0x4e615be0139849d804e6126e01398322804e60c7a01398001804e6060a0139817e804e6055e0139825f804e60986013981a2804e613020139822c804e6118e0139807f804e609360139807d804e6118a01398016804e608b6013981a3804e605fe0139826a804e605860139801f804e6121601398269804e6115a0139824f804e6021e0139845d804e6044e0139817b804e60e2e013983a781e9a01bf0adf006fc24e401bf063d006fc12fc01bf0459006fc04e401bf09fb006fc0ad401bf00e1006fc037c028302f500a0c1314028301d100a0c18740a410139849c804e6126e01398322804e6036201398161804e608c201398069804e606fe01398179804e605f201398102804e60886013980e9804e60c3601398290804e6043a01398109804e60e7e0139839e804e602da05548040c24e401030adf0040c1164010301290040c231c010302b70040c23140103063d0040c12fc010304c30040c0d140103045b0040c0d1c010303490040c0bfc010304d50040c0bf4010302bb0040c275c010301090040c041c010303010040c178c010300ff0040c03ec0103049b0040c117c010306f30040c06c4010300dd0040c27ec010302b30040c0df4010304470291400b61276002d849c800b6126e002d856f800b605fa002d8157800b60c7a002d825f800b60986002d81a2800b60006002d84c0800b6060a002d817f800b608b6))
def a5 : List (Nat × Nat) := [(1,0x7f82780c201e), (22,0x5a82780c201e), (53,0x6b12aa02b810007f03080c0040011), (62,0x4402000fe070030415e09e048008003c00f), (64,0x2c210006082d013c07f03e817806001e), (85,0xd625a80b002d410007d03081780a8020), (109,0x2800af05382780f204101e00c004001e), (111,0xb084001fa0fa07c83a01c80d906b030416e0b404f019406001e), (139,0x1d08c4617e0a7030415e08e04202000fe07d02f015009e041), (156,0xbf05381c809e03201840ae01e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x458465801161532004583b88011615520045846380116118a0045814680116071e004581c580116096a0045804180116010a0045815c801160de60045825e8011606fa004581bf80116135e004582e4822d2008709390021c0b0c008700750021c011400870043007ec0bcc01fb0a9f017a40276126e009d849d8027615be009d800180276060a009d8157802760102009d831e80276097e009d8261802760c86009d824a8027605f6009d822b8027613a2009d801f8027600fa009d84c380276032e009d814380276005a009d817e80276068a009d84c08027605fe009d822d80276068e009d84fc8027608b2009d81618027601fa009d8086802760516009d8107802760422009d825180276093a009d855780276015a009d8421802760c9a009d803a802760b1e009d846380276013a010f807b8198a021b09390086c0bcc021b0045000d403f615be00fd849b803f6127200fd849d803f60c8600fd824a803f6010200fd817d803f608ae00fd801f803f60c7a00fd803e803f6130e00fd80cb803f60e4a00fd8143803f6005a00fd817e803f6055e00fd825f803f6098600fd81a2803f6000600fd84c0803f6060a00fd822c803f6058600fd8127803f6040200fd8101803f6098a00fd824e803f6108600fd8425803f6118e00fd8462803f6155200fd815b803f6116e00fd8517803f6008a00fd854e803f60b1e00fd8179803f6060200fd8154803f6036e04628040c24dc0103003f0040c18f40103007d0040c261c010301970040c0a1c0103002d0040c000c010302c30040c22ec01030a7f038b401f61272007d849d801f6126e007d817e801f6055e007d831e801f6097e007d8261801f6068a007d8001801f61302007d8182801f605fe007d822d801f6068e007d84fc801f609aa007d822c801f60586007d801f801f6110a007d80a2801f60e2e007d80c4801f60102007d82c8801f60b1a007d807e801f600fa010d824f80436045e010d851e804360192010d807a8093a00fb0939003ec2b7c00fb093b003ec24dc00fb0081003ec00fc00fb0145003ec1c5c00fb0189003ec000c00fb0305003ec116400fb063d003ec12fc00fb04c3003ec0d1400fb0a49003ec0bf400fb02ff003ec135400fb02af003ec260400fb0885003ec00b400fb0643003ec0b0c00fb091d003ec23ec00fb0667003ec09ec00fb06e1003e403f6127600fd856f803f6010200fd817e803f6055e00fd831e803f6097e00fd8261803f6068a00fd8001803f6130200fd8182803f608b200fd8369803f60e0200fd817d803f60f7a08fa807ac24dc01eb0469007ac082401eb049d007ac02b4094500c9849b80326042e00c9810a80326098a00c9805b8131a01030adf0040c0bf4010302af0040c18f4010304bf0040c130c010303450040c000c010309810040c0c140103045b0040c0d1c010303490040c0bfc010304d50040c1164010301290040c231c010308c50040c0204019309f10064c27cc019300c9007ac226401eb049b007ac067401eb04c1007ac044401eb010f007ac178c01eb00fb022f4032615be00c9849b80326127200c9849d80326005a00c9831e80326154600c9825e80326096a00c983b880326007e00c980a2803260e2e00c980c480326000600c981828032608b200c9825f80326098600c981a280326149200c9817e8032605fe00c9826a80326055e00c984c080326110a00c9832180326092a00c98161803260e8e00c980588032605b200c9803e8032610f200c9839c80326093e00c9817a803260e9e031a8040c24ec010309390040c2b7c010300030040c0c14010304590040c0bf4010302af0040c18f4010304bf0040c130c010303450040c2604010301290040c2314010302b90040c231c010301450040c1c5c010308870040c0bfc010304d50040c00fc010308850040c00b40103045b0040c0d1c010309f90040c0d24010300750040c0204019303030064c032401eb0623007ac044401eb010d007ac0bdc01eb01cb007ac037c01eb0645007ac03d401fb0139007ec126c01fb06e3007ec03f4028306f300a0c050402c3051100b0c06dc02c3017700b0c0bcc02c302f500b0c118402c300e104fd4051612760145856f80516005a0145800180516060a0145831e80516097e0145826180516068a0145832180516092a0145822c8051605fa0145801f8051611760145817d8051608ae08fa80a0c221c0283051100a0c157c028301ed00a0c05f4028303d90309404e612720139849d804e615be0139849b804e60c8a01398001804e6060a0139822c804e60c7a0139825f804e60986013981a2804e6149201398523804e605fa0139817f804e609aa0139801f804e6055e013984c0804e6110a01398016804e60c860139824a804e60586013980d8804e610c60139821f804e605b201398572804e600d60139824f804e60e9e07fe807ac24dc01eb0939007ac2b7c01eb0349007ac037c01eb04a3007ac1b6401eb00f5009cc146c027306f3009cc0ad4027300d104fd4037e126e00df810a8037e08be00df83448037e01ea04a28064c24ec01930adf0064c24e4019309370064c00fc019300030064c0c14019302fd0064c0abc0193063d0064c12fc019304c30064c0d14019309810064c00b4019304590064c0bfc019304d50064c2214019300810064c0c0c019301290064c231c019302b70064c178c0193080b0064c03fc019303010064c126c019301b10064c032401bf0251006fc08240a4500c9849c80326126e00c9856f80326127600c9831e80326000600c981828032605fa00c9815780326097e00c9826180326068a00c984c08032608b200c9809480326118e00c982f18032601fe00c9824d80326101600c981808032606ea00c981b9803260e5e00c9801f80326005a00c9817f8032609aa00c9844280326010200c9818180326118a00c9815c80326056e00c980648037e148e00df809c8037e01be0141815980506041a014184fd80506093a014181c18165a01bf01b1006fc037c08c5) (ReplayFast.packedGroup 3 0x45004ec0434013b009d007ec08dc01fb0503007ec010c01fb0aad007ec20a401fb08cf007ec232c01fb08c7007ec231401fb038f007ec0e2c01fb06f3007ec022401fb04c5007ec1bec01fb008f007ec127401fb0489007ec034c01fb078b007ec2a6401fb00e1017a40116126e0045849d8011612720045856f8011600060045818280116055e00458040801160c7a0045825f8011609860045832180116092a0045817d801160e2e0045822b8011613a20045803e801160e4a004584c380116050e004580168011605fa004581a28011613020045822d80116068e0045817f8011609aa0045822c8011605860045801f80116056a0045811f8011600860045845b80116155a0045841480116119e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x93b0022c2b7c008b09370022c24e4008b00810022c0bec008b003f0022c18f4008b007d0022c261c008b01970022c0a1c008b002d0022c0bf4008b02af0022c12fc008b04c30022c0d14008b00030022c2604008b03050022c116c008b03470022c0bfc008b04d50022c190c008b04950022c1164008b02c30022c1c5c008b04570022c2744008b) (ReplayFast.packedGroup 0 0x8b))))
def a6 : List (Nat × Nat) := [(33,0x2000d006082d014009e04880c405e01e), (34,0x2c010005702780c201e), (62,0x4f018404001e), (64,0x6782780c201e), (100,0xed665f07683940c205d), (111,0x1dace8471708003f41f40e505e01fc0ee06a), (122,0xed665f07483940c2059), (134,0x25c0ec06082d01600a804f00bc03c00e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb849c803ee126e00fb856f803ee127600fb801f803ee110e00fb80c4803ee03da00fb81f8803ee039a00fb81f9803ee111a00fb8040803ee000600fb81e5803ee14be00fb8157803ee151a00fb8419803ee0e2600fb8086803ee0e9a00fb8432803ee122a00fb807d804660232011f81908047e0666011f80858047e0a6a011f84628047e0552011f80948163202330937008cc24e402330adf008cc24ec02330003008cc00fc0233088d008cc062402330081008cc221c02330a8d008cc0f2c0233074d008cc2194023301ed008cc0734023303f1008cc297c023302af008cc20cc02330713008cc0434023300fb008cc0fcc02330915008cc29ec02330053008cc21340233010f008cc130c02330345008cc09040233045b008cc18d402330a47008cc0d1c023304d5008cc27e402330117008cc128c02330129008cc14d4023302a902c64043e1276010f856f8043e097e010f83588043e0d86010f80858043e092a010f832382312021b093b0086c2b7c021b033b0086c131c021b03350086c27e4021b03470086c116c021b08670086c0d14021b05ed0086c130c021b04bf0361403ee15be00fb849c803ee127600fb8157803ee079600fb852f803ee122a00fb853d803ee00a600fb8419803ee078a00fb81e4803ee01f6010d8094804360232010d8093804360bf2010d82c8804360b1a010d8377804360176010d83f0804360ed6010d83bc82b9201f70adf007dc24e401f70915007dc231401f709b5007dc042c01f707b303db40206126e0081849a8020612760081849c8020615be0081801f8020603120081844680206110e0081800180206055e0081813e8020602ba00818347802060e860081853f8020600aa008183f48020610d2008184328020613e60081811880206046e00818119802060e8e0081848a802060f46008183f6802060aba008181588020604f2008181e48020604ea0081851280206008a0081803e802060836008181fe802060ed2008181d1802060c32008180d5802060e82008185678020603da008182d5802060276008181da802060536008181f98020607e2008184bb802060a26008183d9802060512008180d3802060ca200818237802060a460081814f80206100a00818406802060ffa008182f080206100e0081854b80206140a00818505802060e1e008184638020601ee07ac803ec18a400fb03b3030a4011612720045849b801160312004580ae801160d1e004583a18011610d20045811b801160aba0045813e80116110e004583f6801160f460045802a801160fd2004580e280116134a004582ba80116008a007d83b4801f60e82007d820d801f6074a007d80e1825da008b09390022c24dc008b068f0022c0574008b01890022c09f4008b08870022c21a4008b02370022c1fb4008b00550022c1fa4008b09f30022c29fc008b01c50022c2694008b01ed0022c1444008b01b30022c05dc1005002d856f800b61276002d82fa800b6115a002d81c4800b601f6002d82ce800b606ee05e28001c24ec000709370001c24e400070adf0001c00fc000702af0001c0b0c0007063d0001c190c000702fd0001c1164000702ff0001c12fc000704950001c1354000704c30001c0d14000700030016c0c14005b09810016c01f4005b02870016c261c005b01970016c0204005b02fb0016c00b4008b00450086c032c021b01290086c231c021b08c50086c19c4021b027b0086c115c021b07170086c043c021b02370086c25bc021b08b10086c26f4021b08490086c29e4021b049b0086c178c021b07a70086c04440981002d849c800b6126e002d849d800b615be002d8040800b605f6002d801f800b60c7a002d803e800b6130e002d80cb800b6050e002d80168043605fa010d815780436097e010d826180436068a010d8001804361302010d81828043605fe010d822d80436068e010d84fc804360c86010d824a8043608b2010d816180436047a010d81218043604de010d813880436098e010d82518043613ae010d808f8043600aa010d838b8043608ae010d842180436021a0139817c804e615220a94802ac24e400ab0937002ac08d400ab0249002ac065c00ab0743002ac25bc00ab0ad3045840116126e0045849c8011615be004580408011605f60045801f801160c7a0045803e80116130e004580cb80116050e004580168011600060045818280116097e0045826180116068a0045832180116092a0045822c8011605fa0045816180116055e00458022801560e860055837d8015610fe0055826280156093a0055807e80156021e0055811b801560162005584b78015611620055803a801560bb200558042801560ee20055825a80156097a0055809c801560a820055813a80156074a005583a0801560926005580bc8015608d60055817a801560982005583768015605e6005580b38015609360055841f8015600aa0141809082102027302c3009cc2b1c027303b5009cc0bcc0273016903a04043e126e010f849c8043e007e010f81618043e0c7a010f817e8043e08b2010f83218043e092a010f80018043e060a010f80168043e00fa010f81438043e130e010f80408043e05f6010f807e8043e032e010f84438043e113a010f83a18043e0dea010f83a28043e0aba010f817a8043e1582010f80258043e0bb2010f80428043e0ee2010f85628043e097a04b4807ec24ec01fb0adf007ec24e401fb0937007ec12fc01fb0197007ec1d0c01fb087f007ec127401fb02af007ec130c01fb0345007ec260401fb07fb007ec03f4021f02370087c1d1c021f07450087c1574021f092f0560403f6126e00fd849c803f60e8600fd80cb803f6097e00fd8261803f6068a00fd84c0803f6016200fd84b7803f6116200fd8497803f6109200fd82c18126a013b0937004ec2b7c013b0939004ec18f4013b04bf004ec0b0c013b0743004ec21fc013b049d004ec1bec013b04c5004ec1164013b0745004ec1d74013b055d004ec0bd4013b0ac3004ec0394013b02f3004ec03641411) (ReplayFast.packedGroup 3 0xfb81e5803ee14be00fb83a6803ee10ca00fb848a803ee010200fb853d803ee151a00fb8029803ee106600fb8446803ee021a00fb807d8046610220119842680466021e0119826180466068a0119831a8046609aa0884807dc24dc01f7093b007dc2b7c01f70939007dc00fc01f7088d007dc020401f70003007dc0f2c01f70a5f007dc0abc01f70887007dc062401f70a8d007dc20cc01f70713007dc043401f7074d007dc219401f70915007dc29ec01f70053007dc07b401f701cd007dc03ec023302b3008cc08cc02330a65008cc21340233010f008cc130c02330345008cc090402330635008cc291c02330a49008cc135402330ae5008cc045c02330415008cc282c0233077d008cc038c096d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3007dc0f2c01f70a5f007dc00fc01f70887007dc1d3401f70865007dc245401f70081007dc062401f70a8d007dc20cc01f70a7b007dc223401f70713007dc03ec02330961008cc0cdc02330343008cc105402330ad9008cc12540f8900fb849b803ee15be00fb849d803ee127200fb801f803ee031200fb8443803ee0e2600fb8157803ee0006) (ReplayFast.packedGroup 0 0x7dc24dc01f7093b007dc24e401f70adf007dc0abc01f7))))
def a7 : List (Nat × Nat) := [(1,0x2780c201e), (22,0x6b10a701fc0f607703201780a804f), (34,0xc105d82bc13e091), (42,0x2020c10578280122084), (62,0xdf05d027013608d), (64,0x5782440c201e), (78,0x29e0d005a02c015e0a004f024406001e), (125,0x2e81700b505782800c201e), (126,0x6232aa04001fc0ce06082d015e0a0048821010007f030815009e00e), (134,0x7e033812008003f81f00c2020), (135,0x197819c0ba04001fc0fa05e02780c0040011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14582c8805160fc2058c80a0c2b7c028300c100a0c032c0283012900a0c2b94028308c700a0c2314028306c300a0c00b4028304bf00a0c0d140985007b849b801ee1272007b849d801ee15be007b801f801ee0102007b8001801ee0796007b852f801ee01f6007b808c801ee0056007b8446801ee055e007b8486801ee109a007b80f5801ee050e007b83a6801ee14f6007b814a801ee078a007b81e4801ee0312007b809c801ee092a007b8361801ee082a007b83bc801ee097e007b83be801ee0986007b825b801ee068a007b803d8050600160141847d80506001e01418008805060282014582f18051614ee0145855b805160252014582eb8051606f208c480a0c24dc0283093900a0c2b7c0283093b00a0c12fc028304c300a0c0d140283063500a0c116c0283034700a0c27e4028304d500a0c223402830a4700a0c0abc0283090d00a0c2134028303cb00a0c06240283080b00a0c29e4028304a300a0c04a402830a8300a0c1644028300bb0086404e612760139849c804e615be01398157804e6121a01398426804e6057a013983e2804e608ea01398323804e60b2201398472804e611ce0139848c804e6118a01398542804e609d60139805d8043200570adf0015c24e4005709370015c24d40057093b0015c0af4005702870015c29ec005703cb0015c06240057088d0015c221c0057049f0015c1dac0057048b0015c2994005704c30015c255400570a490015c240c005704950015c08c4005702350015c08cc005702290015c1d1c005704bf0015c19fc00570a510015c12ec00570a4b0015c0784005701e50015c0d2c005704b50015c1a0c005704930015c1df4005703590015c0d4c005705890015c09d40057070d0015c0c24005700050015c296c005706e90015c1dd4005701390015c0c540057007b0015c24ac0057002b02d2404e615be0139849c804e6126e013983a3804e60466013980c4804e60e1a01398184804e614f60139824f804e609860139825f804e6149601398111804e6046e0139811a804e6046201398446804e6110e013980b2804e612ba01398284804e60b82013980f7804e6030601398531804e6075e0139844b804e60ac2031c808cc03ec02330287008cc000c023303cb008cc1d3402330a5f008cc02040233003f008cc0abc02330119009cc245402730337009cc24e402730adf009cc24ec0273033d009cc1344027309f9009cc0d1c02730961009cc105402730a7b009cc2234027305ed009cc24a40273093b009cc24dc0273033d009cc1344027309f9009cc0d1c0273045b009cc0d14027304c3009cc12fc02730a4b009cc0a54027303cb009cc062402730957009cc162c02730319009cc09e4027301cd009cc1b5c06350119849b804660796011983a6804660312011981488046604d60119853a8268201f70937007dc24ec01f70939007dc2b7c01f70003007dc0f2c01f7074d007dc297c01f70081007dc29ec01f7003f007dc062401f7088d007dc221c01f702af007dc2a3401f70865007dc20cc01f70915007dc03ec02330961008cc0cdc02330415008cc04e402330495008cc1c4c023307c5008cc2b64068500fb849b803ee127200fb856f803ee127600fb801f803ee01f6011980e280466055e011980018046607960119852f80466110e011983a68046610ca0119848a8046601020119853d804660312011985468046600a601198419804660792011984468046602320141809c805060e26014180f680506021a0141812480506046a014181218050604e2014184b78050611620141841680506132e01418235805060f4e014183dc8050602fe014184b48050612f6014180b480506074a014181d6805060b020141820d805060ada01418310805060bbe01418307805060c2201418451805060bc2014185058050613f6014184da80506121e0590808cc24dc02330939008cc2b7c0233093b008cc00fc023300fb008cc0714023302af008cc000c023303cb008cc297c02330887008cc1d3402330865008cc245402330081008cc29ec02330189008cc2a3402330053008cc20cc0233088d008cc127c0233076b008cc0cbc0233048b008cc299402330811008cc130c02330a49008cc125402330231008cc08dc02330233008cc08a4023301ed008cc214c023304bf008cc1dcc02330299008cc1f7c02330a51008cc1a0c02330333008cc0d2c02330353008cc202c0233085f008cc124c02330589008cc128402330775008cc07d40233014f008cc09d40233058102b6403ee126e00fb856f803ee127200fb849d803ee055e00fb8001803ee079600fb852f803ee007e00fb8443803ee0e9a00fb8432803ee122a00fb8040803ee031200fb8546803ee106600fb853d803ee111a00fb807d8046603ce011980d58046607da011983ef8046603660119808c805060272014183b580506065e014181908050614ca0141819980506063a0141841f8050604620141811180506101601418094805060942014183018207a02730adf009cc24dc02730939009cc24ec0273003f009cc223402730081009cc000c027303cb009cc297c02730887009cc062402730a8d009cc1d3402730865009cc06cc02730119009cc06ac02730299009cc0abc02730915009cc29ec02730053009cc20cc027303c5009cc0f240273084d009cc047c027306c3009cc126c02730711009cc04a402730125009cc16440273058d009cc234c027307e1009cc0da40ef1011f849c8047e15be011f849d8047e055e011f848a8047e109a011f853d8047e00a6011f84198047e052a011f824a8047e15ce011f82f68047e0f8a011f83238047e11a6011f84728047e11ce011f82c88047e0b1a011f848c8047e06d2011f83f0813aa02330939008cc2b7c0233093b008cc0abc02330915008cc29ec02330053008cc20cc0233033d008cc134402330961008cc0cdc0233030f008cc27e402330415008cc0d1c02330495008cc17b402330929008cc1f14023306bf008cc16640233058d008cc0d840dd1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8b10039c2b5c00e7011f0039c130c00e703450039c090400e70a470039c292400e709030039c126c00e704c10039c2b9400e700610039c105400e708d30039c1df400e70073025b4047e057a011f81e58047e14be011f825f8047e146e011f83618047a029f0adf00a7c24d4029f093700a7c24ec029f093900a7c0abc029f090d00a7c29ec029f063700a7c27c4029f09f300a7c2aac029f067f00a7c1354029f019b00a7c1c8c029f026f00a7c2214029f010d00a7c0d14029f04c300874051615be0145849c8051612760145801f805160102014580018051607960145852f8051601f60145808c8051600560145815780516121a014581438051614f60145844680516109a0145803d805160282) (ReplayFast.packedGroup 2 0x39c24e400e709370039c2b7c00e7093b0039c00fc00e708870039c223400e701890039c020400e700030039c0f2c00e70a5f0039c03ec00e702870039c046400e7002b0039c053c00e702af0039c243400e7074d0039c29ec00e7007b0039c051400e702b10039c1d1c00e707ff0039c25bc00e7))))
def a8 : List (Nat × Nat) := [(21,0xce06082d415e0a104801fc0c204e), (57,0x2f016a0af056018406001e), (125,0xb505782800c201e), (140,0xb505781f80c201e), (156,0x15502000ce05e024010007f030813c0820340180080030011), (160,0x58412008003f81900bc05402780c0040011), (167,0xce06082f816a0b004802000fe0610278100060020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6180c18018600ca0061816d8018602ce0061816f8018600ba006180308019e00c60067825e8019e05da0067825a8019e08a6006783be8019e0812006782658019e083a006781e68019e0cd2006782958019e07f604fa8032c24dc00cb09390032c223400cb08d30032c0b0400cb074d0032c062400cb08870032c22a400cb005f0032c0bb400cb02df0032c171400cb07610032c05bc00cb04210032c1ed40e810011849b800461272001183a38004604660011811b80046046200118160800460e9a0011824b800460312001184438004612ee001180088019605b6006580328019e00be006780348019e097a0067816f8019e096a006783cf8019e0efa006782d88019e0996006780a481582002309370008c24e40023028d0008c0b040023076d0008c1554002306c70008c102c002301630008c0b74002305a30008c1694002300e50008c09e4002303530008c0b94002304910008c0efc0aa1000b856f8002e1272000b849d8002e126e000b801f8002e03c2000b80ef8002e03c6000b814d8002e0056000b80408002e0312000b84468002e110e000b81488002e0006000b81578002e002e000b8005800460022006781528019e0176006783a68019e14ea0067819e8019e09a20067848a8019e13f2006781a38019e08b6006781a28019e09860067825f8019e0d860067824a8019e0bda006785738019e0f8a006784698019e0b1a006781548019e06c60067805f8019e04620067811b8019e0466006781118019e0e8e006783e18019e0ef6006784f78019e00ce00fb851c803ee00ca00fb81a0803ee101e030e805fc2b7c017f093b005fc0cf4017f04d1005fc27e4017f0347005fc116c017f0345005fc130c017f04bf005fc1b0c017f0495005fc0abc017f02a5005fc2454017f096f005fc28e4017f0a61005fc27bc017f06c1005fc0c3c017f077b005fc23e40bb500bb849b802ee127200bb80c4802ee110e00bb81e3802ee073a00bb81e1802ee072600bb81ca802ee073e00bb834e802ee0e6200bb816b802ee056600bb8166802ee089a00bb8116802ee0d3600bb83ce802ee047e068c8008c24d4002301e10008c078c002300730008c0b3c00230011005dc27b4017701430375401ce126e007380c4801ce05220073852f801ce0e9a0073853a80cda00170adf0005c24ec001709370005c24e4001700170005c00fc001701e10005c077c001701e30005c0a6c0017002b0005c06240017088d0005c221c001700030005c0abc001702bd0005c002c00e700110039c297c00e7074d0039c127c00e7076b0039c122c00e70a650039c130c00e709030039c125400e702330039c08a400e707470039c12fc00e708d30039c294400e7034b0039c124c00e70073005dc1e7c0177014d005dc05bc017705b102b0401ce126e00738198801ce0ed60073822d801ce068e007384fc801ce063a00738031801ce00be00738251801ce0612007380b4801ce08a60073820481552002309370008c1e84002302cf0008c25140b85000b849c8002e007e000b84468002e001600118239800460f420011824a80046097e0011852b80046068a04c28005c24ec00170adf0005c24e4001709370005c02fc001702a50005c0af4001700170005c00fc001701df0005c078c0017029b0005c0204001701890005c2234001700030005c002c002306c30008c0904002304950008c17b400230ae70008c130c002307c50008c191c002308670008c234c0023058d0008c2464002308c70008c0d1c002302a90008c0adc002301010008c27e4002304a30008c118c002302330008c083c002302090008c26dc002304670008c017c0ee5000b849d8002e15be000b849b8002e1272000b80018002e0e9a000b801f8002e111a000b80408002e017e000b84268002e002e000b80ef8002e03c6000b814d8002e0056000b80c48002e097e000b82618002e068a000b84aa8002e148e000b85248002e1206000b847d8002e15ca000b84698002e001e000b80088002e0962000b83528002e0ef6000b805d8002e00e6000b83a38002e0ffe000b84b78002e1162000b824d8002e051a000b856b8002e00ba000b80308002e00be000b82608002e097a000b83518002e1542000b82598002e001600fb84d9803ee0bca00fb82d2803ee01c2054c8039c24ec00e70adf0039c24e400e704bf0039c130c00e703450039c18d400e7045b0039c0d1c00e709f90039c005c00e700bf0039c213400e708fb0039c004400e7000f0039c0a9400e702af0039c0ac400e701410039c164400e7058d0039c2adc00e702a90039c03d400e706310039c178c00e7087d0039c202c00e70073007dc128c01f704c5007dc14d401f700b7007dc0944021900bb849b802ee15be00bb849d802ee127200bb800b802ee111a00bb805f802ee109a00bb825f802ee098600bb81a2802ee11f600bb8008802ee001e00bb8355802ee148e00bb8524802ee15ca00bb831a802ee09aa00bb8152802ee053600bb80c4802ee063600bb80e8802ee038e00bb80e7802ee056200bb8086802ee098200bb8221802ee028200bb8372802ee0dde00bb808b802ee021600bb8140802ee0b1a00bb8246802ee131a00bb8096802ee0e5600bb8154802ee054e00bb8225801ce126e007380ff826fa005709390015c24dc00570adf0015c02040057003f0015c06240057088d0015c221c005700030015c0f2c00570a7b0015c297c005700fb0015c0a1c005701190015c00ac00e7007b0039c053c00e701e10039401ee1272007b8029801ee15560a4a8039c24dc00e70adf0039c24e400e7093b0039c00fc00e700810039c000c00e703cb0039c297c00e700fb0039c046400e7002b0039c0abc00e7090d0039c0a1c00e7074d0039c29ec00e702950039c0f1400e703c90039c062400e7088d0039c221c00e7014f0039c07ac00e7084d0039c01cc00f7031b003dc0ac400f70141003dc164400f7058d003dc0aac00f707e1003dc2b3c00f70139003dc043400f70495003dc02ec0ef1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4930030c0b7c00c30a6b0030c0d3c00c300650030c018400cf02ed0033c03e400cf08c70033c048411850061849b8018608a6006180308019e0812041c8032c14fc00cb052b0032c054c00cb06270032c052c0885006180308019607f6006581fa8118a00c304fb0030c18a400c3066902df4004612720011849d8004615be0011849b800460e8e0011811480046046600118040800460016001183c280046097e0011826180046068a001181488004600060011801f80046031200118160800460e9a0011853a8004605e20011852f8004605ce0011824b8004605d2001180f08004603be001180f18004605360011801580046111a001184438004612aa001184818004611f600118469800460022) (ReplayFast.packedGroup 2 0x19e12da006784bf8019e075a006782c08019e0836006782928019e07ba04428030c2b7c00c302890030c1e1400c304bf0030c130c00c303450030c0bc400c302c10030c297c00c302e70030c1d3400c302eb0030c135400c3076d0030c0ba400c308870030c05a400c301670030c1d0400c3))))
def a9 : List (Nat × Nat) := [(5,0x2f415e06102080c003c011), (8,0x7782f415e06102080c004001e), (21,0x5a82bc0c201e), (48,0x2000fe07403981ca0b805a02c015e0a9053828013e0900400178070010), (50,0x6f02f81680a004f8238116084), (51,0xef07302f817a0b805b02d01500a7050027c11c084), (57,0x30415e09f04201f809c041), (61,0x5a82bc062011), (93,0x2000e006082d015e0a004f82140fc011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9383a38024e1396009383798024e012600b783d5802de01c209fe804bc2b7c012f0345004bc127c012f0a47004bc292415c900778239801de0f4200778160801de05ae00778167801de092a0077825f801de14ae007781a28130a00d309390034c24dc00d3002b0034c020400d3003f0034c062400d3088d0034c221c00d300030034c0abc00d3052b0034c110400d301e50034c0e7400d303990034c11cc00d307a10034c1a7400d307310034c0b0400d304950034c12fc00d302b30034c0b3400d304c30034c107400d303450034c0b1400d300d70034c0b4c00d3069b0034c0b5c00d30a590034c295c00d302290034c0b3c00d309450034c07cc0a8d0011849b800461272001180058004600560011801f8004603120011844380046000600118157800460022006981fe801a607fe006981fc801a600ee00698019801a60732006981cf801a60d3a00698398801a60566006982a480b32002309370008c002c0023002b0008c02040023003f0008c0624002308870008c000c002302af0008c004400d30069004bc01dc012f0033004bc0f0c012f0393004bc11cc012f07a1004bc0b04012f0419004bc1254012f0a59004bc05c4012f022904b7401de126e0077849c801de031200778124801de046a00778121801de04e2007780f5801de105a00778346801de0e6202cc8034c24dc00d309390034c062400d30069003bc09ac00ef0235003bc07ac00ef02d70416401a6126e006980c4801a6110e00698019801a60786006981c9801a605ae0069820c801a6045a00698317801a6034e05b68019c11040067053f0019c07b4006707530019c0f3c08850011849b8004612720011849d800460c46001180058004600560011804080046007e001180c480046111a001184438004600060011815680046089a001182248004602ae001180ac800460bfa0011830c800460c1200118008800ce04620033811a800ce045200338111800ce0a42003380f6800ce0532003381e7800ce006600698221801a60a3e0069813c801a6076a006983a0801a604e6006980a6801a60dc600698383801a612e20069809f801a6012e00698034801de05e200778192801de068600778196801de002e0077803b802de016e00bf8469802fe018e0590804bc0b9c012f048b004bc0c84012f0335004bc005c012f0ae7004bc01dc11a50069849c801a612760069856f801a6109a006980348025e002e009783b68025e0f0a009781708025e05de009781728025e08760097825f8025e02160097804b802fe016e00bf8261802fe118a00bf854480d1200d302af0034c043400d300610034c130c00d30a6901a240186097e0061808781e1200670477016b40046126e0011849d800460006001180ac8004602ae0011822480046089a0011804080046007e001180c480046110e001184b780046075a00118008800ce078600338239800ce12ce00338167800ce05ae003382df800ce0bda08768008c24dc00230adf0008c24e40023093b0008c00fc002301890008c25bc002303ad0008c000c002304490008c25a4002302890008c0564002301570008c1134002302ad0008c002c0023002b0008c02040023088d0008c221c002302af0008c1d04002309e30008c0ed4002301ed0008c147c0023023d0008c0924002302430008c110c0023053b0008c0524002303cd0008c0f440023056d0008c0044006700170019c20440067084d0019c00cc00c306c30030c125400c305ed0521400ce126e0033849d800ce1272003380c4800ce12de00338446800ce097e0033824d800ce0cce0033809482122002309390008c24ec002304490008c1134002302ad0008c221c002302e90008c1db4002307850008c0b9c0023084701714002e15be000b849d8002e1272000b849b8002e0056000b80408002e007e000b80c48002e111a000b84438002e0522000b80018002e055e000b80f18002e03be000b80f08002e001600118174800460f0a001181758004605820011825f8004609aa0011852f800460e9a0011853a800460986001181738004605e20011848a80046068a001180338004600660011804280046148e001180088018612de006184588018600c20069820d801a607fa00698311801a6094200698405801a614f200698176801a60252006982c6801a610fa00698154801a6041a00698231801a60822006980d3813ea00c306290030c0f7400c301bd0399400ce126e00338001800ce110e00338015800ce007e003380f0800ce010200338005800ce0582003383a6800ce00ce00338157800ce14be00338148800ce03120033853a800ce122a00338019801860836006183148018607ba00618030801a6037a07328030c24dc00c302c10030c1d3400c301890030c22c400c3006104bb400ce126e0033849c800ce15be00338001800ce110e00338015800ce007e003380f0800ce010200338005800ce0582003383a6800ce00ce003383c2800ce097e00338261800ce068a00338157800ce14be00338148800ce03120033853a800ce122a00338178800ce05ce003383b6800ce05d20033814d800ce111a003381fe800ce02b200338250800ce0c1200338034800ce0886003380e7800ce07c6003380e9800ce03920033816e800ce05de00338170800ce01c600338085800ce118a00338092800ce025a00338091800ce11a6003384e7800ce0332003383be800ce096a0033825e800ce06da0033846c800ce051a00338019802fe0ade04908034c2b7c00d309390034c09fc00d302c10034c1db400d301490034c051c00d302df0034c124c00d30a4d0034c117400d300ff0034c0d4400d3012104614019e0a7e006782958019e00ca006781ee8019e0e82006780a38110a00c309370030c24e400c307470030c08a400c302330030c0a4400c301890030c0b0400c3074d0030c29d400c301e10030c077c00c301e30030c223400c308870030c060c00c300610033c019c00d3079f0034c1d8400d3016f0034c16c400d307410034c10840f69) (ReplayFast.packedGroup 3 0x9800b8002600ee000983a08002604e60009815380026055a0009824a800260922000980048024e0ed6009385328024e1492009380c18024e0cd60093813a8024e0b12009381a981662001309390004c2b7c0013093b0004c005c001300970004c130c001304bf0004c1c8c001304950004c01dc0013028d0004c17b4001307c50004c191c001309d50004c239c001308670004c16440013058d0004c2464001308c70004c2314001304e30004c13a4001303470004c1354001300930004c027c0013058b0004c1ae400130009005bc1eac016f098b005bc05dc00c10093849d8024e126e0093849c8024e15be009381a48024e0bda009385728024e0cde009382cf8024e0e52009381c48024e0856))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7410004c09cc001306290004c0a9c001302830004c0ab4001301890004c0abc001300170004c0024012704270049c1b0c0127048b0049c12fc012704c30049c0d14012706310049c23ec0127000f0049c2adc012705910049c04a4012701410049c2314012702b10049c0dec012707470049c1ffc0127096f0049c211409350009856f800261276) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9370004c2b7c0013003f0004c2234001300810004c000c001300110004c01a40013044d0004c1124001300770004c221c0013002b0004c11040013041b0004c0ef40013) (ReplayFast.packedGroup 0 0x1309390004c24ec0013))))))
def a10 : List (Nat × Nat) := [(4,0xaf05582380fe06102080c003c011), (5,0x17a0af030810406001e), (8,0x5782ac12e08e030810406001e), (25,0x4001bc0c105f02f01680b004f825c11c084), (48,0x197819c0ba04802000fe07d02f013c060020), (51,0x6f02f817a0b4050027c11c084), (52,0x37815e096047018408201e), (59,0x1fc0ce0480214100061), (75,0x1a74afc0ce04802000fe06102f00c0040011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c10005c01dc001702b30005c0b34001702bd0005c09ac0017069b0005c02ec001702d30005c0794001700d70005c107405890009849b8002612720009856f800260016000980158002601020009801f8002603120009844680026110e0009800180026055e000980048003e1162000f84bb8003e0462000f811a8003e046e000f81198003e045a000f81178003e0452000f81118003e0e8e000f848a8003e00ee000f82208003e03da000f814c8003e12c6000f80168003e0032000f83a08003e075a000f81d88003e02de000f80b48003e00d2000f82c08003e0836000f81fd8003e0ada000f81418003e001e00118174800460eda001183c28004605e2001181738004605be0011816d8004605c60011824880046097e0011842f8004601b2001182618004605da001181a28004603720011828a800460cc20011831880046088600118203800460812001183008004605de0011804f800460136001181ef8004607b60011829c800460a1200118084800460bc20a0c8007c24e4001f09370007c00fc001f00030007c221c001f002b0007c0624001f00090007c25dc001f08b10007c08a4001f088d0007c0204001f022d0007c08bc001f00770007c002c001f02350007c1104001f01ed0007c00b4001f00190007c0a9c001f09630007c1d1c001f02b10007c0abc001f09150007c08cc001f02370007c005c001f000f0008c0044010d0019822080066072e00198032800660032009381fe8024e0886009380a98106a010f093b0043c2b7c010f09390043c221c010f02af0043c1d04010f04910043c09cc010f03ad0043c0ec4010f01690043c1254010f06a10043c1604010f04270043c1b0c010f048b0043c15b4010f04bf0043c239c010f048d0043c130c010f030f0043c1b440b9d002d849b800b61272002d801f800b60056002d8001800b6111a002d8040800b60312002d8458800b6045a002d8117800b600ee002d8220800b60452002d811a800b612ee002d8443800b6005a008783a08021e075a008780348021e0c52041a8016c1104005b03970016c1ed4005b06270016c00640b7d0011801f800460056001180018004608820011844380046054e00118008800b6072e002d8032800b607fa002d800c800b60836002d80a98110a003301b5000cc06bc12d90011849c80046126e0011849d8004601020011801f8004603120011844680046052200118001800460e82001182488004604e60011824a800460d42001184c980046084e001183618004606de0011825f800460986001181a28004608b6001181a38004613f20011826880046156e001180a081642001f09390007c24dc001f0adf0007c005c001f003f0007c0624001f00090007c25dc001f00810007c002c001f08870007c22c4001f02350007c00ac001f00030007c2234001f022d0007c08bc001f00770007c1104001f01ed0007c258c001f02990007c0abc001f09150007c1d1c001f02230007c08cc001f02370007c08c4001f02770007c1d04001f03ad0007c0ec4001f01690007c01a4001f05810007c106c001f056d0007c18a4001f060f0007c0044001f000f000cc0d4c00330073000cc1dac00330309000cc0ca400330a49052d40046126a0011849d8004615be0011849c8004604ee0011800b80046055e00118008800660032002d82fc800b60b22002d82c6800b60556002d83d8800b6010e002d8368800b611a6002d8261800b60eea002d81b4800b6015e0926800cc24dc00330adf000cc24ec003300c1000cc032c0033058b000cc0d5c0033059b040940046127600118284800460a86001182058004604f2001181ed8004612fa001182c5800460a9e0011806080046055605908004c24e400130adf0004c24ec001309370004c002c0013002b0004c02040013003f0004c2234001308870004c000c0013028d0004c0044001300690004c0ab40013044d0004c1124001300770004c11040013041b0004c0a0c001306290004c0ef4001309650004c00240033072d000cc1344003302f1000cc0cf400330337000cc27e400330017000cc0d1c0033045b000cc0d14003304c3000cc12fc003306c3000cc1254003305ed000cc1244003307c5000cc27540033009b000cc16440033032d000cc1ea4003302ab000cc02cc00330319000cc0d0c0033021f000cc09bc0a410009849b8002612720009856f8002612760009801f80026111a00098040800260006000980088002600d2000982268002608920009803b80026110e000980158002608820009820d80026077a000983a08002612ca000983148002605060009815680026051a000980058002603120009815780026001200198174800660eda001983c28006605d6001981738006609220019825f8006609aa0019826180066068a001983188006601360019801680066033200198041800660efa0019825a80066097a001980498006612de001984ca8006602d20019824d8006605b60019842480066023a0019809180066024e001982cd8006606a60019800c802de05ba00b780bb802de098200b78088823220033001902d24027e0556009f80598027e0a4202ee8049c24dc012709390049c2b7c012704bf0049c0ef4012707410049c1124012706290049c18b4012702a70049c0a0c012704410049c0ab4012701890049c2234012708870049c08c4012702350049c08dc012701830049c07b40127066b0049c0f54012704430049c0554012703df0049c0f6c012704c10049c14ec012701110049c198c012709b10462400b61272002d849b800b61276002d856f800b6097e002d8261800b6068a002d801f800b6111a002d8523800b6110a002d8049800b60462002d83a3800b6103e002d8158800b60252002d8463800b6005a08c48049c24e40127093b0049c24dc012704bf0049c130c012703450049c0a9c0127003f0049c06240127088d0049c000c012702af0049c25bc012709950049c05cc0127049b0049c2124012701290049c16440127081f0049c1d440cc5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9d68005c24dc001709390005c2b7c001709f30005c06240017088d0005c221c001702e90005c1e14001704970005c0b04001704bf0005c2a8c001704b10005c110400170a6f0005c28ac001704c30005c12f40017077b0005c219400170a8f0005c0ab4001702350005c09bc001702710005c0d14001704b90005c0bc40017008b0005c0bbc001702ed0005c0b74001709d70005c035c001704330005c038c14150009849c8002601020009801f800260016000980048003e00a6000f80258003e009e000f816e8003e0d9202da8005c24dc001709390005c00ac001700810005c00fc001701890005c2234001700030005c0abc0017074d0005c050c0017039d0005c0e640017069d0005c1cc40017) (ReplayFast.packedGroup 2 0x8c24e40023093b0008c2b7c002303450008c1dac002304c30008c12fc00230a350008c1b0c0023010d0008c1254002305ed0008c038c002309ff03824003e1272000f849d8003e15be000f822d8003e068e000f84fc8003e098e000f80718003e13f6000f85058003e0bf2))))
def a11 : List (Nat × Nat) := [(4,0x57818408201e), (5,0x6082d015e09f0480238080010), (7,0x1ac41f808003f81e40e4068030817806002d), (8,0x35803f019c09004001fc0d006101800b4052011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x518220801460cfe005184a1801460366005182bb801460266005183a4801460f2e00518244801460a4e00518026801460d0a005182b3801460bd20051811d80146048a0051825f801460efe005182a7801460986005182fb80146068a0051824f801461412005184fd82242009f09370027c24e4009f093b0027c2b7c009f003f0027c064c009f00090027c1c5c009f00490027c0abc009f00030027c0044009f07410027c0e9c009f03a10027c0ea4009f01db0027c09ac009f044d0027c1d54009f07590027c09ec009f09bb0027c14bc009f01330027c005c009f004b0027c0134009f04bf0027c130c009f03450027c127c009f002d0027c1f64009f05d10027c1254009f08f10359401361272004d856f801361276004d8024801360d86004d83d580136092a004d847781242009709370025c11340097086f0025c1d2400970a0f0025c1e5c009705670025c1894009706150025c1814009706390025c0f6c009703dd0025c104c0a85002d849b800b61276002d849c800b615be002d8004800b60e2e002d8024800b6055e002d801f800b60006002d8008800b60e82002d8139800b604d6002d83aa800b60eb2002d813d800b60fa6002d8393800b6097e002d8261800b6068a002d838f800b608b6002d831a800b60ba6002d8475800b6068e002d826a800b6119e002d8354800b60692002d84fc800b60946002d8056800b60b1a002d8065800b613f6002d82cd800b6089e002d84f0800b6071a002d801e800b6011a002d8545800b608be002d82a9800b60942002d8507800b6050a0614800cc24dc00330939000cc24ec00330adf000cc0e9c003303a1000cc0ea400330273000cc00fc00330003000cc076c0033026b000cc1134003302af000cc002400330011000cc1d5400330759000cc09ec00330717000cc0acc003300e7000cc034c003300d9000cc0354003300cd000cc0064005b002d0025c10dc009705270025c0fbc009701b70025c06d4009704410025c0ccc009704a30025c0ce4009704430025c14bc009709f90025c2ac40097061f0025c0554009703470025c2404009703230025c19b4009709110025c0264009701130025c26b40b35002d849c800b60bbe002d8015800b6050e002d800b82702005709370015c2b7c005709390015c24ec005700d90015c0c2c005703090015c0abc005704670015c12fc005704c30015c0d14005706790015c12640057077d0015c03ac005707170015c0124005707d50015c1b44005704950015c166400570aa10015c001c0057035f021440066126e0019849c8006603b60019813580066089a0019811c80066032600198342800660ace001982ef8006608ce0019812d8006604b20019824d8006610d600198312800660982001984ed8006603d20aca8008c24e4002309370008c0e4c002303950008c1a740023094d0008c2624002302c10008c14f40023000f0008c0b34002307310008c03640023019301624003e126e000f834e8003e0566000f834d8003e03f6068c8005c24d4001709390005c24dc001707a10005c12fc001704c30005c0d140017045b0005c0d1c001703490005c27b4001703cb0005c1b340017044d0005c0acc00170a1b0005c09a4001704030005c1fbc001702cd0005c07ec0d190009849b8002612760009849c8002600060009801f80026055e0009844680026031200098040800260012000b84f98002e0016000f83a68003e0286000f83d08003e0e62000f803b8003e059e000f825f8003e059a000f81358003e045a000f850d8003e0986000f837e8003e10c203448005c24dc001709390005c0024001709f30005c00ac001700810005c00fc001701890005c000c001702af0005c002c001f00110007c003c00330051000cc013400330695000cc0c1c00330a2b000cc08d401150011849b8004613e6001180c480046002200198239800660f420019834580066092a0019852c8006605ae0019813580066045a0a288008c24dc002301890008c1104151d000f849c8003e126e000f801f8003e0006000f80408003e0056000f80048003e0016000f84f98003e111a000f84438003e001e001181628004608ce0011852f8004608820011853780046097e001185518004610ca001181568004609860011825e800461542001181878004609720011804b800460ef6047c8007c24dc001f09390007c00fc001f00030007c0204001f002b0007c0024001f000b0007c18dc001f04d50007c27cc001f01890007c2234001f08870007c0044001f04410007c29bc001f0a2b0007c003c00330865000cc0ab400330235000cc022c0033093b000cc24e400330317000cc1eac00330505000cc0c6400330885000cc12fc0033034502614004612720011849b80046007e0011800180046010200118015800460012001180058004603120011844680046055e00118239800460f420011834e800460e620011824a8004601ae001181668004605a60011834d8004605ae0011803b8004614b20011822480046128a001181178004603e605468007c24dc001f09390007c2b7c001f003f0007c000c001f00810007c00ac001f00090007c002c001f09f30007c18dc001f01890007c2234001f08870007c297c001f04410007c29bc001f0a2b0007c2194001f02ad0007c0924001f02350007c09bc001f02710007c25bc001f08b10007c003c002304d10008c0cdc002303430008c0d04002309f90008c038c002300d70008c0d1c002309ff0008c28240023045b0008c0d14002304c30008c12fc00230a350008c1b0c15c9000f849c8003e15be000f849b8003e051a000f81568003e001e00118073800460bbe001182308004601ae001180678004609460011819980046067e001185588004613f20011808380046068e001184628004613520011822d8004605420011804c80046012a001181a2800461202001183bb8004609860011830c800460cb20011851a8004615ae00608007c0044001f045b0007c003c00330347000cc128c13f1) (ReplayFast.packedGroup 3 0xc1001ec0314007b09fb001ec1b7c007b058b001ec233c007b003d01834014612760051849c8014615be0051824f80146068a0051800b8014602660051802480146055e0051835980146112200518368801460e3e005182e98014614120051836f80146119e0051801e80c1a009f09370027c0abc009f003f0027c000c009f00090027c0044009f07410027c0064009f03a10027c0ea4009f01930027c0144009f004f0029c06dc00a7020f029340146126a0051849b8014612720051849d8014615be0051801f80146032600518004801460e2e0051802480146055e00518001801460022005183a0801460742005181d48014603b60051813580146089a005183aa801460eb20051813d80146050e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51815780146007e00518008801460eaa0051813d80146097e0051826180146068a0051824f8014607ca0051846980146007a005180e680146038e005182d8801460ac20051824d8014600be0051802e80146061600518550801460da20051833c80146092a07d0801ec24e4007b093b001ec2b7c007b0017001ec04cc007b0049001ec0144007b) (ReplayFast.packedGroup 1 0x146126e0051849c8014612760051856f8014605360051800b80146026600518004801460e2e0051802480146074e005181d4801460006))))
def a12 : List (Nat × Nat) := [(4,0x2bc0c201e), (5,0x8003fc1c00cf059827c10a069), (7,0x3fc1c00cf064830410a011), (8,0x1c00c1057027c11e085), (12,0xff064023c10e069030812403c011), (21,0x19c0ae05402400d2061024808002200e), (22,0x1fe0f804d823c11408003401840bc04f024808003c011), (30,0x1a7419c0ac05401a00c204902080bc02200e), (37,0x4001fe0be05802b41520a604f826c114088), (38,0x6220560240114084017808002200e), (39,0xff06402a411e08a030812403c011), (40,0x62305f02f41700a8047821c0d0061024810403c011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51846580146009e005180ed80146089a00518297801460022005182498014600460051801a80146003e005181448014604d6005183aa801460d0a005182bf8014610d600518028801a600d20077824f801de061200778190801de063a00778261801de13760077833d801de14220077843680c5200d3093b0034c24e400d30adf0034c012400d300bd042a40146126e005183118014604d6005183d68014608a20051850880146035a005181058149a009f09370027c24ec009f09390027c2b7c009f02af0027c00fc009f00030027c0024009f00190027c0e5c009f03b70027c00bc009f01db0027c1134009f052f0027c0044009f04930027c1c5c009f00230027c00d4009f001f0027c0124009f026b0027c1d54009f027b0027c08e4009f01930027c1a14009f03090027c15fc009f08550027c02f40f590035849c800d6126e0035801f800d60006003580ed800d604d60035800b800d61076003584f9800d60936003580cf800d6034a003580a8800d60aae0035811c818ba005f093b0017c2b7c005f09370017c076c005f026b0017c1134005f00110017c1d54005f07590017c09ec005f07170017c1db4005f04970017c29ec005f02e70017c0b8c005f04930017c1f64005f04410017c0244005f052f0017c167c005f00a30017c00b4005f08cb0017c0a24005f001f0017c008c005f02db0017c0b7c005f01930017c2844005f01490017c06b4005f020b0017c25cc0a4d002d849b800b6126a002d856f800b61272002d8074800b601de002d807681b120033093b000cc24dc00330935000cc2b7c00330939000cc00fc00330003000cc076c0033026b000cc1134003302af000cc002400330011000cc1d5400330759000cc09ec00330717000cc1d04003303a9000cc0e84003303a7000cc0064005b02e90016c1db4005b07850016c125c005b0a7b0016c0b9c005b02e30016c1244005b04bf0016c1f64005b04410016c130c005b052f0016c0d14005b064d0016c028c005b002d0017c03a4005f00ef0017c03b40d89002d856f800b6126e002d83c2800b6097e002d8261800b6068a002d822d800b6068e002d81a4800b605d6002d826a800b603b6002d8135800b6119e002d8465800b6005e002d801c800b6006a002d816e800b60982002d80c7800b60096002d83cd800b605b6002d80108117a0033093b000cc24e400330adf000cc000c003302af000cc00fc00330009000cc004400330755000cc09ec00330717000cc0124003300190016c0cac005b048d0016c1dd4005b03290016c1274005b04950016c0d14005b0a350016c19e410a90019849c80066126e0019815780066007e0019800180066001200198008800660e82001981d38006603b60019813580066089a001983ac8006604f60019838b800660032002d8027800b6005a0051811c80146031e005182b38014600d200518297801460b5e00518028801de002e0077841d801de13e600778555801de0382048e8028c24dc00a300030028c113400a3003f0028c09ac00a301db0028c0abc00a300090028c004400a307410028c0e9c00a3052f0028c16bc00a306850028c1d5400a307590028c09ec00a307170028c013400a30051003bc2aac00ef071b04f9401a6126e006980c7801a6050e00698220801a603d20069855580132005b09370016c24d4005b09390016c24ec005b0adf0016c013c005b02af0016c00fc005b00030016c0024005b00110016c1d04005b00190016c1c5c005b00490016c076c005b026b0016c1134005b07550016c1d64005b027b0016c00b400d302870034c110400d302950034c19fc00d301330034c014400d307db0034c014c00d300610034c109c00d306b30034c125411e10061856f8018612720061824f80186068a0061838b80186009200618157801860da20061833c801860dbe006183ea8018615420494802fc2b7c00bf0939002fc0abc00bf0723002fc19e40fa50053849c8014e0092005382618014e0f320053825f8119a00a3003d0028c013400a304c3025f400b6126e002d849a800b6055e002d801f800b60006002d8004800b60022002d83a0800b6074e002d80ed800b604d6002d8226800b60a5e002d80168014613e60051833f801460a1e005184e1801460376005181ee801460ac60051844582222005b09370016c24e4005b0adf0016c014c005b00030016c00fc005b01db0016c0abc005b00090016c0044005b07410016c0e9c005b044d0016c14bc005b004f0016c0064005b07170016c0124005b03ab0016c09ac005b07550016c09ec005b01330016c005c005b00510016c0a64005b005f0016c0184005b02b70016c01a4005b08cf0016c232c005b002d003bc173c00ef0021003bc007400ef0103003bc27fc00ef00770040c10d40103038d0040c2844010304a30040c0ce414750077856f801de127200778024801de0f320077818f81b42005b09390016c005c005b01330016c000c005b02af0016c00fc005b00090016c0044005b07550016c0c2c005b04670016c0c24005b04bf0016c00b400ef04c3003bc174406890069849c801a6020a00698020801a6086a0069836f80c3200cb06150032c098400cb03c10283401860ae6006183128147200bf03d702784014e12720053849b8014e00060053801f8014e03b6005381578014e0012005380088014e0e82005381d38014e089a005382978014e0756005381358014e1382005380288014e0372005380ef8014e0fbe005382218014e07be0053830f8014e02aa0053812c8014e0ae6005382988014e0a3a005381318014e0462005381108014e084606048028c2b7c00a309370028c24e400a300170028c04cc00a3004f0028c0abc00a3003f0028c000c00a300090028c004400a307410028c006400a307170028c012400a303a70028c0ea400a301db0028c09ac00a307550028c1d6400a3027b0028c07b400a300510029c1c8c00a704670029c013400a705cf0029c073400a701c70029c1b4400a705b10029c15840f31) (ReplayFast.packedGroup 3 0x7750034c0ca400d30ae50034c17440689005181e6825ca009f09370027c24ec009f0adf0027c24e4009f00090027c1c5c009f02af0027c00fc009f00030027c0064009f03970027c0edc009f002f0027c0124009f027b0027c232c009f004f0028c004400a304930028c0d3400a301db0028c113400a3052f0028c008c00a300350028c166400a308f10028c007c00a302890028c09ac00a307550028c014400d302370034c08cc00d302250034c1c8400d301330034c1acc00d306d10034c130c00d304bf0034c1dcc00d304670034c06b40a4d0051856f8014612720051849b8014600120051838b80146055e0051801f8014600060051800c80146072e005181db80146005e005180248014604f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1800c80006072e000180ed80006076e00018226800060a5e000180288000604fe0001838b80006005e00018024800060eaa0001813d80006092600018027800060082000180518000600d20001851a80006006a0001826180006093a0001801180006093e00018000801de012208dc8034c24ec00d305990034c000400d3032b0034c123400d3) (ReplayFast.packedGroup 0 0x1849c8000615be0001800180006055e0001801f80006001200018008800060eb2))))
def a13 : List (Nat × Nat) := [(0,0x2aa03fc1900b4050023c0c201e), (12,0x1fe0c804782280c201e), (22,0x4001820ae0500240108031), (23,0x1fe0e0064030415c09f04d023c10c010), (40,0xc804b8240112086), (41,0xd380c805b02a00d0041017808002200e), (47,0x6b1311033812006102780c005e020), (48,0x69d06702b815009004001840a804901a008002200e), (50,0x1fe0f807b835c1740b905a02a013608a), (52,0x5382200ce06402400c2030010004401c007)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8025800f60e7e003d8189800f6080a0a40801ac24dc006b0adf001ac24e4006b0289001ac1104006b0193001ac0124006b01db001ac09ac006b044d001ac1d54006b0759001ac09ec006b08cf001ac00d4007b0493001ec10ec007b0397001ec0e84007b03a7001ec0d54007b052f001ec1c7c007b004b001ec130c007b04bf0026400d612760035849b800d615be0035849c800d6088200358024800d603b600358135800d6089a003583aa800d604f6003581a5800d60046003581a6800d60922003582cc800d6076e00358368800d60a5e00358261800d6097e003583b9800d61422003584e2800d610da00358358800d60cf607aa8017c24dc005f093b0017c24e4005f0adf0017c0844005f01930017c1c5c005f00490017c0044005f07550017c1d64005f027b0017c06cc005f00190017c09d4005f03a10017c1664005f04930017c0104005f06d10017c232c005f04c30015c12fc005709390015c24ec00570adf0015c24dc0057063b0015c1dec005700490015c09ac005709170015c1a0400570a1103b940066126e001980c98006604d60019835e80066000e001983a4800661422001982e581a12000309370000c24d400030adf0000c24e40003003f0000c000c000301db0000c09ac000302af0000c0024000300110000c1d54000307590000c09ec000307170000c0064000303970000c0edc0003002f0000c0124000300010015c0a1c005704410015c056c0057063b0015c25cc0057077b0015c00ac006b04bb001ac1b0c006b0495001ac124c006b00a1001ac01a4006b0041001ac232c006b0289001ac007c006b0023001ac12e4006b0193001ac001c006b0577001ac19fc006b0a11001ac285c006b067b0188400ae126e002b849d800ae15be002b849c800ae0006002b8157800ae007e002b8004800ae0022002b83ac800ae0032002b81cb800ae0002002b80ad800ae12e6002b8220800ae052a002b8143800ae0e2e002b81db800ae005e002b8024800ae04d6002b83aa800ae04f6002b825f800ae1556002b8261800ae093a002b8099800ae068a002b824f800ae002a002b8030800ae0da2002b833c800ae0ba6002b8003800ae0fa2002b8465800ae141e002b824a800ae0512002b8260800ae082a002b82bb800ae0cf6002b825b81df2002b0939000ac24ec002b0adf000ac1c5c002b0049000ac109c002b06b3000ac125411e10001815780006007e000180018000600120001800c80006072e000181db80006005e00018008800060eb20001800080056002a002b844f820ea002b0937000ac24d4002b093b000ac2b7c002b0939000ac0004002b03c5000ac000c002b02af000ac00fc002b0009000ac0044002b0759000ac0064002b0397000ac076c002b03b7000ac1134002b052f000ac0144002b0717000ac00bc002b0049000ac0ee4002b026b000ac1d54002b027b000ac0054005702970015c10640057057f0015c0fe4005705310015c08c4005702390015c08cc005707490015c216c0057067f0015c1c340057099f0015c20dc005705df0015c12fc005700530015c00f409390015849c80056126e0015856f8005612760015800080056052a0015800180056055e0015801f80056001200158008800560eb20015800c80056072e001580ed80056076e00158226800560a5e00158028800560e2e00158017800560092001581358005604f60015800a800ae0986002b825f800ae0ee6002b8508800ae1446002b8003800ae114e08a4800ac24e4002b0937000ac0004002b0003000ac0abc002b003f000ac0024002b0011000ac1d64002b0019000ac0e5c002b01db000ac0edc002b044d000ac14bc002b0051000ac1c5c002b002f000ac0124002b026b000ac1d54002b027b000ac0d14002b049f000ac017c002b04bf000ac2aac002b049b000ac1274002b0a11000ac288c002b08a7000ac001c002b002b001e4001e126e000780c98001e0416070c8000c24dc00030adf0000c24ec000300030000c00fc000301db0000c0064000303b70000c11340003052f0000c09fc000302af0000c0024000303970000c00bc0003026b0000c0044000307550000c09ec000300010003c1254000f04270003c1b0c000f048b0003c1234000f07d90003c12fc000f04c30003c0d14000f045b0003c18d4000f03470003c27e4000f00130003c001c002b049b000ac0544002b04a1000ac0234002b00a7000ac167c002b09ab000ac032c002b02b7000ac1774002b051d000ac181c098d0007849c8001e12760007856f8001e055e0007801f8001e0006000780048001e0032000781cb8001e076e000780178001e00020007824a8001e0026000783618001e097e000782618001e068a000782468001e0022000783aa8001e0916000782138001e03b6000782268001e0a5e0007838b8001e0092000781dc8001e04ee0007813d8001e052e0007800a8001e0266000783718001e0ba6000781f28001e1196000781448001e004600078003800d600ba00358469800d6053600358038800d608e204c08003c2b7c000f093b0003c24e4000f09370003c0024000f07170003c0124000f027b0003c000c000f02af0003c00fc000f00110003c1d54000f01330003c1b44000f05990003c001c006b071f001ac0d14006b0635001ac116c006b0347001ac27e4006b0759001ac0184006b06a3001ac0a14006b0365001ac110c006b08d3001ac06d4006b03d1001ac018c006b080f02514005612720015849b80056055e0015801f80056000600158004800560032001581cb80056076e001580178005600020015824a8005600260015836180056097e0015826180056068a0015831a8005608b6001581a38005613f20015824680056084e001581dc8005603b600158135800560022001583aa800560eb20015813d8005613e60015855180056091e001582bd80056098e001580988005600c2001580c9826ea002706c30009c005c002700150009c004c006b0aa3001ac10a4006b04bd001ac12d40ef9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4f820c8013e0816004f81ff8013e07f20548801ec2b7c007b093b001ec24e4007b0937001ec0124007b027b001ec1664007b0275001ec1104007b0495001ec064c007b01db001ec09ac007b044d001ec1d64007b0493001ec10ec007b0397001ec0ea4007b03ab001ec0e9c007b0655001ec23bc007b042d001ec14bc007b02bf001ec012c007b073f001ec0c4c007b04050520400d612720035849b800d615be0035849d800d608820035824a800d6032600358024800d603b600358135800d6089a003583ac800d604f600358144800d6006a003d8020800f60b32003d813a800f6069a003d8216800f60926003d821d800f6057e003d81cb800f60756003d81d3800f60caa003d8477800f60a5e) (ReplayFast.packedGroup 2 0xbb0937002ec24e400bb0211002ec064c00bb01db002ec09ac00bb0403002ec291400bb04ed002ec054400bb01ad002ec069c00bb041d002ec18bc00bb040b002ec08dc0a89004f849c8013e126e004f81088013e0326004f82168013e0a4e004f815f8013e035a004f80da8013e0e7e))))
def a14 : List (Nat × Nat) := [(0,0xff064023c0c201e), (3,0xe506082d4152088), (9,0x57f05a0184042011), (10,0x15c0800308154040011), (12,0xff064830416a0ae054827c11e088), (21,0x32f155025c0ff07403041700b5058027c12002f0138080022007), (23,0xaa80ff07003241820b505702a413e08f0400150040011), (26,0x57e07f83801920c105a02a413e08f04202000a8041017809c040011), (30,0x15f82200ff06483041680a904f823c1080410178080022006), (39,0x1920c105a02b01520a604b822010c041), (46,0x7f839419c0c906082b81520a704f825c110086)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cd001dc063c0077028f001dc0a5400770009001dc1c5c00770049001dc000c007702af001dc004400770755001dc1d640077027b001dc0d140077049f001dc19e4007705d3001dc2154007707d7001dc232c00770495001dc007415410029849d800a612720029856f800a6052a00298024800a6055e00298452800a6097e00298261800a6068a0029824f800a60da20029838f800a60cf2002982e9800a607ca002982cc800a610aa00298467800a611960029824a800a6082a00298550800a60efa00298014800ee096e003b801d8234a007b0937001ec24ec007b0adf001ec24e4007b0019001ec0024007b0717001ec0124007b0001001ec00fc007b0003001ec076c007b026b001ec1134007b02af001ec0044007b0755001ec1d64007b027b001ec1104007b0035001ec04cc007b0015001ec00f400c300690030c284400c304030030c01c400c30061003bc08dc00ef01ff003bc1a1400ef05af003bc26e400ef052f003bc052400ef01a3003bc110c00ef01ed003bc0a6c00ef01cf003bc01dc0103000d0040c0d140103049f0040c1b44010305d30040c0f940103005f0040c1664010308cb0040c234c010304c10040c00a40103067b0183400360986000d83bb80036097e000d800681eaa00ef093b003bc2b7c00ef0939003bc012400ef058b003bc1c7c00ef0041003bc130c00ef04bf003bc1ac400ef067b03d5401c60eaa007181d5801c6148a007183a0801c6076e052e8030c24dc00c3026b0030c284400c304690030c101400c300110030c00f400c301db0030c113400c307550030c1d6400c300710030c0e8400c303a70030c290400c305450030c14bc00c304870030401c6126e00718135801c6142200718234801c603b600718226801c60eb2007183a0801c6076e00718297801c60292007180a8801c612ea007182a2801c60ada00718203801c609ee0071812d801c6036205228034c24e400d309370034c004400d304410034c00f400d301db0034c113400d307550034c1d6400d300690038c08c400e302370038c08cc00e307490038c089400e302210038c018400e3052f0038c0e9c00e30a450038c01c400ef03cd003bc0f440ad9007184ba801c60832007181fc815b200c3027b0030c1c5c00c303b70030c1d0400c303a10030c0eac00c30a410030c151400c300610038c102c00e300630038c0f6c10e90069849b801a6002200698220801a6007a006980ed801a604d600698226801a60eaa006983ac801a60d0a006982b3801a6009e006981db801a60c4a0069812c801a600d200718234801c6141e00718032801c60c2a007181ee807b200d309390034c24dc00d303b70034c1d0400d303a10034c189400d303f70034c07d400d3027b0034c1c5c00d3005d0034c152400d305d50034c08fc00d301ff0034c102c00d304050034c018400d300630034c0f6c10e9006382b58018e0a1a006380de813fa00c30adf0030c24e400c3093b0030c013400c304bf0030c130c00c304c50030c1b4400c306650030c22ac060d004f849b8013e04d6004f80ed8013e0d0a004f802780186089a006184ed801860a5e006182bf80186148a0061820c801860c560061827e801860f76006180dc80186079a006181e8801860e7a006182a480186080e05348027c1134009f05670027c100c009f040d0027c0974009f040f0027c1894009f09db0027c14bc009f04190027c0f34009f03d102ea400f61272003d849b800f603b6003d8135800f6089a003d83aa800f60eb2003d811c800f6048e003d8126800f60d0a003d82b3800f6007a004f802e8013e13b6004f82978013e0afe004f80278018608320061820180186081e006181e68018607a205d4802ec0edc00bb0625002ec1d0400bb01f5002ec0fdc00bb03a102b64013e089a004f84ed8013e0a5e004f82bf8013e148a004f820c8013e079a004f81e8815b2007b0939001ec24dc007b01db001ec1134007b026b001ec08e4007b0567001ec1a14007b024d001ec2844007b05af001ec0984007b06b7001ec096c007b09db001ec14bc007b05ff001ec13d4007b0617001ec0524007b0659001ec25d4007b04f7023c400d612720035849b800d603b600358135800d6089a003584f9800d6143e00358201800d6006a003d811c800f60d0a003d82f8800f60e36003d82d781c62006b0937001ac24e4006b044d001ac076c006b026b001ac27cc006b0a1f001ac100c006b0557001ac1c84006b0237001ac1a14006b01a1038d40066126e0019849a80066007e001980018006603b60019813580066055e00198004800660022001980c98006600320035833f800d6088209ba800cc2b7c0033093b000cc24dc00330939000cc000400330211000cc00fc00330193000cc0a2c00330009000cc1c5c00330049000cc0a7c00330003000cc0abc00330011000cc1d540033027b000cc04cc00330015000cc00bc003304b1000cc1b0c0033048b000cc1f640033077b000cc12fc003304c3000cc0d14003306d1000cc1c7c003305d3000cc0f9400330599000cc09e4003308eb000cc233c003308cb000cc09d40033034d000cc0a3400330289000cc0064006b06a9001ac1ab4006b0527001ac152c006b0299001ac077c006b035b001ac0d74006b0361001ac234c006b04bd001ac1634006b003b001ac032c006b04b3001ac154c006b044f001ac21bc006b0543001ac0a8c006b029d001ac08fc006b095f02a2400be1272002f856f800be1276002f849b800be0422002f80c9800be0e2e002f8024800be03b6002f8226800be0022002f83aa800be04f6002f824a800be005e00358220800d6006a003d8465800f60082003d82cc800f60b16003d813a800f604f2003d801e8013e0696004f81398013e0922004f81dc8013e076e004f82978013e00ba004f82938013e009e006180d680186036a006180ef8018610de006182a1801860832006183a4801860e96006181ff8197200bb0937002ec09ac00bb005d0030c1d2400c30a110030c172c0d09) (ReplayFast.packedGroup 4 0x21849c8008612760021849b8008615be0021800c8008600060021815780086007e00218004800860022002183ac800860e2e0021813d8008604d6002183b68008605d60021826a8008605d2002183aa8008605ce002183c280086097e0021826180086068a0021853d8008608820021801a800860266002182e980086005a002184678008611960021822d80086068e002181a480086003e0021816d80086092e002183ec80086105200218065800860b1a002181448008603b60021822680086035a002184d18008614e2055a800fc24e4003f0adf000fc1fac003f001d000fc0084003f001f001cc285c0073043b001cc00e408bd0019849b8006612720019801f8006604d60019800180066055e00198004800660022001983aa800660eb20019838b8006600920019800c800ee007a003b8020800ee0986003b81a2800ee093e003b802f800ee1556003b8099800ee002a003b849c800ee0012003b838b800ee0006003b8157800ee007e003b8008800ee0eb2003b83aa800ee0092003b8020800ee0986003b81a2800ee093e003b802f800ee1556003b8099800ee04f6003b801d800a2008309390020c2b7c008300490020c09ec008304bf0020c12ec008306c30020c119c008304b50020c12540083077d0020c0014008300410030c232c00c307eb0030c007400c306b10030c288c0ee50005849d800160b320005835f80016000a06e8801dc24dc0077093b001dc24e400770adf001dc00fc0077))
def a15 : List (Nat × Nat) := [(2,0x5a82aa044016a030014808002200e), (6,0x69c06602b002200d), (12,0x1fe08f030808003c011), (15,0x3a11c5caa812e08003fc13e02f01580a404e00e), (16,0x1fe0b7047818404001e), (20,0xce05a82b015009004001840a8041017808002200e), (23,0xafc0ff07003241820ae054827c11e08002a0104040011), (26,0x7f83381820b4057028013e040), (32,0xcbc0c105a82a013e08f04200bc040011), (39,0xff07703381920c105b028013e09a), (46,0x7d83dc1d00d0064826c11e084), (49,0xec07502c015c0ad052026c11808a), (52,0x1fe0e0064830416c0b405702a013e08f0400150040011), (56,0x73037818e0be050027c11e084)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85002dc020c00b70829002dc110400b70497002dc017c00b70a99002dc0ad400b700e1002dc0e1400b70381002dc0b7400b709af002dc063c00b701d1002dc142400b705c9002dc016c00c3073b0030c11b400c302df0030c06dc10c5005f849d8017e126e005f849c8017e15be005f801f8017e0006005f80048017e0e2e005f813d8017e055e005f80088017e0eb2005f83aa8017e0002005f848a8017e0072005f81738017e05e2005f80978017e007a005f83c28017e097e005f82618017e13a2005f801d8017e119e005f81468017e068a005f84968017e05d6005f826a8017e1196005f83b68017e155a005f84638017e0716005f822d8017e068e005f84628017e071e005f83798017e14f6005f81748017e10f2005f80cc8017e0efa005f825a8017e097a005f802e8017e0092005f80428017e0106005f84148017e0882005f824b8017e08c2005f81be8017e06fe005f816d8017e135e005f80c98017e036e005f82e48017e00b6005f82368017e10c602de802ec2b7c00bb0939002ec1db400bb0aad002ec012400bb08c5002ec0ae400bb08c7002ec0adc00bb0785002ec12fc00bb04c3002ec0d1400bb0a7b002ec125c00bb02e9002ec0bbc00bb09d7002ec042c00bb0109002ec037400bb00f3002ec0bb400bb046d002ec18c400bb0a99002ec111c00bb01d5002ec188400bb02b3002ec159400bb01df029140126126e0049856f801260f0a0049825f801260986004981a28012605d2004981378012604e2004981778012613ae02ec801ec24e4007b0937001ec2b7c007b093b001ec000c007b02af001ec00fc007b0009001ec0044007b0759001ec00e4007b0785001ec12fc007b04c3001ec0d14007b045b001ec0d1c007b0001001ec0bc4007b012f001ec0bac007b04d5001ec29ec007b0441001ec1d54007b02e7001ec1db4007b02e9001ec2454007b027b001ec03a4007b00ed001ec00b4007b026f001ec09c4007b02ef001ec0bb4007b09d7001ec04ac007b012d001ec049c007b059f001ec18fc007b0641001ec1bcc007b09d9001ec03c4007b05e3001ec0dd4007b00a902d3400ee1272003b856f800ee13e6003b84f8800ee025e003b824b800ee0eda003b838b800ee155a003b8465800ee0b92003b8463800ee00b6003b8236800ee033a02de801cc24e400730adf001cc0abc00730003001cc00fc00730009001cc004400730755001cc000400730915001cc1d640073027b001cc1c5c00730049001cc005c00730637001cc27c4007309f3001cc006400730021001cc20ec00730a35001cc004c007304c3001cc125400730345001cc127c00730aad001cc116c00730347001cc27e4007304d1001cc04bc007307f7001cc2744007308c7001cc1304007308cb001cc06740073005b024d4008615be0021849c800860e2e0021802480086055e0021848a80086004200398261800e6097e00398361800e60fa60039824a800e6066e003983b5800e6025e006a8010c24e4004303450010c127c0043045b0010c0d1c004309f90010c13440043012f04714005e1272001780998005e002e0021800a8008600420039825f800e60986003981a2800e6093e0039822d800e60c6a0039843c800e6068e00398268827e200430adf0010c24e4004300170010c04cc004307170010c0124004302af0010c2454004306c30010c1f4c004304950010c0cdc0043006b03b54006615be0019849c80066052a001984f88006613e600198555800661466001983f881f4a000300030000c0abc0003003f0000c0024000300110000c1d54000300190000c0a1c000300010010c005c0043083b0010c2aac00690001849b8000612720001856f80006007e0001800480006055e00018001800060022000183ac8000604d60001800c80006050e00018016800060002002180ed800860eaa0021813d800860e2e002183b6800860f0a0021853d8008605d60021817380086097e0021801a8008609aa00218261800860266002180cc80086068a002183be8008608b60021825a80086068e0021825e80086069200218010800e605b600398011800e6119e0039800f8232a00470adf0011c24ec004709370011c24e4004707850011c12fc004704c30011c0d140047045b0011c0d1c004702eb0011c1354004704970011c1f640047076d0011c0ba40047044d0011c028c004701150011c18fc004707150011c17cc004706410011c159c00470a0f0011c1e5c004706f30011c0ae4004702e10011c0bbc004700dd035a4008612720021856f8008612760021849b800860eb2002183c280086097e0021826180086068a002181758008609aa002183aa8008605ce0021824b800860fb2002183b68008605d2002180ed8008604d6002182268008604f600218108800860042002380518008e0b3e002382cd8008e0e2a002382f98008e1266002383428008e0ace002385088008e05ca002380278008e03fe005c8010c24dc00430adf0010c064c004307590010c1e14004304bf0010c130c004303450010c116c004303470010c0bac004304d50010c29ec0043076d0010c09ac0043027b0010c232c004302890010c0084004702df0011c2844004701ad0011c1554004706c70011c27a405b90021856f8008612720021849b8008604f60021846580086051200218467800860eb2002183c2800860eda0021814b800860fca00218011800860d960021816e800860926002183cd800860742086e800cc24ec00330adf000cc24e400330937000cc00fc0033026b000cc000c003302af000cc002400330011000cc1d5400330759000cc09ec00330717000cc0064004302e90010c1db4004307850010c29ec004302eb0010c0b9c004304bf0010c1104004304d50010c130c0043002d0010c00d4004303450010c04cc0043045b0010c174c004303470010c233c004308cb0010c0d24004302890010c007c004302db0010c0084007302df001cc1b2c007307e5001cc008c0073079b001cc0b7400730493001cc0e8410dd) (ReplayFast.packedGroup 3 0x5f81768017e0db2005f80688017e01f2005f807b8017e1532005f816f8017e0f5e005f815a8017e03b2005f80a88017e0a36005f80ef814a200b7093b002dc24dc00b70939002dc2b7c00b7003f002dc000c00b70009002dc1c5c00b7027b002dc0abc00b70011002dc1d6400b70755002dc000400b70915002dc00e400b702e7002dc0bc400b7012f002dc00f400b70785002dc12fc00b704c3002dc274400b7003b002dc233c00b7028d002dc0d1400b7092d002dc0bac00b704d5002dc232c00b7076d002dc2ab400b708c7002dc0e2c00b7045b002dc0d1c00b708c5002dc0e3c00b706f3002dc29ec00b702e9002dc21e400b70199002dc1df400b704b5002dc12f400b7005d002dc012400b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d826a800f6025e003d8261800f6068a003d84e8800f608b6003d843c800f6068e003d801e8016e155a005b84678016e1196005b84148016e0076005b84638016e118a005b81468016e0512005b80658016e0332005b84968016e056e005b81c58016e0572005b81c78016e0efa005b83798016e096a005b825e8016e0092005b802e8016e00b6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x181578000604f600018008800060eb2000183aa8000600020039848a800e60072003d8174800f60eda003d83c2800f614f6003d8175800f605ce003d8178800f6097e) (ReplayFast.packedGroup 0 0x1856f80006126e0001849c80006127600018004800060e2e0001800180006007e))))))
def a16 : List (Nat × Nat) := [(0,0x23c0c201e), (11,0x7f033815c090030810402200e), (12,0x6702d412006102f010006002f), (16,0x7f033815c0900390184040011), (17,0x9784001fe0e005f027c12008002780d402000e), (29,0x4b815c09003f81840bc04f02000c002000e), (36,0x5f82020c104801fc0bc010), (46,0xfc072030415409f04802000fe06502f013c08203501800bc02000e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x39842b800e6068a00398065800e6106a0776801bc24e4006f0937001bc2b7c006f02af001bc0024006f0003001bc00fc006f0011001bc2624006f015d001bc260c006f094f001bc2454006f0197001bc0004006f0717001bc21fc006f0aa7001bc011c006f001d001bc0914006f084f001bc2774006f0831001bc1b0c006f084b001bc1254006f0ab3001bc115c006f00a3001bc00dc00730851001cc21640073085d001cc232c0073083d001cc19f4007307f5001cc288408850037849c800de126e0037856f800de109e00378361800de092a0037822b800de106200378023800de03aa003780ec800de10ba0037841c81ac2003b0937000ec2a9c003b015d000ec065c003b09a704a940046126e0011849c8004615be001180008004600120011838b8004600060011801f80046055e001181608004605d2001183b6800460f0a0011853d8004605d60011825f8004608820011826a800460986001181a28004608b6001181a3800460692001180198004605e200118097800460022001d8173800760f2a001d84a2800760dee001d8539800761136001d816f80076128e001d80ea800760a02001d838180076080a001d811880076046a001d81708007613e6001d80168007615c2001d841f8007603ba001d841c8007605ba001d808d8007610e2001d80af8007605b6001d84f380076003a00378067800de119a0037801b8117a006709350019c24e4006709370019c11040067044d0019c09ac006701db0019c019c0067052b0019c1bac0067023900194004612720011849b8004615be0011849d80046055e0011824b800460fb200118004800460e2e001183c3800460f0a0011825f800460986001181a28004608b6001181a38004605d60011826a80046007e001181608004600060011853d800460882001183b68004605d20011809780046002200398074800e601da00398016800e604de00398138800e6009200398177800e605da00398095800e6025a00398093800e60b3e0039831f800e60c8200398379800e613b200398078800e60bc6003981ba800e6015205a68008c2b7c0023093b0008c24e4002300090008c1c5c002307870008c1e14002304bf0008c130c002303450008c0ba40023012f0008c21e4002302af0008c0a94002309d10008c125c002307d90008c116c002303470008c0bac002304d50008c29ec0023076d0008c0b04002300010008c000c0023003f0008c2ab4002308cf0008c232c0023003b0008c231c002308c50008c0a34002302890008c06640023092d0008c0adc0023038b0008c0ae40023038f0008c1df4002306f30008c12d4002304bd0008c017400230011001cc0bb400730039001ec1b8c007b06cb001ec0754007b01cb0288400e6126e0039849c800e60f3e003980ec800e60362003982d88156a00230adf0008c1e14002304bf0008c130c002303450008c29ec002302e90008c0b04002300f90008c03dc002302df0008c178c0023079f0008c044405c1) (ReplayFast.packedGroup 4 0xee0072003b82ae800ee0f46003b8051800ee1196003b8144800ee007a003b801d8011e0afa0047809a8011e112a004783a08011e097e0047809d8011e0986004784978200200770939001dc2b7c0077012f001dc002400770717001dc115c00770aad001dc231c007700a3001dc232c0077038b001dc2314007708cf001dc0e3c00770047001dc00ec009304bf0024c130c0093049d0024c0d14009300790456400ee1272003b856f800ee052a003b8097800ee0fe2003b801d80126148e004981a281dd2008f03270023c1314008f04bf001d400f6126e003d80ae800f6032e003d83d1800f60fce003d82d5800f6027a003d849f81d0200770939001dc24ec00770adf001dc04bc00770009001dc1c5c00770457001dc2ab4007708c7001dc028c007708cb001dc0e2c007708c5001dc233c0077038f001dc032c007705f9001dc0a5400770003001dc12ec007707f1001dc12d4007708e7001dc23940077058d001dc1df4007704e5001dc139c007700ad001dc2b6400770991001dc20e4131d0039849c800e6126e0039856f800e612760039801f800e6000600398008800e602ba003980cb800e6006e003983f3800e6052a00398097800e6055e00398004800e61312003984c1800e6129e0039848a800e60e2e00398100800e613ba00398101800e6106200398427800e60d8600398391800e60fe20039824a800e6105e))
def a17 : List (Nat × Nat) := [(8,0x48018403c010), (14,0x10006803381820b404f824411c084), (25,0x1fe0c105a027c11c084), (27,0x2000b403f818403c010), (28,0x2000d103f818403c010), (29,0xaa814f08003c41c00ce06082d41600a004f824411c08403f81c80dc06102f013c082030017807802000e), (30,0x4001a00ce066830416a0a604f824411c084)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1401 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1401 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1401 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1401 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1401 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1401 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1401 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1401 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1401 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1401 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1401 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1401 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1401 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1401 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1401 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1401 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1401 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1401 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1401 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1401 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1401 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1401 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1401 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1401 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1401 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1401 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1401 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1401 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1401 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1401 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1401 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1401 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1401 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1401 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1401 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1401 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1401 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1401 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 23, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1401 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<2455) : outRef i%2≠0 → outRef i/2<1401 ∧ newAt (outRef i/2)=i := by
  by_cases he0_19 : i<1216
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
    · by_cases he9_14 : i<896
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
          · by_cases he12_13 : i<832
            · have h := routePg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases he14_16 : i<1024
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
  · by_cases he19_29 : i<1856
    · by_cases he19_24 : i<1536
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
          · by_cases he27_28 : i<1792
            · have h := routePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := routePg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases he29_34 : i<2176
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := routePg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := routePg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := routePg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := routePg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := routePg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases he34_36 : i<2304
        · by_cases he34_35 : i<2240
          · have h := routePg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := routePg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
        · by_cases he36_37 : i<2368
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<2455 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<2455 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<2455 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<2455 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<2455 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<2455 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<2455 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<2455 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<2455 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<2455 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<2455 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<2455 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<2455 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<2455 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<2455 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<2455 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<2455 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<2455 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<2455 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<2455 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<2455 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 57, newAt (1344+i.val)<2455 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1401) : newAt i<2455 → wantedMask (newAt i)=get4 s18 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
