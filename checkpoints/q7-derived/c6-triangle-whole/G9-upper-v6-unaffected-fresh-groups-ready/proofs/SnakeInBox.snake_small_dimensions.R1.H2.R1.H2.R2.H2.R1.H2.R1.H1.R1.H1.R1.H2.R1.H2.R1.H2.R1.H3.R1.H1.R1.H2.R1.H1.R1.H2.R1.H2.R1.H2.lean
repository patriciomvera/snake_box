import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3b20eb13a8c57b15e45590d146880d1c5581924eb03a88e940c5051618e0514144c2dc0b345560b485aa0b605e81544e813a8013903d80f339fc069019c50913704db0b083410a6c29a0e042a30a883cf0ac42b039f80ef0c3405e027809d089c12703580d503500a8028c0a2010003f else 0x3bbceea3b90eda3b48ecc3b04eb63aa0e9a3a2038e1ee438c0d403540d3c78a1e2435221147880bb02e51e182ea1f487843b64ec03a64e871d6c13f1e447451d587551d28ebd3a5842b11e447311d06a311d43dd0f8c3ef0f7068e0f905f01b003e717cc38716c838316b06bd0e185ae) else (if page < 3 then 0x2828b942ddcb1d2cb4b222c7cb1e29d4a4b27ac71f1c948861c980012220efe3be4ef33b78ed63b38eba3ab0e9e234cef83b74eb91b146c8217cef73b70ecd3aa86961a5469921308b33bd8edb3b0861518a47fd18a07ff23448b723185fc1fa87e61fa05b516e85b71ee85b91eec55b else 0x3414d512fa8cf02f90d4833b8bc73364d4f359cbc43358d4c35b4ba732fcba232f4ba33510cbc34f4b762daccd12db8d023330b6f3460ccf3400b3132dcce92a60cec2a5cce82a50ce732d0cb22854cba2850cb12848cb032704f82d94c013070b4e2d34bb92ff0b2a2f6ca0d2e84a0b)) else (if page < 6 then (if page < 5 then 0x243890a2430d2734ace1734a0d2a3430d10383cd0d3834e5a3838ce13378e57337ce603034bce2f34df238b0b882e04df02e10b863840def3814dd037ecdf92864c411ccc73a1cc0c541cf07311ce073d1cc87391cecc3030c8c343490c29347cd213024d09300cd533410d063630c06 else 0x24908d7232c8ba228489021d8868215484d20347f11e3c7641be06d91aa869a18a860f160051d130c490104c3770c6c2f309740b536f0dc03938dc1393cdc23940e7539d8d9a366cd7f35c8d7435c4e35355cd563560e5c34b48e523fc9032420900241490b240490624349092408907) else (if page < 7 then 0x12b84a712904a304c83820d9412f0d343060d1833c039c0e403640d8034c05f01440430198f1b3c68f1520c46ae25244be12f44bc12ec4b912e07cb12d44b412c04af12a04a509a894324e892b246487f20e07c91e907791ad8682176059515189cf12fc3b80a20d3718b8c8a1354938 else 0x35648d02610cf33808cf43308cc5330cde532a0ca73298e623964e562eb0ba9378cbaa38b4de23504ca034fcd3e31f8ad12b40c022f80b992e589d130149ce2f0c9cd2a68a9029eca1728309f027489d0272c9c927d09ca272074f0dd87970dd48590c683171d808481d78844212c82d))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1a40f172ae824e23b8c7626209e42aa490f0900f1c368428c2768c3a26187ab0880e1230e4c380ac891e0f44e1339249a326949b9266092008ac229009073f2c60a2f3178d0e1530c650b7472712e808b3120651294c553312408932a4d3631e0cd801d0a3130d8aea277c9592c14d6b else 0xdf48431eb0f133c5066d1a146bb3c486ba3c446483c406473c3cf0e3c34e7323b488520807ce1f3c77e1a185e20a50dba1c6882c3c1c02e331cd3818ac71926449752c3096f08ecc6928ccbae11d84b121ac5960a280d708b09d40a2cbd0188083b0fcc6b92a0c9cc1f5405535e48a6) else (if page < 11 then 0x2c24caa36c8dae2e2caec2bb8b8f28d0c4c35e8d7b367ce183134da23900b3c2cf8e37322450433887181c50ab02ab4aaf321cbb32ec8bb130b0d3c3470a6f3588d63389cbb52edcc1a27789e33624d1b2784ce618b000f0024320005010c00c89112448893224894b128049f0cb032d else 0x1bac45b1fcc45a0464114041007911604fd0bdc4c8022808c1a74db12c50d9028789f62e44b193758b1b02fca732ab8e4836bcbd32fdcbf52e30b902f58a252888cac32207111c4ca2d009cab72c68a3a287caf22c34b0727609d6275ca3d2aecab92a94a2028844d215bcbad35e0cae)) else (if page < 14 then (if page < 13 then 0xe90947016c1f30a403a706987c1251828d1a4ca680ee4cbe03ecafb3078c202c389fb1d445d90f84c3f2aa0aef2bf0beb2be4210023807815943561b3469e1a8442f10d042d04404ca1b4042c07981fb079c11307a82131d486ec085c7430d5c18a05f407d1d0409206082f41b946e8 else 0x34ec1b132e03df3978d3a19b84041180c62067825b0680caf31c4405309044306dc6cc207883f348c8830fb453009c458208a04312010c6e2c007e221b040f29006cb0728c6d1f8c3c731ac1d11f688f205a06071b743fb078c15a250093200ec3af0b1c149018c1e40ae43b7075c1d6) else (if page < 15 then 0x1828dac108c9bc1d0897631b06ef31083bd31a03bc363c3be002c65c1c004b31318716215882427f0be333dcdab33c4c4736a8bee2fc0bf12180acb2a44be237f0e233824c1037f4e223890bd829b0a6b2feca7137e0dfe2fe4e2a3610dff3898d9736583f5122c8c920a882618ecb0a else (if page < 16 then 0xcd8717269c29526a887508088f923f87dc2388e7b0f20c7510ccab531bc1c939e82c021b8a591174b0f17e4c193084d1d3190c60319c43c06849553420e5d364ce25119484101f05dc38d8d98274cc7a368ca2c0610412198c66b199c66430b46682d3c60b3728d400f54e47085097b else 0x3c804c112982ad0f644c013104b213084c512a44ac12a84b60f604b730dc4c70e544ab12b468a0b1847c35349a225c8f00)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xb48d70001400023949f825b413112b025d070472924b8026280840f28003cf09b88e7222c4340bd8da005b446409405ef19c49ee118c2e323989f600048e81bcc79c03ac9ef08a825e17e82db0b605551c902c4118854819a89811f9c5f913084a723c8460076c7a019d079f1e5465f else 0x3d4cf5305d0f5318b07063d4c48b3d4cf533d4c21321ecf5327c84773d4cf533d4cdd63d4c9fc27f8f531a509f91c88f533d4cf533d4cf531e8c47b281ca01083cf533d4cf533d4c7a508802c12850ae21e90b3127cc9fd099439627fc5f51c8c16627c4f5338303f50690f5327b465e) else (if page < 3 then 0x3d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4c0822814f533d4c70f1c08f533d4cc6c3d4cf533d4cf533d4cf533d4c70e3d4c9f73d4c2c83d4cf533d4cf533d4cf533d4c2173d4c21f31e0708 else 0x3d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf53)) else (if page < 6 then (if page < 5 then 0x3d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf53 else 0x3d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf53) else (if page < 7 then 0x3d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf53 else 0x3d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf53))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf53 else 0x3d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf53) else (if page < 11 then 0x3d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf53 else 0x3d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf53)) else (if page < 14 then (if page < 13 then 0x3d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf53 else 0x3d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf53) else (if page < 15 then 0x3d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf53 else (if page < 16 then 0x3d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf53 else 0x3d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf533d4cf53)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4ec26f3b096cec253ec076033015fa03b01980afc8104072029820390148067c81040720378203901b8066080e406e0298203901b80d66e12d9b84a66e11fee037019805fb80dc066027ee03f01b80cff01b80cc04fc80dc066027e20410188047880c4052011e204101880a7880c405a011e204101880b7880c405e011e204101880bf880c405e0299784465a129da02d0158037b01780ac017780b405600b9484477017809c00f780a404e007dc05e029013e501680a404ba80b4052025c2041010804708104042019c202100c804608084032011c204101080770808403a0118202100e80470810404201fc202100f80460808403e0118f8446d807c03600bae03700f805eb807c02e0078402200d004c401e00d004cf00f804401f6807402200d9a011006802ed0088034017d008803401724052019004c9014804401324032011004c9008802400f48044012007,0xa7f0a690a530a3d0a0f09e209b409860958092a08fc08ce08b808a2088c085e0830080207d507a8077a074c071e06f006c20694066606380622060c05de05b10584056e0541051404e704b9048c045e0430040203d403a60378034a031c02ee02c002aa027c024e022001f301c70199016c013e011100e500b70089005b002d0000) else (0x2c214fb08536c2149b08506c213bb084dec212fb084b6c2129b0847ec2111fa06102e8077e81840ba04dc205d02d8077c8164092019f206102c806708164092019f206102c8127c81640ae049c205902b8067c81840b2057c205902b8127881840a2011e20510248047881840a2049e20510278047881840a204fe205102781269e141a784be9e11fa784477813c096047ba04d0258036d813c09a04bb204902381173813c092047ae04f024811f28134092045a084be8211fa0020008203e01e00e0060020c104081040438204101c80870408203d010e0810407a039c102080fc043fc07e02f00ffe03b01b807ff810407e01f8203f017807ff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07601f8203f01d80bfe810407a01dfa04101e80b6080f405a01d8203d01a80b7e810407a03b8203d01d8076080f407602d,0xa220a0c09f609e009ca09b4099e09880972095c09460930090208d408a60878084a081c07ee07c0079207640736070806da06ac067e06500622060c05f605e005ca059c056e0540051204e404b604880472045c03f803c9039a036b033c030d02df02b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000)) else (if page < 3 then (0x2dc13e097043db827c132097f106882c41234209f048823f3c15e09f047e782bc12208fcf04f824411f5e09f048823e7412208d045d48264122089a9048822410f020710308106040f2071020c081e40e20618103e81c40830207f0388106040fe071030dfc2f37f0b0dfc29f7f0a0dfc2777f09bdfc25b7f094dfc23ffc0f6077037df42c37d0a0df425bfc0f605b01dff03e81ec077fc0fa07b02dde42c3790a0de426f79094ff03b815c06fe40ee05701bff03c81dc06ffc0f207702bff03c81dc0cf710b0dc428371097dc010007103701b00d00500187882040e2031f103881a40a3e207103780c7c40e206f028f882040e206ff103881bc0d3e207103781b7881bc09e02ffe071037813f881bc0ce04fe206f035813f881b409a02dfa07103680b7881b40ca02de206d0328137881b40d602de206d0358137881a4092029,0xa0609d709a80979094a091b08ec08bd088e085f0830080107d207a307740745071606e706d106bb06a5068f06790663064d0637062105f305dd05c705b1058305550527051104fb04e504cf04a104730445041703e903d303bd03a70343031402e502b602870258022901fa01cc019e01700142011400e600b8008a005c002e0000) else (0xc105e82ec15b820bd05d82d7ec1760b304dfd82ec1660abbb05982ac137f60bd05d82cef41760b3055fc8304172099f906082e4153f20c105c82d7e41820b905be082e416e099c105c82dc153820b905b82d7fc1ee0bf05bfb82dc166097f705b82cc14f6e0b3053825efc16e0b3053dc82dc14e097f705c82dc167720b7059829eec16e0b5059f88304162091f105882a4123e20c105882a7c41620ad048f883041620adf105882b4153e20b10578247c41820b1057f882c415e0a9f105882bc15b7e0af053823fbc15e0ab053de82ec15a0abeb05782ac117d60bb05782aeec15e0ab045f582bc15a0abaf05682ac117760af05682afa41720a9053dc82dc1520a7e7057829c10fce0b7057829edc15e0a7043f382bc1520a7af054829c10f6e0af054829f9416a0ad052f282a414a025e10608284123c20c10508277841820a104ff0828413e091c1050827c123820a104f82670414209f04edf828413e08fbb04f8274137ae0b704b821f5c16e09f04beb827c12e087,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 6 then (if page < 5 then (0x2020f107781c7c41de0e9038f883bc1da071f1077833c15ffe0f107782bffc1e20ef067f883bc1ce0aff107783ac15fe20ed06682b7f41e20ed056fe83c41da0cdf1076839415be20ed0728337f41e20ed072f883b41d60cdf907883a4153e20e907282a7e41e20e9072f883a41ce0a9f907883a41cffa0dd0668277e41c20d904cfc83641ae099f906c835c193f20e106c835fc41c20d1048f88344192091f10708344193e20d10668247c41a20cf048f883841a20cff1068833c193e20d10678337741a20cd062f6837419a0cbeb0678334197ae0c9063821e000c105f02f01700b00504041820a1020c041820b9020e082e41420418083041720a180830417a041c105e8284083820bd05c8106020c105f81070417e0a1020e082fc172041c105f82f4083fe0bf05b827ffc17e0bb04fff830417e09fff06082fc15f820bf057827f0417e0b7057e082fc1760affd06082f413bfa0c105e82b70417a0ad04efe830417a0b5c105e82d415bfa0bd05d82b7f41820bd05de082f417609d,0xbee0bbe0b8f0b600b310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f08700841081207e307b407850756072706f806c9069a066b063c060d05de05af05800551052204cb049b046b043c040c03dc03ad037e034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf703bf781bfb40dbd2069e5032f081877c0bfba05dd902ceb815f440a39e04fc9024e3811efc07f7a03db901cdb80dec40635e02fab015d3809e8c047420219f00fcd806e5c02f220118f007c48026020f10708306020f90788306020f90788386020fd0788306020fd0788386020ff0788306020ff0788386020ff07c83c6020ff07e83c7fc1f60eb05dff83f41f60bbf907a8364173fe0f706b82dffc1ee0e705bfc83dc1ae0b7ff07c83dc1affa0f507282d7e41ea0e505afe83e41ea0b5fd07c83d41cb0007883b81d80e806802c3c41dc0ec0740340160070f106882c40e30107882c40e30107883440e3e20e905881c7c41d20d1038c041e20e9038f883b4162071f107683440e30107883b40e3e20ed07481c7c41de0b1038f883bc1a2071,0x91008fb08e608d108bc08a70892087d08680853083e0829081407ff07ea07d507c007ab07960781076c07570742072d0718070306ee06d906c406af069a066a063a060a05da05aa057a054a051a04ea04bb048c045d042e03ff03d003a103720343031402e5028e0238020901d901a9017a014b011b00ec00bd008d005e002f0000)) else (if page < 7 then (0x19808eb011ce02394047e807401b7404201dba01d00df403600db203900cf201900bea019e8066b007802f600f005d600d005ec01a00bf006802e700b801e7007801e7004801e3003f16381f02377eb034ef001800ab7405501d7f028c0fdfc07e011fe01f0047f0078011f3011f00180047540479c0a302767013804790048011dd00e80476c036011d600b004750028011c8008c021fc08503f7e02140f9f008503c4281cf8010a0608502ae7021409d980850266402140917408501d5b021406d5c08501756021405950085014518216140473c08500f480214021b30596cc065a5052694049f607b,0x74d073a07270714070106e106c0069f0680065f063f062c061a05fa05db05bb059c057e055e053e051e050b04f304db04c304a1047f045d043b041903f703e303c103ad038b036903470325030302e102bf029d027b025902370222020001eb01c901a7018501630141011f00fd00db00c600b1008f006d00570041002b00150000) else (0x34a0b5e8471707503980fe071037d7828812208f04275832c157f60eb065f683ac157ce0c7053fb839c14fd20e7053f4839c18fea0e5052f6839414bd20e5052f5839fac1cbce0e5f706b825f5c18e097df06b831f641ae097f706c835f641ae0c7f505a82ced41660a5bd05a82cee416a0b3b3051ee827411b7a09d046ee828413bba09d04dec826412f4209904bda8216d413b3a085b504ccc82172c15608bab04d822eac11a08bc7053821e9c12e087a7044821f1410b4a0858d042c482162c10f1608587042f50328117d816c037ec0b604bbe05b00dfb02e816fb815c02f5c08e017ee057023f702f815ec815c08f7c0b2057e6057ae055,0x7ce07b8075f0723070106df06bd069b067906570635061305f105cf05ba05a50590056e054c052a050804e604c404a20480045e043c0427040503e303c1039f037d035b03460331031c030702f202d002ae028c026a02480226021101fc01e701d201bd01a80193017201510130010f00ee00cd00ac008b006a0049002800140000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x2fc07f038815c09e04101beee358fe83b01c20d0066831011955009e02f007fa83c40ea071f1076839819a0a2cf057828811e084f7064031c10da00c105782881400910466941e2071aa804f00f803fa01c0e000fd07d03d01d80bcf1070830410a010ce057028411e08a0437f837c13f5e0a204f823c1095fc19804ca7033019006e02f016c0a004f00770837c19fc20df04fef833c13f6a0138098010807c023f80f507202d00e96a0138098020808403ffe0df067ff83841bf6809c04c0213041680a104f8213841820b40508213041680a10488213f01f00f505a01d2aa00bc02200faa801f008803eaa002800db30788304083dc0d0067832818c08ee805802a414c0a40447883b41cc0ad0516941ca0adc405a029f1077839015e0a2c102080c4023f80f804081c4083f00a803881a40472803400c00520260120022000e106e035c1a00a0be02000fa06c0328170078035d604f025c1137004001c40dc06502801340600298003dc1c20d70680282500a801c00c0046008f107282e016a0b0054829b7c1ae0be05c02dc165d40e6072028a000f907a03c41b00b8054d380dc05e028013c094007e805c02c01520a40444001c20d8068033c18209fbe050027c1340960476b02d813009704351022810c084be05802bc1540a60476cc1760b7,0xf120ebb0ea30e4d0e1b0dec0db00d740d450cef0ccc0c9a0c820c380bfc0bb30b910b550b300abf0a9d0a7b0a590a0d09d1098509630941091208d6089a085e082207f007be07990769072006d7069b06780658061c05ed05b10575051e04d40470044103d00386033c02e6029d026e021701c00177012000d7009b006c00230000) else (0x2d30270039bb8d8a0d602b65f06601334e197f4d19cf1082e816c03a01b65e31082d806d88c17403acbc623cbc62105d00eb391886fd82d0069888bf7888bf20b401a5fa2e9df82e8dd22d5e901e1a40386ef07001835883580ac054d6069b067013b4e833809d97c190048c460b601b5fb05700babf0240021b20d20303641a40206c434d8152bf1556aa0218108006afe1a505602a2e816c0b4059db02d0166032c002068032017c0b405802bc14409f0488213b81c80be05b82c015e0a20470213b816e0b005782a811dbc0be05b82d01440a004f823810955005e01f007c001fe0ee072037817c0b70517c83c416e0b00548298111a504e02627812006102080866c0c105c82a40fe03e011e701fc0c205fec05e02c010a02cf106782c01400850087882f0160085008803401755009e011007d7f042e802c01400850085f02f01760b2055026ab015007102080c74a0ac05401571186cc08203f00fd7f05d00ebb81820bb05802bc11c08be00508278120085e004801c40a204fa401a00b0050024803c00f0007c83d81d00d805c74238b83940d4066,0xcc20c9d0c6b0c460c2e0c160bd70ba50b800b680b360b1e0af90ae10aaf0a970a7f0a670a510a3b0a1609e409b2098d09680943091e08f908d608b3088e08760844081207e307b4079f072206b2066905f905c70563050d04ea04ae0457042803ec03a3034d031b030302c7027e0242021201d301ae0158011c00e00089003f0000)) else (if page < 11 then (0x7702f81600af053023bb817c0b005782a814d0007f83e81ec0ee05f4001fe0f6077037817dbc0be050027c134096de05f027c1340960476f02f814009f04b023bd817c0b805b829812dd00b805802a414c0888003841bc0d80680282000f907b03d01b00b88003e41ec0f407402e2000fd07d03b01b80bc8003841bc0dc06c0342000e106f03701a00a08003f41f40f407602f2000fd07d03d01d80dcc0050827813809804870030014209c04c0242000f907b03d01d00d8f407603a01ca0c40527302d81500a7043009be817c0bc05d82c81550005f02f01700b002040017c0bc0580280081d80bc05802b414808cbc05802b41540a40467602f015a0aa0520233b01780b005682a8149f00c005c82d8168098f805c82d81680a804c6002e416c0b405402630417e0b4059827ffc1820bf05a02cffc17e0b405982bfa81740ae055822be01ee0e606b02dbf81ee0e606b02dbf81f00f7073035be01b20d60640263e01c00d906b0263f81c00df067027b5813c09804b821b981ac0c8063821bf81f80fb07502eb0417e0b405982bf9816c0ae053821b2c1740ac055dd02d0166032e406a033019004400a0035401a0088038018005001a2e05401a00700311b011002800d6104e017007802000e806801911043011804c016007002000fda8e82072e86072e8470307503900d4064e8470307303900cc064ed60fe03f5d22d48288045740b4e0a20115aa2bf827013001c00c5a804e0260038018,0x10d7108e10450ffb0fb10f680f1f0ed60e8d0e440dfa0db00d660d1c0cd20c880c3e0bf40bab0b620b180acf0a860a3d09f309a90960091708ce0885083c07f307aa076e073206f606ba067e0642060605ca058e0552051604da049e0462042603f703c80373031e02e102b1024d01e901c401ac0160011400ef00bd008b003f0000) else (0xbf02000fe07a03b017807d6004001840bc05c0280082c008003081780b805802858010006102f01600a0020a601b00b805002681280194c02e014009a04a022003220050018008002200e0064400a00300100044018008b002000c205c02c01400413603b00f8070037019009a6c07601f00dc06402600b4a00d003801800a404c0249400e006002901300900112803400e00600290120022f008003c81d00d005801c7f83d81e20ee07082fbfc1e20e106782f811dfe0fd077038417c0bbd0058028012208b0446802c0140091046021fd81bc0d806b831812ddc0de067832818c08eee06f034019e0ca0637703781a00cf065023a3405a01d007003600aca055026811c08c045f602c015a0aa0520232000ff07d03d81dc0de8003fc1f40ee06f02fbe817c0bc05d82a8135f80c005e82e816809cfc05e82e81680ac04e5f02e016e0b2053025bd817c0b805b82c812df40be05e02ec16409ad0058028012208e0446802c01400910460223d817c0b805b82c814de80bc05c02d41640a4be05e02e01600a002040017c0b80580280081700b005482981480888b015803c01800b801bb01a00cd0650310119dc0de068033c18c08ee8068032418c0c404458028012208e04602237817c0a004f826811ddc0be05802bc15408eee05f02bc1540a60476702b812008f045021ab813c090047822810d9c09e048023c114086e806c03401920c40447603701a00cd0650233b01b80d00668310119a00b0050024411c08cd0050024411c08c0446802c012208e0460222d01580a80528288049d40ba05602ac11402ae0060028413c09c04c4001f20f40740360171ec0ee074039c18c0a6,0x131812c1126a121311bc1165110e10b7106010090fb20f5b0f040ead0e560dff0db60d6d0d240cdb0c920c490c000bb70b6e0b240adb0a920a4809fe09b5096c092308da0891084807ff07b6076d072406db0691064805fe05b5056c052304da0491044803ff03b6036d032402db02920249020001b7016e012500dc009300490000))) else (if page < 14 then (if page < 13 then (0x3b81a00cf05f028813e08e042013803dfe0fd07c83dc1dc0e105a02cc14407ea404400d00580280124060020008801eaa04b80dc03e01d80c005e0290076803241680b0051028012208e00878834019e0c1057828013e04e00f5fc0dc05b028013c07c02000f803a000ee070834019e0a0047018009dfe0f107203841760af05101fb401600a2050027c12208c0085e010007903b01a00b004101bf603a81a00ce066831011808a8003841a00c105f027c11c01e8003e41e80e805b82cc14f4e03701780a004f023002e000ff07702dc16609f0474001fe0ee07202dc14409f8003fc1dc0e405d828813fe20ee06082dc15e0aa04777030416e0b0057823810f4803881940b004d024811bb81820bb05782b411c02e9d01fc0b603c01d80c803f0006082ec16e0b50580283401600af051028012208cee06f034019e09b04b823a000e1068030417c09f0474001fe0ee06f02f816e09b8003fc1dc0be050027c11d4e02f014009e04a023003a5006801c00c00520260044400a003000880380180089d01e807c03c01d80c80553a01f00f0076032015006af808003e81d00d805c01e5e010007903b01a00b0038bc02000f207603a01a007140060020007c0380180082800c004000f807803001050018008001e00e00600209600f006002d01500900192c03600f006002d0150092f808003e81e80e806c01e50018003e01e00e00600209700f806002f015009801d2e03700f806002f015003a5c06e01800bc0540260074b00d803c01800b405400c9701b807c030017809801d4e03701780a004f023003a9c06e02f014009e04a0235f810007f03d01d80dc03ea701b80bc050027812801d4c03601700a004d02501127407a01f00ec06402a00d4780bc03e010007c03400e8f00f804001f00d005801d1002800c004001100700229006802c01400920460225200d0058028012408c0088f017807c02000f805801d1e02f00f804001f00d005afc08003f81d80dc05e01f5f810007f03d01b80bc03e,0x16ee167115f4157615031493142313b2134112de127b121711b4115010f910a2104b0ff40f9d0f470ef10e9a0e440ded0d960d400cea0c930c3c0be50b8e0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x3fc1fa0fb07b83b81c20be05a02cf11955036611e02f015007c02000f803a000ff077037817c0b405982ac14f88c36603f017807f1106941cb0007f83e41dc0de05f02d016788c36603a01b6b1030817c0a801fd621a50b003f01f00e0066032013c0800280083fc1c80e106082dc15e0a2d6255408f01780a803e01b808003e00eafc090027803f58955023c05e02a00f807602000f803b1c16c0a8053ff83f41f60e4067831c145ac40fe05f02a007efc1680b3057827f5885f82c008003f81b80c205001f008358858410007f037015007c02000f803af808003f81f40d806102d80f35881680ac054ddc6c502d015b4a0e4067830417c0afd283801580a80305f810007f03e81b80b603e00fecc15003a01b00a36609001d00d8021b305600e806c02cce00f804401f8008003f81f40dc05e01f00ec060020ce06602400e20518003fc1fa0ee072037817c0a28003fc1c80de068033c14408eddc6c503f817c09fbb8d8a07f030817f771b140fe05f00ff403901b00c90630222f808003e81b00be05b01e55409701b806e03001780b403e00e8003fc1f20e406782f8145d08e060e403881bc0c804fb002000fa06102d814004001f8003fc1c80de068033c17c0a2c004001b807c03701800bc0520200076b1030817c0a804fdf0678300102071aa8171037014007c030017808002200ee2e0fe03901c40de02fd6217e04001fc0ec06e02a013c07dac40be054027807f1184b81fe0bf037019006002f016808801d100388124060029010004401dd041f807ce820f803c52025c0f106402040e205802480f805e00e004001e000ff07883901c20d705f028814009f030007aaa02b815006e034012407c03801780a404c011a00440180080028010407c03000c804401d4808f01a00bc058028012407c02000f801e9c0ce03901b80bc05402781340920220075540b082b80dc05001f00c005e020008df02e41560a7050027c11c086042007a000fe06e030816c0a004f01f008001d0007f03701840ae05002780f804000e,0x173e16ce164e15dd159e1579151514e314a4140a13b4133413021282125311fd11be118211021082101e0fec0fba0f700f330ecf0e920e550e180de90d6c0d300ccc0c680c290bea0bab0b620b0b0a980a4109e80984092008a30864082807a8075c06e906aa061d05b90594056f04ca04320398030d028201f7017700fa007d0000)) else (if page < 15 then (0x74238b83940e206f017c001fe0fa077037417d4006002000e203e01d80b4041dc0de068033c19a0af05102129806c030816c0a004d0250113b81c80cb05f02c015e0a20470212000ff072034019e0be0516230d981fc08203f8003fc1e20ee07083401820be05057f04f007bfc1e20e407082f81680b305169413c01ed984001fe0f807703ac1cc0df05f02ef11027803da80b404c0258088014006c461b301af302040011d54011d18103771b141ae05ad620d702d0153b81d40de06b833c11c0878003841ac0d0050026ff01f40de06b032817a0ba05a02b2000ff07b03b81ac0bed7066032c1570007d83841ac0d00504001fe0f107583781ac0bed6065826f7c1ac09bfb06b026f580b7ae09e04d82375817609b045eb02ec13e09beb06b033c197fa0e106e835b841ba0d6066fe83741ac09ddd06b032f7c1ba0d6fb06e835be81bc0dc06b0328135ae0ba04e026c115ae09e04e026c115f80e006e835c139d40d7066032c115ac0cf066832f7c1ac0cbfc06e835c19809cff07e83ec1adf80fb075035c175f60d6065fd837c1adfe0fb06b02eff41f60d605de230d981fc07e01fb4c09003080872f83f0198071036e9d06701fc0be054d620fe03901840be054be02000fa06c02e00fc076033d983fc1dc0ea073033c1680b005782b015008e,0xf170ecb0e810e1d0dba0d560ce60c8f0c500bdf0bba0b570b340ab60a910a3c0a170a0309ef09d709c20990095e090808be084e080407d5078b0734071206f006ce06b9068a065b062c05fd05ce059f0570054e052c050a04c104850449040d03d103a203800344031502d902b702950266023701f801c60187014800fc00980000) else (if page < 16 then (0x62205a028810a018d2040017c0b50580103b817c0b005782a814409f04262204800433c1820b705a028813e084d8a0fe07003380bf2e03881b808203b01780b401d0007f83c41dc0ec07403781880be05a02901440a004f827013008a04301c6000ff07d83dc1e20ec07403101760b4052028813e071d620e002f815009f0007883b81ca0b005281c34a0ffd6216004001840b8050010007ffc1fa0f607883901c20cf066028a800c003c80f80780300104001f60f107083781b00d0066831017408cff07e83c41c80de05f028b5886cc34a11e02f015004001f0076c834a0fee066220d283f815c05001000476283f81c00ce039017e000f907b03a0132089cbe160070033019008002f0140041dc0eb06f834019e0cd06202ac11d88c36607f01f80bf4a0f0072830417c09e8003fc1e20e405d828813fa5078839019e0c105982be000ff078839019e0af0514001fe0ee07203781680b3057828a000ff07703901bc0be05a02cc14588834a0cf05780c4041ac4b5011e02f015007c03b010007c01db30d283c41820be0580206000fd07a03c41b80bc056dd10d28396000fd07d03d01b80c105dff83f41ec0f107703781adfe0ee06b833c10007c02e80832f838019805d02b6802c0140092046018008002200e004622057028805d0007e83e41ec0f10728362000ff07b03b81bc0bbec06e034019a085c400a2d9069017e0bdf107402b41520a60520222aa04b80dc03e01800bc0360170076c50d283f81c005f00fecc0a203a01b6cc16a03a01b6cc1fc07e01d00db660e003000e806da5067830416609fd98214074036d005a02c01520a204f82478b83f80e206f017e6032018b0007c83d81c00d605a82ced40270130061010807e000ff07e83d81dc0eb06f6b12aa05380dc05e02a014009e0490077883b81bc0cf064828811c084,0x14ff14c01476141313ee1398135912f512021150111110ba10a4103e0fce0f770eec0e960e230e000d9a0d4e0d040c910c210be20b980b410aea0a930a2209b1096508e5088e0837081207bb0765070206c30647061505be05740538052004f0049a042703db03ab037b033e030102c40294023e01ff01dd0186013a00e300630000) else (0x3ec1ae07f03d01c4082023ee05d82a411c0239401a006e030014808efe071037016c09e03e010007c0237f04781b80b602300ffd82ec1700b7054827811c0239403e0150023bf83e017203e011fe83841ae0d005e02ec16e0a0011ff808e5807d01800b4047dc0ab047022c0f406c01f00c00477808e000de050014409e0239d01e80b603e01d808c03f6005d028413e07902b813c0470007f83d81dc0c104ff03011c001c20cf05f008c03d2c07e83b4076030011cb017a0bb018008f771b142fc08003f81b80bc03e01d80df7705f82c007f03881b80c203e01180471102d414409c04801040430007c83a01ca0d805c02d77817c0bb05b82bc14e0a204f8258109820bb05b82d014409f0470213641a5,0x88a083407f807ae073d06f306900660062305b3059e056104f104de0494043d03d9038f0377032d02e302a6022601a6014d00f6007900160000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1052 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3872 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x800000000800000000000000000000084020000000000020000000800000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3873 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3873 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3873 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3873 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3873 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3873 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3873 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3873 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3873 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3873 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3873 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3873 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3873 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3873 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3873 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3873 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 28, refAt (1024+i.val)<3873 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1052) : refAt i<3873 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_8 : i<512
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
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := seedPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
      · by_cases he10_11 : i<704
        · have h := seedPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
    · by_cases he12_14 : i<896
      · by_cases he12_13 : i<832
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
      · by_cases he14_15 : i<960
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<3873, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1052) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3873, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1052
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa780098029e07d600a7841b8029e0e8200a783898029e067e00a781698029e0f4a00a782758029e09ee00a782628029e102a00a781a98029e09fa00a781bc8029e060600a7826d8029e0eba00a784128029e069200a780b08029e08fa00a781a88029e09f200a782778029e103e00a783d68029e09ce00a782718029e09be00a7826e8029e06fe00a781838029e099200a783ad8029e098600a781878029e042a00a782ba8029e0b4200a781df8029e05a200a781198029e088e00a780c98029e031e00a780c58029e068200a783fc8029e01a600a782fc8029e0bfa00a781778029e01ae00a7806c8029e068a00a782818029e082200a780748029e053e03468009c0fac002708370009c1d04002707130009c0cfc002702d30009c1e94002704eb0009c13dc002704c50009c2054002703530009c13f4002703010009c0de4002703030009c136c0027075d0009c2094002703490009c05840027047d0009c0d44002704f90009c13bc0027081f0009c1eb4002704e70009c138c002704df0009c0dfc002703070009c13240027075b0009c130c0027037d0009c0f44002703370009c024c002700130053c1db4014f02150053c15d4014f05a10053c0efc014f02d10053c064c014f018f0053c062c014f03410053c1fe4014f06bb0053c034c014f00a70090c056c024301550090c17e4024305fd0090c184c024300d90090c0dcc0a0500a784128029e069200a7840a8029e06a600a7819f8029e05a600a783d28029e09d600a7827b8029e098a00a783ad8029e098600a780098029e0eda00a781bc8029e060600a781bf8029e060e00a782648029e08fa00a781a88029e09f200a782778029e103e00a783d68029e042a00a7841b8029e0e2600a781f58029e0e8200a782d08029e032600a781a08029e0d7600a783ae8029e07a200a7819b8029e012600a7826d8029e066200a7802a8029e09fa00a781808029e02c200a7826e8029e038600a781878029e0c0200a782ff8029e05fa00a7808b8029e026a00a783fd8029e0afe00a7819a8029e104200a780d1810120027075d0009c2094002703490009c0fac002703d10009c0cdc002700930009c0de4002703030009c136c002703310009c01540027033f0009c0b4c002707a50009c13ac002704f70009c1314002708150009c0d4c002708370009c13f4002703010009c05840027037f0009c0c1c002704c90009c13740027047d0009c0d44002704f90009c13bc0027081f0009c1eb4002701c30009c0c3c002706b90009c004c014f06010053c17fc014f02fd0053c045c014f01350053c0cd4014f04b30053c1964014f082102024004e0eba001384128004e0692001381f58004e07a20013819b8004e0126001381bc8004e06060013826d8004e06620013802a8004e106e001383958004e0e260013819f8004e05a6001383d28004e09d60013827b8004e098a0013840a8004e06a60013827e8004e0602001380b08004e06fe001381838004e09920013826e8004e08fa001381a88004e09f2001382778004e103e001383d68004e0386001381be8004e06f6001381878004e029e001380a88004e02aa001384158004e0c7e001381608004e05c2001380538004e014a001380428004e0102001382f48004e068e001381998004e05f2001380908004e0232001380808004e1022001383dd8004e06720013814e8004e085a0013814d8004e0f02001381258004e04920013819d8004e0ff2001381a08004e0026068081f5c0cfc07d702d301f5c1e9407d704eb01f5c13dc07d704c501f5c205407d7035301f5c20dc07d704fd01f5c0c0407d7037901f5c0c0c07d704db01f5c1d7407d7082501f5c0d2407d7016101f5c11f407d7035101f5c13e407d704ef01f5c207c07d707ad01f5c0c3c07d702c701f5c0fec07d7045f01f5c11cc07d707f901f5c1d9407d7033b01f5c008407d706b901f5c027407d7011301f5c033407d7060101f5c053407d7015901f5c181c07d7038d030e40f4605a603d1840a80f4606a603d1823e80f4606a203d1827c80f4609de03d1840f80f460f5a03d181bc80f46060603d181bf80f46060e03d1826480f46042203d1841b80f460e8203d1838980f46104a03d181a480f460eb603d1826180f460eba03d1818780f4607a203eb804e80fae013203eb83b680fae066a03eb82ba80fae0b4203eb840180fae02fe03eb811480fae03a603eb820280fae0366049481e8c20dc07a3070f01e8c0d1c07a3037901e8c0c0c07a304db01e8c1d7407a3033101e8c015407a3074101e8c0cfc07a302d301e8c1e9407a304eb01e8c13dc07a304c501e8c205407a3035301e8c13f407a3030101e8c209407a3034901e8c058407a3047d01e8c0d4407a304f901e8c13bc07a3081f01e8c1eb407a3037f01e8c0c1c07a304c901e8c0fac07a3082301e8c0f440ccb03330332c0d140ccb082b0332c19540ccb012f0332c053c0ccb02fd030c40fae06f203eb818180fae09b603eb83ae80fae00aa03eb81bf80fae060e03eb826480fae09ba03eb816980fae102a03eb81a980fae08fa03eb81a880fae09f203eb827780fae103e03eb83d680fae038603eb818780fae02a203eb802380fae071203eb817e80fae023203eb824580fae106603eb820280fae0cb2033481c4c0cfc071302d301c4c1e94071304eb01c4c13dc071304c501c4c20540713035301c4c20dc071304fd01c4c0c040713037901c4c0c0c071304db01c4c1d740713082501c4c0d240713016101c4c186407130389030040f4606f203d1818180f4606fe03d1818380f46099203d1826e80f46058203d1816980f46102a03d181a980f4608fa03d181a880f4609f203d1827780f46103e03d183d680f46042203d180e180f4609b603d1840780f46104603d1819980f460caa03d180d680f4604fa03d1813d80f46085a03d1820180f46092a03d182a380f4607a203eb81f5819960cca04ba841bc0c04106f0379041bc0c0c106f04db041bc1d74106f0825041bc20dc0691) (ReplayFast.packedGroup 4 0x37f0124c0c1c049304c90124c1d94049301210124c0cd4049302130124c2094049303490124c004c049303790124c0c0c0493037f0124c0c1c049304c90124c054c049304a50124c0fac0493033f0124c0b4c049307a50124c13ac049304f70124c1314049308150124c0d4c049308370124c13f40493047d0124c0d44049304f90124c13bc049307650124c0484049303350124c20b40493081f0124c1eb40493019d0124c1374049301c30124c136c049300a50124c09f40493042d0124c15bc049304170124c107c0493051f02df40486104a012181a48048606f6012181bf8048600360121809a817aa014b01550052c054c014b00130052c0fac014b033f0052c0b4c014b07a50052c13ac014b04f70052c1314014b08150052c0d4c014b08370052c13f4014b03010052c2094014b03490052c0de4014b03030052c0dfc014b03070052c1324014b04dd0052c11f4014b03510052c13e4014b04ef0052c207c014b07ad0052c070c014b075d0052c0df4014b037b0052c20d4014b057f0052c0cdc014b019d0052c18fc014b03350052c02940243013502f64036607d600d9841b803660e2a00d983898036605a600d9840a8036606a600d9823e8036606a200d9827c8036609de00d9840f803660f5a00d981bc80366060600d9826e8036604f200d981228174201af0159006bc053401af0825006bc0d2401af0379006bc0c0c01af04db006bc0cec01af06c7006bc044c01af0607006bc0e340c39))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7a50124c13ac049304f70124c1314049308150124c0d4c049308370124c13f40493047d0124c0d44049304f90124c13bc0493081f0124c1eb4049303790124c0c0c0493) (ReplayFast.packedGroup 0 0x124c054c0493033f0124c0b4c0493))))
def a0 : List (Nat × Nat) := [(9,0x3ec150023), (82,0x2fe0fb07702f807c023), (83,0x2c00fb05c027c0bc023), (107,0x2fe0ce02f015c0a003e011808003e011), (108,0x7d833c122023), (144,0x26c05701f00dc04601f), (292,0x17f07d827807c023), (452,0x17e07d81b807c023), (501,0x3ec11e023), (1051,0x3ec1ae023)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f82b8805fe03e6017f80c2805fe046a017f827e805fe05a2017f8221805fe088a017f83fc805fe090e017f81a0805fe0d8e0680806cc205401b30353006cc11f401b30351006cc13e401b304ef006cc1d9401b30825006cc0d2401b3033f006cc0b4c01b307a5006cc13ac01b304f7006cc131401b3033b006cc1af401b30093006cc004c01b30379006cc0c0c01b304db006cc1d7401b30161006cc0dfc01b30307006cc132401b304dd006cc207c01b307ad006cc070c01b3075b006cc130c01b3030f006cc089c01b3022f006cc07ac01b301e9006cc079401b301e7006cc0d1401b3082b006cc20a401b30449006cc03bc01b30601006cc180c01b3012f006cc1b5401b304fd006cc050c01b306cf006cc0e4401b3048d006cc0d1c01b301b3006cc159c01b30827006cc101401b303c9006cc095c01b30341006cc176401b306c3006cc129c0bf900a5841280296069200a5819f8029605a600a583d28029609d600a5827b80296098a00a5840a8029606a600a5823e8029606a200a5827c8029609de00a5840f802960f5a00a581bc80296060600a5826e8029606fe00a5818380296099200a580e180296042600a582bf8029604f200a5819d802960d7a00a5817e80296012600a5826d802960eba00a580b080296061e00a580528036603d600d980f280366068a00d9841480366100600d98300803660c0600d9819b80366028600d9809781b52014b03790052c0c0c014b037f0052c0c1c014b04c90052c136c014b04dd0052c0b4c014b08150052c0d4c014b047d0052c0d44014b04f90052c13bc014b081f0052c1eb4014b01c30052c084c014b057f0052c09fc014b02810052c192c014b08250052c0d24014b033f0052c1e94014b04eb0052c13dc014b04c50052c09e4014b033b0052c1af4014b02fd0052c100c014b00930052c1d74014b01610052c0df4014b030f0052c029401b30337006cc036402ff051f00bfc111c02ff05b500bfc16fc02ff023500bfc0bfc02ff017d00bfc0b8402ff060300bfc112402ff015500bfc083c02ff063f00bfc0504068d00d9819b8036605a600d9840a8036606a600d9823e8036606a200d9827c8036609de00d9840f803660f5a00d981bc80366060600d9826e8036604f200d9819d8036609b600d981a080366019600d9841280366069200d9819f803660f4a00d982758036609ee00d98262803660d7a00d9813980366085a00d9813d80366050200d9813f8036604fa00d9817e8036606fe00d9818380366099200d9810980366012600d983ae8036602c200d980e180366061e00d981dd80366082e00d9805380366030600d980bf80366080a00d981d78036601b2024982da8092605fe02498299809260c06024984038092602b602498177809260bf202498168809260c9e0808806cc0cfc01b302d3006cc1e9401b304eb006cc13dc01b304c5006cc205401b30353006cc060c01b304fd006cc11f401b30351006cc13e401b304ef006cc207c01b307ad006cc0de401b30303006cc137401b30279006cc0cec01b304db006cc09fc01b3037f006cc0c1c01b304c9006cc084c01b301c3006cc078401b30789006cc0f3c01b30345006cc20ac01b30235006cc03bc103100a781698029e102a00a781a98029e08fa00a781a88029e09f200a782778029e103e00a783d68029e06f200a781818029e06fe00a781838029e099200a781098029e012600a780098029e09b600a783ae8029e104a00a781a48029e02c200a781be8029e0b7e00a782b88029e07a600a781e78029e05fe00a782b08029e0c0600a781a38029e02aa00a780a08029e010a063e8052c0b4c014b08150052c0d4c014b047d0052c0d44014b04f90052c13bc014b081f0052c1eb4014b03790052c0c0c014b037f0052c0c1c014b04c90052c1374014b01c30052c084c014b04030052c0c3c014b01b30052c200c014b04050052c074c014b017f02df4024e0026009384128024e0692009381698024e102a009381a98024e08fa009381a88024e09f2009382778024e103e009383d68024e06f2009381818024e06fe009381838024e0992009383ad8024e0986009383ae8024e061e009381718024e013a0093804980296013200a583b680296091a00a5819a8029608be00a584018029603a600a580fe8029603ca00a582dd802960e7200a580c180296082a00a58402816fa002708250009c0d24002703790009c0c0c0027037f0009c0c1c002704c90009c1374002702d30009c2054002703530009c11f4002703510009c13e4002704ef0009c207c002707ad0009c070c0027075b0009c130c0027075d0009c0c3c002703eb0009c004c014b00a50053c0274014f00930053c0264014f076d0053c1234014f03350053c200c014f08350053c0674014f01e70053c105c085900a580098029607d600a5841b802960e2a00a5838980296067e00a58169802960f4a00a582758029609ee00a5826280296102a00a581a98029609fa00a581808029606f200a581818029609b600a583ae80296104a00a581a48029602c200a581bf80296060e00a582648029609ba00a5823e8029606a200a5827c8029609de00a5840f802960f5a00a580e180296061e00a580528029e071200a7817e8029e023a00a7808c8029e022600a7819d8029e0baa00a7806c8029e0f0200a782e88029e05ca00a783fc8029e067200a781218029e068200a7835d8029e006600a7806a8029e0bfe00a782fc8029e026a00a780978029e01f600a7819a8029e068a00a783048029e033a00a78162812aa014b00130052c0fac014b08370052c1d04014b07130052c2094014b03490052c0b4c014b08150052c0d4c014b047d0052c0d44014b04f90052c13bc014b081f0052c1eb4014b033f0052c1e94014b04eb0052c13dc014b04c50052c0de4014b03030052c1374014b037f0052c0c1c014b04c90052c0d0c014b015b0052c054c014b04a50052c0924014b02150052c1684014b00a70052c0294049701930125c09e40fad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x17f81a4805fe067e017f8169805fe0f4a017f8275805fe09ee017f8262805fe102a017f81a9805fe0676017f835e805fe08fa017f81a8805fe09f2017f8277805fe103e017f83d6805fe06f2017f8181805fe06fe017f8183805fe0992017f8109805fe0126017f8009805fe09b6017f83ae805fe02c2017f826e805fe0386017f80bf8061603fa018583288061603a601858168806160b6a018582df806160b760185817f80616059601858166806160c06018580a68181202ff075d00bfc0de402ff030300bfc136c02ff02d300bfc205402ff035300bfc11f402ff035100bfc13e402ff04ef00bfc207c02ff07ad00bfc06b402ff033300bfc014402ff082500bfc0d2402ff033f00bfc1e9402ff04eb00bfc13dc02ff04c500bfc0cec02ff06bd00bfc0dfc02ff030700bfc132402ff021300bfc024c02ff001300bfc058402ff04dd00bfc070c02ff030f00bfc05fc030b02ff00c2c180c030b015b00c2c0544030b080f00c2c208c030b023500c2c0d1c030b02d100c2c110c030b044500c2c159c030b048700c2c0d04030b02f102fe405fe061e017f8169805fe102a017f81a9805fe08fa017f81a8805fe09f2017f8277805fe103e017f83d6805fe0366017f8202805fe0676017f81bc805fe0606017f81bf805fe060e017f8264805fe0426017f8049805fe09b6017f83ae805fe104a017f81a4805fe02c2017f826e805fe0386017f819f805fe0f4a017f8275805fe09ee017f8262805fe0b6a) (ReplayFast.packedGroup 0 0x5fe104a))))
def a1 : List (Nat × Nat) := [(9,0x1f6023), (73,0x7e023), (82,0xb7053027c11c023), (83,0x4001d80b805b82d414c0960370178076023), (108,0x2000ec06803381720b705582780dc023), (191,0x4001d80ce05d82e016e0ab05301b804601f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f8264805fe0426017f8009805fe03fa017f80e98154a01b3017f006cc0de401b30303006cc136c01b3075d006cc0b4c01b30815006cc0d4c01b3047d006cc0d4401b304f9006cc13bc01b3081f006cc1eb401b300a5006cc067401b30331006cc015401b3030f006cc068c01b30405006cc069401b3037f006cc0c1c01b304c9006cc137401b301c3006cc0cdc01b300d900c2c06140337034700cdc09240337007d00cdc208c0337033300cdc066c037701af00ddc10cc0377020702a34061602fe018580098061606f2018581818061609ba018581bf80616060e0185826480616057a018581048061602fa018581518158202ff02d300bfc205402ff035300bfc11f402ff035100bfc13e402ff04ef00bfc207c02ff07ad00bfc0de402ff030300bfc0dfc02ff030700bfc132402ff021300bfc137402ff01c300bfc0c3c02ff042d025a405f605a6017d840a805f606a6017d823e805f606a2017d827c805f609de017d840f805f60f5a017d81bc805f60606017d81bf805f6060e017d8264805f60426017d826e805f60386017d826d805f6061e017d813d805f604ca04b4806cc0cdc01b30379006cc0c0c01b304db006cc1d7401b302d3006cc205401b30353006cc11f401b30351006cc13e401b304ef006cc207c01b307ad006cc029401b3019d006cc0cc401b30055006cc0c3c01b301a3006cc101401b3037f006cc0c1c01b304c9006cc084c01b30093006cc209401b30349006cc137401b301c3006cc0df401b3051f006cc036402fb02fd00bec045c02fb011300bec167c02fb04b500bec208402fb033b00bec06bc02fb014100bec0ccc02fb058900bec0d1c02fb008100bec18b402fb02bd00bec099402fb004700bec20ac02fb025d00bec0a7402fb029b00bec155c02fb024100bec08fc0f1500d981bc80366060600d9826d803660eba00d9816980366102a00d981a98036608fa00d981a88036609f200d9827780366103e00d983d680366014a00d980ce80366066200d9802a80366061e00d980d180366080a00d981bf80366060e00d9826480366042600d9804980366104a00d981a48036609ba00d980e180366067e00d983d28036609d600d9827b80366098a00d980bf803660fee00d9822380366067600d98258803660d7a00d9820a803660e3a00d983a18036601b2017d8204805f60582017d80be80616046a0185822480616041e0185810580616078e018581a3806160666018582e680616028201858085806160376082080bfc0de402ff030300bfc136c02ff075d00bfc0b4c02ff081500bfc0d4c02ff047d00bfc0d4402ff04f900bfc13bc02ff081f00bfc1eb402ff00a500bfc067402ff033100bfc015402ff030f00bfc068c02ff040500bfc0dfc02ff030700bfc132402ff021300bfc024c02ff001300bfc209402ff034900bfc058402ff04dd00bfc070c02ff033f00bfc1e9402ff04eb00bfc13dc02ff04c500bfc1d6c02ff04c300bfc0df402ff076500bfc1ae402ff00d900bfc061402ff02c100bfc167c02ff04b500bfc06bc02ff025d00bfc0ccc02ff058900bfc05fc047b0081011ec0bfc047b0603011ec0544047b0823011ec18b4047b0347011ec0bec047b010d011ec0a74047b055f011ec0a6c047b045d011ec08f40aad0185840a8061606a60185819f8061605a6018583d28061609d60185827b80616098a018584128061606920185823e8061606a20185827c8061609de018583b2806160d720185840f806160f5a018581bc806160606018581bf80616060e01858264806160426018580498061609b6018583ae8061602c20185826e8061604fa0185813f8061604f6018582168061604f20185819d8061602fe0185817f80616054e018583018061602b6018580aa806160492018581a380616053a018582c18061605de01848124c024c049308250124c0d240493075d0124c0df40493037f0124c050404930085031f406160026018581bc8061606060185826d806160eba01858412806160692018580b08061606fe01858183806160992018582b0806160abe018581148061605e201858396806160e6a0185840e806160bf6034080bfc16f402ff00a7024140366012600d981bc80366060600d9826d803660eba00d9841280366069200d980b080366102a00d981a980366067e00d98169803660f4a00d982758036609ee00d9826280366068a00d9841580366029e00d98300803660c0600d980a180366025e06d48053c0f64014f03c102954029605a600a5840a8029606a600a5823e8029606a200a5827c8029609de00a5840f802960f5a00a581bc80296060600a581bf80296060e00a5826480296042600a580498029609b600a583ae80296104a00a581a48029602c200a5826e80296038600a5819f802960f4a00a582758029609ee00a582628029606fa00a582bf80296080600a5817e8029604fa00a5813f80296050200a5813d80296085a00a5813c8029604e600a5813880296067600a5835e80296014a00a783b28029e01b200a780bf8029e066e00a78053806160a3e018582da806160b7e0185817f8061607be01858301806160a66018580aa80616030a024981a380926028202498042818fa030b001300c2c0de4030b030300c2c0dfc030b030700c2c1324030b030f00c2c0a74030b058300c2c1584030b03c100c2c083c089100a7819b8029e012600a781bc8029e060600a7826d8029e0eba00a784128029e069200a780b08029e06fe00a781838029e099200a7826e8029e05a600a7840a8029e06a600a7823e8029e06a200a7827c8029e09de00a7840f8029e0f5a00a780e18029e067e00a783d28029e09d600a7827b8029e098a00a7820b8029e014e018580c280926068a0249841580926029e02498300809260c06024980a180926025e06d480c2c0edc030b037900c2c0c0c030b037f00c2c0c1c030b04c900c2c0df4030b080700c2c0a84030b03d900c2c15a4030b052b00c2c0784030b039f00c2c161c030b019b00c2c081c0b65) (ReplayFast.packedGroup 3 0x185816880616088601858222806160e76018583fc80616090e018581a0806160eae0185836381a0a008f03790023c0c0c008f04db0023c1d74008f03310023c0154008f00930023c2094008f03490023c0584008f037f0023c0c1c008f04c90023c1374008f02d30023c2054008f03530023c11f4008f03510023c13e4008f04ef0023c207c008f07ad0023c070c008f030f0023c0804008f02290023c203c008f04490023c03c4008f01510023c011c030b060300c2c20ac030b02ff00c2c120c030b07d500c2c0954030b05db00c2c0d04030b080b03fc405fe05a6017f840a805fe06a6017f823e805fe06a2017f827c805fe09de017f840f805fe0f5a017f81bc805fe0606017f81bf805fe060e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4782648011e0426004780498011e00260047826d8011e0eba004784128011e0692004780b08011e09ba004780e18011e067e004783d28011e09d60047827b8011e098a0047806c8011e0366004782458011e05fa0047813e8011e04fe004781408011e04f20047819d8011e0d7a004780bf8011e1006004783b28011e008e0185811a806160b8a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x47840a8011e06a60047823e8011e06a20047827c8011e09de0047840f8011e0f5a004780528011e0346004782028011e033a004781bc8011e0606004781bf8011e060e) (ReplayFast.packedGroup 0 0x4781878011e05a6))))))
def a2 : List (Nat × Nat) := [(35,0x5c02dc11c023), (82,0x5b829811c023), (83,0x6c827812e086), (190,0xfd07682dc11c023), (292,0x9d01f4076023)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1af0040c0294010303330040c1b5401030081009cc0484027300690316401fe05fa007f81bc801fe0606007f81bf801fe060e007f8264801fe09ba007f8169801fe102a007f81a9801fe08fa007f81a8801fe09f2007f8277801fe103e007f83d6801fe0386007f82cf801fe09b6007f8412801fe0692007f8089801fe0676007f819b801fe002e007f8023801fe0eb6007f8261801fe061e007f83b6801fe0cfe007f822a801fe0526007f811a801fe031a007f80c5801fe00fe013981cf804e60762013981d9804e60aea013982ea804e607ba0406803fc0de400ff0303003fc136c00ff0825003fc0d2400ff0113003fc0cec00ff0455003fc0dfc00ff0307003fc132400ff04dd003fc0b4c00ff0815003fc0d4c00ff047d003fc0d4400ff04f9003fc13bc00ff081f003fc1eb400ff01c3003fc0bf400ff057f003fc0c3c00ff0405003fc0eac00ff03ad003fc15d400ff05d5003fc1c9c0e89001780238005e066a001780498005e06f2001781818005e09b6001783ae8005e104a001781a48005e02c2001781bf8005e060e001782648005e09ba001781698005e102a001781a98005e08fa001781a88005e09f2001782778005e103e001783d68005e03860017819f8005e0f4a001782758005e09ee001782628005e0eb6001782618005e06fa001781bd8005e061e0017816f8005e045e001781108005e002e007f8202801fe00fe0139809c8053e101a014f817e8053e0232014f808f8053e0afe014f80cf8053e0756014f81988053e0bd2014f803d8053e00ce014f82f68053e026a014f80a58053e0daa014f83098053e1036014f81668053e0812076c809cc0de402730303009cc0dfc02730307009cc13240273075d009cc088402730231009cc209402730349009cc205402730353009cc0cfc027302d3009cc1e94027304eb009cc13dc027304c5009cc1af4027306bb009cc1ae40273033b009cc204c0681007f83ae801fe06f2007f8181801fe06fe007f8183801fe0992007f8118801fe05be007f8049801fe0026007f8412801fe0692007f840a801fe06a6007f819f801fe05a6007f83d2801fe09d6007f827b801fe098a007f826d801fe06f6007f80a7801fe02a2007f80a9801fe02aa007f8414801fe094a007f82f6801fe0492007f8198801fe026a007f81a3801fe00aa007f82f3801fe0bd2007f827e801fe1022007f8233801fe058a007f817c801fe0202007f8156801fe053a007f819c801fe046e06b6800bc0de4002f0303000bc0dfc002f0307000bc1324002f075d000bc0884002f022f000bc0b7c002f0047000bc0cd4002f0093000bc136c002f0825000bc0d24002f0161000bc1374002f02d3000bc2054002f0353000bc11f4002f0351000bc13e4002f04ef000bc207c002f07ad000bc070c002f033f000bc1e94002f04eb000bc13dc002f04c5000bc0df4002f007f000bc15fc002f0403000bc0bf4002f0281000bc09e4002f03af000bc06bc002f033b000bc193c002f0333000bc1af4002f07f9000bc0144002f0081000bc2034002f0157000bc053c002f0151000bc054c002f00ad000bc18bc002f04a5000bc005c0831007f81cf801fe06f2007f8181801fe06fe007f8183801fe0992007f83ae801fe0442007f8117801fe0462007f8023801fe066a007f8049801fe09b6007f8412801fe0692007f80b0801fe09ba007f8169801fe102a007f81a9801fe08fa007f81a8801fe09f2007f8277801fe103e007f83d6801fe0386007f819f801fe0f4a007f8275801fe09ee007f8262801fe0eb6007f8261801fe06f6007f8187801fe00fe013983b6804e60d0a013983fd804e605fa01398140804e604f201398139804e60cce013983fa804e60aaa01398406804e602a604a4803fc1d7400ff0379003fc0c0c00ff037f003fc0c1c00ff04c9003fc08c400ff02df003fc011c00ff0335003fc024c00ff0013003fc136c00ff0825003fc0d2400ff0161003fc205400ff0353003fc0cfc00ff02d3003fc1e9400ff04eb003fc13dc00ff04c5003fc137400ff06b9003fc05f400ff04a5003fc07bc00ff0139003fc054c00ff007f00bfc01a402ff034500bfc203402ff024900bfc04c402ff011900bfc047c02ff034700bfc18dc02ff081100bfc11dc08cd017d840a805f606a6017d819f805f605a6017d83d2805f609d6017d827b805f6098a017d8412805f60692017d835c805f6073e017d81bc805f60606017d81bf805f6060e017d8264805f60eba017d8110805f605be017d8023805f6066a017d8049805f609b6017d80b0805f609ba017d823e805f606a2017d827c805f609de017d840f805f60f5a017d80e1805f606f6017d8198805f60aaa017d802a805f604e6017d82cf805f6014a017d836a805f60242017d80a9805f600ce017d8406805f6023205e88052c1d74014b02d30052c2054014b03530052c11f4014b03510052c13e4014b04ef0052c207c014b07ad0052c06bc014b03330052c0204014b033f0052c1e94014b04eb0052c13dc014b04c50052c2094014b03490052c1ae4014b00470052c0cd4014b00930052c0de4014b03030052c136c014b01610052c1374014b037f0052c050c014b06530052c2084014b01550052c045c1019004780498011e0026004784128011e0692004781698011e102a004781a98011e08fa004781a88011e09f2004782778011e103e004783d68011e067e004783d28011e09d60047827b8011e098a004781bc8011e0606004781bf8011e060e004782648011e0eba004781878011e0426004780528011e033a004780d18011e080a00478023805f60462017d8113805f6045e017d80f5805f603d2017d80f2805f603b2017d80ea805f61056017d8224805f600f6017d806c805f6066e017d8124805f6068e017d80be805fe0ace017f8398805fe0786017f83ab805fe0812017f80a1805fe10360764806cc004c01b302d3006cc205401b30353006cc11f401b30351006cc13e401b304ef006cc207c01b307ad006cc06cc0aa5) (ReplayFast.packedGroup 3 0x7f81a4801fe06fe007f8183801fe0992007f8169801fe102a007f81a9801fe08fa007f81a8801fe09f2007f8277801fe103e007f83d6801fe0386007f819f801fe0f4a007f8275801fe09ee007f8262801fe0eba007f81bd801fe061e007f82cf801fe0afe007f803f80206010200a5820280296033e00a581988029600da00a582f48029600f600a58033802960bda00a5809080296029600a5840d81b52010303790040c0c0c010304db0040c1374010301170040c047c010302fd0040c011c010303350040c024c010302d30040c2054010303530040c11f4010303510040c13e4010304ef0040c207c010307ad0040c0cfc010307a50040c13ac010304f70040c13140103075d0040c0df40103))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4c50040c1374010306d50040c13f4010301430040c206c010305ff0040c03dc0103007b0040c0bfc010301310040c20cc010303450040c0cc4010302610040c120c010302ef0040c093c010303410040c00940bf1007f81bc801fe0606007f826d801fe09ba007f808f801fe0232007f817e801fe066e007f8023801fe066a007f8049801fe104a) (ReplayFast.packedGroup 1 0x40c024c010303790040c0c0c010304db0040c1d74010308250040c0d24010301610040c2054010303530040c0cfc010302d30040c1e94010304eb0040c13dc0103))))
def a3 : List (Nat × Nat) := [(11,0xbc05c8238076023), (35,0x2dc11c023), (63,0x17c0bc05d02380de023), (64,0xbf040017006802f01580a003b01b80c004601f), (108,0x17c0bc05d82c8116023)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b83ae8006e061e001b80528006e01a6001b81688006e088a001b80cb8006e0ff2001b802c8006e003600d982dd803660b8a00d981e980366036a00d980d980366035a00d9820280366066600d9806c804e609fa01398090804e600d201398411804e6068e0139839a81eda01b30093006cc0de401b30303006cc136c01b3075d006cc209401b30349006cc058401b30815006cc0d4c01b3033f006cc0b4c01b307a5006cc13ac01b304f7006cc131401b30757006cc03640273033b009cc019402730113009cc20c40273039703004036605a600d9840a8036606a600d9823e8036606a200d9827c8036609de00d9840f803660f5a00d981bc80366060600d9826e8036604f200d9822c81d4a00cb00930032c0de400cb03030032c136c00cb075d0032c209400cb03490032c058400cb033b0032c1b1c00cb01130032c033400cb08310032c184400cb06010032c030c00cb0395030b4006e102a001b81a98006e08fa001b81a88006e09f2001b82778006e06f2001b81818006e06fe001b81838006e0992001b80698006e032e001b83fc8006e032a001b81878006e088a001b81688006e002e001b80528006e059e001b81698006e103e001b83d68006e0422001b803f8006e008e001b819a8006e0126001b80098006e09b6001b83ae8006e104a001b81a48006e02c2001b826e8006e0386001b819f8006e0f4a001b82758006e09ee001b82628006e059a001b800d801960daa0065827e801960e4a006582458019601b20065817e8019604f60065813c8019607a60065819d801960ac200658418801960d9e0346800dc024c0037001b0032c048400cb006503024034e002e00d380528034e05a600d3840a8034e06a600d3823e8034e06a200d3827c8034e09de00d3840f8034e0f5a00d381bc8034e060600d381bf8034e060e00d382648034e042200d380238034e066a00d380498034e002600d384128034e069200d3826e8034e038600d3819f8034e0f4a00d382758034e09ee00d382628034e09b600d383ae8034e046a00d3807b8034e0b7600d3806c8034e01a60139827e804e60ea201398090804e60486013980a9804e608fe033a8069c004c01a700170069c0b4c01a708150069c0d4c01a7047d0069c0d4401a704f90069c13bc01a7081f0069c1eb401a703790069c0c0c01a7037f0069c0c1c01a704c90069c084401a700470069c137401a701c30069c08d401a700f70069c16ec01a700a50069c0b3c01a704db0069c0c3c01a704050069c1c9401a700d3009cc0f0c027303a9009cc108c0273028102bf403de079a04ba8069c205401a703530069c0cfc01a702d30069c1e9401a704eb0069c13dc01a704c50069c1d5c01a700170069c029401a702cf0069c024c01a700130069c0de401a703030069c136c01a7075d0069c209401a703490069c058401a7037f0069c0c1c01a704c90069c137401a7047d0069c0d4401a704f90069c13bc01a7081f0069c1eb401a701c30069c1cf401a707250069c168c01a703c30069c1fe401a704230069c008401a702eb0069c0a2401a702430069c159c01a7033b0069c1b1c01a703470069c044c01a7067303674029605a600a5840a8029606a600a5823e8029606a200a5827c8029609de00a5840f802960f5a00a581bc80296060600a581bf80296060e00a5826480296042200a5826e80296038600a5826d802960eb600a5826180296061e00a583b6802960cce00a580c98029608ae00a58140802960b4200a582b980296091600a5839c8029603020404803fc209400ff0349003fc205400ff0353003fc0cfc00ff02d3003fc1e9400ff04eb003fc13dc00ff04c5003fc0de400ff0303003fc137400ff037f003fc0c1c00ff04c9003fc1af400ff06bb003fc1ae400ff033b003fc0d0400ff02c304094005e008e0017819a8005e104a001781a48005e05a60017840a8005e06a60017823e8005e06a20017827c8005e09de0017840f8005e0f5a0017819f8005e0f4a001782758005e09ee001782628005e06f2001781818005e09ba001781bf8005e060e001782648005e0eb6001782618005e066e0017800b801fe00fe00a58040802960eda00a5810a80296014a00d3835e8034e0d7600d3819d8034e068200d381618204a014b02d30052c2054014b03530052c11f4014b03510052c13e4014b04ef0052c207c014b07ad0052c0de4014b03030052c0dfc014b03070052c1324014b075b0052c130c014b00810052c1db4014b02150052c024c014b00130052c136c014b075d0052c2094014b03490052c0584014b04dd0052c070c014b033f0052c1e94014b04eb0052c13dc014b04c50052c2034014b015b0052c0544014b01550052c0924014b03470052c0af4014b02350052c0b44014b01930052c063c014b03410052c1fe4014b00590052c034c014b08110052c17f4014b02f102b3402060126008181bc8020606060081826d802060eba00818412802060692008180b080206102a008181a980206067e00818169802060f4a008182758020609ee00818262802060d72008180528203200ff0337003fc005c00ff0047003fc0cd400ff0825003fc0d2400ff02d3003fc205400ff0353003fc11f400ff0351003fc13e400ff04ef003fc207c00ff07ad003fc0cfc00ff07a5003fc13ac00ff04f7003fc131400ff0379003fc0c0c00ff04db003fc137400ff037f003fc0c1c00ff04c9003fc1d7400ff011d003fc046400ff011f003fc01fc010302150040c0894010307650040c0294010306b9004040296012600a5841280296069200a5840a8029606a600a5819f8029605a600a583d28029609d600a5827b80296098a00a580a98029602aa00a58090802960daa00a580a18206a010300930040c004c010303790040c0c0c010304db0040c1d74010308250040c0d24010301610040c0204014b02ed0052c04d4014b01210052c17fc014b00f50052c01a4014b01410052c0d1c014b08110052c159c014b02f10052c1cd4014b03410052c00940bf9) (ReplayFast.packedGroup 3 0xd3841a8034e0f1200d38139814d2014b02d30052c2054014b03530052c11f4014b03510052c13e4014b04ef0052c207c014b07ad0052c0de4014b03030052c0dfc014b03070052c1324014b02110052c01fc014b00470052c0cd4014b00930052c136c014b075d0052c2094014b03490052c0584014b04dd0052c054c014b00670052c180c014b02fd0052c0464014b011f0052c20d4014b083301984006e05a6001b840a8006e06a6001b823e8006e06a2001b827c8006e09de001b840f8006e0f5a001b81bc8006e0606001b81bf8006e060e001b82648006e002e001b81088006e00fe001b80238006e066a001b80498006e0026001b819f8006e0f4a001b82758006e09ee001b82628006e09b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd3819a8034e012600d380098034e104a00d381a48034e09ba00d380e18034e067e00d383d28034e09d600d3827b8034e098a00d383ad8034e098600d383ae8034e06f600d381878034e09fa00d3809a8034e014a00d380908034e0bda00d383b68034e05be00d380368034e00e200d3839c8034e046a00d381988034e068a00d382dd8034e088e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd3840a8034e06a600d3823e8034e06a200d3827c8034e09de00d3840f8034e0f5a00d381bc8034e060600d381bf8034e060e00d382648034e002e00d381088034e008e) (ReplayFast.packedGroup 0 0xd3800d8034e05a6))))))
def a4 : List (Nat × Nat) := [(11,0x5e02e811c023), (13,0x10007082f011c023), (50,0x6701780b6023010007c034011), (63,0x2f80be023), (64,0x6e01d80dc04601f), (82,0x13705d82380ec023), (105,0x10006b02f011c023), (123,0x5c82d8166032)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17826d8005e104a001781a48005e02c20017840a8005e06a60017819f8005e05a6001783d28005e09d60017827b8005e098a0017826e8005e061e001780fe8005e0406001780ff8005e0402001781a38005e0666001782248005e00a2001784118005e0216001780a28005e00d20017800b8006e068a001b800d8019e05fe0067809a8019e0daa0067827e8019e027e006781298019e0c560067823b815aa0037075d000dc0de400370303000dc136c0037037f000dc0c1c003704c9000dc004c003701ff000dc0ccc00370051000dc080c00370347000dc208c00370069000dc0544003707a3000dc01fc00370047000dc0cd400370093000dc209400370349000dc05840037037b000dc17b400370603000dc01b4003702fd000dc20d40661001780498005e104a001781a48005e0eba001781bd8005e06fe001780388005e026205ec8009c011c002703350009c024c002708250009c0d24002703790009c0c0c002704dd0009c0dfc002703070009c13240027075d0009c0dec002700170009c004c003702c1000dc0d1400370071000dc04c4003700a502f64004e05a60013840a8004e06a60013823e8004e06a20013827c8004e09de0013840f8004e0f5a001381bc8004e0606001381bf8004e060e001382648004e002e001381088004e00fe001380238004e066a0013826d8004e0eba001384128004e0692001380b08004e09ba001380e18004e067e001383d28004e09d60013827b8004e098a001381878004e0036001381a08004e01a6001383ab8004e00ce001380548004e106a001382458004e0caa001382cf8004e0afe001382028004e0666001382498004e036a001380d38004e0826001380098032e068e00cb84118032e021600cb80458032e028a06d88009c1d74002703310009c01b4002700130065c0de4019703030065c136c019708250065c0d24019701610065c1374019702650065c119c019700d90065c11dc019703450065c20ac019704270065c04c401970137031b402a60eba00a98012802a6012600a98009802a6104a00a981a4802a605a600a9840a802a606a600a9823e802a606a200a9827c802a609de00a9840f802a60f5a00a981bc802a6060600a9826d802a609ba00a981bd802a606fe00a9813d802a6085a00a980548032e019600f581a3803d601b200f581a2803d600e200f58098817b2019703790065c0c0c019704db0065c0b4c019708150065c0d4c0197047d0065c0d44019704f90065c13bc0197081f0065c1eb4019704dd0065c09e40197033b0065c032c01eb02fd007ac1d7401eb0025007ac024c01eb0825007ac0d2401eb0161007ac1b3c01eb015b035640366053a04668054c0de4015303030054c136c015302d30054c2054015303530054c11f4015303510054c13e4015304ef0054c207c015307ad0054c1374015302790054c0cec015300cb0054c0bf4015300930054c1d74015308250054c0d24015301610054c03d4015301530054c17f40153039103004019e01a60067800d8019e0682006781698019e102a006781a98019e08fa006781a88019e09f2006782778019e103e006783d68019e06f2006781818019e06fe006781838019e09920067800b8019e0422006780238019e066a006780498019e104a006781a48019e09ba006780e18019e09b6006783ad8019e0986006783ae8019e061e006783b68019e01520067807a8019e02a6006780348019e00ce00d980528036605fe00d9809880366068a00d980808036605fa00d9813e80366050200d9821680366101600d9806c804e6065e01398117804e603da0139833b812da020302d30080c2054020303530080c11f4020303510080c13e4020304ef0080c207c020307ad0080c0de4020303030080c0dfc020303070080c1324020302110080c011c020303350080c1374020301c30080c136c0203075d0080c0dec0203030f0080c20d40203048b0080c1954020307fb0080c15fc020303310080c1014020303330080c124c020301b50080c069c0203006d0080c17a4020308230080c104c02030101009cc0d1c02730339009cc09440f5500a983ad802a6098600a983b6802a6102a00a981a9802a6067e00a98169802a60f4a00a98275802a609ee00a98262802a601a600a983ab802a605da00a9800d802a6068200a9823e802a606a200a9827c802a609de00a9840f802a60f5a00a981bc802a6060600a981bf802a6060e00a98264802a6002e00a98108802a6008e00a9819a802a6012600a98412802a6069200a9826e802a6038600a983ae802a606f600a98187802a601520139841a804e60916013983fd804e60afe01398198804e6080a013980da804e6034e013981d5804e600da01398209804e60bda0139817f804e60262013981a2804e604ba0139806c804e6045e013980f6804e603e201398204804e6030e04488054c1d6c015304c30054c1db4015302d30054c2054015303530054c11f4015303510054c13e4015304ef0054c207c015307ad0054c0de4015303030054c0dfc015303070054c1324015302110054c01fc015303350054c004c015308250054c0d24015304db0054c13740153030f0054c09f40153042d0054c02a4027302ff009cc04c402730345009cc0364027300f7009cc07b4027301f1009cc16ec0273018702244036606f200d981818036606fe00d9818380366099200d9826e8036605a600d9840a8036606a600d9823e8036606a200d9827c8036609de00d9840f803660f5a00d980e180366061e00d9811a803660ad200d981508111a015303790054c0c0c015304db0054c0b4c015308150054c0d4c0153047d0054c0d44015304f90054c13bc0153081f0054c1eb4015304dd0054c09e40153033b0054c032c015302fd0054c024c0153075d0054c2094015303490054c05840153037f0054c0c1c015304c90054c0dec015303570054c0cfc015305ed0054c17ac015306030054c01ac015300a9006cc0db401b3015b006cc17f401b305ab006cc03940a31) (ReplayFast.packedGroup 3 0x408800dc005c00370337000dc0de400370303000dc0dfc00370307000dc004c003707a3000dc01fc003702e1000dc011c00370335000dc024c003704db000dc1d7400370825000dc0d2400370161000dc1324003704dd000dc0b4c00370815000dc0d4c0037047d000dc0d44003704f9000dc13bc0037081f000dc1eb4003701c3000dc0cfc003707a5000dc13ac003704f7000dc13140037037d000dc0c3c0037063f000dc05540037007b000dc2034003702fd000dc04640037011f000dc045c0037059f000dc15fc00370833000dc208400370331000dc067c0809001783ae8005e06f2001781818005e06fe001781838005e0992001780098005e044e001781158005e05c2001780238005e066a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6782628019e102a006781a98019e002e0067819b8019e0036006780a18019e0daa0067809a8019e06f2006781818019e06fe006781838019e0992006783ae8019e0026006781148019e0f46006781708019e0126006783ad8019e0986006781be8019e06f60067803e8019e00d20067831e8019e0242006782f58019e059a006783b68019e0596) (ReplayFast.packedGroup 1 0x19e104a006781a48019e008e0067819a8019e067e006781698019e0f4a006782758019e09ee))))
def a5 : List (Nat × Nat) := [(9,0x2f011c023), (11,0x2ec11c023), (13,0x2380f4023), (51,0x4b411c023), (108,0x4001fa0fa07c83b01ca0bc)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11981dc804660932011980668046606360119822980466098601198277804660e1a0119821e8046609f20119834c8046606a20119800f804660dc207be8080c12e4020300230080c070c020302790080c1d64020304730080c15fc0203059f0080c11b4020300690080c0c24020304b50080c1dd4020306e50080c10dc020304130080c0a4c020301b50080c1ff4097900f58009803d6097200f58011803d6038600f5813c803d600d200f58184803d60eb200f581de803d6076a00f581d0803d6074600f5818e803d60a4a00f58066803d60ec200f58274803d609c600f58283803d601a600f58189803d601ae00f582cf803d60afe00f582c5803d607e600f580d2803d60b4e00f5825e803d608aa00f5822c803d603e600f58244803d60a9e00f582d8803d605820542806bc13bc01af04f9006bc0d4401af0499006bc130c01af03b5006bc0ee401af0323006bc0b1c01af0175006bc05dc01af04cb006bc0c3401af070d006bc1b8401af0453006bc1bf401af001f006bc015c0d3100d381d08034e074a00d380d08034e04b604348066c004c019b03bd0066c0ee4019b07ff0066c0da4019b036b0066c13fc019b04e50066c13840a0900cb825c8032e004600cb80e18032e04f200cb83ac8032e047200cb81318032e0b5200cb81d18032e08e600cb83bc8032e0fa2059e805ec0904017b023f03e9402a60e1a00a9821e802a60dfa00a9836d802a6029a06dc8049c004c012704b90049c008c012701c30049c09e4012707590049c1e94012704eb0049c13dc012700690049c0c24012703030049c0c14012707e90049c11b4012707930049c1f24012707bd0049c1da4012706f70049c10c4012707b90049c0664012707eb0049c0fa4012703e70049c13bc012704910049c1414012704bf0049c0af4012702c30049c0b04012702990049c13e4012704c50049c130c012706d10049c1e74012702eb0049c0904012702450049c08fc012703510049c1c2c012706ef0049c132c012700ed0049c10f40fb9002380348008e06120023825c8008e09ba002381ff8008e0f26002382928008e0f9a06d28000c01a4000307990000c12e4000303090000c1494000307910000c1d64000307a50000c13d4000307f70000c0004004704dd0011c1f340da500018034800060de6000183c8800060eb20001825c800060f32000183d28000609ea000183fb800060eca00018246800060986000181a6800060d92000180238000609f2000181a88000608e600018184800060a4a000180e1800060cb6000182bf800060cb20001825a800060a420001816a8000603aa000180d280006033a000182028000607c60001837b800060e020001836680006075e0001826d800060f2e00018217800060dc20001800c800060d96000180008008e05a2002380118024e0b5e0093816181e52003301c3000cc0914003304430327400060f220001826080006008e000183cd80006087a00018000800660c1a001980758006601260019822c800660f2a001980af800660bfa001982fc8006605e200198052800660f620019800c802a6070e05128052c11d4014b023f02c94024e008e009383c88024e0f36009383c08024e0ba2009381218024e047e009383ca8024e02be07d28040c01a4010307990040c0c24010304b90040c14940103059f0040c0b64010307910040c1d64010307a50040c06bc010306550040c101401030659027a401fe0f8207d8803ec0ae400fb053d003ec113400fb027502e3401ee0026007b8176801ee0e7e007b81c1801ee0702007b828d801ee0a3a007b83b1801ee017a04208038c0d8400e3037102e7401a6100204c68033c004c00cf05090033c0d2c00cf05110033c141c00cf04690033c138c00cf03530033c139c00cf047d0033c13bc00cf0351027c401960026006581b08019606e20065828b8173a008f03090023c0f2c008f07a50023c13cc008f040102764006e0fd2001b83cb81f6a002f033d000bc1354002f07a5000bc13dc09d50013819f8004e06f2001381878004e05a6001383ae8004e0606001383d28004e09b6001382758004e09ee001382628004e102a001381a98004e08fa001381a88004e09f2001382778004e103e001383d68004e104a001381a48004e02c2001380498004e0026001781638005e07f60017822f8005e08e6001783fc8005e0eca0017819d8005e00420017835c8005e0226001780668005e002e001b83018006e00360047836a8011e071e004781c58011e0c0e004780618187200370379000dc0c0c003704db000dc209400370349000dc0b4c00370815000dc0d4c0037047d000dc0d44003704f9000dc13bc0037081f000dc1eb40037030f000dc004c00370473000dc0cec00370113000dc0cfc003707a5000dc13ac003704f7000dc13140037045f000dc1d94003706b9000dc024c0037075d000dc058400370017000dc1804003703fb000dc1fe400370021000dc0e5c00c9001781bc8005e06060017826d8005e102a001781a98005e08fa001781a88005e09f2001782778005e061e001781698005e103e001783d68005e0026001781fd8005e0ff2001782398005e0676001780668005e104a001781a48005e02260017819f8005e0f4a001782758005e09ee001782628005e08be001783b28005e0d72001783ae8005e0042001780498005e105e0017806b81b52002700930009c0de4002703030009c136c0027075d0009c2094002703490009c0584002708150009c0d4c0027033f0009c0b4c002707a50009c13ac002704f70009c1314002704dd0009c0dfc002703070009c13240027075b0009c130c0027037d0009c0dec002700470009c0cd400270013000bc0b84002f07a3000bc08a4002f007f000bc005c00370337000dc006c00cf01410033c050c00cf03470033c1b5400cf020d0033c04d400cf03330033c014400cf00670034c18b400d301170034c020400d3080d0034c1db400d301530034c055400d305eb0034c18f400d302cb0034c0b340811) (ReplayFast.packedGroup 3 0xe782778039e05e200e78073804fe0f4e04fa8070c0ed401c303b90070c17f401c305f90070c03a401c300e10280400be09f2002f81a8800be0c3a002f83c1800be05ca002f82d281342005303b50014c0ee4005300290017c00bc0a01013983ac804e6097201398221804e60b72013982c7804e602da013980b5804e60892013980b781012026f0759009bc1e94026f04eb009bc13dc026f075f009bc128c026f07d7009bc0d3c0989012180348048606120121825e804860766012181d8804860972012182bf80486036e012180d78048603be012180ee804860a4e01218090804de0a5a0137822381022024305d70090c1ca40243074f0090c0f140b610119802b8046600d2011983ac804660646))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x298066800a6077a00298019800a6005201458034805160a0e014583b08051609d204e28098c0e84026303a50098c10d40263040d0098c0b7c026301a90098c18e402630131018c4050601f601418075805060c1a014182f8805060cf6014181af810ea027f03a7009fc0e84027f03b5009fc1654027f05a5009fc0f540a5d00e781888039e019a) (ReplayFast.packedGroup 0 0x298009800a60622))))
def a6 : List (Nat × Nat) := [(0,0x77033c1740af0560100074036), (9,0x23), (11,0x1ac019c04e), (12,0xf106783041680af0510244118084), (13,0xd281f8074036), (17,0x78033c15e040), (20,0x428184042011), (23,0x65f2aa05381d00d006202200dc05e02a014009e00e), (35,0x32f06cc074036), (50,0x5a01d006c01a006), (51,0x2d483f80fc072), (52,0x364040), (56,0x11a02d00e803600d), (61,0x2f808003e81b00d406602b812c07801c00c0034014006), (62,0x3fc1f40f106783041680b3), (63,0x70331106941fc0cf02800c4040011), (64,0x7702c015e0ad0470100074036), (73,0x1a506782f815e040), (82,0x7883981b80cf066832814408c), (84,0xd626232aa06cc10007f03701840bc054028008003e011), (94,0xcbe16007883801a20cf04001780a0020), (101,0x75834019e0cd06202f815e040), (102,0x1888144085), (105,0x1e20e705802bc152085), (107,0x188cb501b306782bc11e08503f81c4092029), (112,0xb5016004282000fa07903081780a0020), (115,0x1d80d004281f40c205d), (122,0xe7068033c1900af04281fc0e2040), (128,0xe6072033c17c0af05402100e2040), (140,0x16a017409804281fc0e204902000a403e011), (144,0x3f81f80ee070036019c0c605f02e81700b405802bc15609d047022c108040), (152,0x2f00e805802a410a08003f81e40d0058), (155,0x1fc0e006701fc0be040), (156,0x6802d01600a90488238108040), (159,0x1f00e80700340192085), (160,0xaa816103401600a00490180080022008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf90031c137400c704770031c0a7400c7032b0031c042c00c7008b0031c18ec00c706310031c0dd400c7003102804017e076a005f81dc8017e0952005f826e8017e0746005f81d28017e04d2005f80d68172a003b03b5000ec0ee4003b04a9000ec136c003b04dd000ec0c44003b03a7000ec0e8c003b03a1000ec0ef4003b03a5000ec007400bf0051002fc013400bf0315002fc0c5c00bf00d3002fc10cc00bf04a1002fc172c00bf01b9002fc06c400bf0413002fc097c00bf0557002fc10d400bf040d002fc067400bf0227002fc151400bf029d02e140076076a001d81dc800760952001d826e8007609b6001d809180076023e001d8007800760616001d80678007601fe001d807680076064e001d818880076019a001d82778007609f2001d81a88007608fa001d81a98007608d2001d8288800760932001d8261800760746001d81d080076077a001d81d2800760646001d803480076002a001d820680076051e001d81468007604be001d82c580076092e001d83c780076058e001d816880076061a001d83788007600d6001d83c18007605c6001d83868007609a6001d83b981422002b0013000ac003c002b0015000ec0c44003b03bd000ec0334003b0069000ec1d84003b04e9000ec138c003b0507000ec0c1c003b04b9000ec0c2c003b03b5000ec0ee4003b04a9000ec136c003b00cf000ec03ec003b00ed000ec04f4003b0327000ec13bc003b04f9000ec0d44003b047d000ec0d4c003b0469000ec1444003b0499000ec130c003b0323000ec0b7c003b01a9000ec07bc003b01ab000ec0c64003b0329000ec04c4003b0639000ec1424003b02ff000ec018c003b005f000ec04cc003b06d7000ec021c003b030d000ec1bc4003b0787000ec1a2c003b0605000ec00740875008781da8021e0772008782548021e09ba0087815c8021e09b6008781888021e077a008783c78021e050208168035c0c4400d700cd0035c13bc00d704f90035c0d4400d704990035c130c00d703230035c1bc40df90015803480056060e0015825c8005606160015807680056027a0015818880056019a001582778005609f2001581a880056076a001581dc8005609520015826d8005609ba0015824c800560986001581d1800560742001581de80056074a00158191800560b5a0015821a8005605be001580f78005603ce001581478005606520015818c800560b160015824b800560f1e0015831c80056058e0015816880056061a0015802f800560de206fc8007c0ed4001f03b90007c12a4001f04db0007c1374001f03110007c0e84001f03bd0007c0e94001f000f000ac0b6c002b0053000ac015c002b004f000ac0164002b0315000ac0c4c002b0317000ac12e4002b0069000ac034c002b0309000ac10cc002b04a1000ac07fc002b04bd000ac079c002b019d02d64003e0026000f80148003e076a000f81dc8003e0952000f826d8003e019e000f807d8003e01d6000f81738003e09ba000f81888003e019a000f82778003e0932000f82618003e074e000f81d18003e0742000f81de8003e074a000f833d8003e0282000f821d8003e000e000f80028003e0626000f80198003e02d2000f80a68003e0a02000f82838003e09c6000f82748003e0ec2000f82648003e039a000f800a8003e0be6000f824e8003e001a000f8007801ae044e006b818a801ae09f6006b82d6801ae081a006b8137801ae0b96006b8147801ae07de006b812f801ae0b52006b81fc8104a002b03b5000ac0ee4002b04a9000ac1374002b0311000ac0334002b03bd000ac13a4002b0761000ac1324002b01cd000ac0b24002b00f9000ac03c4002b0327000ac13bc002b04f9000ac0d44002b047d000ac0d4c002b0469000ac1444002b04db000ac1264002b04c3000ac0e9c002b03a1000ac0e74002b039b000ac0e94002b02c7000ac10f4002b06e9000ac10fc002b00150035c0d9c00d7030d0035c134c00d704cd0035c115400d702790035c085400d700d30035c15fc00d7059f0035c067400d703190035c01ac010f014f0043c052c010f07270043c06b4010f01b50043c0c54010f04130043c021c015b025f0056c02b402a3062100a8c103402a3009900a8c0bec02a3023100a8c08bc02a307f102844053e08aa014f81da8053e0772014f82548053e09ba014f80e68053e09b6014f81d08053e0736014f81d28053e0b42014f82ba8053e045e014f82038053e07ba014f82068053e051e05a680a6c00a4029b02c900a6c0bd4029b00eb00a6c0c44029b00cd00a6c13bc029b04f900a6c0ed4029b03b900a6c12a4029b04db00a6c1374029b049900a6c130c029b03a100a6c0e6c029b03a500a6c002c029b05f300a6c0b1c029b043d00a6c1ba4029b043f00a6c0d94029b030d00a6c134c029b031700a6c1154029b027900a6c0704029b00d300a6c0514029b04c900a6c0854029b057f00a6c167c029b019d00a6c0534029f05a100a7c15d4029f022f00a7c101c029f03dd00a7c1034029f028f02d340536076a014d81dc805360952014d826e8053604f2014d818880536019a014d82778053609f2014d81a880536073a014d81cd805360646014d80a5805360eaa014d83938053601ca014d80d6805360a2a014d804480c520297052900a5c1d140ba9014581da805160772014582548051609ba014580e080516077a014581848051608720145836f805160ab6014582bf805160b3e014582d080516033a014580fb812f2006700130019c0b24006703110019c0334006704ef0019c13e4006703b50019c0ee4006704a90019c1374006704990019c130c0067039b0019c0ef4006704b90019c01a4006701cd0019c0c24006707610019c13a4006704e30019c141c006705010019c002c006705f30019c0b1c0067043d0019c1ba40067043f0019c0c34006704d30019c0c5c0067053f0019c1154006702790019c15fc0067059f0019c0674006704bd0019c07dc006705750019c101c006703dd0019c1754006705a70019c08fc0e95) (ReplayFast.packedGroup 3 0x6148031c0b7c00c703b50031c0ee400c704a90031c136c00c701690031c04f400c704dd0031c0e9c00c703a50031c018c010f01ef0043c08bc010f03290043c125c010f05e30043c0a24010f047702ab4018e0742006381d28018e086a006380d48018e0736006381f08018e0a460063816f8018e06160063817a8018e076a006381dc8018e09520063826d8018e09ba006381888018e074e006381de8018e0992006382a28018e06120063825e8018e00be0063818a8018e00c6008782ab8021e05120087824b8021e0f1e05848031c004c00c703110031c0ef400c700cd0031c0ed400c703b90031c12a400c704c90031c1d8400c704e90031c138c00c705070031c136c00c701690031c052400c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8782778021e09f2008781a88021e08fa008781a98021e09ba008781938021e0a1e008781d18021e0646008781138021e03de008781178021e0942008781948021e092e0087824f8021e0b46008783358021e048e008781908021e058e008780998021e063e008783f68021e0d120087836b8021e0f62008780868021e0176008783578021e0166) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x87821a8021e03520087818c8021e076a008781dc8021e09520087826d8021e02d2008781858021e019e0087817a8021e01fe0087807e8021e027a008781888021e019a) (ReplayFast.packedGroup 0 0x8780098021e001e0087800e8021e00c6008781d08021e074a))))))
def a7 : List (Nat × Nat) := [(7,0x58410a0680308160092011), (10,0x5841720b005482141000680308160092040), (14,0x16105802a410a0680308160092031), (25,0x2200a90428140080030010006002200b), (47,0x1ca0bb05802bc15a085), (49,0x16107403941720b005482140d006102c0104060010), (53,0xd9847810a06101f008003e00e), (67,0x16107603a01820b905802a410a0680308160092041), (162,0x6cc1dc0e006f02bc15209f048023810a041)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x983578002604de0009813580026062a0009819580026006e000982f4800260bca0009802e80026001200e98379803a60a0200e9807481c0a01e300130078c0c4401e300cd0078c13bc01e304f90078c0d4401e303230078c1bc401e300ff0078c11f401e303530078c0d5401e303b50078c0ee401e304a90078c136c01e304dd0078c126401e304c30078c0c9c01e3050f0078c091401e302470078c0c8401e3031f0078c11ac01e306890078c043c01e301110078c1204015900bf8185802fe076a00bf81dc802fe095200bf826d802fe019e00bf817a802fe01fe00bf8188802fe019a00bf8277802fe09f200bf81a8802fe08fa00bf81a9802fe06aa00bf826e802fe093200bf8261802fe064e00bf8287802fe074600bf81d0802fe064600bf824b802fe093e00bf82d1802fe048e00bf8190802fe058e00bf83f6802fe0f0600bf8087802fe022200bf8240802b200c700690031c007400c703090031c12e400c7030b0031c0ed400c703b90031c12a400c704db0031c033c00c702f50031c03fc00c703110031c033400c704ef0031c13e400c703510031c137400c704990031c130c00c703a30031c0e8400c703bd0031c0c8c00c70063005fc125c017f049f005fc168c017f0293005fc0c84017f02c7005fc16bc017f07ed005fc1e0c017f053d005fc044c0659006380098018e09720063807f8018e0622006380668018e09de0063827c8018e06a20063823e8018e06a6006381aa8018e076a006381dc8018e09520063826d8018e09ba0063824c8018e0986006381938018e0a1e006381918018e031e006381868018e0de200638031802fe048a00bf8123802fe064200bf818f802fe08d600bf8344802fe021e00bf8088802fe090200ac8031c0c4400c700cd0031c13bc00c704f90031c0d4400c703230031c12e400c7018f0031c0c3400c706f10031c0b4400c700690031c0c2400c703b50031c0ee400c704a90031c136c00c700cf0031c03fc00c700ed0031c0c9c00c7047d0031c0d4c00c704690031c144400c703550031c137400c704990031c130c00c7050f0031c0e9c00c703a30031c0e8400c703bd0031c162c00c702c70031c01ac00c702e30031c1be400c7070d0031c0c5c00c705090031c09dc00c701750031c0ae400c7029b0031c0c8400c705510031c00bc00c7010f0031c044400c704810031c02b400c704750031c09bc00c7026b0031c170400c701f30031c07d400c7057d0031c0fc40af5001d818580076076a001d81dc800760952001d826d80076019e001d807f8007601da001d8193800760622001d80668007609de001d827c8007606a2001d823e8007606a6001d8234800760a22001d81aa8007609ba001d824c800760986001d828780076074e001d81d1800760742001d81ce800760646001d813e80076051e001d814680076050a001d82c580076092e001d81638007602f2001d816880076061a001d83788007600d6001d8171800760df2001d838680076062e001d82848007602ea001d8190800760f06001d8087800760222001d824080076015a001d8334800760b52001d82c88007607ee077c800ac003c002b030b000ac03b4002b03b5000ac0ee4002b04a9000ac136c002b04dd000ac0e84002b03a5000ac0074002b04b9000ac01a4002b00150031c16b400c7040d0031c0a3c00c704970031c0e8c00c703a10031c0ed400c703b90031c12a400c704dd0031c136c00c7028f0031c162c00c702c70031c0fbc00c7028d0031c0c2400c703110031c033400c704ef0031c13e400c703510031c0e6c00c703bd0031c0c8c00c702d10031c063c00c7030d0031c1bc400c70063005fc12f4017f0523005fc06f4017f0097005fc01ac017f070d019640056003a0015825c80056076a001581dc8005609520015826d80056002a00bf80f7802fe02ca0328804bc0ed4012f03b9004bc12a4012f04dd004bc09dc012f0309004bc0c44012f03bd004bc097c012f0261004bc1f14012f076702094018e0622006380668018e09de0063827c8018e06a20063824c8018e0986006381d08018e074a006381918018e05ba006380f38018e0de6006382d68018e033a0063818b8018e0df20063825781b9a003b001d0031c003c00c7030b0031c0bd400c700f30031c03b400c703110031c033400c704ef0031c13e400c703510031c11f400c703530031c0d5400c703b50031c0ee400c704a90031c136c00c704dd0031c0c9c00c703a30031c0e8400c7039d0031c0e6c00c703bd0031c0e9400c703230031c018c012f05ad004bc1034012f02d5004bc0a3c012f028d004bc097c012f058b004bc125c012f078f004bc0b1c012f02d1004bc0c34012f0585004bc1bc4012f0223004bc021c012f04cf004bc0674012f0317004bc118c012f009b004bc187c012f077303504021e0622008780668021e09de0087827c8021e06a20087824c8021e0986008781918021e012e06ea8031c003c00c702f50031c0ed400c703b90031c12a400c704db0031c137400c700870031c0a3c00c7028900314021e0616008781888021e076a008781de8021e07720087824b8021e0f1e008781178161200c7000f0031c007400c700630043c0e84010f03a50043c10d4010f01a90043c0ed4010f03b90043c12a4010f04db0043c05a4010f030b0043c0bd4010f03110043c0ef4010f0087005fc1324017f0309005fc12f4017f00bf0078c125c01e3078f02c2402fe001e00bf8185802fe076a00bf81dc802fe095200bf826d802fe019e00bf8095802fe09ba00bf8188802fe019a00bf8277802fe048a00bf8123802fe064200bf818f802fe015a00bf8092802fe021a00bf8384802fe062a00bf810281282015b031f0056c0ed4015b03b90056c12a4015b04db0056c033c015b02f50056c03f4015b00fb0056c0c44015b00cd0056c13bc015b04f90056c0d44015b047d0056c0d4c015b04dd0056c0c9c015b050f0056c045c015b06af0056c02cc015b06570056c02d4015b00bf0056c1ec40c29) (ReplayFast.packedGroup 4 0x1d816380076076a001d81dc800760952001d826d80076019e001d807f80076064e001d818880076019a001d82778007609f2001d81a88007608fa001d81a98007608d2001d82888007606aa001d826e800760932001d8261800760a1e001d81d3800760746001d81ce800760736001d8191800760642001d8231800760f06001d817e80076021e001d8088800760226001d8240800760a12001d805680076095a001d800e800de050a00378334800de0b52003782c8800de07ee077c800ec0ed4003b03b9000ec12a4003b04dd000ec0c44003b029b000ec11d4003b01a5000ec0aa4003b0581000ec0f6c0e990009800980026001e0009805f8002605a20009800a8002606260009818580026076a000981dc8002609520009826d80026019e000980a48002601fe000980778002601da00098193800260622000980668002609de0009827c8002606a20009823e8002606a600098234800260a22000981aa8002609ba0009824c8002609860009828780026074e000981d1800260742000981de8002606460009825c8002600d200098183800260ec2000982748002609c60009828380026003a000980318002605be000980c780026045a00098186800260de200098078800260b16000981638002600d60009837c800260e1a0009818b800260a120009813b8002602ea0009814d8002606420009817d80026005e0009808d80026023e000980878002602220009824080026015a))
def a8 : List (Nat × Nat) := [(4,0xb082c010a0680308160092040), (10,0xb082c015208503401840b0049), (14,0x2c2100068033817c0b7058028411e08503081780b0049), (67,0x8f02140bc04101b808003e00e), (75,0x36610007f83a41cc0be05d82bc152085), (86,0x161072033010a06f030816009e049), (95,0xb082c01400850308160092010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a90016c136c005b04dd0016c047c005b011d0016c1264005b04c30016c0ef4005b00630016c1324005b002d0039c1d8400e703130039c13a400e700070039c138c00e701410039c141c004d0063807c8018e0622006380668018e09de0063827c8018e06a20063823e8018e00120063826c8018e001e006381858018e076a006381dc8018e09520063826e8018e04860063822c8018e073a006381cd8018e05860063801b8018e00c6007383e3801ce0d7e00738355801ce043205988031c0ed400c703b90031c12a400c704db0031c137400c7011f0031c047400c703110031c033400c704ef0031c13e400c703510031c11f400c700090031c136400c700fb0031c03b400c700eb0031c0d4c00c703550031c126400c704c30031c0c8c00c7032d0031c1e3400c703170031c017400c7043d0031c008400c706e10031c17cc00c706110031c19ec00c70361021d40176076a005d81dc801760952005d826e801760486005d817480176061a005d80c9819d2006f03b5001bc0ee4006f04a9001bc1374006f02c3001bc090c006f02e9001bc0c44006f00cd001bc13bc006f04f9001bc0d44006f047d001bc0d4c006f0355001bc136c006f02e3001bc1dcc006f032d001bc1e34006f009d001bc0c5c006f030d001bc064c0ce9002d8009800b60622002d8066800b609de002d827c800b606a2002d823e800b60012002d826c800b6064e002d81a9800b608d2002d8288800b6076a002d81dc800b60952002d826e800b6077a002d8264800b60612002d83b0800b609d2002d8271800b60a0e002d8013800b6006e002d8171800b60ee2002d83b581422004f03b50013c0ee4004f002d0013c009c0a0100378009800de0622003781de800de019a003781da800de077200378254800de0992003783b0800de09d200378271800de0a0e0037826d800de09ba0037808f800de02360037808e800de01f200378277800de09f2003781a8800de08fa003781a9800de08d20037824c800de0986003781d1800de074a003780a0800de0c6600378002800de05c200378280800de011200378046800de062a0037834b800de038e0037813681532001f03b50007c0ee4001f04a90007c136c001f04dd0007c047c001f011b0007c090c001f03110007c0334001f04ef0007c13e4001f03510007c11f4001f03530007c0d54001f03270007c0e8c001f03a10007c0e6c001f03bd0007c0e94001f02c90007c1194001f04b90007c1324001f03090007c003c006f049f001bc162c006f02d1001bc0644006f0175001bc0c34006f0317001bc123c006f06a1001bc18d4006f0633001bc1dac006f02df001bc0094006f0313001bc16b4006f040d001bc0fbc006f01db02914009600260025818880096077a00258066800960ec2002582748009609c60025828380096076a002581dc8009600da00258039800960de60025804181402001f00130007c0c44001f03bd0007c0334001f03b50007c0ee4001f04a90007c1374001f02c90007c1194001f04c90007c1d84001f04e90007c138c001f05070007c0c24001f04b90007c136c001f011f0007c046c001f02430007c1164001f04ef0007c13e4001f03510007c11f4001f03530007c0d54001f03270007c072c001f01cf0007c0714001f02950007c0c54001f03130007c0c5c001f06a10007c1dac001f06bf0007c0b8c001f01730007c0c34001f044f0007c1dec001f06350007c01b40f21000980958002601fe0009807680026027a0009818880026019a000982778002609f2000981a88002608fa000981a98002606aa000981da800260772000982548002609b60009826e80026064e000982878002605ea0009806780026001e000981858002600120025816d8009603a2002580bd800960396002580e780096038a0025814a800960516002581488009609720025826480096062a0025818980096062e002580b480096002a0025826980096003a00258092800960d42002583bf80096089a0025835f800960ee6002581638009602e60025817180096061a00258012801aa003b0311000ec0334003b04ef000ec13e4003b0351000ec11f4003b0353000ec11a4003b03b5000ec0ee4003b04a9000ec136c003b04dd000ec0c9c003b050f000ec0e9c003b03a3000ec0e94003b010d000ec042c003b0105000ec0424003b04fb000ec1a5c003b05a9000ec08e4003b050d000ec155c003b0477000ec0a74003b0329000ec01d40bc50015818880056019a001582778005609f2001581a880056076a001581dc8005609520015826d80056093200158261800560646001583f68005608f20015808a81e0a0013000f0004c0c2c001303b50004c0ee4001304a90004c136c001300cf0004c0bd40013012b0004c03fc001300fb0004c0c44001300cd0004c13bc001304f90004c0d440013047d0004c0d4c001303550004c1374001304990004c130c001303270004c143c001303a30004c0e94001303230004c0054001303130004c02fc00130009000ec0154003b0169000ec0074006f0289001bc0914006f0247001bc0c84006f031f001bc1fb4006f0037002ec049400bb0783002ec107400bb010d002ec040c00bb0485002ec11e400bb0315002ec10ec00bb0317002ec172c00bb0663002ec06c400bb00b7002ec12040a1900378188800de019a00378277800de09f2003781a8800de08fa003781a9800de06aa003781da800de077200378254800de09b600378193800de0a1e00378087800de022200378240802b2003b02d1000ec0bd4003b00f3000ec03b4003b0311000ec0334003b04ef000ec13e4003b0351000ec11f4003b0353000ec0d54003b03b5000ec0ee4003b04a9000ec136c003b0499000ec130c003b0327000ec143c003b03a3000ec0e84003b0323000ec162c003b02c7000ec05e4003b030d000ec1614003b06f1000ec021c003b0233000ec088c003b04cf000ec0074006f0175001bc0c5c006f009b001bc181c006f0611001bc1e7c006f06a1001bc1dfc0ee5) (ReplayFast.packedGroup 3 0x6381de8018e019a006380168018e00d2006383b08018e09d2006382718018e0a0e006381848018e09de0063827c8018e06a20063823e8018e00120063826c8018e076a006381dc8018e09520063826e8018e0972006381618018e01f2006380078018e06160063826d8018e023e0063808e8018e05fa006381218018e08b20063807d8018e06a6006381aa8018e0932006382618018e064e006383048018e0282006381728018e05a2006382298018e0ba6006382b18018e061a0063802e8018e0e5e0063829f8018e062e0063834881a82005b00130016c03e4005b03110016c0334005b04ef0016c13e4005b03510016c11f4005b00090016c1364005b000f0016c0c2c005b03b50016c0ee4005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3530016c0d54005b04990016c130c005b03270016c0ef4005b000f0016c0c2c005b002d0031c12e400c700690031c0b0c00c703090031c1d8400c704e90031c138c00c705070031c018c00e700030039c001c00e700050039c10ec00e703130039c00cc00e704530039c0c3400e7005d0039c14fc00e703170039c1dcc0d41006380098018e0622) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4a90016c136c005b04dd0016c047c005b011d0016c0c44005b00cd0016c13bc005b04f90016c0d44005b047d0016c0024005b04d90016c090c005b00f90016c03ac005b) (ReplayFast.packedGroup 0 0x16c004c005b03b50016c0ee4005b))))))
def a9 : List (Nat × Nat) := [(4,0x2c208503401840b0049), (7,0x5001c80e1067824410a06f), (10,0x5381c0085028013c09202f), (14,0x17807603a01a00cf04282000da06802c010405a029), (18,0x36608502080f4072029), (19,0x5a80428104042011), (22,0xb0839019e08503781a00b0049), (27,0x72038419e0c104281bc08203f), (46,0x1c20cf06082bc10a01e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d826d800b609ba002d8188800b6019a002d8277800b609f2002d81a8800b608fa002d8004800b609b2002d804e800b608ca002d8068800b6005a008f807d8023e01d6008f824c8023e0986008f818b8023e009e008f821f8023e008a008f833d8023e0282008f83438023e0d32008f82f98023e0876008f80028023e0626008f80068023e0066008f80e68023e062a008f80478028e093a00a380ff813c2008b03b50022c0ee4008b04a90022c1374008b04650022c1264008b04c30022c10fc008b04db0022c013c008b00d10022c04ac008b00f30022c03ac008b03a30022c0e94008b00f10022c01a4008b00ab0022c028c008b01250022c1894008b02fb0022c0b5c008b00410022c0c54008b01c902e540106087e0041802080116008a0105821d80416000606408081c0b0c020702430081c09d40edd00f18009803c605a200f181da803c6077200f18254803c609ba00f18232803c6093200f18261803c6087e00f1826d803c6009e00f18161803c6048600f18193803c6062200f18066803c609de00f1827c803c606a200f1823e803c606a600f18234803c60a2200f181de803c6061200f183b0803c609d200f18271803c60a0e00f18229803c6061a00f1829f803c601d200f183e7803c60a1200f1813a81dba01d303b50074c0ee401d304a90074c137401d304390074c0c2401d304990074c130c01d303bd0074c187c01d306250074c02dc01d302dd0074c00e401d3003d0074c12f401d303130074c10ec01d301cd0074c010401d3054f0074c07fc062900b7830f802de05aa00b781da802de077200b78254802de09ba00b7824c802de098600b78188802de019a00b781d0802de074a00b78267802de0de600b7833c802de062600b780e6802de03ce05ac804ec004c013b002d004ec0ed4013b03b9004ec12a4013b04dd004ec0c44013b00cd004ec13bc013b04f9004ec0d44013b047d004ec0024013b04d9004ec090c013b03a3004ec0e84013b03bd004ec12e4013b04c9004ec1d84013b04e9004ec138c013b0507004ec0274016f0317005bc02b4016f030b005bc02fc016f005b005bc0b44016f044f005bc1634016f017301864016e0972005b81da8016e0772005b82548016e09b6005b80268016e01e6005b82648016e012a005b83128016e0c3e005b81838016e01f6005b807c8016e05ce005b826e8016e0932005b82618016e0622005b80668016e016e005b80218016e0876005b801e8016e0d26005b83798016e00ee06328021c0b5c008704b90021c0ed4008703b90021c12a4008704c90021c0254008704db0021c0134008703070021c1374008703a30021c0e9400870043002dc010400b70791002dc0c5400b7005b0074c072c01d3054b0074c0b840c5100bf824c802fe098600bf81d1802fe074200bf8163802fe095e00bf82c6802fe0322030c805bc12e4016f03b5005bc0ee4016f04a9005bc1324016f0095005bc136c016f004d005bc0c1c016f00f9005bc03cc016f04dd005bc1264016f04c3005bc0e8c016f03a5005bc187c016f0625005bc0d64016f02d7005bc10ec016f0043005bc0104016f0791005bc0c54016f005b005bc072c016f054b005bc0b840c510095804780256012a07908056c0ed4015b03b90056c12a4015b04db0056c0134015b00fb0056c03ac015b04990056c130c015b00d10056c009c015b067b0056c0504015b043f0056c10ec015b00050056c17cc015b000b0280402760026009d818880276077a009d806680276076a009d81dc802760952009d8264802760ec2009d82748027609c6009d8283802760972009d80168027609ba009d82778027609f2009d81a88027608fa009d80048027609b2009d8121802760256009d80768027605ce009d826d8027600c6009d81968027602c2009d83b88027600e6009d8041802760616009d80688027600b2009d80928027605f6009d8013802760026009d81da802760772009d82548027609b6009d825c8027600b2009d8068802760622009d81de80276019a009d8264802760ec2009d82748027609c6009d82838027601f2009d826e802760932009d8261802760282009d831980276000e009d80028027605c2009d8189802760a02009d80e080276011204a08041c0ed4010703b90041c12a4010704dd0041c0e8c010703a10041c07140b15007381da801ce077200738254801ce09920073825c801ce062200738066801ce0ee200738277801ce09f2007381a8801ce093200738261801ce064600738163801ce02ee007380ba801ce061a00738185801ce0dc20073801081bf200c703b50031c0ee400c704a90031c137400c702790031c132400c703090031c090c00c704590031c0e6c00c703bd0031c0adc00c7053b0031c15e400c705c70031c177c00c704710031c05dc00c701750031c174c00c7055d0031c106c0e29002d81da800b60772002d8254800b609ba002d8188800b6019a002d8277800b609f2002d81a8800b608fa002d8004800b609b2002d8121800b608b2002d8173800b6064e002d81a9800b608d2002d8288800b606aa002d826d800b60a1e002d81cd800b6077a002d817e800b6005a006381f08018e07c6006383bf8018e07fa0063818b8018e0a120063815b8018e00c600738264801ce06120073829d801ce0af2007382e3801ce0bbe00738238801ce02ee007380ba801ce0ba6007382ae801ce083607148031c0c4400c700cd0031c13bc00c704f90031c0d4400c7047d0031c002400c704d90031c0ed400c703b90031c12a400c704dd0031c0c9c00c703530031c11a400c705110031c00b400c703e10031c136c00c7050f0031c0d5400c703e30031c0ff400c705090031c0adc00c7077f0031c0c5c00c7011f0031c047400c702fd0031c090c00c700fb0031c03ac00c704990031c130c00c704650031c070c00c7005d0031c085c00c7043d0031c1dbc00c702d10031c19ec00c701410031c1a6400c705f30031c10ec00c700050031c0c4c00c7049d0031c08a40065) (ReplayFast.packedGroup 3 0x5d0047c10f4011f04db0047c0344011f00fb0047c03ac011f00910047c19ec011f05f30047c023c0147043b0051c003406290091817180246076a009181dc8024609520091826e8024608ca0091818880246019a00918168802460042009180818024600d20091838680cb2011f03b50047c0ee4011f04a90047c1374011f03110047c0334011f04ef0047c13e4011f03510047c11f4011f00090047c1364011f009d0047c1194011f04990047c130c011f002d0047c0174011f043d0047c070c011f04db0047c0344011f00fb0047c03ac011f067b0047c0504011f06990047c17cc011f043b0047c0014011f03130047c1274011f00330047c07fc011f00910278400b6076a002d81dc800b60952))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b50010c0ef4004303b90010c0084014704530051c01a4014705070051c1d84014704e902714024601f600918075802460cf6009182f980246001a043a8047c0ed4011f03b90047c12a4011f04dd0047c0c44011f00cd0047c13bc011f04f90047c0d44011f047d0047c0024011f04d90047c0274011f04650047c1264011f04c30047c00b4011f) (ReplayFast.packedGroup 0 0x10c004c004303110010c03340043))))
def a10 : List (Nat × Nat) := [(16,0x42808403e011), (22,0x58419e0ae04281a00b0049), (32,0xaa8110036814009203001780b4056011), (33,0x140060024410a02f015809c04000b), (34,0x2c20e1067830410a06e034012405e021), (45,0x2c20c004882140dc05802480bc04000e), (49,0x3fc1c20cf064030015e085), (57,0x47819e0c0057823c10a07f), (65,0xd0057824411c085), (71,0xb0833c10a06802c012407e030), (72,0x15502c206802c0140092030016808002200e), (74,0x1b3042810407e02f), (78,0x58419e0c004281a00b0049), (86,0x5a80b082140d0058024810405e011), (91,0x36612e06082140dc03e01b00c005e00e), (95,0x1c20d0048821405e00f), (116,0xd984b82000c105f028010a06e01f00c005e00e), (120,0x1b3097038419e0c104281b805e021), (129,0x3fc1e20e1067830417c0a0)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c10056c1034015b028502504016e005a005b818b8016e058e005b81da8016e0772005b82548016e09ba005b81268020a005b03b50016c0ee4005b04a90016c1374005b04990016c130c005b043f0016c0c2c005b024d005f400260622000980668002609de0009827c8002606a20009823e80026076a000981dc8002609520009826e80026093200098261800260012002d826c800b6005a005b81908016e00b600ad8163802b60dd200ad823c802b6049a00ad804180c5a00b70013002dc0c4400b703bd002dc033400b703b5002dc0ee400b704a9002dc03ec00b704c9002dc1d8400b704e9002dc138c00b70507002dc0c2400b704b9002dc00b400b70321002dc13bc00b704f9002dc0d4400b7047d002dc002400b704d9002dc03fc00b700f3002dc0c9c00b70353002dc11a400b70511002dc136c00b70105002dc142400b70109002dc0c5c00b7004d002dc02b400b7030b002dc045400b7005b0095c048c0257044f01864048e0026012381da8048e0772012382548048e09ba012381858048e049a012382258048e056e0123826d8048e0622012380668048e074e012381d18048e073a012381cd8048e077a012381d28048e0322012383368048e0396012381418048e0516012381488048e062a0123808e8048e0fe20123817b81a6a023b03b5008ec0ee4023b04a9008ec1374023b0311008ec0ef4023b07cb008ec197c09790109818880426019a010982778042609f2010981a88042608fa010980048042609b2010981938042606a601098234804260a220109807f80426005a01098082804260a120109822580426076a010981dc8042609520109826e80426056e0109807d804260992010981848042609720109809e8042609b6010981d080426077a010981d2804260156010983e2804260a76010982bc804260b8e0109837a8042605fe0109837f80426065201098214804260c720109816f8042600ea010981898042603820109812f8103201f703b5007dc0ee401f704a9007dc136c01f7002d007dc0c8401f700c9007dc0c4401f700cd007dc13bc01f704f9007dc0d4401f7047d007dc002401f704d9007dc03fc01f70327007dc0d4c01f70469007dc144401f704dd007dc126401f704c3007dc0e9c01f7039d007dc0e6c01f703bd007dc0e9401f70323007dc0b0c01f70465007dc126c01f700a3007dc02ac01f70105007dc142401f7044b007dc085c01f700fb0084c1e0c0213069d0084c0c34021301930084c1dbc0213028f0084c0a240fe100fb8188803ee019a00fb8277803ee09f200fb81a8803ee08fa00fb8004803ee09b200fb8193803ee06a600fb8234803ee0a2200fb807f803ee005a00fb8190803ee093200fb8261803ee076a00fb81dc803ee095200fb826e803ee08ca00fb824d803ee020a00fb8284803ee089600fb8161803ee014600fb8055803ee042e00fb82e3803ee060200fb82bc803ee05fe00fb826d803ee019200fb80a4803ee01f60109809e8042606aa0109828780426077a010981918042602360109808b80426021e0109808880426090201098357804260cde010983e2804260d82010983768042609e2010981848042606560109818c8042600d201098042804260c56010983358042607320109834a804260c160109815280426016a04d68082c0ed4020b03b90082c12a4020b04db0082c0c84020b00c90082c0c44020b00cd0082c13bc020b04f90082c0d44020b04990082c130c020b03230082c044c020b070703c1402ae076a00ab81dc802ae095200ab826d802ae064200ab8064802ae062200ab8066802ae09de00ab827c802ae06a200ab826e802ae093200ab8261802ae064600ab817e802ae04ee00ab83c1802ae0e0e032c8051c0c84014704990051c130c014703b50051c0ee4014704a90051c1374014704650051c126c014702c90051c0b0c014704db0051c0324014703270051c0c44014700cd0051c13bc014704f90051c0d440147047d0051c0d4c014704690051c14440147039d0051c0e6c014703230051c0c5c0147059b0051c0454014707830051c1c1c0147069d0051c14240147030d0051c0864014701930051c192c01470281032340276076a009d81dc802760952009d826d8027609ba009d818880276074e009d81d1802760742009d81de80276074a009d8069802760866009d82e5802760a9a009d80d880276041a009d82098027604be009d8206802760aae009d80f78027608ee04408047c0c84011f04990047c130c011f049b0047c0ed4011f03b90047c12a4011f04db0047c0324011f03270047c0c44011f00cd0047c13bc011f04f90047c0d44011f047d0047c0d4c011f04690047c1444011f04dd0047c0e8c011f03a10047c0ef4011f03a50047c0c8c011f02db0047c014c011f00570047c047c011f004f0047c0164011f03150047c0c4c011f07830047c0c5c011f00690047c034c011f02f30047c1c1c011f069d0047c0c24011f04330047c1424011f030d0047c14fc011f05cb0047c09dc011f07c30047c1bec011f025f021a400b60622002d8066800b609de002d827c800b606a2002d823e800b60012002d826c800b6076a002d81dc800b60952002d826d800b609ba002d81d1800b6074a002d8121800b6013a002d8161800b608ca002d80168023e04f2008f80e18023e011e00a380298028e00ae00a3818a8028e062600a380698028e086600a3814d8028e0b9600a3812f8028e036204128047c0ed4011f03b90047c12a4011f04dd0047c0c44011f00cd0047c13bc011f04f90047c0d44011f047d0047c0024011f04d90047c0274011f04650047c00b4011f005d0047c0084011f04990047c130c011f043d0047c070c011f04db0047c0344011f00fb0047c03b4011f00eb0047c0c9c011f03530047c11a4011f05110047c0c8c011f008f0051c19ec014701410051c1a64014705f30051c10ec014700050051c0c4c014703610051c1274014700330051c1844014702290051c087c014706e10051c040c0a11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xad8254802b609b600ad8188802b6019a00ad81de802b6097200ad8264802b600b200ad80b0802b60ec200ad83b8802b609d200ad8346802b609c600ad8283802b6004e00ad8280802b60be600ad81bb818ca011300130044c0c44011300cd0044c13bc011304f90044c0ed4011303b90044c12a4011304db0044c1374011304990044c130c011303a10044c0ef4011303a50044c00b4011303170044c016c0113030b0044c1ba40113043d0044c134c0113005d0044c12e4011304c90044c018c011300590044c1d840113032d0044c13a4011307710044c0584011304e30044c141c011300270044c18cc011306350044c0b84011302df0044c0dbc011300250044c1404011303130044c0224015b) (ReplayFast.packedGroup 2 0x5fc0084017f03b5005fc0ee4017f04a9005fc1374017f01c3005fc03b4017f00eb005fc136c017f0311005fc0334017f03a1005fc0e94017f042b005fc021c017f022f005fc1a64017f04cf005fc0c4c017f019d02d6402b6002600ad807c802b601d600ad81da802b60772))))
def a11 : List (Nat × Nat) := [(4,0x16104281a00b0049), (22,0x70821405e00f), (45,0x70824410a00f), (68,0x2800e106402140b200f), (71,0xa7040019c0c10428124062011), (78,0x1820b005782b4152085), (81,0x5381c20ce06082b810a049), (85,0x5381de0ce057821409200e), (86,0x58418008503f814002200e), (95,0x5841820af05082140bc049020807c02200e), (130,0x29c0ce04281fc09200e), (142,0x4001fe0ee07202cc13e085), (145,0x4b81fe0e1059827c10a06e01800bc02000e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f82f98023e0006008f81898023e0876008f81308023e06c6008f80068023e0c46008f818a8023e05aa07a08044c0ed4011303b90044c12a4011304db0044c0c94011300cf0044c0c44011300cd0044c13bc011304f90044c0d44011304990044c130c011303230044c1fb4011306e903c1401160026004580048011605de0045807f80116076a004581dc8011609520045826d801160932004582618011606220045806680116077a0045804780116062e0045805f8011606160045806880116009e0045809580116008a0089805180226097200898264802260ec20089804a8022609d2008983438022609c6008982838009a008b00090022c0bbc008b008f0022c02fc008b012b0022c0c5c008b03b50022c0ee4008b04a90022c136c008b030b0022c013c008b00d10022c0b9c008b00f90022c0224008b03270022c0c44008b00cd0022c13bc008b04f90022c0d44008b047d0022c0d4c008b04690022c1444008b04dd0022c1264008b04c30022c0e74008b039b0022c04cc008b00450050c04c4014306870050c0c34014305990050c0b8c014300a1009ec177c0a11013381da804ce077201338254804ce09ba01338121804ce08b20133818b804ce09b601338027804ce064e01338188804ce019a01338277804ce09f2013381a8804ce08fa013381a9804ce08d201338288804ce093201338261804ce097201338264804ce015a0133804a804ce0a1201338343804ce056e01338168815b2026302430098c0b0c0815012b818b804ae0622012b8066804ae09de012b827c804ae06a2012b823e804ae06a6012b81aa804ae076a012b81dc804ae0952012b826d804ae09ba012b8193804ae0a1e012b81ce804ae0736012b808a804ae0d42012b83bf804ae09a6012b815b804ae089a012b8121804ae0ada012b8355804ae0d7e012b80c481662017f0013005fc023c017f0317005fc0b9c017f00f9005fc0224017f00ed005fc0c44017f00cd005fc13bc017f04f9005fc0d44017f047d005fc0d4c017f0355005fc0ed4017f03b9005fc12a4017f04db005fc1374017f0499005fc130c017f0327005fc143c017f03bd005fc0c8c017f02c9005fc1194017f04b9005fc1324017f0761005fc0254017f04e9005fc138c017f0507005fc02fc025700e30095c0c340257044f0095c1bf4025703850095c1b5c025703930095c183c0257012b0098c1dfc001d012b825c804ae076a012b81dc804ae0952012b8264804ae012a012b826d804ae009a012b807c804ae01e6012b824c804ae0986012b830f804ae0c4a012b81ae804ae0086043a8084c004c021303b50084c0ee4021304a90084c1374021302b70084c1164021304db0084c0b24021304650084c12e40213004d0084c0934021303110084c0334021304ef0084c13e4021303510084c11f4021303530084c0d54021303270084c143c021303a30084c0e84021305df0084c1afc0213058b0084c0bdc0213077f0084c072c0213069b018a4038e076a00e381dc8038e095200e3826e8038e049a00e381d18038e074200e380c88038e02e6058c805fc0ed4017f03b9005fc12a4017f04dd005fc1194017f04c9005fc0c24017f04db005fc12e4017f004d005fc03fc017f00f3005fc0c9c017f0311005fc0334017f04ef005fc13e4017f0351005fc11f4017f0353005fc11a4017f0511005fc1264017f04c3005fc0c8c017f0321005fc0414017f00c9005fc0454017f0509005fc1e0c017f0123005fc1a740619008f81738023e01f2008f80448023e01da008f81888023e019a008f82778023e09f2008f81a88023e076a008f81dc8023e0952008f826e8023e0932008f82618023e0646008f8047802fe08ca00bf8185802fe097200bf8264802fe049a00bf80e2802fe010600bf824b802fe02ea00bf80b8802fe05a200bf8190802fe061a00bf834e802fe091e06fc8047c004c011f02e70047c03e4011f00890047c0bbc011f00ff0047c03ac011f03270047c0c44011f00cd0047c13bc011f04f90047c0d44011f047d0047c0d4c011f04690047c1444011f03b50047c0ee4011f04a90047c136c011f04dd0047c1264011f04c30047c0ef4011f00d10047c02fc011f01050047c02ac011f05090047c0adc011f044b0047c023c01c704b90071c132401c700590071c0c2401c707610071c14ec01c706f50071c13a401c703290071c138c01c700e30084c141c021300270084c14040213060d0084c17cc0213000b0084c000c0875008f81938023e0622008f80668023e09de008f827c8023e06a2008f823e8023e06a6008f82348023e0a22008f807f8023e020a008f82848023e0896008f81da8023e0772008f82548023e09ba008f815b8023e0156008f80758023e09b6008f81d38023e073a008f81cd8023e077a008f81d28023e042e008f80478042601f601098168804260042010983b780426061a0109814780426051207f0807dc0ed401f703b9007dc12a401f704dd007dc070c01f704db007dc034401f70499007dc130c01f70699007dc183401f705f3007dc0c4c01f70003007dc027401f7043b007dc0034062900bf8075802fe05ce00bf8193802fe062200bf8066802fe09de00bf827c802fe06a200bf823e802fe06a600bf8234802fe0a2200bf81da802fe077200bf8254802fe09b600bf826e802fe074e00bf81d1802fe073a00bf81cd802fe08b200bf8121802fe04f200bf805f803ee0a1200fb815b803ee00c600fb83e3803ee0ada00fb82b2803ee038600fb810b803ee07c600fb8168803ee0af200fb82e3803ee08e200fb8395803ee0ba600fb8390803ee047600fb83f0803ee053600fb802f803ee04be00fb818a803ee062600fb802981a62017f03b5005fc0ee4017f04a9005fc1374017f0243005fc1164017f04db005fc0344017f00ed005fc0c44017f00cd005fc13bc017f04f9005fc0d44017f0499005fc130c017f0323005fc02b4017f02c3005fc0174017f056d005fc0084017f06e1005fc02fc01f70069007dc1c340df9) (ReplayFast.packedGroup 3 0x3b50029c0ee400a704a90029c136c00a702db0029c014c00af00570050c0164014303150050c0c4c0143009d025c4023e01e6008f80758023e076a008f81dc8023e0952008f826d8023e09ba008f80278023e062e008f804780286038600a1807d8028600a600a1802b80286062a00a1804e80c4a011f03b50047c0ee4011f04a90047c1374011f02790047c0c9c011f03110047c0334011f04ef0047c13e4011f03510047c11f4011f03530047c11a4011f05110047c0ef4011f04c90047c02b4011f03090047c1424011f02b50047c1134011f053b0047c0a940af1004f81da8013e0772004f82548013e09b6004f826e8013e0932004f82618013e0742004f81d28013e009e008f83068023e0d32))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x57827c8015e06a20057823e8015e06a6005782348015e0012005780228015e064a0057806e8015e0d2a005781608015e00a6005781918015e01aa0057826b8015e05de005780778015e073a005781cd8015e013a0057832a8015e0626005783938015e000e005782ba8015e0c86005780c18015e07be0057816f8015e0aaa005781f78120a00a7) (ReplayFast.packedGroup 1 0x5781da8015e0772005782548015e09ba0057818b8015e03860057810a8015e0afe0057816a8015e0622005780668015e09de))))
def a12 : List (Nat × Nat) := [(34,0x16107082140d0049), (39,0x4b82200f904281b80a0049017808002200e), (41,0x578214062011), (43,0xb083b81bc0c1056827c11c085034012405c011), (68,0x5381c009004281b809e049), (71,0x5841f20d706782140dc050024808002200e), (113,0xe1067827c122085), (125,0x11006082bc10a049018008002200e), (132,0x12e07f838419e091047021405e00e), (152,0x1e20e106c033c18209f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25d002bc020c00af0413002bc05d400af0321002bc041400af0783002bc142400af0117002bc1abc00af02a5002bc15ec00af03f7002bc16a400af031f002bc02ec00af00b303bb400d605a2003581da800d6077200358254800d609ba003580e2800d6011e00358186800d6009600358192800d600ae00358035800d6006a0068804cc0ed4013303b9004cc12a4013304dd004cc07140133008f004cc0c340133004b004cc0c44013300cd004cc13bc013304f9004cc0d4401330325004cc0c8c013306f1004cc0b24013300d5004cc1b5c013304db004cc033c013302e7004cc0e8c0133046f004cc127c01330247004cc0c840133031f004cc116c013307b1004cc02ec01330117004cc1914013300b9030a4023e076a008f81dc8023e0952008f826e8023e038a008f81d18023e0742008f80b88023e031e05a28025c0c44009700cd0025c13bc009704f90025c0ed4009703b90025c12a4009704dd0025c1264009704c30025c0e8c009703a10025c0b1c0097046b0025c162c009702450269400d6076a003581dc800d609520035826e800d60582003580e2800d6059200358193800d6062200358066800d609de0035827c800d606a20035823e800d606a600358234800d60a220035826d800d6093200358261800d606460035813e800d6051e0035812c800d604ba00358041800d6092e00358209800d6058e003580ba800d602e200358168800d6044600358082800d6064200358186800d60a12003583f6800d6054a003582bd800d60dce00358158813c2002302c90008c0ed4002303b90008c12a4002304db0008c0c94002300cf0008c0c44002300cd0008c13bc002304f90008c0d440023047d0008c0d4c002303550008c1374002304990008c130c002303270008c0e8c002303a10008c0c8c002300150008c134c002302450008c0044006b0313001ac012c006b00350047c0744011f02c10047c162c011f04970047c0b1c011f01730047c0b44011f030d0047c1bc4011f00890047c01ac011f06070047c1844011f00570047c01a4011f079f0047c0974011f02230047c1ac40d410089804d802260df20068802bc0c4400af00cd002bc13bc00af04f9002bc0d4400af0323002bc1bc400af02d1002bc0ed400af03b9002bc12a400af04dd002bc0b0400af0499002bc130c00af006b002bc1bac00af0069002bc133c00af022f002bc0a9c090500358009800d6076a003581dc800d609520035826d800d6009600358188800d6019a003581de800d6097200358264800d602d2003583b0800d6012a00358274800d609c600358283800d60a0200358015800d60c6600358012818d2002302c90008c0ed4002303b90008c12a4002304dd0008c0c44002303a10008c0ef4002303a50008c073c002302610008c125c0023040d0008c1e3c002301ef02c2400360622000d80668003609de000d827c8003606a2000d823e8003606a6000d8234800360012000d802280036064a000d806e800360d2a000d81da800360772000d82548003609b6000d80678003601fe000d80798003601d6000d81aa8003609ba000d824c800360986000d8193800360a1e000d81d080036074a000d8185800360052000d801a80036023e000d800880036062e000d800a80036087e000d8350800360efe000d8269800360c1a000d834c800360be6000d815a800360d62000d8001800360626000d8171800360876000d81308003606c6000d80068015e0c4e0057818a8015e05aa07a08008c0ed4002303b90008c12a4002304db0008c1374002300350008c047c0023011b0008c0bf4002300450008c0c940023030b0008c00a4002303230008c0c44002300cd0008c13bc002304f90008c0d44002300090008c0354002304d70008c11f4002303530008c11a4002300dd0008c1a54002300f90008c0c9c002305110008c0e84002303a50008c004400af0313002bc070400af0261002bc103400af0435002bc0b7c00af01ef002bc06a400af0635002bc12e400af04c9002bc0c6400af02e3002bc123c00af0099002bc0c3400af0509002bc118400af02b5002bc0a940af10011816c80046076a001181dc8004609520011826d8004609ba0011801a80046023e0011817e80046008a00118192800460616001180148004606460011818880046019a001182778004609f2001181a88004600120011806a8004609ae001180678004601de001180758004609320011826180046077a00118003800460d32001182f880046058e0011837480046087a001181af8004609a6001181868004608760011822a8004606b6001180088015e0c860057825c8015e0992005782ad8015e00da005781848015e099e0057836f8015e03060572801ac0114006b0325001ac0c2c006b0029001ac0c8c006b0311001ac0334006b04ef001ac13e4006b0351001ac0024006b00d5001ac135c006b047d001ac0d4c006b0469001ac0374006b0695001ac0ed4006b03b9001ac12a4006b04db001ac033c006b02ef001ac03fc006b04dd001ac1264006b04c3001ac0ef4006b0089001ac134c006b008f001ac0b1c006b043d001ac10fc006b030d001ac0c5c006b0455001ac09e4006b0011001ac12e4006b04c9001ac156c006b0309001ac0514006b06df001ac1684006b0573001ac060c006b064d001ac0f7c006b0541001ac0a4c006b028f024140046062e00118029800460622001180668004609de0011827c8004606a20011823e8004606a6001182348004600120011802280046064a0011806e800460d2a001181da800460772001182548004609ba001181d080046074a001180e180046042a001182bf8004605aa0011802b80046062a00118008800d6062600358130800d603de040c8008c004c002300450008c0c94002300290008c0024002300df0008c0ed4002303b90008c12a4002304db0008c033c002300ef0008c03ac002303110008c0ef4002300070008c17c4002304250008c0044006b00350050c1404014304e90050c138c0a0d) (ReplayFast.packedGroup 3 0x9b826e8026e0582009b81938026e0622009b80668026e09de009b827c8026e06a2009b823e8026e06a6009b82348026e0a22009b81aa8026e09b6009b824c8026e0986009b82878026e077a009b81918026e0642009b80558026e020a009b83c18026e0a12009b80888026e021e009b81528026e0af6009b82408026e0ab2009b82418026e08ee009b80f58026e08a2009b818c8026e055e009b804f813c200af03b5002bc0ee400af04a9002bc136c00af00cf002bc0c9c00af0311002bc033400af04ef002bc13e400af0351002bc11f400af0353002bc11a400af0511002bc137400af0499002bc130c00af050f002bc0e9c00af03a3002bc0c8c00af027d002bc0a3c00af0285002bc096400af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3580e2800d6064a0035806a800d609ae0035836b800d608fa003581a9800d608d20035806e800d60d2a0035826d800d6019e00358177800d6058200358047800d6013200358186800d6006a005780258015e05c60057802b8026a013f03b5004fc0ee4013f04a9004fc1374013f0245004fc05d40105009b81718026e076a009b81dc8026e0952) (ReplayFast.packedGroup 1 0xd6064600358188800d6019a00358277800d609f2003581a8800d6013e00358190800d60fda003581da800d6077200358254800d609ba))))
def a13 : List (Nat × Nat) := [(6,0x16104802140d0049), (8,0x14e0a004b823c0f907003601ae091042812405e018), (26,0x29c14c08f03801820af04882140b2049), (37,0xb0048821403e00f), (68,0x31180fc05e01f), (71,0xc1057827c122085), (79,0x6782bc122085)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5180ae8014602ae00518067801460d2a0051812e801460176005181958014600aa005181898014603820051802f80146081a0051818a8014605be005180288022e01160628802ac12e400ab0055006fc01b40c6900d581da80356077200d582548035609ba00d581d080356074a00d580e0810d2019f00db0335402fe07c600bf81da802fe077200bf8254802fe09b600bf8193802fe0a1e00bf8188802fe019a00bf8277802fe09f200bf81a8802fe08fa00bf81a9802fe06aa00bf81f0802fe07fa00bf825c802fe02c200bf8264802fe0ee200bf826e802fe074200bf81d2802fe05ba00bf8379802fe017e00cf81948033e025e00cf806d8033e0c0600cf80ae8033e02ae00cf831c8033e0ef600cf816f8033e00ea00cf818a8033e062600cf80df8033e033a05ac805fc0ed4017f03b9005fc12a4017f04c9005fc0c44017f00cd005fc0b74017f06f3005fc0f8c017f04db005fc0c9c017f050f005fc13bc017f04f9005fc0d44017f047d005fc0d4c017f0355005fc0f84017f03fd005fc12e4017f0161005fc1dc4017f04dd005fc0e84017f03a5005fc0974017f00bb005fc0cac017f06c5005fc0b6c017f0055005fc0c4c017f019d021a402ee076a00bb81dc802ee095200bb826e802ee04ba00bb81d3802ee074a00bb8132802ee053a0556805cc0ed4017303b9005cc12a4017304c9005cc0c24017304db005cc137401730311005cc0e8c0173039d005cc0ef4017303a5005cc0adc0173076b005cc178401730747005cc1bd4017305c7005cc0f84017306ff005cc14dc01730531005cc1c440173072b005cc077c017305c3005cc159401730297005cc0a240173057d005cc1534017302d702c3402d6001200b58015802d6076a00b581dc802d6095200b58264802d6061200b5825c802d605ce00b58193802d6062200b58066802d609de00b5827c802d606a200b5823e802d606a600b58234802d60a2200b5826d802d609ba00b581d0802d6077a00b581d2802d6064600b58179802d600ae00b58190802d60e0e00b5834e802d60a1200b58186802d6056e00b5813b802d60a7600b583e2802d60dea00b582bc802d60b8e00b581f0802d60dfe00b58050802d6058e00b580b8802d6061600b5802c802d6016600b5826b802d60a6e00b58395802d60a6200b5805a802e6070a00b980eb802e60aca00b983d7802e6052e00b98147802e6000e00b9820680c4a016703e30059c0ed4016703b90059c12a4016704dd0059c0adc016704db0059c0c44016703a70059c0ef4016703a50059c0f5c016707170059c02b40167028f0059c0a240fdd00ad81f1802b6076a00ad81dc802b6095200ad826e802b6074e00ad81d1802b6073a00ad82b2802b60e3600ad8133819a2014305c70050c15e4014306f50050c1984014305370050c12f4014303df0050c07ec0ae9005781798015e076a005781dc8015e0952005782648015e0612005781888015e019a005782778015e09f2005781a88015e09ba005781ce8015e0736005781de8015e0646005781218015e04f2005780318015e065a005783708015e061a005780bb8015e0dbe005782e88015e0b4e005780228015e0a52005783a28015e0e6e005781f98015e0aea005782bf8015e0b3a005782038015e037e0057816b8015e080205868022c0ef4008b03090022c1b7c008b03b50022c0ee4008b04a90022c1374008b039d0022c0f74008b05750022c1c9c008b04010022c07dc008b059f0022c1674008b01c10372400c6076a003181dc800c609520031826d800c609ba00318188800c6074e003181de800c6074a00318143800c6051a0031814a800c605760031815f800c60b3e003182bf800c607f2003181f9800c60826003182ab800c608ee04408015c004c005703110015c0ef4005700cd0015c0ed4005703b90015c12a4005704c90015c1d84005704e90015c138c005705070015c0c24005704b90015c13bc005704f90015c0d44005704db0015c1374005703270015c0c8c005703250015c05a4005700110015c0034005702f30015c1bc4005706a70015c1c140057030d0015c134c005702750015c14ec005701770015c027c0057055b0015c191c005705730015c16840057029303264004600260011818880046077a0011806680046076a001181dc80046095200118264800460ec2001182748004609c6001182838004609720011801580046006205008006c0c44001b00cd0006c13bc001b04f90006c0d44001b03b50006c0ee4001b03230006c17f4001b05f90006c037c001b00d50006c1404001b00e5036b40026002600098193800260622000980668002609de0009827c8002606a20009823e8002606a600098234800260a22000981aa80026076a000981dc8002609520009826d8002609ba0009824c80026098600098287800260746000981d080026077a000981918002601da000980798002601f20009807e8002601fe000980048003605de000d802280036064a000d80678003601ba000d806f8003601aa000d834a800360dae000d826b80036001a001180088015e062e005780e28015e013e005781908015e0fda0057801a8015e0972005782648015e0612005783b08015e09d2005782718015e0a0e005782808015e0056005780728015e00ae00a181638028608d600a182c580286061a00a1814980286050200a1812380286063e00a1805d80286013600a1808880286021e00a1808980286090200a1808e814220137061b004dc103c013700b9004dc10ec0137035f02fa4026609b60099826e80266022e0099808f802660bee009981bb818ca00af0309002bc0c8400af03b5002bc0ee400af04a9002bc136c00af00cf002bc0c9c00af0311002bc033400af04ef002bc13e400af0351002bc11f400af0353002bc11a400af0511002bc0d5400af04dd002bc126400af04c3002bc143c00af0323002bc02ac00af0105002bc1e0c00af0509002bc044400af010f002bc0ad400af0481002bc047400af030d002bc123c00d5) (ReplayFast.packedGroup 3 0xd781cd8035e07da00d781f98035e01aa00d781898035e01ae00e582e8803960ce200e582bf803960b3a00e583a2803960aba00e580df8039605ae00e582ba803960b0e00e582008101a01bf03b5006fc0ee401bf04a9006fc137401bf039b006fc0f9401bf05290045402fe093200bf8190802fe020a00bf802d81ba2011702430045c1cdc0ba50051825c80146076a005181dc8014609520051826d8014602c20051826480146062200518066801460ee2005181848014609de0051827c8014606a20051823e8014606a6005182348014606aa0051826e80146064e00518287801460742005181de80146074a005181f08014607c6005181fe80146017e0051818c80146097a0051809a801460c06))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4a9006bc137401af0243006bc035c01cb05a70072c174c01cb01770072c1cbc01cb055d02b14035e002600d781738035e01be00d7804f8035e076a00d781dc8035e095200d7826e8035e048600d781748035e017200d781968035e05ea00d781888035e077a00d780668035e099200d783b08035e09d200d782718035e0a0e00d7826d8035e073a) (ReplayFast.packedGroup 0 0x6bc027c01af03b5006bc0ee401af))))
def a14 : List (Nat × Nat) := [(4,0xb082140d0049), (6,0x5a80b0021410006102f0140092020), (8,0x6002140c2021), (21,0x5801c00c005782140a0049), (24,0x10107703841960c705f02bc11c085), (34,0x1b307703781ae0c7057827c11c085), (40,0x1ca0c005782140fe06802f015c092020), (42,0xa0030010007101f00dc052020), (43,0x38419e0c806002bc10a05f), (69,0x7883b81d60e106f035819e0c6), (76,0x1a40a6050018008003781700a004d02500f804001d), (77,0x5540a705300dc05e02e01640a004f026812809200f), (80,0x2000ff07703981bc0be05a02cc13e08e), (86,0x2000fc07283841bc0d806b834019c085), (89,0x3fc1f80fb07b83941c20de06b833813e085), (90,0x6002bc10a06802f8140092020), (92,0x1fe0ee07083781ac0c806002f815e085), (93,0x7e83e41ca085), (95,0x29c0e106702140fe049), (103,0x17804001e40ec06802b8124082037), (106,0xe805782a414c085), (107,0x8003b81ce0e106f035819e0c005f02bc10a049), (111,0x7703ac1c20de06b033c190085)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4690003c1444000f00050003c0c5c000f04990003c130c000f03210003c11e4000f002b0003c0414000f05090003c0054000f04c90003c0c24000f03bd0003c0c8c000f04db0003c0454000f07830003c1a74000f030d0003c00ec000f076b0003c0f84000f00750003c12e4000f00950003c0e84000f039b0003c0e94000f03190003c148c000f003d0003c09f4000f02810003c0a0c000f04350003c0c4c000f00390003c01b4000f0007001fc1a3c007f019101854001e0972000781da8001e0772000782548001e09b6000780028001e062e000780268001e0746000781d08001e092e000782db8001e000600078003800fe007e0642801ec0ef4007b04bd001ec0c44007b03b5001ec0ee4007b04a9001ec1374007b003b001ec1dac007b03e1001ec0adc007b05e1001ec1bd4007b05c7001ec1774007b00b3029b400ee0436003b810e812f2005700130015c0ed4005703b90015c12a4005704db0015c0c84005701150015c1264005704c30015c11e4005704b90015c1324005700950015c0134005703110015c0ef4005700cd0015c1d84005704e90015c138c005705070015c0c24005703070015c13bc005704f90015c0d440057047d0015c0c8c005700c10015c0314005700c70015c0564005700030015c18940057061f0015c0b240057000b0015c113c005700110015c0c34005704d90015c048c0057032d0015c0584005707070015c1a7c005706010015c01840057007903794002e05aa000b825c8002e076a000b81dc8002e0952000b82648002e012a000b826d8002e009a000b81838002e09ba000b824c8002e0986000b81888002e019a000b81d08002e0086000b821d8002e0076000b801e8002e0626000b82678002e0de6000b80e78002e0956000b803b8002e0fc603288002c0ed4000b03b90002c12a4000b04c90002c12e4000b00090002c0b9c000b03110002c0334000b04ef0002c13e4000b03510002c1374000b04990002c130c000b03230002c02d4000b002b0002c0144000b00c30002c0304000b00c70002c018c000b03210002c000c000b02c90002c0934000b005b0002c0714000b00830002c05c4000b04970002c0c34000b02d10002c1a74000b048f037e4000e0026000381888000e077a000380668000e076a000381dc8000e0952000382648000e0ec2000382748000e09c6000382838000e09720003826d8000e0932000382618000e0616000383748000e00b2000380138000e0c1a000382f98000e0006000580028002e0876000b80058140200c700130031c0bd400c703110031c0ef400c700cd0031c0ed400c703b90031c12a400c704c90031c1d8400c704e90031c138c00c705070031c12e400c704db0031c137400c703a10031c0e6c00c703a50031c0ba400c704590031c090c00c702790031c027c00c700630064c0c2c0193032d0064c0164019300270064c1dc4019301610064c01cc019306330064c18d4019305a70064c0b7c019300250064c0c4c019301c10064c034c0193040d0064c14a40193028d0064c01140193055d0338402d6062200b58066802d609de00b5827c802d6076a00b581dc802d6095200b5826d802d6019200b58068802d609a600b5804f80c2a00a300130028c0c4400a303bd0028c033400a303b50028c0ee400a304a90028c132400a307610028c13a400a304e30028c141c00a303090028c12e400a300090028c0b9c00a303270028c13bc00a304f90028c0d4400a3047d0028c0d4c00a304690028c144400a304dd0028c00ac00a300750028c02b400a300b50028c02fc00a305090028c0adc00a3053b0028c1dac00a305e10028c02e400a305c70028c014401af06ff006bc113c01af00b30186402d6002600b58004802d6005600b58056802d600ea00b58188802d6077a00b58066802d6076a00b581dc802d6095200b58264802d60ec200b58274802d609c600b58283802d6097200b58173802d6013e00b5802b802d6061600b58013802d6003e00508056c0ed4015b03b90056c12a4015b04dd0056c09dc015b02790056c02fc0659001f80098007e0622001f81de8007e019a001f81da8007e0772001f82548007e0992001f83b08007e09d2001f82718007e0a0e001f81848007e0972001f826d8007e0932001f82618007e0646001f81718007e0dbe001f829d8007e061a001f81968007e02c2001f805f8007e013e001f81858007e00b2001f821e8007e0dfa001f800f802b6015e00ad8346802b60be600ad8319802b606ee0500803ac116400eb044b003ac02fc06590051805a8014600120051801580146076a005181dc801460952005182648014606120051817380146064e0051818880146019a005182778014609f2005181a88014608fa005181a98014608d2005182888014609b60051826e80146073a005181cd80146077a00518028801d600ea00ad8284802b6056e00ad8031802b60ed600ad82f0802b60b8e00ad81f1802b607ae00ad837f802b60e2e00ad80568035e016600d780fc8035e052e00d781268035e0b2e059e803ac004c00eb0311003ac0ef400eb00cd003ac0ed400eb03b9003ac12a400eb04c9003ac1d8400eb04e9003ac138c00eb0507003ac12e400eb04db003ac1dc400eb0161003ac02fc00eb009f003ac0c2c00eb0059003ac01d401af02c7006bc01cc01af001f006bc02bc01af068d006bc17cc01af0633006bc0ddc0a010075804f801d6076a007581dc801d609520075826e801d6048600758174801d605ea00758264801d60ba2007582d3801d6006200758022801d60aba06708028c0ed400a303b90028c12a400a304c90028c12e400a302e70028c0c4400a300cd0028c13bc00a304f90028c0d4400a304db0028c137400a303230028c135c00a300b90028c0cb400a307710028c058400a30051003ac02fc00eb009f003ac0c2c00eb0059003ac037c00eb0413003ac035c00eb0295003ac0afc00eb00d3003ac0ca400eb0313003ac04bc00eb00db003ac01d401cb06390072c04ec0c69) (ReplayFast.packedGroup 3 0x3bd0001c0c8c000703210001c11e4000701150001c00ac000700150001c0414000707830001c01d4000705090001c1a74000702b70001c0c340007003b0001c1dac000703e10001c0f8c000700070001c0b74000704010001c1bcc000705390001c000c007305e1001cc028400730649001cc07840073046302bb4000e076a000381dc8000e09520003826d8000e022a0003824c8000e09860003823c8000e09720003826e8000e0746000381d08000e074a000381408000e05060003813d8000e0b960003818a8000e0fe6000380248000e0006003980c8816da000f03110003c0ed4000f03b90003c12a4000f04dd0003c0c9c000f00cd0003c13bc000f04f90003c0d44000f047d0003c0d4c000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7826e8001e077a0007815b8001e0076000782b68001e0bc20007837a8001e055605308001c0014000703170001c0ed4000703b90001c12a4000704c90001c0c24000703270001c0c44000700cd0001c13bc000704f90001c0d440007047d0001c0d4c000704690001c1444000704db0001c1374000704990001c130c0007039d0001c0e6c0007) (ReplayFast.packedGroup 0 0x1e076a000781dc8001e0952))))
def a15 : List (Nat × Nat) := [(1,0x19c0c004281a00a0049), (2,0xc005782140d0049), (3,0x3fc1dc0e106f03401900b7059828013e085), (5,0xa0030012208501780ac04e020), (15,0x29c0e106002fc15e08502f0140092020), (21,0x53c19c0c0042814009202f), (29,0xff05f82d016609f), (30,0xff07703841bc0ce05b02cc13e085), (49,0xa004781c20cf064030015e085), (86,0x29c0ef07082bc10a049)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b90024c12a4009304db0024c12e4009301630024c1324009300950024c0134009303110024c0ef4009300cd0024c1d84009304e90024c138c009305070024c113c009306a90024c0c4c00930049002cc18cc00b30635002cc023400b3006f028040126076a004981dc8012609520049826d8012609ba0049824c801260986004981d180126074a0049805880126025200498312801260d66004980928012605ae0049818a8012605f6004980e38172a000f00130003c000c000f04b90003c0ed4000f03b90003c12a4000f04c90003c0014000f03170003c0254000f04db0003c0134000f03110003c0ef4000f00cd0003c1d84000f04e90003c138c000f05070003c0024000f04990003c130c000f04cf0003c1bcc000f04010003c001c0093030d0024c12bc0093044f0024c012400b30061002cc016400db032b0036c058c00db00850036c18cc00db00b10036c04a400db06250036c049400db02d7001f401860026006181dc80186076a0061818880186077a0061806680186095200618264801860ec2006182748018609c600618283801860972006182278018609de0061827c8018606a20061826d801860646006180b4801860de2000c802cc004c00b303b9002cc0ed400b30311002cc0ef400b300cd002cc12a400b304c9002cc1d8400b304e9002cc138c00b30507002cc12e400b3030d002cc113c00b30317002cc126400b304c3002cc12bc00b302e9002cc025400b304ef002cc13e400b30351002cc11f400b304db002cc137400b303a3002cc0e8400b3039d002cc0e6c00b304d9002cc116400b30243002cc0aec00b30671002cc15b400b30563002cc166400b30735002cc16dc00b3024f002cc072c00b30329002cc0c5400b30167002cc1fcc00b300b103bd401260026004981dc80126076a0049818880126077a0049806680126095200498264801260ec2004982748012609c600498283801260972004982278012609320049826180126095e0049804a8012609b600498026801260612004982778012609f2004981a88012608fa004981a98012608d2004981aa8012609ba00498193801260a1e004981d38012607460049808d80126022e00498350801260efe004982268012600920059834b801660566005983ef8016603b6005980f1801660f0a005983da801660b9200598209801660f6600598371801660b02005983f380166051e005981428016609b20059823d81f92009300130024c1134009303b90024c0ed4009303110024c0ef4009300cd0024c12a4009304c90024c1d84009304e90024c138c009305070024c12e40093044f0024c0c24009304ef0024c13e4009303510024c11f4009304dd0024c1264009304c30024c0c8c009300850024c18cc009300af0024c051c0093006b0024c1bf4009306b50024c1364009307550024c090c009302b70024c1dac009307490024c078c0b91000780098001e0622000780668001e099e000780018001e000a0007818b8001e077a000781da8001e0772000782548001e0992000783b08001e09d2000782718001e0a0e000781848001e0972000780048001e05ce000782778001e09f2000781a88001e08fa000781a98001e06aa0007826d8001e09ba000781938001e0a1e000781918001e08aa0007800380126064a004980b480126002200498006801260e0a0049801d8012600a200498024801660efe0059825680166052600428024c12e4009303b50024c0ee4009304a90024c136c009301690024c0044009304c90024c0c5c009300950024c0134009303110024c0334009306f30024c0cac009300850024c18cc009301290024c133c009304010024c1374009304ef0024c0e9c009303a30024c0e7400930049002cc049400b30539002cc0fe400b303f5002cc1c2400b3023f02d4401460566005182bc801460b8e0051815581c62009300110024c12e4009303b50024c0ee4009304a90024c136c009301690024c1324009303110024c0334009304cf0024c1004009306f30024c0cac0093003f0024c0214009301250024c04a40c65004381da8010e0772004382548010e09b60043826e8010e0622004383b98010e0fbe004381438010e056a004381958010e0652004380738010e01ba05ee8003c1154000f03110003c0334000f04cf0003c0c5c000f03b50003c0ee4000f04a90003c1324000f03090003c13bc000f04f90003c0d44000f047d0003c0d4c000f03550003c136c000f04dd0003c090c000f00e30003c0c2c000f00070021c0cb40087078d0021c004c008704b90021c0ed4008703b90021c12a4008704db0021c0584008703110021c0ef4008700cd0021c1324008707610021c13a4008704e30021c141c008700270021c1374008702430021c0c5c0087002d0021c133c008704010021c1bcc008700950021c0134008704ef0021c13e4008703510021c1264008704c30021c0e9c008703a30021c0c8c008706a30021c0494008702fb0021c010c009300df0024c1d54009301430024c012400a307090028c08e40b51004981f18012607ca0049817d801260972004981da801260772004982548012609b6004980b08012609ba00498121801260622004980668012609de0049827c8012606a20049823e8012606a600498193801260a1e004981d3801260746004981d28012605760049823d801260ada0049818f8012607aa0049812780126020e00498086801260ba600498194801260a160049818a8012607f200498096801260a920049830c8012605c2004980ab818ca008702fb0021c0ed4008703b90021c12a4008704dd0021c090c008703a70021c0e8c0087039d0021c14e40087003f0021c0aec0087047b0021c15b4008705630021c00e4008703d50021c1c840ba5003f817d800fe076a003f81dc800fe0952003f826d800fe0746003f81de800fe074a003f8195800fe0b86003f8085800fe0a920314801cc0ed4007303b9001cc12a4007304db001cc0c44007300cd001cc13bc00730733001cc1cd40e11) (ReplayFast.packedGroup 3 0xb83128002e0c3e000b800580c2a00b303b5002cc0ee400b304a9002cc136c00b304dd002cc0c4400b300cd002cc13bc00b303a7002cc0e8c00b302fb002cc1c2400b3023f002cc16a400b307a7002cc1c8c0e3d0049800980126076a004981dc8012609520049826d801260972004980b18012609920049818480126077a0049816e80126097a0049804a80126009a0049818880126019a004983b08012609d200498271801260a0e0049826e80126093200498261801260746004981d280126005a0049802480166061a0059807180166061600598013801660d460059835480166024a005981898016605f60059808580166062a005980e3801660b96005980dc81532009300130024c0ed40093))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3110024c0ef4009300cd0024c1d84009304e90024c138c009305070024c0cac009301630024c012400db03250036c004400db00590036c049400db01290036c18cc00db06350036c023400db006f02804002e0252000b80938002e0972000b81da8002e0772000b82548002e0992000b804a8002e09b6000b80268002e0932000b82618002e0d46) (ReplayFast.packedGroup 1 0x24c004c009304b90024c0ed4009303b90024c12a4009304c90024c0254009304db0024c01340093))))
def a16 : List (Nat × Nat) := [(3,0x7703001400850340140092036), (5,0xb8830010a06e02800bc04000e), (28,0xe106e835810a06d), (31,0x1f80c005d02a810a06d), (33,0x16007f83901bc0d006782f810a0800308140092020), (36,0xfc067830010a06e034014006e02f), (40,0x3fc1fa0f1077037817c0b7), (44,0xfc070033c10a06d), (48,0x580180085030814009201f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := ReplayFast.packedGroup 5 0x79832e801e605260042803ac113400eb03b5003ac0ee400eb04a9003ac137400eb039b003ac090c00eb02b7003ac1ea400eb0563003ac11c400eb041b003ac1cbc0ba5006f8009801be0622006f81de801be019a006f81da801be0772006f8254801be0992006f83b0801be09d2006f8271801be0a0e006f825c801be09de006f827c801be06a2006f823e801be089e006f8013801be0022006f8186801be0616006f807181362009b00130026c000c009b03110026c0ef4009b00cd0026c0ed4009b03b90026c12a4009b04c90026c1d84009b04e90026c138c009b05070026c0c24009b04b90026c0024009b04ef0026c13e4009b03510026c136c009b04dd0026c0c9c009b03a70026c0e74009b039b0026c0e94009b03230026c013400df02930037c0a3c00df02890037c090c00df03250037c05a400df000d0037c018400df02f30037c1c1400df030d0037c00ec0fe1004d800480136000a004d818b801360006004d8003801360092004d80378013605d2004d818880136019a004d82778013609f2004d81a88013608fa004d81da801360772004d82548013609ba004d81ce801360736004d8026801d6061a007582cc801d600c20075826c801d6057606708026c004c009b00050026c0c5c009b00030026c01b4009b000b0026c001c009b00490026c0ed4009b03b90026c12a4009b04c90026c0c24009b03bd0026c0b74009b04bd0026c12e4009b04db0026c013400eb0311003ac033400eb0761003ac13a400eb04e3003ac141c00eb0009003ac13bc00eb04f9003ac0d4400eb04dd003ac0c9c00eb0323003ac115400eb0075003cc049400f30077003cc0c9400f3000d003cc1c1400f3003b003cc0acc00f302af02e3401de05f6007781da801de077200778254801de09b60077826e801de074e007781d1801de073a007781d2801de0576007782b6801de0ac60077823d801de0e6a0077818f801de07aa00778086801de0ba60077818a801de0e42007781fc801de040a0548803ac0ed400eb03b9003ac12a400eb04c9003ac0c2400eb04b9003ac0c9c00eb0311003ac033400eb04ef003ac13e400eb0351003ac11f400eb0353003ac11a400eb0511003ac136c00eb03bd003ac058400eb0169003ac142400eb04d9003ac00ec0bb9006f8036801be076a006f81dc801be0952006f8264801be0612006f81de801be05ba006f825e801be0972006f804a801be09b6006f8026801be064e006f8188801be019a006f8277801be09f2006f81a8801be08fa006f81a9801be08d2006f8288801be09ba006f81d1801be0742006f8122801be0b6e006f82c6801be039e006f814a801be02e6006f8189801be061a006f8354801be00c2006f80b0801be02ce006f8352801be09b2006f8284801be0d2a006f833e81ea200db03b50036c0ee400db04a90036c137400db04990036c130c00db03a30036c0e8400db02c70036c10fc00db030b0036c09140b19
def a17 : List (Nat × Nat) := [(38,0xee060028010a06e0340140092020), (54,0xcf050021405e00f), (55,0x67830010a021), (58,0x7f83b81c20cf06402ec140085), (59,0x1fa0ee07083781a00cf05d828010a06d), (60,0x2c00ff07883b81c80de06782f81760a204f82141000710308140092020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1052 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1052 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1052 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1052 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1052 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1052 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1052 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1052 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1052 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1052 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1052 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1052 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1052 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1052 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1052 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1052 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1052 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1052 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1052 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1052 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1052 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1052 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1052 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1052 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1052 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1052 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1052 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1052 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1052 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1052 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1052 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1052 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1052 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1052 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1052 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1052 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1052 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1052 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1052 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1052 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1052 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1052 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1052 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1052 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1052 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1052 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1052 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1052 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1052 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1052 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1052 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1052 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1052 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1052 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1052 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1052 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1052 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1052 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1052 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1052 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1052 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 19, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1052 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3923) : outRef i%2≠0 → outRef i/2<1052 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he31_46 : i<2944
    · by_cases he31_38 : i<2432
      · by_cases he31_34 : i<2176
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
            · have h := routePg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
      · by_cases he38_42 : i<2688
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
    · by_cases he46_54 : i<3456
      · by_cases he46_50 : i<3200
        · by_cases he46_48 : i<3072
          · by_cases he46_47 : i<3008
            · have h := routePg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := routePg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
          · by_cases he48_49 : i<3136
            · have h := routePg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
            · have h := routePg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
        · by_cases he50_52 : i<3328
          · by_cases he50_51 : i<3264
            · have h := routePg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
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
            · have h := routePg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3923 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3923 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3923 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3923 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3923 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3923 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3923 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3923 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3923 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3923 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3923 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3923 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3923 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3923 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3923 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3923 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 28, newAt (1024+i.val)<3923 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1052) : newAt i<3923 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_8 : i<512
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
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := newPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := newPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
      · by_cases he10_11 : i<704
        · have h := newPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
    · by_cases he12_14 : i<896
      · by_cases he12_13 : i<832
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
      · by_cases he14_15 : i<960
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
