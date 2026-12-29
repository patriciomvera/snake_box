import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0xca432f0cb83270cb4de03754dc736d855536d453614d412a14d05a003c85a503c40f016885a136d00a714c80a614c453015505291540064155c552018855114e053714cc52f37082e80bbc42c0b98db3039c0e6016835d0d683200264122049c11f03300c8031c0a0027809d00e4038 else (if page < 2 then 0xd083410cec3450d0c33c1da43401e3ce0f37b8dcd36f07af1d24ded3730dbb1e40131374c0fa03e477803e07771dd8dec372c76a02a806e01b074b01a80691d10dfa37acdd73728db914004f71af04f91a405c90f1c5c81a945c737a83b40ed839a163458b19b83981630de90da055d else 0x20948241ac0827226ce1f3810df137406841a188101a1c8122218e1b3844e0b380cdf0379c60e1840890227c5f01f047c3172c5d117385d0163c58e16487711db88711dbc8813808def3738dbd143050a142c81711284481124e1a0f443cc1e503cf2080e190e8039d203476b0cfc33d)) else (if page < 4 then 0x30a0c553008c002af0bff3100c2e29a0bfe299cbfc2998bfb30585432c58bac2c3cb7d289ca262cdca252960a7b29e4a772978a132844a0f1c007051c187131c04707217871421848c81c5486223249163890e233884e1e3860e0637ccdd237048442108e203814df237449181ab46af else (if page < 5 then 0x2e84d5235ecb6a2db0b6934f0d3b35b8d3a2ca4b2534e4b273538d362ca0d5834e0d373530d4b3564a913508a6c29a8a6b3498a3328c87211c8c7292ef0bc432fcbbd2efccf42e6ccdd2e78c912e14b84310ccd12d98c342d84c302d94cb630c8c982d08b453238c1d18c0b1d2c68c2d else 0x165456414704690f483bd0e8436f0abc13503ec0ae01c0d0f3440d12362cd133630d153638dae3450d8d36bcce93318d7531d88c322f08bf22f88bd23908e823c48ee239c8f023dc8f331acd603574da3357cc5c3184d563668c603554da730dcc3630ecd4030e4d3e3680d822e88ba6))) else (if page < 9 then (if page < 7 then 0x15d43f20fc43f00fbc3ee0fac3e80f943e40f642d00b3c2ce0b342c90b1c2c60b142c40b002bf0af02bb0ad492321588021e903f70b5c53e31ec61f2fd452824d492e248491924208af228889c2248878219084b20b881b1f707cc1e607801dd47521afc6b11a58688191c61c181c5d4 else (if page < 8 then 0x1d3480c1ff873d1fe47f71fe07f614f43c604983ad0e700a40e4c391028835e0d7039e03b00e303840cb0314068017005b012c03c0104e3a38e4e37244090e24088542148851213c7ff1fec7a21e847a01e7c79c1e687871e0c7821e0475c1d687581a706981a5c667197c5b915f0576 else 0x36a8da634bcda434b8d9f3020c0a3024da23664d9634a8d6d3228c862ae4a632988b3a27c0b9d2790b63278cb572a24a8329f4a742884a1428409e727789dc285862e24005a91dfc5ab1df889915805631d445621d4088414fc54215045400ee477c0eec822208436b0db480f1d3880e)) else (if page < 10 then 0x38e03f42a9c29a26305882318a0832a89a823e09cf38ec2db2eb8bcb09b4d5a2f28bc92f60430356cd87266899f26d827c09ec9a00074aea262c7561a347311cc0c29317870b2f44732045c0602f7037f2014bdd303862f19ccc330cc81161924c9f2890a472b14cac2b68cbb32a4d48 else (if page < 11 then 0x23ec8fc21b089421ac37d0f003880e2492038f078c38d86a338d463638d063515fce3316ece3238b4dad231491521687e81ea076619a82e0342ce2c00a40bc3090c7c346c1232c243831bd097c26505cc0a14b4c20fc27e30948031a887b1290c8ce1e2858116143803334590021887b else 0x14ac52d2bb4a512a4011a27f408f34c4a542a8caaa2a58a3b167411d0470ccc303cb2d2b24a4c2f78bdf2f80ccb3338ccf33b8d622f84a9a340ccf23600d781bacd0a3624b4f2d38c4e2ee0c8202e8cb232ccb542d44a0927e8a072c0ca051f90599167059b166054d00b435901fc0bd)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x26c49ff3248399173c0e432349b92cb091226e8a232f40ad52b443be021ca840b086b61a302b30e105201adc10c0968259096026201c807b01c408a02344ce1f404e213344ca04440fd18ccc4d2f5cce3285c6e92ba4d222bb80b52958ac63408b902cb8a3e28f0b061ba8bed2a90d18 else (if page < 14 then 0x21647db21e889e174c7d631d092b1ed4bb2178c2be118489115b06e415c44661f4c7d7231017e0ce0bb52b486061f24a50295cd9315a85651acc6b415ac2ba1f64518140450621fc90d1700505141c50210b844726cc90426d0b151ec05082470806247c91408d84af15f47550d84a3d else 0x17489050e9c3ab1facb7f2f6cb892e2c8282de4ba43594d4f3540d443590a6e2e50a712a48d413514b933358d4633947ce24bcb050a9429c144c8a01fc84ee0a8826b367865a07d845213787cb0c384c0107c2150a9c79d1728d942ab4caf2118ad62d6845315a42c821b86b51f9c90c)) else (if page < 16 then 0x9c85c207d0bb02f3047a1814bb32060ad91190349353416224cc43636748d005941f333884d1230879131f47d8193c66917e464c34649a90cd46561940bba12cc6541938379125c9ab249c25d1a9c3110c7c3d72f583fe17881210cd026808fc879099c89317e8a400cdc40432b4433 else (if page < 17 then 0xc18c9a3370e2501946f10b847f317cc2980fcc0ff0dc871736442070ae490a07147ca07002e422e00010c981a807681c2108c17d09285c1249485817dc32c2f144ba0c601de08d41c604603170bfc3480c6486d027cbaf165013f2f64c4c0e508ac0d18511139429006007bf2b407ac else 0x24a48072c385d909cc93d2c204c225241cd269c86a263425334384311cb870900a894b27648b51a083ea26b83f62678bda1e8c9cc27202c104f05f6301c6040bd830019bc9312eec0b138b837a2928a3f13144c61bbc6a40030014003888c14386c71bc0c831bd865b194c7a933c0ac4))) else (if page < 21 then (if page < 19 then 0xa38cfd2b9caef38c4e2f1e3476719ac401100c4020b7c7aa25449aa22c88b0319494f25903e6251895e25a096b25bcd540b708b434fc8ba317cd5c3648c6d24d8bf7364081c1ac86c524b427709508c122d84981f2060f1d648c00b2c51422dc17f05d015417848bb075451a03440c3 else (if page < 20 then 0x109443e13d8950147426a13d08301b805f420ec77221381f51d1c6db07bc559042c97b2ed06c21ba09a509bc3141920b1e14587bd2fa42b0144057716f465127e03e7268864b32ac97d1e38bc226987b21178966251c9650b489631d4c29d0b88cae22c49b02c402a625288b3270828f else 0x6ac6a8061c1c904e449624884950a4427622e467b1c1038216fc99511d44b1119c9551fbc14f119470a08786f717b425f238867113a030a238c27001b41a407dc99d127484713a850f13f43ff0fec49b26b4ca51c6807701d80781c70b122ca88cf115022b20c825508b01ee07c44bb)) else (if page < 23 then (if page < 22 then 0x65018b20d483920f43530c343dd13683dc0ff09883584280061071e21a46fb156c9cb38987da2aa0d571be89b210bc49413bc42613f851934d49ca26b0681071c99225d89802c5c97327541a00c144e9274c20e02bc9d41f5442705dc21b1c30d012330b2031a44be1d5010e06dc210 else 0x1eb84db066826620787ed126844d20e81e7078014811a0183067c15806f01df06c01ad075083813702f411a8482078880808bc56d122c7bc055c2fb07a444c123447205e8156202c85b08cc1e11edc7c407e40c4062448600b0487123c484182c48508942381514227228c83408983a4) else (if page < 24 then 0x2ec4934218c34720f09da0d102751d182f80c40d9534341380bd42f710ec40707981d90758243124c67006a44920dc01c807c01be07744891fb83a5070c19e1c0c84a01304991d2023712e04561f505f521202480be44b207281c4210c1b1072c1ba07b01c1051818520c447405ec7cd else 0xe3e17c824b088c6c81b002b720d833e343026113c81f203644f117c45fb)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x31b0c6c31b02c70890813194087f04944e813cc1b5205882e11581ae000021f07d4126049c1220e583a2088486409a8a6e04808ab28b85240698762098812813a84c113004c205a845417e43a004906140994819205c3662e342721f7c83007d8227098c3bd04308371ad476e2f84c54 else (if page < 2 then 0x31b0c6c31b0c6c31b0c6c31b0c6c31b05fe31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c else 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c)) else (if page < 4 then 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b020b31b0c6c else (if page < 5 then 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b072f31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c else 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c))) else (if page < 9 then (if page < 7 then 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c else (if page < 8 then 0x28fcc6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c else 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c)) else (if page < 10 then 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c else (if page < 11 then 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c else 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c else (if page < 14 then 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c else 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c)) else (if page < 16 then 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c else (if page < 17 then 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c else 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c))) else (if page < 21 then (if page < 19 then 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c else (if page < 20 then 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c else 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c)) else (if page < 23 then (if page < 22 then 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c else 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c) else (if page < 24 then 0x31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c else 0xc6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c31b0c6c)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x104062029008f101880b40230406202d008e202f0148047101780b40232f096cbc2532f08fcbc223bc05e02b013cb4223b406202d012fa0310168096d015809401b880b4056025c405e02d015eb01780ac017ac07602f015f602f015802f580b405600bd602f01680afb01780b405729088e90148094013a4072029012f20290128027480c4052025e4062029012e901c80a404fc80a404e025c405e029013e7017809c00f9c06e02f013e701780a404f780a404e007dc05e029013d2819405a025ca0350168096940ca029012e501680a404b2108de101080640238404201d008e1020808403f0807c0320118f8446d807403600bf807403600bae01f00b801eb80dc032017dc03e01900be102880840230804401a009a204d0088036680b403a00d9a01d0088036680b401a00b9a011006802ed008803401744092011004c9014804401324032011004c9008802400f48044012007,0xaad0a7f0a510a2309f609c909b3099d098709710943092d08ff08d208a50878084b081d07ef07c2079407660739072306f506c7069a066c063f061105e405b70589055b052d050004d304a4047604470419040303d503a70379034c0336030802dc02ae02800253022501f801ca019c016e0140011200e500b70089005b002d0000) else (if page < 2 then (0x1c40a204d008e102881340234409a049008f1028813c023840a204f008d10278124023840a204f024d10278134023840a204f026d3c29b4f097d3c23f4f088f1037814409f7c09e04b023d3425f4d08fd34223c40da051026dd026811401b4b092eb027812c0176c09e04b005eb02d813c0976c09a04b005eb02781340976c09e04d025d2425f4908ff1034814409364092045004e7027811c00f5c09e047003e702b813c08f5c092047003cf024811c00f9c09e049023d0427741097d042534108fd0422382081020808704082039010e0820408203dc102080f40430204101e80e7e810407a02d8203d0168077e80f407602dfa04101e80ee080f407602d9d84bfb01980ac037e80ec06601bf204101c8067c81040720298203901a80a7c81040720378203901b8066080e406e0299b84bf901b80cc02fc80dc066027,0x9e909bb098d095f0931090308d508a70879084b0835081f080907f307c507970781076b0755072706f906e306b506870659062b05fd05cf05b905a305750547051904eb04bd048f04610433041d040703f103db03c5039603670338030902da02ac027e0250022201f401de01b101840156012800fa00cc009e0070005a002d0000) else (0xfe07b035816fe81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef2171bc8506f212fbc847ff81dc0ae037fe07703380dff81dc0ce057fe07903b80dff81e40ee057fe07903b819ee2161b88536e2149b88506e212fb884b6e008003881b80d806802800c2e00f004001c40dc06c03400c3c4102071034f882040e206dfe06f02780bff81bc0ce04ffe06f035813f881b409a02dfa07103680b7881b40ca02de206d03580b7c81a4092029e206902480a7c81c40d2029f20710348127881a40ca049f20710348197881a40ce049f2071034819ec2141b084bec211fb08446040c2051010e102c8144043840ba051010c081840ba059fe05f027807ef815c09e01fbe05b027807eba151fa06102e80770817409a01dfa06102e8137081740b601dfa06102e816eb2151f206102c806708164092019f206102c815f081640ae049e2051024804708144092011,0xa700a420a1409e609b8098a0974095e09480932090408d608a8087a084c081e080807f207dc07c607b0079a073606d206a306740646061805ea05bc058e05600532050404d604a8047a044c041e03f003c203ac03960380036a033b030d02df02b0028202540226021001e201b401860158012a011400e600b8008a005c002e0000))) else (if page < 4 then (0xf105882b4153e20ed05882b7b417a0ad052f682c415a0a5b1056829411b7a0b10568297ac15e0ad055f883a41620a9e90548294113d20b90548296e41520a5044f482c41520a5b10548294113720b105482979c15e0a9053f282a414a025e10608284123c20c1050827f0414209f048df82ec13e09bd704f825c10f6e09f04b821f5c13e09904bcf826412e0879104782341139a0ad046822f3413a08d045e6824411a08bc90548244113920a9044821f24132089043e48244112087810388184083020790388106040fa071020c081f40f20418103f81840830207f0388106040fe071030c081fc0f20418103f81e40c30207f03c81c6040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe17dbf85e6fe171bf8586fe14fbf8506fe12fbf847efe111fe07b03b817e040fe06f02fdf42e37d0a0df425f7d08fc081fc0fa07bfe07b02d80eff81ec0d603b,0xa780a490a1a09eb09bc098d095e092f090008d108a208730844081507e607b707880759072a06fb06cc069d066e063f061005e105b205830554052504f604c704980469043a040b03dc03ad037e034f032002f102c2029302640235020601f001da01c401ae01980182016c01560140011200e300cd00b700a1008b005c002e0000) else (if page < 5 then (0x70837419a09dfd070837419b0107c83841b3f20d90648267e41c20d904cf08364192099f90708364193f20d906b8327e41c20d906bf083641ae0c9f10708344123e20d10648247c41c20d1064f8834419a091f1070834419be20d10668327c41a20cf048f883841a20cff1068833c193c20d10678327c41a20cf066f0834419e0cdf1077834419f9e0cd065822fac19e0cd065ec8344192089d90648314113b20c90638227a41b20c9063eb833c18e087d7064831c10f820b905081070417e0a1020e082fc172041bf05d82dc13ffe0c105f827ffc1820bf05be082fc16e09fc105f82ec13f0107e830417b820bd0568277f41820bd05de082f417609dfb05f82ec1677e0bb059826ef41760b304dde82ec1660ab8083e41820b9f906082e4133f20c105c82a7041720a904ce082e416a0a9f905c82dc133f20c105c82df041720b7054e082e416e0b5f705b829c12fee0b7059825fdc17e0b7059df82dc1660a7b705a82cc067e20c10588247c41620a9048f883041620a9,0xbc30b940b650b350b060ad70aa80a790a4a0a1b09ec09bd098e095f0930090108d208a308740845081607e707b80789075a072b06fc06cd069e066f0640061105e205b305840555052604f704c804990469043a040b03dc03ad037e034f032002f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x152029a7013d080867c03f3a01d9b00dcc80665c02f1e00f8d006c5802e240130e0078083c41c20c18083e41c20c18083e41e20c18083e41e20e18083f41e20c18083f41e20e18083f41f20c18083f41f20e18083f41f20f18083fc1e20c18083fc1e20e18083fc1f20f1ff07e83ec177f20f706b82dffc1f20f706bc001e20ee07603a01a00b08003c41dc0ec07403400e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c3c41a20b1038c041e20b1038c041e20d1038f883a41a2071f107782c40e3e20ef06881c6020f107781c7c41de0e9038f883bc19e0afff07883bc19fe20ef073833ffc1e20ef073f883bc1d60cff1076833415bfa0f107682b7f41e20ed066fe83c41da0e5f107683ac15be20ed0758337f41e20ed075fc83a41920a9f10748324153f20f107482a7e41e20e9064f883a41ce0a9f1074839c193f20f1074839e020fd0708377f41ba0cd04efe83841ba09d,0xb6d0b580b430b2e0b190b040aef0ada0ac50ab00a9b0a860a710a5c0a2c09fc09cc099c096c093c090c08dc08ac087c084c081c07ed07be078f073806e1068b063405dd05860557052704f704c80499046a043a040b03dc03ad037e034f032002f102c2029302640235020601d701a80179014a011b00ec00bd008e005e002f0000)))) else (if page < 9 then (if page < 7 then (0xce0540138051fc09e03f007bf013c07c00f7c02780f001e9e039807b8013c06000f4f015403d9c09e027007b3013c04c00f64027809001ea804f00a003dfc09003f0043f012007c0087c02400f0010900398043801200600084801540219c09002700433012004c008640240090010ba04800e80216c09001b0042b012002c0085402400500109e0480078021fc08503f7002140c10a055ce042813a7810a01e900428043c41820a5038810404bb30596cc065a505269404901040ff81fff40fbf607bf703bf781bfb40dbd606be9034f28197840c3be05fdd02eec8167440a39e04fcd026e5812f240938e047bd01edd80eee40736e037b501ad880c6bc05f5a02d,0x81007e107b2078307540732070306e106b206830654062505f605c7059805760547052504f604c704980469043a040b03dc03ad038b036903540332031002ee02a5028f02790263024d02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x2c815c08f7c0b2057ea055aa045ba055b2055b6055ae055ea035012dd0108076100e8036100e806ec80e4033c806401364042019e404201984032009e403201784032017aa0199601b005cb007802eb007802eb006802fc01a00b8e027003c700b801e700b801e7007801e7004801ec00fc58e07c08ddfac0d3bfc0f803f01e3f01f007c03c7f01f80e7fc0e003f0183f01c007c0307c03800f0060e00398183e00f0055f00380157f819c07e0277e03380f804ef806701e009d9c0730277003380c004ece02a813bf819807e0267003300c004ccc02a81333819804e0267003200c0048c802a81233819004e0247002e80c003ace05d0138075900ba02400ebf816c07e01b6702d809c036fe05601f8059fc0a803f00a2a00aa028,0x8da08b9089808840870085c08480834082007ff07de07be079e077d075d073c071c06fc06dc06bc06a80687066606460626060805e705c605a6058605660555053d0525050d04de04af048d045e042f040003de03bc039a036b033c030d02eb02bc029a026b023c021a01eb01bc019a016b013c010d00de00af0080005100220000) else (0x3ec1de0ebef07683afbc1ce0c7f7077839fa41ce0c7ef074839f9418a0a5ed0728297a41ca0a5eb073f583979c1cbb20d7063ef83641afea0b5059dc82d41677a09d046ec826411372099044ec826412f6a085b504ece8216d4133320859d04ce5826c1179608f045e582341171e08d045d3823c10f8e089043cb822410f4a0858d042c482162c10fcc067ec0e7ac09602bf606b025ef03580af781ac097ec0de06bce047013f7033809fb819c08fbc0ce027de067023f7037819f2811404bd40ca025da065012e90328096d812c037ec0b604bbe05b00dfb02f816fd81740b75c08e017be05700bf702f815ef815c08fdc0b2057,0x7a20780075e073c071a06f806d606b406920670065b06460631060f05ed05cb05a90587056505430521050c04f704e204cd04b804a30481045f043d041b03f903d703b503a0038b03760361034d0339031802f702d602b50294027302520231021001ef01ce01ad018c016b014a0129010800e700c600a500840063004200210000))) else (if page < 10 then (0x3771ac67810201efd07603841a00cd0620232aa013c05e00fc461a40708284122084b802000e206e0360134092030014fa83c40ea071f7064031c10d88c3660b58003841a00c105f02d013e084d283c40e3c20dd06c8334168084e80703f1070830410a010afe0e1050827ffc1be09fa7033019006e02f016c0a004f00770837c19fc20df04fef833c13f00070837819a0c90505a804e026008202100fff837c19ffe0e106fda0270130084c105a028413e084e106082d0142084aa802f008803eaa007c02200fe105a028413e084aa800a00370834019e0ca063023b841680a10488213c41a20910260122f008003c81d80e805801c6cc1e20c1020c041c20c1020e9415a0a9d2839415bf80f804081c40830007f83041760b805a82c0141a506081069807b036016c0a004f02680329c06e02f014009e04900f801e000e106e035c1a00a0b5057f00e0062bf8156000f7070835c1a00a0f107282e016a0b0054829bf81800bf05982b813c033d980ec06f0007c83d01e20d805c02a6a80c405e011a603300aa05002500334a035d982ec16ba00cf05802a4140091043f402e01600a90520222f814009f04d025811d6a0afe0b5be05802bc1540a60476cc1760b7d282d7bc1d60cb,0xe460e2e0e0c0db60d840d380cc70c980c690c440be00bbd0b740b5c0b200aee0acc0a5b0a390a1709f509ab095f093d091b08ec08b008740842081007d407af0766072a06ee069706670637061405f105b50551052e04ca0466041c03ea03d20388033202dc02b90262023401ea01d401b1015b011200c900a4005b003800220000) else (if page < 11 then (0xed474103974303974238183a81c806a03274038b83a80d5d08e060e607201980c96a013809800e0062d415fc13801cb5057f04c0062d30260031dac1f807ced0741cbe0cc02669c32fe2305d00eb2f188efd82d0069888bf7888bf20b401a5fa2e882a00517e8ba77e8ba20ac0165f82e8da62bfe901e1a403876b07c01e37783800c1ac41ac05602a69d067013b2f832009188c16c036afc0900086c83480c0afc555aa8086042001aaa022810800aafe1a505602a2e816c0b4059f2032018bfc0cc05601f802200df006002c415c090b5057f06002b007a018c00205a028413e0910427f83c41c20c905a02441097007802000e206e034014005b55005e01f007e94138098ce03f81840bf55009e011007dd10d282b0151a505602a00ab5fc17403ae004801c40a204ff907082e014009904b0223f81c00c004081c74a0e506601331102a0051a501680a6d300700310007c83d81d00d805c6903280a65006501c00c005202600474238b83940d4066,0xb840b5f0b470afb0ac90a7d0a3e0a0c09da09b5099009780953093b091608fe08d908c1088f085d0845081307fb07e307cd07b70792076d073b071606f106cc06a70684066c063a060805d605a70585053c050004b4049f0463040d03a903770354032502f302c10291026c023001da019e016e01490126010100b70096003f0000) else (0x92019006802c0140096480a403200d0050025ee06f034019e0c60477403401920c60620223b81bc0d006783181175809c048023411400cce057027811e08a0436402601200890430023e01e00e90730390191d00d80680324188088dc06803341940c40467603701a00cd0650233401600a00488238119a00b00488238118088ea05702b015608a0156602b013808d04500333015809004682280190007c83d01d00d805c7702f81600af055029b7817c0a004f826812dbc0be050027c12c08ee805c02c01520a60447083781b80d80680282000e106e03601a00a08003841bc0d80680283e41ec0f407403601710007c83d81e80d805c4001f20f607a03a01710007e83e81d80dc05e4001c20de06e03601a10007083781b80d00506e02f014009d04d0232000ff07d03d81bc0be8003f41f40f407602f2000fd07d03d01d80dc8003e41ec0f40740362000bc05c02c01400408083f81f80f80780302020fe07e03e01e00e0f805c82d81680a804c6002e416c0b40540263f01e00ed0750390159820bf05a02cc13ffe0c105f82d01674a03d813009600af807b83981ac0b6fe07b83981ac0b6f807003641ac098e006c8358190098e606b033818e086c80540260112086e606b032018e086e0060028413c090e605b02b814e086ba81c80b405602a53c1d407a03701b00d604a0155fc1d407a03701b00d604a0155c41d407a03701b00d604a0155041d407a03701b00d604a0155fc1cc07603701a00ce0460136b02180ec05e02c015c08c02600b0038010007bf83580ec05e02c015c08c0168882600b0038010006402c00888822809402a00d003801800b,0x12d01286123c11f311aa1161111810cf1086103d0ff40fab0f620f190ed00e870e3e0df50dab0d620d190cd00c870c3e0bf40baa0b610b170acd0a830a3909ef09a6095c091208c8087e083407ea07a00757070e06c50689064d061005d40598055c052004e404a8046c043003f403b7035302ef028b022701c3012c00c800640000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x2000e106f03401920b40500213781ac0a004f826813008e0436cc34a0fd07d03b01b80bc05a5e010007f03c81a00ae03800cf4238182d014a084035019805b4c03601700a004d007802e000f907a03a017e0b7059f883901680b10578294109b00c906082a414009904b4001f20e706c02dc152078f107203041680b10528213401600a9050027c1220878003041760b705a82c01410007083401820be04f823a000ff07702f814009f0475701b806002e816809801c9401a00700300148098011a00cd058028013e091045d400e00600288130090010be02000fa07403601700797804001e40ec06802c00e24006002000840380180085601b006002c81580900189601b007803001680a80497c04001f40f406c02e00f25806c01e00c005a02a0065380dc05e028013c08c00ea701b80bc04f025011801d4e037014009e04a023003a9c06e02f014009e04a0074400a00200088038018008880140060020008803801110018008002200e006002290058028012408c0440045200d0058028012408c008b002000c205e02e01400416004001840bc05c02c0142c008003081780b805801058010006102f01600a0020b001840bc05c02c01400414c02e014009a04a022003220050018008002200e0065d01e807803a81c80c8034f007783b41c80cc0567f83841b80d00608283fc1fa0f606f0304177a00b005002441180878002f016e0b00500103781a00cf065031811ddc0de068033c1940c6ee06f034019e0ca0474680b403a00e006c015d00d8068032418c088de050027c1340960474001fe0fa077037817df80bd05d02d015809cbe05c02dc1640a604b6802c01400910470223401600a00488230111800b105702b0150090be05e02e01600a00207402e01600a90530293b01a00cd0650310119d80dc06803341940c4,0x14da1476141313af134b12e5128e123711e1118b113410de108810310fda0f830f2c0ed50e7f0e280dd10d7a0d230ccc0c750c1e0bc70b700b190ac20a6b0a1409bd0966090f08b80861080a07b3075c070506ae0657060005b7056e052504dc04920449040003b7036d032402db0291024801ff01b6016d012400db009200490000) else (if page < 14 then (0x1a507002b0150060d600f006702400a388834a065cc05601f40e206de060f007503900da02dce06402400e2051d283f41c80e106082f8161e00e406082f81600a004081ff5881fc0be054027e941c20be057827fc0120031017ecc12003a01b00437706940fe05f00ffc0320150071034dc01f80f8078033010006e02800c005a028f9070830417c0b0054828008197834a0ba02080f4051a507f03380be01fce04801c40aa051ce06602400e2051f00386220d284400a0030010004401d88834a04101880474a0e106082bc13fa507082cc15e09f04774038b81fc0de02fe8071703f81bc09f0007f03e41c80d806482e016c0a90447403901b00c90630223661a507c03d41c974434a02c0146940aa02c0145f010007d03601540797c04001f40d805f02d80f3110694058028d2824005802800869d07003380e2051ba01a504f0240043a5067823c082021b505550480104043d00e2e06a03374108083840f8078e0617007802000f2071037014006002dd28380120041010da60480104043a504f0240082021b50090020808403fac40be054027807e000f907083781a00b405002134a0738003f41c20de06802d01400848003f41c20de06682801230007083781680a004201c40a204fd2838013c041010e941f80ac05401f2d30157a083f00f9d041f0078ae04001fc0f406e02f010405e02d015003bb585802020ff07881840a004d0248083b81d00c105b82c015e0a904782100510007083781a00b40500210098048aa814e03701780ae04f00f806c02f0007083601a00cd064828011a088,0x121911dc119d1178113c10f010b4105d0ffa0fbb0f7e0f4f0f120ed30e970e0c0da90d5d0d200ce40ca80c930c2d0bee0bb10b670b280ae90a6b0a2209e509b30983093908e208b00873083407f507b80779074707080688064b061905dc059d055e04fa04e40480042903b8037b033e0326030102dc025201d2015500e400710000) else (0x7e03300e206d016eb1039d3c1ae07a02f01700b604a00d5fc1ae07a02f01700b604a00d6b106b81680a90007083581a00a004dc001f60e106b0340141ac0cb04def8358137ac05bd604f8274137c20dd06b0277f41c20dd06b7083741ac0cdfd06e835819bba0d6065ef83741adae0ba04e026c115f80e006e835c139d40d7066032c115ac0cd065822f5819e0cd065ef8358197f80dd06b8330139fc0fb075035c175f60d6065fe83ec1ac0bbb002000c205e02a8143c01820a804078038013c090d2833813c090027803f4a0ae04f024005e00fb4c09003080872f83f0198071036e9d06701fc0be054f00105540a605200d806802e01600a004d024803fa11ac4aa814e07281b80bc054028013c01d88834a0e5c461b301d00db58997c34a14e067033019006e02a007c01dac40c205f02a007f58974034a16004f02000fa0610280082e883c01c806f027e222aa069422005001800bc040011d625a60b002000f206102f01500a0020d625a60b002000fa06102a014004001fd621600a7038010006e02a014009e02000757e048013c01ff80ce06601c40da04efc05d010407a02dd986941f80f50726f035c19e0c7052828013e08e046fc03dc18e0b6d283f819c09e03f817f4a0e1068033c19a0c905f827c11dfc0f007083781a00c906203001520a004ceb103f817c0a801fd28394058028d282400fe06102f8043c01c80ae03f81bc0c97c04001fc0fa06c030816c079ac40b405602a74108083040f8078,0x111310d710bf105b0ff70fc50f7b0f310f0f0eed0ed80ea90e7a0e4b0e1c0ded0dcb0da90d6d0d310cf50cc60c970c750c390bfd0bdb0bac0b620b330b040aba0a700a3e09ff09c009ab091e0891086c083a07ad076e06ee06af063c05bc053c04af047d043403f803bb034b031c02d2026101d701980168011e00d50071003f0000))) else (if page < 16 then (0x74234e85c41c80ce04001fc0dc06403081780a000ee0617008083c018206e02800c005bd08d625540a703900fe06402a014009e01f0076942000c105f02cc1600ae04fe942000c105f02bc1520a0e066220d283f819e09f03f80bc041c5c1fc0fc03e01bc05fa5078839017c0af04ff412d303f01f006102e8167c41dc0e4070833c14a08ec441a507f03c415e05f00fe9c0d28330190051008e220d283f41e20e106f033c19b97cb501100788344060029010004401db30d283c41820be0580206aa8694138090010807ee886941cbda41fc0fc07c02040e310028013405e02d010004401dd08d625540a701b80c8054028013c03e00e8003f41f40f406e0304177a70b4c1a50b0033019008003081780a00208003c41dc0ec07283400e1ac41c005d02b0136fc17a0b605a02cebf8330190071028e940a203a01b4001f20e705f02e016e0b1054829414209e04780db8183f81c8072037819005fa50288100074036fd07883841a00cd0650312000e1068032416809f0426220d280c405e011d986941a00cf04f80e806db30700180074036d2833c1820b304feb12d3058010006102f01500a004d0106cc10a03a01b6cc19c04e01d00db11030006801c00c6230d984bc18008003f81b80bc0300104001f20e106802d013e084d983f81740b603f6b12aa05380dc05e02a014009e0490075f010007d03d01d00b804101dd540bf83380dc05e028013c060020008da808003c41c20de0680334082021008e7833416009e030810404201e8003fc1e20ee07083401820be05069413c01eba21a502080c405f6981c20d0066831011e084016804401b74434a031017804758955029c06e03581780a8050027803ba11ac4aa814e05a029410806e02f01500a004f016803ae886940cbac4aa814e037019c0bc054028013c01dd08e065d10d2839c1c808403574238183900fe06f03200bff81e00e406082dc15e0a90470222e88694082031008e2204f007ad302d6d3010404201f,0x16a315fc158914ef148b143413c11375132b12d2127c122311d7117110f1109a104e10290fdd0f790eec0e950e080db10d720d360cf70cc70c220bc90b8c0b360adf0aa00a490a0c09cf094f091f08e208a3082307cc078f070f06ab062b05ab054804d704b4047503f503b603360282025d01dd0177011e00ae006f004a00320000) else (if page < 17 then (0x4b808203001780a804c01f008c001f20e807283601700b58003f41d80eb06e02f0177b20d2e2207402e01600a4017809c00fa408002f816a0b002062204800435883f81c005f02a6941fc0e006782400be054017d5406882440fc04e017803f4a07e00f5302200cc02a814009e049018004401c00cd625d10d282000dc06102f014009e0300178070031f80e004081fc083a507c83c41da0e907269425c0e506002000dc02f010003b4a0c10280080021a508003f41f20f1072030417e0b005001f00f1ac4c441a5072014009e02000f803b4a0e405701bc09fac434a0e404001b80bc050027808003e00ed283c41820b10084001e20ee07282c014a070d283fe5006802480e006e03001780a4023ac43661a508f02400c205e02800c004001f0076b10d2858023c08003081780a202000f803ae8869410006e030814009e02000f803b58858010006102e014004001fba21a508803b81bc0cf02800c00400110077032e8955034a12e03700c005e00ecbe17007803841bc0a004001b80a0030016e9413e07ec441a509703801a00ce057027c0c188834a12e0700338120060017e5f2aa06941e00e106f028010006e02800c005e02d008e941820bf04feb12d3058010007d030814009e020e806220d9869415c06e0280080023ac43661a508f01780a802000f803b661a509703900dc04101780a401d97c34a0e006402000dc054027808003e00ea601b00be05b0280134019a507f033815c0500270080023a507f03381820ae037013804001f008e9419c0cc0640144023c0cc441a507f02b80a0020008f0307f039019c0ae03901bc0c9698aa812c036012408203001780b4022009f1072034019e0a504ff8039015c08003700a74a12e04801b806002f008003b4a100070833c19a0a0d283c41c80e106783041597804001e40ec06801080678b83f81e00e406701c80dfa5080039015e05102780474a09e0480184043ac434a17e0b003f81c808003e81b80c205e0106220d2824003e00fc441a50880140082020008803b8183f81c8072037819009fde0df06382f814009f0476b12aa069429c0fe07202b812006402f01500a004f,0x188f182b17d4177d1767170116b71692165315ef1596157314e81441140513bb134a130d1275120211c5113810fb10a4108e101d0f830ef60e760e100d830d100c830c600bed0b870ad30aa30a3009bd094a08d9084c07f50791071306c9066305fd0570052704de047a043003d90382032902d2029501fb01bc015600fd00a70000) else (0x3a083f80fd8880aba00c105f02d01600a004f8246b805dd08d3a5540a703fc1e20ef07001c40bc0540076f02f814009f048823811a0890427883a01ca0c805c02d41600a90486b10b0040418208003081780a80500107883341680b0050024411c084c4608003f81b80c205e02a014004001f00767830417c0b404f8213a11c0c0d406603278833c1820b40548244109d08e2e1700a705302900e504001c40dc05c02c014009e04d02480c001d88c36610007f83901bc0c1b500b5020808403ffe0fd07883b81d00e10678304083dace820e8070830416a0810388106aa03a81bc0dd068033c11c08d044821000de20c906082d012208e0427883b81d80e406f034019e0cd0650212000f907783901c20d006683241820840386b107083640fe07702a00df1185f82000e1068033c18209f04702000fe06e02a007bc41c80d0067827c109fe0f106782d016609f042007bb81a00cf050027c1090007f83f41dc0e1068033c141b20d203b81c20d0067824410804ef9078838419e0c105a02134a10007e83e41e20e40708304160084d285f82000f107083401920b0048022410206e02f0100021a508003801820b004802100dc02000f804001dc0c34a17e08083c41c80c103f81900bc02fcc06282978b83f81f007803780bf77188834a06e02f014405e02000f804711069415c05e028008003e011c445a608003e41e80f10708104072037dde0ff0600210103a407f82fc16809f8f02d80fe05e02d015804001f007002b1115ff1100d0038018f1064830416a0b00548298111e20e106082c012208e04458010006102a81400416004001840b805702800832f0384142040cbc0ba01d6a02d013009600a003494014006b4056005001ac00ff04281a30010a061010ff038019c07f02f8103c019e0af0207f83e81e20cf06082d0167b202065e0d980e806da503f00e806dac019c04e8003f41f40f907603941790007f83c41dc0de06782f812208e,0x164e1629161115ae159914ff148f141f139f133c12af1266122711d110e9109010510fe10f6e0ee10e8b0e0e0d830d2a0c760c2d0bca0b810b1d0aac0a5609d80919088107f407d20786070606a0062005e105a40526050e04dc0479042303d903820350032b02e302c002920262023301ea01bb0165014f011d00ed00c800710000)))) else (if page < 21 then (if page < 19 then (0x15c09000f803e000ff07e83b81c80de05f4001fe0e406782f811d0007f83901bc0d0067823ae916a6e8169f4e0330099a70190048cbc0b601b5d22d3827803d74013c01eb5209e00f555048004358033809da506f02f814009f0470213c41dc0e106782d013e0848003c41dc0e406803341600840384001e20ee06803241600840386941c80c105882bf7817c0b705a028013e08e0427703781a00cf0668238109dc0d006782f813e08e042013803dfe0b705a027c12208e0426941e20e405f02d015e08e0424f824411e084cf048823c1099e09f0478213c41da0e6066e802c014009f04882300210007e83c41dc0e406802c0108070f107503a41930007883b819a0c905801c3c41da0e6056f883bc1c80cfff07883bc1c9e20ef07202be2810c084e405a02b01500a5ea0730393f81ae07e02d5f010007d03d01c40c204d01e74108003c41600a004f824410007f03881b80bc0500205702140ffa741ca0ce03f81c001dac4ba01a508f02780bc054020803a000fe072834019c0708003f41ca0b104801c2000fd07283441200700180083a11c5c1ca07f037813f4a0e504f02400a0030cbe0fd07603840e00510247e83b01c80e1068033c1920b1038703097039016209e0380043f41d80e407083401920b00380087f41d80e50708340120070ba21a508f82b80a2030010004401da50880140092030010004401d97c1a20cf04801c00c205e018008003e01100769412004101880bfb81ca0d005801c31186941c80e006002b812007f02f014004001f007623070030013c021d805001e00c005e02d010004401c00b9600f006002f016809001800b,0x12c11292123b11f1119a1182116a1145112010fb10c910a4107f105a10350fde0f880f170eb30e760e130dbd0d4d0cf70c930c640c350c060bd70b810b100ae10a8a0a5b0a2c09fd09ce09ac0970094e091f08bb080707e50799072606dc0692062e05e20598053f04cf0476040603b0033d02d9023f020201c6011f00e000640000) else (if page < 20 then (0x1a5072038019c080030014004001faa80ae04001fc0dc05e02d80f007603000fe220670304074036010ef02f81760b4050027c11c084c441b306080875884bc10007f03701780a8050027803b1100d00437e08083c41c00c103701800bdfc0b505802b814009e0206cc34a17e08083c41c80c103f81b80c805e017f410d285f81f80f804001b80bdc5c1f00e603881a40930007883901c20d006603041720a004c82100e0060e846220a703300dc06402f014009e01f0077422aa019009e04d025811e000ff07083401820b00500210081bb825e08003f81b806e03300f803b1103c41ca0b805a82c006e02f013f4238185fc0e206401e00dc06002f01680a8019e20cf05f02c014009f04882131106941e20be057827e000b0050027c13808403001380810005a82c01400408003841a00c105a02cc13e084ddc12f04001fc0dc05e028013c01d978c441b30d283e01c20d006002b813e07f03c00c0040011cbc0c001ae2206082c4123c081e20c105a82c0108021afe0e002f813fe01b20d606402873813c090007e9016809e0480184043ac0a802b00a31102b0059a40408184074036c44085ee068033c18209f042013803d97c3480c105d82dc16a0aa04f82132f06cc06b9783660b5cbc1a405d028413e09104269c0660132000ff078839017609fcf06082dc16809f042660320120051027ff03f00f805f00ff703901bc0d00678238109e20cf05a02a41400910470213c41c80de067833411c084d006483041680b00488238108010f1077037819e0c90470212000f107203401680af05281c0098048ce04800bc01f888120010cbc1b305d02da000f1072033c19a0b004201c34a100072030417c0b00500213401680b0054827c1235c090027803f4019a0c9058028012208e0424001e20ee072038419a0b004201c34a0f1072033c17c0af04267024003e00f,0x155514e41457140b13a8137612f612d1126d1217117f111910cd10280f9b0f420ed10e5e0deb0d510cee0ca20c310bf40b900b1d0a5c0a370a0509ac097a093e090f08c5089608710834081c07b90746072106fc06a3067e063405eb05af0573051d04ba046403f4039e032002f102cc029a023601d20189015a00f70086002f0000) else (0x188834a11e060017806c02000f803af808003f81f40e806c02080eeaa053829814803781b00d005e028013c09a049022004401d97c34a0e4068824010007f02f013c04001f0076230d2830012008002f00c004001f008003b1186cc23e0c004001fc0dc05e018008377830010808103f6230d9834419e0c004001fc0dc05e0180082bf024003e00fe506701fc0e000ef907883b01c80d005781c2f007f03c81d00d004101bf4107883b81c80d005802040fe070020e220d20500180080016808003140060020006a03301800b78419e0b40488213119698348140060020005a020d621a406703001680ac04001840bc054028013809a020fe070017c03fdc0c105a02cc1600af0548238109ac42fc0f1070834019e0c105a021010007f03701780a9b308f04400bc050018008003e0110077f03380be01ffe07002040e2041ddc1b308f02780bc04f010003bf81c00d1064030413e09104201c409c041aa814e06603200dc05e028013c05fbb8aa814e03701780a004f024803b1183f81c00d1064030413e071d6217e07f038010006e02a00ec06f97c2c00fe068833c10006101057e0880240108050026812406002f0100047fc1c20d1060827c0e355029c0cc06401b80bc050027803b200b404f023801eaa04781fe0e1068030414005e028013c06002000f803b11047816a05e02d807c01dfe0f107703841680b3050027c109a74c44160070033818008003880f407203401069d06702780fe05fd985001800b505602000e2020b500d0058027811c08c03080870013c0610208086d386cc13c01eb4e1b305a027803d4007f83841800b501800831106942000f1060827c1090007e83941c00cc05ac001a00ce06082d81600ac054028013e0910420107480e0067030417e0ba05b02a013e07f02080f006002d00600234812f05d020008203c01b80c005e02d0148030011a407f02e816c0ac05401f80dc04101780300110006082cc1600a004f8244108041e104f82474a091d28394102071c461a50bf039010007903701900a801fcbe5d12aa06941e00e106f028010005001800bc05000ec461a50bf02000fa06e032017b81988834a12e07202b80dc0410077030d284b80dc05502080bc05000ec441a509703900dc051027810406002f00f803b4a0e406702b80fc04100f803b5806941c80e0067032013c080030814009e020,0x1af51a821a1e195d18c3183617b6177716ea16b8167c162615cf154f14e91492145613f0133c130d129d11e9116b113c1100109a10100f9d0f2a0ec40e510deb0d5e0d150ca20c660bb20b590ae90a4f0a1009ac0946090a08d80899084207e9079f06fa062e058904f10480045e04480418039802e4027e020b019800fe009a0000))) else (if page < 23 then (if page < 22 then (0x11e02f008003e01a0074780bc02000f805801d7e04001fc0ec06e02f5f810007f03d01b80bd7e04001fc0f407602f4d80ec03801b809802d5502fe06e02800c005e020008ff034019e0c1050827812202f00f6b109782000fe06e0308140041fc0cf06082d013c061017807b660fe067830413c01ef1077037819e0c105002441090007f83e81ec0f1067f8838416809e017807801f6981800900400140076030014804401dfe0f1077033c18209104201075881a80cc064d6265f078838419e0cd06082000e2054020eb12e983c41ca0b805a82c00d402f013c001c20de06803341820b40425fb0d9f881c40a3e20dc06803341940c80464001fe0fc07703781b20d7068033f5896a0afe17c070837419a080036017c0a80418003841bc0d006682d0140084afe09c04c010404201fe825fa0d985001e20ed06683001000510180082d415fc2f014006002000fa07903400dc066030013808711955036611e05702400bc054010007ed415fc0c2041010e2307002d4120021f107283841be0d006703341930007083781a00c906082d0109dc0d0067830413e084d620e503f81ec0ee05401beb12aa053823c06e02a013c04001f0077883841a00cd06483041680910426901a00cf064830416009f04c0244109bc0d005a02c013e09104265e0d20384142091ee070835c1a00cf066032411e084f107203841bc0d6068033c19a0c40425540bf81b80bc030017808003e00ecbc02100f804711033c19a0c90380083c41dc0cf0668324188084c441a508803b81c20cf05881f80a2030010003b1106941dc0e8070834019e0c9062023c013e20ee073837819e0c906202134e18881fa0f1077038419e0b10380147819888102070037808003f55023e06e02f014009e030010004401dac42c014e04001b80c2050027808001dfc0f804081c40830007f83f41f20ee06f02fbc01820af04081c6000f107083781b80c1048df82bfa11ac42020c104001fc0e206102f01500a0020d380d0058028012208e0420130091d08e061b20b804b010006e028013409203b01680329c14c0a404401900b0057824010207f038010404001f007622088040015e090038010404000e,0x18e9189f1855180b17c11777172d16c7165715f1158e154414e11497144113c1135e132c129f121f11bb11a31181112b10ba10200fbc0f700ed60e220da20d630d240cc10c5d0c140bbb0b3b0acb0a4d09f709b8094808cb0858082607da078406ea065d05fa057a052104a1042103e5038e035202fb02e6024c01d9013200730000) else (0xe846b10be839010007f03701900a8050027eb10a082000fe06e03081400412f04f01fc0a004f00f003b4a17e0a702000fe06e03201780a8050027803b77035c0b5d08d625d10d285f81c808404001fc0fa06e02f015311169834a14006002000fa0300106230d285f81c808003f81e40dc06402f015003fc5ccbc1b30d285f81f80f804001fc0dc05eb4c55408f01780b602000f803b58969823c05e02a008003e00ec441a507f0390180080032017806002f016808003e0110076941fc0e002f807f661a509703900dc02f014804401dc0cc445540d2839018008003701900bc030017808003e00eb4c11f060020006002d012808002200ed2853823c06e02f01500a004f010007c01d88caa81b308f01780a802000f803b58955023c05e02a00ec04001f0076b12aa04780bc05401b808003e00ed285fc10006102f014004001f0076cc34a17e04001fc0fa079037017b5885f82c008003f81b80c20500106ee2d3044410204d02080ec072029010007c02369836614006002b010003001600a40417e0b4c1a50a0030010003701800835884bc10007f037015004001f0076ee02d015b4a12e07201b80b405601800bc05200ee0617e0b803c010007f03701780a00300146002000fe07d03701780760300106ee03f817c09f698280110060020006002d012808002200eddc1a5030813c06002000f804777169823c05e010007c01dbb80be04f00fda60a0030010007901d80c00416982800c004000dc06002d0105a60a0044018008002800c004001100748014007203001780a8052025010004401dbb81ac056e040e00306cc34a12e07201b806002f014803b5885f823c08003f81b80a802000f803b5885f810007f03b01b80a804fd6217e04f02000fe076037013ed3030012008003700c005e029012808001db80bc05002780c005e00e006802e3c05e00f806802c00ea003000fa03801800837011806002f013005801c008003d0018008001c00c004140060020007803001050010004101e00e0060020a0030010003c01c00c2800c001e00e00600209700c005e02a013003a5c06e01800bc05400e9701b806002f015009a5c06e01800bc04c00ebf02000fe07a03b01bafc07f03d01d80dc05e9701b805e02a013003a7407a01e00ec05401a,0x19f8196b190518ae181617f1174a16d7163d15b0154a14e4142313e6137512b4123411a9113610c310500fdf0f6e0efb0e610de10d6e0cfb0cd60c580bcb0b5b0b290a9c0a3609dd09ab094508df085f07d507b0078b071a069a063405ce054104d20488043e03cf0385033b02e4029a0250020601bc0172012800de0094004a0000)) else (if page < 24 then (0xd283c41c80e106082b813fd0434a0f107203841a00cf06082074a0f1072027c10207f030e5f0d285f81e20e4070833419207d03701780a2011e821a50bf04041e20e1037017bf41f20f107203841a00cf06682132f83f41e20e1038014409e011c461a507203801820ae05081b80ca00ed6255402a013c09a04b023e941c00c1037814405e02000f80471106941c006f02880bc040011e2c1a50726941fa0f107703901a00c1d283f41c00c1017808003e0100075540d283f41c00c103f815006002f010007c023bb834a06e02f014405e02000f8046aa0694142055017807f11955034a0c003e81b806002f010007f58869423c054010007c01dac42c011e07002000a002000f803ad3155025e0e006701b80a002000f803b1186cc25c06e01e80e406002f0075a60d9850018008003e8144060020d6217e04001fc0dc05e02a00ec06f88c36614008f0300100054018008003e00eb4c1a50a0030010007902880c00419782800ac04000e006002000e006358988caa81b308f015009e02000f803b5896a02fc11e04802000fe06e02a010403e00e8881fc0e406e02a014009e02000f803b11955023c0ff077037818205e02a008003e00ec440ff06002040720300106b10bf03c41c20de068033c1820b404202000fe06e02f01527407a01e00ec05e02d00d74235896980dc064028013c04001f00755408f01b80bc05002780c005e02000f803afc0fe03981c40dc041fe07003380bfd08e0617105a02940fe07102480dc06002f016803c00f6982800c005602a010007d018008377155009e04d025811e5c07103700bc05a02a0075a60b003f81f808003f01c80c205e028013c0417e04001fc0fa06702f016c03fa50bf039010007f03e81b80bc051e061b30d285f81f80f807202000fe06402f00bf8019c07f02ff03311155034a12e07201b80c8030017803b81988834a0fe06081b805e02000f80477716982c008003081780a004f02680832f96981c00cc040013c04001f0075a60a78380100050027808003e00efe07003380e405fd625a808f01780a803b010007c01dac4b4c11e027808003e00eb082000e406e03081780a8050027808003e00ed625a608f038004001f00755409781b80bc050027808003e00ed626220d283f805e029010007c02200ee066220d284b81fc0e401780b402200ee847030bf039010007f03c81b80da06402f50018008003880ec05a020b4c12f06002000a0030010004401dd08d3a171072033810007f03701900a8050,0x1c801c291bb61b5f1ab81a5219e2197c18fc18a3183217cc17a7175016df164515d21586150614ad143a13ba134712d4126111d4116110ee106e0fd40f560ebc0e630da20d4b0ccb0c3e0bf40bc50b110a9e0a5209fb096108fd088c07f207c3073606b6063605c30550051404a1044803b0035702e4026401e401570100008d0000) else (0x34e997cc461a50a704b82000f107783901c20d006603241820bf05a02c014a0a004802100e006e03201780a204f024010005e02100f803b11974434a14e09703c41c80e1064030414006e02880bf119744aa81a509704001e20ed07203841a00cd06402c014006e02a012c080031017803b11869425e0f1072038418209e037019004200ec465d10d284001f20f107483901a00cd06503101600a003b819008197c34a10007e83c41c80e106483181880bf0580144090040c461a50bf03c41c80e1066832418206e03201780a201f0085f80fe07a03c81b80bd97c2000f107203841600a50380144092011d283c41cc0e4070833c183a7429c0ce04f01fc0dc067028012401d88c34a0f0072038418206e0178086aa05380dc06b02f014009e04900f803b4e853819c09e03f81b80a004d007002f1186941e00e4070830410006e01780871186941e00e4070837819c0a004001b80a002fc461a507201b80ca02f,0xb06094e089a077e06e4060905480487043d03b0035902d9026601e6016600e6004c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1553 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3646 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank) i else 0x2000000000000000800000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000400000004000000000010002801200011202801100210001001000014010400281010000800280004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3647 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3647 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3647 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3647 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3647 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3647 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3647 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3647 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3647 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3647 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3647 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3647 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3647 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3647 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3647 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3647 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3647 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3647 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3647 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3647 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3647 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3647 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3647 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<3647 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 17, refAt (1536+i.val)<3647 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1553) : refAt i<3647 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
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
    · by_cases he18_21 : i<1344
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
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<3647, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1553) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3647, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1553
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18381f58060e0306021d8255808760a2e021d819580876045a05bc810ac0cc4042b0563010ac159c042b03bd010ac13fc042b03bf010ac16ec042b07d7010ac0a54042b0565010ac06040af50119817280466180201198428804660ac6011982b380466077a0119827f80466077e011982738046611fe0119834e804660afa0119843c804660e32011983478046614160119808c80856034a02158582808560d1a0215819780856043a021582dc808560b960215814380856042a021f82bb8087e02d60542810ec0c0c043b0a13010ec2ffc043b0741010ec0cec043b043d010ec120c043b066b010ec0b94043b098d010ec21e4043b033f010ec09dc043b0521010ec0874043f07cf010fc08bc043f0673010fc0a3c0a35021d8137808760eda021d82568087610a2021d82b1808760ace021d81de8087609fe021d81df8087609ce021d847f808760906021d8249808760ac2021d8509808760c42021d82db808760a86021d810e8087e11a6021f80b68087e0ab6021f81af8087e092e0b4680c2c0c64030b03bd00c2c13fc030b03bf00c2c1914030b0c0d00c2c033411d101198428804660ac6011982b380466077a0119827f80466077e011982738046611fe011980c28282a021b05330086c158c021b05450086c2144021b05670086c0ef4021b04ff0086c0efc021b04e70086c23fc021b03030086c302c021b0bff0086c1e74021b011f0086c01dc021b0c010086c284c021b07410086c306c021b06b50086c0b94021b033b0086c10f4021b04830086c19ac021b04ad0086c0bec021b069d0086c15f4021b04930086c1584021b0ad90086c0ffc021b068f0086c0434023304a7008cc1d4c02330601008cc0cac023302a1008cc0a5c02330557008cc15ec02330057008cc05dc02330b0d008cc1e5c02330967008cc0d7c02330c1d008cc16441811010d82998043610a2010d82b1804360ace010d81de8043609fe010d81df8043609ce010d847f80436023e010d82758043605f6010d8600804360906010d8249804360ac2010d82ac8043612ee010d834e804360afa010d850980436063e010d813f804360eca010d83f0804361086010d83cb804360a82010d81af804360ae6010d83fd804360eee010d81f4804360336010d80bc804360ef6010d860980436160a010d818a80436183a010d834680436183202bc803bc0c0c00ef0c0b003bc2ffc00ef079d003bc0b9400ef033b003bc10f400ef0483003bc19ac00ef04eb003bc12b400ef02fb003bc300400ef0851003bc158c00ef0567003bc0ef400ef04ff003bc0efc00ef04e7003bc23fc00ef0a13003bc21e400ef031b003bc01dc021b019b0086c0344021b05450086c14cc021b0c110086c0d7c021b070d0086c043402330547008cc269402330ad9008cc0464043f03ff010fc1c64043f068f010fc0694043f0185010fc1a34043f0b05010fc0cbc043f0589010fc09fc043f04e9010fc133c043f021f02e54162610a2058982b1816260ace058981de8162609fe058981df8162609ce0589847f816260ba2058982538162604ee05898469816260ea605898290816260a86058985698162608be062081ffc1f0c07ff027d01ffc129c0ea501198428804660ac6011982b380466077a0119827f80466077e011982738046611fe011983868046605ca0119819d80466087a01198241804660cd6011985d38046616e201198347804661186068c8086c2144021b04ff0086c0efc021b04e70086c23fc021b033b0086c10f4021b04830086c2ff414ad00d1818d80346067600d1821e80346090600d183358034605ca00d184c68034609d600d18256803460ac600d182b380346077a00d1827f80346077e00d1827380346062600d184ae803460cfe00d1849e80346064200d182a38034601a2010d82b4804361176010d807880436021a011983478046612360119860b80466052a0119823d824ca021b08510086c158c021b05670086c0ef4021b04ff0086c0efc021b04e70086c23fc021b0a130086c282c021b08c10086c0694021b068d0086c0a34021b027302f6403460ac600d182b380346067600d1821e8034605ca00d1818d80346090600d183358034609d600d184ae80346127a00d182a380346077a00d1827f80346077e00d1827380346182a00d185f98034617f2068e803bc0c6c00ef0c01003bc302c00ef0303003bc2ffc00ef0a13003bc1d0400ef0c1b003bc1ad400ef02e5003bc0cec00ef043d003bc120c00ef066b003bc13ac00ef0323003bc0bec00ef0851003bc158c00ef0567003bc0ef400ef04ff003bc0efc00ef04e7003bc23fc00ef069d003bc15f400ef0493003bc158400ef0879003bc0ce400ef0c1f003bc0c4c00ef095d003bc19fc00ef093d003bc0c8400ef0547003bc308400ef0317003bc235400ef068d003bc043400ef032b003bc0a7400ef02a1003bc0a5c00ef068f003bc155c00ef057b003bc069400ef0057003bc05dc00ef0ba5003bc2c3400ef058f003bc068c00ef00770068c019c01a300d1008cc196c0233064f008cc046407ff031f01ffc0fb40cc1010d82b1804360ace010d81de8043609fe010d81df8043609ce010d8346804360906010d819d80436087a010d818d8043605f6010d833f804360642010d81898043609d6010d8191804361802010d84288043611fe010d834e804360afa010d8249804360ac2010d843c804360672010d848d80436057a010d834780436064e010d8148804360512010d80d2804360ab6010d82bb80436174a010d85958043616ca010d801e804360092010d80b1804360342010d832d804360cae010d8409804360b12010d808680ffe063a03ff81ff8194a184305630610c159c18430c0b0610c0cec1843043d0610c0b941843031b0610c120c1843066b0610c13ac184302fb0610c284c184303030610c2ffc184306b50610c3004184307410610c306c18430c1f0610c25741843093d0610c151c1843067f0610c0c84184303130610c1e741843098d0610c12b41841) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x69d005ec15f4017b00ed005ec192c017b0645005ec032c017b09e3005ec0334017b053d005ec2b7c017b04a3005ec02f40e0500ed8428803b60ac600ed82b3803b6077a00ed827f803b6077e00ed8273803b611fe00ed8181803b6181600ed85ff803b60f3a00ed808f803b600ee00ed8600803b6142600ed83a0803b6183600ed835a803b605ca00ed819d803b6087a00ed8241803b60cd600ed817d803b6092600ed82b0803b60ab200ed84bb803b60d3a00ed82be803b610f200ed80768060e03360183808c8060e1186018383628060e0d1a018386098060e06620183810a8060e0ece018381408060e099e018383f08060e05e6018384218060e0f2e018382a08060e06be018382528060e0eee) (ReplayFast.packedGroup 2 0x9e0906002782498009e0ac2002782ac8009e12ee002785098009e0a7a002783f08009e12ce002782268009e004e0570805ec2144017b0563005ec159c017b03bd005ec13fc017b03bf005ec139c017b08ff005ec0c0c017b0c0b005ec2ffc017b079d005ec047c017b0077005ec284c017b0741005ec3004017b))))
def a0 : List (Nat × Nat) := [(19,0x2aa869404201f), (59,0x6230d283901c20c1037014405e021), (94,0xc461a5072038418206e027813405e021), (104,0x6230d285f81e20e407083241820a003701900a201f), (134,0x31186941c80e106803341900c1037013c05e021), (140,0xc465d10d285f825c0fc07883901c20c105001b80bc02f), (194,0x74234e853813c07f03701900bc050027813409200e), (266,0x3a1188c2000fd07a03c41c80dc06081fc0f6064), (511,0x10007e83c41c20df06803341880a0)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5984c68016615160059842c8016611f20059818c8016610a20059843c80166067e0059818d8016613a2005983ce801660dba00598509801660e860059802c801760ac6005d86008017601a2005d82a2801760a66005d84d2801761822005d8566801760a82005d802e801f607fe007d82a9801f600e2007d808c825d200c300590030c0c6400c30a130030c214400c3069d0030c13ac00c306db0030c039400c300f90030c1ce400c306fd0030c0da400c309930030c13fc00c306ef0030c302c00c303bf0030c23e400c304e70030c2a2c00c3095b0030c2a3c00c3057f0030c1bcc00c30ba702b6401660636005982498016600c20059836b801660e720059802c801f61422007d8072801f613e6007d8547801f6181608f88030c065400c3033b0030c10f400c304830030c132c00c303190030c21e400c3033f0030c284c00c308510030c13ac00c302e50030c249400c309d10030c19ac00c3079d0030c1d0c00c3098d0030c1b7400c30a8b0030c23e400c308590030c018400fb053d003ec009c00fb04a3003ec22ac00fb0bdb003ec158c00fb03bd02b340186032a0061802e8018610f200618030801f613ee007d83df82aa200c301950030c017400c308790030c01dc00c30b5d0030c125c1551005d85098017610f2005d84c98017612ce005d81af8017600ee0b5c802cc065400b301a1002cc0c6c00b3033b002cc10f400b30483002cc132c00b304ad002cc0c6400b30493002cc158400b30559002cc25dc00b30a13002cc214400b3069d002cc0ce400b306d7002cc1ce400b30747002cc1bf400b306f5002cc1b6c00b306d9002cc039400b300f9002cc27cc00b302ff002cc078400b304ff002cc150400b30369002cc259c00b30c05002cc1ae400b303bf002cc1bbc00b308f9002cc139c00b30a8b002cc1b4400b3095b002cc15fc00b3079d002cc1d0c00b306f3002cc1b8400b3054d002cc018400b302f3002cc0f6c00b30521002cc2c7c00b3027f002cc016400bb0131002ec058c10250059817a801660dae0059834e8016609ce005982bf801660ada005980a28016606720059819d80166006e005983a38016603c20059825a801660afa0059821e801660aee005984748016608da005980bb8016600ba0059828b801660456005982e08016603960059829c8016600b2007d806a8163a00bb06d7002ec051400bb0879002ec0cf400bb009d002ec025400b9006182b880186094a0061813a8018607d2006183378018605e20b1e802ec068c00bb0493002ec1ce400bb09f3002ec158c00bb0567002ec0ef400bb04ff002ec0efc00bb04e7002ec1a3c00bb0851002ec23fc00bb069d002ec0c6400bb0be9002ec204400bb0483002ec158400bb0559002ec25dc00bb033b002ec10f400bb0329002ec05dc00bb05ad002ec163c00bb064f002ec0c5400bb00d5002ec0c7c00bb03ed002ec17a400bb0539002ec072c0ae5004382498010e0e72004384f98010e0ac6004382b38010e077a0043827f8010e077e0043836b8010e14260043818c8010e0e86004383ce8010e0d3a004382be8010e0d56004383ec8010e00fa035e800cc21440033069d000cc124c003309f3000cc158c00330567000cc0ef4003304ff000cc0efc00330805000cc0c64003304e7000cc23fc003302fb000cc15f40033033b000cc10f400330a13000cc21e400330483000cc152c003306a9000cc22440033073f000cc14ac00330975000cc20dc003300190021c23e40087095b0021c1fc40087098d0021c1bc4008706d70021c1d1c008706b70021c0bfc008707ff0021c1b0c008707fd0021c01f40087035f0021c1e4c0087019b0021c2dd400870af90021c2bec008707010021c058c008701670021c23a400870181039840066142600198354800660a560019841b800660926001984f9800660ac6001982b380066077a0019827f800660a960019839f8006612ea0019842880066077e001982738006611fe0019818c8006611220019834e80066100a0019843c80066067e001982be800660672001981818006601960019828a80066024600198092800660032004380938010e0dae0043842a8010e0ff20043845e8010e05ba004381708010e0342004380cb8010e0346004383478010e0d1a004384218010e007e0043835c8010e0092004380258010e0086005d832b801761606005d80b18017602ce005d84748017600ba0730801fc2144007f04ff001fc0efc007f04e7001fc23fc007f0339001fc0184007f0069001fc019c007f0b03001fc193c007f0177001fc05ec007f0adf001fc00fc0f8900cb81818032e10a200cb834e8032e077a00cb827f8032e077e00cb84028032e063200cb82738032e11fe00cb82be8032e142600cb805e8032e0dae00cb83758032e036600cb84218032e103600cb83ff8032e032e0b44805ec0c0c017b0837005ec2144017b04ff005ec0efc017b04e7005ec23fc017b0879005ec0cfc017b033b005ec10f4017b0a13005ec120c017b066b005ec2fec017b07f9005ec22f4017b019d005ec066c017b07490400401de095a0077817d801de1802007782b1801de0ace007781de801de09fe007781df801de06760077821e801de142600778241801de060600778191801de181600778275801de0cd600778172801de17fe007783a0801de0f3a0077835a801de183600778013801de1086007783cb801de00ee00bd81ae802f604ba00bd849e802f6118a00bd840a802f6102e00bd8160802f6096a00bd80fd802f60c4200bd82db802f613ce05b0803bc284c00ef0303003bc302c00ef0bff003bc1ad400ef0c01003bc1d0400ef0c1b003bc158c00ef0567003bc0ef400ef04ff003bc0efc00ef079d003bc009c00ef0843003bc1e5c00ef035f003bc01dc017b033b005ec10f4017b0483005ec19ac017b04eb005ec0bec017b0851005ec139c017b08ff005ec1a74017b057d005ec047c017b00bd0065c15a4019702630065c0434019707fb0065c066c019701190065c0a741229) (ReplayFast.packedGroup 3 0x733002ec12cc00bb01e1002ec158c00bb0537002ec159c00bb071f002ec0ef400bb04ff002ec0efc00bb04e7002ec23fc00bb0a6d002ec13ac00bb0a1103a3401660632005985098016610a20059819d8016606720059818d8016600b2005d82598017603c2005d829b801760a82005d807c801760dae005d81728249200b3031b002cc0cec00b3043d002cc120c00b304cb002cc0c6400b30879002cc0cfc00b30a13002cc214400b30061002cc1b5c00b302e5002cc19ac00b309d1002cc263400b3079d002cc2a2c00b306dd002cc23e400b30859002cc016400bb09f7002ec21cc00bb0b9f002ec0efc116d00598030801660dae005981728016606760059821e80166090600598265801660cd6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4382b18010e11f2004382b38010e1516004383688010e12b6004385478010e077a004383798010e0f3a0043835a8010e131a004383a38010e09fe0043836e8010e004e004383c88010e05c60043817f8010e077e004383618010e09ce004383468010e13d6004380cf8010e03360042802ec0c6400bb0a13002ec214400bb033b002ec0ce400bb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4385f48010e00b20043819d8010e087a004382418010e09960043818c8010e1426004384288010e0d3a004382498010e09d60043839c8010e1022004384f98010e00ee) (ReplayFast.packedGroup 0 0x10e00ba))))))
def a1 : List (Nat × Nat) := [(12,0x5540d283901c009f032013c04200e), (31,0x1ac434a17c09702000fa06e03201700a204001880bc05a00e), (33,0x1a507083040e204f), (44,0x1a507083040a204f), (46,0xd2839418204f), (59,0x31186941c80e106081b805e021), (94,0x6b12aa06941e20e4060827c0c806102f014009e02f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd585fb803560c9600d583228035613c600d582b48035604c607a28068c214401a304ff0068c0efc01a304e70068c23fc01a30a130068c1bbc100100cb854581bb200fb0879003ec0cfc00fb0a13003ec0bbc00fb06cf04c44013610a2004d82b1801360ace004d81de8013609fe004d81df8013609ce004d847f801360632004d8509801360676004d819c801360e72004d827580136009a007d8259801f603c2007d8494801f60a6e071e8026c1ce4009b00590026c1e74009b08510026c158c009b05670026c0ef4009b04ff0026c0efc009b04e70026c23fc009b00430026c14ac009b0a130026c01dc009b08f90026c2624009b090b0026c2164009b0c010026c01e4009b004d003ec259c00fb035f003ec206400fb06ef003ec03ac100100798509801e6121600798428801e609fe007981df801e609ce0079847f801e60d3a007982be801e610f200798037801e601ce00798417801e6161a00798584801e6140e00798377801e60c9600798322801e6084e00798218823a2009b0a130026c14ac009b07390026c01dc009b08f90026c242c009b05670026c0ef4009b04ff0026c0efc009b04e70026c0cec009b043d0026c120c009b03390026c243c009b06410026c18b4009b05450026c099c009b07c10026c0cdc009b02db0026c1a3c009b00790026c02cc009b0b830026c2c64009b0b170026c25d4009b004d003ec02840d8500798509801e612160079843c801e609260079819c801e6105e00798586801e6161200798032801e607a2007981e2801e6113205fe803bc2a2c0fe100598428801660ac6005982b380166077a0059827f80166077e005982738016611fe00598021801660a560059818c80166090600598249801660ac2005982ac8016612ee0059834e801660afa005985098016610f2005984c0801660d460059839c8016609d6005985368016600b2007782a0801de12ce007781af801de0aa6007785e4801de12ea00778074801de0f2207fa802cc0c6400b30a13002cc260400b30851002cc158c00b30567002cc0ef400b304ff002cc0efc00b304e7002cc23fc00b30483002cc124c00b30561002cc156400b30977002cc010c00b3052b002cc1a8c00b30739002cc13ac00b30a6d002cc1a7400b3057d002cc0ce400b30059003bc01dc00f308f9003cc216400f3090b003cc300400f3007d003cc2eec00f30025003cc01c400f30975003cc18b400f30b0d003cc01940d850077818c801de1426007784c0801de10a2007782b1801de0ace007781de801de09fe007781df801de09ce0077847f801de090600778249801de0ac2007782ac801de12ee00778021801de0a5600778351801de0e7200778275801de14da0077836e801de06760077821e801de10f20077834e801de06720077849c801de0ce20077803b801e6100a007983c8801e6082a0079820b801e608360079820c801e612ea007982a9801e617260079829e801e602de0079806f801e6018e00798012801e601d2007980c3801e600f200cb85338032e012a00cb84c28032e12ba00cb82b48032e14f60544804ac158c012b0567004ac0ef4012b04ff004ac0efc012b04e7004ac0b7c012b02db004ac1a34012b068f004ac29a4012b0a7d0398401e6067600798241801e6063200798509801e6130200798428801e60ace007981de801e609fe007981df801e609ce0079847f801e60926007982b0801e60ab2007984bb801e6008600798295801e60d460079839c801e609d600798536801e6087a00798338801e60dba0079853c801e604ce0a82803bc0cec00ef0483003bc0c6400ef0a13003bc260400ef0851003bc159c00ef03bd003bc13fc00ef03bf003bc139c00ef08ff003bc124c00ef0561003bc156400ef0977003bc010c00ef052b003bc1a8c00ef0739003bc13ac00ef0a6d003bc10f400ef0671003bc24e400ef0059003bc1b7400ef02f9003bc1a7400ef0857003bc0cdc00ef0a67003bc261400ef0267003bc15a400ef0545003bc01dc00f3090f003cc01ec00f30787003cc1b0400f30927003cc03a40e5d0077817c801de063200778073801de178a00778254801de09be00778603801de07e20896802cc0c6400b30a13002cc260400b30851002cc159c00b303bd002cc13fc00b303bf002cc139c00b308ff002cc120c00b30493002cc158400b30559002cc25dc00b30043002cc14ac00b306a3002cc1ce400b304eb002cc29b400b306dd002cc0be400b3069d002cc15f400b3033b002cc0ce400b302ff002cc01fc00b30033002cc24d400b30805002cc215c00b301ab002cc06c400b3068f002cc1a3400b3029f002cc016400ef08f9003bc29ac00ef0267003bc098c00ef07e5003bc151400ef0569003bc039c03090059827f80166077e0059818c801661426005984c08016610a2005982738016611fe00598241801660926005982b0801660ab2005984bb801660d460059839c8016609d600598536801660d3a0059819c8016606760059801980166100a0059843c80166105e00598038801f2008703190021c0cec0087043d0021c284c008708790021c2144008704830021c132c008700590021c017400870043003bc1b5c00ef02e5003bc19ac00ef098d003bc2a2c00ef0837003bc23e400ef0989003bc216400ef079d003bc1b7400ef009d003bc158c00ef0077003cc025400f30567003cc217c00f30b65003cc01e4019703bd0065c01c400f9009d85098027610f2009d84fb80276116a0872804ac0174012b0043004ac1b5c012b02e5004ac0cec012b043d004ac120c012b04cb004ac19ac012b098d004ac20dc012b079d004ac2a2c012b0859004ac284c012b0989004ac23e4012b0059004ac1a74012b057d004ac0ce4012b0563004ac3004012b0077004ac159c012b085f004ac0ef4012b0bbb004ac25d4012b06c3004ac1e5c012b007d004ac0094012b0071004ac18b4012b00650586401f60632007d8428801f60dba007d85ed801f61772007d8251814f200c301950030c064c14a9) (ReplayFast.packedGroup 4 0x1785098005e0ace001781de8005e0906001782498005e0ac2001782ac8005e12ee001780218005e0a56001783588005e0d4e001784ba8005e0fbe001783c88005e01960017847c8005e12160017803e8005e09fe001781df8005e10a20017834e8005e100a001784218005e01d6001780688005e06be001781fc8005e07ea001780648005e01c20017803c8005e01ca001781338005e04c6001782a28005e10d20017800b818f201db05630076c159c01db03bd0076c13fc01db03bf0076c139c01db03370076c0b7c01db02db0076c1a3401db068f0076c03b4021b01910086c059c021b07a70398403b6160e00ed825d803b602f600ed804581cc201cb0a130072c159c01cb03bd0072c120c01cb04930072c158401cb05590072c25dc01cb00430072c14ac01cb06b10072c1a9c01cb09750072c1f7c01cb07910072c032c01cb08f90072c242c01cb007d0072c13fc01cb03bf0072c214401cb069d0072c201401cb08430072c03ac01cb00d10072c0d7c01cb03f90072c0fd401cb00c90072c038401cb00790072c136c01cb033b0072c10f401cb04c50072c1f0401cb0acd0072c151401cb08690072c005c0c7900d582b380356077a00d5827f80356077e00d58021803560a5600d58509803560d4e00d584ba803560fbe00d58428803560d3a00d583c880356100a00d5824180356092600d582b0803560ab200d584bb803560d6200d58273803560afa))
def a2 : List (Nat × Nat) := [(11,0xcbe1a508003c41c209f028013c08c021), (33,0xd2838418204f), (38,0xc461a5070814009e020), (44,0xc461a5070814009e01f), (48,0x1b30bf81780a0030010007c02200e), (59,0x1a5078839015e09f), (62,0x1a5070827c09e00f), (74,0x6230d985f02f0101078838410007f03a01b00d0041), (78,0x188834a0c105701780a001f), (101,0xd2838415e09f), (104,0xd625540d285381c80ae03201500a004f), (106,0x65f0d285f829c0f107083780bc050027808402200e), (118,0x188c36617e0be05e02020f107081fc0e806e02f81700b0041)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5983698016610f20059836a8016615020059816f8016605b60059802c801f609ce007d81df801f609fe007d8527801f6077a007d80ca801f60ace0b6e802cc1ce400b302df002cc2fdc00b3068d002cc06641799004d8241801360926004d800b801360aba004d82aa8013612ea004d8509801361156004d838f8013610e6004d8021801360a56004d8369801360e66004d84f98013610a2004d819c801361646004d835d80136009a005985a080166077e005985c48016600de0059805982cfa009b0a130026c005c009b08ab0026c1c7c009b053d0026c21cc009b00430026c14ac009b06d30026c1bec009b04930026c27cc009b08fd0026c013400b30807002cc2bcc00b300e705bc40136002e004d8399801360926004d84f98013610a2004d8021801360df6004d85098013610e6004d8295801360da6004d8455801360e3e004d8241801360aba004d82aa8013612ea004d819c801361646004d835d8013616d2004d83ce8013609b6004d819d80136087a004d8262801360606004d85f4801360e72004d843c8013601ea004d8078801360d0a004d816f8013605b6004d802680166077e0059827f80166077a005982b38016616de005984e68016603320bcc8026c1bec009b07330026c284c009b08730026c21e4009b08510026c2e24009b019705d24005e0086001782958005e06320017819d8005e087a001785098005e10a2001782418005e0ac6001782b38005e077a0017827f8005e077e001782738005e11fe0017800b801360636004d8026801660dde0059802c801f6098a007d826d801f600fa009580658025611f2009580a68025612160095806880256012a00d5836b803560e7200d5837a8035601f200d5834b803560d4e00d5840c8035612ea00d580cb803560f2200d5859380356141600d58347803560d5a00d581428035602ca00d582e98035604da0548804ac14ac012b0563004ac159c012b03bd004ac13fc012b03bf004ac139c012b00d1004ac2144012b08ff004ac13ac012b0095006ac29b4180100d184288034611fe00d1819d80346087a00d1824180346066e00d180d5803460d36068e804ac284c012b052b004ac242c012b0563004ac159c012b03bd004ac13fc012b03bf004ac120c012b0493004ac1584012b0559004ac25dc012b0879004ac025401a301970068c066401a300830068c1a9c01a306b10068c210c12e9009582b1802560ace009581de8025609fe009581df8025609ce0095819d80256087a009582418025617ee00958505802560d36068e8041c2c6401070bd5058b40166009a0059800b80166063600598428801660ac6005982b380166077a0059827f80166077e005982738016611fe00598021801660a560059818c8016606760059821e8016614260059843c801660d3a00598241801660672005983ce801660e86005983528016617b60059839c8016602de005980c38016609d6005985368016600b2008381968020e10b2008384028020e0ce2008380198020e082a0083820b8020e08320083801b8020e14ce0083804a8020e101e06b8802cc0c6400b30a13002cc1d0c00b30851002cc158c00b30567002cc0ef400b304ff002cc0efc00b304e7002cc23fc00b30043002cc14ac00b306a5002cc1ce400b304eb002cc29b400b3004d002cc1e7400b30bdb002cc065400b306ef002cc005c00b3031b002cc0cec00b3043d002cc2fdc00b300590041c0c140107090b0041c23e4010709390041c26140107095d04d240166063200598509801660e8600598428801660ac6005982b380166077a0059827f80166077e005982738016611fe00598021801660a5600598352801660e72005982758016614da00598026801660f3a005985ed8016600e20059837780166002e0059818d8016610f20059853a801660356005983478016617e60059848b8016610320059853380166127208f88026c005c009b031b0026c2144009b05630026c159c009b03bd0026c13fc009b03bf0026c139c009b08ff0026c010c009b052b0026c0c64009b08790026c0cf4009b0a130026c1a74009b03f50026c0fdc009b03fb0026c128c009b06910026c0d7c009b06db0026c14f4009b071f0026c25d4009b00f50026c1e1c009b06d70026c29b4009b07910026c1514009b0bf30026c2014009b068f0026c06ac009b004d002cc1e7400b306a5002cc28c400b30ba7002cc2d0c00b30a75002cc066400b30731002cc2bf400b30083058e4013610a2004d82b1801360ace004d81de8013609fe004d81df8013609ce004d847f801360356004d819d80136087a004d843c801360906004d8065801360f82004d847c8013605be004d8421801360d1a004d80b8801360312004d80cb8013601da0b54800bc2144002f0563000bc159c002f03bd000bc13fc002f03bf000bc139c002f08ff000bc010c002f052b000bc0c64002f0483000bc124c002f0561000bc1564002f0977000bc0cec002f043d000bc284c002f069d000bc0164002f079d000bc1314002f04db000bc0134002f06a7000bc1ac4002f0975000bc1f7c002f0791000bc2014002f007d000bc032c002f08f9000bc242c002f0843000bc03ac002f00d1000bc005c01ab03ab006ac06d41805001785098005e0ac6001782b38005e077a001782418005e0926001782b08005e0ab2001784bb8005e0086001782958005e009a001783588005e0d4e001784ba8005e0fbe001783c88005e00b2001783ce8005e01960017847c8005e12160017803e8005e09fe001781df8005e10a20017834e8005e100a001784218005e01d6001780688005e06be001781fd8005e07ee001781fa8005e07e6001780cb8005e0312001780708005e02e20017826d8005e06760017821e8005e098a001782738005e11fe0017843c8005e01aa001780768005e002e00e380718039600f200e583e080396159a00e5851d803960ad200e5824a80396001a04c2803cc0fcc00f30267003cc098c00f30a3b003cc15a400f30495003cc00340985) (ReplayFast.packedGroup 4 0x6e0086001b82958006e0632001b84288006e009a001b819b8006e0356001b80d88006e00fa001b83898006e0f3a001b82418006e0926001b800b8006e0aba001b82aa8006e12ea001b84f98006e0e72001b82758006e1426001b84558006e0e3e001b829e8006e10e6001b80218006e0a56001b83698006e0e66001b802c8006e0daa001b85408006e11f2001b85028006e00e2001b80758006e15fe001b857e8006e14fe001b85b68006e0d06001b81848006e00360021845680086004207b0803ec0cec00fb043d003ec120c00fb04c5003ec136c00fb07ad003ec1a6c07710059803780166004a0059850980166002e00598455801660e3e00598399801660926005984f98016610e60059847e801660086005982958016610f20059834e801660f3a0059852780166178a005981df80166101e0a088026c120c009b04930026c005c009b055d0026c1554009b09750026c27cc009b07390026c284c009b08ab0026c1c7c009b08730026c010c009b052b0026c1b4c009b03190026c2144009b004d002cc23e400b30a8b002cc275c00b3079d002cc1c4c00b30059003ec009400fb00ad003ec2d3414fd0059818c8016610a20059824980166002e005984f9801660e72005985458016613ae00598389801660906005982ae801660aaa005984ba8016609d6005983998016617d2005985098016611560059838f8016610e600598021801660a56))
def a3 : List (Nat × Nat) := [(11,0x31186941c204f), (13,0x34a0e106801fc0dc04f), (60,0x32f95502980f107083440aa050027812808e011), (62,0x6942000e1068027c0f8078), (65,0x188c366140097030010006e01800bc04000e), (104,0x3a086941c20de0680280102041)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2381508008e094a002382b88008e05ee002380e98008e0eb6002380218008e0a72002380118013601a607788021c0734008705e90021c11240087044b0245400761426001d800d800760a56001d802e8007600ee001d84c4800761156001d82b1800760ace001d81de80076106e001d843c800760676001d821e800760906001d8335800760fc6001d800b8007610a2001d834e800760632001d85cb8007611f2001d841f80076099a001d84c6800761802001d84f6800760336001d825180076033a001d83908007609fe001d82a58007601ee001d80798007606b2001d80cb800761032001d817080076077e001d8273800760d1a001d816e800760d1e001d80d0800760926001d82b0800760ab2001d84bb800760672001d82a480076020e001d80b2800760c6a001d808b800760ae6001d825280076089a001d82d0800760086001d81a8800760522001c8021c01240087004b033c400761426001d80cb800761032001d84b3800760676001d821e800760672001d817f800760d72001d8031800761606001d817e80076003a004380e28010e0a76004381e68010e07920584800ec1754003b06c7000ec084c003b0311000ec150c003b001d02c24006e002e001b85098006e0d52001b839c8006e00360043838f8010e1312004382a98010e00ee004383ef825d20037001b0021c284c008700170021c1aa4008707390021c13ac008704ad0021c20fc008708510021c1a74008703190021c2e5c008708790021c29b4008700770021c23e40087090b0021c010c009b05630026c159c009b03bd0026c13fc009b054b0026c06dc009b00f70026c1ebc1031004385098010e12160043818c8010e002e004383548010e0e72004382758010e14da0043818d8010e095a0043819d8010e087a004384288010e0926004382418010e1156004384398010e0aba0043829e8010e01ee0043807a8010e01e2004382aa8010e0a96004385968010e1076004381ca8010e0736004384ba8010e09fe004382738010e00de004380428010e0166004380758010e032e004381de8010e0ace004380108010e066e004380d88010e10ca004383468010e053a004381468010e057a004381628010e0086004d8180801360a16004d849a8013603ca004d80f380136009a005983b18016600b20083813c8020e0ade008380058020e0c7e008381f28020e1622008381878020e0dbe008383a58171a001702ed0005c002c010705e90041c1d5c0a7100598428801660676005982418016606020059849a80166009a005983b1801660eda0059834e8016606320059800b80166172e00598509801660d9200598363801660cda00598188801660b3a00598499801660c920059821b8016605ce005981948016609020059823f801661136005982f4801660b8e005980058016608be05f48026c09c4009b06c90026c0b2c0a0d004385098010e002e004383548010e0e720043814e8010e09d6004381468010e058a0043815e8010e09fe004381de8010e0ace004384558010e0a7a0043837d8010e0632004385368010e095a004384288010e0d3a004385cb8010e0afa0043819d8010e087a0043843c8010e0906004384dd8010e0d76004380ff8010e03ee004380fa8010e009a004385bb8010e04e2004380218016612de005984c880166010e0059801c8016600b2008384998020e0aee0083843d8020e02d6008381418020e160a0083857a8020e099e008382088020e0c9200838041802560796053a8041c090c010701c303634016608f20059823d801660a0e005983638016608b605ae8026c1d8c009b05c70026c1d340bd10043843c8010e090a004384288010e04e2004381658010e0a0e0043810b8010e0a42004381418010e0b8e0043823f81d3a004304830010c124c0043055d0010c1554004309750010c284c004308730010c0ce400430b3f0010c2c8c0d75001b85098006e002e001b83548006e0036002180108010e1156004384398010e0da60043838f81b5200430a130010c005c004306a90010c1ce4004304eb0010c12b40043083f0010c21e4004305630010c159c004303bd0010c13fc0043054b0010c06dc00430b7d0010c2bbc004300210021c01dc008708f90021c26240087090b0041400860632002185098008606760021819c800860966002180f08008612520021829b81c7a00370a13000dc005c003706a9000dc20fc00370129000dc064c0037001b0010c158c004305670010c0ef4004304ff0010c152c004301b705a94006e0326001b80738006e00de001b85098006e002e001b83548006e0e72001b841f8006e10a2001b834e8006e0632001b85cb8006e1156001b847e8006e0e66001b837d8006e0e3e001b803b8006e16f2001b847c8006e036e083a800bc0c64002f0a13000bc2144002f0493000bc010c002f052b000bc005c003708ab000dc21cc003709f3000dc14f40037071f000dc1ce400370021000dc006c009b031b0026c099c009b02630026c201c009b00e70026c28f4009b06dd0026c1e74009b086b0026c032c009b0b410026c208c077d002182418008609260021800b800860aba002182aa8008612ea002184f9800860e720021827580086142600218455800860e3e0021843980086008600218295800860da60021837d800860e660021843c8008610a20021834e8008610b200218402800861516002184eb80086077e002183ce8008616720021852780086004a00218057800860daa0021854080086066e0021816f8008605b6002185b980086179a03b8800dc120c00370493000dc005c0037055d000dc155400370975000dc27cc00370739000dc13ac00370a13000dc22ac0037071f000dc14f400370873000dc010c0037052b000dc1b4c00370733000dc0c6400370879000dc21440037001b0010c23fc0043086b0010c20fc004304e70010c1b7400430a030010c0efc00430a4f0010c0094004300af0010c2a5c00430a810010c0cdc004302df0010c0b6c00430b730010c2f340771) (ReplayFast.packedGroup 3 0x1970011c0ef40047083d0011c159c0ac5001d800d800760a56001d802e80076106e001d819d80076087a001d824180076099a001d833580076131a001d81708007605ba001d85098007600ee001d84c48007611f2001d843c800760fc6001d841f8007610a2001d834e800760632001d800b80076172e001d8249800760ac2001d82ac8007612ee001d8251800761156001d82b1800761802001d82b38007613da001d81de80076033a001d80cb800760346001d80cd8007609fe001d839080076077e001d82a5800760636001d82738007601de001d807b800760d1e001d83468007606b6001d84b3800761032001d800e8008e0eee002380bc8008e021e0023801f8008e0c6a002381a98008e0216))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f85f4800fe107e003f8428800fe0d3a003f818c800fe002e003f85cb800fe0ac6003f85b7800fe0f7e07a48011c006c0047052b0011c0174004708370011c0cec0047043d0011c120c004704cd0011c19ac0047098d0011c01dc004708510011c1a74004703190011c005c00470b970011c0c6c004700f70011c152c004709f10011c13fc0047) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f800d800fe0a56003f802e800fe106e003f819d800fe087a003f8241800fe099a003f8335800fe131a003f8170800fe05ba003f803b800fe11f2003f843c800fe0fc6) (ReplayFast.packedGroup 0 0xfe1426003f800e800fe0a82003f8011800fe0a7a))))))
def a4 : List (Nat × Nat) := [(5,0xaa80ec06e03581a00cd04200b402200d), (11,0x6941c204f), (13,0x1a504f81b809e041), (14,0x15fc34a0f104f81b809e020), (16,0x188834a140088030010006e01800bc04000e), (17,0x6941e209f037014409e011), (31,0x197834a0f104f81b809e020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d83c880076077a001d840580076141e001d8485800760626001d80778007606ce001d81b28007611f2001d816a8265a00370a13000dc0c6400370019000dc1d0c00370017000dc1d140037079d000dc21440037069d000dc2e5c0037033b000dc10f400370879000dc120c0037005d000dc19ac0037001b000ec0074004705410011c0da4004709930011c0d7c004703610011c154c0047080d0011c25d4004708bf0011c2d74004707910011c0cdc004702e10011c065400470b7101b2400760032001d83ce80076002e001d850980076003a002384068008e154e002382a58008e0ace0023827f80ef2003b0a13000ec005c003b0019000ec1d14003b033b000ec10f4003b0483000ec0174003b066b000ec0c64003b0743000ec1e74003b0851000ec1a74003b0b97000ec21e4003b001d0011c0ef4004705670011c158c004700230013c152c004f0b2d0013c293c004f0b9f0013c0654004f08f90013c27c4004f0a8b0013c203c004f07e304ff4008e0906002382498008e003a002381de8008e0ace002382b18008e0aba002382aa8008e12ea0023837d8008e11fa002385098008e002e0023800c8008e0e8a0023819d8008e087a0023802e8008e0cd6002382758008e0632002383a18008e0f3a002384288008e0d3a002385cb8008e0afa0023843c8008e01ee0023804e8008e15160023849c8008e0fc6002385ab8008e1722002385cc8008e1402002385bc8008e13ca002384a08008e05ba0baa800ec006c003b0a13000ec005c003b0019000ec1d14003b033b000ec10f4003b0483000ec0174003b066b000ec0c64003b0743000ec1e74003b0851000ec1a74003b0b97000ec15f4003b0879000ec13fc003b03bf000ec152c003b04e7000ec03dc003b08ff000ec215c003b085b000ec0cdc003b01a9000ec06bc003b07e3000ec1a3c003b068d000ec2a2c003b085d000ec23e4003b0bdf000ec2fc4003b0bdb000ec03a40ff5001b85098006e002e001b800c8006e0e8a001b819d8006e087a001b82418006e00ba001b83358006e0632001b83a18006e0f3a001b843c8006e0672001b829e8006e12ce001b80138006e0946001b82a98006e1156001b84ba8006e0ac6001b82b38006e077a001b827f8006e17b6001b82a58006e004a001b80388006e01ee001b84248006e0fc6001b85458006e11f2001b83cb8006e16ca001b85868006e0c5a001b803281b0a00330017000cc120c00330493000cc158400330559000cc25dc00330a13000cc006c0033052b000cc01740033001d000cc1ce4003309f3000cc158c00330567000cc0ef4003304ff000cc152c00330023000cc0064005709670015c00ac005b002d025240066003a0019836b8006614260019839c80066002e001982498006613e6001982b1800660ace001981de8006609fe001982a5800660e7e001984ba8006600360019829580066107e001980d9800660e8e0019817f800660d860019828a8006606320019834e800660afa001983c88006600ba00198011800660946001985c0800660a4a001981938006616fe001981df8006609ce0019841b8006606760019821e800660906001982668006610f20019819f8006606720019800c800fe05de003f84c4800fe0a3a003f84b1800fe12b6003f83fb800fe14b2003f83fe800fe1006003f8034800fe00ce003f801f8010e05e600438021801360666004d816c801360462004d8380801360c0e004d809c8013603d6004d81ac801360d8e004d823281682008700170021c006c0087052b0021c01740087001d0021c1ce4008700230021c1a740087057d0021c284c008706d70021c1454008704930021c27cc008705630021c159c008703bd0021c13fc0087054b0021c1cfc008709750021c1e440087083f0021c06cc008704a30021c2dfc008707470021c0bfc008706c30021c0c6400870b810021c1494008703270021c0064008702ef0021c2624008703390021c0efc008708370021c0cec0087043d0021c120c008704cd0021c1fdc008707fd0021c01a4008700670021c00fc008702f30021c1484008703df0021c0f8c0087095b0021c258c0087051d0021c139c008708510021c2e5c008708790021c0cfc008707190021c1a3c008705b30021c2dd4008707050021c08840087019d0021c1ddc008706070021c18dc008707530021c1dbc0087075f0021c08ac0087045f0021c044c0087048b0021c14d40087035b0021c0834008707890021c0754008705cd0021c17c40087024d0021c092c0bd5003f8295800fe106e003f836b800fe107e003f8249800fe0e72003f84f9800fe0ac6003f82b3800fe077a003f827f800fe0a96003f80d9800fe0e8e003f819d800fe087a003f8241800fe099a003f83fb800fe12b6003f8251800fe096a003f81df800fe09ce003f82b0800fe0ab2003f84bb800fe10f2003f819f800fe10a2003f8252800fe0ae2003f817b800fe0436003f8303800fe0462003f8308800fe0e32003f8347800fe0b66003f8242800fe0446003f8112800fe0e0a003f8243800fe0916003f83bb800fe03c6003f822c800fe0b4605cc8011c284c004700170011c124c004709f30011c158c004705670011c0ef4004704ff0011c152c0047073f0011c25d4004707910011c14f40047071f000c400760036001d829580076106e001d802e8007610a2001d834e800760632001d800b80076172e001d819d80076087a001d85098007610f2001d8249800760906001d83358007600ee001d83f18007611f2001d84c480076003a002384f98008e0ac6002386008008e0ace0023800c8008e077a0023829e8008e12ce0023827f8008e0aa600238011800fe0a96003f84ba800fe0056003f8016800fe0f2e0866800ec006c003b052b000ec0174003b0077000ec23e4003b0851000ec1a74003b0319000ec005c003b0b97000ec284c003b001d001fc14f4007f0541001fc008c007f003f0021c159c008703bd0021c13fc008703bf0021c152c008708230021c30040179) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x483000cc124c00330561000cc0cec0033043d000cc284c00330879000cc006400370745000dc1d0c003704eb000dc006c003b052b000ec1a54003b001d0011c008c004f054b0013c2cb4004f03b50013c13fc004f0a4f0013c139c004f0a6d0013c0ef4004f00250013c01c4004f00af0013c159c004f05630013c1574004f06d30013c201c004f0a090013c1554004f031b0013c03c4004f09390013c19c4004f09750013c0e6c004f0a670013c2f34004f0ac90013c29ac0d190023800e8008e002e0023800c8008e0036002382958008e0d2a002385098008e0632002383a18008e0f3a002384288008e0d3a002385cb8008e01ee002380118009e077a002782b38009e0ac6002784558009e11fa002783698009e100e0027829e8009e152e0027807382d7a0047001d0011c03dc004700170011c00640047001b0011c14ac004706950011c284c004707450011c13ac004703190011c1d0c0047079d0011c21440047069d0011c2e5c004704ff0011c0efc004704e70011c23fc00470a6d0011c06dc10ad001d800b800760032001d800d800760a56001d834a800761426001d83a28007609d6001d818c800760e86001d83ce8007610a2001d834e80076172e001d843c800760906001d819d800760a82001d81b4800761326001d84b38007606be001d81b0800760aa6001d8536800760ac6001d85ae80076036e001d84ba800760ace001d809580076032a001d853c8007614ee001d84168007611da) (ReplayFast.packedGroup 0 0xcc21440033069d000cc0c6400330017000cc2e5c0033))))
def a5 : List (Nat × Nat) := [(12,0x6940dc04f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5550000c25d4000303230000c21440003001b0000c1e7400030b670000c2024000308fd0000c221400030b6b0000c0094000306d50000c03f40003031b0000c0ea4000304ff0000c0efc000300710000c0074000308f90000c0404000309970000c21e4000300af0000c0cdc000304e70000c009c0003068f0000c2f4c000302e10000c0e94000301950000c2e9c000305470000c25c4000303970000c10f400030a8b0000c2544000306710000c24e4000308ab0000c14f4000306fb0000c1a740003057d0000c1434000309350000c0a84000302c30000c250c000302890000c07cc000305770000c176c0003041d0000c107c000304210000c2ea4000304430000c1ddc000307030000c14ec000301070000c007c0003000102c34009e066e0027839c8009e002e0027816e8009e05aa002785e680e92003b08ab000ec14f4003b06fb000ec1ccc003b0a13000ec21cc003b069d000ec15f4003b07bf000ec1e2c1741001b800c8006e0e72001b81918006e002e001b819d8006e087a001b85098006e10f2001b84288006e107e001b800d800760ac6001d84558007610e6001d8399800760df6001d829e8007600ee001d85fd8007611f2001d83df800760992001d800e8009e110a002784148009e0a3e0027827f8009e17d6002781df8009e1742002780378009e0166002780cb8009e0042002784f68288a003b0a13000ec006c003b0563000ec21cc003b0019000ec1ce4003b0733000ec01dc003b08f9000ec1efc003b0483000ec124c003b055d000ec1554003b0975000ec20fc003b0bfb000ec22ac003b053d000ec23f4003b0323000ec0cec003b043d000ec2144003b094b000ec1364003b086f000ec2074003b07f5000ec2674003b031b000ec096c003b03bf000ec1c9c003b04ff000ec04a4003b03bd03ea4006e107e001b800c8006e0e72001b800b8006e10a2001b82b38006e077a001b82a38006e09fe001b81df8006e0036001d8399800760fea001d803b823e20037083f000dc21e40037033f000dc005c00370567000dc151c003707b9000dc14ac003701b7000dc0cec0037043d000dc252c003703bd000dc0be400370019000dc1ce4003704eb000dc0c8c00370a13000dc214400370339000dc006c003b04b3000ec0784003b0519000ec21c4003b001d0013c009c005709550015c242400570a8b03044009e0a56002780118009e1426002782598009e06760027819c8009e03c20027829b8009e0a820027829e8009e0e720027843c8009e065a002781558009e0f5e0027847c8009e09920860800ec14ac003b0023000ec159c003b03bd000ec13fc003b03bf000ec139c003b0017000ec151c003b0019000ec2144003b0a43000ec04bc0039002385098008e09660023819d8008e0672002380f08008e0a6e002382a08008e00fe0023803d81c2a003b07df000ec25d4003b033b000ec0ce4003b01e1000ec12cc003b052b000ec1ce4003b04eb000ec284c003b0879000ec2c64003b0bb1000ec1a3c003b0921000ec0b54003b068d000ec2cdc003b008b03984006e107e001b843c8006e067e001b800b8006e0ace001b82a38006e0f72001b82958006e036e001b81de8006e09fe001b81df8006e09b2001b819d8006e087a001b84a58006e0032001b839c8006e0d3a001b82be8006e1426001b84288006e0672001b803b8006e103a001b84ce8006e11f2001b818d8006e04b6001b85218006e0ad2001b84858006e0a8a001b80948006e0036001d8538800760f16001d83c8800760066001d801b8007612ea001d835c800760aa60a40800dc006400370323000dc0cec0037043d000dc284c00370851000dc1c240037086f000dc128c14810019819180066002e0019843c80066067e00198509800660926001984f9800660d5200198406800660ac600198295800660f72001982a38159a002f0a13000bc0064002f001b000bc005c003b073f000ec2034003b0975000ec1f7c003b0729000ec01dc10b10017800d8005e0032001781968005e10a20017834e8005e06320017800b80076172e001d82be800760676001d821e800761426001d8241800760672001d839c8007609d6001d800e8008e09fe002381df8008e0782002382738008e11fe002380a68008e0296002380a48008e123e0023847c8008e15be0023833b8008e00ee002383388008e0df6002383c88008e0066002383608008e0f3a002383a18008e0ac6002384ba8008e0d72002385ed8008e01ee002380958008e0046002782958009e036e0027853c8009e17360027841a8009e0e4a002784af8009e0d1e0027816a81a3200470a130011c0c64004700190011c1a740047057d0011c0074004704ff0011c0efc004703c10011c2144004704e70011c23fc0047091f0011c1ce40047014d0011c23e4004700770011c1d0c0047079d0011c0ce40047033b0011c052c004701490011c2b7c004700330011c10f4004704830011c19dc004706c10011c2f6c0047012b0011c006c004706b90011c03dc004707910011c25d4004706fb0011c158c004706710011c2a2c004704eb0011c0cb4004700170011c2e5c004708790011c1f8c00470a790011c2e6c004708f104af400760e72001d8275800760036001d800c80076065a001d8428800760d3a001d818c80076002e001d85cb800760676001d821e800761426001d843c800760926001d824180076077a001d82b3800760ac6001d84558007610e6001d8399800760df6001d82ae800760e3e001d807b8007617d2001d842c80076100a001d82aa800761516001d803b800760ce2001d81df8007612ea001d83ce80076149e001d859e800760256001d8369800760a56001d83f1800761402001d831c800760c66001d85ce800761356001d81308007612be001d85f38007605c2001d85d5800760fde06ca800dc006400370017000dc1a740037057d000dc21440037054b000dc2cb4003703b5000dc13fc0037014b000dc0524003703bd000dc23a400370567000dc158c0df5) (ReplayFast.packedGroup 4 0x323000fc2144003f001b000fc1e74003f0b67000fc2024003f08fd000fc2dac003f012b000fc0ea4003f04ff000fc0efc003f0071000fc0074003f08f9000fc2a2c003f043d000fc19c4003f0879000fc1f8c003f04e7000fc24e4003f0be7000fc1a3c003f0723000fc03f4003f0101000fc265c003f02e1000fc0e94003f0547000fc25c4003f0397000fc0654003f0ba7000fc2544003f0567000fc1bec003f069d000fc15f4003f02ff000fc0a44003f0687000fc0b0c003f096f000fc0a5c003f0167000fc15ec003f0429057b4000600320001839c800060e66000182418000606760001821e8000614260001800d800060f3a000184048000610a20001800b800060752000184428000609fe000181df800060926000182ae800060aaa000184ba800060646000185b38000611fa000185b58000600e20001800e8000611f2000185458000612a2000183388000612720001827380006032a0001805780006004a000182a3800060ace0001837d8000610e600018275800060d3a000182be8000610f20001836a8000606360001807e800060202000181cb8000612e2000184cb80006066e00018013800060d1e000185d38000617a60001817080006074a000180008007e05fe001f81488007e0d0e001f81618007e12de001f814b8007e02ce001f82bd8007e08520af68000c005c000300190000c1ce4000307330000c0cec000304eb0000c120c00030a130000c21cc000304930000c15740003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x19000fc1ce4003f0a13000fc21cc003f0001000fc1b4c003f052b000fc1ccc003f033b000fc13ac003f0483000fc2214003f0493000fc1574003f0555000fc25d4003f) (ReplayFast.packedGroup 0 0xfc005c003f))))
def a6 : List (Nat × Nat) := [(0,0x6220d283380c2030), (11,0x34a04f), (12,0x6940c2021), (13,0x69413e061), (14,0x1c0cc441a509701fc05e00e), (15,0xc441a50680338152061), (17,0xd28394082031)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11829e8004608e6001181928004609fe001181df8004609ce0011847f80046002e001182a3800460e720011821e80046123a0011807e80046020200118287800460a8a0011855180046065a001181558004614160011847c8004617c6068e8002c006c000b079d0002c0004000b05630002c159c000b03bd0002c284c000b00030002c12cc000b033b0002c0ce4000b01e10002c14dc000b0a6f0002c0064000b03230002c2144000b0b670002c21e4000b05190002c20c4000b00af0002c1504000b07df0002c25d4000b052b0002c008c000b0b610002c2d3c0e15000384288000e0002000382b18000e0ace000381de8000e09fe000381df8000e09ce0003847f8000e002e000382a38000e06460003800d8000e0f3a000385b38000e00320003839c8000e0d3a000382be8000e14260003843c8000e003e0003847c8000e0e820003800180016000a0011829580046120e00118485800460022002784188009e171e002784258009e0946002784ba8009e025a0027829e8009e0f22002783c58210a002300010008c158c002303230008c21440023001b0008c1e7400230b670008c159c002303bd0008c13fc002303bf0008c139c002308ff0008c0064002307390008c005c002305470008c007c00230a130008c23e4002307410008c0014002309070008c000c0023052b0008c242c00230a770008c0404002305450008c03f4002305690008c0c6c0023093d0008c13ac002304830008c124c002305610008c21e4002300af0008c244400230ac90008c25d400230bd30008c2f340023068f0008c1a34002302d50008c0a34058900058001800160036000585098001600320005839c80016002e00058000800160ac6000582b3800160a8e0005800f8001611f2000583a08001610a2000581de8001609fe000581df8001609ce0005847f800160646000583ce8001616ce0005834e800160afa0005819d80016087a0005843c80016000a001182a08004612ce001181af8004617ca001182a980046158a001181b38004612ea001180ca800460f22001183c582dd2000b00030002c006c000b0a130002c0064000b07390002c005c000b00010002c158c000b05670002c151c000b001f0002c23e4000b07410002c24f4000b08510002c0ef4000b04ff0002c0efc000b04e70002c23fc000b03230002c1e74000b0b670002c13ac000b069d0002c15f4000b08790002c00140023090d0008c2f9c0023068f0008c0044004f00610013c2134004f012b0013c1cac004f0b530013c1e440f1500118000800460ac6001182b380046077a0011827f80046077e001182738004600320011839c80046002e001182a380046127a0011800d8004614260011800f8004611f2001183a0800460f3a001181918004610a2001185b38004609d60011800280046121a001185f3800460d1e001180018004617da00118600800461416001180ce80046032a084a8002c000c000b001b0002c284c000b00190002c1ce4000b00170002c0004000b05630002c159c000b05470002c007c000b08f90002c1d04000b093d0002c2144000b03bd0002c13fc000b03bf0002c139c000b08ff0002c0c8c000b079d0002c2d9c000b08790002c1e5c000b04970002c25d4000b08310002c04ac000b01950002c290c000b0be70002c1a3c000b07230002c2fb4174d0003800d8000e14260003800c8000e0e720003800b8000e0002000382b18000e0ace000382a38000e003e0003847c8000e0e820003849e8000e10a2000381de8000e09fe000381df8000e09ce0003847f8000e0646000383ce8000e16ce000382758000e06760003821e8000e10f2000382418000e066e000380db8000e0352000382958000e0d1e000383358000e17ca000385f38000e131e0003818d8000e04b6000384868000e0ad2000382a28000e0f2e0003824b8000e12ea000384188000e0aa6000380958000e01be000380638000e004a0003829e8000e000600058318800160fa20005808a800160a1200058002800460c86001180068004601b200118261800460176063c8001c154c0007053d0001c0484000701050001c0424000707030001c1424000700110001c190c000700030013c030c004f04c30013c033c0c5d000181918000610a20001800d800060f3a000185b38000600320001839c800061426000184558000610e600018399800060df600018404800060a7a000180008009e003e0027847c8009e116a002783df8009e17d6002785f08009e077e002782738009e173e0027847f8009e0a56002780db82d8a003f033b000fc10f4003f0a8b04c140006090600018249800060aba000182aa8000612ea00018509800060036000183ce800061012000183998000610e60001847e800060646000184288000616ce0001800c800060e720001800b8000606760001821e8000610f2000184428000607520001827f8000616d6000181df8000602560001803880006003a0001847c80006151600018338800060002001f83698007e0a56001f83f18007e003e0027818d8009e108e002783db8009e0c66002781cb8009e04c2002781c88009e020a002780848009e0e0600278088822a2003f0a13000fc006c003f079d000fc2024003f0851000fc005c003f03a9000fc2214003f04ff000fc0efc003f0483000fc124c003f055d000fc1554003f0975000fc0c8c003f0b67000fc0064003f08fd000fc2dac003f0071000fc0074003f08f9000fc2a2c003f0739000fc0cec003f0733000fc10f4003f0671000fc21e4003f0873000fc0004003f06d3000fc14ac003f07e3000fc24e4003f04e7000fc0654003f012b000fc05bc003f0547000fc1bec003f04eb000fc1a74003f057d000fc0ce4003f0be7000fc1a3c003f0723000fc2e9c003f00fd000fc0404003f0397000fc25c4003f0997000fc0b84003f03a5000fc007c004f050d0013c24d4004f00490013c012c004f02a10013c0b0c004f02890013c15dc004f041d0013c2ea4004f06570013c041c0e05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10002c158c000b05670002c0ef4000b0a130002c000c000b04b30002c0cec000b03390002c0784000b05370002c29bc000b00190002c0c8c000b08510002c2d9c000b08790002c1464000b08310002c0654000b012b0002c11bc000b04710002c0c94000b04ff0002c0efc000b04e70002c005c000b05470002c1ce4000b04eb0002c290c000b00050008c0044004f03050013c2424004f02bd0013c0cb4004f02dd0013c282c0d1d00118002800460036001183ce800460002001182b1800460ace001181de800461426001180018004609660011819d800460672001180f0800460a6e00118537800460032001181918004610a2001185b38004610f20011828c800461062001180ca800460a82) (ReplayFast.packedGroup 2 0x6002e000185098000610a20001819d8000600320001839c8000609d6000180008000e0ac6000382b38000e077a000382a38000e09fe000381df8000e09ce0003847f8000e0006000582388001608de0005800280046066e001180d4800460d1e001184918004610a60011812980af2000b001b0002c1e74000b))))
def a7 : List (Nat × Nat) := [(0,0x34a061), (15,0x1a5078839019e0af)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5104434013610a2004d80168013611fe004d827380136077e004d827f80136077a004d80228013612e6004d839c801360676004d821e801360906004d8001801360cd6004d8295801360032004d802180136004e004d83f58013611f2004d85098013610e6004d83df801361156004d829e80136007e004d839380136015a004d85b3801360926004d82ae801360aaa004d84ba80136066e004d843c801360e32004d84d1801360372004d858e801360776004d84598013616a208868022c0cec008b07390022c000c008b04830022c0bfc008b09350022c07f4008b043d0022c19ac008b00190022c010c008b08510022c009c008b07eb0022c23e4008b0a130022c21cc008b07bf0022c22ac008b053d0022c00fc008b07270022c02b4008b002d0022c23fc008b0b670022c1b74008b025d0022c24f4008b03210022c29bc008b0be90022c0ce4008b07e70022c235c008b09a30022c0944008b024f0022c2c74008b05390022c15e4008b005f0598400fe10a2003f8016800fe11fe003f8273800fe077e003f827f800fe077a003f8509800fe0032003f8439800fe0086003f839c800fe004e003f83f5800fe11f2003f83df800fe16ce003f836e800fe04ba003f819d800fe0006003f849e800fe0fda003f8190800fe1156003f8537800fe05f2003f8241800fe0926003f82ae800fe0aaa003f84ba800fe0a7a003f819b800fe09d6003f843c800fe067e003f819e800fe087a003f819c800fe007e0045829580116093a00458024801160e32004584d1801160372004581dd801160d3e004580258011615420045803780116015a0045858e80116061600458459801160712004583e580116009a0045828680116126a004580228016616a2005980fe80166161e005984d58016600b60059846b8016604a205388026c13ac009b033b0026c0a3c009b04990026c1f24009b02c50026c09cc009b094903f44012e127a004b82758012e0676004b821e8012e131e004b84ae81fa20093025d0024c24f400930a9b04a2400b60086002d839c800b610a2002d800c800b6004e002d83f5800b611f2002d85b3800b60dba002d8509800b610e6002d847e800b60006002d8275800b60dce002d80c7800b60e1a002d81df800b6077a002d8273800b6173e002d8411800b6005a052a8021c0064008707390021c000c008700010021c005c008708510021c1e740087086b0021c01dc008708f90021c010c00930b2d0024c1fd40741004384358010e06760043821e8010e066e0043839c8010e0032004383ce8010e1446004382958010e0362004380d58010e00060043803b8010e1426004384398010e002e004384288010e00fa0043818d8010e04ba08288013c284c004f00190013c21cc004f07390013c000c004f00170013c0cec004f043d0013c21e4004f08510013c120c004f00270021c14ac0087066b0021c1f8c00870a8b0021c22d40087002b0021c00fc0087032d0021c24f4104d003f818d800fe0e72003f843c800fe0676003f821e800fe0906003f8001800fe0cd6003f83f1800fe1516003f847c800fe1426003f800c800fe1156003f8537800fe10e6003f819b800fe09d6003f8428800fe057e003f84af800fe12ba003f8412800fe0fd2003f8607800fe077a003f8145800fe1716050c8013c284c004f00190013c22ac004f0a6f0013c120c004f04930013c1574004f05550013c25d4004f08730013c1ce4004f00030013c2fa4004f03370013c13ac004f00170013c0cec004f043d0013c2144004f06d30013c009c007f03bd001fc2594007f093d001fc007c007f08f9001fc22d4007f002b001fc0c6c007f002d001fc139c007f03bf001fc22dc007f0b3b001fc1b34007f0025001fc2a84007f098f001fc25740fd1002d818d800b6127a002d847f800b60356002d8347800b615360a668015c284c005708730015c22d4005708f90015c00040057054b0015c2fac116d002785098009e0032002784558009e14de002782418009e0926002782ae8009e0aaa002784ba8009e11fa0027839c8009e00060027819b8009e09d60027827f8009e16d6002781df8009e004a002780388009e1532002785408282200330739000cc000c00330337000cc13ac00330001000cc005c0033033b000cc10f400330a13000cc214400330483000cc158c00330567000cc0ef400330547000cc13fc0033093d000cc007c003303bf000cc152c00330961000cc23e4003304e7000cc1fb4003304dd000cc09740033079d000cc1d04003308ff000cc2ff40033052b000cc299c003301ab000cc06c4003300d1000cc242c0033068f000cc1a3400330bf5000cc15a40033001b000cc1c3400330bdb000cc0064004f00250013c0044004f05450013c09cc004f0aad0013c1d9c0b89001b82518006e0a7a0bde8002c2144000b05630002c159c000b03bd0002c13fc000b03bf0002c139c000b08ff0002c1ce4000b00170002c151c000b001f0002c284c000b08f90002c120c000b00010002c152c000b033b0002c10f4000b093d0002c2584000b07410002c1e74000b069d0002c15f4000b08790002c0ce4000b00190002c0044000b00250002c001400370831000dc1e2c0037003301c0400660e720019800b800660ac6001982b3800660a8e0019800f8006614260019847c8006609060019800080066077a0019827f800660a960019819d80066087a0019849e8006612c2001983a0800660f3a001981df8006609d60019843c8006612ce001981af80066122e0019803882d72002300fb04874001610f2000580128001600de0005841880016165603808001c0cdc000704eb0001c0004000700170001c0cec0007043d0001c284c000708510001c120c000703390001c1ccc000704b30001c11c40007046f0001c0784000705630001c1bfc000705670001c0ef4000705470001c13fc0007025d0001c0efc000707d30001c0af4000709130001c139c000702ab0001c1a3c000708ff0001c1824000701a50001c23140d19) (ReplayFast.packedGroup 3 0x785378001e17d20007819b8001e09d60007819e8001e087a000783358001e03fa000781628001e064e000780228001e12e6000780268001e1232000784b88001e000e000d802c800361622000d8427800360cbe000d84438003600da000d801e800360076000d8049800360d5e000d8261800360856000d817580036001a0580802cc214400b3002d002cc23fc00b304e7002cc0efc00b304ff002cc0ef400b30045002cc25cc00b30739002cc0cec00b3043d002cc120c00b30003002cc19ac00b3052b002cc006400b30043002cc009c00b307eb002cc23e400b30a13002cc21cc00b307bf002cc22ac00b3053d002cc00fc00b30727002cc124c00b3055d002cc155400b30975002cc021c00b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7839c8001e0006000782418001e05fe0007849a8001e0032000780218001e10a2000780138001e0fd60007847c8001e1426000784398001e0f7e000784558001e0a7a0007801f8001e0e4e000780568001e00a60007843c8001e005a0007847f8001e1066000782738001e077e0007827f8001e077a000785b38001e0dba0007812e8001e127a) (ReplayFast.packedGroup 0 0x1e0676))))
def a8 : List (Nat × Nat) := [(1,0xd283c41ca081), (2,0xc461a507202c415005e0268124060020), (3,0x1a50588204052020), (8,0xd2844009a049018008002200e), (12,0x3118694102020), (13,0x1a5050815405e01f), (19,0x1a5040817804001f), (21,0x188834a0e0057017804001f), (22,0xd282040fe020), (31,0xd282040a2020), (33,0xd2820404001e), (36,0x1a70c4410007e83c41c80e106782100e0051), (37,0xd381a508003c41c80d006782c00a2011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ff0008c158c002303bf0008c1bec002307bf0008c0074002308210008c01bc002300b300104001e0e72000783ce8001e00ee0007847c8001e10d60007819d8001e0022081c8002c1ce4000b00010002c005c000b033b0002c001c000b0005000cc0b6c003303a1000cc007c0033081d000cc00ac0f390007839c8001e002e000785098001e10a20007818d8001e000e001983ce8006610d60019803b8006611f200198008800661052035c8008c1ce4002300010008c21440023025d0008c152c00230b2d0008c13fc002307f50008c0ef40023056702b14001e06360007839c8001e000e0011800f8004604ba002a8003c0be4000f07390003c0004000f00170003c0cec000f043d0003c284c000f08790003c2144000f04830003c151c000f035d0003c0e84000f08850003c0e7c000f09c10003c20a4000f06dd0003c159c000f08310003c2a2c000f06710003c158c000f00250003c1bcc000f080702954001600060005839c80016002e000585098001610a20005800c800160f3a000580028001e065a0007849e8001e1272000782a38001e110a000781cf8001e0752000784e08001e11f2000782b38001e09fe000785a58001e0ac60007800e80efa000b07390002c0064000b079d0002c000c000b04eb0002c0cec000b043d0002c284c000b08790002c2144000b04930002c120c000b0be70002c2514000b03050002c19c4000b08f90002c1d04000b00070002c0b14000b01f10002c24d4000b03010002c07dc000b00270002c00ac000b09190002c00b4000b05330002c006c000b04fb0002c0014002308730008c1574002306bb0008c155400230b8b0008c25d4002303bd0008c159c002309710008c25cc002300490008c004400770ae3001dc02b400770b4d044440016060a00058428800160ac6000582b3800160ad2000582a280016077a0005800680012005700010015c21440057054b0015c2d9c005704ff0015c00ac007703bd001dc159c0ac5002d819d800b6087a002d8241800b609ba069a8013c005c004f0a130013c2144004f05470013c0d74004f08850013c0dfc004f05670013c158c17150019800080066002e0019819d80066087a0019824180066103a001981d080066098a0019826d81a6a000f07390003c0a54000f09330003c0cec000f029d0003c22ec000f04eb0003c10f4000f09450003c07e4000f04830003c19c4000f08f90003c0c14000f0be70003c000c000f00010003c005c000f0a130003c25fc000f0007000cc0064004f05630013c29dc004f05670013c15a4004f03bd0013c151c004f04ff0013c009c005b054b0016c13740d350027800b8009e0ace002782a38009e077a0027817c8009e0e720027819d8009e087a002785098009e10f2002782cb8009e0036002784188009e09ba0027854e8009e004a002780088151200330003000cc284c00330851000cc21cc003306fb000cc2da413750007839c8001e052a0007814e8001e09d60007819d8001e087a000784a28001e03f2000781958001e0906000783388001e11f2000781828001e17ce000785f48001e1426000784288001e06420007836e8001e16ce0007834d8001e0036000780068001e077a000782b38001e0ac6000784398001e009200068006c13fc001b070d0006c0efc001b08ff02734001e1426000784bf8001e11f2000784288001e000e000d8373800360e1a000d81df80036077a000d8411800360ace05628003c14ac000f00030003c21e4000f033d0003c2144000f08ff0003c0e14000f039d0003c14c4000f05790003c1f6c000f00570003c01ac000f006f0003c02b4000f087f0003c1934000f0b190003c0264000f008104434000e0e72000382758000e06760003821e8000e14260003843c8000e10a2000382498000e09060003819b8000e0006000785f48001e0032000784558001e10e6000782ae8001e0a7a000782aa8001e12ea000780218001e004e000781908001e0dba000785b38001e0fd60007849e8001e04ba0007847c8001e0f7e000780168001e11fe000782738001e077e0007827f8001e077a0007801f8001e0e4e000784198001e01ba000780358001e000e000d8286800360d76000d825a80036102a000d829580036001a003b80f4800ee058a003b8195800ee0076004583f3801160d360045814a801161176004584b9801160a6200458499801160af20045841580116153a00458216801161262004585a48011612e200458326801160ece004582038011607fa0045840f8011601460045804f801160b8a004583d88011613860045813b8160a00770337001dc1ce4007704eb001dc010c00770851001dc009c00770b67001dc1b740077025d001dc000c0077093d001dc0cec00770019001dc001c0077050d001dc1fac007708f9001dc21e40077002d001dc23fc00770a13001dc21cc0077003f001dc20cc007704b5001dc20540077052b001dc0034007701e9001dc0b140077032b001dc0794007706bb001dc1efc00770321001dc22ac00770a6f001dc14f40077043d001dc1c64007709a3001dc0284007701b9001dc240c007703bb001dc130c00770539001dc1724007705dd001dc0b9c007705f7001dc09cc09e1000d84288003616ce000d836e8003604ba000d800180036127a000d85f480036066e000d8275800360676000d821e800360582000d815f80036128a000d8431800361346000d80dc822e2000f00190003c21e4000f08510003c00b4000f08ff0003c010c000f07390003c009c000f07eb0003c284c000f08730003c00fc000f08330003c139c000f03bf0003c13fc000f03bd0003c159c000f08f90003c2d9c000f06dd0003c0974000f00030003c24f4000f03210003c2fa4000f03370003c13ac000f033b0003c10f4000f04830003c0bfc000f09350003c001c001b098f0006c0b04001b02bf0006c2514001b02990006c24fc001b08630006c268c001b04770006c22e4001b05f70006c1874001b01b90006c1d64001b089f0006c1d840b85) (ReplayFast.packedGroup 3 0x19830e800660eb207608008c001c002302f90008c0014002307390008c0004002300170008c0cec0023043d0008c284c002308510008c120c002305470008c0d74002303a10008c22140023039f0008c0ea4002309c10008c0e9c002305670008c13fc00230bdb0008c158c002303bf0008c01c4002300af0008c0074002308f90008c2a2c002306710008c0044003304cb000cc0b94131900118241800460926001182ae800460aaa001184ba80046000600118295800460da60b728003c000c000f07390003c0004000f00170003c284c000f08510003c1a74000f079d0003c21ac000f00770003c23e4000f00070008c151c0023035d0008c0e84002308850008c2654002305670008c2ffc0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d8002800760006001d842880076001a001d84d180076077a001d85b9800760096001d80568201a0037046d000dc11dc003705f7000dc18740037075903b04006604ba0019826e80066127a001982758006606760019821e8006609060019833580066181e001982658006605ca0019856c80066057e001982368006608ee001982e1800660bee) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d82aa8007612ea001d839c800760022001d800f8007611f2001d83df8007611fa001d8003800760056001d800c800760a56001d812e8007605f2001d8509800760e82) (ReplayFast.packedGroup 0 0x760906001d8249800760aba))))))
def a9 : List (Nat × Nat) := [(1,0x694102020), (2,0xd283f41c8020), (3,0xd2839004001e), (6,0x6b107f017c0a801f), (8,0xd2839019c020), (12,0x34a0f1072038419e0c1), (13,0x7703a41ce0de06e834019e0cc), (14,0x31106942000e4058017c040011), (21,0x1a507002b804001f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x380f08000e1426000382388000e0e72000382758000e00020003837f8000e002e000383998000e0ac6000382b38000e0a8e0003812e8000e1226000383498000e0fbe000384ba8000e0006000785d88001e015e000780598001a00130a130004c12cc0013033b0004c0ce4001301e10004c14dc001305410004c14f4001300010004c1bfc001304c70004c13240013079d0004c032c11f10007800b8001e000a000783998001e0ac6000782b38001e0a8e000781de8001e0966000780008001e06760007819c8001e03c20007837f8001e0a32000780018001e0e720007821e8001e0906000785ed8001e0f3a000780658001e12c20007847c8001e065a08608002c000c000b07390002c284c000b08510002c001c000b02f90002c0044000b001f0002c23e4000b002b0002c1d04000b00190002c14ac000b090b0002c0014001309930004c0d7c00130a770004c158c0013000d0004c0ef40acd00058509800160e720005800880016003e0005847c80016000e00058015800160032000582958001612160005826e8001605f2000583a080016127a00058001800160012000582b1800160ace000581de80016003a0005800a8001617b60005805780016000a002184228008612ea0b328002c0024000b05630002c159c000b03bd0002c001c000b02f90002c284c000b07390002c0044000b001f0002c23e4000b07410002c0054000b0bdb0002c02bc000b00050010c13fc004303bf0010c139c0043068f0010c00ac004300190010c14ac0043090b0010c000c004308790010c24440043097505e940056002a00218002800860ac6002182b380086077a0021827f80086077e00218273800860d1e002184288008611fe00218509800860e720021800880086003e0021847c80086000e00218015800860032002182958008612160021834e800860afa0021819d80086067200218251800860d820021829e80086006e002183c582f72003b0015000ec0014003b0563000ec159c003b03bd000ec13fc003b03bf000ec139c003b068f000ec284c003b0739000ec0044003b001f000ec23e4003b0007000ec00ac003b0019000ec14ac003b090b000ec0be4003b0741000ec000c003b0025000ec02b4003b0bdb000ec2c5c003b00a1036040056000a001582b1800560ace001581de8005609fe001581df8005609ce001583478005610a20015847f8005614260015839c8005600220015800f8005611f2001580038005600560015800c800560a56001584858005605f2001583a08005600060015834e800560afa0015843c8005606760015819c800560066001583c58005617ba00158595800560a7a0015825182d2a001307390004c0044001300070004c007c0013002b0004c00640013025d0004c0cec0013093d0004c1fb4001302f90004c284c001308f90004c1d04001300050004c000c001304eb0004c10f4001308510004c124c001304830004c22ac0013055d0004c1efc0013053d0004c1554001309750004c0084001303bd0004c009c001309a30004c2dcc001300ad0004c1c9c001300150004c1aec0013001d0004c2a94001305330004c25c4001307990004c00240c7d001d800380076004e001d8241800760926001d82ae800760aaa001d84ba800760006001d839c800760022001d800f8007611f2001d83df800760056001d800c8007610a2001d8002800761346001d85b9800760166001d817c800761426001d83a080076002a001d835d800761712001d81df800760dce001d828680076096a001d8455800760a7a001d8056800760e4e001d801080076077a001d812e800760676001d849e800760fda001d845d800760fd2001d8298800760522001d854f818fa002b0739000ac0044002b001f000ac23e4002b07bf000ac22ac002b053d000ac120c002b0493000ac1574002b0555000ac25d4002b0003000ac001c002b002b000ac0064002b0851000ac0014002b0027000ac268c002b0b73000ac02b4002b0727000ac05cc002b0021000ac0ef4002b06fb000ac14ac002b025d000ac0cec002b093d000ac1fb4002b02f9000ac284c002b0741000ac2fa4002b043d000ac1a74002b0339000ac2c8c002b07c7000ac0efc002b06e7000ac2a84002b001d000ac0b7c002b08b9000ac023c002b002d000ac25cc002b07e9000ac005400770aad001dc18fc00770b2f001dc0144007703fd001dc10140cad002d839c800b60022002d8003800b6003e002d8015800b60032002d8295800b610a2002d85f4800b605f2002d8509800b611f2002d83a0800b60f7e002d8001800b60906002d8249800b60aba002d82aa800b612ea002d819c800b61646002d8455800b60a7a002d8002800b6004e002d84d1800b616e6002d8056800b60e4e002d849e800b60df6002d834e800b60f8e002d81df800b60dce002d8550800b6003a002d816f800b61172002d8047800b6016a002d8058800b60042002d81de800b604ba002d826e800b609d6002d819d800b6087a002d8552800b60a66002d84b8800b61556002d8004800b6027e002d8427800b616ee002d832f800b60f96002d8206800b6081e002d8036800b601360b008013c120c004f04930013c1574004f05550013c25d4004f07390013c0044004f001f0013c23e4004f07bf0013c1bec004f00070013c00ac004f00190013c0be4004f0a130013c1d04004f00050013c2fa4004f00030013c2144004f069d0013c0ce4004f0b690013c1aec004f0b230013c1f1c004f07f30013c0efc004f0b730013c02bc16750021839c8008600220021800f8008611f2002183df800860df60021847e80086000e002180158008600320021817c800861426002183a08008600060021842880086001a002185c58008616d206ba800ec1ce4003b0011000ec007c003b08f9000ec1efc003b06fb000ec001c003b002b000ec0064003b025d000ec0be4003b0a13000ec1d04003b0003000ec2144003b001d0010c22d400430b690010c012c004306bb0010c2e2c0779) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x780008001e0926000784f98001e0ac6000782b38001e077a0007827f8001e0a96000783528001e0196000783ef8001e10a2000781df8001e0f220007834e8001e11f2000783e38001e09ce0007847f8001e0dae000780da8001e1036000783618001e0f360007817d8001e06760007821e8001e002e000782a38001e09ba000783598001e12c6000782418001e0ac2000782ac8001e12ee000783588001e10720007807f8001e0206000782b48001e0e2205448002c2144000b04930002c000c000b09f30002c158c000b05670002c0ef4000b04ff0002c0efc000b04e70002c23fc000b00010002c152c000b00170002c151c000b08790002c0cfc000b0a130002c12b4000b07b90002c1ad4000b07df0002c1e44000b00190002c223c000b07070002c302c11f1000380008000e002e0003819d8000e06720003839c8000e09d6000380028000e0e66000382598000e08e2000382378000e03c2000382b18000e0dfe000382b38000e0a8e0003812e8000e0006000781828001e00460007815e8001e05ca052a8001c1ce4000700050001c12cc000700010001c0cec000703390001c0784000706ff0001c005c000707330001c158c000705670001c151c0007025d0001c137400070a130001c14dc000705410001c21e40007033f0001c10f4000704830001c000c000f07b90003c0b94000f0ad90003c2af4000f091d0003c143c000f00fb02a24000e000a000380048000e09660003819d8000e0672) (ReplayFast.packedGroup 0 0x780018001e1426000780028001e0a56000783538001e12ea))))
def a10 : List (Nat × Nat) := [(1,0x34a020), (2,0x34a0c1), (3,0xd283c01a0011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11800180046000a00118295800460d4a0011819d80046087a0011800b800460926001184f9800460ac6001182b3800460a8e0011817d800461196001183538004612ea00118241800460ac20011800080046077a0011827f800460a9600118065800460fbe0011842880046077e001183c8800460d3a0011847c800460f8e001182738004611fe0011836b80046036a0011840d800460ab60011825a800460d86001183cd8004609ba001183598004612c600118195800460c520011823e800460e2200118499800460b5a001182a28004608f600118199800460982001183568004600220019809c8054a00130a130004c001c0013035f0004c1504001300030004c00140013052b0004c1a9c001309750004c0004001304930004c27cc001305630004c159c001303bd0004c13fc0013054b0004c1a94001300cb0004c1f7c001308510004c0efc001307910004c1a74001308f90004c1f1c001304e70004c23fc001306d70004c06d40013081b0004c1b0c001304830004c15840013055b0004c14bc0013079b0004c0bec0013033b0004c10f4001300170004c151c001304dd0004c1acc001309630004c1564001309770004c21e40013033f0004c006400130009000ec2104003b015b000ec0634003b0157000ec067c003b0b13000ec0c2c003b03e1000ec1294003b0571000ec0fac003b001d000fc0d9c003f06ad000fc0a14003f008b000fc174c003f0355000fc1174003f020902ea400760006001d850980076000a001d8295800760d4e001d84ba800760002001d82498007613e6001d82b1800760ace001d81de8007609fe001d82a5800760d4a001d8065800760fbe001d842880076077e001d83c8800760d3a001d847c800760f8e001d82738007611fe001d836b80076036a001d840d800760d86001d83cd8007605f6001d819d80076087a001d800b800760a8e001d826e800760d66001d84b18007610f2001d819f800760afa001d819980076028a001d8505800760d7a001d838c800760b6a001d8326800760eee001d813d8007600ae001d82e6800760f1a001d81058168a001300030004c284c001300050004c14ac001306a70004c25d4001300010004c124c001309f30004c158c001305670004c0ef4001304ff0004c152c001306a50004c032c001307df0004c2144001303bf0004c1e440013069d0004c23e4001307c70004c139c001308ff0004c1b5c001301b50004c206c001306c30004c001c001300190004c0d7c001305410004c120c001305610004c156c0013079b0004c005c001305470004c1374001302fb0004c1564001309770004c0cec00130009000ec22ec003b07cd000ec15a4003b070f000ec036c003b0521000ec15c4003b03e1000ec0054003b0b13000ec062c003b0199000ec0074003f0333000fc282c003f06bd000fc16d4003f0777000fc09ec003f076902e9400760002001d8249800760006001d84f9800760ac6001d82b380076077a001d827f800760a96001d80028007610a2001d800b800760a8e001d826e800761426001d8295800760d4e001d84ba800760906001d82b0800760d4a001d8065800760fbe001d81df800760f22001d834e8007611f2001d83e38007609ce001d847f800760dae001d80da800761036001d82ad8007605f6001d8387800760a42001d8003800760676001d821e800761196001d8359800760afa001d81b3800760d5a001d8142800760262001d82e9800760aee001d81368007608f6001d83b5800760bf2001d80e2819f200330a13000cc150400330003000cc00140033052b000cc1a94003302fb000cc0cec0033043d000cc005c00330493000cc27cc00330563000cc159c00330547000cc0004003303bd000cc13fc0033054b000cc1374003306b3000cc258c00330879000cc0cfc00330483000cc0c3c003300a1000cc026400330367000cc145c00330285000cc08a40cf5001580018005607c20015850980056000a00158295800560d4e001584ba800560002001582498005613e6001582b1800560ace001581de8005609fe001582a5800560d4a00158065800560fbe0015842880056077e001583c8800560d3a0015847c800560f8e001582738005611fe0015836b80056036a0015840d800560d86001583cd80056002e001582a38005610f2001580a98005602ea001580ad8005616260015805080056013200158356800560f7a001580b38204a00130a130004c001c0013035f0004c000c001300050004c14ac001306a50004c0cec0013043d0004c005c001304930004c27cc001305630004c159c001305470004c0bec001308cb0004c1a9c001309750004c0004001303bd0004c13fc0013054b0004c032c001307df0004c2144001303bf0004c1e440013069d0004c23e4001307c70004c139c001308ff0004c1b5c001301b50004c206c001306c30004c1e6c001304dd0004c1acc001309630004c1c44001305330004c1514001300c50004c0024002b0153000ac0044002b04c1000ac180c002b0601000ac1c5c0ec9001184288004600060011850980046000a00118295800460d4e001184ba800460fbe001182498004613e6001182b1800460ace001181de8004609fe001181df800460f220011834e800460002001182a5800460d4a001180658004611f2001183e38004609ce0011847f80046002e001182a3800460afa0011818a800460902001183aa800460af6001183bb8004602fe0011802b81632001300030004c284c001300050004c14ac001306a70004c25d4001307df0004c1a94001302fb0004c0cec0013043d0004c005c001304930004c27cc001305630004c159c001305470004c0004001303bd0004c13fc0013054b0004c1374001306b30004c258c001307110004c14cc001300070004c232c001300cb0004c2144001303bf0004c1e440013069d0004c23e4001307c70004c139c001308ff0004c1b5c001301b50004c206c001306c30004c1bdc001301450004c1204001303670004c0a140c01) (ReplayFast.packedGroup 3 0x1581938005608ea001580f68005603de0015849980056090200158260800560032001582da800560d1e0015813d800560526001580a2800560ba6001580a980056002a001d80c680076033e001d8252800760ae2001d85058007605ee001d828980076159e001d83a88007603a20598800cc000400330493000cc000c003309f3000cc158c00330567000cc0ef4003304ff000cc152c00330017000cc151c00330005000cc14ac003306b3000cc284c003306a5000cc0cec0033043d000cc0bec003308cb000cc1a9c00330975000cc1f7c00330011000cc002400330475000cc24cc00330481000cc1304003304dd000cc0a14003302d7000cc174c0033024702f7400461426001180038004606be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9817d800261196000983538002612ea0009800080026077a0009827f800260a9600098065800260fbe0009842880026077e000983c8800260d3a0009847c800260f8e000982738002611fe0009836b80026036a0009840d800260d8600098241800260ac2000982ad800260f36000983598002609ba000982ac8002612ee00098008800260012) (ReplayFast.packedGroup 1 0x9850980026000e000981af800260a820009800180026000a00098295800260d4a0009819d80026087a0009800b800260926000984f9800260ac6000982b3800260a8e))))
def a11 : List (Nat × Nat) := [(4,0xd284041e00d0)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8fb000ec0294003b02e9000ec08cc003b0235050e40056000e001580018005606060015849580056066a001580cf8005602c2001581808005604be0015800a8007609fa001d83c28007606ea001d84b4800760ac6001d82b380076077a001d85a980076120a001d81028007615d6001d857680076145a001d84458007608aa001d83d081782002b0005000ac0cd4002b015b000ac0054003b001f000ec0c1c003b0021000ec0e3c003b01b3000e4008600020021800180086003e00218248800860a7e0021811980086040a002180ed82762003f0003000fc0014003f04d9000fc097c003f0529000fc2ac4003f02b3046540076000e001d80cf8007602c2001d82b280076113a001d81c78007613e6001d82b38007616a603bc800ac0014002b030d000ac005c002b0511000a4005e00060017826c8005e04be001781028005e03b6001785588005e0c1a0017822a8005e087e001782208005e0c2a0017830f8005e0eba0770800ac0004002b0003000ac0014002b04d9000ac097c002b053f000ac2e14002b033d000ac0bec002b0a63000ac232c002b09f3000ac0acc002b04ef055840046000e001180028004606060011849580046066a001180ac800461616001180cf8004602ae001180b08004605de001184c98004606be001184ca80046069e001182b1800460ace001181de8004600220015800a8005e06c2001784388005e0366001785a98005e15f20017857d8005e17a2001785608005e0302001782128005e06aa0017856f8005e134e001780a18005e0a560017804c81932002b0003000ac0004002b0005000ac0d3c002b04d9000ac264c002b0563000ac0d7c002b0541000ac0974002b04e3000ac232c002b02af000ac0acc002b0019000ac2344002b052b000ac14fc002b0099000ac13bc002b064d000ac1a6c002b0acd039e40046000600118002800460002001181a78004609b2001181af800461326001182a080046033e001180ad8004602ea0011828b8004600220015800a8005e04ba001782718005e1196001781578005e05660017800c8005e11a20017800b800760a7e001d858c80076067a001d804081ba200330005000cc000c003301b5000cc06b40033052b000cc274c003308c501b24005e0006001780008005e000a001781a78005e0a82001782718005e04ba001784658005e055e001784c98005e0ac6001782b38005e077a0017827f8005e077e001782738005e09b2001781af8005e11a20017829f8005e067a0017856b8005e09de001783748005e0ab2001783d68005e0d36001783e08005e12ee001781b28005e0d1e001782a28005e02720ac6800ac0014002b0007000ac264c002b0563000ac159c002b03bd000ac0d7c002b0335000ac067c002b0161000ac0d84002b0871000ac06cc002b0b53000ac2bec002b0637000ac0bec002b0ac1000ac1004002b09f9000ac1524002b01d9000ac075c0c290011800280046000e001184c9800460ac6001182b380046077a001181af800460a82001180cf8004602c20011818f80046002a001181b08004603660011800882d4a002b04e3000440046063e001182b1800460ace001181de8004609b20011819a8004605f6001180048004610e2001185608004615f20011857d8004613f200118205800460476001183818004602da05428004c000c001300050004c13640013025d0004c232c001302af02e14001e000a0007856a8000a000b000102a74000e0aa20001819d8000609260001850980006002e000180008000e0006000584f9800160ac6000582b380016077a000582a38001609fe000582a580016000a000782958001e0d66000783538001e12ea000783ef8001e000e0009849e81fb2000f08510003c000c000f0a130003c0014000f052b0003c1a9c000f09750003c1f7c000f04930003c27cc000f05630003c159c000f03bd0003c13fc000f03bf0003c1e44000f069d0003c0004000f054b0003c1a94000f00cb0003c23e4000f07c70003c1e6c000f02fb0003c0cec000f043d0003c005c000f05470003c1374000f06b30003c258c000f04830003c1584000f05590003c25dc000f06b10003c139c000f08ff0003c21e4000f033f0003c1b5c000f01b50003c206c000f055b0003c1b0c000f04b50003c001c0013031b0004c0954001308410004c2834001308390004c15a40013015f0004c055c001305410004c051c001300090008c14ec002304c30008c10dc002303cf0008c0f4c002306750008c177c0023064d0008c0c7c002303ed0008c0c3c002300990008c15cc002305c10008c089c0a2d00098000800260926000980018002613e6000982b1800260ace000981de8002609fe000982a58002610a20009850980026000a00098295800260d4e000984ba800260fbe000981df800260f220009834e800260d4a000980658002611f2000983e38002609ce0009847f800260dae000980da800261036000983618002605f6000983cd80026002e000982a38002609ba00098003800260636000984208002602b20009812c800260a8a00098241800260ac2000982ac8002612ee0009835880026107200098506800260afa0009843c800260676000981e3800261766000985858002600aa06e88003c000c000f0a130003c0014000f052b0003c1a9c000f09750003c120c000f04930003c1584000f00010003c27cc000f05630003c159c000f03bd0003c13fc000f054b0003c1a94000f00cb0003c1f7c000f08510003c0efc000f07910003c1a74000f08f90003c1f1c000f04e70003c23fc000f06d70003c06d4000f081b0003c156c000f04b50003c1b0c000f079b0003c1564000f09770003c1ac4000f00170003c151c000f04dd0003c0bec000f033b0003c10f4000f00070004c1504001300090008c1eb40023069b0008c1f04002308170008c170c002305cf0008c0d940023068f0008c1514002307cd0008c1b8c002305690008c1be40023031f0008c0c74002301390008c28340023015f0008c05740e6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xae1029f400460002001180018004602b20011858580046078e0011826180046079e00118175800460a460011827c8004605de001181818004612560011829d8004600220015800a80076142a001d81358007615ca001d83c28007606e2001d82778007609ee001d826e800761116001d829f80076118e001d825b80076040a001d8151800760b86001d84528007611b605e6800ac001c002b0003000ac0014002b0001000ac0c0c002b092b000ac0cd4002b019f000ac0584002b0015000ec151c003b03a1000ec2214003b0371000ec159c003b01b3000ec2d4c003b0563000ec0bec003b09f3000ec0c1c003b09cb000ec26c4003b08d9000ec0814003b088b000ec2934003b060d000ec19a4003b) (ReplayFast.packedGroup 2 0x1d8001800760002001d81778007609fa001d83c28007606fa001d81548007609a6001d82fd800760c36001d8122800760e9a001d800a80076067e001d8277800761452001d857280076111a001d852f8007606ea001d8515814aa002b0001000ac000c002b02a9000ac222c002b))))
def a12 : List (Nat × Nat) := [(0,0x1a5), (1,0xf0), (2,0x70), (3,0x51), (4,0x1c20dc067828013e084), (8,0xaa817103f81b806002f01680a802000f), (10,0x1b207f833c122084), (11,0xcf06082e813e091047022810e084), (12,0x2000e106782c014009004202040fe010), (14,0xa0034019e09e048821c10807e01780b403c00f), (15,0xcf05a027c122084), (16,0xcf05d827c122084)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b822a800ee040a003b812f800ee075e003b81ba800ee0a96003b8596800ee0afa003b8010800ee119e003b855d800ee03b6003b8559800ee128e003b827f800ee071e003b8157800ee13b2003b8306800ee13aa003b81ca800ee05da003b81de800ee0132003b811a800ee05d2003b80da800ee0972003b811e800ee0ace003b84b7800ee0ac6003b84ee800ee1616003b803a800ee1436003b8542800ee0a1a003b84d5800ee091e003b832e824da0067001f0019c2bb406e9002d8001800b6000a002d8181800b61256002d8291800b609f2002d8177800b60602002d82a3800b6110a002d81b8800b60ace002d827f800b6142a002d82b1800b60a96002d80d9800b6005a00338294800ce0066003b801b800ee040a003b846c800ee11de003b84c5800ee0722003b81cb800ee0a1a003b80a3813d2006f0001001bc001c006f0005001bc06cc006f0547001bc159c006f0563001bc2214006f053f001bc272c006f055d001bc27cc006f0555001bc2df4006f0975001bc2e14006f0b3503d9400ce000600338002800ce000200338003800ce0a520033850a800ce110a0033827f800ce0a96003380d9800ce077e00338273800ce1746003382a3800ce0ace003382b1800ce073e0033819a800ce056e0033815d800ce04ca00338496800ce072e00338015800ce14ba003384e5827ca005b00010016c0014005b00070016c13e4005b05230016c0dc4005b0a150016c2214005b04ff0016c152c005b01b30016c2e8c005b05470016c159c005b05630016c0e8c005b057d0016c0e7c005b03030016c24ac005b03350016c0bbc005b03070016c26bc005b09f30016c222c005b053f0016c2a24005b0aef0016c2c2c005b02fd0016c0f1c005b053b0016c0094005700030015c0014005702690526400960006002581028009603b60025850b800960c1a0025833480096087e0025850f8009604220025811a8183a004700010011c000c004700110011c148c004704f90011c0bbc004700250011c21b40047002b0011c0d1c004705470011c0ea4004703710011c159c004704e10011c008c005b09af0016c14fc005b02050016c076c005b02390016c251c005b08f50306400ae0002002b8001800ae000a002b8012800ae05de002b8015800b608ae002d821c800b60876002d81a6800b6068a002d8457800b60bca002d8154800b609a6002d815c82202005700050015c0004005700030015c001c005700250015c0bbc005700270015c25ac005704fd0015c0dcc005707850015c0df4005703770015c158c005702a90015c134c005700150015c15f4005705670015c2664005709a10015c186c005709570015c2b5c005704ef0015c28a4005703bd0015c1514005704690015c11ac005703150015c15a400570ae50015c13fc005701470015c13d4005703750015c0efc005701550015c156c005703c10015c139c005703270015c04cc005709e90015c239c005702030015c1404005702cf0015c14ac00570a2b0015c0b1c00570a5f0015c0a6c0057012f0015c162c0057068f0015c05f4005701130015c22840e05002780008009e0006002781818009e06020027800f8009e0042002784678009e08d200278013800ae11fe002b8273800ae077e002b827f800ae077a002b82b3800ae135e002b84d6800ae1116002b829f800ae040a002b84a3800ae13b2002b8306800ae05da002b811a800ae047a002b8174800ae1432002b8247800ae0b2a049e8013c0014004f00030013c001c004f08cf0013c11a4004f001f0013c1144004f04d90013c2854004f03010013c0aa4004f00150013c2664004f09b50013c255c004f08cb0013c0cf4004f033f0013c26bc004f05450013c15a4004f02fb0013c10d4004f04610013c118c004f05670013c051c004f03bd0013c13fc004f03bf0013c152c004f0a730013c0f04004f04e70013c0554004f0a2f0013c15fc004f03270013c27a4004f012f0013c1a24004f087d0013c1724004f02c902cf4009600020025800180096000a00258177800960686002584c980096132a002581a78009606d2002582b18009609b200258154800961332002581ac80096003a002582778009611160025829f8009605a60025855d800960472002584bd800960cc60025815d80096056a0025851f8009604ae00258510800960482002581b0800960ad20025839e8009611e6002580df8009609ea0350800ec000c003b0001000ec22bc003b08cd000ec23ac003b033f029f40046000600118000800460a46001181778004602b2001180ad800461616001181e3800460986001181ea800460022001d800e800960686002582a0800961326002584ca80096069e002581b480096004a002784578009e119a002784758009e067e053e8012c0004004b00050012c000c004b05630012c159c004b03bd0012c0aa4004b04d90012c1224004b04ef0012c25dc004b088b0012c14fc004b02d30012c2aec004b02390012c184c004b02bb0012c095c004b097b0012c198c004b03310012c15a4004b046b0012c0904004b01470012c163415b5001d8000800760006001d82918007609f2001d81778007610da001d800e80096068e002582a3800960752002581b8800960ace00258270800960046002584d7800960a7e002581028009603b60025811c80096128e0025847a81832004700010011c158c004704e10011c14a4004708af0011c254c00470ab10011c27e4004709c90011c26440a7d001d800080076000a001d80018007609f2001d8436800760a46001d817780076003a0023822b8008e08720023821d8008e069a002381a28008e0bca002384578008e0552002382698008e05720880800ec0004003b0005000ec13e4003b086d000ec130c003b02eb000ec148c003b02ef000ec0c04003b053b000ec00740047001f0011c0084004703070011c005c0047053f0011c0cf40047033f0011c26bc004704ef0011c081c004705670011c27cc004707ab0011c0ef400470a2f0011c22c409fd) (ReplayFast.packedGroup 3 0x3f81e3800fe0ad2003f8585800fe028e003f803a800fe15de003f805281932007b0007001ec0014007b0785001ec158c007b0567001ec0ef4007b02ed001ec06cc007b0301001ec10dc007b01c1001ec1784007b036d001ec1e84007b013d001ec2bbc007b0155001ec2c2c007b0141001ec050c007b003d056f4005e0002001780028005e0006001782288005e040a0017812f8005e0042001784678005e1576001780ed8005e1566001781578005e13b2001783068005e13a60017811a8005e047a0017801f8005e0b360017821b8005a007f0003001fc11a4007f025f001fc123c007f0595024f400ee000a003b8001800ee0002003b8003800ee066a003b8181800ee1256003b8019800ee08a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d0019c097c006703030019c24ac006703350019c148c006704f90019c0bbc00670033001dc11540077003b001ec005c007b0785001ec2bc4007b0563001ec179c007b060d001ec27bc007b003f001ec123c007b003d01b5400fe000a003f8003800fe0ace003f81de800fe05da003f80d9800fe0606003f8495800fe126e003f829d800fe0392) (ReplayFast.packedGroup 0 0x6700030019c0814006700110019c008c0067))))
def a13 : List (Nat × Nat) := [(8,0x5540b881b806002f01680a802000f), (11,0x67830416a0ae04f824411c084), (14,0x1fe0cf05a027c10801e), (17,0x55403f01b806002f01680a802000f), (18,0x10006803381820b5056029813e091047021c108041), (19,0x5c01a00cf04f824411c08403f01b809c03001780b403c010), (21,0xfe070034418209f048821009c041), (22,0x15502e00ce04881fc0dc03001780b405400f), (25,0x15501c00c104881b806002f01680a802000f), (27,0xce06002d00fe06e030813806002d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25d0027c0b94009f004f002ac0bec00ab0051002ac0da400ab000d002ac014c00ab088b002ac13bc00ab0bbf002ac231400ab069b03ee4014e00060053812e8014e01560053852b8014e08aa0053822882b2a00a300030028c0b9400a304dd0028c097400a302fb0028c173c00a305c30028c0aa400a3079f0028c232400a30ad10028c013400a302370028c1dcc00a307610028c1da400a3088b0028c2b9c00a3061d0028c2b2c00a30277038a4013e000e004f80028013e0006004f80088013e175a004f80968013e00e2004f80118013e0072004f812e8013e09ba004f81a78013e1326004f82b18013e0ace004f81de8013e09fe004f81df8013e09ce004f81af8013e0686004f80cb8013e0312004f80ac8013e0166004f803a8013e0606004f80238013e001a004f81548013e009a004f84458013e0096004f856e8013e0ad2004f80a38013e02aa004f81938013e11be004f83478013e0142004f835e8013e162a004f83268013e0ca2004f83818013e0616004f80078013e0682004f802780146080600518203801460986005181a880146040200518246801460c0a005181748014605fa0b1a8026c000c009b02e50026c0cfc009b04ef0026c132c009b05a903cf4012e0006004b80028012e0552004b81728012e04ba004b826e8012e037a004b80dd8012e06ca004b81b38012e1522004b811f82322008f00050023c264c008f05630023c159c008f03bd0023c0d7c008f0ac50023c222c008f003f0023c0da4008f01b50594400fe0006003f815482f0a00730007001cc00040073034f001cc264c00730563001cc159c007303bd001cc0d7c00730361001cc1cb40073002d001cc2f6400730b5b001cc2d641371002d8000800b6158209be8011c000c004700010011c0014004709930011c158c004705670011c0ef4004704ff0011c0efc004704e70011c0d0c004701890011c0be4004704d90011c252c004700190011c0adc004702b10011c0aec0047025d0011c095c004703610011c010c004705690011c0074004702390011c25ec004708750011c184c00470a210011c06fc004703310011c1a3c004700a1049740066000a00198001800660686001984a58006605f2001981af800661326001980cb80066119e0019855d80066055e00198159800660552001981b4800660096001980ee80066003208d08008c0c0c002305230008c0044004700230016c0cd4005b092b0016c00b400730993001cc26540073034f001cc00ec0073003f001cc010c007300390023c222c008f033f0023c13bc008f05ab04754010e000a004380018010e04b60a46801cc000c00730007001cc001400730001001cc008c0073002d001cc00fc00730361001cc06cc00730011001cc265400730523001cc0d3c0073003b001cc264c00730563001cc159c007303bd001cc150400730303001cc24ac00730301001cc233c00730abb001cc11ac007302b3001cc012c00730b0b001cc0bf4007303c7001cc010c007304c3001cc0bec007304cd001cc0904007302eb001cc2df400730489001cc0124007305e3001cc25dc00730351001cc2b6c007300390023c0504008f03550023c0554008f09b30023c011c009b03570026c02641629004b80028012e000e004b81b08012e0366004b81af8012e1326004b82b18012e0ace004b81de8012e066a004b84388012e032e004b85778012e15f2004b857d8012e1582004b855c8012e134e03548021c0014008700030021c0044008700230021c00b4008709950021c148c0087034f0021c00ec008703030021c24ac00870abb0021c0acc008708cf0021c0c940087003f0021c0d84008701b30021c264c008705630021c159c008703bd0021c1364008703630021c15f40087035f0021c0cd4008702ef0021c0bf4008703c70021c130c0087053b0021c0f3c008700450021c0d54008700390021c0d44008700490021c23ac008702330021c0d5c0087009900214012600060049810c8127a008b02350022c07540bad004380028010e09fe004381df8010e13b60a44801fc000c007f0005001fc0044007f0023001fc00b4007f0995001fc148c007f034f001fc00ec007f0993001fc158c007f0567001fc0ef4007f04ff001fc0efc007f0363001fc15f4007f035f001fc0c0c007f092b001fc0bbc007f025d001fc0774007f02e5001fc233c007f0abb001fc1994007f0325001fc0acc007f0233001fc08d4007f0019001fc0d5c007f0355001fc2344007f049b001fc065c007f088b001fc2c2c007f0099001fc0f1c007f09db001fc0f3c0985003b8000800ee0006003b8003800ee000a003b826c800ee1326003b82b1800ee0a82003b8181800ee1256003b8295800ee0a7e003b80da800ee09de003b8019800ee06c2003b8262800ee12c2003b812e800ee055e003b83d6800ee0d36003b83e0800ee159a003b81b2800ee0e7a003b81ac800ee027201548019c0004006700070019c00140067053f0019c2b5c006705590019c25dc0067033d0019c14ac006701b50019c158c006705670019c0ef400670ac30019c2df400670aef0019c2e1400670b190019c2c2c006700810398400b6000a002d8000800b6000e002d8181800b60046002d8495800b60022002d8291800b60602002d8016800ce0066003b8295800ee0a7e003b80da800ee0076003f801e800fe003e003f8513800fe0f0a003f81ba800fe120a003f82b1800fe14be003f82b3800fe16fa03bc801ec0004007b0005001ec001c007b052b001ec06d4007b053f001ec0c1c007b09af001ec13bc007b0567001ec27cc007b03bd001ec28bc007b04ff001ec2df40a95003b850a800ee14c2003b851481e0a006700030019c0044006700230019c00b40067025f0019c0c0c0067092b0019c0bbc006702050019c00cc007704dd001dc077c007702e5001dc229400770ae9001dc179c00770a8d001dc173c007702a7001dc0a8c007708db001dc0f0c007702e7001dc14e400770447001dc130400770249001dc119c0b31) (ReplayFast.packedGroup 3 0x993002bc158c00af0567002bc0ef400af035f002bc1ea400af0645002bc192c00af0359002bc2fbc00af04d701ad4015600060055800380156000a005584c9801560ac6005582b380156077a005581af8015601d60055803880156156e005583508015605f6005583d4801560c8a005583258015606b2005585f78015604ce005581ad8015609ae005582688015606d2005584fa80156035a005580d38015606ca005581b38015604e60055813e81742009f00030027c0014009f09930027c158c009f05670027c0ef4009f04ff0027c0efc009f04e70027c15ac009f035f0027c1504009f03430027c0044009f0bad0027c065c009f00710027c04b4009f00230027c0d3c009f00390027c1374009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5984458016603ba005983cf80166055a0059846e8016609b6005982e780166063a0059815280166127600598159801660c4e0059818f801660782005982be80166028e005984728016602aa005981ac8016604e6005981368016606ca005983b9801660eea0059809d801660b7e005982ec8016606a2005982d280166041e0048802bc001c00af) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5980028016606860059817280166147e0059811c8016609da005981b1801661326005982b1801660ace005981de8016609fe005981df8016609ce005982bf8016609de) (ReplayFast.packedGroup 0 0x59800180166000e))))))
def a14 : List (Nat × Nat) := [(8,0x2aa01b806002f01680a802000f), (12,0x97834019e0c104f82400dc010), (17,0x97833c18209f04801b805a010), (22,0xc460e004f02400c2021), (25,0xc4657f06001fc0dc06101800bc05a02a), (28,0x2aa058023c0e004f024002000e), (29,0xb8033c18009f04801fc0dc03001780b4054010), (30,0x1c00c005a82b00fe06e), (31,0x311955023c0ff06f033c18205e02a008003e00e), (33,0x188c1fc0e0068833c18209f), (34,0x3781820b7050027c11c087), (35,0xaa817e08f037819e0c105702400dc05e010007c02000e), (36,0x1ca0c105a82c01520a6), (37,0x7f838419e0c10480204082010), (38,0x31186cc1fe0ee0708340182084), (39,0xaa80cf06082400dc03001780b4054010), (40,0x6232bf83fc1c20cf060821004201f), (41,0xd6257f0bf038419e0c104201fc0dc05e02a010404201f), (42,0xaa812f080038412006e027807c02000e), (43,0x2aa05382000e106f028012006e02f013c02000e), (44,0xb8053829814807f838418209f04801b809e04d01800b402000e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e50034c077c00d302050034c09ac00d301970034c01d400d303030034c0bb400d304450034c073c00d305f30034c14e400d304430034c301c00d300d30034c0f5c00d305690034c2c7c00d30ab50034c135c00d306810034c102400d309ef0034c229c00d30abf0034c119400d302730034c1c0c00d301b50034c029400d309bd0034c0eb400d3064d0034c240400d3003105c34019e0006006780028019e03be006781028019e09ca006781358019e142a006784cd8019e0bce006784c38019e13de006781768019e0ad2006780528019e028e064c8032c000c00cb02e50032c077c00cb02050032c09ac00cb094d0032c137400cb0ae90032c229400cb05e70032c2a3400cb05cf0032c0a9c00cb02a30032c236c00cb03c30032c0b9c00cb05390032c111c00cb04c10032c119c00cb024902cc4016e000a005b80018016e000e005b81358016e009e005b80ef8016e142a005b83c28016e175a005b802d8019611160065802f80196032e006585db801960afa006582af801960ab2006584bb8019611fa006580758019600ea006585298019600c2006584f980196014a0065847080196006a006580328019e0fb2006784f28019e0c96006781de8019e156a006784b88019e1492006786048019e016e0067847480efa00cb00050032c2eb400cb00750032c23f400cb00610032c27cc00cb00a50032c00d400cb0a530032c065c00cb03030032c221400cb03a90032c1a2c00cb0afb0032c018c00cb0adf0032c05ac00cb01690032c27ec00cb09fd0381400d6000a003580a1800d6006a06508031c23f400c701810031c05fc00c709fb0031c05b40e05006180038018614a6006180cb8018600e2006185c680186110a0061859480ea200bf0003002fc001400bf0007002fc081400bf0bad002fc01d400bf0071002fc053c00bf01b5002fc02ac00bf00a7002fc23fc00bf064d002fc139c00bf02ed002fc0efc00bf05e7002fc13fc00bf094d002fc259400bf0a5305dc4016e0006005b80038016e0abe005b82ac8016e12ee005b850a8016e0f0a005b847e8016e05ca005b80ef8016e040a005b80388016e0972005b84fb8016e13a6005b85308016e14a6005b85c68016e0a8e005b84428016e0ace005b85ac8016e172a08888027c000c009f00050027c0004009f026b0027c2854009f0bad0027c02cc009f00710027c14ac009f053f0027c013c00b709b7002dc016c00bf0337002fc06d400bf0a93002fc29cc00bf04ff002fc0ef400bf0567002fc2abc00bf09af002fc272c00bf069f002fc298400bf09f3002fc0c8400bf0a4f01d44016e000a005b80008016e142a005b83c28016e136e005b829f8016e067a005b81808016e14c6005b84f98016e145e005b858c8016e14ca005b85308016e07ba005b852982bf2009f00030027c0004009f00070027c0014009f053f0027c2b5c009f052b0027c09ac009f0a150027c2eb4009f01970027c0564009f00eb0027c0c0c009f05630027c13bc009f05670027c0ef4009f04ff0027c0efc009f04e70027c23fc009f092b0027c06d4009f0a610027c151c009f0a310027c2c94009f0b7b0027c2e34009f06450027c192c009f09f50027c1a2c009f07810027c10bc009f03110027c108c009f09750027c2b7c009f01430027c0554009f03270027c04d4009f01370027c1414009f03ad0027c1514009f055b0027c09cc009f01c7030b400ee0002003b8002800ee000e003b8008800ee175a003b80cb800ee02b2003b8075800ee0166003b8038800ee0192003b8070800ee1326003b81af800ee0ac6003b82b3800ee077a003b8027800ee0a56003b829f800ee15ae003b82ac800ee12ee003b802d800ee00be003b81b4800ee036a003b85e3800ee069e003b801d801860a8e0061839d827d200bf0001002fc14fc00bf0ad7002fc156400bf0977002fc264c00bf04ef002fc0cfc00bf052b002fc158c00bf0567002fc0ef400bf04ff002fc0d7c00bf0343002fc22c400bf005f0030c0d3c00c306a305e74017e0006005f80028017e000e005f82688017e05a2005f84c98017e0ac6005f82b38017e077a005f827f8017e077e005f81e08017e06c6005f82be8017e0a82005f81a18017e05f2005f82718017e146a005f84668017e0562005f849d8017e0a8e005f83e08017e159a005f82e78017e0b86005f81ac8017e0ad2005f818e8017e063e08e4802dc000400b70005002dc001c00b70003002dc013c00b7053f002dc2b5c00b70559002dc25dc00b70993002dc13bc00b7033f002dc14ac00b70563002dc159c00b703bd002dc0d7c00b70541002dc0d0c00b70011002dc2eb400b700eb002dc02cc00b70071002dc04b400b70301002dc0d8400b70039002dc00cc00b701bf002dc2b0c00b702f9002dc0da400b70b85002dc2c5c00b70b19002dc1c8400b708cd002dc1ecc00b7008902964013e000a004f80038013e0006004f84c98013e0ac6004f82b38013e077a004f81b18013e0afa004f81af8013e0a82004f80088013e175a004f80ac8013e01d6004f803a8013e00e2004f80968013e009e005b82a38016e00b2005b81b08016e0072005b84e28016e0e6a005b83ca8016e0f1e005b856f8016e00ba005b81b48016e05a6005b82708016a00bb0007002ec001400bb01b304fa4016e0006005b80038016e000a005b80a18016e0ac6005b82b38016e11ee005b811c8016e11c6005b84d48016e12fa005b84458016e0e36005b80df8016e0ca2005b820a8055200b30003002cc001400b30993002cc158c00b30567002cc151c00b30363002cc0ef400b304ff002cc0efc00b304e7002cc15fc00b3035f002cc0d0c00b30189002cc056400b300eb002cc032400b300e1002cc0b9400b30055002cc0d3c00b304db002cc077400b30057002cc1cec00b30369002cc08e400b30a3f002cc189c00b304ed002cc1e7c00b304ef002cc0ab400b3088b002cc237400b30059002dc0d6c00b7027d002dc1d9400b7068f002dc1ddc00b70145002dc02840d79) (ReplayFast.packedGroup 3 0x60b0017c24dc005f053b0017c0ba4005f01c70017c0bac005f00c10017c0f2c005f03cd0017c02fc005f0b1f0017c0fa4005f04130017c1c0c005f03d90017c0e04005f006b0017c222c005f09d30017c1954005f033d0017c2ad4005f002f0018c15a4006306190018c051c006309e30018c024c006300310328401ae000a006b85d6801ae00e6006b8181801ae036a006b8345801ae0152006b8217801ae0a060ade8034c001c00d300030034c001400d3004f0034c019400d3005b0034c158c00d305670034c151c00d30bad0034c03ac00d30a150034c0ef400d304ff0034c0efc00d304e70034c23fc00d30a310034c192c00d306450034c01c400d30b7b0034c2ee400d3077d0034c15f400d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e50017c0194005f005b0017c158c005f05670017c151c005f0bad0017c03ac005f0a150017c0ef4005f04ff0017c0efc005f04e70017c23fc005f0a310017c192c005f06450017c01c4005f0b7b0017c2ee4005f077d0017c15f4005f02e50017c077c005f02050017c09ac005f03230017c01d4005f03030017c019c005f00690017c188c005f) (ReplayFast.packedGroup 0 0x5f00070017c000c005f00050017c00ec005f00110017c013c005f))))
def a15 : List (Nat × Nat) := [(23,0xaa80fe07083240dc03001780b4054010), (26,0x4b00ca03c01a80c005a02a), (29,0x2aa02400dc03001780b4054010), (39,0x15501fc0e106002440dc03001780b405400e), (44,0x155025e0e1067030412006e01800b402000e), (45,0x6222aa03f81c20ce04882100dc03001780b405400e), (46,0x6b109781fc0dc06102f015009e00e), (47,0x2aa03f81a00c10500244108081037010406002f01680a803e00e), (48,0xaa812f07f033810006e02a008003e00e), (49,0x6b1311033818207f03d81dc0d6021), (50,0xaa80e10678304122084)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b82938016e097e005b85668016e0d36005b834f8016e00ee005b85308016e0e3a005b81d28016e0722005b809c80552008300010020c14fc008304ef0020c27cc1449001380018004e0002001381358004e142a001381de8004e0ace001385578004e135e001382e18004e14c2001385668004e0d360013818f8004e002609648007c000c001f00050007c001c001f002f0007c1344001f02d10007c00ec001f026b0007c2854001f00110007c2eb4001f01890007c0564001f00750007c0324001f04e50007c0814001f01df0007c189c001f09e10007c173c001f031f0007c0c74001f005b0007c019c001f006f0007c0104001f07670007c1284001f026d0007c09bc001f06250007c01dc001f03bd0007c159c001f09ab0007c25c4001f05630007c2274001f01470007c1e14001f00990007c046c001f0b390007c1934001f03bf0007c0bb4001f000f003dc139c00f7060b003dc130c00f7068d003dc0ba400f70a3b003dc04e40c7500778003801de000a0077827f801de077e00778273801de0d1a007780de801de00e60077809c801de02aa007780a3801de06de007781cc81a8200e7036d0039c0e4c0d410041800180106000a004180038010604d60041850a80106175a004180c48010601d60041803a801060efe0041800980106077a0041827f80106077e00418273801060d1e004180dd8010601420041835e801060d7e00418018801060c9a00418350801060e06004181768010606de0041820180106080e00418311801060c1600418323801060a760041817480106019a0041858d8010600820ade8009c0014002700030009c1dfc002701890009c02cc002700750009c159c002709ab0009c158c002708fd0009c1e140027011b0009c047400270b390009c0efc002704e70009c1a3c002701bb0009c02840027064f0009c1964002700310009c1934002706510009c10cc002704f30009c004c00e703ef0039c164c00e708a90039c27cc00e7062b0039c02441629006f8001801be000e006f8002801be04d6006f82e7801be142a006f826b801be0d32006f83b2801be04de006f8258801be00d6006f81de801be0ace006f84b8801be0ac6006f83c2801be1672006f81df801be09ce006f8347801be0d1a006f80a2801be027201548035c001400d704ff0035c0efc00d704e70035c1a3c00d701450035c028400d706bd0035c1afc0eed006780018019e000a0067802d8019e03be006781688019e04d6006781028019e13c2006780328019e0c4e0067850a8019e175a006780c48019e02b20067804b8019e0a8e006784428019e073e006781b88019e0ace006782b18019e0abe006782ac8019e12ee00678033801ae08aa006b8470801ae00da006b81d3801ae00d6006f80dd801be028a006f8050801be0d7a006f83bb81d9200db00030036c0e7c00db08850036c189c00db04d10036c0b4400db07670036c128400db07770036c189400db040d0036c103c00db038d0036c02641779006b8003801ae0006006b8002801ae072e006b80a3801ae0a8e006b82b3801ae0ac6006b81cf801ae110a006b8102801ae175a006b80ac801ae0166006b803a801ae074e006b83a8801ae0376006b8050801ae0a92006b80aa801ae0c9a006b8328801ae162a006b8201801ae080e006b8193801ae05da006b8007801ae0682006b8185801ae0c16006b8261801ae05d2006b843b82c6a00cf00030033c001c00cf00050033c077c00cf02d10033c09ac00cf02050033c278400cf04d10033c149c00cf0ad90033c1a6c00cf069f0033c0e4400cf071d0033c0e9400cf04b10033c04e402a9005b80018016e000e005b80028016e03be005b81688016e04d6005b81028016e13c2005b80328016e0c4e005b82688016e142a005b85d68016e02b2005b80388016e00b6006782a38019e110a006781cf8019e06e2006782b38019e0ac600678033801ae072e006b80a3801ae00d2006b8293801ae0d36006b834f801ae0722006b81d2801ae0962006b809c8055200d305470034c159c00d305630034c157c00d305590034c25dc00d3039f0034c221400d308e10034c2d6400d30b950034c0e1c00d30667044e4019e159a006783b28019e146e0776802dc001400b70007002dc000c00b704d1002dc09ac00b702d1002dc077c00b705cf002dc081400b709e1002dc189c00b70a15002dc2eb400b700eb002dc01c400b7004f002dc016c00cf03170033c135c00cf06990033c1d9400cf026f0033c019c00d301450034c0dec00d3068f0034c28e400d304e704e34019e000e006780018019e000a006782588019e060e006785d68019e01d6006783258019e0c8a006780ac8019e012e0067803a8019e02aa006783728019e05fe0067810c8019e095e0067838d8019e0062006783268019e0ca2006785908019e0682006782fe8019e09860067806b8019e01720067851d8019e0b4e006781c58019e08260bbc802dc001c00b70005002dc03ac00b7064b002dc191400b70189002dc056400b70a4b002dc09cc00b7026d002dc1d9c00b7077f002dc12c400b70155002dc016c00cf0b8d0033c0ddc00cf036f0033c0de400cf057d0033c04d413c5005b80018016e060e005b80528016e138e005b84f98016e09ce005b82b18016e0d1e005b82b38016e0ad2005b835f8016e17de03bc8027c000c009f00070027c1344009f02d10027c09ac009f05270027c2b64147900318003800c6000a003180ac800c600ea003180a1800c60ca20031820a80552005f00030017c001c005f00050017c00ec005f026b0017c2854005f00110017c2eb4005f01590017c03ac005f004f0017c1394005f00650017c016c005f05630017c159c005f03bd0017c151c005f04ff0017c1df4005f03bf0017c15f4005f03c10017c139c005f08ff0017c28c4005f0b7b0017c1914005f03150017c00bc00630a3d0018c151400630c0d0018c3024006305010018c2b7c006305330018c050c006301370018c1f0c006301550018c069c0d1d) (ReplayFast.packedGroup 3 0x1382958004e0a7e0013856b8004e0ab2001384bb8004e0026005b81a48016e08a6005b82278016e136e005b81a28016e112a005b826a8016e02a20bce8009c000c002700b30009c01040027052b0009c1344002702d10009c09ac002701590009c03ac00270013002dc12fc00b7069b002d40106060e0040802dc000c00b70007002dc001400b704d1002dc0b4400b7026b002dc149c00b70a61002dc2b3400b7069f002dc292c00b7077f002dc0e9400b704b1002dc0e4400b7013900aa4004e0002001380018004e000e001380028004e0a7e0013819e8004e0a56001382688004e05a20013819a8004e04d60013850a8004e02b2001380598004e0026005b827f8016e14e6005b85318016e0082))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10009c000c002700050009c14fc00270ad70009c1564002709770009c14ac002704530009c113c002708950009c0d2c002701510009c224c00270b850009c2c5c00270b190009c1ed40027009f0009c02240ae9000f80008003e000a000f80018003e0076000f80088003e175a000f80598003e00e2000f80968003e142a000f80178003e001e) (ReplayFast.packedGroup 0 0x27))))
def a16 : List (Nat × Nat) := [(7,0x2aa03840dc03001780b4054010), (9,0xb005001fe0e0060021406002d), (24,0x9782000dc06501e00c005a02a), (32,0x2800ff070830016a030), (39,0x2aa05381fe0e106082d0122084037017809e00e), (52,0x55408f040019c0c105a82c014005e027010403e00e), (53,0x35885f01f80d7040017c08202d), (54,0x13a07f83f41c20d0067030414005f027010405e02d), (57,0xd620c804f017c09e048)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x25f002fc253400bf099f002fc222c00bf005f003dc0e0c00f7008d05e5400a613ee002980148222a00ef0007003bc000c00ef08ff003bc139c00ef03bf003bc13fc00ef03bd003bc0edc00ef0071003bc081400ef094f003bc076c00ef0075003bc259400ef0b97003bc191400ef064b003bc292400ef0baf003bc12f4150d007584a7801d6002e001e8038c24ac0699006f8181801be0026006f8013801be1256034c8013c0014004f00030013c01bc004f02f90013c14ac004f0a510013c0564004f03010013c253c004f00710013c01d4004f0bb50013c0c64004f025f0013c007c004f003d0013401d6000200758003801d60a7e00758096801d60e920075803a801de0ac600778277801de0ace0077800f801de077a007782a3801de09fe007784fa801de077e0077847f8139a00eb0001003ac001c00eb053f003ac0cf400eb00b3003ac298c00eb012d003ac27cc00eb0a65003ac2c6400eb03e70319401c6000200718002801c6000e00718295801c614a20071829f801c6067a0071821a801c60a96007181da801c6007a0071800f801c60742007185cb8273a00df00010037c001400df053f0037c0cf400df00b30037c14ac00df0a510037c298c00df00710037c04b400df00750037c01bc00ef0b85003bc241413e500758002801d6000200758295801d614a20075829f801d615ae007582ac801d614560075803a801de0f0a007784b68297a00eb0005003ac000400eb0007003ac14ac00eb0a51003ac228c00eb0b19003ac14fc00eb0bcf003ac296c00eb0a65003ac0f9c0c65006f819e801be0a96006f81da801be06ea006f84ef81eea002700010009c0014002700070009c000c0027053f0009c14ac002700eb0009c02cc002700710009c04b4002700130037c016c00df03370037c22c400df01bf0037c06f400df01bb0037c13fc00df03b30037c0ec400df03bd0037c159c00df05630037c26bc00df09cb0037c27cc00df055d0037c2f0400df05550037c2c4400df09750037c0c3c00df00990037c0e3c00df02cd0037c019c00df03750037c2f5c00df025f0037c253400df04d30037c25e400df029b04414019e0002006784a78019e09c2006784578019e0a5209f8802dc000400b70013002dc14fc00b7033f002dc0cf400b70a63002dc016c00cf02fb0033c27cc00cf04ef0033c241400cf094f0033c138400cf08af0033c256400cf09f9029a4016e0002005b80038016e000a005b829f8016e067a005b85318016e0026005b82958016e0602005b85178016e170a005b858b8016e1632005b804f8016e005e005b81ec8016e07ce005b80448016e1112005b83dd8016e0e62005b82b38016e0c66005b82ae8016e1466005b81de8016e0e5a005b82aa8016e003e096a8017c0014005f00010017c000c005f00070017c14fc005f03010017c28bc005f033f0017c2994005f05090017c158c005f05670017c0ef4005f04ff0017c2f64005f054b0017c28a4005f08cd0017c2a540a8d) (ReplayFast.packedGroup 0 0xbf0bb9002fc22a400bf0885002fc26c400bf))
def a17 : List (Nat × Nat) := [(9,0xaa812f07f838018009103700c005a00e), (19,0x9783f81c00c004882100dc03001780b402000e), (20,0x622060818404201f), (23,0x58029c14008f03fc1c00c004202000dc02d010007003000e), (45,0x1600a7050023c0ff070030012208003700c005a00e), (47,0x1ac0cbc6222aa050023c0fe07883041680ac050024410807e03701780a003001780b405402000f807003000e), (51,0x1fe0bb05a027c122084), (55,0x155025e0e006002440dc03001780b402000e), (56,0x3f815c085), (58,0x19e0c1057027c122084), (59,0x155029c0fe070030415c09f04881f80dc00e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1553 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1553 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1553 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1553 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1553 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1553 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1553 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1553 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1553 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1553 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1553 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1553 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1553 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1553 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1553 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1553 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1553 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1553 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1553 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1553 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1553 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1553 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1553 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1553 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1553 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1553 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1553 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1553 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1553 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1553 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1553 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1553 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1553 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1553 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1553 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1553 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1553 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1553 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1553 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1553 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1553 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1553 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1553 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1553 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1553 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1553 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1553 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1553 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1553 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 44, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1553 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3180) : outRef i%2≠0 → outRef i/2<1553 ∧ newAt (outRef i/2)=i := by
  by_cases he0_25 : i<1600
  · by_cases he0_12 : i<768
    · by_cases he0_6 : i<384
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
        · by_cases he3_4 : i<256
          · have h := routePg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
        · by_cases he9_10 : i<640
          · have h := routePg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · by_cases he10_11 : i<704
            · have h := routePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := routePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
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
      · by_cases he18_21 : i<1344
        · by_cases he18_19 : i<1216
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
        · by_cases he21_23 : i<1472
          · by_cases he21_22 : i<1408
            · have h := routePg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := routePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
          · by_cases he23_24 : i<1536
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := routePg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
  · by_cases he25_37 : i<2368
    · by_cases he25_31 : i<1984
      · by_cases he25_28 : i<1792
        · by_cases he25_26 : i<1664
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
        · by_cases he34_35 : i<2240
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
    · by_cases he37_43 : i<2752
      · by_cases he37_40 : i<2560
        · by_cases he37_38 : i<2432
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
        · by_cases he40_41 : i<2624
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
      · by_cases he43_46 : i<2944
        · by_cases he43_44 : i<2816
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3180 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3180 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3180 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3180 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3180 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3180 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3180 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3180 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3180 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3180 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3180 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3180 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3180 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3180 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3180 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3180 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3180 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3180 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3180 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3180 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3180 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3180 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<3180 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<3180 → wantedMask (newAt (1472+i.val))=get4 s18 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 17, newAt (1536+i.val)<3180 → wantedMask (newAt (1536+i.val))=get4 s18 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1553) : newAt i<3180 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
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
    · by_cases he18_21 : i<1344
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
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
