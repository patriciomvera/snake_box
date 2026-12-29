import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x29a2d716b7c6f60b8d006823496098ee97e0b1b5a907c83e21ef0f587a906068031a1960cb5c6e1810c1060c9351daa32cf6a7b03d7a0543c21de3e603e41e20ed3dd9ec81cc0e434109984e227f3378eb0a3c5280dd86e8a385170da86d01560a80cf0664330197 else 0x101c42620e202882438023c119870846022f0da08b434c22b0cfe66f2e39369c467f3b3d9ea9ce419b0591dce1448d2ffd1d4ec249730311d6e0648baff0fd67ec760ad89038ec075ff1c5c2475f3b3384cf927c85929f01ae4d73e3813449a4b2c26a1374a6c52e) else (if page < 3 then 0x8e31c54e272a03894a7cde91af3909c80e3f2f937e46f237671094d46b79cdcdee6072cb8ed0f927a940c9f530929e9508a8321b888c4439bbccae5ff2978ea47d23f1250911cce90c4856429cbee5872938e91c41bb42e86f037b1c68e1077e3bd103081440910a else (if page < 4 then 0xa084bf688b301a074ef654d4644ddcaca55f3ba4dccede5454449d973710929658f5258e85f1e54b147892bf1d09d7473e81a9618ef50323bb3a98e77380ff87ff88ca0a222e8279af739f9bfcb3e3b9e2e1807973c69e40fb33ac3eb4d666ae7343951bfe3946fd else 0xe6272d7953c7a6a4b559a94d536a5d4feaed56f682b452626d04aba344e62530ea96cc3ea851f661a30ca3e51ee8f873e79ebce9e70f30f969ca8e3cd43552732654aaaa5544a9b54b2b5d5a743056aab5285b42c56b50af9e74884e54c2a5ff485984276260d411))) else (if page < 7 then (if page < 6 then 0xa4755e291548fb2e740f9fdcece7272df92fc7c7bc3dcf9e8f57e8173f79f7cf7e78f3af9c7ccce62f2db8f741f7853c3de50f2b79950d5e4ef31e6839b5db2ee4771bb5ddb9414770d059dc0e2f72738b9c76e4a716d911c873c472173f39f5cf6e7873ab9c5ccb else 0xc38e6a334f870c111f94fc998a3f0608303e7e3cc2e07b1225e32f2184cbce7533a91d2cea074fc8e64b7235931c35619ca9392ec9664aca8d865c32618e9ff505b0953e6a17618a7ddb7ea0360da8658669fb6e1a81d83ea11613b6ef4128f0f9d7e35231f84fca) else (if page < 8 then 0x774bb9b362ee8cd86a0b502de06f2eb83252cdf665334da36d17c9b346b26ba7cd482f15792c7463969ed8dfa675b7e1fd6e787e5b961f74f0ab456eab7d5b7945cdfe50b387943c4ea2251148b5445a2711258bccc3a677353983cc120b70eb873417a0bb357872 else (if page < 9 then 0x9134896449b9a9116e677318ac8c2461a31b20e906ee1a411207dabc82e415209db8c48b117121c45622710db6fc1bc3cb06d0f7c1ae0cb6a4fa07d1be89fa6fcecffbf59f9fa017e8eaf757fb0379cbcf9e6b9cece96a37396f37cea6a3b399b05757ba9dd40ea5 else 0xdb0ed837df999cc9ed7b7c336a9b4ef8e6cdbe0defccc265932ecb065672b1b87cae656f753956dc1657f2bdbbdcabee1770995add3ee9b7032f09714b8e5d72ea972cc6663193fc9e64ee62f93ec9ee4eb6edb7598f4c7663731cdce6ea322f26c93d49b64e9b9b)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0xde6d24e92ba09a48e817783bc3e03d25b417bc4a4a7023781455a39e7d28eb9f6a38eeb68ed9f8a396ec28e9bf4dd66ebf7e7babdd7509a8739daa1c67833b39ddcebe77287d9dfcec677b8099dba0450027ed3fc9fbe6e6837b7cdbdce8e72d3909c9665b339995 else 0xb0fd896c49c41ab3d5eeaf957fd62d5fb587580d64ef23595bc9de36f1f891c42a9cd54b52b551d4a5557537b94d496a63723a97e17ea4f535b93d4cf0df42f4f3a7253b69d14e6a89543aa2da22a87d44ea2151bd13d452a2f511a8e68a2a2bbcfa8c6892a35a26) else (if page < 13 then 0xe136cd784b776bba5dc6ee7b29d95f07f65dc21d956cb78cd6f2b7a5bd6de3c1be25db6ada36cbb67db378256e8d8c7047633c45e09f10ecbf661d84f02b60fb0de065983611b0ee06f0f7619c0be2dd8d6c6daf8d7d593b5ef652d7f6feb86bbf8afd57cabed61d else (if page < 14 then 0x909ee036dd102da6c31a0cfb317d4ec45e37b0175aeba75b3ab36722faf4ecb47d0c2ad51719a6407e604f4394031064a8a298afe84f42ba19d0ebe3df1af8b7d3beb70a2fb3c2be2a5f56fb1c2abed70b38abc2de2b718f6617bdbdcdee2f6f7b6bda5f07667b34 else 0x3a29d0ce7e73b39c1cd4e3c71d38e1c64e2e7113849c10e046fb3789b44da06cf3519a84d3869b32818a8a64524e34df2b8d17c0e33de138cbc62b6e7186cabc5eb1d714ec17c50a9df09e9ebc22e0e515f81d42aa056fae74fbdd9aaef2a669bbc9796e96531b96))) else (if page < 17 then (if page < 16 then 0x9480efa55d29e93000203f01a80b403e004ff87fa3fb9fc50637ec3965b2cc965c2416d60884481a961a064440a8053f29f53be9b14c565772ba95ccae256f2a78f6c75a36b11b8893c99b04d7f683b17186cc2c604b0117eab695b425b11fe8fb47ba3d5042820 else 0xa96511a6c121e70e26d1c2ac8135f2fccd1acef3572fb2ac6d68259be20960b2925612bdab2b2164412b9906b1f64531f98f8b2a08484216329d74e6149d3664a7a253d693784b425402f41744a405c07d03781b80db868033a19a0cb042c1e40bc05702a414a20c) else (if page < 18 then 0xd5769af553aacd546a9f05fa6ac1669a32679aecd6e4bf3fb9fbc9866b332191ecf6e63b1b9b22d05680b3df920c0ce477237815c4161db0e986bc34e19b0bb858c11e06302d7dbbf3b60e6c962f961549a58355fa92d562aaec87910c4756d711ca9758caabb55b else (if page < 19 then 0xaf40d55c0f293d72efab5cfae6df4716b8b1bb4dd8eecf89bbb2e23eabf749c49d436a17509b7de1b6d8f861a51e2570f385dba1df3ee837cdb9fdf2f0573e5af2d8eeaab63faabd716557517950d5c654b513912c93ecb324da71c9169bb5af925d6969b3565923 else 0x5eaa2670c58aaa73c68850383e2f4dac059a3826055131fef01d8e13fd63b58b3a6bd3449632f3938a9fac352fc535a9b679add2a58e2c490da59440812ef5b0031cb33348ac5f1a5a62c21f18e0c5a21e55de78ac6da24f1c5a9c547be5b1e6e321cba2ac982a9c))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x7a1419a15d0aca20d10fa4fd25e90f483a3fd1e9a8d8f297061e063533aa754d206e9e5253abbb37b1756338ea2663d7267fb1906a74996c086b66edf4929454e5438646296c5d17bbb79c8dd0bcaa25ea17a14bd37553571d9750c2055a976a5eabb66386f05928 else 0x9585fa2b868aa705e98ee58bbe665e932ee4878434180512172b782dc1b1ad8d3b715b81d340afbb74632e277a6a202be15e6af2577109567646923691c098045c22f05682bc1510ac855c2aa1540ad85700a604c02901500ae04e02681540ac9c157e809026351e) else (if page < 23 then 0x54591921dcebc44ee11753d83c63712070016832a9e35e2e8b825452170bfedccc8ad6d74b97f772a225672f84889c555ae2b5f5a3fb4250d64f76b0d7cee70a709f4e4419277ccbf9ea7e7e75ebae8e11f0878de54129c579b70dd295a09c13a542d5b3dd1232aa else (if page < 24 then 0x8b98e9419a4b6bfa5eb2e9eee253929ce3597fa2ff1c157bc39d4582eb9c155071d0e8cc851a3297a5ed5c6b2e771435150c328d9945b1d09e2a654c9a3c6b38d09cd4fedd4855191bdabef22b81dcace65c986007a4a20a6a9a5a75522a0aa8eb88af62a4ed2ae7 else 0xb43e02c5a8bac1c5af6f1ab7ffd51e96ef460f6d25e1799a8cd5d90b78a7546ee1f10e890988322459be166ebd81683a4b0bf752ba6ec824d53f95dbeca29bcf8e696a2ddc7a0d7425e3c709b7edbaf5e3dd305d92e122c81b007c0d438e1162195c1ea1bc4c2f6c))) else (if page < 27 then (if page < 26 then 0x25091c4f83a494138a4d6271b6aae0345c487b88fccee4cf27b184c6ac1236c0d23d9ec1c318e090b40e3168723b0de0512cbce2e582d2ed322e8ae922ad841d075b37ac41e060947d3883234cf6501742cfe3479fa493c3fc0db26ccef312e89b0f002701f7857 else 0xc4fa1b2f377e428ae110df5a381660aac59c56d3cab6daad6ceda7553ac5fa5ddbcb9aed1b1684ba8d3410084584271aea99769871e534d670df8b2319953d1468b4ca8f2d98e9370738917deb45bf75cc4a0f23b1ca5d4d8826bc8ede28cb94d3ab9c97f1a7f275) else (if page < 28 then 0xea49f46ea287b2d4810ccd7f138b497f19e4b96a662365c93b95234ba5a584d875446e8cf54891eebfcc1e82a20ecc0923c26b30e8874ca7d89e170e5f6f9afea25d4781d392d2178342b45e6abcb5107482c404c00c9399649b29375daaf3ba42b3f2144f31401 else (if page < 29 then 0xa00ba69de4ea275d29893a4d576948085fc168411bf7d9cacf38f4e0fe97f4c117dba6c4263875402a4312cbd4a0207f14d86f7065aece23051b0bd833c5201507f4210e80a27b65fd080f2d3c672c140829f239a6138dccc088e5e9ea8257a54515f0605fe0fda else 0x9db68ed47f5471730fc41b22e314488432281cf7c20f4c204a849c2cbd64b2105965907e730500d6c2a94ffaa620f28800bea0136ad17d08f84de43f97e4bf42cf249dd14626ed3bcaacc65eccf68113b6b542b36452628b0852e622f8bfe5d0f8b37a8dfd788b3c)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x3c020264f7df9e7052a4781ff0698308180125bf1c9810e212870b48c81161fb0e5ba54efa0c768907989fe4fc3f71fb5db678127c1f2ef183d502d83d481a9c52b5b43cf226685f205e0390e96976359123c381a5c83dd54ccea091032659e780c7e8f8e761533 else 0xc9138c38f1e33b70b65c696330608fa4d0d2e13c282404540d41c739edd1e12091a61de518a473e5291715c2c8c56d412ae0a813b011c87f0e4d19c01246d37f04d83d10e4c76b047e1241dca48ca0a8e9664f8c2b4959c2f20b65dd17f4b36921bff1d88862194) else (if page < 33 then 0x1386272cd2190d5d629294a149928830d8d6169077960a0c8ebb77e1ef8d1914db9159e2b5daff2b8b64c85b17d6a6d28737b026b34218ec37617d66353d06c28b64aca2dde60ec80bc082e9c28f0213652d7f6169cfc330124d3702d0a0d0dc28a0c19f783a41d6 else (if page < 34 then 0x8dfa1f513f892405b4212e725409d84f214861dd3148472119e85a1c3f21fd35b6bc1434a1280a3cd6cf3676c6a8035845ff61ec2c0b0f987a77a7f630acb0057017bbf646e4bfd7f8b4ab04a7bd215d7a654b4b33c39d5ae5e89471cc9688a58a80621ea82830fb else 0x3be1288300b3e3113878ff51717184042d9d811a7f4ee07ff32332da1623fd0ef303160ef27721b87b47af4b9139240da98cdb979a924b1adbaa4d3f55395b0007b2dea96b0261c772d0c59d265f4423508d608af3072ee0bf04b751f115e41e9f153446c94fb1b8))) else (if page < 37 then (if page < 36 then 0x698046d660ffc3664084d131a31b43ffa4e655d05d81e45286cd7ffbfe8db492d3b91b70efcff90d88508ffd2ae27135066b8b390e686b202217d0d5a0d0ce2b7d33809acabd01236cc010db64a3423aed0f4e3ea08186326780703bc86a89c04e126fab16d93749 else 0x262099d6f44f22af8f7c11ba96267495ad1ce84741e3db0508405d05cc2e7f743c29952c2461242fb2ab479a1d5d0b2e297957f62dfd99977f3297813ae5cae20977c9b38140fdca3cca70ce4fde6c9038c11cbb91093fa4a57a65bfaa911fcf2942bf95fa00210a) else (if page < 38 then 0xbc6ceac2da85dbcc5a031f0345152d6cf1370bf41ad9ca234193bc71ab4a204c3b364c2d1583d49fd2a7c4c8c6210acfc4c22883b3b5c7c8424677891188d591f942f2f6973c79d3fb578f56ca883d453bb19315111ab42d4d2296bddd21052f27c0373d994d4d06 else (if page < 39 then 0x7e821812c0e57f791e46764335bc27340fa6ed0d0939354cbb621306ff5976371e8c97690ed5109529bb106baa5c9aaa2d5b409127097091a229e2bca9064f6926d8db15b4ebdda4f00fc4418505470851b3c4fe23a13a575e218bc3098d18f5b411c09271ba232 else 0xeb43b45fcaed66c73215fcc58580289b9fd6fe47042eadfc6fdb7ee86e60001e4))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x12611c1bb26e14d02519000c04615601417002b00f20a15727f0a326d2180d904903e24f02204200602e18e1241231c31782a50df2c51cc0d21710cc0e402117c20509a16a1851071552de0d30c928401521c1a70701271c40b602f197007010 else (if page < 2 then 0xd1090c40080af0390bd0c50ce01f28320c0670ee0230a80a41e601e0092b519a1030282cc1830cb15a0cf0112c20d022313d2250ec10c0270790ae15b07708501b04104035104706e08c09f03d31d09419603a0bf09e01a1190383b13cc033 else 0x32a33f35f36d02c04e06605e0560b20260020162761083a63cd2a806806c0d524309800001c12906304b04a2221db0b59760e806b08301d0012be0890ba0bb26517514805f1c91aa0b822704506404316620807a1d02b018405725c12809c017)) else (if page < 4 then 0x1601ae2520e500a3ab1e53b22511e82bb06f2b611a03117b1511060532c308202900b1c50b10200a10b01490a517600306a1d10321a90f31a244324504d0de20e16e05220f0ad0540c21c60811802ee3750d401203f3020b93aa32d0840aa044 else (if page < 5 then 0x1906d35c0a704f05909108a1a50b713b0690a00920602062f93571630970301ab3ce13615f1370b419f2bf2593c52ac29b07818b0750eb0cd1620c144e1fb31202a15e04c0c72ef03c0bc03505125702d0050040dc1252c905c00e0d714b0e0 else 0x33a46816804818c0930503861350be1670c316505510d25b1920131fd2070b3)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x638a4990faa920f443aad561b5520375e32b0189214bb19c51d4682d2d475553889c2ce63b1b536a72a1167f55402cc1435a1b20c4001940cfe3874becd87c008961308702d134a8 else 0xaad56ab55aaa20b31e2b5563955aad56aa077a13e7cac4eb7e68ad39ae6aa8c52d56ab31492e2ab04aad567555422de8ed076b4e194e9dae9af125228c5551280dd1ac045898a652) else (if page < 3 then 0x23d2cf30e4b25d8a8f9b0114125a02d9cee43d961a355aab06aa709e555c46f17555cb332691aaa81aa84eaaa996556aa4aa7cca7355aad56aa4eaace13155aad54aac24e3ad9b55 else (if page < 4 then 0xaad56ab55aad56ab55aad56ab556dd56ab55aa9caaa5c8dd56aa9eaad55f817aad56ab000eb5aab07aad5457558155556c90686aaa60319de341832d54195588d54f07da4b3e3155 else 0xaad54bd559ad56ab55934a29955aad56ab55aad56ab55aad554c82030fe0c2210d56ab55aad56aa3eaabc88955aad56ab55aad56ab55aad568c5baad54fcb1083baab5534d56ab55))) else (if page < 7 then (if page < 6 then 0xaad56aa1578556aa1faab852955aad543234aab52ab55aa84aab52a522a915596c66aaff93c4eab552b992ab55180d81f55aad55df55aad54775580d55c693aad56ab55aad56ab55 else 0xaad56ab551ed56ab55aad56ab55aad56ab55aabfaab5595241b955045566f55aab6aab5592556ab55aa9aaab5501126ab55aad12aa39aa88eab508ed56ab55aad54228533556aacc) else (if page < 8 then 0xaad5685558b556ab55aad56ab55aad56ab55aad56ab55aad56aaf6aa9b9f355aad56ab55aad56ab5550d56ab55aad56ab55aad55bc87aad56aa1baad552355aab39d00510556ab55 else (if page < 9 then 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab5547554bb552fa8aab55aad56aa09aad56aa2caad56ab55aad56ab5569356aa74aa8c6aa89a0cc02955aad56ab55 else 0x17d56ab55aad56ab55aaacaab55aad56ab55aa8f05b55aad56ab55aad552b55aad56ab55aad56aa83a2d56455585d56ab55aabf5ef5514556ab55aad56ab55aad55b15555556ab55)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x91a66ab557ad56ab55aabccd755aad56aa86aad56ab20aad56aaaeaad543d55aad56ab55aad56ab558fd56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56aa0b3ad56ab55 else 0xaad56ab55aad565f55aad56ab55aad56ab558832eab55aad56ab55aad56ab55aad56ab55aa83aab55aad56ab55aad56ab55aad56ab55aad56aa67aad560b55aad54395576186ab55) else (if page < 13 then 0x5f556ab55aad52ab55aad56ab55aad56ab55aad558755aaafeab55aad56ab55aad56ab55aad549755aad56ab55aad56ab55aac56ab55aad56ab55aad56ab55aad56ab55aab1aab55 else (if page < 14 then 0xaad56ab55aad56ab55aad559555aad56ab55aad557955aad56ab55aad56ab55aad56ab555ed56ab3daad56ab5597556ab55aad54a355aad56ab55aad56ab55aad56ab55aad56ab55 else 0xaad56ab55aad56ab55aad56ab55aabe08555aad56ab557d312ab55aaac2ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad36ab55aad56ab55))) else (if page < 17 then (if page < 16 then 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aaca55e41aad56ab55aad564355aad56ab55 else 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55) else (if page < 18 then 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab53aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aac5eab55aad56ab55aad56ab556cd56ab55 else (if page < 19 then 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55 else 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55 else 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55) else (if page < 23 then 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55 else (if page < 24 then 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55 else 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55))) else (if page < 27 then (if page < 26 then 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55 else 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55) else (if page < 28 then 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55 else (if page < 29 then 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55 else 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55 else 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55) else (if page < 33 then 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55 else (if page < 34 then 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55 else 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55))) else (if page < 37 then (if page < 36 then 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55 else 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55) else (if page < 38 then 0xaad56ab55aad56ab55aaa7eab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55 else (if page < 39 then 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55 else 0xaad56ab55aad56ab55aad56ab55aad56ab55aad56ab55))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x3780bc05600faf01780ac04fbc05e02b013ca4223720a901c80a6500a801c00c00520260120022500a803400c00520260120022500a803400e00600290120022a40d2039014d480e4052009a901c80c4053520390148096a4072029013d380dc04e007a7017809c00fb80bc04e007dc052027003de029013801e400a0030010004201e00e0062840c2021008e101080640238404201d008e1010807c02319088c600b0038010006402c014004460130038010006402c014004460130058010006402c0140044c81640720199902c80640133203901080666407201900acc8084032015b202100c80566407201900bd701b805c00f5c03e017003ca815406a0159502a805400b2a03500a8016a80d402a005aa03500e8056a80d4032015aa01900a8017500c805400b42091010804620050018008002200e00600222009002800c002200e00600222009002800c0040011006002244062021008c88084022009a204f008803e780bc03e00f8f017803c00f3c05e00f003cf017804401f7807c02200f9e011007801ef008803c00f24032009002c9008802400b24052009003c9008802400f48044012007c8044012007,0xd7a0d4c0d1d0cef0cd90caa0c460be20b7e0b4f0b200af10ac20a930a640a350a0809db09ae094a091b08ed08bf0891087b081707b3074f072006f106c2069306640636060705d905ab057c054d051e04f004c2049404660439040a03a6034202de02af02800252022401f501c70199016c013e011100e300b500870059002c0000) else (0xae049023801f3815c092047c7027812408f3c092047003d7027812408f740aa04d022e2815408a005aa04d02280172815409a045c5024811400b94092045002e28154092045aa04902280171409a049022cd024811400b5409a049022cfc2733f099cfc2433e05f01f808003f01d00d803d7e07f01f80befc0fe03f01bff01f80dc05ff80dc05e01f9c02e00f004001c80d8050018b903c80e4053e407202900cdc81e4072035f203901a8067c80e406a029e406a02900cdc81e4072037b901c80dc033e4072037014f20370148067c80e406e035e406e03500cf203701a80a66c0b603b00e006e032013005a6c0b603b00f806e032013005adc0ee03901bf701c80dc04fc80dc04e017b701f80e406fdc07e03901bcd4223e40ea03901acd016807401e00d406402400a4d016807401e00e006a02400a5a81d4072035b501c80d402bd407203500af501c80d404bc80d404a015e406e035019f603701a80ce5e1119701b807c03001780a804c00e9702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc04c00ede03f017803f780bc04e00f,0xd600d320d040cd50ca70c790c4b0c1c0bee0bc00b910b630b340b060ad70aa90a7b0a650a4f0a3909d509a609770949091c08b80889085b082c07fe07d007a307740745071706ea06bc068f066205fe059a056b053d051004e104b3049d046f040b03a703780349031b02ed02c002930266025001ec0188012400c0005c002e0000)) else (if page < 3 then (0x1c40c2051024e8814409a011e20510268047440c2051026e10288134023c40c2051026d10268124023840a204d024e8814409e011e205102780470814409e011e2061028813e8813c092011e205102781270814409e049a204f02680478814409e04da204f02681269e14da785269e135a784be9e111a703380dc05e028013c094046a703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ecf037817c09fbc09e047007e7813c09600fde04f025803f7817c09e04bde04f025811ef813c096047a685269a137a684d69a129a684469806c02e014009a04a0220032980cc036014009a04a0220032980cc03601700a004d0250032980cc03601700a004d022003296139cd0658134097ac09e04d025db02781340974909ad2425f49094d24223840b2051024d200d0058028012408c04400452019006802c0140092046022520190058028012408c044004520190068028012408c04400452019006802c014009204600452019006802c0140092044004648164092009b20490238026b813c08e007c7024811c00f9c092047003e3815c092047,0xd150ce70cb80c8a0c5b0c2d0bff0bd10ba30b740b460b180aea0abc0a8e0a600a320a0409d609c009aa0994097e0968090408a0083c07d807a9077b074c071e06f006c20694067e06680652063c062605c2055e04fa049604800451042303f503df03c903b3039d036f030b02a7024301df017b011700e800ba008c005d002f0000) else (if page < 4 then (0xfe06102f815f0817c0ae04ffe06102f816f0817c0b604fc205f02d815f740fa05d02aee81740aa04ddd03e81840bbf40c205d00eee81840ba04dfa06102e8137740c205d02ae102e815403bf40c205d02ae102e815409bf40c205d02de102e816c0ab590a3d601b007803001640ac05400c6c8164092019d903c8164093e40b204900cec81e40c2059d90308164093840b204900cf90308164093640aa04900cf902c8154093e40c205902ae102c8154093b207902c815ec815c092019f205902b8127c81840b2057c205902b8127c81640ae055b205702a8126ae149ab03580ec05802b814808c016ab03580ec05e02c015c08c016ee05f02b811fb815c0a6017ee057029811ef815c0a6017ee05f02b814eaa14daa8526aa12faa8446a807402e01600aa0520220052a80d403a01700b00550290112a80d403a01700b00550290052a80d403a01600aa0520220052a80d403a01700b00550220052e81640aa015ea05d02c8156c81540a6015ea05902a814ed815c0aa053d10388144023c40c2051008f10288124023a2061028812708144092011,0xcac0c7e0c500c220bf40bc60b970b680b390b0b0adc0aae0a7f0a510a2309f509c709990983091f08f008c1089308640835080707d907ab077d074f072106f206c406960668063a060c05de05c80564050004d204a404760448041a040403ee03d803c2035e02fa0296023201ce01a001720144011600e800b9008b005d002e0000) else (0x2e2135b884bee2129b88446e008003881b80d806802800c2e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40d806802800c2040e206f034f883bc0e206f8103f81c40dffc0de04f017f781c40de02fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f033813ff81c40de067e206f035813e040f2071034f481e40d2049f206902480a7881a4092029f20710348127881a40ca049e20690338126c2157b08556c214db08526c2135b084bec2129b08446020e10408186c008003081780b80580280082c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b8058028008384102061010f081840b2021e104081840b3c206102e8086040c205d010f081840ba0598103081740b3c206102f80870817c0ba059af854f841be06102fd781bc07e030017c0b405600f6f81fc0be04fdf02f815c09fbe07f030817f7c0c205f027e102f813c03ffc0c205f027ef81840be057,0xd1e0d080cf20cdc0cc60c620bfe0b9a0b360ad20aa30a740a450a1709e809b9098b095c092e090008d208a408760847081807ea07bc078e07600732071c070606f006da06c406ae06980682065205ee058a052604c2045e03fa039603670338030902da02ab027c024d021e01f001da01ab0147011800e900ba008b005d002f0000)))) else (if page < 7 then (if page < 6 then (0x3fc0fe07702fff81fc0ee06ffe077037817ffc0fe07b02fff81fc0f6077be85c6fa161be8536fa149be84befa119be8446f80fc04001f40f407403600f2f80fc04001f40f406c02e00f2f6153fb03e81ec077790b8de42c3790abde42ab790a7de429b790a4de426f7909ade425f79088de01f008003c81d80e806802c5e01f007903b01d00d005801c5e01f008003c81d00d005801c7c81e40b2039f903c81a4073f208103c80e7e410207902cc081e40b20398103c81dc0737709cdd81ec07803b81c80cc05601b7b81dc0ae037f703f81dc06fee07903b80dfc81dc0ae037f207703380dfc81dc0ce057fe07903b80dff81e40ee057f207703980dfd40ea05501afa81f40ea035fa07502a80d7e81d40ca035f503c81d406be40ea05501afa81f40f2075fa07903a80d7e81e40ea055fa07503980d6e2161b8855ee2155b8853ee214db88526e2137,0xa4e0a1f09f009c209930964094e09380922090c08f608e008ca0866080207ec07bd07a70791077b0765074f07390723070d06f706e106cb06670603059f05700541051204e304b40485046f040b03dc03ad037e0350032202f402c60298026a023b020c01de01b001810153012400f600c8009a0084006e00580042002c00160000) else (0xb704c825c10fae09f04c825edc13e09904bcf826412e087d505a825410baa09904a8056d413209500aea82d41320959904a821402baa09904a8216d4132095042ce826412a015d504e826412b3a09904a8217401600a00488238118088b0050024411c08c0440043401600910470230110010d0058028012208e0460043401600a00488230110010d10508244023620a1048804684122089008e8824411a011a10488234023a20a1048823744142091047e8824411e08dcf057827c11f9e0af047821ebc13e08f043e7824411e00fcf057824411f9e09f048823ebc13e091047c8823c10e00fcf048823c10f5e091047821e7c12208f043c04102071030c04102079030c04102079038c081e40e20618082040fa0618082040fa0718103e81c40c30104081f40f30207d03c8186040fa079038c0410207f030c0410207f038c081fc0e20618082040fe0798103f81e40c30207f03c81c6040fe07d030c081fc0fa0718103f81f40f37f0b8df81fc08003f81e80ec06e02f5f81fc08003f81e80ec06e01f7f81fc0be03fff03f81bc0bffc0de05f01fff81fc0ee03f,0xcdc0cad0c7e0c4f0c200bf10bc20b930b640b350b060ad70aa80a790a4a09f4099e094808f2089c086d083e080f07e007b107820753072406f506c6069706680639060a05db05ac057d054e051f04ef04bf048f04600430040003d103a103720343031302e302b402840255022601f701c801990183011f00bb008c005d002f0000)) else (if page < 8 then (0xf705b829c06f6e0a704b80dfdc16e0a704bdf82dc14e037bf05b829c12fee0b7059829efc16e0b3053de02e016a0b20520250069e80bc05c02d414809401a7982ec16e0b3ee05f02c015e0aa053023bb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eef057829c05f5e0a704780bfbc15e0a7047df82bc14e02fbf057829c11f7e0af055829fe41d20b9054dc02c01520a60520220051d00b805802a41480880147482e4152029e9054829c053d20b9054829ea414e0a5014f482a414e0a5a9053821c04fce0a9053821edc1520a7013db82a414e087af054829c04f5e0a9053821edc15e0a9053f0030014209e04e0240041c20a1048808784142099010d08264122021e10508264123c20a104e82668413a099048f0828413e099a104f8264123b00b8050026412c0940445c028013209604a0220031b00a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c5c8284132089d9050826412bb209904b8066e414209904bec826412e095a104c825c12bae097043805f5c16e097043eb827c12e087d704c825c02f6e09904b805f5c16e09904beb826412e087,0xe300e010dd20da30d740d450d160ce70c910c3b0c0c0bb60b600b0a0ab40a850a560a2709f809c9099a096b091508bf089008610832080307d407a507760747071806e906ba068b0635060605d705a80579054a051b04ec04bd0467041103bb0365030f02b902630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 9 then (0x1d60cf065812f6c19e0cb025f5833419604beb06d83341979e0cd065812fac19e0cd065ed833c19a0cbe806c03401920c60620223601a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e906c8324093d20d10648127a41b20d1064f4832418a049d90648314093d20d90648317a41920c7024ec832418e049d1064831c093d20d1064831f5c18e087023f3835c18e087cf063821c08fce0cf063821f5c19e0c7043e7832418e087d7067832418fca0d506282173418a085022f2833418a085d5066831408baa0cd0628217341920c5042ea83341920c5c005f82e816c0ae04f00fbf81800bf05d02b813c03efe06002fc16c0ae04f00fbfc17e0af01fdf82bc13e03fff05f82bc13ffe0bf05b80fefc16e09f01fff82fc16e09fbf05b82bc07ffe0bf05b82bffc17e0bb057ff82fc1760b7f905c8264073f20b905480e6e415209901cfc82e4152099f905c82d4133f20b905a82a6e416a0a904cdc82dc132039f905c82dc133f20b905b82a6e416e0a904cff83dc17e0b7f605f02e016e0b205300dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036,0xd6d0d3e0d0f0ce00cb10c820c530c240bce0b780b220acc0a9d0a6e0a3f0a1009e109b209830954092508f608c708980869083a080b07dc07ad077e074f072006f106c206930664060e05b805620533050404d504a604770448041903ea03bb038c035d032e02ff02d002a102720243021401e501b601870158010200ac00560000) else (0x3d41ba0d5062fa83641aa0c5f506e83641abea0d50698257541a60c504afa83541a60c5f506c83541a7e60d7069814f6c1ae0d3029f9836c1ae0d3d706a834c0a7e60d706a834f6c1ae0d5069f803801a20ce06603200a1c00d106703301900900287803801a20cc06402400a1e20e10688247c41a20c9048f08344192091f10708344193e20d10668247841a20cd048f883841a20cdd10668324123c20d10668327c41a20cf048f0834419e091f1070834419fa20cf0648247c41a20cf064f0834419e0c9d10678334123e20d10678337841a20cf066e8833c19a0c9ee06f034019e0ca063013b781a00cf065031811c04eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bb81bc0cf065031811c04eef067823c09fbe0cf047813fbc1be0cf047f7833c18e08fdf067831c11f9e0cb047813fbc19e0cb047ef833c19608fcf065831c11fde0cf065831f7c19e0cb063f7834419e04fdf068833c09fa20cf063813f4419e0cb027ef834419e0cbe106e834419bd80dc06803341940c404676034019a0ca0620230099d80dc068033419408c02676037019a0ca0620230099d80dc068033418808c02676837419a0cb,0xde20db30d840d550d260cf70cc80c990c6a0c3b0c0c0bdd0bae0b7f0b290ad30a7d0a4e0a1f09f009c1099209630934090508d608a708780849081a07eb07bc078d075e072f070006aa065405fe05a8055204fc04cd049e046f0440041103e203b303840355032602f702c80299026a023b020c01dd0187013100db0085002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x1c20df06e8347fc1be0cf02fff837c1ae05fff06f835c13fbe0d7067817f7c1ae0cf04fff837c1ae0cfff06f836c19ffe0df06d835ffc1c20df02fff83841be09fff070837c19fc20df06b817ffc1c20df06bf0837c1ae0cffc07003741b40d404e0173f41ba0cd02efe837419a09dfd06e83540bbfa0dd06a8277741aa0cd02efe83741aa0cdfd07083740bbfa0e106e8277841ba0cd02efe83841ba0cde106e83540bbfa0e106e8357841ba0d5066fe83741b60cdfd06e836c1abba0db06a8337841ba0db066fc03801b20d606a03200b1f20d904c8167e41b20c904cf08364132059f90708364133c20d90648267e41b20d504cec8354192099e106c8354133f20d906b8167e41b20d704cec835c192099e106c835c133f20e106c835f641ae0d504cfb03781b00d706903180adec0de06c035c1a409602b7b03601ae0d206302580adec0de06c035c18c09602b7b03781ae0d206302580adee0df06b825f641ae0c702bef83641ae0c7d906b834c18fe80dc06c03541a40c402a7a03701b00d506902500a9e80dc06a834818809402a7a03701b00d506202500a9ea0d50628257d41ba0d504aee835418a095,0xd6d0d3e0d0f0ce00cb10c820c530c240bf50bc60b970b680b390b0a0adb0aac0a560a2709f809c9099a096b093c090d08de08af08800851082207f307c407950766073706e106b206830654062505f605c705980569053a050b04dc04ad047e044f03f903a3034d02f702a102720243021401e5018f013900e3008d005e002f0000) else (0xf107483440e30107883a40e3e20ef07481c6020f107783a7c01de0ea073033815c06eef06782bc0dffe0ef05781bffc1de0cf037ff83bc19e0afef075833c0dfde0eb06782bffc1de0eb037ff83bc1d60afff07783ac19ffe0f107782bffc1e20ef067f883bc1ce0cff107783ac19ffe0f107783ae020f907883a7e01e00e90730390190068f907482a40d3f20e906482a7c41d20a9034f883a41920a9f907883a40d3f20f107482a7e41e20e9064f483941920a9f90748394153f20e90728327c41d20e5054fc83c41d20e5e90738324153f20e907382a7e41d20e7064f883a41ce0a9f907883a41cf0007083781b80d80680282000e106f03701b00d00307083781b80d806802800c10007083781b80d80500182000e106f03601a00a00304001c20dc06c0340140060808384142061e106882840c30107083440c3010708344143c20d90508187841b20d1030f083741420618083841ba0618083841ba0a1e106e83440c3c20dd06c8187841be0a1030c041c20df030c041c20df050f0837c1a20618083841be0d1e106f83640c3c20df06c8287841be0dd030f0837c1ba0a1,0xd080cd90ca90c7a0c4a0bf40bc50b960b670b380b090ada0aab0a7c0a4d0a1e09ef09c009910962093208dc08ad087e084f082007f107c2079307640735070606d706a80679064a061b05ec05bd0566050f04b90462040b03b403840355032502f502c6029702680238020801d901aa017b014b011b00ec00bc008d005e002f0000)) else (if page < 13 then (0xff07d83dc1bf0107f837c17f0107f83bc1bf0007e83e81e80ec05e01f2000fd07d03b01b80bc03e7e83e81e80ec06e02f00f90007e83d01d80dc05e01f3f41ea0dd05ec041fa0dd05ec041fa0ed06ec041fa0f505ec041fa0f506efe83ec1ba0bdfd07d83d417b0107f83f41f7fe0fb06d81effc1f60eb03dff83ec1e607bfd07d82ec0f7fe0fd07d836ffc1fa0fb075c001f20f607a03a01b00788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f10107c83a41b3f20f507481e7e41ea0e905cfc83d41d20d9f907b83a41730107c83dc1d3f20f707a8367e41ee0f5074ff83dc16e077ff07b835c0effe0f706b82dffc1ee0e706bfb83cc1ae0b7ff07b83cc16ffe0f7079835fe41ee0d703bfc83dc1ae0b7ff07c83dc16ffe0f907b835ffc1f20f7073fc83dc1e60b7f907b83cc1affe0f907b83cfe01ea0f20720350168074fc07a83c81c80d405a01d3f41ea0d505afe83d41ca0b5f907a83540ebf20f506a82d7f41f20f503afe83e41ea0b5fd07c83d41abfa0f907a8397e41ea0f306ac001e20ee07603a0160070f107703b01d00d005801c2000f107703b01a00b00387883a4162071,0xdf40dc50d950d650d0e0cb70c610c0a0bdb0bab0b7b0b4b0b1b0aec0abd0a8d0a5e0a2f0a0009d109a20973091c08c5086f081807c1079107620733070406d506a506760647061805e905ba058b055c052d04fe04cf04a004710442041303e403b50386033002da02ab027c024d021e01ef01c001910162013300dc0086002f0000) else (if page < 14 then (0x39604ae483238e0c6e3811b8a0c4e2811382040df82fb7e03edc82e372038db82db6e036da82d3660b2d782bb5e02ed480a34e0a6d3809b420a0d0808332018cb825b2e016ca82532a014c8824322010c7823b1e00ec48222000ff07f03f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d706a034c1a00cc06583281900c70622020fe07e03e01e00c00404041fc0fc07803801800808083f01f00f007003001010107c83841030107c83c41030107c83c41c30107e83e41030107e83e41c30107e83e41e30107f83841030107f83c41030107f83c41c30107f83e41030107f83e41c30107f83e41e30107f83f41c30107f83f41e30107f83f41f30007f83e81ec0ee06f02fa000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fdfe0df05f81fffc1de0df05fff83ec1be0bf,0x1162114c11361120110a10f410de10c810b2109c10861070105a1044102e101810020fec0fd60fc00faa0f940f7e0f680f520f3c0f260f100efa0ee40ece0eb80ea20caa0ab208ba06c2066b061405bd058d055d052d04fd04cd049d046d043d040d03dd03ad037d034d031d02ed0296023f01e80191013a00e3008d005e002f0000) else (0x7e83c412207d0388047dc1e209103b81c4023fe0e104881fc0c2011f107082440e2061008f8837412207102e8047c41a6091038814c02301066824410204d008fe833412207d0268047c419a0910388134023c20cd048818409a011d506682440aa04d008e7833412204f0268047bc1920910378124023aa0c90488154092011d306482440a6049008e6832412204d0248047c418e091038811c023fe0b704881fc06e011fd05b82440fa037008f082dc12206101b8047bc15209103780a4023ba0a90488174052011c90548244092029008e382a4122047014804784132091030806402392097048812402e011c9054823c092029007d4826411e02900c803e01080402080ff83fbfe07efe83f3fa07cfd83ebf20f8fc81e3ee0f6fb81dbea0f4fa81d3e20f0f881c3de0eef481a3c20e0f08183be0deee8373ba05cec8363b2058eb815baa0d4ea8153a60d2e9814ba20d0e881439e0cee7813b9a0cce68133960ca,0xb170ace0a850a3c09f309aa0961091708ce0885083c07f307aa0761071806cf0686063d05f405ab0562051904d00487043e03f503ac0363031a030302ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000)))) else (if page < 17 then (if page < 16 then (0x85002f002f02377eee36dec4358ff03000fc040fc06001f0081f00c003c0103c01800700207003000c0040d60600158081a80c002a01033818004e020660300098040c80600120081860c002060010c081800b602000db0016804001a6002b808002ec00540100051800a302060010004780098020006300126040c004801000218008b020600100017fa0f707081f40ee061fd07883840fa071030fc83c41c20790388187c41c20d503881840abfa0e106981f40c2053fd078833c0fa071027fe838419a07d0308137d41c20cd03a818409be20e106681c40c204def07083340de061026f4838419a0690308137841aa0cd030815409be20e106481c40c2049f706a83240ee055024f083341920610268127c41c20c7038818408fc20cd063818409a047e106682e40c204d01cea832416605502480cf2c17e0b302580fc067ee0cf05781dc09e02ff907882a40f2071014f8832415207102480a7541920a902a81240530105a82a4102035014e482d415204901a80a7c41660a903880cc053e20e105381c40c2027e1066829c0c204d013f083341320610268067c415209903880a4033a60a904c814c052019c9054826409202900ce382a41320470148067c415209703880a402f920a904b8124052017,0xe900e7b0e6b0e530e3b0e230df40dc50d960d670d380d090cda0cab0c7c0c4d0c2b0c090bda0bab0b7c0b4d0b2b0b090ada0ab80a890a670a4509fc09b3096a092108d8088f084607fd07b4076b072206d90690064705fe05b5056c052304da0491044803ff03b6036d032302da0291024801ff01b6016d012400db009200490000) else (0x1ac0cfec0be05bbe05b029dd02d812fe80f406be80d403be80ec06bf80ec057c4062011e2031014e2029008f101880bf10178047101780a7b40db62031da00dda03df401bb404b280371006fa031c404bb405758037d015d6025ab015eb01780afb01780ae9404ba809400b4809400ba80a404b7c07e01fbe02100fc201f007dd0108076100e80376c0b77603b9d00ec680366807401b3401a005e803400b3402200d8803400b1c04e0078e00f003ce00f003dc01e0078e009003ce009003dc012007f004801e2809400b1402a0058a00d002c50048016a009002e802400b0e007,0x70506f106d006af068e066d064d062d060d05ec05cb05ab058a056a054a05350520050c04f804e504d104be04ab049804850471045e044b04380423040203e203cd03ad038d036d034c032b030b02ea02ca02b502a0028b027602550234021501f401d501b40193017301540133011300f400d600b5009400730052003300150000)) else (if page < 18 then (0x2f4157560a5b1055f582ec157d60af055dd82bc157ca0a5042f282a414b520a5042da82a414bbe09f047ef827c12f7e09f04bcf825c11fbe0a104fdf828413f4209f047d0827c12fba09d04ace825411bba0a104ed0827412bb40ba04f027012408adb05ded827eec13f7609dcd04e82373411a085cd04882367412208d9104682171c14e087c704b821e9c12e087c7047821e9c11e08797047821f1c1120878f044821f1412a085c504682165411a085c205102481140860424382179814c067dc0e6053f6077039fd0368137e81b40cbc40da04dfa071036f10368197e81b40d7c40da06bf606b015fb035812fb819c08fbc0ce027de067023f7037819fcc0e7d606be606b,0x82e0819080407ef07cd07ab0789076707450723070106df06bd069b067906570635061305f105cf05ad058b05690520050b04f604e104cc04aa0488046604440422040003de03bc039a037803560334031202f002ce02ac0263024e022d020c01eb01ca01a90188016701460125010400e300c200a10080005f003e002900140000) else (if page < 19 then (0x4001e20e807083341600709402a00d003801480980117807c02000fe07903a01a006e035dc06803341940c402679834c167f60f3069fb83cc167ea0f3059fa83cc1a7f60f5079fb83d41e7fa0ed066f6839419be20ed066fe83c41dbda0eb066fe83b41d7d60cb055fd83ac197f60ef075fb839c14fde0e7053f4839c14fd20e7063f783a41cfd20e5062fa83a41cbe40ea07303901840a2f3075f9839f9c1cbf60db065fd836c1a7be0db065ef836c1a7ba0db065ee836c1a7be0dd06dfe82f413bfa0bd05afe82f4177760b3055fd82fc1777e0bb055df82ec167e20b1048f882c4153620a9048f882c415f620af048d882bc153d80bc05802a814808ced046f682f6f411bda0a5a5046de8297b41636208dbd058d88297b41575608d,0x8eb0894083d07cc07830761073f071d06fb06d906b7069506730651062f060d05eb05c905a7058505630541051f04fd04db04b904970475042c0417040203ed03cb03a9038703650343032102ff02dd02bb0299027702550233021101ef01cd01ab01890167014500fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x76839c1700a904400a36016a0a004c8258110018ff06f02dc14009f047021fe41e20b50548298111fa0e106f03601a00a00306c03401920c606202a40911007083441920300100044018008c6053025811c088043f883841400910460220021fe0f907a03c41d00b805b81e320120068030815409a0490180080022008a403200d00570280124088008fc072037014df01f808003e81e80e805ccd06002bc12208803881840a2040f907083341800b503e0102c00e004001f40c205e02a8140093fe0f1077830009c040e406a032018a0c20420154093840a9051026412408a044c001c20de06c03341400608003fc1c20d80678334140060be03f010007d03a01b00b800db0038010006102e015c0aa050027f6037019e0cd06202300996007001840b805702a814009e020f781fc0e3fc0f607003601ae0ce063027812c07f02b013ec00e004001f40c205502801240416007002000fe06102b8140092020ee81f40abe80b805a825011a0348003fc1c20d80678264122060c205482881240910450226980cb03601700a004d0220033f41f20f507503981840a2f906b83081700b505102801320920450220031a808403a01700b0055022009002800c0040016000ff07d03d819e0be03f7f83e41ee0c002b0102900c803401840ae0500278124011dc0be057829811c02e8802400a003f018007c02200cd0050024411c0880084001fe0e106c033c14009103061028813209204882281134806401a00ae0550280134092046ff07d83ac13c09c049022b241840a204c8248114089d806b82e0140099048821c0313f03901a80cc064021008aa80d403a01840b00550268110029fa0dd06a82e813c09c049022be41c20b8050026412808800c7f83f41f609e04e0248115f40be05e02ec1640aab0038010006102f01540a0020b883f810007f03b01b80bc03efd070837417409e049022b5016809c04a824810805501ad20190079034015c0a004f0248023841ae0b805b828013208800c6b03380ec06e02f01600ae050027811802c00eb8838010006102f01600a0020,0x17c7177e172816d21689163315dd156c152314cd146a13e0137c134f12f81288123211c11178111510bf106810040fa00f2f0ed90e680e450dae0d3d0ccc0ca90c600bfc0ba60b420aec0a5509be0967091e08ad0864080007b7075306fd068c063605e0057d052604b5045203ef0399035002ec0288023201cf015e00fb00640000)))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then (0x1980c6a0c005d0100075980c6e0c002068a3308308085a20cbe0c20216ee36283680b5b6c1b405adb46b3d6468bc6c60fc6860dc1c5d3c185d1de06d03601ae0d4063030812c09202b014a000f907403841aa0b803c01d7841b80d706783341400990306803081520a205002741220108c02600b003801a8080032011002f083701b00d70678334140060f807803ac1d20c80344001fe0e106e033c19a0a003052019006802c01540a00490088016a80d403e81d00b00550268124029cb0278137a01700a904682200514c06601b00b805502681240239e0c2058028814009204882301140880087c83a019e0cd06483081440990490228091ec0f305c02dc16a0a604b00dbb81600af053029411c02ef9078838419a0a90387f83e41bc0d806b831812c056f9078835419a0c90440122e00f004001f40e206802800c3bc1d80d0067833418808f0460133fc1f20f1074034019e070b803c010007103601a0092030008fa02f016a0a904c8250069ac0d13f80f807803841b80d806803001400800307f83841b80d806802800c1f20d805b82801320880438063b01b80d506803341940c90467c83c41c20dc06c0280122060d0058028012208c0438042f80f907a835410007d0360170079e80bc05c02d415209401a5340d803c01800a804800ca603300b80500268128089700a905302200f2071034ff83f41f40ee070833c16e07ee805c02a414c0880144001fe0e106e035c14009903053019806c02e0134092044008c001fa0e106c034019a0a00307f83841be0ba04e02481150007e83dc1e60ab03e6302dc14c099047022010ffc0f007783a81a20c70377403081700af054828812408a04400a34019e0af04882301100108003f41f40e106682f00f9fe0fb07982781380920454001fa0fa07a03700f9bc0be050027c12c08e,0x14e9149d146b1439140713d513b01398138013681350133813201296123211cf116c10fb1098104f0feb0f7a0f090ee60e9d0e390daf0d250cc20c6c0c230bc00b6a0b060a960a4009cf0979096108d70881081e07bb075807020691063b05e4058d053704d4048b042703c3035f030902bf026902130196014000e9009300490000) else (0x3f41e80d806a831012806102e813710148094046022010b0007f83c41d80e705802a40e1ae0c905c02dc14009904400636603701afa03b01d00e50620292000fd07d03541a609503e5b82c015e0a90520264110028ff05802bc1540a604700bbf41ea0ea07303541840a2ff07e83d01d80dc05e01f35c1920b8050026412208700c6b832414009904a022010e018ed06802801220880086c02dc14009904a02200310007e83b01aa0c505e02540f97807c02000fe07903401840ae038fd07a03b01cc0e406e03081780a204f027012408a03e7e83ec1cc0e4061028813c09c049022bf41f60e607203081660a204f027012408afe0700300102079e006002040fe079f607982dc16a0a604c825806d5406a01d00b805802a802400b0007e83e81d80d505e01f3a01aa0d00648318110048ff07e83c41aa0bc04f027012408a03e4001fe0fa06f035c17c0b703f68b06d016af607203501980c804201157c0e406a0330190084022a981c80d406603201080453903901a80cc064021008a4e0aa03500e805c02b011002ae20e603b01b80d0067023009a2206c01e00c00540240065240d803c01800a804800cb881b007803001500900197104f017807c02000f805801d1104e017007802000e80500197104e017007802000e805001957043011804c016007002000f7d043011804c016007002000f11043011804c016007002000f4f043011804c016007002000f49043011804c016007002000f35043011804c016007002000f2f043011804c016007002000f61043011804c016007002000f71043011804c016007002000f4d0420110048014006002000b110420110048014006002000b490420110048014006002000b550420110048014006002000b790420110048014006002000b290420110048014006002000b190420110048014006002000b610420110048014006002000b710420110048014006002000b748b4e0a204f008803d740b4e0a20115540450210014004aa808a043002800dc0c1d40e607201a80cc064,0x173e16ce1685162115be159b155214fb1498144213ec1396133312d01287123111cd115c10ab102e0fa40f680f2c0ec90e650e0e0db80d3b0cd70cb20c5b0c040bad0b560af20a8e0a3709e00989092508c1085d07f90795073106cd0669060505a1053d04d90475041103ad034902e50281021d01b90155010900d7009800590000)) else (if page < 23 then (0x5f41c008003081700b004f01070033010007d030817809e04d0220080019aa0a404c8230110085022d841f008003c81a00c205701c00df601aa0b5054826412c08800c6b832416e0a6047022010ff40f305f02f01760b70556a830814409904a8248114086e605b02b81500a705100a6980cc036017009e04d0220033341920b504c822010b0007f83e41e80d805b82640f1b00d005a8280132091044021c030010ff07603ac19e0cd05502781380920456a834019a0c90630264110048e806002e014c08802000a2c00e004001840b80580278083e41b00b5050026411008500c6802f41400910440043f41f20b504c8214069de0ec07582f01600a40467f83f41e20cf04881c3e41e40f107503a41840a2c405a8264122088042ff03d81800b805b82b814c09e04b00f806dae0d505c02dc1320940440063d01b80db06c035c1aa09402a6b833c14c096048822010fd00de06c035c1aa0c9063025812a0880438158091fe0fa07603ac1940af0357f83f41f20f407602f013c09c04902280f9fa0f907883a01a00b00384001fe0fe07e83f01f60fa07c03dc1e80f007703b01d60ea07483a01cc0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c8063831005ec7813c05fae0c905c026412808804380629c0ce037017809e04d023003a980cc02e014009a044018ff83c41d80e806802c00e1fe0fd07883bc1cc0e406102d414407cb003800c205702a813c09a020f606f035c192099043815bf41d80bb05802a814808cee06002c01540a6047010005dfc0f80700300103880b504a0244110085fa07703b01d60ca0556d83601ae0d5067831812c056ff07e83c41a00cf05801c3fc1fa0f106802c015e070cf064829812c091044021f1816e0a904c8238110087fd06d02f413c09c049022ac00e004001e40c2057028013c0416007002000f206102a814009a020b805a82c01520a604400a2000ff07e83d01aa0ba04f027012408a03e7f83f41f60e607203081450007f83e41d00d805b82640f1740b605a02cc14409201b80d7fc1f20f707503901840a28003c41d00d005802801220880380042fc0fe04001fc0ec05e02780dc05fae0b8050026412808800c7203501980c806283080aa04d,0x198719231899184317d2176f171916c31660160a15a6155d14f9147c13ff139c134612e2127f123611ed1197114e10f810af10250fc20f5f0f090e650e0f0d850d2f0b440b210abe0a5a0a0309ad093008cc0876082007bd0781073806ef068c063605e0058a053404de046d03fc03a6031b02c5026101fe01a8012a00b900630000) else (if page < 24 then (0x1f20f106803241880990440122aa0228092029005002620090028012406002000880165c11005702400a003e01800bc04c020008803b541880a904c8244110085ff07b03c41c20cf05f01fa000fd07c83841aa0ab03e4001fe0ee06f02f80f207701bd801c007d03c81840b00500268082c00e004001f40c205802801340414806401a00ae055028013c09a049c40588250110085e106682c01400910440042c00e004001e40c205e02e0124023f20c906102f41700a90510248114028c805402601200890046c03081700a705102801320960490228031700b0054829011e0870147902d81680b3051024806e0358003f41f40ec070033017607c030d5404500a402200a004fc83c81d40e906102a41455501520a704500bc04e00af207883a81d20c2054828ac00e004001f40c205702a814009ffe0fd07b03b81bc0be03f5e01f008003c81d80d005801af7037819e0cd063023809d7c07e02000fa06c030815406b7007801f40e20680308140061b00c505c028013208500c6e033c19a0c40558132e00f004001c40dc0680287f83e41e20e806c035c170078f807003501900b8050026412808802c006220090028008002200e0045801c007d03081780b00500104a015006802480dc06a029008ca015007902480d40600290047403081700b005482981480a204c8248115f20dc06a831016a09902a6e836c1b00d706302580ade60be05c02dc14c09601b4e01c00900180087e03b01c00d4068033418809c0460170099fe0f907883a01b00b805b81e3fc1ec0ee075837817c09e04e024811407ee806002e01600a40440100051f40de06e036c1a40caf707a03cc1b80d806a82500a90007c83a01b00d505c01f40ea035f106682801220880085e81fe09e04e024811407e03d81c80d405a01d7c83601aa0c205b828814009904902281100188003fc1fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c80638310052f207883b41cc0c20517c835c17c0b805b8298132036f906c035416a0a004c8220031b00d006102e01600a2050026412409104500600217807c02000f207402b8154070037f1074036019e0c9044021c091d00b805a82c01520a60444d016807d03c80f00700350120053b80fc07203801bc0d40660320138084022,0x1ae91a861a3a19d6193e18e81892183b17d7176616f51684164815f21581150414bb143113db1378130712bb1265120c11b6114510ef108b10350fd10f6d0f170ece0e770e140d8a0d330ccf0c6b0c070b7d0b270ad10a7b0a3f09b5095208c80865081c07b9074806ff066705d003d8038f032c02c9022501b4015100fb008a0000) else (0x10007e83e41ec0d505c02640f1880c2054828813209404902301140858802400c204d0180080022008b805782a414808804380a2900c803401540a00490230023e41920c205782a41440990490228051fe0fb07a83981c80c205102781380920456a83341520990440217fc1f40ec075836c19e0aafd07903b41cc0c20514001fe0fa07b037815e07ed805c026412c08802a805400bf20f507503981aa0c20516783241840b70530288132092047022810ffe0ee05d82c015e08e0177702f817a0af04700bbfc1f40ec075833c19a0bbbb05c02dc16a0a404a00d2f00f804001fc0f2074034015c0ab4c07803300fa0610268110023550220090045013c09203001000440155501140490088028013ec0de06c035c1aa0c505c026412c08802b0063801b00d706a83081800b8051027013209404902401140880100062980f006601f40c205002681100194c06601b00c205502681240232e05701b80da03e01800bc04dd00c205482981480a2049024411402888024009a0490180080022008f605f02e016e0a904c821c06d9e0cd06102a41440a00490244114087fd07d03d01b80b103e7e83e81e80dc05281f3e81dc0ec075833c19a0bbf207503981b80d506803341840a20460133d81bc0d706a831812c056e806102f416e0a905102481140880147d03b81d60ca05ec001c20dc06c033c140060bf03f810007f03b01c40c204f01f7f03c010007f03b01c40d806102780f8061ae0d505c02d414009904b00638181f40ea06a03300d6e206c01e00d406002a0088017e41b80d506102e016a0a2050026412408a02a0063f41ba0cd05d027812408acf06682c0140091044021f5419a0a404c82301100858003f41d80e106a82d40f9fe0fd077038419e0b704f027012408a03f7b02e016e0b204f826411e036d006102bc1440a004902441140880086802c01400910440214021ae0c906102e016e0a2050026412408a00c6603200d806802e01600a004d024804400b4d04a811006a00c004001620090028012406002f008803000f7c07e02000fa079036017006bae0c906102e016a0a2050026412408a00c520190068030815c0a0049004001f4015e0a00488230110087f906482dc140099044021c0315502900c804501a00b0050027813409200a0047e03e010007d03c81d80e806c03401700b003c,0x1aa51a4119c41960190a18a61829179f1756170016b7166015fd15a7151d14c7147e142813d2136112fd127d1231119a10c210510fed0f890f0c0ea80e450dc80d7f0d360ce00c560c000b830b470af00a7f09f50992094608e2083e07e80792073c06e5065b05f8057b0525049b041103ba034902e5025b01ea0194013100970000)))) else (if page < 27 then (if page < 26 then (0x6401a00b00500248110048014006002000b550230098045016007003701a808003200a0044401a00b00500230110050018008002200c004554045012403200a004f603841aa0cd06202440997c07e01f40e206102a80d6e00f004001c40d004f0178046e00e906482a41000710268046e00e906482a410007103601400619a0c906102a4144094049022810b1004801c409a0200088023601700a004c825010e018d7053025811c088043811f2416009104702301100710308147b01b80d5066832412208c02676037c1b60d0067833411804ca804c01a00b003501800a404001900a0023b01d20dc066832411804c024ca410804d0248090028008002fe83e41e20e806c0354170078f207883bc1c80cf061028a000f907403841aa0b504c81e2a80d403a01840b0055026805000bf20f1070832418c08802453019807d030813c09a049002dc01e008003881b00a004f017f4036019a0c90630220091d00d806a82e016a0b0054826411008700c4d016807401e00dc06a02400a4001fa0fa07c83841aa07cf906b82dc1320940440062f41700b00548298110028d006782c012208c044021c0214c06601b00a004d02501240180058003f41e80d506682f00f9e00ec070037019a0c806202401180500267403841b00cf064822010e048a603300fa05c028013408800c8003f41f20e806c035417007888024009a04901800bc022007bc03e0100079034015c09203801bfa02dc16a0b104a00d2aa044012008a02780c004001100600280115008403401100700300148050018008002f0835419a0c90588133f41f20e106a8340140060a403200d0055028013c092008003fe83e41c20d80678334140060f0075039819c0b005782a814c08e03700babc140099048823010e0108003e41e80d806b82dc1320789402a00d003701800a4048008ff07c83601ae0cf06302580add60cf066832411808502652019006802c0140092044003d2019006802c0134092011002cb815c07f02780dc06002f013003a000e106c033c14007d02e81578419a0b0050024411c088d505c028013209604400625c0ae03700f806002f00b801e5204d02480d404801900400163009802a812407002000c8017a01700af0548290110087,0x198f1905186b17d31787173116da1676161215a1153114da1484142e13be135b12f8126e120b11a7114410ee108a10190fc30f5f0efb0ea50e1b0db70d600d0a0cb40c510be00b890aff0a9c0a3809d4097008ff08b60829079f07560700068f062c05a2054c04e80484042103cb036703030292022e01d80182011e00ba00560000) else (0x35c1aa0b805b82801320940446b835417009904a022010e0188003fc1fa0f607703981c80c205f02880fde40f1077839019e0c20510248114084cf06682c012208c044004001fae0c905b82a413208e044021e980cc03e815409a049008ff83f41f40f207583981940c2057828b2012006802c015409a0490180080022008c804801a00b0055028013409203000880380119809003e815409a0490180080022008e806102e01520a2050024812208a0140042a80d403e81e40b00550268124029aa0bc05c02d410a07501a7f03c01de0e6067032c0ddf00f004001fc0fa07903881a00ae05501800bffc1fa0e106c035c1aa0a00307f83f41c20de06c0354140060a403200d005802a813409201100470833c1840b005102801240910450220021fe0fd07703981c80e1067830816e0a203f5c01e008003881b809a030008ca015007102480e00600290120067fc1f20e807082dc1320788003f41f20e106a82c40f9fe0f9070836019e0cd0500182e20d603b01780b0057029005b8012008003c81840ae05002780c005e0200088033d81bc0d806b83081700b7051028013209204501580317007802000e206802680c00230007f83841b00cf06482800c1fe0fd07c83601920b505481e38181e40ea06a03300d7fc1fa0e10678334140060f005702000e206e02800f807a02f0137c835416a0b204c80d3f41ea07903af802400e2068028013c09a02f0100047c01c008003c81c40d806102e01600a00300148083f41ba06102eff83e41e20d805c02dc152078f007002000e206803081600aa04d0180083fc1f20f40740360170078ff07c82f81700b7054826410e036bc03e00fa07903401840b003801adf01f807d03c818409a035b803c00f207103601840a0030014e382d815c0a7051009b541920a904c82301100858003fc1fa0f107603a41cc0d506102f01520a203e6702fc14e08f045021801dd80e106c833418808c0308132900c803401840aa04d0248022000fd07a037016207cb803c00f207103081340537007801f40e206803080c0023d20d4064031418408402a8127e41d00b005482981480990446802bc12208c044021c0217007802000e20680308134061fe0fd07c83c81cc0e406102d414407ccd06482c01400910440042e00f003f81c40d806102780c3f41c20d0066831011804c,0x1a9e1a3b19d8194d18d0186d180a17b3173616ac16151598150e149d144713f1135a12f7129412231199110f10ab103a0fe40f8d0f2a0ec60e220d710d0d0ca90c460bfa0ba40b270ade0aaf0a32098e095f08fc0872081c07ac073b06e40673062a05d4052f04d90476041203c80371030d02aa024701f1018d011000ba00560000)) else (if page < 28 then (0x78032012008003881a00b004902200bc022007ec070836c19e0cd04601322206802c01400920460220023c012008003881a00a004f01800bc02200c0047b82dc0f2077e906b03381900c70610127c0120079038814009e04d0178080023c20c9054826412208e0440216980c906282140e205c02a8134023fe0fd07583981c80cf06683241840ba051027812408a0267083681740a104c8248115d20c9054824010007102680c00400110075c01e007d03c81c40d005001870832415209904882381180888083fc1a00cf065031811c04eff07e83d01d80bc03081740abf00e004001fc0f206803081600ae04d01a8083fc1dc0d7068033c18c08e0277e03c010007d03a01c40d005c02800f00612e05701fc06002f015009801dec0f305f02e016e0b504b00db901a80cc064031418404d024fc03801a80c805c02641280880308160042011ff06f81840bf55019009004502180d00580280124088030017808002200aeb066832c18004e0205c02d414009904b02200aa015002e401a00b005502681240600200088038011700a004c825011005700c005c00f800860420103581900c7061029c10c057024d7025c12008f045021805e011b8824009a04901800bc0220078802400da05002480c005e011003e782dc152099044021c08e00fe106c02e016e09f04c8250111e009004001c40d004d0100044011fa0f305c02dc16a0a404a4041f00f00708300103f00f006001a40920408802400e204d018008002200ebc03e010007f03c81d00d0057024ff83cc16e0b5053026412c036fe07803981bc0d0067831815c08e037013a200e1050826409a0490180044011f00f004001fc0f207403881a00ae05502800bfc81d40e906483081520a28803841800a104c8248114050024810006002f008d7e2aa824af605a01d007803800a9f816807401e00e002b901a80cc06402d010807402200f0070015aa0cd05a8264110085ec06e034019a0890428133fc1a00af053028012208804380ba980cc036014009a0440108077b01b60d0067833418808c0264001fa0f906a833417807c8003fc1f40f907703a81c80de06102880fd0007e83e81e80f207303701840bc0517f83f41f20d505c02dc1320788003fc1f40f907482e014009f04c823c11007e00c5c41a807402e01600aa05200a7b03781b60d806b835412c056,0x1ac71a3019da197618df18b0185a17dd177a1709164b15f5156b150714a4144013dd134612e3125911f51192112f109810690fa80f5f0eef0e650df50dc60d630d000c9c0c2b0bc80b650af50a9f0a550a0c09a8093708d4084a07d9074206ec0647062205d8058e050504bc046603f60392032f02d8024d01cf016c00c700630000) else (if page < 29 then (0xaa80c804802280d0055028013c0920300100044014008003f802b812008003881b00a004f01b80bc022008ff07c83841b80d806783340c14907802b80e206e034014006e030017803a5c0ae03701b406e030017803a000ff07e83ec1c20dc06802701320920450182920ae03700c005e0260070036920ae03700c005e02a013003b981800b6057029c10c04001bf203501980c80628308093e00c804001e40e206802a81340920110046402180d0055027812404c016008802000f8009904b810006e017d606383000920470207c03c010007f03c81d00e206c03400e006e030017fc03c010007f03c81c40d005802800e006e02fb8050026412c08803c8164093d20e7053025811c088043ff83f41c20dc0678334132060ff07e83841b80d006782640c1980c803e81a00aa04d0248118022008f907982dc16a0a604c825806d5501900b504c825411406802c01400920440120030014008a403200b0055028013409204600478038010007f03881a00c2055028013c0417107002000c205e02a8140041c20cd054828012208e0447c839c1700b70548220051fe0f906b833c18c0b704c815b58180049023810000f6007001fc0fa06102b8140092020a603300e205c02a8134092011c804801a00b005502801240600200088017e41e20b5054821c051ec0e106c035c19e09602b011f0016e0a904c822010e04702000bc02200fe0064024010006803081700b00500248080022008003f0035012008003a01840b805802a81400600200088016200e105082640a003000880300119008603401600a0049023009802c00e004001f541800b805b826412808803c8164092040d506002e016e09904a02200ac04000c7f83781b00d706302dc1320568803c41c209904402140a00300100044018008da05b82c015e0aa053027012408e04500baf00f807b82dc10007903a01a00b15408003f41f40ec070835017807902a8134092014bc05a82a413209403c81d40ab800a90538210080036a703380fe06e02b814009e0490076402180d005802b812408802600b00380100078003b01c20db068033413208c0300132000e106f03701a00990305c41f808003e81e40d805c01af802b8120080038814009e02f0130080023c20b805b827c13209404400639c1920b805b82a4110028ff07d03b01d60cf06682aa000fd07d038419a0bc03081373c1920b7053026412408a043803fc012008003881a00a004f01780800220089003401600a004d02481180880300178044010007fd07083341800a003f018009c040c0054826412808502a812408a040,0x1d841cc31c2c1bc91b3e1ada1a4219de197a191718c1183717ad1764171b167715e0157d152714c4146113e4138112c0124f11c51161110b10b5105210090f980f340eaa0e610dfe0d740cc30c120ba10b0a0a800a0309a00908087e080d0768070506bc064b05b4053604df047b03f1038e033802e2027e020e018400e000700000) else (0xfd07d03d01d80bc03e01840ba055fd07b83b41cc0c2059828bc01c008003e81c40d006102c01540a00300107482a40e2069a483c012008003881a00a00200088022aa03c019008a04001c40d00580280134092044008802bc019008003881a00b004d024804400be00e004802000e206803081700b00500100044011e009004001c40d805002780bc02200c0045540a68228108044012005001800a0047583341780b0057829011910048014009203001780ac022007a603300b804f026811007b55012208f045013c01e00ae006602000d806102a814009a0490100017c01c008003f81c40d006102c014009e020f406e036c1ae0d504c82500a96007002000c205b02c01540a004ffd076034019e0cd05d02781380920460228099c00cc03e81e40c204d024808000b7a0af03e81bc07e03d81c80d405f02d015809df407b03901a80be05a01f8070015fa0f406d83601ae0d504a01529c0ce03701840ae050027812401df40f607a03cc1a40b2f807002000fe07903a01a00c205c02c015c0aa020f806b02000fe07903b01d00d005e02c015c0aa04600b5801c00d606002000f2061028013c080020e006402000fa06803081540a0049022008000f6106401a00b0050024811000fe20cd058024411c08800852019008803401600a0049022010805002200c0040014004c005701c4080031cd06482c012208e0440042980cc03781b00a004f026811c08800cb882b80dc03e01800bc04c00ed806102dc16a0a905102801320920450220031c20cd05482641220880087083341520a004882200211007883841840a204c824811408502681240600200088022980cc03e81540a004d0248033fc1fa0f407883981c80c205e02880f9540a4035019005f02e01600ae05502801240880140047f830017e0ba05b02b813c04001bc001fe0fa07b03b813e07efe07802b810007f03881840ae05001b80c005e026f007002000fe07103401840b8058028013ff81e00c004001a00c2057028010006e02ffd07b03b81bc0c005f01f80817807c02000f2074034016006ffe0fd075833c19a0aafe07802b810007f03b01c40bc05001f00c005e026d506482e016a0a004c8220031f20d505c02d414009904b02235c19e0a604c8238110087ff077035c19e0cd063023809da80cc036016c0b005702a814009a04400a0033c019008003c81c40aa04d0248044011fe0f1070833c19a0c6047013afc0fe04001fc0ec07102b813c07d4c06601b00b6055026812402348064015c0aa0500278124088008b805782a414c0a404400a3fc1f20e807083601700ae05382180f0026,0x1dbc1d4c1cf61c5f1c301bb21afe1a8119dd195318d3187d180c17b5175c16d2164815e5157414dd146d13d5136513021291124811a410f310680fd10f6d0f170e580e1c0dc60d480ce40c4d0bf70ba10ae20a7e0a01094f08df088807e4075a06d0066d060905c0051c04b904560400039d03060289022601b5015100e0008a0000))))) else (if page < 35 then (if page < 32 then (if page < 31 then (0x14d04201540880350120030010005b8821008802400a00440100058003c01c20de06c03381900a004801800a1b00d405c02d014009c04c8258110084d405a027012a09204502100ab4d06402400d00550280124060011006002000f01076038419a0c404601840995506401a00b0050024811000f9006802c01540a004901a8090022005c803401600aa0500248090028011002e401a00b005002481100480140088016980cc03601700aa05002680179c1520a70510248114084fd074836419a0c905d029413c09204501335c1920b8050026411008700c6a02d013809504902100aa005f205d02d01660a204900ec06bf80ec070035019e0cd062027012208c03081540999006802c01540a004901a8090022008002d241ac07f03081600ae04901b801fc01d20c905482401000710268080022007f3075035c1700b705702ac14409604500dbe01e00b404001e40e807103401600a003801a80c00292008402a81400920350180090040011002c001fe0fa07b03780fc07103780bf8019008003401840aa04d024808000f4e06701fc0e2061028013c08c00ea703380fe07102f014009e0460074d816c07f03d817c06e035013005a6c0b603b00f806e035013005afc0fe04001fc0fa07503701840ba05901bdf41e00b403e81d00e2068030814006e03500a4bc19c06e02f014009e0460076c02e0140099044015406a0158003fc1f20e607203781840be057828813c09c04902280fd5501a808a04201d00b805802a8124048014008802b5010807402e01600aa0490120050018008002dc0280132096044015402a005be03f016808003f01d00d803c01c0057b03780fc07703901980be05a02b013806c01eb805782a4140099048821c050010b803c00fe07903881b00d002fb083500e805c02c0154088014fc07002000fa07103081600aa0350100046d4132028c804801600a004f0248110040011004001f8019009004001a00c205c02c0140092020008801fd81d40b805b82b81560a204b022806ddc0db06b834019e0cd047013af80fc04001f40e805c018fc035010007d03c81a00c205802a811006a019a403200d0058028813c0920440044001c20d506803341400990306c02e016a0a004c82200aa015002fc03800fe07d03c81a00c205702a8082e008003f81f40e206802800c005f6106a03200e806803081700b00550280134092005c804801a00b004d02480c0040011002f7033c19a0c604701840be0570277c035010007903401700b005502200dc06a014ea05f82b81560a20455540b8832012008a03401540a0049018008002200ab8050026412c08803c81640abf00f007483981900bc05982c015c0a40510230114068,0x1eb51e441de01d551cd81c751bdd1b791b151a981a1b199e193a18e4185a17f717941731168d160315921508147e13cd134312d2125511e411731102109e10130f7b0f170eb40df50d4e0cb70c540bd70b400ad00a6c0a08097e095c08d2082e07b1074e06f7066005ef058b051b049e042d0388030b029b020401bb011400b10000) else (0x38019008003f81a00c205c02c014009e049004001ff015c08003f81f40ee07402f817006002f013003bf01c00c804001f40d006102c0154092035010004400ff00c205c0288140099049022811006102c8126680b403a00fc07803b01a8090029f80e004801f40f206102e01600a003501000440114907c02000f2076034016006b0007e83e01d80e406e03501780b403e01d26a08402481100480140088016aa035011408403a01700b005502480d40480110054b815c07f02780dc05e026008f883b819e0cd065031811c04ed406602d00e805c02c01540a004f026811007003500a6401a00c205802681240480140040016aa044012008a02800bc0400110050023200d006102c0154092035012004400b6106401a00b00500248118011f00f507203501700b705a029812c07401b7b02e016e0b2053026410e036a403200d0058028012408c005ff072036c1b00d706a83341880a504b021c0ac04cf7073039019e0cd06582f814a09e04e021f541a00cd0650294099f80e004001f40f207103081600aa05001a8082e014009904b02200aa03500afe038010007d03c81840b005002680d4041e20e806c035419a0c906302233012007d03601840a004d02200c00400110047403601aa0cf066832418c088fc07802040f2061b005782a814c08e03f81c40dfe00e004001e40e206e03401840ae0500278082680b401d80e006e0350120052e206c01d80d406002f0120032800c005a02000e804201e00e00600150007c83d81b00d505c01f40ea035e006401f40c2057028013c09204401000232010806802b81400920440120050018008002f8032010007d03881a00b00500248110060008e506a8264118088042da604e00732f030017404001d5c01f80f006602000e20680280047e016807d03c81a00c205801c00d4048014c803401600a004d0248090028008002e302bc152096048822010fae0d505c026411008701a805400bf00e004001fc0f2068030815c0a00350107e835414009d04c8246bf04401200870280124060020b804b81e00ae04001fc0e205001b80c005e026fe07802000fe07603881a00c204f01f5e82e01600a905002441100870140042e01600a9050025c12208804380a0021e00c804802000e206802c01400920440100044010007a603c019807d030814009a0490060016e01600a90530234110028cf06682c01400910440043c01c00cc06402c014009104402140a0010f807802d010007903881a00aa05001a80671014809d04c822010b3405a01f40aa03701a809002955011408602b812408e00af806402000fe07903a01a00ae0550280124010007,0x1e0e1d6a1cc61c151b7e1b0d1a691a05197a1916186f180b17a816f7167a15fa157d1519148f142c13c81324129a125111ba115710cd106a0fd30f700f340ed10e3a0dd60d720cf50c840bfa0b630acc0a830a5e0a1f09ae092408a7085107e10757070e06a8061005930516049903e8036a031402be023401aa016100fd00a40000)) else (if page < 33 then (0x12006802c014009204602200c002200e00600233c19a0af05002441110007e83e41e80dc06c03081700a9051027813809204501f00f14806401a00b0050024809c010007fd07d02f81760b2057fc83c41520a605202641110007f83f41c20dc06802f413809904902280c19009003401540a004f02480c002200c004001ff41c20d0066825410a04c9a82100aa0490120050022005e106a82a413202988821809e0490130058022008003ec028013209604a022006a015002f883841800990440214080010afe0c00205e01f007903a01a00b005701c00def00f803f81e40ec0680308124071b00d505c02801320870108056200e1050826409a04901800a4023e20e106c03541920a904402140910007e83d01d80e607203701840a204f024811407cf907a03c41c20d805482640f10007883b01d00e105802440e1fc0f707903981ac0b6ff06002a4140088043810005c010d5060026412a04001a554045021009a049022802bc41c20d806483101520880245c01f20e106682a410007d03881a00a0030fc07c03c01c20d806a834019a0c005002000c1fa0d5066828013a099ff07c83dc18009e04c825c10c0408003f41f20e106a83081520a204f027013209204501f00f1b00d506102e01520a2050026411408600c7f03f0180081038ff030010207d038c001e20ee074038419a0b0b803e01e00c003e81c40d00500186c02a414e0a004c821c05201888030012008f04381400800300088030011800b1054810005db80d0066831014a04cbc03e01ac0c005b02000f20680248100071aa0c005c026411008702b010006a015002fc03b01aa0c005e02781380810388103f41f60c004f027012408a03f0102000fd07d037014a07c8802bc11e08702800c002200c0044802100a004401800900280110070030010005fd06a830015209902000d3f41f20e807083601aa0b803c7c030010207d038fc83a41b80db06c035419a0cb06203081520a202a7c83601aa0c906302a4110048022dc410804d0248090028008002dc01e008003881a009a0490186402100d0057028013409202400a0030010005ae04801b80a004f01f00bc04c0110060023541700a7050026411008700c44012005002780bc02200c00452019006802c013c092011004001f601aa0b8050026411005900adf412004d02480c005e011003fc032010007f03c81d00d006102b8124022007,0x1b4d1ab61a6d19a1193018e7189117f91762170c16a8166c15fb158b152815031492142113be134d12dd123811d51171112810b8106f10160fb30f280e910e480dd80d190c8f0c530c170bc00b4f0aec0a610a2509dc095108c7084a07da0790071f0688063205cf059304ef047f041b03b703200296023301cf015e00fb00970000) else (if page < 34 then (0x3381900c7053821809e049d805b82a41400990438063841aa0b804e8264110018f1070828012208e0460223fc1f20f704f025c10c016ce057025c11e08602780bf5013809804a82100aa019ec06783341940c904281324c0a603300d805c02700351818c06602b013808e006a503280d405a026012c085a00a904e8264122010f907883941aa0c405275036819c0cb061012b701780a004e8250119f80c005e82e816809ce605b02b814e0860137303381900c7043011b981ac0c8063821808d5206901c80b4056029cc816407201d00d80679c0ae04f023c10c00eae04f024011e0860076b02d813c097043005ad013809804a82100290107f03f01f00e00604041fc0f80780380181c20c00548264053c20dc06c03401800a003f0180081fa0e106c03341920a004081e40e3800b805a826410a07c03c81d40aa040e806002e01520a40440100052027003f083241800b004c822010a0400087082a4132049014f082a413208602480a7e016808003e81e40d005801a80a4029fa0e106483001520850260102e007f03e81c40a004f02480a7001520a0044021c0fc071037813c080010c0054828011008703f010005c010cc06403000fa06802c01540920400088023b01b80cd06002300aa04e026012408a040a403581900c002a814009e0490220100011800b602000e406a029fd07c83841b00cd06002800c004e0207e03c010007d03a01c40d00550268124078030fd0708274132085d805c0280132088042808402b5502900c804281a00aa050027812405200aff07883b01c20d006782c00e10007083601a00a002e815409bfe0fd070836019e0a00488183f01a808003e81d00d805c02c015408803c00a4001fa0f407603501700b4050026412c08804201f0030014ff07e83d01e20e606102a414a0a203e6c035c16e0a904c8250110018be03f010007d03c81c40b8035fd076034019e0cd05e82781380920460228099700a604001e00e106c03301900a004801f80e2068030015409a04902200c002200f0067402e016e0af054829011171042015409202900a004400bb00b705a826411008700c0056aa032012008a034015409e049018008002200a004001eac0d605b826412e07602f01600ae046,0x197e192818d2187c182617d0177a172416ce1677162015c91580153714ee14a5145c141313ca1381133712ed12a4125b121211c9117f113510f9108910190f9c0f1f0eaf0e730e2a0dad0d4a0ce60c5c0bec0b620ad80a4d0a04098708f008b4085107c4076106fd069a0603054404c7046404000369024f01f901950132007e0000) else (0x1680a9050026410c0710148052e00f004001c40d0049018004401b7105702400dc05001f00c005e011004001fdc15c0a704b821804d7103e818407801d00a0046f80fc06001c40c205502000d6ac0d603b01d40b005702a811808a016f907883341920c404c8220091f20f607903a01c80d806a02e016807802a80d7a01b00d706002e01020780388184081fa0f907b03a01b00b803c7e833414009d04c823010bf00c004081c40c3fa0d0066831011806102e8157901980c805a02100e805e02b011007803800ab0038010007d030816c0b00570285801c007d03081600ae05000f8047e41aa0b805482801320860428063f41c80d4064029014009d04c822010a049d505482641220880428116bf033c19a0b00500220021800b005002381180880200042000ff07d03d813e08f03f4001fa0f4073039019a0c2051027812408a03e7f83f41f20f407602ec13c09c04902280f9f80f006001c40d006102a81400800350184001fe0fa07b033c1760b703f7e83b01760b005782901190007e83e81f20e606683101840ba051027813809204602280f804cf006402000e2068030815409a04901800238416a0a904c821c053d40da0670330197e40da06a034c0a56a0a904c80d4033e40ba05a02cc065d40b305702afa817e0ab053f482a40f2069a104881840435500140060027f03dc0f2077ea05d02b8157e20ef037d7e04800435816c09704780df6413206102cf8038010007103601840b805802b813c06002ff00570240100071036014009e02f0130080023ae0d506102e01440a004c824811408800c7803800fa07103701840bc05802a8140061dc0de068033c1940ae04f024009c02f008ec035c1840b805a82881400990488228031840af05482941400990490244114010e806102e016e0b0054824811408801468033c1840b005102801240910440042e20ae04801b80a002f013008002200ef007001fc0e206c030817009e03001078024010007103601240520200088033b01d40dc066831018409d026012bc01c007d03881840aa0490148082c00e004001840aa04d0248082c00e004001840bc0550268126c00e003e81c40c205e0268083a41980c8062821009a049,0x192518c2185117c6177d172616c2164415e1154a14cd1477142113e5138212ec127b120a119a111010ba10610ffe0fa70f0f0e850dfb0d970d410c680bde0b950b590b1d0ae10aa50a760a470a1809e909b7098809590937091208d608a70810077906ef066505db055104d4045703da035c02df026201f20182011e00ba00560000)))) else (if page < 37 then (if page < 36 then (0x17007803000dc0680280134080030e806c033c192088026811400bfc0f006f03601a40c606002b812c08003f81c40c205002000dc06002f0137f83601a40c6060026410e0560204a01800a80340100070037008fe83d81dc0d7067830017c07e0207403241800b80520220080028008f0835c19e0c906202a4091e00c803881b80d8068028012408c04401800232418e0c00438158081fa0d5068033418808c02657e07883a01cc0c906102e015c0a905382481140880140098021e20c005802381100400068016220d805c026412c088042011006a024006002000ba80c004201e40c205802681100800350060023f81800a9053821c10007f03b018409e04001b8047fc1e60d806a831818009602b0103c41c20d0062030010a07d02e8154081920c0054829c0c00570248100023920c005802a408003901b8066680c005a01f40aa04001b8090029920c005882a414e040008d501f00f0070035010007903a01c40d806803081700b005702a8140060014fd068031018008c03081740aa040a70338180071030815c0a0040017803800fc00d4048021810007403081700b005702a814008c030013005002200e006002000f5606b01e40e605802b815408c016e006e835019609c02e0137c015c08003881b00d605001800bc04c00ef8078038010007903a01c40d806803081700b005702981400617807c02000f2074034017c0b0057029ff83c01d00e106c03001700ae05382180d2049020009bc015c09004001c40dc06c028012406002f013004400f2e08802b812006e028012406002f013004401c007e1064830015208503881b4081e00ae04802000e2050027812406002f0130044010007ae04801b80da05002480c005e026008803800fb00d406002e012c0880420100050018c00508264080021008fc03c018008003701a00b0057028010006e028d806002e014e0960308100042011ae04801fc0e205001b80bc04c01100700300115f81d00e606803081700ae054829c12408a04400a004c010c005701fc0e206f0205301980c003601700920440200047841ba0c003e81740812806002bc14e0840340100023920c5060010002200de806c03401920c205c02881400990490228090018e806102dc1600a904c82481140880146c03501700a20500264110087042006002b5502500e104c82280d003801b80c005201100570033010006c03081700b0050026812404000588832015006802c01400920300148090010007b0050024411808803881840a329042015409a02400c8030010005f906002d015209904301c40a00350148052bf04401200500180080018007a482b810007103701a00a0030017809801d700a482b810007103701a00a0030017809801d7009702b810007103701a00a0030017809801d800a104c8184080021ff07e83e41e80d806b82e00f1fe0fd07c83d01cc0e406e030814407c,0x20d5206420011f0f1e9f1e3b1dcb1d5b1d051c6e1c251bcf1b011a9e19f9196218be184e17d1176116fe168d1637154414d41449133d12cc127611ec112110a30ff20f410e9c0e390d880cf10c740c2b0b940b240a8d09cc0983091208c90865081c077806fb067105d7054004a8044503d4034a02e4025901c1012900e0007d0000) else (0x1b00d406702d015c0a20500278138099047822003000e94814006002000880380180089901a00a33819806102d814009e04d023011001d5f81e20e8073033c1840b805702a412408a04400a004c010aa811004802280c2049017808002200aafc110048013c09202f008802000bfe0f907883b81d80d0054f0033810007903701840ae050027812404000efd076033c19a0b0057829013209204882301140880267f83f41f20e8073033c19a0c205c02dc1540a203c7f83cc1dc0e106f03681700b704e026412408a03f00dbfc1e60ee070837817c0b805b827013209204501f806dfe0fd070837417e0af049022bfc1fa0fb07403981ba0c90610290144085ff07c83dc1d20b805b028013208f04400dc031fe0fd07c83781ae0c205782a41480a204c82200fc028ff07e83e41d40e906102a414a0a203e7f83f41f20ec07303901aa0c205e02880f9fe0fd07c83981b80c205e02880f99e0c905782a412c088043ea82e01520a004c824411008701400600214806401a00b0057028013c092005a403a418e06802c014009e049002d7e067833415208e0440043801800a104a824011e020aa80c804802280d005802781340920300088038015e00c804802000e206802c01540a004f02480c0022007ff07e83841b80d8068033c141c20d806a833c19a0c405c02a414c0a00440180098028f907882e01520a404400a38419e0af04c8244110085afc0e1058026411c0880428042000ff07e83e41d20e607203841b00c205c02bc14409c04902280fc07c03c5b82bc1520a404c82200517007783a410007f03881a00a17807c01f40f206803081540717807c01fc0f20710340154070037e806002d41600a90440210080036a403200e206802c015409a049003de01f007d03c81c40d005502480e2500c005401e40d004001b8046bf044012005002780bc010005cd06283000920450204001fe0fa07b03b81c00da06b03380fc05eda06703301960c20278137841800a10200084023920c5060021c08a040f906a83001700940468100069f20c005c02c408003400c805400b50098034016009203801800a404001900a002000bf20e806102dc1600a90490228110028aa814d045021008803500c8030014008e006483001220690248102c014c07003300c205c02c014009e04d022008001fe80ec07403941aa0c90526a8324152099048822010bf80e004001f40d806102a81400920350106483000a204902070836c1a00cf0668310099e20c005002200a204902000430015e08803081440920400087b03781b00c606002580ac040c004c810004a005,0x1d9d1cec1c881c661be91b281aa81a3519df1948189717f317421691162e15a4150d145c13df135512e5128f12051194112310ca10740fcd0f1c0eb90e080db20d5c0cf60c030bad0b490ae50a740a040993092208be0858080f0784072e06e5069c063905c9052504a8042803d2032d02d7028101f701bb01650102009f003c0000)) else (if page < 38 then (0x2000ff07c83981c80de067830817c0a204f027012408a03f6d03581a80d302b8157f01f00ec07003501a00cd06402e0140099048823011008504001f40f20680308154092018008802000faa0c905b82801320880428063fc1fa0f907b03981c80cf06102f814407e8003e41d00d705b82640f1fe0fd06e833417e0b7049022a5006801c00dc05e0290120023c0100071034018409a030010004401c008f107703a019a0910387883341400910470222980cc04681b00b805002681136016e0b4054828013208804302140e20500148063fc1fa0f907603981b00cf06683081700b7055028813c09c04902280f1b00d7068032418808802c811fc019008003f81c40d00550278124010007ff07e83d81dc0e1057827813809204501fae00f003881b00d004f01800bc023be0ce057023c10c00eff07e83841b00d005a02b81440a004c825411e088030006001d0007f83e41ec0ee07303901bc0d806102e014409e04e024811407e03c5c01e007f03881a00c204ff906b82dc1400990440062aa03381600ae0500278122088042813c05e0100057c83cc1ae0d506302580ad6007f837c1a208003081600a0020aa814806401a00c205802b81540a00490050023fc1f20f106c035c1700a903880a6c0148070032011c08003401840ae05002480e805c02000f007001e00a0047f83601ae0cf06302dc12c056afc0f106683081440a004c8248114010f906a830816e0a2050026412408a0440063f41f20f106a82a4132078ff07e83d01e20ec05e028413c09204501f2bf15501c00c8048022810006803081700b005002480c004000a8881bc0d803c01800bc04e0240065e01fa0f506a82000f206802c00e2e20e006602000d806102c014009e04d023811004000cb802000fe071034013406002f008fc83a40d2049e106a82dc1400990440214031d00c205c02dc1520a204902441140288003fc1fa0f907483081700b705802bc1520a204401f80f8028dd06a02d012a08400a5581ac07f03081600ae04f02300dc02df20f107603a01c20c905801c2000ff07883b01d00d005802bec00e003f81f40c205c028013c041b00b80510280132088043806002b00070836c1b00d006783340c1fa0ec07083741600af052027812408c0457c83c419a0c9061028813209204502140915502e20a804801a00a00380148044014008b803c00fe07903881a00a002fb003800fa0790308134092020a6052019806f03601a00b005002781340920440060022000ff07e83d81d60de06781fbd81ae0d506302580fe06102fd7e088033c11e0870388140018008eb06e034019e0cd0460132c208402a8124048019006002000b7c07e02000fa07a03081340796007001f40f206102a81400920208003c41d80e104881bc09e02f,0x1f861ec71e7e1d311cce1c441bed1b8a1b261a9c1a531a0a19a61902181d17ba173016a6163515ec1521143b13e4138e12e7129112201186111610230fc00f400eb60e600dd60d080c970c260b740b030ad40a7109f4092808df086107fe079a072906b9065505cb054104b4045003ec033a02d60273020001aa013900d500640000) else (if page < 39 then (0x3501800a904c813408002900c8016bf02a4132087030815409202900c8044010005f106002d41520a604c81840b004d0200050010005fd06002a413204000c805400bf20e8060026410e06102881340814c06a83301800a904c81f40c204d0220100019c00c804001a00c2057028013c0920200045540a7052019c0c803c81b80d006102c015c0a004f024802af81700af054823811008701700a25c0ae037013c06e02f013007ee209502200d4018008002d3019807102e0134088011aa80d00580244114088017803c0140079702b80dc03e017809801dde0ba05702afa01ce0b805802a414409204502200515502680c405a02a412208a04401d00aa03c01c00dc06a0240056102c015c0a20500278124091046022811002f008001e000f107703a019e0cd0587e03e01ea0d405a01d2aa023c114011007802bf41a00cf066831017409e04e024811404ce006f833c0c205fb803f41da08003881a00a00308883701800b404c82000f807903781a80d006403081400980490238100078035012008003200c004001ac00fd068033418808c04001840b00550280130041fe0f907883b01d00e406c03541a00b8054821fa01a00b805802a4140091044021c051f00f007683a41900b805482200d0028b0038010007d03c81840bc0550107c83cc1e20d806a82e016e078f907983781b00d706a83180ad5502900c803401540a004f0248064014008afc55408802400a004f024811c05e00a0045301ba0cc03e81b00a004d0220032aa03c012008a04001fc0e206802800bc0400110050023de0f1fd07c83841b00d005001740aa04da401a00ae05002481180880190044001f20f607503a01cc0e106a8308144078f105a01c4069fa0f907403841aa0b803c78830016807103080d3c41920c205c02dc1520a204902280510007f83f41f40ec07083701b00d004e024811407c030554066022810807d03601540a004d0120064014008002d5408c02600c205802a80e006e0190088028011ae0cf05b82a4122088043d801fe0fd07a03b019a0bc04001f00c205802a814004155025c11005702400dc05001800bc05201100700280116c0b40388184092034f006701fc0e2068030814009e0460077803300fa07103401840a004d02200c00196105702000e206e034014006e030017803ba01700a9047821c05155012008a043014009e04901800980400160088028011f80f907a839c1a80b403ed540a403200d005802a814009e0490050022c00e003f81f40c205702800800330007883a019a0910385540a4044019009003401600a004d02480c002200a00455408c02600ae05501c008003200a0047f83ac19e0cd05d827813809204555408882b815008a03400dc06002f0148044014008,0x1f421ed21e381d941d311cc11c291b9f1ade1a6e1a0a19b3195c18dc1885185617d9170b165a160315ba156e14e414a8144412f6125111ba113d10c0104f0fec0f890efc0e6f0dfe0d4a0d340cc40c530bc80b990b430afa0a7d09cb0917087d0827077506c1067805fb057104e6049d03e9039303060295024b0197011700a70000) else (0x4041fc0f807983b01c00dd06002e016e0b0057029012808c03701840b005502481000520260076002a4132051024810006f800b605482640a20490205e01f009904001fc0f206803081600920379903c80e406e034be03f010007d03a0170057c20c005482640a20490207083341800a904c8220080010f1070834019e0cd06002c013208503e01c00c00408803841800a104c810006001100700300117807883841a00cf06002dc15209904281f40e00580260103001520990420144092040bc03e00fe07d03c81a006e035b705802a4148099044021c051800b0048822010e0610288124081800a904c82501220850248114081800a904c824411008502a0114081e20c00580244110040017803c00fe60de06c031818009602b0103c41d00d406002a413204c02000a4032007,0x96f083b07e5078f070406c80671061b05b80514048903ca0374031002ad023d01cd015d00ed008a0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2516 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (7529+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7529 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7529 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7529 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7529 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7529 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7529 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7529 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7529 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7529 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7529 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7529 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7529 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7529 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7529 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7529 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7529 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7529 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7529 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7529 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7529 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7529 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7529 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7529 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7529 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7529 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7529 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7529 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7529 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7529 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7529 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7529 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7529 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7529 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7529 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 7529 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 7529 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 7529 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 7529 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 7529 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 20, refAt (2496+i.val) < 7529 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2516) : refAt (i) < 7529 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_20 : i < 1280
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
      · by_cases hp15_17 : i < 1088
        · by_cases hp15_16 : i < 1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases hp17_18 : i < 1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · by_cases hp18_19 : i < 1216
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := seedPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases hp20_30 : i < 1920
    · by_cases hp20_25 : i < 1600
      · by_cases hp20_22 : i < 1408
        · by_cases hp20_21 : i < 1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases hp22_23 : i < 1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · by_cases hp23_24 : i < 1536
            · have h := seedPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := seedPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases hp25_27 : i < 1728
        · by_cases hp25_26 : i < 1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases hp27_28 : i < 1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases hp28_29 : i < 1856
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases hp30_35 : i < 2240
      · by_cases hp30_32 : i < 2048
        · by_cases hp30_31 : i < 1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases hp32_33 : i < 2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hp33_34 : i < 2176
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases hp35_37 : i < 2368
        · by_cases hp35_36 : i < 2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases hp37_38 : i < 2432
          · have h := seedPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases hp38_39 : i < 2496
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7529, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2516) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7529, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2516
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28507b440b36124207ef03e581f240f9e106306cf82a140062127b043681f540fc208a903ed8450c082600350402800ac13b2116703f8836c401ce010d07d984514047e02d303f981f94203a0931046282eec146e0e2108c28185c1d3a022704ed8387c246607dd08b28175c06fe034d072e4084e0f9607c903e78418c1b3e0a8503f48039c240207d503f0822a40fde0ef904ec8174c08d2046303f88459c0522021308b2820a4118a08c903e683154059a003103ed8104c1e2a0c6908c280de4077102cd843782a2c152e101f05df8051c022d029183c383c9c1f12127a8109c1fbc22ce07f103e581f240f9e106306cf82a140fd200e7014881f7404260413098d800c41e11021383f881fbc22ce029103ee81fa40f9607c903e78418c1b3e0a8503ea81f84115209d901098466c0062003508c281f6c24f60b3b0113824c4017a07eb016e838841711021383f78459c0fe207cb03e481f3c20c60d9f054281fa401ce120103ea81f8411520f09093d82ff4017a021308c283d8c0fd60b7904e840a460f9607c903e78418c1b3e0a8503f48039c240207d503f0822a413b207ef020580dfc21fa0c6908da8461417fa021384368089c1a66085f05464060e0fce07d902e581fc40fe6032303e78418c1b3e07c903ff844c4039a05cf02e88005c0fc207d503e582764030607e506388135c0fd2112900f280a4418aa08670803841c4034302ef042f8274a030707f103f980c8c0f9e106306cf81f240ffe113100e68005c0fc207d503e582764030607e9007083d34246e0c9308c28011403460bbb01b78359a030707f300f581f3c20c60d9f03e481ffc226207d903f380054064601cd000b81f840faa07cb04ec831c406da04e309c48324c047e011f009d80bbc04620b3709ba828841a4a01410426849ec00bb005d0043406060f9e106306cf81f240ffe113103e583154215e07e905bd8324c027611a6808cc172c0fe207f3019181f3c20c60d9f03e481ffc226201cd02e7817441246001703f081f540f9609d903f2831c4118e096503f480794174e08af022283b1c230a0dd308ab4005e0fc207d503e781f2c13b2106309c8823bc273607ed00b88060c0302017f00b1804640fca07cd0902843a40fde07e706388231c12ca124f04908481c0fd208df08c284e8c081613a502ef8172c0ba207f1000b808ec059a01a10176812a40bc20b21030181fcc1eba06a300f280a4413ca1345022280bdc0336087d045084d4c05f201a7031d81fac070605dd04418268418be12890469824dc21b202e3010983b5a0bbb040b05e883c84140a0c01048c81a1c079e04210276c3c9c21c104a983f78172c0fe205d1020581f840faa07cf03e5827640fca0c7103f482594118e07ed047781fd4165202f7089780a940fd60383028981774095204a1025382f441e420487028b8246403d204ed08468158205ef07f105e580b240fb6006381488430a002f139b03f6805fc0fde05df02e581fc40ba205b702e084e942746040b00c081f840faa07cf03e582764240e118508318367c0f92139103ff844c4240a07d900b181f9c02e207e509278005c11be0c7103f481f341242096504638060c21d2011904778219424f603d5014b8018c05ee07f505948225413860603086683b6c15b6108d061e8246417a2092d049482e040a26040503f5825ac1e260eff076642e060fe2038301c281fac01fe02a507654270e0b9607f102e881f840faa07cf03e5827640fca0c7103f482594118e07ed02ee812a4094204a705e88121c091201e9022283b34045a07eb012180e0c0c66019b044ec13c40a2d089583fa8102c0fb207ef03f281fb40fc207d503e581f3c26a601ff03f580e0c0a26112b02ee8129c26ca0bd1006b818cc110f040504bb8145a0a2705cb02db8170412ca0603086683b6c15b6108d061e824641eaa0bd0817bc1f3c20c60d9f03e484e440ffe113109cd81fb40fc207d503e5827640302120503ec84e8c081608ef03e68248410ca03d50031805fc0fde05df02e581fc402e207e5063881fa424f60297079381b940dba05d1039381ce40b6e13a503738481c230a016303f38493c002e08df038a84cdc12ca08c703958060c21d206c7008c8229c241607d303ef81bcc0bc20b21030181fcc1eba06a300f28270c115e0445037a83c6c0a260bd10442828140c6202f7011684d4c060e0687089b810840e1b10e1048c40bde03ca0297016e80bcc0592139d05e3827941e3a0895044e80bdc010e088705c04144e0da606cd03a281cfc0db2072f020581bb40daa06c3037081c640e0e070d038181c940dfa06c104d082d9418be047509448211c11a607010670824dc09720711008281be421b60383031b842440da20513038b81ae41bb20f1d018384bb605e6022c8183c0c1c060a1364835cc1cd40e42073b03a081a1c0d7208d1821681bba10cb139b03f6805fc0fde05df02e88172c0b6e05c109d284e8c0816018103f081f540f9e07cb04ec8481c230a106306cf81f24272207ff0898848140fb2016303f3805c40fca124f000b8237c18e207e903e68248412ca08c700c1843a4023208ef04538482c079e005d043282ff411a205e1059083d74088a0dd706008252413420b65062f811d4108e08d3004583384085a04b90200804140c6e10da8600c251c0c620c0107fec3c8412310dd781c180e141c3607ea8600c18c408020dab02108438211a307f103ec81f940fda07cb03e781fd416520dd904278211c10960919084681fcc03ca029109ce8300405e60ffd01164177e274a13a3020584e6c0fda018103f081f540f9e07cb04ec805fc0fde120708c28418c1b3e07c909c881ffc2262120503ec8058c0fce017103f28493c002e0c7103f481f341242096504638060c21d2011904778229c26120b35097684ab4218207f50895817740bbe04a105fe84e04063e04870244807a4088608af04a484e9c19860b41031181fac0ac200ff00ff82344045a1363011d82a7c1232136501c28438401ae0dd689d3c4e9c0fd9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7cf04ec81fbc22ce0db100e283ad41d7a0d05068580ce4116e118503ec81f9c10d20261077d834b4177e07f3014680b7c269a02c502318106c018a0a1a8109c1344124207cb03f081f540f9e09d900e2822a40fde07db093d8104c2286079903a983af41a0a0339045b846140fce0b8508848084c0fe5040b83f781f9405f3089b00f18342405c7) (ReplayFast.packedGroup 1 0x12a6152a0a93008b8065c03be026f05e5822341146076304498225c03560445856084362082707f1014b81344118a092103e581f840faa))))
def a0 : List (Nat × Nat) := [(11,0x1800a904c8144092040), (46,0x12e05701b806002f01500a401c007), (49,0xc005c02d413208503c81d40aa040), (140,0x7e03c41d20e0068033c1800b805482701320850308130092040), (192,0xcc0640300148099046022010a07d03601a00b80580280124080011), (193,0xbc03f01e20e9070034419c0c005c02b81520990428184092040), (208,0x5241f808003e81d00b800d), (265,0x1e00cd064830015209904882100c20550280124080034), (328,0xf8078032415209904001e40e206802a8140092019), (358,0x3e01e00c806002a413209104201840b00550280124080015), (369,0xb883300d805c02a814009a005), (379,0xbc03e01800b804c821410007603401600aa040), (380,0x3c019808003881a00c20550280134060005), (387,0x9703fc15c07f02f80bc04c00e), (517,0x3c01980c004001a00c20550280100060005), (521,0x7c03c019a0c906002a413209104381840aa050024810006a010), (546,0x1a407203501980c805a02b014c084022), (596,0x2e014807c03c01a80c9048821010007903a01c40d006102e81600aa050024811008403501800900440140088030010005), (630,0x3f01800bd05d0270132028), (649,0x3f81e20ee07483801ae0d006783341840c005c02dc1600ae054829014409e04e025812408c04501c0098036), (860,0x2000fe07e03e81f00f707a03c01dc0ec07583a81d20e807383981ca0e407183881c00dc06d83681ae0d406983401980cb065032018e0c403fc1f40f6077037816e07e), (902,0x1f80ec06002e81680b0055029013808c), (1091,0x3d81e60de06b831817c0b805b82580ac036), (1102,0x7b03cc1bc0d706302580ac053), (1128,0xdf83fc17e0b7), (1771,0x3201800b704c825c10c06802c01240880400130038010007), (2046,0x1ec0ec07502f01700b705802b81480a204b0230114036), (2422,0xbe838010006102f01700b0020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e904848243c118e0531087384d0c1af20604803ac103c0d5a07ed03578418c0f9e07cb03f081f54044e023108c28082403fe12c303f58015c0a52062b06a34017e0f9e07cb03f081f540ffe0031054c8039c01e607e304cf845c2003707db03e78418c1b3e07c903e581f840faa016f00b08006c02ce016d00b581f940fc607ef03f682594148a099f02998172414821299035684a940fae0cd105ff822a4150a086105eb820ec117a11a1091084794272a03a702d48236c1ef1000386e881fa40f9e106306cf81f240f96130903f2817cc0fce01fd03f5814a4177a12f5031381064083e041703ee819540fae07db041d80a840f3604dd059781e4c1506086b00018208400be000f093e801d20f3707d703ed820ec0fca07e903e78418c1b3e07c903e581f8c01c20bfd07f3800c42262005f007c8044c023a013b03ccc2cdc00e90793820b81fac0c4e0529049281f3c0fc207cb03ea8269416820b35058381fcc261e039305c881e2e12de051c82f9c13341475057d835381ab40d5e07f305f681fb2077f07cf03f081f2c0faa09a5007084e1a070f013b009a80bc620f2097c8170c21ac1d61029b83e78418c1b3e07c904008229c2262120100718209415350149883580ec424aa103c8016c1fcc05e2013708ba83e140fda0037001680ec41329004783e581f240f9e106306cf82a0c0fce00f903fa81f540fc208a9042a8214c0fe602f1009d8106413b207d303ef814c406da0c7108ac81f9419260111002382044073e103d087b80ecc076203ad03f684a1403d6127905be83c74040e028f014d81a1c158a02e105cb4001e050a07f30003828fc10d207d905df81fd40be6072903a0821b424f6086103e581f840faa07cf04ec821bc0f9a0419050581e0c15e207dd057b80f54077e06d9063c822a4118206e903e48418c1b3e0a83063a81bf41e4e06e5036f81b1c0dba0853039681c9c1132073f0178804ec0482070b037681d140d8206f30362848fc06c2035f063181c940fda03b301d680ea411a60cf5036a81c4c0fd2053101b6831c422b2071b036681c140fca04e5037a8324c1a4a12850881807ac0292057d00dd8073c0e6e0661038e8289c0e0e0721038b81fac0da6039f039d81cc40c4e0edf027380e1c0e6a0687049c81c440d9e0433038081aee0dde06ba83c1c1f640f9e07cb03f081f5411fa08ef01e4822a4066e0765857780f2e1f8607f48003c10640f9607e103ea81f3c13b205cb0003821b410d2007f850581f62000f05cb049181fcc083207cb03f081f540f9e09d908318367c0f92000703f480f2c24860b61088a84d8414160841047781f741cde007f054240f2e0fe602f1009d80904083207cb03f081f540f9e09d908318367c0f920bfd085e81e6c0f1607ed04e3833d4038a118503ed84b2c136e07ea8003c0a141132027702e5804ec02720241020c81f2c0fc207d503e78276420c60d9f03e4814c4079607ff0453823bc06da0c7108988490c0fca10c10003842ec0f36078b03f684574073e01eb0604846140f06022b03f58330c259207dd03fa80bec060600b107a281e4c1a7207da81e5c14c40b960923020c81f2c0fc207d503e78276420c60d9f03e4822a4150a120101e58490c19020bfd085e81e740f1607d903f6833240eca132a81e5c1f2c0f9207cf08318367c150a120103ea81f841152053101428226404ee026b02e58248c0266041904ec823f411da132f003f82ff4217a079d03c580f2c0fda076503ec80f9c116a0337064481f34230a0bfa83b2c04d4050a0f1103fa82e940fba0763805a84bc200ff08ed0997821dc12220285044c809dc04d605cb0491804cc0f9e106306cf81f240f9607e103ea82d8426c20a0b098980f1c0fb211e7078880984144607f503f3801fc24e21277026681a8e18aa002281a3c1f940f9607e103ea81f3c13b2106306cf81f2404ba025b03ec81f9c123603bd01a383f0c1d26124f047e82f040fd60c5506408118c0c77122904f44177604ee0271012584afa04bf092103f4818340a62041903e581f840faa07cf04ec8418c1b3e07c903ff8229c11de08c101b68456422620c9300dd8073c039a07eb08ae8460c1da603ad01d481fd411a60adb012d8097c11ea114903f3831b4068204e9031080f94124e0ece8271c1f940f9607c903e78418c1b3e0a8500f18226c1ed2082503f081f5413b200e700e28480411520327019680c6c22ce07f303fa810640bba127b027183dfc18f20a0b000482444121a08fd04788445c24ba05bb092c8496c075a03b102f38195c0bbf11c9059241776027607cb03e481f3c20c60d9f05428039c24020bfd012683dfc021a07db029c8350209c71167020c80c6c0fea032703f980ccc0fca07cb03e481f3c20c60d9f05428078c11360f6900d280904050a0825049081f840faa09d90073807142402127b001883dfc00160009025484614075a03a901d8808bc13260dd1020480f4c1222090d05a182b3c054201948204c1f3c0fea07f303e58264c0fb2086903f081f541df205bb02e5847fc04ca068b0348810240c3e063d03ee83aa418da114e8254c3c9c0832092104ec822a41ad20f95092a83e5c0b7603a5095484962082707ef03f28226c0f9607c903e78418c1b3e0a8503ea81f84115201ab06b483cbc1df207d90434809ba035707e508c280ec4232d019d83e581f240f9e106306cf82a14006207e500f181fbc11360f69009d8069405aa028503f081f5413b200e700e2822a41b6207f108b3809bc022a029705e5821a41d3a019d00d581f641c3e07dd03f580cdc08aa0a0e8109c1fbc22ce07f106d881f2c0f9207cf08318367c150a00e700e2848040faa07e104548084c0fca040b00f18214c10da0869059b83c9c24f607d9016a804dc034a0297001880ef4179602c5074e80654014207ad020d81f740f460fda8109c1fbc22ce07f106d881f2c0f9207cf08318367c150a00e700e2848040faa07e1045481f4c0fbe0213014b800c40826081f062a821bc0eca0f3907be82a5c0951) (ReplayFast.packedGroup 3 0xf3b038d03ee80134017600bf005b81f5c162607da83a6c1f4406ae002703a680134009601c103f580e2c0fba00bb08ec81f5a0f3709f103cd81f9c01f601110999847b20f370b1d0228804420f2707d9048e8364c180e07f50357c24041f8503b7889980edc0fd9065584f8810040806033504938181601ae0436826ec02ec25e1037783e581f240f9e106306cf82a14264a07e480b7c1f3c20c60d9f03e481ffc226207ed0914810f41d8d016781bb82c9a02c307cf08318367c0f9207cb046282304209607e48079c20ac03de00550558401d60d5a07ed035381fcc147607f503f2825940f9e07cb03f081f54081e007500f880794139e))
def a1 : List (Nat × Nat) := [(1,0x2000ff07c83c41d00d4060026412207803801840be05c02c0140080020), (3,0x29a0fc07c830015209904702000fc0710340140092040), (13,0xf906002e0168099028813c080011), (22,0x5341f80f906002e016809904882200e205502000dc06a024), (35,0x14d07e03e41dc0d506703201800be054827813209104302000fc06a03401980a004902000d406200e), (47,0x11107c83c419a0c004c81540800350120030010005), (58,0x16008083e41e20e8068033c1880c005b82640f007002c0140098040), (63,0x7403081800b8054828812408a044010005c028), (121,0x8881f40c203c00e805002200c), (164,0xe106c03541840b805482881320910450220030010), (176,0x180091046812408a040), (179,0x1aa0c405a8244110085), (183,0xe0066831418008504001f40d00550280124080020), (206,0x3e01e00cc064030015209904882100c20550280124080035), (213,0x1980c0050826412208003601840b80580280124080005), (265,0xf807803241800a904c824410806102a8140092040), (303,0x14807e83e41cc0e4064030015e0a904c824410a07103781a00c2054028012408002e), (333,0x14d060026410e04d0248100028008), (368,0x4401e20e10610288132092045021409a0490148080022008), (376,0xa404a01900a803401600a004901c00a4010007), (419,0x5201b80c005c02a413208703f81c40de0680280130092040), (443,0x33018008403e81b00aa0500200090032008), (451,0x5341900a803401600a004901c00a4010007), (475,0xc00508244080021), (479,0xc00548264122085026812408a040), (485,0x1fc0c005802bc1540a604701c40de040), (516,0xb804001f20e906f030015c0a904f02700fc07c038814009a040), (521,0x2e00f006603001700a904c824410808003081700b00500248100050010), (596,0xff07e83e41840a90510280132092048822810807c0140060028010), (622,0x9401a006e02f0148090032008), (625,0xcc06002a413209104202040e206102a8140092040), (702,0x2c010107c83c41800580280134080020), (750,0x17007e83e41aa0a904c82000e206e0360140092030), (751,0x3e81dc0ec07583801ba0d405502700b804d), (761,0x3fc1f20f1074033c122070), (770,0x7f030017e0ba05702780fe02f), (797,0x52019a0c806283000d00570280124080008), (810,0x3f81ec0c606002e016e0ae053025812208804381fc06c02f), (849,0x15502200900450140092030008803801800a), (855,0x5802bc14c08e04681fc0e206f), (861,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c40e006e036c1b40d906b83501a60d0066032c1940c8063831003e), (934,0x118064830014209804b824410e0490200050022008), (945,0x9401a006e03501780a4048008), (946,0x1800b005782a814c08e03881bc08002e), (961,0x1d20c005802a414a09103881bc08002e), (965,0x7b03d41e60de06c035c12c056), (969,0x68030014c0a0048823811008703881bc08002e), (972,0x14c094033015005c02801340880380148098048008), (973,0x5201800a604b024411c08804381a00a00490220100032008), (974,0x4601ae0c005b02c014c09804b822010e0400100064028008)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x272809fc04fc022d067582658444c2132053307b540d4e0fe201bf049081f2c0f9207cf08318367c150a120103ea81f84115209d901a9821a4069e101103f38404c09960009088940d4e002e07cb03f081f540f9e09d908318367c0f9207d9082780cdc077a0d93077a80d4c1bc9034f807b81fc4037e089b03e581f240f9e106306cf82a14240207d503f0822a4002e09d901308333423620283080981f74022a000b08ce811a421f902cf83e581f240f9e106306cf82a14240207e5044d81f540fc208a903f88005c137a092101c0814940b7a02cf00e68459c069e0f6b016f83564209e065b866681f9a0b7b0033083340d3e0fe2001700e68067422ce0d27016281fa40fe6029901a5c152415d502cf829281f940fe2001703e581f3c0fc207d504de80b3c0642032f03f9828641abe109902a981fa40fce01c90184c0a5c1fcd02cf829281f540f9e07cb03f0822a4070207c908318367c150a120103f88005c0426025103f98357c0fd20f7707c480e8a04a3087705c14084e0f9607c903e78418c1b3e0a8503ea81f841152027f07f78404410d2104e803ec1f540f9e07cb03f082304115207f101288243c137a0921002684e340fba127b005c832bc0fd60381036881c5c0e8a07ed01d881b5c0e4606cb038d81bac15ee06e9079381b940f92106306cf82a14240208c503f28226c0dba0161037a81c141186082904898245c0e5a0727039c8005c0e1606c103e981f7c0de6074303fa80a9c1396123509c7825ec0e660bcb038981fa40e7a07f3014c8397c03aa05490398819d40a1a03cd036981c7c127e04eb036d82d242282070f038481f9c0e02025b05df809fc050a030d080983efc025e012b00048042410f20125036381be414ea0a730538829ec0426086905828034c167a020d037780c240e4205af035f8196c069606e1053f83eb413e20a6d053c8254414d20a35054381fdc1f5e0a77043a81fec156a0d3f003e82aea042707d503e781f2c0fc208c1045482404137a092103ec80cdc18320fa5050680f9a0357090f03e581f3c0fc207d504de82484118208a9002684e340fba127b03f880944002e05cf0231811a40fde02cf00d58084a059f05cf03f781fc404a2001703ea81f3c0f9607e10460822a4118a07e504808248405be02cf08b382efc2022086903ec80cdc077a07648167c23140fca05cf03f78226c1052001700b080b54025602cf016f811a408c60467048781f2c0f9e07e103ea826f4124208c1045480134271a07dd0793849ec0fe2025103e48418c1b3e0a85090081fb40762034f03f48152c146205a903fa836cc1e5a0cf1060c81f62069f00b9001880724052e109b09af836cc10a60f528109c173c0fde0469023381fc4009a127b048781f2c0f9e07e103ea826f4124208c1045484e340fba00b901288084c0fda03b101a781fa4039202970917848d4058e07f303fa80ab413ee03d182b281faa069f021303f680ec40b9e07ef02348119c0fe208c304898245c069e031501978409c0fea035782b5816aa069f021303f680ec4118a07e502e781fbc11360469022e8119c0fe2004d093d8243c0f9607cf03f081f54137a09210460822a4271a07dd005c80944002e016103e48418c1b3e0a850900820a4195e07eb01c083e940fb20869067780a142026012b00858152c1cc210c68109c173c0fde046902e3811740b7a07f10026849ec121e07cb03e781f840faa09bd0490823041152138d03ee802e404a20017046281f9412020913048b8073404261167069381fa427420bcb065781fcc0fea02af03f5847e4161e0b2f0273813a4159e057306d1819ec0fce12250592406ae0f9607c903e78418c1b3e08c10542800c40fd20029001981fc4017207d503f0822a411860913048b806ac0fda03b101d182b9c06f207eb0813832ba035707cb03e481f3c20c60d9f046082a14006207e90014800cc118a07e5044d81fc4017207d503f0822a4039a1167069380b14195e07f3014c81fac15fe01ab0573401360fe2016103e581f240f9e106306cf82304150a1201046281f941186082904898245c0fc207d504de8248421920bfd03f680d3c0fb6035702e781fbc1a2602df00268404a06af07f1086481fb4039a07cb03e78418c1b3e07c905fe80944002e0a850900833fc021a02d3002640d3e0fe210c903f6807340f9607cf08318367c0f920bfd01288005c02c208c1054284804118a07e50461820a41226091703f081f54137a092101a780d5c19fe010d0169804ec009a137501c6c40740fe50357886481fb40f9607c903e78418c1b3e08c1054281f540fc208a9046281f94137a075303c38119c08d2079505b38407422660ed903f940d3e069e07f1086481fb4039a03d103e581f3c20c60d9f03e482ff404a2001700b082304150a1201046281f94105207e103ea826f40fd2137f01ab80e2e0b9e021281abc04341ca6023f05dd844cc220d034f83f8843240fda01cd01e780f440f9607cf08318367c0f920bfd01288005c02c208c1054284804118a07e504148244c122e07e103ea826f41242032d019182b5c066207ef03f982bec0b8205cf09bd84de416660ead07298180c0c32034f05dd401360fe210c903f68073407a207cb03e78418c1b3e07c905fe80944150a07d503f0822a4018a11e3069383e8c0fe607eb002680cb415ae033103f782bec1a39004d83f8807341a4e07f303e781f2c195e0bcb056f84adc0fba0df703fa8311415d6042902108265a004f05d306864007e0f9607c903e78418c1b3e0a85040f82a3c152e0eed054883df40faa07e10454833fc022209e903f580e2c071a038103ee81f44004e01cf00ea80764039607ed03f881fa4017e11f70026824841c96001f03f280d5c1202090f01a9832940f3607f3026e8227c0fb203e7050b81d5c0eaa0a2b08ff41e6e12420c4903a6c0f5c07a9035783f2843e406c607ef08ff8132c11360ebb03f3402fe017600bf005b81f5c0fb6092105894009e06ae002703e881e6c0e9a09e903f580e2c0f39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1bf029b807240fd60d5f03f4404560fda07e5044d81f2c0f9207cf08318367c150a00e3041282484240207d503f0822a4002e09d9033a81f9c0eaa104f04348098423fe02830142804ac0aa60a1903f5803dc022a04db0299828c20eab07e5044d81f2c0f9207cf08318367c150a00e30412848040faa07e104548315410de1013014d82a5c2522) (ReplayFast.packedGroup 1 0x30620c60d9f0542848040faa07e10454806fc039a01c900ea81fac0fd210fd04ce8357c0fba00c1012881fca022b032d018a80c84065e07ed03fa81fcc022a))))
def a2 : List (Nat × Nat) := [(15,0xc8060029812e091047022010806802801240880400120050022008), (19,0x7c83241600a90530290132088), (38,0x1f00e906002a41320910468124080029), (62,0xe405e01fc0f807803a81d20d8062030015209904882341000710300124080014), (95,0x60029812208802000e406e019), (96,0x9a03fc1c20d806002d01520a004c824812208a04201e40b204902000d402800a), (138,0x3c01980c0054828013209104202040f20710340124080014), (159,0x29006f03401600a004f0258124088008), (213,0x1f00e906483001520990488234092040), (265,0x13507f83c01800a9050022010808003881a009a0490220100048014), (296,0x9a02d00fa07901c00d4048014), (359,0x7f83e01e00ec070835c1980c806002f01680a9050027013209104201c40d00490220100070035), (388,0x1a80cc05a01e40b805802a814009e04d02200e006a014), (421,0x7f83f41e80ec070835417807c), (423,0x7c03c01800b0054828013208404001c40d0057027813409204402000bc050014), (425,0x7f83e01e00e106002a41400990488210100071034015c09a0490220100050014), (427,0x8003fc1c20d8068028013e060), (453,0xf807483241800a904c824410806102a8140092040), (454,0x3541800a904c81f0080034), (488,0x1fe0e106f83000ac040), (734,0x6c028013209604400d402a005), (813,0x2e00f00670300100071036014008002f), (934,0x7c83a41600a90530290110028), (973,0x3e41840a905302901440920488228110028)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cb08ff84b7404c607d9048d831d415e207dd005c80b1c055a02af03f584b7c0aca042f05f8403060f9a0189043780c840fe6025300e480454018207e7025e81324001500c183e78418c1b3e07c903ff844c40f9a0189012980724064207f30437804540182036f07008324c05a6028303e583154214608ef0864849ec052e07e103ea82764062a07f5019780cb4001e10710925820a410be07e5069e8123412d204d3050c84b740fd607d9048d8452415e20a1303ee83dec017202ad029a80b1a022b07c903e681f2c0f9e106306cf831540ffe1131085b8130c01c2082103f3803e4001e107e8060c1f240f9a07cb03e78418c1b3e0c5500e481ffc2262018904378094c00fa04d3026481f940fce000f06b6401f60f9207cd03e581f3c20c60d9f062a807240ffe11310477821bc2192127b014b83c9c0fc207d504ec80c840fe6031503fa8094c065a000b069e81f9c20e21007042f8215c10b6028300908331c25ba07dd0014c48ec0fb1000b83e481f340f9607cf08318367c18aa01c903ff844c411de086f0864849ec052e07e103ea82764065e0315012980cb40fca00e10410835b41ab60f75000680a0c05a607d908458246c15e20535029281f740fd600b90830400260496001703e581f240f9e106306cf82a140faa07e10454843241e4e127b049082764041a002904038002c0012080505f383564145209a9060c82d6c15ca03cd053081f94022a07e7048781f640356034f039984e3417ba06fd052d844040fd602df03ee8106c0a4a02cf03fa801f4039a0e608014c08340496001703e581f240f9e106306cf82a142192127b031c81fd401820793014180a640052080b001880cb40642010d03f481fcc0a66079483c9c08340496001703e581f240f9e106306cf82a140faa07e104548432424f609d9039980cb40642032f03f981e4c1c960115001881fa40f3b052d03cac15241461079383ea81f3c0f9607e1045480cdc067207d903f3821a404c2027308ff8218c0fca08c5078b815341a0207e9066e8343a0e670bbf039981d96066e033903abc1f640eab026103f341cce13520e4b043781bae202207e4831cc092c002e07d503e781f2c0fc208a904ec80c5400520bbf094a81f64066e03bd03c9400a60f9607c903e78418c1b3e0a8503ea81f84115210c9093d8276405be02990019800a4006207e90296816f4253e0ae301c0810640836102a814cc09fc0f9607c903e78418c1b3e0a85090081f540fc208a9086483c9c24f6092104ec8404c0fca08c5064583acc116e0f7d0073803b40fd20d01067b81fcc12220251020d80f52041b024b000b81f2c0f9207cf08318367c150a120103ea81f84115210c9093d82764099604d5026d808340fce07e5044d844040532053700df803040fd607f501c080c5404b605bd080982efa053307cb03e481f3c20c60d9f054281f9401c60825000b848040faa07e104548432424f609d9067f8300c00660029001880b4c027607e90095814b40a9610fd02de84a7c0a0e07dd01c0810640836029901a9c41840fd5020d826a81f94113604cb03f38092c002e07cb03e481f3c20c60d9f054281f540fc208a904ec80024100a0115010682efc199a025b0858408360f9607e103ea81f3c13b210c9045481f2420c60d9f05428002c001203cd026a8092c100a011503f28038c099607e7000b849ec050602df010681fd40182035305e5849440fd60639029280e040aca12028106c0b7c050604db012581f2c0fc207d503e782764219208a903e48418c1b3e0a85000580024079a0a5b026a82014022a07e500718132c0fce0017093d8248404b606eb043480d3c041a07eb0060815940a4a038105e5849440c7212028375c24840fb20337064e80ef40db70901035fc327c0cff094f01f34083605be0283026d8092c0f9607e103ea81f3c13b210c9045481f2420c60d9f05428002c001203cd052d81354100a011503f28440401c606fd026581f9c002e092101a7808340fd606e1029280e04193a0fa5003e8073424a103cd8490810640a6a0f9501ce40836099607e7059e81d0c139607cb03e481f3c20c60d9f0542813540fca00e3044d82094002e0285009780c3405be027f012582014022a07450365800240d8e000b036981bd414a604db088081bf40e0a0709039381c2c0e5a120103ea81f84115210c9079381b9424f606dd049081b5c13b206c1037981ce4069e071703f5814940702099d038d843f40da2041b01e681ba40fba06eb012881b6c15ee02a7091a82c141cc600d3039e81fcc0e66105f038981fa4041a013d014c81bbc0a920723039081be40e62050d038f819d609d60625838781afa0aa30921026f8172c2691021384378351404d211fe80eac0734037601cf089281fc4042607ea8060c1f540f9e07cb03f0822a40a6e01d503f580304039a01cf03f88084e0832099c80eac14dc219207cb03e481f3c20c60d9f0542848040faa07e104548005c13b201bf00db807040fe207e9020c80524200a0c89062a822d411760e4b050d81f940baa05d300718007a0183021303f9822642192127b029b81f2c0f9207cf08318367c150a07d503f0822a413b2038102de807540d4a06a1034e81fc41b6201c9006081fa409aa104480eac1f2c0fc207d503e7827640f92106306cf82a142192127b045480e040b7a0565079384804002e0a1902d58275c234a04cb03f281f9c104a00e300ea82db40832041b009b809440fe10213886483c9c0a6e07d503e781f2c0fc208a904ec81a64042607eb01c0828641abe055103f483ddc039603a28109c1a640a6e07cf03e581f840faa01bf00db81fc40fd2041906ae815241f3e0c7f03068284c0c4a061f033f824bc1b1100c183e581f840faa07cf04ec81f2420c60d9f054281f9401c612010109803040fe2069d020c8432424f60537044d822a4002e07f300ea81fac036e01c103f48052418aa101307d540756150a00e304128267414320cf9090b84cea018310c90793849ec0a6e07cb03e481f3c0181) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x82104378003c00460813040a800041022118d0911846ec052e031503fa80cbc04a6032d0131806240fd602ad016380b4405aa02db005983d14036601b10048826ac0316014107dd820cc0259018984778159414321265034481a2c0c5e0635032b8368c24c5011584378432424f607cb03f081f540f9e09d9019081fcc062a07f501978094c04f2) (ReplayFast.packedGroup 1 0x2ce0b5a020f02a982b0c01de012a8048c432424f607cb03f081f540f9e09d904778246c15e207dd005c831d420c60d9f03e481ffc226207cd019081fcc216e))))
def a3 : List (Nat × Nat) := [(4,0xf007483841800a9050026412208403c81c4092040), (5,0xf007083301900c0054828013209004282040f207102a8140092040), (20,0xc005b82a4148099044010005c028), (62,0xf007083201800a9050026412008504081e40e20550280124080014), (72,0x4401c20cc064830015e0a904c824010a08103c81c40de05802a814009e040), (89,0xa604001fa0e106f03601980a003f01c80d806a03301800be05a02b01540a004d021008803c00c), (96,0x1c20d106002a414009904802141020790388154092040), (138,0x8883c01c20c906002a414809c04c82040f207403881b00b00500278134080011), (234,0x1800a905002641220870308164092040), (265,0x2e00f006001fc0e20680280134080011), (425,0x5e01f00d606001e40e806802c0100070037), (486,0x3e41c20a9050026412208804380a0030010), (680,0x1f20f107082e01520a0048822010e028), (786,0x8003fc1fc0fc07d83e81f00f707a03c01de0ee07603ac1d40e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c80638310052), (826,0x2000ff07f03f01f60fa07c03dc1e80f007783b81d80eb07503a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c4035c1aa0d3), (831,0x74839c1600af055029811c02e), (863,0x3c01d40e906702c015e0aa05302380dc02e), (877,0x3c01d40e906702c015e0a604702340dc02e), (885,0x2e00f006603001000710340124080030), (938,0x19c0c003881bc08002f), (939,0x19c0c005701c40de040), (946,0x30012208f04381c40de040), (974,0x7f83f41c20d50680280132060)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76d00c281f240f9607cf08318367c18aa086f091180894027a0d0900d9c09e405061306809ec1edc0fa2052d03e781f2c0fc207d503d9809341b6207d7020c827641912103d0098c22ec16c1007f83d581edc0eda089b03e481f2c0f9e106306cf831540fc207d5007081ec4038a01e3003f80a640a9a059302cc8166c0f66024d0125836c40fe607d70193806cc0c9a07b900988015c0fa2127b04ec83cf410ee10968098c01fc0a9a07f30193816540b0601e300e2803840f56076d04108226c030a07c903e581f3c20c60d9f062a821bc18f60279011b8046c02660113009e804c2036707cf08318367c0f920415020c81034083a07db03e881f7422ea02eb0991401fe0f9607c903e78418c1b3e076d03db81eac0532024d03eb836c4049607b300f18071401c20821044d8061418aa086f003f8488c0b3e059102d2831ec04f2023700288046c026602e90089804c4024e02a303e8806cc0fd6013d0193845b413c2040d020e81f6c19fa07dc809ec049c0f4e07b70437808cc1aaa013d010740a8e0b4e059f03eb81f3c0f9607e103ea849ec083209d901d580ebc22ea0a1b03268193c0f76060b04ab82b6c1c1610230108c241c07a5007f83e581f240f9e106306cf81db40f6e07ab014c809340fae0db1012581ecc0fc207d5003f8161c0b1e0211002b81f44083209d901ce8286c0c9e0a0b045d81e3c22f1025381fd8437a0423058701088162c03c601c50070806140f9207cb03e78418c1b3e0c550437831ec046e011b011980c6c064e07f503f98491c0aca10ab03f3401fe0f9607c903e78418c1b3e076d03db81eac0532024d03eb836c4049607b300e28038411360185062a821bc04a6059d025e8168c0fce007f063d83c9404f20051008d844c415060d03008983a140fea07a703f58189c1486064f01c081074190607d0803fc1f5c1042089b00c281f240f9607cf08318367c18aa07e103ea8015c044a07d107778106413b2007e814cc071401c20185062a821bc1dea022506b74094e04a607d103db81db410de07cf08318367c0f9207cb03f081f540f66024d06d881f5c24f60419029a82764073a0a1b02d98282c117606a903ec82a0c200611748129c078c0f5607b703b68071401c20821044d806140f9207cb03e78418c1b3e0c5504378015c18f609eb013c808dc00a2011b009981ecc049a0db10089804c40f4e012700d981fac0a4605b3019981a7404660d5503fa8080c041f07b50106c12e40fcd01b383d580384038a011303d381f5c0f1a07cf08318367c0f9207cb074284c1401fe07e703d282a0c03571313025b4050e10de0db108b383512010708210040c003c02860cbd089840046049607e503e481f2c0f9e106306cf831540236086f06d3804ec023a02830410805ec113607d900c581fd40106082b0851824cc150a1201007182a5c26d2012f01b4821e421c608c300118311c20120011010f801040fce0fbb072c8210c09920ab70139821cc0102127b0864801ca0317086f018a84aca010707d901258046c050607c903e581f3c20c60d9f062a81f941042017b044d821bc0d32008303f384b742012018b026f81de420e50083834c8092c0fca07c903e581f3c20c60d9f062a8046c10de0da7009d80a0c11360569004180cb4189a0a3903f4813240a5a05b28041c1f640496028303f28226c1cb20083026483cb201070569034c81f64049607e503e481f2c0f9e106306cf831540236086f06d3804ec0506082100bd8226c1cb20c3300d58132c0992052d04c9832c400460c47013981fa4226200830008817c401c20e8703ff84804152e068b050e8364400820439041683eea03570569034c81f240f9607cf08318367c18aa011b06d38047410420e5906198132c098605370296832c4004607e9089882a0c26ae120104fd83dbc0fba127b005e8466203170699008d80a0c1042017b044d821bc25ba100903bc8258c09be077f073a819da031307e502a48057e0aa60e4103f44056e0ad60a1304c984b7c0846107704b982f6a029f07e3007c81f240f9607cf08318367c18aa016d0437831dc0506027308ff8217c0fca04d50838405060afe056b0092c284c1326092f033b4048e0d120115821784b7a01670581004fc49940d150091848d8173c12c612a28000c0c840fe607e3085b8208410de015f029981f3c20c60d9f03e481ffc226210a303e581f840faa09d9018a81fd4065e0253019681f64000203b501d880eac231a0d3504c9804cc20b2104904b1813640fd20def02a984c9a000307d9019081fcc0fc610b700af8094c012204d9026d800041a69009183f1814cc064207f3086280cb4065e031503fa8350c0fb2026103e78418c1b3e07c903ff844c4001e10b700af8229c0f9607e103ea827640f3a0a3102d581fa40aa6056502b6815ac0fd610d50083806e41be20b3900488056c005f0def0824400060a66032103f984314065a032f018a81fd41a8607d9013081f3c20c60d9f03e481ffc2262000f085b8208410de015f08dd843241e4e127b01298136409b612dd013c809f404fe0287001180004102a0813059c8053c010e056d041b8048c1092084b0421835741f7607e9001780a5c012202bb004f402460f9e106306cf81f240ffe113103e681f9c001e032103f9842dc104211bb02998428c11de086f0864849ec052e0f2703e581f840faa09d9018a81fd404a6032d03e981f7c022a118d00118488c000208150409802440fb212dd0130809f404fe0285014380a24010e0085059c8053c1092084b04228210c1356056d009183eec1aba0833001783644198e009f00cc8028401de07dd020880ae4114a042d0707803641576099a8048c1f3c20c60d9f03e481ffc226207cd019081fcc216e0821043781f9c001e10c9093d80a5c11de10a308dd804540046081508c68488c0a6607cb03f081f5413b2031503fa80cbc04a6032d03e981f7c12360c75057881f7401720091013980a14050e02df059c8053c058e056d041b8048c024a02ad015180aac0165) (ReplayFast.packedGroup 2 0x86f03b681edc0f56020f063d809e4023601430119808d40636032703fa81fcc1b1a0cc50499824bc0cb20a1306f5804f40b660c030151c12f40fcd023383db81f240f9607cf08318367c18aa086f03b6831ec04f2014304108226c0a5a07e103ea836dc221a07b303eb849ec13b20419063882d8411520a85045d8038c107e11e48107c1eac0f6e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xabd08774083e09a60965035680ba40236052d02a383354206e064d03ed8242410ee04830513848a40436010c809ec1f440a5a054700c281f240f9607cf08318367c18aa) (ReplayFast.packedGroup 0 0x4670ab906f5801ec105a))))
def a4 : List (Nat × Nat) := [(0,0xe106002b815209904282040f20710278120080011), (8,0x14907e83841b80cc06002b81320790388124080011), (23,0x2980f107083601920a904402140e205c02a8134090011), (63,0x1c20cd06001c40c20550268124080011), (64,0x5540a603300de06c028013c09a049008803c01800a), (65,0x2aa053019806f036014009e04d024804401e00a), (72,0x8003fc1fa0f1068032415e0a9), (79,0x8003fc1fa0fa07703841bc0dd057824811407e), (89,0x8003fc1fa0fa07703841ba0af050824811407e), (138,0x3fc1fa0f6077038417e0af04e024811407e), (145,0x8003fc1fa0f607703841bc0af04e024811407e), (146,0x8003fc1fa0ec070837c1b809e04e024811407c), (152,0x740300170097044021c080028), (158,0x70835419a0c003881840b004d0248100030011), (160,0x4001fe0fd07603841be0d104e024811407c), (161,0x2e00f807803000e20610268124080011), (167,0xf007083441900c003881b80d00550278100022007), (173,0x3fc1fa0ee070837c16c0b4057828813809204501f806e035), (175,0xa603f41c20dd06a03301800710268124080011), (196,0x2980fd07083741980c00388124080011), (197,0xb801fc0f2071034013405e011), (213,0x3a01bc0d0067832818c0b8054821c09c028), (217,0x5540b8832012006802c014009a0490180044014008), (262,0x7703781a00ca063030009c040), (263,0x4441f20f107703a01c20d506683201800b804c82000fa07803601a00c20500260124080008), (264,0x3a017a0b80548290110028), (281,0x2220e106d02a814c0a104c824811406f03601a80cc03c01b00c004e0240110030014006), (297,0x3dc1cc0ae053825c10c026), (332,0xaa80f0070832012008a03881a00c2055026812402200a), (337,0x1c20d1066830009c040)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b103e680ed40f9e07cb03ea81f84133e106306cf81f241c660cab04f98482c0fce044b066882d8c055b07ef067581f9205570c690107c00c4030b041703ed401060a6a07cb03e481f3c20c60d9f05428248c0fae083d049281f3417ae081f048f81f6410c207d503f0822a40fc6099f026c82ffc19a20cb70910822f40fce001300c281f74193213010548832ac272a05bd0020827f40fb5018583f1814d40faa07cf03e581f841152099f065b81f9c0f92106306cf82a140fae083d03e682f5c103e08610207806141956139508cf80104008a0ca880c2c103c0f9607c903e78418c1b3e0a8503ea81f84115211e5054c81f6c243a108480b1c1f3c0f9607e103ea8292c0fc500cd820780e6407260b6f04f8401460f9207cb03e78418c1b3e0c5500b18133c09a605a3002881fbc10de00cd01418047402360bc5062b81fcc13c20225011181f6c177e0a3906798098c10b2085f03ec8008c26ae000f0541844c4114e0fe108d181fa41a9e0bf301f34033609a607ef04378133c00a2058b02d1816940b3a07c903e581f3c20c60d9f062a8058c019a0bc5096a81fcc0fea014703f48083c198a0d8d00c2809ae1266099280a3c058c038a130c8066c058c0f9207cb03e78418c1b3e0c5504d781fac0fc207d5013c809ec18ae0057011181f44021e010d0803803ec267a0a83089881f64114e0381040f82034204211a304f88480c13b2062b011981f5a00a304d303f7821bc0b46048d02d281f240f9607cf08318367c18aa016303f88459c039a02a706018043c021a130d080381fa41506113100758203400a20279013d80b7c18ae00570066809aa00a307cf08318367c0f921131040f8073409a607ef04378168c091a07cb062a8058c178a0bbf051c81fcc04aa014704318217400460c1f0028801cc0fb60057006384d3c14bd02a783f8807340fde1167043781f240f9607cf08318367c18aa016301418047405a6011b05e284b54177e0a39067981fcc0fea026304318217c0fb2002309ab8003c150608a708d1826b4084a07dd091683a7412360d3701f3809de11fe067280c2c1fbc10de07c903e581f3c20c60d9f062a8058c135e018500878401c01f60a8308988480c103e027703f88459c1bf207d901a2828040862042f03fa844bc1f310293812d8263425a90277890181fac0fde086f0521818ac0c5a07f503ee80c6c25aa02790186840c4186200d505004083e09aa07cd026981fbc10de07cf08318367c0f9207cb01118073c00e60c5680c2c058c0f9207cb03e78418c1b3e0c5504d781fac06fa038903e882a0c039e10068093c28b40876095b08728049c0905013d886482eca019b07f103e8814b40f9207cb03e78418c1b3e0c5503f081f5409aa04cf025e8043c021a07e704c384cf4200e00fb03f581f6422620a8301c081ffc103e12010405840c42346027704f883c9c185a09d9006684a5a00e707d100c281f240f9607cf08318367c18aa086f013c801e40596011b003981fc422ce01cd009e8083c054e0bc5026980a4a054f07c903e581f3c20c60d9f062a81fc4039a007b02a381f840faa07f304b4809ac11520a83046383404139e04cf014ac401c0fcd026b83e881fcc208607f100e6801ec0a5a054703e78418c1b3e07c90400844c42402029503ed82f2c054e00b90062809aa054f07d103e78418c1b3e07c90400844c4240207f3029681f2c256e007103eb843f40fba02a7015680abc0fea07eb034c8159414060b2f04c98043c06fa0297822a830e200e310c900384032619d200c9095b80b14052e0506814ac25a41e4e0c1f030c80dc42192007100628033413820f728149c1fc4039a007b08b381f440a5a054703e78418c1b3e07c903e581f840faa0bc504b281ebc0906010d0463822a4150a12010405809dc1e4e03710864801c4019a0ce8813bc1fc40fa207db07d4842e40172026b83eb843f40fb9020f83f88073400f6116702968151c0f9e07cb03f081f540b4a020f03f982f141132096503d781f0404ee04830087809ac118e07a9045480aac052a029308268141a055705a502c88169c0fe201cd03e781f2c1d3a02c903ee837dc06fe120304d780a940fce07f50344848240437042106f54083e0a8e05a504bc8169c22ce07cf03e581f840faa0d0104898231c1152020f03e282f12041f096901d780eac0fe2054703e781f2c183e0a07033981f6c13260941069b84adc17960deb074e803140192112f049581f74188a07d6803dc48a40876010c8039c09e40a8e07d1043781f3c0f96007303f9825a40c1a06a90662832ec122609330497801ec0b4a03ab06f58264c128207f5024380c6c0f6e0d08803dc01cc0fe606a90306832ec121a0547068a81f440a5a07cf03e581f840faa007b03eb827640832103d080580f5200f7007303f981aa40c1a0cbb0489827840fb60969008d801e40fa2052d02a3806140f9207cb03e78418c1b3e0c55043781f840faa10c905d980aac176a0c7f03ee818ac172a07eb04cf806ec135e09e9009e81f9c245209ce8039c01e404f207d102968151c030a07c903e581f3c20c60d9f062a821bc0fc207d505e280c9c113207b704b28134c0f8607af03e08411c04ee07d7013580aac041e021b03008309c0fb6087705da820ec0fba007305ca81e441b2a08a90542822c4103e0ab90423801ec165502ab83e78418c1b3e07c903e58103c083e119903ee4086e10de027900c280c9c208e07d705e281f040f5e07c303568046c00f2052d02a381f240f9607cf08318367c18aa021b03ed82ebc0c261229021f8194c13d20a8503f5848040c560233864c81f72043707c903e581f3c20c60d9f062a8061404f2086f05e280c9c113207b703e181ebc04ee026b01078411c0fae04d304b281ab405d2007902968151c0fc207d5043b82ed4107607dd003984d0c0f220b5301198086c03760a27011ac326c0fd50233844181f5c0f9207cb03e78418c1b3e0c55003c801cc1116011b03e980434232a122908988120c12f2081f0480811e40465) (ReplayFast.packedGroup 3 0x24d80e7805fe049a017f008641066124a08b3045c83b0a082b086b002b8337a08230a030339825d4126610cf02844103e11e60447057a41036124a105281ccc44c4006201a58541844c4114e0a948027c3abc034a0d668025c012c009e03938063849ea0497092301258174412fd038983ff820f4103e128681b4c2e640f99035584368354a069f07ff04128038c15190345831182922049f024f00658486a065f07ff054b83c6419fd032d8193805fc1f65032181aa82f8205d708d5087940b6e0ffe07cd090083d4424f502d583e78418c1b3e07c903e581f3417ae122a8168c2414121612108167c23ec121605e70165c2684164902c788288252413420b448162c2514128e060905ce84cc2055f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5eb075f847fa08ff0bc90225c12bc088f047f0097410fe1242091b03e6840240fb10439841f832120863015d02e6817241805041f844f8107610ee02e480b2c05942169) (ReplayFast.packedGroup 0 0x47f80e58073c0fd6045503f481fb40ac6134105ea811fc0bda))))
def a5 : List (Nat × Nat) := [(32,0x3e41e20e8070830016209904201a0090040), (37,0x11803c816005002000c8058028008), (39,0x35019807d03c81600aa050026812402800c), (40,0x3841a20cd06002400d00610278124080011), (56,0x2500e106002640d003801800a4048008), (57,0x8883841aa0cd06001c40d00610248100030011), (61,0x5201aa0cd06283000d00580280124080008), (100,0x17807e83e01b80d806a831014009904a021c100079034016006a018), (102,0x7c839818c0b905702a01440a104c823810e029), (147,0x3ec1d80dc06d03541a00ce066832418408c), (158,0x2500e106002640f204901a80c0052008), (163,0xaa814806401a00c20550278124014008), (177,0x7c83a019e0cd0600264090040), (178,0x5c00fe07d038813c092029), (191,0x14806401c40c20580248110052008), (194,0x1f20c005c8264080034), (210,0xaa815504501100480140060028010006), (263,0x7c830017209902a810002a005), (269,0xff070836817e0b7050826412408a), (281,0x2500c005b02a00d004001800a4048008), (282,0x2000f907a03601800b704c81e00ac040), (293,0x8003c41c20cd05481e40d2049), (294,0x14806401c40c204902200a4032008), (295,0x5402600f205802480c005202000c8050010005), (309,0x3fc1fa0fb05e827812408a), (315,0x4001fa0f4076037015607c), (329,0x3f81e008003f81d80e2068030817809e03e), (330,0x52019c0c806001a00b00490200044010007), (331,0x7b03781ae0d504b021c0ac047), (339,0x14908003e01e00dc06002400d00610278124080011), (341,0x1f20d8060026412c08802a810002a005), (342,0x11007803301800900200080022008), (343,0x11007c83841aa0c9060028413208702000c0018008), (354,0x10007c83cc1d00e106e03601aa0c205102500f0054), (355,0x7b83c81d80e607203581940c205b02bc14409e04e024811406a), (357,0x1fe0ee07603ac1940aa04f027012408a), (359,0xff07583281620af04f027012408a), (360,0x1e80e807283541920b1), (362,0x11006002400a004f02000bc052005), (365,0x30013209002a814009204001800a0040005), (373,0x35014209804a82100aa019), (400,0x3201500a104c0224022008), (406,0x3c019007d03881a00c20580248110060008), (407,0x3200d0058027812408802400a0030010005), (418,0x7c83cc1700b705a829812c036), (423,0x58409a0490120050010005), (426,0x9402a00e204901c00a4048019), (436,0x3c419a0c00500220080010), (452,0xb0815409202900c8044010005), (457,0x9903c80e4050019), (460,0x15502aa08a02a811006a0240060028010006), (518,0x4001e20ec0740384122070), (519,0x1e80ec07403941aa085), (520,0x2000fd07a03cc1d80dc06a831016809804201f00a8014), (522,0x2a0130068030816006a02900c8050022008), (524,0x1e20cd063824410e010), (526,0xbe03f010007d03d01b00b8035), (527,0xbe03f010007d03d017009a035), (536,0x2aa05201f20f107482280b004f0268124014008), (540,0x4a409a04901a8064010005), (543,0x11006002c41520500278100018008), (547,0x2980eb067833019606c028013408800c), (549,0x2980ee075837819e0cc06302380d8050027013408800c), (575,0x5c02980f907803a41b00cf06103001520a2047021c0e206c03401640ac0500270134092047022010003200c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89b03fa818a40f9a086f03eb8106c0f9607e103ea81f3c13b2048703f18005c1c920f27093d8418c1b3e07c9013681fb40a6a069d05b480b040ffa0cb10542809e411de0273096e809940fce0569034881a24161e096d021481fcc18e6029f01d783e1c0c3604ff061940b060a6a07cd0410821bc0f9207d7020d81f2c0fc207d503e782764090e07e308318367c18aa127b089882a0c0ffe00e3090080dfc23ca0ceb06d380114145d026d83e6820840fde086f03e481f5c083607cb03f081f540f9e09d9024381f8c20c60d9f062a8005c24f6026d093a8303c00b20045089882a0c25a612c103ff8038c2402037f03f581fa41f9e0fb48136c1fbc0fc60279008d82f141a2e07f300e8c361c0fd100df83e481f740fae041b03e581f840faa07cf04ec8121c0fc6106306cf81f3418aa0017093d8486414160b6105288218412160905049181f641c3e03c301e081fbc150602c1006f8226c1962011b0174809b4237e025d03fa835440fda01d1034a81fcc22ea01eb043b81fa40a6202ed8513834aa03a30d5103f681f8c25ea01d10586409b60fc6026d03fa840ec0636031d03f684bd4265a07eb03f48091e036e02468136c1f8c0d3e0d51058684bd40fda01d180e8814c40fd607e90123c03fc1ca100df83ee81f3c0faa07d703f081f2c13b2041b0505829442432086104858241412460b61070f80f0c078202c103e681f640f92106306cf82a0c001a07ef047d830dc090e07e3000b8392424f607e5061081fa4096e00df01368091c0fea069f06a884bd40fda07eb019381fcc24d611cf0124c055402a611bc8123c1f940f9e07cb03f081f5406360311018e81fb40fe6053502594037e0f9a07cf03ea81f5c0fc207cb04ec8106c141607d903e48418c1b3e07dd05b080f041506000d090c8248c0fde03c304308121c0fc60017006f80974236e11be806fc1f5c0fba041b03e581f840faa07cf04ec8121c0fc60017050581f640f92106306cf81f3418aa1219043082d840786092303f780f04150611b903f3849ec1c920c3705288242c11f60e1f048280b040fca0c2103f4812dc04920247000683c9c0fa607df03fa835440c52126b03f681fcc19ea01c5044c8079405e602ed017483ca4238e11bf01188303c00b2004500298099426a6084d09698033c011607eb06e18037c157e042d006c82f24110a082d07af8306c21a504b783f281f340fb2000d03f781f240fc607cb03e78418c1b3e0c5503f081f54096e07ed025c846e4091a07e7012e81fd424d6114c825cc1f8c0fc207d5018d80c9c066607f503f984bd424d607eb08e780564181104b783f281fbc0fb207cd03e781f2c0fc207d5029a835440fea025d024681ac42072103b0259c1934140e060b0851826e40a9a0adb04ad812be1b7208af024241236177e11bf013c836f2058307cd03ec81f2c0f9207cf08318367c1506000d03f781f5c083607e103ea82764090e07e3062a8005c24f600a3006380b04058602bf06ff846e416f607e703f48038401d20e0103f28273c06de048d02a7815340fe6087706ed412360fd207cb03e481f3c20c60d9f054181fbc0fc607cd062a81fb403d20e37002c84b4c0fd600ff0604847340506117c8243c1f5c0f9e07cb03f081f540ba612ad090c82d8423aa07cc823fc1f5c002e07cb03f081f540f9e09d903e981f240fbe07ff01df83b02082f07ef000b81f3c20c60d9f03e481f2c1de60ef501ebc0efc150903a3805c84e7a074300e100e28266206bb07cf03e581f840faa115103f940af60aea033f0259409ee10c609650095408e60f9a086b002bc015c18f501dd81ae8063e0b0a04b080aec0574213d0135803c81f2c0f9e106306cf81f2417fa052303f081f540ffa07ff0412820f415060cdb08c8800d4006207d103ed80e04082e02ab01d0826940f9a003f84358416a005712b103f381ffc1b8a07cf03f08038c023a003f03f78172c0bb205c903eb8043413d20111041e81fac08aa0cdb0295804d40fd2002b068b8063c0fa207ed01c0813240ac605b105d68299a026b011d007184ac4007e07ef02e48043413d207eb0295817640fce0825009a80774039e07ed02648158c0b62054902a3808660a960cb503f940776023a00e30958800fc0fde05c90086827a40fd6052b03ff8172c0fae083d066d804441b8a07cf03e581f840faa0825003c81f440702037500ee80e7c074209a503e6821ac1c660bfb08c281fb203bb07e703f5811540fa20381064b81fd40faa07e102df84b3c19ae05b505c882c8c0bb20135011c8190c0c8e0e3b061c81fb40aea057700ed8227c062601eb011580764230a08b101d14076e0fda07cf03e581f840faa07f3082b845440ab208d3056d82f6203b3012b04dd83fa2007f12b103ff837140f9e07cb03f081f5401c6011d001f81f5c03b205d301eb81f6c021a09e9021c820fc0fd607d1066d814ac13b2038107d1846d2007f106303f3801e4104a07ff06e284a2c113612b103f081f5401c60135008e809ec10da003f03f5827a40b92045d02e1816e408ce02730137809a40fea05f10258812d40ad207ed05e281fcc137601e300f681fa40327060d08c0400fe10da106303f3801e4104a07ff06e284a2c2562027b0226800fc23fe05fb02ff8064c0961003f83f3800fc04ca05f503ec400fe0ffe0dc503f38113420c60079041284a2c256200e3008e8064c09620467008882224007d019383ff837140fce044d04368418c00f2082509458226c256207e103ea8038c026a011d011c809ec0aee056302b981fb40fea031b0808844140b9205ff03f4827a4049a04b503e880e04259e0b53023a8111a007f07ff06e281f9c089a083d066d821b420c60079041284a2c113612b1007181ff4026a011d013d812c41792046702ff804ac021a09e901378064c0432052b087680af40fda01dd02658076c0f9a003f00104076620c607e7003c820940ffe0dc509458226c256207e103ea8038c026a011d013d81f5c1e4e0e3d02e981f44021a09e900888076408fd) (ReplayFast.packedGroup 3 0x4b983e78418c1b3e0c55000b81f840faa09d903fe82a1418e207e9025c8303c20e2011b03f3812de18ee00ff0082812da097307cd03ec80034100207f5031481fbc10de07c903f181f2c0f9e106306cf8315410be084d025c809bc04e612dd034f809940fce04c90214810b421a6008b008f831dc01fe0105074881faa099307f503f7821bc0fc207d506bd81a240fe60569068881fb2097307d903f1809f405060087063b8098401fe010503f3812de1c8e07ea8259c0e0c2589026d83e681fbc10de07d7020d81f2c0fc207d503e782764090e07e3000b8418c1b3e07c90410809b4058602bf080883bcc04f20c0f0898409b60fde))
def a6 : List (Nat × Nat) := [(21,0x4a41f20e9060014009c04d0248100010005), (31,0x8803841420990268124052011), (43,0x8802400c204d0180064022008), (111,0xf9074030013209002000e406c028), (154,0x4a41f20e106b83000aa04d0248100052005), (174,0x15502900c804281a00aa04f026812405200a), (199,0xee07083641a00cf063028411c04e), (201,0x1fe0fd07c83981c80dc06a830814407c), (232,0x1fe0fd07c83001700b704c81e00a8040), (236,0x14c07883b819e0c604701b00b8050027013408800c), (237,0x8003d01d80e607203801b40d506002780f8040), (238,0x7703841b20d00678318160091047023009c010), (268,0xa603f01c20dd06a8330180050026811008000c), (284,0x11006002400c204d02000a4032008), (291,0x148064015c0aa0500268124010007), (292,0xa782b812006e028012406002f013004401c007), (310,0x1f20f0072030016e09904801f80d004d02000e405e028), (317,0xa603c41da05c028013408800c), (350,0x77035c1a00cf065027c12204e), (352,0x7c83841800b704c82400e204d02000e4050006), (374,0x17c07f83e41d00d806a82e010007d03c01b00b803c), (430,0x10007a03981c80cd06002780f8040), (464,0xaa03500e806102a8134092014), (465,0x4c81e4072037), (491,0x2aa0300152099048822809a0490228100014004), (523,0xf0064030015209904882000d00580268124080011), (575,0x2900c80600264122085034016009a04902000a0030010), (579,0x7c83241800b805b8220080028), (582,0x1e00ae04802000e206e03401400920300178098022007), (599,0x1d80e106e036019a0ca05c02dc13e099046022010a04c), (601,0x7f83601ae0cf06302dc132056), (603,0x5201fe0f906783201800b704c81a00aa0500248100010007), (604,0x7f83e41e00e607203341900c005b82b815209904802280fc068024810006002f0130044014007), (612,0x2e010007b03c01dc0e6072033c1800be03f01a0080011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x113105428200401f2080f04778437415e207d901308473c029607eb06e8814a40aff03830521404260f9207cf08318367c0f9607dd03f081f540fae09d9024381f8c0fea07ed00a6833e40fce028d0462818a4255a05cb03f784ac41242001703fe81ffc1506037f09c683114121a04290210809bc064e010903f4846d4179e0577829481faa021307cb03e481f3c20c60d9f03fe82a0c06fe07e3067c80a34050607ed031481f840faa053105ca80eb4076e08d3008483f640376056d83f58156609ce053782b781472021307ed0084803ec01ee0bb706e88480a029b07e7014380a0c0fba062903eb81f540f9e07cb03f084ab40b9607ef02e282764090e07e3095882484002e127b08318367c0f92014704d781fa40fd60531063880e0c150a0dc5070f8100c0802120109c683e8c124e042902128244411fa101303ec809840a6e0455058d8477c14860ee505ea8081c0d06068100a6811ec1649053783e581f840faa07cf04ec831c41b8a07c908318367c150a07eb03f18005c0222010f0076807541fae04b781d68234a04db07f503eb81f540f9e07cb03f081f74083600df09568172c0fde09d9024381f8c2562001708318367c0f920c550437809b404f20283025b81f9c0a6e07ff0638844c4194607e8829bc1f240fc607cb03e78418c1b3e0c5503ee818a4002e041b03f081f5413b20a8506e28207c188a042503ec8004c004a03b300228141c2582053b052b81fa2096f08c503ee818a40f9607e103ea81f3c0fae09d9024381f8c255a12b104908005c20c60d9f03e481304096e080109908308c271a0c45089881fac075a03a904888108413d208d30071803b41b1d04b783f18005c0f9607e103ea81f3c13b2106306cf81f2411520a830638812dc0fd1026d83e481f740f9607e103ea81f3c0fae09d9024381f8c20c60d9f062a81fd40c5212ad02e581fbc0b8a12b104908005c1c92026d047f8243415e2138d03cd81f6411520a8301e1831c40fd2053703f981a54161e054b03f383a6c136609b9021480d720a97000d04378098425ba00f90427839c418ed053783f7821bc11320269096e81f9a04db07d703ea81f3c0f9607e103ee84ab40b9607ef0437823140b8a09d9024381f8c25620921000b8392404da07e701378226404e612dd0264c1f64097307830578409be0fce07dd03fa818a40fae05cb03f7817140f9607e103ea81f3c13b20e4903f9814ac0396069504b48311404c612ab0454817dc11de0b568136c1fd40c5207e103ea809a40fe6052b097b409a60fde086f051f83444065207ed029a80ec413a901cb83fa818a40fc207d503f9814ac029f069506bd4037e0fae07dd020d81f2c0fc207d503e782764090e07e3000b8392420c60d9f03e481f3418aa00df02e584ac40b8a07ef04378072c0fb2014f05e9812e40ffe08ef089880f54103a0907013681f9418e207e9063b80a0c02360c0f042f809bc04e612dd0134809940fce07f503f7821bc0f9e07cb031481a7c0992052b068881fb40a6a0da104ea414ae0f9e07cb03f081f540fe612f3092c409b60fae041b03e581f840faa07cf04ec8121c0fc600170291809b2097301cb00a781f640f9a07d7006f8172c0fde086f02e281f74083607cb03f081f540f9e09d9024381f8c256207c908318367c18aa00170724849ec150a0dc503fe84804103e04d9025c81fa40fea026d0298818a40fca0507062283f8c0852052b03f981a540c1a11508295c09e411320877095c809ca0583090d048881f840faa125b03f94072e0fba07d7020d81f2c0fc207d503e782764090e07e3006f84ac40b96091b0578823bc1b8a01cb03fa810941a5101cb83eb823bc1b8a07cb03e481f3c20c60d9f0542821040fde041b03f081f5413b2048703f181f3418aa0017093d8072c0fda031b028481fa40a62050706db80b040fc9050980e283dba058307ef018d81f340f9607c903e78418c1b3e0a85040f8371410de0c55000b8106c0fc207d504ec814c40a0e0021077b809e4178a0bbf03f981554068d01cb83e681f2c0f9207cf08318367c0fae08ef05428207c0ffa0dc50420824340fde086f020d81f840faa09d9024381f8c18aa0017093d814d40582050703f283d44004207e9013c8046c0a8e034705df80c44063a01c186c681fca029f07cd03eb8037c0b9607ef0437817140fba041b03e581f840faa07cf04ec8121c0fc612b1000b8392420c60d9f03e481f640382025d025c81ff4001a048d054280c5406360311018e81fb40fe610a3028481fa403960adb029181f9412d20a0700a782c620a4707cd03f7821bc1b7e021280a7c1f2c0f9207cf08318367c0ffa0a85046381fb40fde0e1906fe8053c0fcd01cb83f6814d4100207c903f181f2c0f9e106306cf81f3418aa0017020d81f840faa09d901d580dec073a01cb001e835b41cd210a703f2414262146053504ec80db41b72103e825cc1f340fde086f03e481f5c083607cb03f081f540f9e09d9024381f8c20c60d9f062a8005c150604d901e081fa40a62050707f184ce404f2031b018880c74042607ed03f981f941a9e0cc106c6407060fb207cd03eb8037c0b9607ef0437817140fba041b03e581f840faa07cf04ec8121c0fc612b103e48418c1b3e0c55000b8392424f607f50314809b40fca04b9089882a0c0ffe1201040f8311406fe03c10210810b409b207e90298813fc0fce050909ab836ec1d2607eb028383f8c023611e50087803b4038105078022846cc145d01c183f281f3c0f9601c100dd828bc0a0e07ec8284c1f5c002e07cd03e481f2c0f9e106306cf831540fde07d9040f813fc0fce0531090081ffc0fca086f020d81f840faa09d9093d8008c04f2008f08f28022c01da084f013780afc0d3e0c7f03f9834440fda0d4d0283c12f424120dea827fc0984201904d983e681f3c20c60d9f03e4844c4103e120103ff81f2c150607e3062a81f5c002e07e103ea8276424f60031007382a5c203e0e390088412e60fea07d903e681fbc10de07c903f181f2c0971) (ReplayFast.packedGroup 2 0x7ed046281f740fea062909568172c0fde05c5024381f8c256209210724849ec20c60d9f03e480a0c05ea010907c681304249e03ad01d480ce411520a83063881fa4038a1175091881a54161e096908a583b6a0213028703f681fd40fae07d503e781f2c0fc207dd09568172c0fde092104ec8121c0fc6001707248418c1b3e07c903f3805340212))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7ef03e781f2c0fc207d507c681304075a03a9050481f6410d20bc503f981a54161e096908a8826cc0c8a06490295823fc25c9010983eb81f2c0fc207d503e7827641d6a) (ReplayFast.packedGroup 0 0xa6c1fd40c52))))
def a7 : List (Nat × Nat) := [(111,0x7c830013209002000e406c028), (132,0xb883e419a0c005c026412207e02000d8050010), (166,0x2e00f907803a41cc0e406783341800b805b82c013209104602200fc0680308140080010), (167,0x3fc1fa0f907b03b81cc0e406102f814407e), (224,0x8003e41aa0cd06002f00f8040), (229,0x3e41dc0e607203341800bc05b81f80f8040), (308,0x2e00ff07c83c019e0cd060026412207d0340140080011), (310,0x1f20cd06002640fc04001c80d8050011), (311,0x3e41d20ce06683001780b8058026411807e03e010006c028), (352,0xff07c83981c80d506002940f8040), (603,0x6d02e814209e04c824812208a), (604,0x1d20c005b82c015e0a904c8244110071037810005c028), (612,0xe906002dc1600a904c8244110071037810005c028), (620,0x64030016e09904801a00aa04001800bc050006), (639,0x2b8120071028013c07c02f0130044018008), (643,0x3e41b00c005b826411008702000e4042011), (644,0x19006803081540a004901a8090022005), (657,0x3c018009003f81a00a004d024810005e007), (667,0x7f83d81b60d806b834812c056), (677,0x5c01e00c805701c40d0055028013c09202f0130044010007), (684,0x7f83d81b60d806b835412c056), (694,0xff07b036c1b00d506002580ac040), (699,0x1f20d906002640ac040), (703,0xff07c83781b00d706302dc132056)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x918818ec1fbc0fc607ed029a83284063a07f305df821dc053a028306ed831dc0a9e00ff052e81faa076707d703ea81f3c0f9607e1020d84ab40b9607ef04ec8121c0fc612b104908005c20c60d9f03e481f94082607ed0295814d409960d59062a821bc10420213013c80a140b2207e901d983294172a0cfb03f9840ec0092016107d9416460fca0d7307208161e266a07f28209c1f940fae07d503e781f2c0fc2041b09568172c0fde09d9024381f8c2562092108318367c0f92031b0209835640e9e0c55043784b04228a07e88209c1f5c0faa07cf03e581f84083612ad02e581fbc063607e504ec8121c0fc612b104908005c0b0e0045096084b4c0fd207eb00e28078c03fe0417088283e2c051a041282c3c1f5c0faa07cf03e581f84083612ad02e581fbc063607e5044d82764090e07e309588005c20c60d9f03e480adc0fd2053105ca80b0c039e0cf90021848041f4d05858067802240fae07d503e781f2c0fc207dd020d8037c255a05cb03f782764090e07e309588005c20c60d9f03e480ec4076e07ed018d80ad40fca089b015b81fa4058607fd03ff82a0c1c3e037f099080ce40fd609f104e2806ec08a2030b811f83f62058707ef03f680c6c0fae092103f18005c083607cb03f081f540f9e09d908318367c0f92113105428230411de0b7b01b682bc40fb20869012e847fc0506028d0649827140b0902b7877183d34226102b583f780ec40fda031b01db81f5c124207e3000b81f740f9607e103ea81f3c13b2106306cf81f24118a04c1009481ffc11de0c71089882bc40fd207d900e283d3410d2025d077d82efc0fe60283014684d3424520c928094c1fb40fc6001703ee81f2c0fc207d503e78276420c60d9f03e4837141c3e037f099080ce40fd6124f04f88271403760c55022883f7a019f008903eb81f540f9e07cb03f081f74083600df09568172c0fde09d9024381f8c25620921000b81f7c0fce025b02c381f94118a059103f680c6c25aa0203014380a34061a059301d680edc075201d107278271405860049029d81fa40fd600cf063880e0c0c5602b70094837141c3e0c4502018249c11a6082f02738146c0a3a04550342824f402a210eb043f82204111e02b501854164e0fce07ef03f684b54050e0283018d8096c0fc607cf08318367c0f9207cb03f081f540b2607e907278051c003a004508aa84b4c1dca0ed103f54164e0a6203b305ca8073c03a10591846281fbc0fce025b049081f8c002e07cb03f081f540f9e09d908318367c0f92053501d883ad409aa0e4b043784d5c0b2212d5018e82efa0b2307c903f181f2c0f9e106306cf831540fce0279014180a1c1c3a07eb096980124008a10070086833ec10121130818ec0c44063a0a1503f94161e0fae07d503e781f2c0fc2041b09568172c0fde09d9024381f8c25620921000b8161c042612d5008481fb40fb203b102c7c445c15e1058783eb81f540f9e07cb03f08106c255a05cb03f78171413b2048703f184ac412420017072480a0c051a058f00248161c075a03b101db80ea40fda031b010182714038a1103011581fac0fd207f300f682d340c1a0adb01b6830fc271a0dc482c7c1fbc0fc607cf08318367c0f9207cb0601833e40b0e03b101db81fb403a3031b0770402260fae07d503e781f2c0fc207dd020d8037c255a05cb03f78171413b2048703f184ac41242001707248418c1b3e07c903fa818a4011207e500a681f6410d20155014180a14050e028d017a8160c0fce01d103f680ec40b0e0cf900248300a0b0f07e303e781f2c0fc207d5096084b4c0fd20beb03f5407460fce07d703ea81f3c0f9607e1020d84ab40b9607ef043481f9413b2048703f18005c24f6106306cf81f2403a2069d034f8192c0d2a07f308ba8333c03d607e9089882a140766001508e780db416be058583f580124169901d183eb81f540f9e07cb03f08106c255a05cb03f781f941136062902e282764090e07e3095882484002e0e49093d8418c1b3e07c902c082c3c03a20c03062a833e408fe0a8506e28201c10060ccf09c682db403da102282c1c1f5c0faa07cf03e581f84083612ad02e581fbc0fca089b03fa818a40b8a09d9024381f8c25620921000b8392424f6106306cf81f240a56058502c08160c161e05e504d9826e40852042100e88161c0fd201e309188162e1ed2113082c3c14c41b0e03b3006384b04075a03b1094982c4203a301c50161807420b0b052b03eb81f540f9e07cb03f08106c255a05cb03f782764090e07e3000b849ec0d3a069f032581a540fe6117500f581fa40766022700dd801240fd6132105b882d32076703b3002282e520b0707f5029581fbc0fca089b031481f3c0f9607e103ea81604161e0d7b075381a4408420571046980eb411860a4d07cf831340fd1058183f781fcc22ea08770193807ac0fd20ddb029883ee20a5707ed015fc14d404df03b10136c1a74134d015583f7821a40fca07f503f18005c0836010908ff840440fce0265015f81a7c02aa07ed029a826fa02ab07f503f181fbc0fca1011034f818a4002e07cb03f081f540f9e09d905e281fcc161e0d7b075381a441b0e042102b881fa41cda08d30271823bc1f0d014d83ee81f2c0fc207d503e781f5c13b20af10212823bc188a0dc48084c1fbc10d2026108ff402260fba07f5031481f5c0faa07cf03e581f84083600df09568172c0fde05c504ec8121c0fc612b104908005c1c92106306cf81f2404da0eb503f680424029a07e700448311411520a830477803e415e2079b03ec80f0c10d20261000a82f14177e027303f981a7c109e0b0f004381a3402aa020781038052a011307cb03f081f540f9e07d704ec8106c0fba0e49024381f8c002e00df049084ab40b9612b102e2809b41d6a07ed0084805340fce08c503fa81fbc20c60d9f03e4810a40842042d021281f6410d2026105e282efc04e611ff03f9809bc057e069f042782c3c121a093306c38451c271a079b03f4848a4150603c300e28324c023e008880a6c23140299) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x117503f5837dc211a038307fe402260fba07d7020d81f2c0fc207d503e78276424f6106306cf81f24090e07e3000b8037c124212ad02e584ac40b8a07ef00448033c0b0a03b304628130418860f8d083e80d8c11520a83062a821bc0fb21357019f823bc18e2025d03cd81fa40786031d018d84514177e027d017a8021c22ea084704b48456c211a) (ReplayFast.packedGroup 1 0x33e1f0e047302508127c11a600cf068884a540fe607f5068081084179a063701fd814f417bd00cf88b381fc40fba07cf03e581f54050602df017a830240592))))
def a8 : List (Nat × Nat) := [(68,0x3e418009902000e406c028), (103,0x7c03c01d80ea06a034019e0cd06583201880c206002e016e0b0057029c1480a20500278132092047823011408804281e40e807103401840b0055028013009204001b00d406002f00c0044010007), (132,0x17007803000d0050027813408002f), (148,0x38019e0cd0640300152099048821010007f034010006c020), (166,0x1fe0f606002e01600af04c810006c028), (170,0x17007c83c01cc0e406603201800b7054826412207e034010007202f), (232,0x1e00e003f81c40d006102c014009e020), (259,0x14e06f83380dc061028013c08c00e), (310,0x7f83e41c20d80678280122060), (311,0x7f83e41c20d80678264122060), (346,0xf006783341900c0050826412207f034010006c028), (347,0xaa80e0066032010006c03401840aa050026812404000a), (351,0x3fc1f20e10678264122060), (353,0x7803801aa0c806002dc13209103f81a009a04001c80a0040004), (389,0xb083200d0058028012408c005), (704,0xbe04001f80f907b03c01800b804c81a00c2050026810006a030), (705,0xbe058029814807c833c1980c005b826412207e02000e4060028), (707,0x3e41c20d8068030014007c02e815409a040), (709,0xaa814c06601b00b80550280134014006), (711,0xc205b82c015e0a905002641240910450220050010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39d045480dec11de0365021e82bc407aa127f04fa81f6407ee04a50253816ac0b5e09f706d9814fc0fe606b704698358424ce130306d1406b60f9e07e103eb81f740faa07cb006781f8c265207ef060a81fac099207e9046281fc4255a11350490827642326116700d681fd418b60da5016f81f6409720bbe80d6c49ec0fe207d703ea81f3c0f9607e103ee84ab4226a04c903f48033c0fc613290490827641a0a07ef043782314232601a908b381f2420c60d9f026880d8c26ae0c1503f5806e41c1e02fd00a681f64067e0da500d640cfe255a05c704ec8383c161e096904908231409a20363068283c9c085212f3021080cfc21aa037f01e084e3421fa0fdd061f81dc41ec9033f826882314188608a9067680d94087a0325846980c6608e6048a80d6c1f5c1242014d093d81fc40faa07cf03e581f840fba12ad089a81fa4265201a904b481fbc22ce01b9026882314188a01ad04548374411d6043d086a845940ad2049f0118812240603028d068440bf60fae05c703ea81f84161e096903f781fc4226a127b03e781f2c0c620df706d182f2c05be0cf105df80c740bd207e7061e80cfc1bd901ad83ea81f3c0f9607e103eb81f74255a05c704ec8383c161e132903f78459c0fd207f100dc81344118a11350490849ec029a068d062282f340fb2069904548099419da043d05df800dc22ca0289014680b7c046211c300cc406a6229a07ee8067c1f5c0fba04c903f4823140fe207d503e781f2c0fc212ad089a8248413b2127b08318367c0f9200170067811a4182a132902318119c1a0a10fd01ce81fac0fde0363062a81d8411520a8301c280dec01fe086f09ab823bc15e203d503ec84354078611db01fd80fdc153a0aab08b382efc252a117509a881d9c0fea0489024f82f32019f07f103eb81f74099207e900e48005c0faa07cf03e581f84255a11350490827641e4e127b08318367c0f9200cf03f683ad409aa0e4b062a84d5c0a56113105428200411de0af101ea81f6412a603c30433826140fd600ff063b838c405a6038501d283f3c06ca08af018c80efc20de07f300d48164c067e120903fa8234c100207f100e48005c0ad204210192831dc1c6202d300d684064272607ee80d6c047c05a607d903f8806b405920301017e8321a064b00ff008281fac0a4a0e2a80d6c1fc4050602d30164837dc17ea0de703f7406a60fe607e903ee81fb409aa07c903e581f3c20c60d9f062a84d5c063200e903ec820040fe201c9046281f540fce10d5087a84c3401f20e69046680e7405a601a300ac843840a4a07eb02c981fd4035202c906fb806b41836019908ee83c02035307e703ec81fb409aa07e903f8816442032032502a781fbc0332096500d4816662502014a82c9c0c3c1b590319840081fb40fe207e900e4804341bae02d300d180e74032a019702928153c0fd60e1b00d680bdc0b2207f5018a80c3c063207ef09cb84b6c1c2d05918352829641c2e056b82b5843520b1f0121008f8210c10e6058587fb8022a0a5707c903e581f3c20c60d9f062a848041eb504c983e581f840faa07cf04ec831c41912033581bf83712019f07d503e581f840f9e07d704ec83fe40fe207dd0956844d41242127b08318367c0f9207e9006780da408260af1019a4104e108208ef07f082a12066b00cf026b81f2c0fc207d503e781f5c13b212eb01b481f74255a05c102db82594002e08c503f8844d41242127b08318367c0f92138d01ea82a0c07860335020981f9c0992109d03fa80c5c2002098503f5413260f9607e103ea81f3c13b212eb019f81f2420c60d9f0541822a406d20c55026b825940fd20ff9046281fc4226a092103ee82eec006e036504578128c09920b2103fa840040fd6038302958345c0ac301a301d0414ae12ca0a3d0289413260f9607c903e78418c1b3e0a8303ea81f8411520c5503f4823140fe212fb03f94128e0fe20b29019182d540fe5041383e581f240f9e106306cf82a0c0faa07e1045480da426ae0c5504b281fa41ff207f100a3839a405a601a301c280e94073a0fcf01b2822bc07420489024183464094601e9049c814f421aa0d1b02b0823ac08260b29019880c5c161e0ac88209c1fc40fc207d5016483ffc1bee07f5034b82c3c22a5033583eb81f74124207cb03f081f540f9e09d901ea80f0c0f92106306cf84e34150608a9006780da40fb20867097584d5c18aa04d704b281fa41ff20017046281fc4255a1135093d8459c0bf605fd03b781de41776003701b2822bc0912048303bb824e40ac2077f019a8104c0fce031d08c48051a082704d702e0816dc12ca08c503f8844d4124207dd03e781f2c0fc207d5019f8423408ea049f056d8246417a20a11078383c840d26038303fa840040fd5033583bc8459c0f9207cb03e78418c1b3e0c5503f481fc405060289014680b7c028e0c09063b8066417ca02c903f381fac0ebe077509a981df4070605168067c1fa40faa07cb03f081f3c0fae09d907fc8005c118a07f103ee84ab4226a09210793849ec20c60d9f03e481fbc14b6134708b38033c1d6a0f8d08aa82eec0fce0ee5001b80c74177e0283014380a2405be02f500a384dc4074202c908ba81fac1bee038301d980cd4271a03d505418435412a60d1b007c823ac0bee1319074f40cd60fe21135052d81fa4118a07dd03e78418c1b3e07c903e581f84121a08ef047880f24150a0dc507bb8276c0bae0fdd02008100c15a203350465815742216048504a2844ec1bc207a105a740ece1242058e818ec1f5c124207cb03f081f540f9e09d901308132201bf0af103ec4033e0fde116703f481f540f9607e103e781f5c13b20ff903f881f74255a113504908418c1b3e07c9062a8033c0fce0147014180b4c25aa0cf3016481fd40fb20df700a64033e0fd207ef08b381fc40f9207cb03e78418c1b3e0c5503eb81f540fc207dd0956844d41cd6086f04ec84d1c14b60ff9000b823141242127b02608310c20fa0363045482a0c0fb2033f047780f5412a605d704a68033c0911) (ReplayFast.packedGroup 2 0x2fd846081fbc0fb2086903f6824840f9607e103ea81f3c13b2106306cf81f241bca04db0299842fc26ae039b05188351425b201f3017a806b6211e07f28067c1fc40fae07d503e781f2c0fc207dd0956844d4124209d907938418c1b3e07c90462813240fd200cf03f18305426520d05026881fac0fde0363043784d5c035a07ed029980e6c21fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3703f3806540996033f82a983962001307ef0453843f40012053303f140bf60fde07d9043481f3c20c60d9f03e481f2c0fc207d5045482a0c05fa07e3080880a0c2461) (ReplayFast.packedGroup 0 0x48b80d1831f40212))))
def a9 : List (Nat × Nat) := [(4,0xf007483841800b7054828013209104381e4080018), (103,0x7c03341800b8050026412207402000d8050018), (111,0x1800b705802a4148099044010005c028), (212,0x1f80f006001a00c2055028010006a030), (214,0x17c07e03001000790388170080035), (382,0xff07803001700b405702a4140099048821810007903401800b0055026810006a018), (384,0xb083c0100071034018409a030), (396,0x7603701b60d0067833418808c), (398,0x1d20c005b8264122071037813c080028), (402,0x7603701a00cf066831017409e04e024811808a), (410,0x1800b704c825c108040), (415,0x7f83f41c20d006782640c005d), (473,0x6102dc15e0a905002641240910450220050010), (521,0x55406402a414a08a03401840b005502480d402200a), (581,0x1700a483fc1fa0f007083501880c206002a4144099049024411808a04281d00d006002c01540a004d022010006a02f), (593,0x1f00f1070033c18009104081c00c2040), (612,0x1aa0cd06002e016e0a90500264080018), (661,0x64030013206802c01540a004902000d4022005), (688,0xa483500e806102a8134092014), (693,0x7f83841be0ce057023c10c00e), (706,0x4d025c0b405701d007803b01a80c005e02a013009002800e), (711,0xa482d015c07401d80d406002f013009002800e), (713,0x17807c01fc0fa07903a01a00ae049), (716,0x14e08003c41d80e106702440bc050027811805e00e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e5063883714091601bd03e48418c1b3e0a850462844d40fba0b17016e80b241bee0c4502108234c0a82044f067181f8a089f0cdd018540fee0fe207cf03e58136a07ef08fd048880ce409820b6504f883f4c089e047304a48234c08420baa817ec2b541f41000983e581f840faa07cf03eb827640fba092103f2831c41b8a138d048880dfc1c3e07c908318367c150a07ed03f884ab4226a127b03fa82ca405fa07e300948005c039a07e707d08080c0fd6022902908002205fb07e5046281f5c0faa07cf03e581f84255a113509948134408760b1d03f7847ac090607e703f98155c25aa0899070a4033e000a03b103f680ea4076e03ad03f881f5c0faa07cf03e581f840fba12ad089a8248413b2106306cf81f24019e13290907814bc0fde0dc5070f805d422ce037f09c682c74073e0911048681f9c063a0bbf014380a34162e07eb024582dd40fea10cb077280d3403a2020307a584b8c22060ae103f94033e000a03b103f680ea4076e03ad03f881f5c0faa07cf03e581f840fba12ad089a8248413b2127b08318367c0f9207e3000b80734019e02fd026581ffc118208ef063882fdc16f6036d07d8844c407aa0c9304a9808fc0bae129303f98258c0d2e099305ec82c4409fa0aed01cf8176c07f603f706bd4132e0fae07e3000b81fb40fe207d503e781f2c0fc207dd0956844d4124209d908318367c0f920a8506e28387c06fe138d04888243411e2048b026581f9c061604db881380c8c094a07ee8265c1fb40fe207e300e681f3c0f96033904f881144089e0fd902eb808fc252604a5856581fca061701cd007b80c2c162d048b83ee80dfc0f9e07cb03f5814840c6e0c45018bc10840ab208d2817ec1fb40fe207dd03e581f840faa07cf04ec82b541bbe07eb01c181484169a063701b683714188a04210342803c61b0208d28067c1fb40fe201cd000b844d40f9607e103ea81f3c13b2106306cf81f240fea0b2906ef81fac0706052105a680db4150a0dc5099081f9c040602290004c08fc05ba12510164837dc1391000583f881f5c0faa07cf03e581f840fba12ad089a8248413b2106306cf81f24019e07e5000281fd4001208a905418230411de0af103ec803c4062e0179016c83224223e12f901bd81fac0fc6100109ae40b660fe2031703e581f840faa07cf03eb8276424f607e900e38074c0fc600e1064980b4c03460c5b01d081fac07060fce80e9c1fc40fae07cf03e581f840faa0c15099481fac1b4a07ee8078c1f5c124207cb03f081f540f9e09d903f280024115208ef01ea80f0c15e207d903f884ab4226a07ed04c284abc0fd607e9007884ca4217e07ef00cec05ec02e7031506d2403c60fd207f100dc81fb40fb207d503e781f2c0fc208a9046081f2420c60d9f054181f94226a092104ec81f8c002e00e1064980b4c023e011b009d8316c062a07ef02e084194270a0dd504108315410ce04cb06ec831f41c52003904278210c06de0d91074783eea001307f103eb81f540f9e07cb03f084ab4226a092104ec849ec20c60d9f03e48200406fe138d087e844c41912090f03f483c0c01e207ed0004814cc13de07e300b9814aa01e307cf08318367c0f920801089881f2c0fc207d504ec80dfc191207e9007881fc41e060825087e8229c062e01e308f182b44048602d9062d81fac0a4a132107b181f9c0fc6001d810184412000b00cf03f281f540f9e07cb03f081f5c0fba12ad049081fc413b20f27093d8418c1b3e07c9017e80014100208a701bf80f04271a10fd089880e941912090d04878210411e201d30412800cc0fd20fdd00f1803c4136a0ad10144800742652046503f780d6c22ce0cf0800ec1fa40fca07f1093d81f5c0fc207d503f18005c033a004f02db83ab40fe5000583f881f5c0faa07cf03e581f84255a113504908276420c60d9f03e4822a4150608c1047782bc407aa07d901e18122c02f204a501c280dec0706135d03f58219c001a01bd000e81fa425f20b7b03f1800141bad001d83f8806f40f9607c903e78418c1b3e0a8303eb81f540fc212ad089a8078c0996132903f78459c1a5a0cf1000e80a3405be0a9d0118806be035e02c88265c1f2c0f9207cf08318367c150607e30070800141c3504a583e581f840faa07cf03eb8276412420179047782bc40fb207f10956844d4074a039d064480dbc03a607e9026581fac15f204a480bcc05e402ee0c168265c1fa40fe201d303eb81f540f9e07cb03f084ab4226a04cb0252c12940fc504cb83f48078c0fe201d303eb81f540f9e07cb03f084ab4226a09210994811940fde0c17044d821a422ce0cf1025cc47141b05048b83eb824840f9607e103ea81f3c13b208a9047780f540f92106306cf82a0c0fe212ad089a849ec130a12af03f581fa4037a048b01ce83f3c0a6607e3000b8129601c2049f87b880e82091707d703e581f840faa07cf04ec82484115208ef057881f64118207c908318367c1506127b01bd80fec07ee135d00bb8219c001a077b019a81fbc03521167034c8428c13260d0904d980a1c239d0335887c82fd421a902fd83e581f840faa07cf03eb827640fda02fd03f483224255e0334817ec1f2c0fc207d503e781f5c13b207ed04c281fac0fca07f10956844d41242127b08318367c0f9201b9017e84ca40b6e05c103f18005c0916080109c6844c4121e052b04f74122e0fca07e3007081f5c002e07ed03508137c037207cb03f081f540f9e09d9093d8418c1b3e07c9045482a0c11821065047784abc01fe0c9300028375403460e57063e83e1c0fe6003704b182c3c032a0e2302a9841ca05fb07cb03f081f540f9e07d704ec81fb4130a07eb03f8806e4255a09210004822a411de12af057881f5c124207cb03f081f540f9e09d90454823bc07aa0953046081f2420c60d9f054181fbc0fda07f1089a83c9c24f607d9017e840640fe6048b06f28136c0a6610bf09ab84b640735048b846081fbc0fda07f103eb844d424f607cf03e581f840faa07e302eb8005c077e123104a680a0c0915) (ReplayFast.packedGroup 2 0x7ed00e384a0c263e07f28067c1fb40fae07d503e781f2c0fc212ad089a84ca40a4e07ef03f580c741f810009800280ec40fda03a901db80eb40faa07cf03e581f840fae07dd09568248413b200cf03f2831c41b8a0e1f01bf84e341222090d04788002407ee07e701fd806f4089f016b00b484e2c175101bd83f681fc40f9607e103ea81f3c13b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x127b03f4800c40fe207ed00e381f5c0faa07cf03e581f84255a1135006781f8c0a7a030b0073818dc188a04210469815bc037a023f012184944032e03f782778145a037b) (ReplayFast.packedGroup 0 0xdec2bec212607f28067c1f7406fe))))
def a10 : List (Nat × Nat) := [(2,0x3e01800b8050026412207402000d8050018), (4,0x3e01aa0c005c026412207402000d8050018), (14,0x16007002000fe06102a813c09a049), (103,0xff07c03d01d80e006c835019a0c005e02e013c09c04c824410e08003a014009e04001b00a0040005), (120,0x7b03781b00d706a82e813c09c04b0248114056), (185,0x3e01e007f03c81d00e206802b81540a002f), (188,0x58028012208804281840a204d), (206,0x7c03c00fe07903a01c40d005702a813405e011), (215,0x2f00f804001e40e806802f81600ae047), (222,0x2000ff07a03c41d80c206002c01520a505101f00e0040), (233,0xf806483001700b7050026410007f03a01a00aa05002000bc050018), (364,0x1f00d406002e016e0a004c81fc0e8068030814009a04001780a0030007), (382,0x3e01c00c003f81e40d006102b814006a020), (389,0x70032010007903401840ae0500278124040005), (395,0xff07b03601ae0d505f82dc13c09c04b0248114056), (410,0x1fe0f6078838417c0ae050027812208c04402180fc00e), (507,0x7b03781b60d706302580ac053), (551,0x30016009c048822010e061028813c080018), (581,0x7f83541800b805482781380990438158080036), (591,0xd406401d00d006102c01540a004d0248110028007), (594,0x3fc1e20d506002f013c09c04902280f8040), (604,0x5c41f00f0070035010007903a01c40d806803081700b005702a8140060014)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cf008c8122403d20475023b81c7417a206ff031981cd41e4209190333819bc211a073b0301815d40942049b0390828040df60517021580fcc09e206ef037182e4a010b07cd043381f240f9607cf08318367c0fc60c5503f681f941e46108306e7807a42159000983eb81f3c0f9607e103ea8005c030e07e3099481fba000b07f103ee81f2c0fc207d503e781f5c13b2127b049084ab4226a000501d680ec4076e07ed000481fa4010a07f505948033c0fca00df000b81f8c265207ef04f1805a40fb207e700b58218c12d20f2d017a845d201bf07e5046280ec4165207f503f881fb40fd201c701d480edc075a07d703ea81f3c0f9607e103ee84ab4226a127b08318367c0f920fa1006f84ca412ca04d703f1805bc11de0a8500948343c006200e703f38120c040601e907958263a02df07cf03f081f5c0fba07d503e584ca40fc607e5026b84ab40b820965059481fb40fea127b03f8844d41f4207eb01c1823140fd201c70490827641e4e106306cf81f2415e2138d01ea81f6411520a8301e184d9c02de031d016e808a40412020302fc8144c0fcd02dd811f80b74192602c90074837dc090604890612824bc1232095d079040c760fb207e504b2817f404ba0869010480a34056b023b08c3408260fca07f103f681fa4038e07cf03e5808a4044e12830101807a40fce014d884683fc201bf07dd03f580e0c0fca08c501d881fb4076e07d7089a824840f9607e103ea81f3c13b207ef072781f9c264202b504548149c089208ef064a82bc41b4607d909c184a5404120e4c8067c1fc40fda07e900e381f2c0fc207d503e781f5c13b2127b00b88377c162a07eb014681014070605270994846d40fde129504778037a010b07f1000280ec40fda000903f48071c076e03ad03eb81f540f9e07cb03f081f74255a11350490827641e4e127b08318367c0f92008500b880c74029a1167019181fbc265205c103f18033c0b6e0b01011680dfc0782138d07ee8424a045b00e1045482a0c11820c7d064980dbc0ac100cf893d81fc4000a03b101db81fb4001207e900e380214075a0171018e81f5c124207d503e781f2c0fc207dd0956844d4029a116703f782d540fce033101d482764045a0afb026b82c7c019e138d01ea80f0c0791014d83f881fb40fd201c703ee81f5c0f9e07cb03f081f54162a02dd0164837dc029a07d9020284ca40fde04cb8434834b2080b07e903f68078c0f9e106306cf81f240fc60f4d0787844c2063b07ed00bbc1fcc02eb032307e6405c602ee017500b882ea2045b07ed04b2825a40fde07f307e2805d41f99008583f880014076207ed000481fa4038e03a901db80eb40fae07d503e781f2c0fc207dd0956844d4124209d9093d81f94010a086304888259412d2096704ff8258415e207ef03f983f1422ea06b304a481f6403ca02f50179818c4140a0869011683cb404ea0dd107a7402160fca08c503f880014076207ed000481fa4038e03a901db80eb40fae07d503e781f2c0fc207dd0956844d4124209d908318367c0f92008503f38130402d6031d03f1812740ffe08ef089882bc407aa07d904a980f0c26ce040503f782d540231040583ec81f3c20c60d9f03e481ffc226208ef03f181f940fe207ed03f48071c226a07dd03e581f840faa116700b783b6c211a130302108246410d20847089c810142452044306498175c1292011f034b817840c620dd906bd41016038e0c7d09a680e3c05ba0e250202412760fc607d7049081f2c0fc207d503e78276424f6106306cf81f24150a0dc50295832fa063b07e503f480ec40fda07dd03e781f2c0fc207d5018e837141c3e03fb819c83192063b04c1046280ea4076203ad064a833b4087a0da301c78120c1eba1355031884bcc03cf03ed0202405ae0fca04c1046280ec40fda07d7049081f2c0fc207d503e782764002e07e3099481fbc19ca03390454843c419da043d024e80e5c08dd008583f280024000a03b103f680eb40fae00cf0042805ac02d2001705d4402160fae07dd03e581f840faa07cf04ec8248415e207d903e48418c1b3e138d05418005407aa03c309568254c115207e5046281fc4076207ed03f48071c075203b701d6844d4079204df01fd8132c0b8207ef072780c7410d20bbf013e80a34010a0087076e808a4044e08390438810b403ce0f3281fdc1f540f9e07cb03f081f5c0fba12ad04a580fea09bf07ed03e581f840faa07cf04ec80e0c071e07eb067682bf4162e07e3091483b12099707d903e581f240f9e106306cf82a0c002a07d503f0822a40fca08c503f881fb40fd201c703eb84ab4226a092104ec8132c0fde1329026b81f8c02de0b55034b8435406ba035f04e38315409b7023f0986405be0fca07e903f681fcc03ca016f05d34132e0fe207ed00e381f5c226a092103e581f840faa07cf04ec849ec063a04cb07e881fca099707d503e781f2c0fc208a903f2823140fe201c702658175c177e04d1021e80a34269904cb83ec81f2c0f9207cf08318367c1506001502fe80d740efe07bd086a83b0a07f707d703ee81f2c0fc207d503e78276412420af109c684ab407aa095301e180f240fb207c908318367c15060015046281fc40fda07e900e3844d41e4e1359030e831cc12de09470318825c41e420405048c810b40cd603fb018e84d9404fa023b05df808a40bf60dd1010181a4207f707ed03eb824840f9e07cb03f081f540fde0b5509948135c0fc60603087f844ac0d06126f028b81faa079307d903e581f240f9e106306cf82a0c002a08c503f881fb40fd201c703eb81f540fc207dd0956844d4124209d907938459c0646033103f781fcc265205c1026b8128c22a207e30301843540c3a00f9089580d7c0c620971062a8219c261a0aa5008f80e14190e01bd821681012019f000903f480014076207ed01d480edc075a07d503e781f2c0fc207d703ee84ab4124207f104ec83c9c24f6106306cf81f24121a08ef047880f24150a0dc504c480dfc073e0fdd02278033c22ce03230198806f40fdd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7e90209814ac15e2138d01ea844c4150a07d901e180034200208c7036181fac07060085002c8374c1f9e08af03658037c06ca00ce806fc219c001a02670986839cc20e100cf837b81b5c0fba07eb01c181b440e2e03c3036c81f94118e06e10395825941246133703f681c940e0606e7037681f2c0fc207d503e7827640d8206f3038381f9c097e) (ReplayFast.packedGroup 1 0x19f071904ec8248c233a1135039381f240f9a106306cf831540dfa07e504b2800240e160b2903a281fd40e8606c9039781ce41e4e06e5093d81b740e2a))))
def a11 : List (Nat × Nat) := [(2,0x1f00c005c026412207402000d8050018), (4,0xc005c02dc1320610288100050011), (66,0xec0700320180090046021810006802c01540a004c02000bc040007), (103,0x6601fc0f807883801a80c806103001700b7054828813209204802280f207403801840b004c024810006c028), (111,0x55406402b812007f03401600aa050027812405e0260088028010007), (166,0x4001fa0f807603901b80d4068033c19a0b404f027012408c04501f00e804c), (184,0x9c030814409a018), (186,0x1f80e003e81e40c2058028013406a020), (187,0x3f01c00c003c81840b0050026810006a020), (222,0x7f83d81700b7059025807e036), (243,0x7b03cc17c0bb05c02dc12c036), (278,0x55406a03201880c20548288132092048822810c07403401840b0055028013409200a), (346,0xb8058415c08003881b80d005001800bc04c00e), (509,0x33c1920c205b82981440990490244114087), (590,0x1a00cf064030013209104602100d005802a8140080028), (613,0x3c01c008003881a00c205802a813405e020), (621,0x15502c20c803401600aa0500278124014008)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d503e78276420c60d9f03e481fbc1b62086f0295806a422620a8504b48231c00fa0cb9063e84bcc06de055f03f18005c0fde07cd043781fa40fe201c906d881fb422ce124903f381f240f9607cf08318367c18aa07dd095d8014c019e0bbf014180a24051a02df063b84b2c03320be501648040c11460dd1043d837dc05fe0f308067c1fb40fde116703f1836c40fe201c903e481f340f9607cf08318367c18aa001703ee817c401b612cb03f580e0c0c6e04010067847d201b7023f016982f9405920dd10182803061bee0bcc803ec1fb40fde116703f1836c40fd207f100e481f240f9a07cb03e78418c1b3e0c550914822bc19260dd3077b400e60fd2008903f881f8c039207c903eb8106c24f600a30063800140f9a07cb03e78418c1b3e0c55000b802140fca07dd03f081f5413b20f27001c81fbc1b62086f0295844c4150a08c7006d826140fd600ff063b80a0c036a103503f981a640a9a010503f384924054e02b9003e803041c2e0fcf010584202020b10a304b481534118e04bd04e7841bc08860e1100a64036e0f9a07ef043781f8c1b6207c903e581f3c20c60d9f062a81f94075e03b501d583c141cfe103503f381fcc097a069904c9825a400b7108d0503400e60fc601c903e481f340f9607cf08318367c18aa07d7000b81f940fba07e103ea827641e4e127b0491825940d42024b0295844c4150a0801047780f5415e203c303ec8219c001a003901da80eac1b420e7f08698046c0fce0c77008283a2a007307cd03ec8003410ce07e50463820040f9207cb03e78418c1b3e07e3062a81f74130a07eb007f831dc154a011f008d80e1400720c0f07f180e74074a0fcf042b82134106208af02c78022c1bb20d1902168036401b6005a8042c1f94000a07cd03f881f740f9607e103ea81f3c0fae09d9093d8418c1b3e07c903fa8021402de092309948259409a6119d03f1844d4002e0c55010481fa40392052b089882a1411de03d5057880f0c0fb20867000680c3c130a07eb007f831dc023e011b018ec3ba41bb1030f83e681f3c20c60d9f03e481f8c0392052b089881f64001a086703f281f2c150a08c7040080ed41b420dcf004780ba401d20dd906808120c109e07f302a780b76061e0c0c8104c1f240f9a07cb03e78418c1b3e07e3062a81f5c002e07e503ee81f840faa09d9093d813240a5a0c7102a380ed4150a0dc5070f84804103e037f09c680e7c121e03750241848a423ca0fb5054b82ee40fd6011109ab8339a02df008503fa81f94000a07f103ee81f2c0fc207d503e781f5c13b2106306cf81f240fde031500b78082409920c7102a380ed4150a0dc5070f8287c05ba07e30094c133c025102dd83e681fbc10de07cf08318367c0f9207cb000b8315417f60ef7013c80d1c177d020983fa81fc40fde031503e6849ec0fae07cf08318367c0f9207cb03f4808240fc60017062a836c40392052b089880b740a4a0f8103f540b760fca07e3000b81fbc0f9a086f03f8807241b6207f5018a81f3c20c60d9f03e4814ac2262124903f3812f40f960a85062a81f840faa09d9016e841bc07360e0101da83e4a05bb07e306d881f340fde086f03fa81fc4062a07cf08318367c0f9207cb03f981adc10ee103506ed83c1424460c8c8104c1fa40f9a07ef043781fd40fe2031503f281f2c0fc207d503e781f5c13b2053300e9823bc118e10b708dd810f423e607f3035b844d40412001700b681f9c23e207eb06b0800a20413127b03f9821dc0fe207d703e581f840faa07cf04ec81f3423e61135029981f94099e07ef043780c5419de0ddb016f8153c18b605a902d88120c0fd603b504858158c07aa0af103f380f0c224207d880b7c00140f9a07ef0437802140fe207dd03e581f840faa07cf03eb8276424f6000900b481fa402de053300e9823bc216e11f3089a806a203a707cb03f081f540f9e07d704ec8371406fe11b480b7c1fc4038e07dd000281f34001207f503f780c540f9607e103ea81f3c0fae09d9093d8418c1b3e07c903f1836c4082600cf07418035a02d307dd03e68002410de07e503e581f840faa07cf03eb8276420c60d9f03e48132418e2118502d282a141b8a0e1f050f804a40fc6007305fd404a60a8e0ca7021d840b42719008583fa81f94000a07cd03f881f740f9607e103ea81f3c0fae09d9093d81fb416520009004281fbc02d204c90638846141b8a0e1f05b08287c02520fa103f181fac16ea124d059d405ae11aa03b880b4c1fbc165207ed03fa800140f9a07dd03e581f840faa07cf03eb827640fd2011904828246c01ae0db1077c847cc0fc500d783f781fd40fb2025d03f88071c000a07cd043781f74001207d703e78418c1b3e07c903e58033c252a0da5016f81fac0592038306fb81004080600d70493810dc11c201d303f18136418aa117a808cc1fc40fda07e900e381f340fde086f000481f2c0fc207d503e781f5c13b2127b08318367c0f92119d089a806a4019e03d50487823bc150a0dc503fe80dfc236a011903ec805a40a5607e280b4c1fbc0fda0465092b8117c23a20ea303f3404660f9a07ef043781fc409b20da5006fc149c0fd500cf83e681fbc10de07f103e581f840faa07cf04ec8418c1b3e07c901e180f0407760a8303ec80034252a025d06d284444091a07eb002c82be40fc5008583ee800140f9a07ed000482ca40fea07e5036981fc40f9607e103ea81f3c0fae09d9093d8418c1b3e07c9049184ca412ca119d03f1844d4039a0c55009481fa4019e04130295817ec10de05ff057884e3407aa1131054281f640786000d08008231c04ba00df03f5802140fce038306e980d94115e01190244811d417a20633079082464211a057508c5831dc020a0bc9028b825dc1835012983f681fc4039a113503ee81f2c0fc207d503e78276420c60d9f03e48132418e211850542837141c3e0fa101bf81fac169a08d501dc8237c11c20e9304f8831140fce125106fb83fca019f07ed03f881f3c0fc207d703ee81f540f96132903f180734019d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x86703f681fa40fe207e300e481f240f9607cf08318367c18aa07dd008f804840346011b07f18303c00a60dd3042b8213410b6036f00438022c1bb200a102c780664225600d903478229401ba010381fa8435a01b707e303e78418c1b3e07c9098684b2c0fce07eb031b815cc0d2500cf83f681fa40fe207e300e48005c0fca07cd03ee81f2c0fc2) (ReplayFast.packedGroup 1 0x6dc14ac150a1131062a81f740fc207d5034b82c3c25e6008709868277401b5008783e681f64001a))))
def a12 : List (Nat × Nat) := [(28,0x1c20d4064030013204c02000e406c028), (45,0x4001fa0fa07603841a00cf066827813809204602280f804c), (62,0x7c03c01c00d4066832018a0c005c02641200880428140080007), (66,0x3f81f00c005c02640e804c02000d8050018), (67,0x5242000ff07d03e01e20e006a03201800be05c02d015c0a704c824011008503a01700a004001b00d404c007), (96,0xff07e83b81bc0be05b81f80f2077), (103,0xff07c03c01c00d406403001700a904c82400e804c02000d806a018), (107,0x7f03e01e00c005c02b813208003a01a00c205502000d8050018), (109,0x2aa03fc1fa0f807883981c80e006e835019a0c806002e01680ae053826412409004502200e806803081700b0055028012408003601a809802200a), (111,0x1b20c906002640ac040), (129,0x9903dc16e0a703900e806c033), (140,0x7c03c01c00d406002e016e0b004c824010007f03a0100050018), (148,0x3841aa0cd06482dc152099044021c098028), (180,0x1c20d506002e013209003c81c40c204c02000d8050018), (181,0x3801800a104f0254120020), (233,0x1b00d406002e016e0990420100050018), (260,0x7603841aa0d006403001700b004c82400d004c02000d8050018), (366,0xbe03f00fe07d03c81b00b8035), (398,0x12e08802b812007f028012406002f013004401c007)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdc5007180dfc010a00cf072f80724037e01d701da81fa40fd611e505dc83e8c26ae0a97008cc27c401bb045500884033e0f9207cb03e78418c1b3e07e3062a83e9c1ede003303f4814b4073d008583f181f2c0f9207cf08318367c150a00e306e281f3418aa082103f881fb4039a0fe506488478c1f46011b064481fac230a02fd008c81fd20017008903f881f5c226a07c9020d849ec014600c7000281f340f9607cf08318367c0fc60c55000b800240fc207d504ec81fbc268e086f000581fb4039a01b300a14002e0fae041b0044849ec0fe200a30063800140f9a07ef043781f240f9607cf08318367c0fc60c55000b80024104207dd004281fa4053201c90746814ac1ade1019018a844c4150a122303f9841c41c06000a8042c1f8c002e041b03e581f840faa07cf04ec814b421f60085087e840f2010b07cd03f7821bc0f9207cb03e78418c1b3e07e3062a81fc4076a03ab06d3836dc023602bb081383244021a090d04898003e16f60a848004c1f5c08360089093d81fc4014600c7000281f340fba07cb03f081f540f9e09d908318367c0f9207e500428003c09920c710542837141c3e081f05b0844d4001207e3000b8315401b200cf087d8151c0756048b006e81fbc10de01690719809e40236103504c381fcc1cb607e6806ec1f940fae0923026980822019f07d703e581f840faa07cf04ec81f9418e20e1f05b081fc4226a07dd0004803640f9207cd08318367c0fc60c55000b8371406fe0a85026481fb4230a01cd006780ee4119208d701b3835f40fd600dd049180f5411fa0119008d804a600f609af0082404660f9207cd03e581f3c20c60d9f062a849d4177207d909ab82bba01bb07e303f881fb4039a07c903e681f2c0f9e106306cf831540fca07ef065c8459c1dee007a806cc2594268d00cf83f181f340fba07d703e78418c1b3e07c903e58238411be040104f8818dc0fd6010107ec8046c24ea00388004c1f940f9607e103ea81f3c0fae09d906388371406fe07cd03e48418c1b3e0a85040f813240fe21329029781fbc073e086f01b3804a40fda000908b384614077208e1046f835d418ca07eb03f3835240073136f03ec4003e0fae041b0044849ec0fe200a30063802140fca000503e681f740f9607e103ea81f3c13b2106306cf81f240fd20039099481fbc10de0029089a8003c099e053300e981ffc11de10b708dd810f422620f87091d81fcc0fb20877080c80034019e090b04b080f541b4603c303188036403520cef06ed809e404fa02f502a780b9c14660979032e80ed41b420e13088882fe408de07e7012e80994085a00db824c81a1a01b30915048181fbc0fe6101903ec814cc0fca04cf03e6821bc0fe207dd03e581f840faa07cf04ec8005c030e016d023781f9c0892120903f58358401b20a3301d5837ac140a042105b9403660ad2086f02a781204211e02f5013a809942236042909334033e216e07f3043b81f94087a07cb03f081f540f9e09d9047783e1c0fde11bb0463814cc099e1135043781f7409060489029f8153c211e0ddb017a8005c02da0f2d013a811bc0fce0265024c8325424d20da28014c1f2c0fc207d503e781f5c13b2119d0482847ca001f07ed03f4800a403d207cf03f081f5c0fba07d503e584ca40fde116703f88071c000a07cd0004821bc0fca09d90793849ec20c60d9f03e4844d40352055d0007844c4150607ff071a83d8406fe005901d24003e001e052703f5811940fda002903f2849ec0fd207cf03f081f5c0fba07d503e584ca4000a07cd000481fbc10de07f1089a806a40aba008509798459c038e09d908318367c0f9207fd0542823bc19da00db091d80e4423aa07d9020080374001a0df708e780b5c1795000f83f6800a40fca127b03f481f3c0fc207d703ee81f540f961329000281f34001207ef043781fc4226a01a902ae8021425e6116700e38276420c60d9f03e48074c0ffe08ef0898848ec0fb2000d00078036c23aa00dd03f38036419e6081301438033c1c0d00dd8463825a4192a0da3031882eac080e037b01f683b6a01b707d703e581f840faa07cf04ec81f7411de123b08318367c0f9207ff089881f94118e07ed0014849ec0fd21329000281f34001207ef043781fc4226a01a902a28021425e6096907078171c161e1167008c80f54078600d9064a8368c0c6209b30334819bc1232112d049683c841d9e0383097e81faa01b307cd03ec800340fde07cf03e581f840faa07e706798384c050e00cf802c8473c182a07ea8007c115c0976000e8014c1fc40fd201c703ee800140f9a000903e781f840fae07d503e584ca40fde086f004281f9413b2127b08318367c0f9200cf03ff823bc118e043d0898847cc226a01a904b48120c139e04570232800a4001f07e7000781fbc22ce07f1067980a1c051a02df08e780b240fd60df701c182be42406118509664033e0f9e07e103eb81f740faa07cb099481fbc0fd207e504ec849ec1c3e01d305b08287c08ca045f00d4825a409060087848483e3a007307e903eb8106c0112127b03f88028c018e008503f2800140f9a07dd03e581f840faa07cf04ec83c9c20c60d9f03e481f8c002e0c5500e4800e40fda00cf049182594233a113502db817040a560413089882a1407aa0af1046380f0c0fb2086700068036c01ba0697058780534023e011b07f18303c00aa005306e98215c109a036f0045837640b1e042d006c8021c03be0d9a80a6c1f8c0fca07cf08318367c0f92010d0986842b2020b09cf03f3403760fca07cb03e481f3c20c60d9f03f181fa40fe201c9000b844d40a560a850463844c412ca07ed062a81f840faa09d903f980c8c1ff60dd304578120c139e00dc806dc1f74078607e503e581f240f9e106306cf81f8c0fd207f100e48005c0f9a1135029582a14118e05c102db825940fda0c5503f081f5413b201e9006d81fcc1fea0dd301b2822bc174e04bf006ec060c0fce02d309864036e0fda07e900f481f2c0f9207cf08318367c0fc607f100e48036c0f99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d9043380034181e011b00428033c1b6205d1049184672019f07c903e681f2c0f9e106306cf81f8c18aa0d6d008781fa401fe036d071640216039207e901b6838ba001707c903eb8106c0112127b03f88028c018e000503e681f2c0f9e106306cf81f8c18aa00170004820840fba07e103ea8276416c2113500058248c07aa08fd0420823bc150a) (ReplayFast.packedGroup 1 0x2e018e000503e680024104207dd03e581f840faa07cf04ec8418c1b3e07c903f18005c00160e1f01e080eec1506))))
def a13 : List (Nat × Nat) := [(4,0x30013204c02000e406c028), (5,0xf806403001700a904c81e40e804001c80d806a028), (7,0xaa80d5052026411808a0440114014004), (20,0xe806483001700b704c8100050011), (28,0x1800be05c02a411c088043810005c028), (66,0x1800b805b826411008503c8164092040), (67,0x1700a90530234110028), (108,0x1f00ed07483341900b805482200d0028), (109,0xff07d03d81dc0cf065831c17c07e), (110,0x2900d7064031c10e0680280124088008), (130,0xec06e03341880c00460138098040), (140,0x14806b832014c096047022010e0680280124088008), (148,0x14807603701aa0cd064030011806803081600ae0500260124080008), (166,0x14807603701900c004601a00b00550280130080008)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9f05428207c240207f1029881f8c18aa0a0b03ec8219c17a60a51000b83c9c24f6002101dc808dc011e00a5054c8238c0882003303f9821dc198e061505cd834ac065607f5035a827141fd6124309c181f9c11e20cd705e4400ce257e000b84b4800260aaa0cb88002c1fc40f9607e103ea81f3c0fae09d908318367c0f920539063a8174c17c6048703ec82d8417a60d2100028229c1176039d08da80e7c001207e5021d8332c1f8e0fcb02388005c0fce07ef0267813440fda07cd08c28384c0666032700e04002624f607cf08318367c0f9207cb03f081f540fae09d903f8831d40ba6048700028200422620033090082d84078a08b703ec82f4c1a420a51029c83c9c00120de5080d81f340fe6089f00058005c02fa0acc8005c1f34076a07d903f88002c0d3a06ad0358816840b1a07f503f78448404ba0da903f34002e0fe20539080d81fcc10ee086703e781f2c1736064d005081414014a0da102364002624f607cf08318367c0f9207cb03f081f540fae09d903f8831d40ba6048700028200422620033090082d84078a08b7045381f6417a60d21052882f8c0a7207ed09bb846140012092105d08244411e2000b075e80d7c23d204c703f781f9c113600890282811b401c600848044c1fbc10d207f10326819441a56033303fa8034c05620c2e8042c1fbc10d207ed04128485402121317080980b04021601d103fa4002e075207cf08318367c0f92080108988209406ce07cb03f081f5413b203590235811c40ec20c550071814040a0a029b09ba82b740fe5000983f6846140fe207d702e981f2c0fc207d503e78276418ea0487000284ddc06ce106306cf81f241002113105b080f14117607d905e9834840a720f27093d81f34077211f304338238c11e20009030a819340ca20d2b03fa80c7c056211e103f383f1c23fa008503f783a94001607eb05fd82d1a010b07f102e9814e40f9607e103ea81f3c13b2106306cf81f241002113108fe81f3426ee12bf05c381fcc18aa0029844f83f22001308f103ec81f3410ce08250019848040fe205d3029c81f2c0fc207d503e782764001212bf07e581fcc10ee00a10052804dc17f6101509ba400260fb207cd0433800cc0fe207ef00048004c0fce0fc708fe8002c17f6046d0282813dc0c9a0d2b0199847ec0fe9000b83f781f6410ce02790047804cc18b202c103fa80c6c1f35000983ec81f3410ce0daf004780294198e084b043b83764058207f48002c1f5c0f9207cf08318367c0fb207cb05b082f4c0fc207d504548437c11de136108f9824840f99000183eb8106c0f9607e103ea81f3c13b2127b08318367c0fa607c903ef81f74011207f100518031c000a07cd00048208400161329001481fbc226a089b00bd821bc010a0e1f01e180f0407760a8303ec80034000207ed08b3833c41eae11c7013c80a240516028d016f8016400aa0053001184be4182a0815040881fa40fd600cf00f180bdc239611c5011880aa40332019b00fb8025401de0fbd06cc400060fae041b0044849ec0fe200a30063800140f9a07cb03e481f3c20c60d9f03ee8021407820a8301dd81f64001a0e1f0005800a40fc207d509948002413b2016d097c81fa4019e00008042c1f5c08360089093d81fc4014600c7000281f340f9e07e103ee81f540f96000b099481fbc10de000900bd800a4226a05c704ec8383c010a08a701bf8035c0a66039d00e980ebc076a03ab00b4840d404260cf103f981fd41b660b0f02a48280c20460aed09c68257c02df09070567405a60f9a07cf03f081f5c0faa07cb099481fbc10de017b03f88276420c60d9f03e4809e4061a0daf09ab838241aea07e703f5837cc0fb20c7909b782444121a042502138409c0fea014b815283a2201af07cd0437805ec0fe207cb03f081f540f9e09d908318367c0f9207ed08b3833c404f2028901468035c230a0daf09ab838241aea0107876481f9a01af07cf08318367c0f920801089880dfc0f9607e103ea82764182a0c89087e80e940fd607e900e1800cc19a5008583eb8106c0112127b03f88028c018e000503e681f3c0fc207dd03ea81f2c0016132903f7821bc0012017b044d800a4226a09d908318367c0f9208a90541823bc07aa0909068f81fa4019e000103f68459c03c60cf107ab80a140512005906f78305417d207eb01b78474a000307e9000281f340fae07cb03f081f540f9e09d903ee823bc247607d9000680214265207ef0437805ec0fe20029089a8171c1c1e127b0299805a40fd6016d01ce83cf406f600010261805bc22ce01a9016c833c401ae069905878491c05be056904c580b2408420df70346400060fd207d9000681fbc02f607f103f380424020e0261000080a1c051202df00a580b24034e00f580cc803d4032d016f83f7805ec0fe211350261805bc19e20da5017a81fd41a860a31034c807cc0359016f83f781fc4062a0db306a181fd202db07cd03f7821bc02f607f1089a81f3c0f9603af01da80eac1b5e0de9069a809e42032031503f3847fc0fe607f501328307202d3053303e681fbc02f607cb03f081f540f9e09d904c284244076a08af069a8050e23e207e68067c1fbc0f9a041b03e581f840faa07cf04ec8071c057601b903f683d5c0fd6122304c2402160f9a07cf03f081f5c0faa07cb099481fbc10de017b03f8800a4226a05c704ec8383c24f60469022e8033c02d208a900428050a02d307c903e681f2c0f9e106306cf83154104207e103ea82764100208a701bf82c6c2262103109008038c23c9014383e6800a408ce046303e781f840fae07d503e584ca40fde086f00bd8226c104209d908318367c0f9208a90541823bc247603d503ec8242417d20c0f02918347c06de027900cf81fd40fd20a5501d084b7401c2019503f981fb4067e07e68067c1f340fde086f00bd8226c104207cf08318367c0f9207cb03f081f54078203bb054181f640a460c0f03fa809e4206a014308ff84b740fe607ed01328355c0fcd000b83eb8106c0112127b03f88028c0015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7cb03f081f540f9e07d704ec82d840fca0c7106e280f041ece07f1029882944141607ed0042824840752035905d083f4c122200a30326819441a5607f5006380c7c012900c7806a810d20147050302828120a012b07f5047883f54056211e103f3402160fda118503e581f840faa07cf03eb8276416c207e5063883714117e08b7045d81f2420c6) (ReplayFast.packedGroup 1 0x216240208bb01ce80e7c06ea0085080d836840fe6027900478029410ee0cc7030a8299420aa0d2b035881fbc1f3607f48042c0dd411aa))))
def a14 : List (Nat × Nat) := [(0,0x18009902000e406c028), (2,0x1920c005c02640f004001b80c8050018), (4,0x7e83c01d80e006a83341900c404802300a004c), (5,0x3f41e00e006a83341900c404802300a004c), (20,0x33012007d030814009a0440180080022008), (25,0x1fa0f9070035419a0c806202a413209004601e00a004c), (66,0x1f20e806c03541900c005c02d015c0a9053826412408a044021c0f0050026012408003701a80c005e0280130060022005), (68,0xf407803a01b00c005c01e00d8061027810006e02f), (81,0x7a83b01aa0d0066825411804c), (99,0x7f030017e0b605702780fe037), (122,0xaa03500e805802a814809a014), (131,0x5801c00d606703001000790308140080020), (161,0xe106b83241880c00548138090040), (165,0x17e07f02000fe079038815c09e03e), (183,0x4001fa0fa076035416207c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92105d0823bc150a07e9001882d840faa07e1050584ab426c20e6f045b82104121a091103f6835a4076e07d905e983b0c24ee07e503f382cc403c6023d01218065423ae02a1095e81fca019f0b6103e781f540fae07e103e58282c0f9a12ad049084d841cde08b703e48418c1b3e0ba1047782a140fda0d6901db81f6417a607f500698031c1d86127703f281f9c03c602670598808ec04820b37062583da2018f07f503ec81fbc012f0869004ac0c6c1d49008583e581f840faa07cf03eb8276416c20a0b03e684ab4124213610737822dc117607c908318367c174208ef054281f6417a611ab06b480ec40fda0d2101d480edc075a000503f18005c0fe20f27093d80254073e0375004281fd401a6009703f38080c018e07e5076181fbc10d2031b075283a640fd602b104e44031e0fda020303e6824840fe207cb03f081f540f9e09d904128038c018e12bf076181fcc06260b7c8063c1fb40fe207ef044d821a40112110f03068029e03d607f2804bc1f6401a607cb03e481f3c20c60d9f047782a1411e2084103e681f840faa124f026681f940fde082500718226c10d2025d018d834ec04e2027f01428331c189e012b030a81fcc1a620adb061f4021606ea07cb03e481f3c20c60d9f047782a1411e2084103f681f34002e07f103f081f5413b202c10695821dc09f2029f08fc802840376023d009b82edc03fa07e70927813340fca082507c8400de0fae07c903e78418c1b3e07d503f081f2c13b2041b050581f6416c20bd30000849ec017200b70049800140fc6001703f88219c18aa00370410802140fd205310053822a415060097081e823bc18e2036d000681fb4248603d301cf846140fde0921073380ff41b8208dd0988846b409c20d21086f843440fce07f504aa83772014f07f10298820840f9207cb03e78418c1b3e0c5503ea81f5c0fc209d9050581f6410ce0b61000b83c9c24f60801045380f04117608b7045f80f142262039d01cf8480401c611e5046a80dd418220da101a781fb4235e002100128248407520359000982e840fce09110486823f411e200a7006381fd40582134b0695831cc18b20e0d06334031e0fda07f10721827140fe606ab06594029e0fce07cf03e581f840faa07eb09678325c16460bdb04a481fd411a600c704c88256c01330959025a40216006e082103e481f5c08360001093d802e4016e0093000281f8c0f9607cf08318367c18aa07d503f082764141607d9043382d84002e07f10070802140a7601c503f68025c100208a7045d844c4073a120108f283682012f07d703e481f3c20c60d9f03ea81f840f960a0b03ec82d8417a607f1045482a0c1d0208ef000681fd4248603d303f7824842359008583eb8106c0002127b005c802dc0126000503f1800dc01c2082103e481f2c0f9e106306cf831540faa07e104ec8282c0fb2086705b082f4c002e07f10042822a4150608ef00068490c07a607ef0490846b419620d6d03fa8046c05d20113007f81fac0a52062708e0845ac22ea07ec8042c00dc0f9207d7020d8000424f600b9005b8024c000a07e303e581f3c20c60d9f062a81f540fc209d9050581f6410ce0b61000b81fc41e4e08010453822ec226212010018841b423ae034f03f98025c0fda01e3004281fac0a52009508d78336405b6022703f781dac09c5009783e581f840faa07cf03eb8276416c207f1029a8406c0129008583e78418c1b3e07c90400844c4240207d7020d8000424f600b9005b8024c000a07e300188229c20da0f2708eb81fcc006e07cb062a80d3c104200e107bf81f840faa09d905b0822ec141607d904338005c0fe201e300428025c0a6212bf099681834235e07ef032680b6c044e077307204025e0fe608bb093d80004017207f1005b81f5c083607cb03f081f540f9e09d9004a814d4012d00858431825a41899003783e481f5c08360001093d802e4016e0093000281f8c0f9607cf08318367c18aa07d503f082764141607d9043382d8417a60a51000b81fc40fca008503f48033c0a760529029a81fac0fda00d704b4805a4006e08010453822ec2262081f00738025c24020031054b83a1403d207e704e78276c11e2060b092180f4c188207ef068a8198c06660ea503fa4025e0fd207d7020d8000424f600b9005b8024c000a07e303e78418c1b3e07c90400844c401ce081f045381fb40f960c55000b81fc40fc207d504ec83c9c02f60611004c8025c152e01a5054683aac0462022f03558016421290037893d80004017207f103eb8106c016e0093000281f8c010a00cf029481fac0a7607e903e481f2c0f9e106306cf831540faa07e104ec8282c0fb2086705b082f4c002e0f27045482a0c11de000d001d803fc07a60aa1055182ab415520aa504908303c0226085704268216c1c02008b001b8029c22e60cc680b4c1fb40fd607e903e481f8c0f9607cf08318367c18aa07d503eb81f8413b20a0b03ec8219c16c20bd3000b83c9c24f6029d00f28042c248603d303f7824841132032700bd82a0c1b86000d001d803fc153e0aa3055482a74138e0c0f00b48016410ae0dc107e78475a02f707e903e481f2c0f9e106306cf83154100208a7089884804103e016d801883cda01af07ed03f481f3c0faa07d703f081f2c141607d9043381f2420c60d9f05b082f4c0fe6029d00f28042c248607ef067a8226405ea02f3006b822dc117e032700b4c1fbc0fda11230138808c40fce026507854042e108208ef07f6403be00620a84806bc31541506000d001d803fc155500cf83f481f940f9207cb03e78418c1b3e0c5503ea81f5c0fc209d9050581f6414a20b61000b81fc41e4e127b004a822a411de124301e981fbc121609210052839bc07fe03fd0327845ac073e07f304578226406520e7d03f38273c073a07f302cb81fb4230a120c8052c250c128a095708b740256114e08bb08da402160fca07cf03ea81f5c0fc207cb04ec8282c0fb2086703e48418c1b3e0b6105e981f8c002e07f10793849ec0a620c710542802141b89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3703e682484255a0d6901d680edc075203b105d084d840fda09110486823bc1cde0a85045b802140a760529029881fac0fd2003100738033c01ae07ef04348044c249e07e700fe80984223a07f3092c82d0c0abe06110795808ba022707cb03e481f3c20c60d9f054281fb4002e07e502718226c1dc500d783e581f240f9e106306cf81f5c0f9a) (ReplayFast.packedGroup 0 0x3783f081f540f9e09d907938418c1b3e07c9050582d840fb2))))
def a15 : List (Nat × Nat) := [(27,0xf907403001700a904c82280f0050024810007203701a80c8050018), (74,0x7f03c015c07f03881840ae05001b80c005e026), (75,0x3f81e00ae03f81c40c205702800dc05e026), (76,0x7d83ac1a00cf065031811c04e), (82,0x3e41d00e706c03501700b405381e00aa035), (83,0x1f80c0030817409a040), (99,0x1fc0f006002b80c2057028010006e026), (119,0x155011408402a80d402a00a), (133,0x55406a02a414a08a03a01700b005502480d402200a), (137,0x7003301800a904c824410807102a8124080020), (182,0x6a02100e805c02c01540920350120030010005), (189,0x35018009904381d00b8058024810006a011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19907ec84944199e0d7d095a847e40fe606ab056d82bca008f07f503f281f5c124207ef03f18005c0f9607e103ea81f3c13b2127b08318367c0f92010903ec80544115207ff0460823bc08fe004701af81e6c05de07e907728346c07be014f08ba402ae0fae07f102e581f8c002e04e503f281fbc0baa05c502dd81f2c0fc207d503e78276420c60d9f03e4807140fd200ab096a804240fea07d903138011c0ffa0a8300a8c342c01a3090f063c4011e0fca07d703f18005c021207d903f784b540fea092103e581f840faa07cf04ec849ec20c60d9f03e4844c4150a08010460823bc16f6035f03cd83b941a3603df00a781fcc064e01eb05e282efc166e0259012a8011a015707e300e281fa4037607f1029481f5c0b9600170272843a40fca092103f7817540b8a05bb03e581f840faa07cf04ec849ec20c60d9f03e480a0c050a028d017a802ac22620a850400803e4118208ef05bd843740222035f03cd8203c21aa0d1b01ef84c640fea062700a781fcc10ee0327088184a141ba2134103438197c17a900ab80e281fa4037607f1029481f5c0b9607ef03f28226c0b8a05bb000b81f2c0fc207d503e78276420c60d9f03e481ff4104a00e3066782a0c025607f301c0807b40c1a0adb08c1841ec187e00d103fa400560fae127b0000802e40fe2003702e581fbc0baa05c502dd8106c016e0093000281f8c002e07cb03f081f540f9e09d907938418c1b3e07c9000a814c418e20a8506e28480424aa00cf08c280eb4075207e7000c81fd40406031b00e884b5404b601bb013f80a34061a07eb011580e041f460557005581fcc0c1a0adb01ae830fc01a3064103cd822fc139100ab843b83d0c0141001983f381f2c0f9207cf08318367c0fc207d503eb8276418e20a8509008371424f60001005c81fc40a620921001b8172c0fde05d502e2816ec083600b70049800140fc60017079380064066e03bd063c823f405820aef043b80c9c113208690130828fc0306027f014180a1c051a019903f580e041f46062700cf80284051e0fb900d68440c045601f100a8819f40cf603ea800cc1f9c0f9607c903e78418c1b3e07e103ea81f5c13b20c710542848041b8a127b0000802e40fe20531001b8172c0fde05d502e2816ec083600b70049800140fc60017079381f4c0fbe07d9043480984030607f3043b80c9c11320bc5013e809fc050602870146806640fd6038107d18189c0142028f00cf806b42206022b00f88078403de0faf00a8815bc14ea0a730538829ec14fa0a6f053582a2401a2136d000c802ac1565015181c0814c4118a09d9028c8147418a608bf022a813a40f36015105ea824440373047b0242406b60c4e02f501018081403f20dd1010a8147405ca04e9027382f5411a60883041682e5c1b3a01a7841182aba033f125101148066e1ba20a4280ccc06ec24a5018383f781fc40c1a069508c180d740fd6032705e2806ec01af01fd04c040056118a07d70490849ec000200b903f8800dc0b9607ef02ea817140b76041b005b8024c000a07e3000b81f2c0fc207d503e78276420c60d9f03e481fa4038a001508c283e3422aa07e707728060c0fd600f7098c81fd401ae07d904348098403520e79058781a541fb20d85096882a1201af07f503e481f2c0fae092103f081f540f9e09d907c681f9c20c60d9f0462845541dca05cb03f7817540b8a05bb0793849ec1e5e03b3088b80cf4224e126103cd80e741f9e0d1b01ef819140c96014f006b80d72030707c903e581f9c0f9e106306cf83b940fae05cb03f7817540b8a05bb000b81f840faa09d90793849ec0a52099d096980e741e7a08a9054180df411de00f9086a81e6c263203df01ed81fd424c2014f03f98035e22ea00af814e83d02002b07d7020d8000424f600b9005b8024c000a07e303f480714118a092103f8800dc0b9607ef02ea817140b76001703e581f840faa07cf04ec8418c1b3e07c9006b844c4150a0801047781e6c00ca001503f382934249e04c10504835dc075a03a903ec8437c10d203ff01fe80fe403520adb005781fac0a520cc304578060c0fea025d018d83d34262a134c80c1c1a54258a0573025381a4a015f07ef03ec821a4018e069504d9807fc04ba031b098a808a2002b000103e78418c1b3e07c903eb8106c24f600b7005c81fc401260005001b8172c0b7605c502ea8035c226207d503f081f2c13b20a85047781e6c00ca080103f181fa4038a08c5049081fbc002e0f27007c807440fea0183058781a54002a07eb00578493c09820a090255812b421be03ff03484005624f60001005c81fc40fae041b005b8024c000a07e3000b800dc0b9607ef02ea8071403a207f500c181a540b8a05bb03ea81f84161e0065040081f3c0f96052903138460c13720187086f80fe41366068d02bd80052030707f308ba80794064e0b7e800ac49ec000200b903f8814a40fae041b005b8024c000a07e3000b800dc0b9607ef02ea8071403a207f5007c80194100205bb03e781f2c0fc207d500c18460c1372018703ec8437c04c2001500548065e1e7e136480c3c25a413b2125f08a483bac0ade057900bec24cc11a500af805c81fc40b9607ef03f4807f40306003b02ea807440fea05bb03e781f840faa00af01dd805f2030707f308ba80bcc176d017d82e2816ec12d211490585805f40c7a02b300d880914176e022f00f48460202fb069502e2816ec161e0c6b00b482f5413720ecf049d84bf2015f003b0032820040fb210df013080054015e098280b4c220c18d60b4502f3824f4244d00d783f181fa4038a08c503f781f5c002e07cb03f081f540f9e09d9093d8418c1b3e07c903fe81ffc00620a8304ed802140fd600cf03f38074403fa00f703fa83f64047e02ef04c782cc4176e022f08ba81aac03d212590497812a4161e093301d48451a019f03390927402160f9607c903e78418c1b3e07fd054181ffc0fc207d503eb827640a52038108da400de0fae041b0000849ec017200b70049800140fc6001703f881f2c006d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x118501d480a0c036a01b100e880acc008d019f83f181f5c0f9e106306cf81f2410020151089881f6403070199014180422015707d703f88172c0fc600170272843a40fde07e5044d824840baa05c502dd81f2c0fc207d503e78276420c60d9f03e4814a41716118501d4802ac03a207f503138011c05060285023f8300c150a0dc504038200c010a) (ReplayFast.packedGroup 1 0x4782dd81f8c002e07cb03f081f540f9e09d908318367c0f9204e5005581fac037601fd007b8067c11520a8307c5811fc0076))))
def a16 : List (Nat × Nat) := [(10,0x1c00cd060026412206102000e4050010), (12,0x3fc1c00d5067033418009e04e026412206102000e4050020), (27,0x1d00c004c8100072028), (35,0xf907803a41c80e006703301900c005c02c015209904881e00e2068030813c09a04001b80a0030010), (66,0x1f20d706a030017009902000a0030005), (87,0xbe83c016807d03881a00c205502800dc06a014), (103,0x2bf033c19a0a9048822010e010), (104,0x2e015e0a9046822010e028), (107,0x17107002000c205802b814009e020), (168,0xd005c02bc152091044021c050010), (180,0x8003fc1f40f607603ac1c00d606702bc0fc05e), (190,0x3f41b40bd05d027812408a), (193,0xf006403000d006102b814009e04d024810005e005), (195,0x1fe0fd07c83ac1ae0cd06102c015e0a9052028813209204602280fc028), (203,0x33815c06e02f014009e04601f00bc04c00e), (204,0x14806401a00c2057028013c092005), (205,0xff07c83601ae0c604b01840be056), (211,0xb882700b803c0100074028005), (220,0x7603ac1b80cd062023009804b)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9f062a81f5c1242001703f081f5413b2127b00e2814ac0826049d089881e6c114e0e6f083e80d040bde114908c280eb407520edb06e48234c0ed2081b02b883c7c21b604b08023c0c6c0fea0333019381f240fc607cb03e78418c1b3e0c5503f28226c008e07e90046c345c02760c4c8023c1f940faa07e103f982c3c0fc6001703f881f2c0f9e09d908318367c0f920531063f818340c3e06270501831b40fd6055b02a1806ec182601db054280ea417860bf6800ac0c6c0fea0327000b823bc058204e303f44001e0fae0921093d80004017207f1001b8172c0fde05c502dd8106c016e0093000281f8c002e07cb03f081f540f9e09d9000a8011c0e0e07e70054822a411de0f8b03cd80eb407520007073780ffc07f2008d019380c6c066607f303fa82b6c1365008d83eb849ec000200b903f8800dc0b9607ef020d802dc01260015002381c1c0fce000703ec821a4000a00a902dd81f540fc207cb03e782764115208ef03cd839bc124207e3000b83e2c230a07ff03e48418c1b3e0a8303f2817541e9a101103f480a0c050a028d017a80b0c0b05000783e581f240f9e106306cf8001401520a8303ea81f840fae07f104ec822a411de079b0032824840b9607e3000b83e2c075203ad08c281f94077e08c103f78226c0d8e05d502e2816ec14120007043480f7407c6014507a6840440fd2027d014180a1405ea053101b6811fc073e01bb03f5804e4109a085b00d68034c04ba008d0407806fe103611ee80d6c17140b7607e103ea81fd42082057300a781a1c0fe61285032f8197417a9014583e781f2c0fc207d5019380c6c066607f303fa83cec1af60adb02478187c1ae20b088003c1f5c0f9607e103ea81f3c13b208a90477848ec068207c908318367c150607f103cd801940db207e5000281f8c077e092103f781cdc24f606df005881fd40bde0c630469815c4000e0327034f81fcc1e760adb01ec831ac0c3e0b090636831ba000f07f502b881c84105e05ef039481d040fae07cb03f081f540f9e09d90454823bc247606e9036281b540dea07c908318367c150607ef03f28226c0e0a0725039381cb40fc60017038581bf40da6127b057b81bb40d820f27037281b740de6074507a681c4c0fd2053101b681c6c0d9a039f0733841040d9e10d1039a8497c09ce073f03f9806b4000e0711043b807ac051a02f509ba81c74166e0a210113808ac1bb6128505138209c08fa01bb014781984111e0731038081c5c1daa073b035d402c60faa07cf03e581f84115208ef046081f2420c60d9f054181f94124207ef03f181fc413b2031b07a681fa40a62036d01cf8399c21a200b1042a8216c20220281014680bd4028a060d07698234c22920c6d00c1c188409d20c7f03368142a028b031b03f984a141e8e11028058c1fa406da07ef018d81f940fc603bf04778230411360921000b804e4050a013b005882efa027307e9029881f940f9e07cb03f081f5426ea012b03f9807b40c1a0b4b02858234c09d20c6d08a4402c60fde031b00a281f940fc603bf000b8097c0fe61103062780bec060601390058405160fd207e503f180efc0fde00170146808fc04820bbf09ba8097c0fe500a983f281f5c124207f102e581fbc0baa05c502dd81f8c002e06fd03e581f840faa07cf04ec8418c1b3e07c904008229c06721131088081b14104a00e3005483cbc077a0c7908c280eb407520e93047e8044c0fd607e900a282bbc07ce07f5018d82714051a123880a2c2434122207e503f781f3c0f9607e103ea821a4262e07f3016082b6c159e03330750402a60fca07cf08318367c0f92080108988038c104a08a703eb81fc40b9607ef044d81c140e4a05d502e2816ec002e07cb03f081f5413b206e103ec821a4262e07f30054804ac050a02730684809740d5604e303fa81fa4161e12550306831fc075a03a905888187c025f0c6d05ec402a60fe6073d037b81b1c0fae092103f8817540e4e05cb03f781cb40b8a05bb038581b4c0e6e127b057b81bb40f9607e103ea81f3c13b206c1079381b940dba06f300f1807b40e2607e9038f814c424aa060d057f81c6c230a03ad01d481cc420f6050d08c080e3c06ea06d5056d819040666074303fa81b440d96073b061f81cd40e8a0ea104e58034c0f36138d038b81fac0dde08bf01e381ba409d606fb094681b640e1e0b3e8023c1f5c24f60001005c81fc4006e05cb03f7800540fca089b02ea8106c016e0093000281f8c002e07cb03f081f540f9e09d908318367c0f9200470054820040672113104128038c030607d904348042404fa0283014280664025e07eb00a2814a41d26044d01c080f1c192e019f864781fd2030707cf08318367c0f920801089880ce40fae092103f18005c0f9607e103ea8276402a203bd063c8125c1d2608fd01f38060c0fd500a983eb8106c0002127b005c802dc01260005001b80054008e07e5049081fc40b9607ef02ea817140b7607e3000b81f2c0fc207d503e782764115208ef07c580efc0f3603ad01d4802a4069a0493024b81244092a019f096a804240fea07d906318234c035a0adb034a81a440c3e0b090636823dc18dd01ad83f281fbc002e07f30193807ac178a0007059b4067e0f9607c903e78418c1b3e0a8303ea81f840fae07f104ec822a411de079b0032824840b9607e3000b83e2c075203ad007c81f94077e004703f7817540b8a05bb0793849ec04fa02810141811fc0222053b00e2806ec101e081103f481fac06da0bf709a08330c17aa0bdb0737823dc033e03e5006a83d140c5a051f0273813d411a606530631824ac06660b25063681ad201ab0433006a81fd2033f07eb03e781f2c07ba019f006981fd40c4e0ba280cfc1fbc04c2086903f581f940f9e07cb03f081f541e8a008d03cf821340a3e1317027381fcc015708d3056d841da015307cb03e481f3c20c60d9f0541801940faa07e10454823040fde035f050480d0c0fb20e6f043480984021200a9075c4011e0fca07d7049081fc40b9607ef02ea81714008d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1131054281e6c10020065009c80d740c8a09b9030880514073a039f01d6822bc045a1147047c82cb2028b07f503eb81f3c0f9607e103ea8399c07fa10d100c3839ba02730801046281fd40f9207e303e581f3c20c60d9f062a80ea41b0a0363026081f9c1cd20e67001d815dc073900d382aa8064a015304c104b4823140f9207e303e581f3c20c6) (ReplayFast.packedGroup 0 0x4783f981fd4161e00470462825a401a607e900e2814ac0826))))
def a17 : List (Nat × Nat) := [(3,0xe0060026412206102000e4050010), (10,0x1f20e607203301800a905282641220810388184092040), (35,0x15502000f907483981c80e006403081800b805802a4144099049024411408804081f80f807803881a00c2050024810006e035014006002200a), (70,0x1980c803601a00c20550268124022008), (84,0x3fc1fa0f9073033c19a0c806002d813209103401840aa04001b80c0050011), (85,0xfd07303901b40c205f02c815e0a204f027012408a), (88,0x7803981c80e006603201800b805b02bc15209e04e026412208603f81e00d006102000dc06a0320170098040018), (105,0x1fe0fd07c83981c80d5066830814407c), (106,0x1800bf057810007e037), (151,0x8003f41f40f207303801980c205d82880f8061), (156,0x2000fa07c83a419a0c806002e016009f04c824411007e03401540800370130060022007), (162,0x1fa0f9075839819a0c0058029c14809e04c825c11808603f010006e028), (193,0xfd07c83d01e60ed06c035c1aa0b804c82500f0054), (207,0x4b81fc0c0057013c08003701800bc04c00e), (223,0xf006401c40dc06c0340140092044018003c010007)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x106306cf81f2424f607d7020d80004017200b70049800140fc601c503e68005c0fe2003702ea814ac2262080103e58104c0fe6096902e581fbc10de0c5502e2816ec0fc207d504ec83c9c0636033303fa82c3c008e07eb0965806d4010e07e70054826e41612067901ae826cc120e042f021480282015307f503f981f5c1d3605e5047f823ec11ee01cb0050c39bc07a90087807f800ec100201c500fe839a4015a01b08023c1fd40f9607c903e78418c1b3e07e300e281f340a560a850898831540fe207e103ea814a42306062704dc81844006607e7073f841c4200e005908508215c10b601210050400ce0ae6128e800cc1f240fc607cb03e78418c1b3e07cd062a81fbc0fae001703f881f840faa0283000c80c9c0636033303f981fd401a607e900e284b2c261a07eb03f3814a42306062702b984a3c1371001983f881f8c04f20019014680a0c04fe07ef03e6821bc0f9207cb03e78418c1b3e0c5503eb8005c0fc207d504ec83c9c24f607d303ef800cc0fd201c500d4814ac25960c7707828043422620a8503f58016400aa005300748206c118e052908b480e741e7a0023065c83ebc06fa0857042d8157c0a8a0a890663808c414d602a105378460c14fa07f5053d807ec158d0033814680a0c04f207c903f181f2c0f9e106306cf81f3418aa07d7000b81fc40fc207d504ec81f4c0fbe0531063882a141b8a1201040f82fec00b200550029841741912111f01cd82a2c1176037903f580d9c08820faf0544829ac14de0a7d053d829c414e6008703f1806ec0f9607c903e78418c1b3e07e103ea8276418e20a8503e683154002e07f100a2800cc0a8207f308b0829d2003307ef03e6821bc0fae001703e581f840faa07cf04ec849ec20c60d9f03e48242c1222096901ea806a40fd20531063882a141b8a0bfb045d846ba000f07d7093d80004017207f1001b8172c0fde05d5020d802dc0126000503f18005c0f9607e103ea81f3c13b2106306cf81f241242000704378011c003207f500e181fcc035206b505e281fa40506028d0054831c4150a0dc500588074c230a01c704e28244412c207eb03cd82f54070201d7845f84b3a03a707e303e781f2c0fc207d5088f8308c039307eb00cc81f9a038f07cb03e481f3c20c60d9f03f081f5413b20c7105428207c1b8a08c503f8814c40b9607ef043781754002e0bc5014683154230a035904e281fac1afa136b0051811040ca604830244818840aae0bd50950837320387001903fa81f5c08360001093d802e4016e00930002800dc000e004703f88172c0fde086f0490817540fc6001703e581f840faa07cf04ec8070c1a8a0bbf096a84d440fca025d03f3823140fb2078309364070e0fae041b0000849ec017200b7004980014006e0007002381fc40b9607ef043781f240fc607cb03e78418c1b3e0c5502ea816ec002e07e103ea827640506028d00548231412d201c303f480714228a052b096584c340826014d089881fac0fce079b02af82004044e0059083e84b4c1cdd01c384b482314050607c903f181f2c0f9e106306cf83154002e07e103ea8276418e20555054283714103e00b100a281fac223e0d7d01ac84dac0383044108f5405160fc601bb00cc801ec020900b183e581f240f9e106306cf82a1424020dc503f1831540fc207d504ec8105c202601bb0814402a60fae041b0000849ec017200b7004980014006e0007002381fc40b9607ef043781f240fc607cb03e78418c1b3e0c5502ea81f840faa09d903f284514082e07e900dd81fac015207fd03ff8480420260fa30541402a60fae127b0000802e40fe2003702e581fbc000e086f02ea81f940f92041b005b8024c000a07e303e581f3c20c60d9f062a8011c0faa114503f481f8413b2041700dd81fac223e1185097780ea4075a001903fa817140b761131016182004001a0819005881f62003307d7020d8000424f600b9005b8024c000a003700038011c0fe205cb03f7821bc0baa07e3000b81f3c20c60d9f03e481f2c015207e9000c81f9410420d45020b80bd4037607eb0313800940d2a07f3098b8038c07ad002583f8831fc0b01001983eb8106c0002127b005b802e40fe200930002800dc000e0047005481fa40b9607ef0437817540b8a05bb03f181f2c0fc207d503e7827641e4e106306cf81f2418e20a8506e280064037604170012805141a2201ad806981fca028b07e300dd81f2c0f9207cf08318367c0fc207d504ec831c4150a08c5043783154002e027f01418066400f607e70260847ac0fe60877044c80514032708470614400960fde086f03f18005c0d2a07f3043b82264178a00250614400660fae041b0000849ec016e00b903f88024c000a003700038011c015207e903e581f840faa07cf04ec831c41b8a053103f5826740702118501d680ea4003200eb82268325a004b028d0141809fc04f20877040f848040f9207e303e581f3c20c60d9f062a8005c0fa607df03f081f540376019908b0827a422be0fd903f38202c01d600fd0080813041886033908bb8331c1bc6118501d680ea4051e047300128234c105a116309634051610ee07cb03e481f3c20c60d9f03f081f5413b20c710542848041b8a053103f18005c028a07eb00cc827a40fce080b06218331c075a03a907dc82c24030f096105b24051610ee053107d18189c02730fb90663402a60fae05cb03f7821bc0f9207e303e581f3c20c60d9f062a817540b8a05bb000b849ec0fc207d500e2806a4228a052b020982c3c0d2a07e5089882a14028a013903ad82f1401520283014a405160f9e106306cf81f2424f607e300e281f5c002e052b089881fbc0f960c550437845140fca01a903ae84b84015207e6809cc1f540fc207cb03e781f5c13b2079b0032820040fca09690462824840baa05c502dd804e406ba064504dc80514073a039f01ac822bc0912048304ae819c41231004783eb824840fe205cb03f7817540b8a05bb03f18005c0f9607e103ea81f3c13b2127b08318367c0f920327018d80ccc008d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53077883bdc03d2014c8029c231c0fa607d5002c8015400a611af08b483ebc06fa0a888056c1f8c038a07cf08318367c0f9207eb07ac84b2a015308c704b4811d41dd60c35049982b6c0cce0349065c83184115e08e1047380e92014309b9023a83bac0cca0c348043c1fcc0fc207d503fa802a4161e069502f8826e416120ea701ae4011e0f9e) (ReplayFast.packedGroup 1 0xa707e70043848e404ba025703ec8246c07aa00a9054081fec0ff20a730538829ec14fa0a6f0535802b40a52))))
def a18 : List (Nat × Nat) := [(3,0x7003001320910308100072028), (12,0x5c41e00e6072038019a0c806002e013209003c01a00c204c02000dc050018), (18,0xbe04001ec0f006a830017009903c01a00c2050026810006a030), (25,0x8003fc1fa0f6075835c19e07e), (35,0x33418009904802040f806102a8100072028), (41,0x2e00fd07c83c01d80e907303901c00cd06403081800b80548290144099049024011808a044021810a08003e01c40de06a03401900c205802a814009c04c021010006e02800c0044010007), (80,0xfd07c83d41dc0e606783341840b0057829014408c), (86,0x6b032018007f03401840aa05002000dc010007), (117,0x7f83e41b00d7067825810e056), (156,0x26810007c83d81b00d505c02d00fa03c01b80d4048014), (195,0xff075833c19a0aa04f027012408a), (201,0xb882ac0d803c01a80c0022005), (214,0x3fc1f20e6072035419a0c206002880f8040), (224,0x3f41aa0d00668230098045), (228,0x5201ac0ce06403000d00610280124080005), (235,0x7c83cc1ae0d5053825810e056)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x650733841a20043091b093d82004114e0c7901de844c411fa084101f38038c116a11e4800ac1fb40fae07f102e581fbc0baa05c502dd81f8c002e07cb03f081f540f9e09d9093d8418c1b3e07c900238315410de002104008229c2262081f002881fa421f6005501d5838cc04f2008f000a81f9c00e60c7904888243c11fa0061012d8098c0fea0261000b8011c0f9e106306cf81f2410021131040f81f2c18aa05cb03f7821bc1c66007902ea8229c2346091b03f48151c2402053503f081f5413b203e701f48108c116a0deb08f28038c245210170242401860fde07f103e781f2c0fc207d505df809cc0d620899081f81fca00ab07ed03eb8011c0fde086f00108229c0f9e106306cf81f2410021131002881fa40a8e081f090081f8c0f960c55029a8005c0fc207d504ec80e74253e111f045a822ec0fd60e4b07da8038c2452124503f38018404f2008f00a9801cc12360c7904888243c11fa0485002a81f9c0fde086f03f081f5404c212dd000983874113201ad03fa401ce0fde086f03ec8098425ba0013073b40186103e07c903e581f3c20c60d9f062a81fbc0fae07e70939810fc0fb203d5002cc2444121e08fd02428015607ce0aef01318358a00a3081f090081f240fc607cb03e78418c1b3e0c5503eb8005c0fc207d504ec849ec0a5600e70018806dc153207eb07198447c0109002183f781f5c0fda0047043781f240fc607cb03e78418c1b3e0c55029a8005c0fc207d504ec849ec11520a830477831c40fd2002300108488c073a0e67002881f9c1cd200650030840bc07a9005183f6814d40fde07e30650835340fe6103b043b80a74147e0ddb0141807d418ee0a6307224008e0fae07d503e781f2c0fc208a9047781f2420c60d9f054181f8c18aa053504ec80ec40f36039d003280ff41cce0e69086f849040fcd002183f7821bc0f9207e303e581f3c20c60d9f062a81fb40a6a0e7f078281f9c002a0ca106a681fcc20760a3e800ac1fb4097a053503f781f3c0f9607e103ea80eac075e001503f982264147e02730358840e4062205f1094e815a425fe0deb049584c0c1b15001581d780eac097a05350354825a40a9a0adb094e839ec1bd6092f033b840e4147d000783eb849ec000200b903f8800dc0b9607ef02ea817140b76041b005b8024c000a07e3000b81f2c0fc207d503e78276420c60d9f03e48001c0a6a001500238315410de00590010846140b4e05a501d580ebc004608a90541831c4118e07e9003f806a41e0a108304b482b6c1a22005b03f34008e0fae004704378005c0f9e106306cf81f2410020f9d0898801cc05b607e88010c1f8c002e07f1029a801640fde0047043781f240f9607cf08318367c18aa07e103ea827640fa607df01ce8399c00a2080101c084a7c06f2113103f584804103e01bb067f83dbc245207e9087d8151c00e600230010820d4043e02170112801541f5e0a890535829bc14fa0a7b0538829cc0ff207fb004381fcc10ee089905e28376c050602f5055a8043c05ca00fd0448830aa010f053503548183418fe103f028681f1c178a07bf06a5401460fde004704378005c0f9e07cb03f081f541152103d046382f0c0fd2007f00d4825a40a9a0d0104e7801440fcd005983f78011c10de07cb03f081f540f9e09d9049080ec409aa076d03ac8322c073a039b0893822d4223e08a903f4841bc0351004783e581f840faa07cf04ec84e62002b07f1029a81f5c0fc6001703e581f840faa07cf04ec849ec20c60d9f03e481f94002a0c5503e680524124203b103f483754073a039b01e682e2c038a022d0454816540b4602a1014e848fc06ca07f30472841ea002b07f1029a81f8c24f607d703e581f840faa004701d880054038a01d5081e81fa2002b053503e581f840faa07cf03eb827640762039d0733824840fc6001708318367c0f92001501e68356411520a8303f3823bc247e00f903cd83b9400ca0e30800ac1f2c0fc207d503e781f5c13b2039d03f781f94113607e300468105c0fd20015081e822ec0f35004783f281fc40a6a07ef03f18005c0f9607e103ea81f3c13b2106306cf81f240f9a0087043780a640fea07e9034e80064008e0c910983844c405d20c0904d880092003302230110836da000f07d7093d80004017207f1001b8172c0fde05d5020d802dc0126000503f18005c0f9607e103ea81f3c13b2106306cf81f24000e07cd062a821bc003207e504108226c010e07f5004681fa40a62005900dd81fac223e062708c2800841b6e02e901998009200b307e303e681f240f9607cf08318367c18aa07e503f78226c011a07e9000b81f840faa09d9002380434192200e5089882a1410020c09047780db4207a07eb07c38461418a10047844d821bc18aa0283008d8351419d60059010e840f4182608010898400660fae127b0000802e40fe2003702e581fbc000e07cd043781f24083600b70049800140fc607cb03e78418c1b3e0c5502ea80064015207e900e28451401c2032d0023402a60f9a082103e481f8c0f9607cf08318367c18aa001703f081f5413b20531063882a141b8a12010071802a40fd601bb07da83c3400b2129e8054c1f2c0f9207cf08318367c150a120106e281f340fc207d5088f80e04230a11e500104021e0fde07cd043781f240fc607cb03e78418c1b3e0c5503f081f540636021306db8451404f20283002c81fa4260e111f0029c06ec0fd5001983eb849ec000200b903f8800dc0b9607ef000381f3410de07c9020d802dc0126000503f181f2c0f9e106306cf831540baa05c502dd8005c0fc207d504ec800641a2207f3002981fa418e200d302aa82a141b8a07f5040f80c6c24720bbf01a380974023a011b03ec840c412360c7908d18291a00a7000703e681f5c24f60001005c81fc4006e05cb03f7821bc0baa041b005b8024c000a05bb02e2800641a2207f304b481f240fc607cb03e78418c1b3e0c55000b81f840faa09d903ef807140a560413089882a14100208c70023828e4177e124904498225c00a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7ef013c8084c0fea07f10437835140d6211ff008d81f240f9607cf08318367c18aa053503f081f5413b2002103f3817c40ad212d7031381fac13d200e3089882a141002036d082080e7a004307d7000b81fbc10de027908ff8023c104207c903e581f3c20c60d9f062a81f840faa09d900398042404c6091b0010822a4150608ef01b680f54073e) (ReplayFast.packedGroup 0 0x30c35ac01c207f304f4848f40fd60565020440156075e03ab03eb81f8c002e))))
def a19 : List (Nat × Nat) := [(3,0x1800990308100072028), (10,0x7483341900c005c02640f006002000dc050018), (12,0x1e00e104801c40d006102c8134022008), (16,0x8883c01b00d506002e0132068027813409204001b80a0030011), (17,0x7c83981c20c806002e013209104301a00aa04001b80a0030011), (35,0x38419a0c00548264080010), (40,0x3e41c20c806002e013208403401540800300140060022005), (41,0x1ac0c00308164092040), (42,0x4441e00e607203841aa0c806002e014209903c01a009a04001b80a0030011), (44,0x3c01cc0dc06703341880b0057829814a08e038813c09802e), (48,0x5c029010007f83e41d20e607203841b00cc06403081800b8054828813c09c049024011407e03c01c40d005502801340920400180080022008), (57,0x2e012e078030015c068027810006e011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9af00d1805641da2003b04008229c06fe113101d283f3c1ec20fe107d3823640f9a0c9d03f281f6406d2026103f7400ee0fb607e9000b843240fda07cb03f081f540f9e09d908318367c0f9208a904778024c070a0fcf08bf81fbc0b9609230895842240fb2026703fa827b40d3602a1030380e8412ca07e4800ac01940fce000703f5803dc000210c903f6806ec00d6006d003b8019c00d2006f00478279c002a00b5001d4005611da001703e581f840faa07cf04ec8418c1b3e07c9029c8174c16ba0a8506e2840cc1902002703ec824840029003b83f58023c037607e7000b81f2c0fc207d503e78276420c60d9f03e4826bc023e01590768802dc1cce003b01d2844c41506037300738022c1ed60fa703fa81f9404b6036903f7402de0fd6001704d7806d4023e00f700dd81f2c0fc207d503e78276420c60d9f03e484a9c0fea009305428371401ce008b045d802c413f20f1503f783dac04c2104e8045c039c002e07cb03f081f540f9e09d908318367c0f9203a506e58394c1ed60829042681f34209e0c9d0045402c60f9607e103ea81f3c13b20391045d827e40fde032d03f9824c40153060f05124024e0ffe08a70718844c2011f07e7007b806ec002e07cb03f081f540f9e09d908318367c0f9207dd075b814e4135e015907688021c0ffe08a701b5844c41b8e0e308043c1f740fce001703e581f840faa07cf04ec8418c1b3e07c90542837141c3e00e701bf827e41b9607ef07b584c642165006583f38001c0fd600f70000843240fda01bb000b801ac00da0077003381f2c0fc207d503e78276400de106306cf81f240fe203a300628032c0fba07db075b8019412420085029e811a408c20b510919402161d2e0c8901bf80e141c620a828032c1f2c0fc207d503e7827641d6e07ed03f5806ec20c60d9f03e481f3400ca0e9702648492c0fc9006583e6823b40fd600f703f6806ec002e07cb03f081f540f9e09d908318367c0f9207e9029e811a4211207d9000a844c4150a036b05b5838041c0a07e4800ac48ac01ce0dfa8003c1f9c002e0001086481fb400ee07cb03f081f540f9e09d90034801bc20c60d9f03e48001c0f9a001503f883fe4074600c5006581f740fb6111f05818305406e607e901b5800de1eda0a84800ac000400ee07cb03f081f540f9e09d9000a84b4c136e0004800ac1f34000210c903f6801ac00da007703e581f840faa07cf04ec801bc20c60d9f03e4802ec0186004503c381f740fb60c5701c183a540236014703f44001e0fce0001003b81f2c0fc207d503e78276420c60d9f03e48005401ee00f9007d844c4150607ff01c0800dc0fe205290003802ec018607dd070f81f6c0c560345074a8480c0a360789002ac24ec227d00378000843240fda01d503ff8005c00d6006d003b81f2c0fc207d503e78276400d2006f08318367c0f9200c5006581f6c223e0b03057480dcc0fd20fe500a38039c0fca0283054b83dac06d2085f001040056124200170000843240fda006b0036801dc0f9607e103ea81f3c13b2006900378418c1b3e07c9000a81fc41ff203a300628032c0fba07db088f82c0c182a037303f480dac021e0a85091980a0c01ce0a9707d383dac009a085f03f280d6c005b04d70010c348c0fdd0015849080004219207ed0035801b400ee07cb03f081f540f9e09d90037814a4000e01cf005d8030c0fba07db01c180e9c002a036b0919400560fba038303f38005c219207ed03f081f540b9605d302dd81714079e07ef098c81fd40c4e010f014182b4c178a0d0703f94001e0a520001003b81f2c0fc207d503e782764223212d30002c42a40fb5000183e78418c1b3e07c903e581f840faa07d7093d83c9c13b2041b0000802e4016e009303f8800140fc60017001b8172c0b7605c502ea81cb40fde000703f6814d4002a002103e680524124203b103f480e74073603cd06ac82e2c1e7a0e67045482a0c0fce08ef091f80d94115600f903cd83b9411ca127f01fe80f6c21a2002304288214c005a0589028a801440ca6015701508331a005b085304288418c0fae07cd049081f2c0fc207d503e7827640fda07f101d880f341152123f029a80e7411ca014903e4835640fce0d9f077283c9c07360365093f823bc0f3603db03788399c07fa10d1037482a0c00ca06d901f081b7c07be0729036181f8c01f206f903f28294c0d9e127b03f483cf40d96070906ea81bdc0dae0715036381c140e36072303938005c0e1606fd036981cdc15ee06ed036081b940dba06f3039080154026e013b00168475c198e047f04d181aa415b6073d0150806340322071703a381cec0e621183038781c740e8606bc802ac21540fca00e103f682cdc1d5e01f303f981aa40b59002383f381f9401c207ef044d81fb40fe20023013f80a14050e0051002a81aa40d6207f3043b801fe053a10a4802ac1f940fda07f103e781f2c0fc207d502d6807cc02560ee7042b8475c198e07f3015084a6c13160adb083b83bf40ca5005183f3815940ace0f4903fa4008e0fde07cf03e581f840faa101108ff81ac404b607f502b283cea004307d703f88172c0fde001503f28226c0fda053502ea816ec0fc6001703e581f840faa07cf04ec8418c1b3e07c9062a821bc10420021071980e6c00aa07e9002881ffc114e1131001183dd420e20d73052781f9c0fe6007980f9801860d520c328028c1f3c20c60d9f03e481f2c00a20a84802ac1f8c0f9e106306cf81f240f9607e103ea8447c06ea036d03f582a142402100e8010c1f5c0fe205cb03f7821bc002a07e5044d81fb40a6a05d503f181f2c0fc207d503e78276420c60d9f03e4809e402660d450358801540736002102d6806240fe60d7308d281fa4234e036d0825400860fae07e3000b81fbc04f2021303fa8046c0aca056903f581f9c17d6002103f4401560fae07f102e581f8c002e07ef02ea81f9404f2021303fa821bc1a8a06b1008d81f240f9607cf08318367c18aa053502e2816ec0fc207d501d880ed4075603af002a801840fd1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7e9003281f9c000e07eb007b8005c000210c903f6801b400ee006703e581f840faa07cf04ec801a400de106306cf81f24002a07db005a803140fba003b029c8174c180a039d079e822a41506038508bf823bc154e07ef084483b44174a07d9013381fd2007707db03f481f9c01ee10c903f6806ec002e07cb03f081f540f9e09d908318367c0f92) (ReplayFast.packedGroup 1 0x2b01bb000b801b400ee00670034801bc0f9e106306cf81f240fd20015005d8030c007a0787099f81f6c01260159004383b42002b))))
def a20 : List (Nat × Nat) := [(0,0xc004c8100072028), (2,0x1800b605a0100072029), (3,0x1ae0ce06002a4140099024810007200e), (10,0x7c835019c0c0054828013206102b813c09204602000e405200e), (16,0x2e00f006001e40d80610280100060029), (17,0x3c01cc0e406c035c19c0cc06002f81700b405802bc1480a004f027011807803401800aa050024811808003701a80c002800e), (22,0xb8034419a0c004881e40d80610280100060029), (27,0x554064022810806802c01540a0049012005002200a), (40,0x5381c20df06b8338180071028011808000e), (42,0xf206f83501a6052), (48,0x7e83e41c20dc06c033c140060), (50,0x1f00ce06002a4140099024810007200e), (60,0x1fa0f9070836019e0a003001740aa04d), (63,0x7e03c010007d03881a00aa04d02480f006a030), (66,0x15501aa0b805b82d414009904502200d0058028012408c02600c0038014008), (73,0x55406402140d0058028012408c02600b0038014008), (84,0x7e83e41780b805a82a4128034), (88,0x3e41b20c806002e016a0a904c825c10e068030816009204402000d0060008)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d10056801d411d208e703fa8248c0136069b03ec8178c18c20689031f82892008b07f1086481fb4038a07cb03f081f540f9e09d908318367c0f92080108988039c008a03a501cd814e40161004583e78418c1b3e07c90400844c401ce08a703f081f2c0faa09d903f8826dc0fd610c903f68071411da001701b9803dc0a7205d3081983204170a09f9049081fbc018e07cd06a08421c1a2207f2801ec0004219207ed000a81fa4038a00070036801dc0f9607e103ea81f3c13b2006900378418c1b3e07c90022800f41002113100738372c01d203a5075b803dc0e96045b058d403de0f9e106306cf81f2410021131000b81f2c0fc207d504ec8394c01c20f6b041481f9c0f9a00e587728039201d307cf08318367c0f92080108988039c219207ed00e28005c0f9607e103ea827640f0e074909be833fc0f9a08290072c248406c1003d802280054000e0001003b81f2c0fc207d503e782764115200e501b58032c074e003d03f840116000210c903f6800540fd201c500038005c00d6006d003b801bc0f9e106306cf81f240f9607e103ea80e0c06fe07eb045482a0c06d6081b07008045c047e00e500658030c008a078701ca81fc416b207f3003a84c2c0b960ba503fa403960faa07cf03e581f841152036b03e48418c1b3e0a830000843240fda001503f48071411da0007003b827640736003d05dd811a408c2108905a880216010a07d8801ec1f2c0f9207cf08318367c1506081b000b8000400de10c903f681fa4038a006d03ea81f841152036b07008045c034602830476801ac00ee09d9029c800f416b207f3003a8172c1246009d884481f64013713850042c00340f990075819681fba007b07e900e2823b400ee006f004d802740742019503f2807a403ca07f304988183c12d20aeb033981fd40f2e064b0353842240fde11a905df400560002007703e581f840faa07cf04ec80dc400ca07dd06bf81fac00ea037f000a844f4018a003c803ac000400ee07cb03f081f540f9e09d9064483a54019607f08032c0004017a00bb001ec022c0fe100158000843240fda01bb080e81fcc0f9607e103ea81f3c13b208a906cb81f94113e01eb01b8823b4000e0017003b801bc002a07f100458184c243e078703a4832b403021154800ac000400ee0371047683174219207ed00dd840740fe607cb03f081f540f9e09d904548365c0fca089f00f581f2420c60d9f05418005c00da006f006580c8c19120e9701cd80dec1812023f009d80bbc0462020100ff807f40fea07e7000a80394115a04fd08d3832b4149a07cc800ac227c1b2e0371057e83e1c1226082904e08234c1aca012d0279813ec08fa0b9f033082792000f00170000843240fda006d003b8019c0f9607e103ea81f3c13b2006f08318367c0f92001500038447c01160c8903f581fc41ff203a3006281f740fb6008501bf83e0a000f001500038005c000210c903f6801ac00da0077003381f2c0fc207d503e78276400d2006f08318367c0f9207e900e2800f40fd6006503ed802d4018a07dd03f8803a40a7205d3060280e7407360f3d045482a0c0f0208af08bf823bc01fe0aa1054f82aa40fde108904918131400ea0753060b403a60fe207db086481fb4038a001703e581f840faa07cf04ec8418c1b3e07c90965808fc023e011b005b81ffc114e08ef0898803fc0126038501d283f3c115e117f03f78172c12461089003a817cc099a07f505a0807fc0fe600b981898277a00eb07d903f781fc40f9e106306cf81f240f9a131d0658844ac0fca135b025f801d2016f07cf08318367c0f9207cb05428371401ce00310070401960fd2003d03f580004219207ed00e280054000e006d003b8019c00d2006f005b802e421520064805bc00f40fd6001500038005c0002006b0036801dc00ce07cb03f081f540f9e09d90034801bc20c60d9f03e4802dc150a0dc50073803dc073a0dcb029c81fc407460e1f058e803a201ef0dc503e581f240f9e106306cf82a1411da00010035801b400ee07e103ea8276400d2037f045d81f74017a07f1029c8009c1e2a09210074c1f34103e101e805bc43240fda01c5000b81f2c0fc207d503e78276420c60d9f03e481ffc114e036b089880e941c0200ff03c082a94022d006583f4800f40fd60001086481fb4038a00150003801ac00da0077003381f2c0fc207d503e78276400d2006f005b802e40fba00e901b5801941cce03a48074c0714002e07cb03f081f540f9e09d908318367c0f920a8506e28039c01c20f15005883cd201c310630070402e6002e07cb03f081f540f9e09d908318367c0f9200b905428371401ce037f06e5803861f4e0f6b03f28033c0f9900b983e581f840faa07cf04ec80dac00ca038501d2402de0f9607e103ea81f3c13b20001086481fc40a7a03a3075b81f72007b00150000801dc0f9607e103ea81f3c13b2008703ed8302c007900878000802d4018a07dd096981fc2007b0001003b800540f9607e103ea81f3c13b20b03086481fb4038a0007000b801a400de106306cf81f24136e036b01b981fc4150a0dc501d18039c0fba0f6b099081f32002b00070000843240fda006b0036801dc00ce07cb03f081f540f9e09d90034801bc20c60d9f03e48073c019600bb0061800f4008a004303c381fc40fba07db0476800540fd2008703f5814a4070603a701b582a141b8a132109be81f32010f0787086481fb4039e001703e581f840faa07cf04ec8418c1b3e07c909658046c00ca0a8506e283e9c26fa0f9d006781f9200cb07cf08318367c0f9207ff045380dac22620e01070d400560fb607cf08318367c0f9207cb03f081f5406e20e95090f80e0c06fe07eb045482a0c16f60e1a8003c005c000210c903f6801b40f9607e103ea81f3c13b2006f03f38001c0fd601bb00fe80194002a008b03c38021c011f023f04d74022e0a62000103e781f2c0fc207d505c684b04000900878000843240fda00c300228407400770bb703f94005600ca07e7000381fac01ee00010864800540fd9) (ReplayFast.packedGroup 3 0xcf053907008019a010b0921048d80212001b000d03ec4019e0f9607c903e78418c1b3e0a83040d8045c027607d503f0822a411de07e9001e81fbc00ea00670844816ec0b8a0645032580d740fca0e6d00f18226c25d20afc8033c1f2c0f9207cf08318367c150607d503f0822a40fb2000d03e6801161182135c801ec1f540f9e07cb03f0822a411de07c908318367c150605cb004e40056000e00170000843240fda006b0036801dc00ce07cb03f081f540f9e09d90034801bc20c60d9f03e4800540fd201c5001e81f74017a00bb005a81fc4136e0045045482a0c06d60b5d05ac8205c1c0203a5029c81fcc224e))
def a21 : List (Nat × Nat) := [(3,0x6002a4140099024810007200e), (6,0x1800ae020004401e007), (10,0x6002d41520a004c8124080039), (29,0x2c00fc07003000c205e02c0140080020), (30,0x3e41e20c005c02dc1600a9044021808000f), (34,0x1840b0057028814009e049024411408804280bc020007), (50,0x6a83001400990440100072037), (51,0xf906c83501800b805b82c01520a004f026412808804302140d006102c01540a004902000c001e008), (58,0x78032018007d03401840b00490220100060008), (66,0x1800b1054810001e007), (67,0xd7060028013208802000e406a018), (69,0xf906a83001400990440100072018), (71,0x16106401a00c2057028013c092008), (91,0x33c1900c0054822010806802c01540a004902000d4048008), (92,0x16007001fc0fa06102f01540a0049), (112,0x6783201800a9044021c0d005802801240880400120050010005), (114,0x15501520a00488230114088027804001e00a)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xfa7007381f94021a0f6b067f80a0c0f9a085f019d83b0c0041003181e080dfc0f9e106306cf81f2410021131045380004219207ed000384614002e006b0036801dc0f9607e103ea8276400d2006f0018801240a7601c500dd80e7c0fd207eb046a80dc406ea062b03ed802d4171e040304708249c0772048b046980cec264207f5027382c6c16ea07e7028e8115408a6093d049a8010c02220a9701418217c23ce0d0303f74010e0fd207e103ea8038c01da016103f281434090a09610633400c606fe07cf08318367c0f920801089880004219207ed000384614002e006b0036801dc0f9607e103ea8276400de00b1005e800c40f9a0f9d071f84d5c023607e9058d8043c0a62078501cf400c6000207cb03f081f540f9e09d9003b80dfc016200bd01e08418c1b3e07c90400844c4114e10c903f68001c230a00170035801b400d2006f01d480eb4067600430298814a40fd207eb007384b2c047e0067047681f6c006200b7067f81f9c23ce09cd09b983edc0fde01a900f480ccc0636102508114019e0a6207e903f681f2c0fc207d503e78276420ea0bb103f7801d40b7605c503228192c06ba01128021c001c075a03a9000081f2c0fc207d503e78276400ee037f0058802f40782106306cf81f241002113104538005c219207ed0035801b400d2006f01cf8032c017600c300218019c0fb60fa703f4823b413f20b85062e839540fca00e702dd817141a1e08d304a48231400ea047904b081fcc184a0484805ec1e1c0a72039e8058c0f04000210c903f68001c230a006b0036801dc0f9607e103ea81f3c13b20069003780e5c11aa003501b880dd40fb600b500628019c0e960e09001382c6c0fce090f047e81164002600ad83a980d7a002707cf03e581f34077200130467802761c4e07d88033c0f040f9e106306cf81f2410021131086481fb4230a001703e581f840faa09d907d381f9400ce0f6b09ab848a41636009d07ce80ee4023608e1008782e3c1cc9009d83e581f840faa07cf04ec82c6c0fca03c1086481fb4230a001701a880ea406b2075108f58043c0fe60283011f82edc013607e7074981fac1c8607f50697809a2013701fd01018122c0fe90067800b81fb40f9607e103ea81f3c13b2106303e68033c06760ec303f382c6c0fde00fb00e88043c0fea028306c382f140fe50035846a81f3c20c60d9f03e482004226208a7000b81f2c0fc207d504ec81fa41ec200e7001a823b413f2002703f7801d41ca6010d007083dac1f4e07f3042f80a0c0fce07cd03f2824c40c1e0d0301d4825a4002b0b4303fa4001e002e0001086481fb400d6006d003b81f2c0fc207d503e78276400d2006f08318367c0f920007000a81f6c018600b500628021c0fba07f103f58022c037607e9003382004114e037f0602844c4074a00b707f083ddc0fce07cd046c8039200cf07e903ed8005c219207ed03e581f840faa07cf04ec8418c1b3e07c9045482a0c010a003d03f78463c06de0fcf01bd8019c25cd) (ReplayFast.packedGroup 3 0x1185000b80084009207cd07ce84d5c02360b1b00878494408a207e68024c0e5c078207cb03f081f540f9e09d903ed82e14219207ed03f88073406fe1185000b80ea4075a033b002682c6c12a2004903f4835f4203a07eb06fa81fcc020203230087808fc17de0e43011381f940fea05570260836ac00d71289061d40126078207cb03f081f540f9e09d903ed82e1406760b1b04a8823b418ba08d303f681fc4039a106306cf81f2410021131000b8039c021a023f009d84a0c0fe60931080e836d418da091901f780fc40a7a0617056c814440a1e132104a481f9c12ba0b9f02a2807a4242607e48010c43240fda01cd03e78418c1b3e07c90400844c4002e07cb03f081f5413b2039f05bb80dcc0fd2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x690037800c40fe203a300628032c0fb60b85001081d2c08ba0b1a8010c0f040f9607e103ea81f3c13b207db05c2843240fda07f100e680dfc20c60d9f03e4820042262) (ReplayFast.packedGroup 0 0x10c1f3c13b2))))
def a22 : List (Nat × Nat) := [(3,0x3001520a004c8124080039), (9,0x1c00c005b82c01540a6050827012008e027810004000f), (10,0xfd07c83d01d80c005e027813809204501f80f8040), (16,0x3081800b805b82c01520a6051028413208a043812408003901800a401e008), (26,0x1f20d406002c01520a6050826412a08703401840b004902000c0048008), (33,0xf907303701b00d206503001220540248114080005), (51,0x1f20e006c83201800b805802a414c0a404f0264122084034016009204402000c0040008), (53,0x3c81cc0dc06a834019e0cd061028811804c), (77,0xd506002e015209e04e026410e06102f813c080036), (78,0x6d030016e0b00550298138092047022808002e), (86,0x1a00c905802a412208e0460220092029), (94,0x1f20c905c02a413209604a0220092029)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s23 := by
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
  exact h23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2516 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2516 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2516 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2516 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2516 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 21, outRef (320+i.val) < 2516 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 341) : outRef (i) < 2516 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_3 : i < 192
  · by_cases hp0_1 : i < 64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · by_cases hp1_2 : i < 128
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
  · by_cases hp3_4 : i < 256
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
    · by_cases hp4_5 : i < 320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 341 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 341 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 341 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 341 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 341 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 341 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 341 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 341 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 341 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 341 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 341 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 341 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 341 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 341 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 341 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 341 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 341 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 341 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 341 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 341 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 341 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 341 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 341 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 341 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 341 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 341 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 341 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 341 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 341 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 341 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 341 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 341 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 341 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 341 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 341 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 341 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 341 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 341 → wantedMask (newAt (2368+i.val)) = get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 341 → wantedMask (newAt (2432+i.val)) = get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 20, newAt (2496+i.val) < 341 → wantedMask (newAt (2496+i.val)) = get4 s23 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2516) : newAt (i) < 341 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_20 : i < 1280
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
      · by_cases hp15_17 : i < 1088
        · by_cases hp15_16 : i < 1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases hp17_18 : i < 1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · by_cases hp18_19 : i < 1216
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := newPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases hp20_30 : i < 1920
    · by_cases hp20_25 : i < 1600
      · by_cases hp20_22 : i < 1408
        · by_cases hp20_21 : i < 1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases hp22_23 : i < 1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · by_cases hp23_24 : i < 1536
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases hp25_27 : i < 1728
        · by_cases hp25_26 : i < 1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases hp27_28 : i < 1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases hp28_29 : i < 1856
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := newPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases hp30_35 : i < 2240
      · by_cases hp30_32 : i < 2048
        · by_cases hp30_31 : i < 1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases hp32_33 : i < 2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hp33_34 : i < 2176
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases hp35_37 : i < 2368
        · by_cases hp35_36 : i < 2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases hp37_38 : i < 2432
          · have h := newPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases hp38_39 : i < 2496
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f h i hi
  by_cases he : i < 7529
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7529 < 341 := by omega
    have rr := routeEq (i-7529) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 7529+(i-7529) by omega]
    change Replay.Sat f (wantedMask (i-7529))
    rw [ne]
    exact good _
