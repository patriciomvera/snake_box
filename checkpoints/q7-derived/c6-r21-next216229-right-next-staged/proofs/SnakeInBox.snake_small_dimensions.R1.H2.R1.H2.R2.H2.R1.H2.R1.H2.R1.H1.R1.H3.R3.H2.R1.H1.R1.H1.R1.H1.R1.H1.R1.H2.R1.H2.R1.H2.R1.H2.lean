import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x44bcd31982074832807691d425901c3c711447111a446439a339839c0eec3ab0e74d2b106841906e0c960708d1c34880e934a81393458d1504e0d10343c137343848d30a8ad82c200e1226413304c886504c258c013c0501f540b302c07b102b40d310d44150494123048811f0014030 else 0xad42b7617585a6165855614984d613184b053814d5bcc14b5bca624016405a017168f030568e98f2631985e60a2cfd09e2d64b4e309cc175348b0d2c4501a5330b14408101f2c3132b4c9cb0f40190194c5ce6d4f9ce6939a0e3838dce544c48e5333c481e4cb4d4344c888934ccd32) else (if page < 3 then 0x2c71b2d66259906ca59042b898e96f2d8ff6a7d8fb23e1b746a4db246a29a896c856c420c883a68ca68e9972635597078e1e207e71fe1a961fdd69c1f9169b5a607f2689da23688851014518c8996e63465ec3ca0f303d50f3845a616d6e55bc265a98ce60c0d083230cc968c0daa5c4 else 0x4d613636d1934d734d3576ce9e3c4d85b45734935d6d01df04a9dabb4a0d29978552a36ae1cc24a85ab577b4f8b41499ad414504e41ad9a5413d9a75cf4d953be4efb9ab66a89a5e690997a63798766102f799d82fecbf22f98c3b31019ee30dcc4530e598b6628b1f6664b19665db2e)) else (if page < 6 then (if page < 5 then 0x528d4f953954ec7031e4053cdc11753a6d59b1e6b09aae69a9a4e66198ea6135159466518d45f6f61e196f59d2a7b014226eadd1a6e91ebf5101baa7465df49b1a6af9aaa6929982639987e6124ea5b5d4f213c14ead3b94ecdb7a6dfdcf76dddcf96df6597790de3e4b2934f6d1d34e else 0x87ae186860217f871a1c3870a17c85e884523388cd87148c8810a04187061c08102187202480c202e1842019fe97fa055c157c567846e0ff0f943e60fa0482848603c80ea03911fc47e847211811e603780da0355761e9857bdc8957d9c937a566d79b5a6c89a5266298ed49b6fd14a9) else (if page < 7 then 0x8ae234f865a191865510e46491914642342463e33e463633b8cea31d8450fc13f7cfc53f34fc7421612d420612884ae0613764ddb3784f223410d01340cd728138d718134d70812a0498b04c4e31361443144c5087b0c4c84f613c850a141879a1e584ee1fc87a89412508944255894b else 0x88ed54b55a1557554154e581624658215fe89256048e0224552cd4b652d5505542222b540a3198c6e36f542e22d541231c88a15078dc622a8e5e31a4f4a1f587ee1f487e21f28d421f787ea1f387e61f68d352e34bd52ec4b952eb4ba61d0874e1d24dd22d38b3e1734779200477d1e6))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x655d96265759bc671a13284c641684d612f83ed8aa62d58ae649992c64a984061058856211883620a44790a57825e0d7865e3578a8f723d88f5e40e902e3d28f463d090316cd5c49717814a40d5c5a05190264088f916675ac5ffd5ad9ffc5abd6b57fed6b47fea3da5acdff98f563d4 else 0x6e51b626e21b846e322008819b8b87fe42f6e1620387f642c90ae20587fa42e880642a86f5b0e6c05b076d321db87861da877a1d890661dd85e1a6e69f9a7069c9a7986861a0867a1a48fa9a19687249f691e49c926da098561a05683615185424288552153853a423855e14f909596a) else (if page < 11 then 0x8c8a47e9475d678c9248094f1d0b9495d028bb5d018bb1d058bca4358baa4328bba43194464348bc24339469cc672ca23e71c9c5a7181c5d726e255895a2546fe1bfb6fe623191ee4cc708e4cd91e247a932dbb96ef5bba6ef1be69175be89181beb92d245c917e4b3916e4e1917a4b2 else 0x936a38a949e387936e528957de307911e4879323768de9e47792e3758dde4cf794637b934e5208de64d19545e0377fde008d5e35a789635b92da360946235878a635d92e254f77a5dbd76c9dba76d5db48cca331924248c9491d4474fdd3e75823218c8e325757dd638c81d698c9a482)) else (if page < 14 then (if page < 13 then 0x9ba66ea9bce6f49bd9f8e7e363b97e5df9e8ef65058efa5068f0254b8efe5078f0654c8f0a54d9589f777dc9f6f7db9f6d7db23ae7e163b293fa3b18ed25028ede50395263a07ccdf317cd5f3a7cedeb17b2deca7b35ed18e7637c7a49e8d7a1de8a7a25ea07a91ea37aaa3887aa2386 else 0x9515d489485ce39411c7593f1c0393a9bc59355b6b9319b2092ada889265a20920d9ea91c997091518c591058495e964065b523cf59ba3b855b63ac52fe37d4f623694c0234c483a338445a3113fae2da380e2c0342e240302897386fc84d85e479916221170fae0669b666db9b7e6e7) else (if page < 15 then 0x14a45271494521161050d142c4fb13e84f113a858313744d6160448979682d375f42d20b442ce0b3179a0b282c80b0896b0af857b0aede967549c8a6af98ee5bb55f057854e14aad257461d17b45891463a68e8c38b08c721ddf9295f9f7a95c656f7ae65617a5255e78e25547821dca else (if page < 16 then 0x367cd9e364cd903628d853601e6d3239d8c3231c6a3221a823218c845e70c83592955f3204c7a2458912244490d2428906240490023fc97023d88f523a88e823888dd25bc8d6796c732761873170fc730698872d1cac72a5e6c729592553a1c9c72085a096d1c6853f14ec53714c452f else 0x624988d622d8875d257455d1173c5ce17325cb571f7a3d641770163c58d5a8358c56245e7d61f54c552c54a9527548151d545d512544556954392d74b552d04b152c34b092c14afd1c146ed1b646c51ae46a11a1467d19d4668f9b3e64f893e18f7c3dd8db536c8db036a0da73698da0))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x3d90f533d40cde33500b633240b53314c7b31e4b07104c7b51ec1bae5110b222c78b122b703770d8809f0b2c2b90450111043010702c80af025408c324c151031a7539d4674e7965d7775c5c3070b1c2a6ba5ae76b75ad76979a5c6959a536935948651994564f193664cd8996259895 else 0x7fd1fee7fb1fe17e9e04880fdff17f99fbe46111836911df277bd9177301d133d80f6261ddd163554d697331cc95a9dcbc77ddd1c7355cc37335cbe61b1a3a5888adf490547550c4f5b44e0f5850d51363884ff23815d31521d0f60da4cdd0d94cd643c43674388cce3d8c3663d70ccb) else (if page < 20 then 0x8d5a3a28d563968d523948d1e3078d1a14d85322df852a314852e0f884463a6842a2be841e2ba8cd61098cb62b58c3a1088ad23058c223048c09ff57fcdff28a8e2a28a86123848a1cc872e11f889a22484821c9830239985b623488b216c8595fe48409fe0813e047811603d80ee038 else 0x833093924f1fb504a5f67002e1484cbd21c833a2fc63c00127a45d977658d300a0572e4bb87103184b2907252208d2234b92aa34a92a634992a2550953a464950651494ee5398c2e453914a2d58b6241f907a3f38fca2bc8a422ab94fa51f944e50f91424e4913e4a6938a44e92964e0)) else (if page < 23 then (if page < 22 then 0x415e00e54f0758018856115a923c554884679ed0a207401d16a3601655910f979fa0d86ebcc5f514028b715c83000291fa79b08483eb189d01819712f6a0094719ec581a5ac3156456d4745fae771c2888a7a2736dc8cda3e5a26d33ae26c7a0a2923f28fb415b198e15511ee819c339 else 0x4e1cb2b15a57937ec85687709dc479e1fb6371e748763dc5c24d1e5e76f965b36e9da747a146447a5a5b62c9d9b0c2da0272bd4555951deb5575097379d79224f895e799a1e97f3c57f56d1350712a0d4254a0e0764dd9e25a2015370856b7689798374df412550d8e0d1e0642df58c7) else (if page < 24 then 0x583560c583d61758556196e61b999d4274f9d2e7429d067409cfe73e9cf673c9cee7399cde7369cd672c9ca27159c2a6fe0d45f9115c98b84d4d44b0ed82836a71e0f24c1fc2596476c635431c5655d3023bc7243739d870f0200a2541d9d37597655d9c03e2d440614c1d5473f2cdbd else 0x319cc663194c643174c5b09f429c0a642980a5428d009401d0068019005c0160c14cf933f4cb932c8cb660e03180c3430f0e102f30be00fa68798464dedbc23418cbd748caf22bc0c7731d88d32b50ad32b4897212204871c5c71601080de0ae1dc972a1cc572a9cc872d942950a120c))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x1d699d6386443700e9d7a5c9054815d404c152a0ab036e280404d0a0251d3a60e59d371481dc35df004a00e40d75df97774cd404d7fd84bf801093f6ba989b4e059ae4271998697d2e04e401d573a5f3c327dd55148989a5cf80c94e440c70f1df5b474000231fc0130a7cc7031b0c69 else 0x14ce28112c900b252a03e5d4054c4c1575653098f409e1fbf89dd8cb8a650283dc10049ce1d7c13484d3150d7603e6089a3e10962258d023209c27524ce1e863c9a8e4899fc50000ca61dc4dd200f4e641d6d3cb3f1a28b6c0827e463112703687436d240cb24e1d7924a481c9351303) else (if page < 28 then 0x2ee05192581510142853882844e01560d9d12a5757010c9664841fff75edf4a23d0c0b72b5d6b12b04ce12a1770122c4e912b448a12f84d113cd0121dace636709011132d336438d3378a5448c50744b41320dab8a30dd413004b614784a132a451b3161d835c8df4f426c0448a5c534 else 0x2fe50ea44a177f5c88b7776cd4c82e294c42f0d93e2da827b8a68bb143a5af112712da12644972e717365ca4bf82cb0ba12ff0bce6ed45094ca9c357f255332de0fce6b4c0861259aff76bd9497669a7469cc55b13d80c882c138b598403c2dc9309347856f5d060bd5d6d7692f358cc)) else (if page < 31 then (if page < 30 then 0x7f7572831cdd84530cb422d0cbab12c04a25c84b697f293242539d8b2e5e020127c5301454b460114b492fc172a4c99d0e24390e42ea4bcb146895a36b14c712780d8127531a2ef0b832f05db648088d54f813e647960007f204905da905a24b44f214ac4db5d7449a141dc360f45fdb else 0x7f7dfde2e600464b8838d2dc092612e9e6224404d50340fec82d43c85ded75f128c0d9147d4c62ff449325b177a38258b32cf40474f8848f10e95340e44e6c6b7ce6775d4b910e4cf6a2e3438c2e30b922e3827a2e784922f588fd5d30389249403b15d092413344d415351c9126c1d4) else (if page < 32 then 0x23900e00c992cf650d3a85181fcb1295d9802e475d543c27912bc498129a00709dc49501444a00ec0fa13c644840c944854ca5bb80d607354e744d97ea192536d8ba72e3c0df0e493c632ac92b0c04b9f13240dc5dc404b54d44bd12ddfd012cc4ff13f44f52ce84ae12445820121b12 else (if page < 33 then 0x23c04b809cccac0044b7113f145d76fddfc4e0c536133c5160b81924136976f2ed405b2e54b9b12d4b8213f8e180c00b882e04ba22e1d1c22e74b2d0c080e50a1004165d13c412c490212ac8fb67047617684fa048f9673003c81d70bcc2882fccaa5d604a409fc95824dc09909f0b30 else 0x9fd004912e496112ec4ca14c96571219ca932a08fc00240ce23b44aa23b8b9412504bc366dd76201606324c80cd1419304))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x6b984d033284ff11ee2ae13bdbe242d0f7765dc4751fd91b933800ed3ce02d563fdda583d04a365d4b6014a047f224ddc165148e576a573f0c51bdd0e348e00c5a0d41311711237c92384d490d1368462778589200fe0fb09d82db7a618f15c2d76d13948b611e04674f9c46a11a046b else 0x69d1187120447971a4f403de6842a10a2b53e6284222be8422384483844d3a04a983683590f97922917b7a0975296e9bc3a108b235cb81b5a10975338957697759174592c00076fdf5e4fc0ad41c5dbcd1c451844f953f14fa846c22b4e24351847633944895dc0b4112020ec5c91150) else (if page < 3 then 0x276842a10a84230328423d4e8426242842a108c78a10a842a10a842332e8422db12787a9e8428b2e842a108484a10a842a1084665984c0b4a528426a4284263cc8914b2439ba1092bf77a6842a109d76a108c2780d284277908fb689dd7512d6842a1088b0a109632a1084b765d028f else 0x69acc775d397226f3047ea10a842a10a8429e7565f812e0f2a10a842a10a842a10950da108f2da109d9a3d55ef62e199c1a1097500e09aed37503ac8d153a75cd5a73a10a842a10a842a10a8426654335a10a842a10a84269a8d8e5cf8f905d920f9a10a842a109727a10a842a109712)) else (if page < 6 then (if page < 5 then 0x2455dc09e65311a10a34662462e7a10a842a109e39a109ff8a10a842a10a842a109ac3a10a842133940742b557ea10a8421c5940154606ff1c11b05483e2e4a109e864c3598a801888f6a44b5e33aa84249e5196322852ca10a8423d0e84280168424ea976aa10a84245546fea10a842 else 0xa10a842a10a842652a842a10a842a10a842a10a842a10a842a10a842a10a842a10a0eda10a842a10a842a10a842a10a842a10a842a10a8428afa842a108b5f36fd06c6524baaa10a842377a842a10a842a10825ba10a2bda10a842a10a8420a4684288d2842a10a8424b0975174a2842) else (if page < 7 then 0xa10a842a10a842a1084aaa10a842a1092c1a108f54a10a842a10a8427b9a842356a842a109384a10a842a10a842a10a842695a842a108bafa10a842a10a842a10a842a10a842a10a8424d8e842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842 else 0xa10a842a10a842a10a8423596842a108474a108fa8a10a842a10a842a10a842a10a842a10a0f78d0e84252a2842a10a842a10a842a10a842a10a842a10a842a10970ca108f93a10a842a10a842a10a842a10a8422dee842a10a842a10a842a10a8422cbd364628a842a10a842a10a842))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x12b91b73d5a842546a8423e5a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a8421275dbda1084a1a10a842a10a842a10a842a10a842a10a842a10a842736e842a10a8427372842a10a842a10a842a10a842a10a842a10a842 else 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842699e842a10a84213fa842a10a842a10a8426f4e842a10a842a10a842a10a842a10a842a10a842a10a8422d92842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a108901) else (if page < 11 then 0xa10a8422ad2842a10a842a10a842a10a842a10a842a10a842a10a84288a6842a10a842a10a842a10a842a10a842a10a842a10951ca10a842a10a842a10a8421d5e842a109dbea10a842a10a842a108dbea10a842a10a842a10a842a10a842a10a842768e842a10a1b7a108dc0a10936e else 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a8425934499a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842)) else (if page < 14 then (if page < 13 then 0xa10a842a10977ba10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a8427642842a10a842a10a842a10a842a10a842a10a842a10a842a10a84269b1c57a10a842a10a842a10a842a10a059a10a842a10a84269f2842a10a842a10a842a10a842a10a842a10a842a10a842 else 0xa10a842a10a842a1084aca10a842a10a842a10a842a10a842a10a842a10a842a10a842a108498a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a8424b7e842) else (if page < 15 then 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a1083a8a10a842a10a842a10a842a108a87a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842 else (if page < 16 then 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842 else 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0xa10a842a10a842a10a842a10a842a10a842a10a842065a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a109402a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842 else 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a228a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842) else (if page < 20 then 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a8423e12842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842 else 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a8425d0e842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a1090b6a10a842a10a842a10a842124a84213a6842a10a842a10a842)) else (if page < 23 then (if page < 22 then 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a1084ada10939fa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842 else 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a109060a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842) else (if page < 24 then 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842 else 0xa10a842a1087f5a10a842a10a842a10a842a10a842a10a842a10a842a10a842a108cb4a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842))) else (if page < 29 then (if page < 27 then (if page < 26 then 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a1088dea10a842 else 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a8422ca28427dc6842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842) else (if page < 28 then 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a8427bae842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a8422c9a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a109dc2a10a842a10a842 else 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842)) else (if page < 31 then (if page < 30 then 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a109f86a10a842a10a842 else 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842) else (if page < 32 then 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842 else (if page < 33 then 0xa10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a84250aa842a10a842a10a842a10a842a10a842 else 0x2842a109530a10a842a10a842a10a84254ba842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842a10a842))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x3b80fc06e033fc06e033013cd42533405a00f007003501900900293405a01d007803801a80c80493405a01d007803801a80c80293405a01d007803801a809002933084cc816407201d00d00660220094c816407201d00d80660220095980dc06a033e603701a80cfb01b80d40672e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d2e05701b807c02f015009801dbc07e02f013fe02f013803ef015809c01f2805400e006002901300900112805401a007003001480980492805401a0070030014809001152069014809ea414e029013c9814c06601b00b804e0220035380dc05e027ce029013801e9c06e029013e701b80a404fb80a404e007a701780a404f9c05e029013de029013801f701780a404f20050010004201e00e00600214206102080870810404201dc2041010807e2c09601b0078030017009001a5c0ae03700bcb80dc02e007ae03700b801eb80dc03e0179700f805c00f15084c5012803400e006002a01200245012805400e006002a0120024a815406a0159502a805400b5406a015002d501a807402b5403a015002c3811c04e00f004001e00a00347813c05e00f9e02f00f803e3c09e00f003c780bc01e0079e02f007801e7807c01e007840220090018008002400c00484022009002800c0040012004,0x101a0fec0fbf0fa90f450ee10e7d0e190e030d9f0d3b0d0c0cde0cb10c4d0be90b850b210abd0a590a2b09fe09d1096d090908a50876084707e307b407860757072906fc06cd069f0672064505e105b20584055604f204c3049404660438040903f3038f032b02fc02cd029f0271024301df01b001820153012400f600c800640000) else (0x2940ca035016809804b021002a940ca035016809c04b021002b2c0d604f025e5816c09e04bd605b027812f2c0d604d025e5816c09a04bcb0278134097ac09e04d025db02781340979c0ae047003e3813c08e007c702b813c08f5c09e047003e702b813c08f45099d10188054026012008a042002510188064026012008a04200251018806402a012008a04200262815409a045aa04d02280172815409a045a084de82135a084be82129a0020008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0060020a0030010004101e00e0060020c102080fc0430407e031010e082fc08203ffe03f017807efc07e03700fff01f80ec05f7e07f02080fff810407e01fbf02080fc05ffc08203f017c101f80bc03f7e04101f80dff810407e0378203f01b807e080fc06e02f8203f01d80be080fc076037b903c80e40537207902080e6e4082039014f902080e4053e4072035014c101c80d4053e4072037014f902080e406f04072037014cd816c07601f00e006e0320134d816c07601f00e006e02600b5b81dc07e037ee03f01b809edc0ee037019f701b80cc02f6e037019809fb80dc066027,0xd6e0d0a0ca60c770c480c1a0beb0bbc0b8d0b5f0b310b030ad40aa50a770a490a3309cf096b090708d808aa087c08660850083a082407c0075c06f8069406650637060805da05ab057d054e052004f104c3049504660438040a03dc03ae03800351032202f302c502970269023b020d01df017b011700e800ba008b005d002e0000)) else (if page < 3 then (0xc205f02b807ff81840be057c205f02b813f0817c0b604fc205f02d815f740fa05d026fd02e813403bf40ba055026ee81f40c205dfa06102e8137e81840ba055fa05d02d8136b00d803c01640ac0540240063640f206102cf903081640abe40c205902bf902c815c0ab840b205702ae102f81640af5606b01d80bc05802b814808d5606b01780b0057029011802d5606b01d80bc05802b811802ddc0be057029d5429b550a0d5426b5406a01d00b805802a81480895406a01d00b805802a81480295406a01d00b805802a8110029aa0550228057540b205500aea81d40b2055ea05902a8057540b2055022d902a811402bd40b2055022f502a814c08b640aa05300af502c81540a7cc0ae055029db02b81540a75006801c00a204e02601200215006801c00c00510270120021840a204f026d3c2834f09ae102f814409f4e06701780a004f025011801d4e06701b80a004f025011801d4e06701b80bc050027811801d4e06701b80bc04f025011801d7c09e04b007ef02f813c0977c09e04b023ef028813c08f4d0a0d3426b4d094d3019806c02e014009a04a00653019806c02e013409404400653019806c02e014009a04400666814409a0459a04b022803696115,0xe100de20db40d860d580d2a0cfb0ccd0c9f0c700c420c140be60b820b530b250af70ac90a9b0a6d0a0909a50941091308fd08e708d1086d080907a507760747071806ea06bb068d065f0631060305d505a70579051504b10483046d0457042903c5036102fd0299026b023d020f01e101cb01b5019f013b00d70073004400160000) else (0xfe07703380dfdc0f207701bfb81e40ee057f207702b80dfdc0f2077033f903b819c06fe40ee06702bfb81fc0f2077fe07903b80dff81e40ee057fe07903b819fc81dc0e6037f2077039815ff81e40ee073f503e81d406bea07d03a8157e81d40aa035fa07503280d7d40fa07903afd03c81d406bf40f207502afd03c81d40cbf40ea07301afd03a81cc0abf40f2075039db81dc07e03801bc0d40660177781bc09e02fef03f81bc09ffc0de04f017ef033813c05ffc0de067017ff037819c09fbc0d604f017ff03781ac09f6807401e00e006903301900916807401c00d20660320120051e40d2065014f9034819c053610abd842ab610a7d8429b610a0d8426b61097d842536004001840bc05c02c01400416007002000c205e02e01600a16007002000c205e02e01600416007002000c205e02e01400416007002000c205c02c0140041c20610288087840c2059010f081840b2051c20590288087840c205f010e102f8144043be05f02b813ff817c0ae04ffe06102f807f7c0c205f027e102f813c03ffc0c205f027ef81840be057,0xc800c520c230bf40bc60b970b690b3b0b0c0ade0ab00a820a540a2609f809c9099a096c093e090f08e108b308850857082907fb079707680739070b06dd06af06810653062505c1055d052f050104eb04d504bf04a90493047d0467045103ed0389032502c1025d022e01ff01d001a201730145011600e800ba008b005d002f0000))) else (if page < 6 then (if page < 5 then (0xbf03f810007f03b01b80bc03eff03f81ec07ffc0f605f01fff03d81bc07ffc0f606f02fff81fc0f6077fe07b03b80fff81ec0ee05ffe07b03b81befa179be8586fa157be8556fa14fbe8536fa141be84d6fa129be02000fa07a03a01b00b803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfd03e81d40bbfa07d03d81d7e81ec0ea05dfa07b03a81b7f41f607d03dde81f407e03d81c80d405a01d7d81f40f605bfb03e81ec0d7f40f606b02dfd81fc0fa07bfe07d03d80eff81f40f605bfe07d03d81aff81f40f6073bc8586f2157bc8556f214dbc8506f2135bc84bef2129bc02000f207603a01a00b0038bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f903c81a40b3f207903a8167e40f2075034f903a81a40b3f207903b81a7c81dc0ea059bb8427fc1ee07f03bfc83dc0f2077bb03d80fc07703901980ac036f703b815c06fee07f03b815ff81dc0ae037,0xcd40c700c410c130be50bb70b880b5a0b2c0afe0ae80ad20abc0aa60a900a7a0a640a4e0a3809d40970090c08a80879084a081c07ee07bf075b072c06fd06cf06a006720644061605e805d205bc05a60590057a0564054e053804d40470040c03a8034402e0027c024d021e01ef01c101920164014e011f00f0008c005d002e0000) else (0x6c82e4142099d905c826412bb20a104c8256e414209904aec82e4132097d9050826412f720a104c825f6413209704ad0826412e095d605b027812e092043005b5c13209700bdb826412e017d705b826412f32097043805f5c132097043db826412e087d704f826412f6e09f04c825e7c132097043ec8354132095d504a821402baa09904a8056d413209500aea82d41320959904a821402baa09904a8216d4132095042d8028012208e0460220021a00b004882381180880086802c01400910460220021a20a1048823f4412208f046d7027812008f045021801d9c09e048023c1140860076702b813c08f045021801d9e09f047803f3c15e09f047e782bc11e087cf04f823c10f5e09f047821f3c12208f007d7824411e00fcf057824411f5e09f048823e4411e087007e7824411e087af048823c10f3e091047821e040fa061020c0410207d03cc081f40f20418103e81e40c30207f03e8106040fe07d030c081fc0fa079bf85f6fe179bf8586fe14dbf8506fe135bf02000fe07a03b01b80bc03ebf03f810007f03d01d80dc05ebf03f810007f03d01d80bc03e,0xcdb0cac0c7d0c4e0c1f0bf00bc10b920b630b340ade0aaf0a800a510a2209f309c4099509660937090808d908aa087b084c081d07ee07bf0769071306bd068e065f060905b3055d052e04ff04d004a104720443041403e503b603870358032902fa02cb029b026c023d020e01df01b0019a0184016e01580142012c00c800640000)) else (if page < 7 then (0x1ea0b905a8297d417a0b905afa82d4166095b5059829412b7a0b50598257c81740b60598288124032f305d82cc067e60b705980ceec16e0b3019f982ec16e0b3f305a82cc067e60bb05a82cedc16a0b3019f982dc16a0b3bb05b82d4167fe0ef05f82bfb817c0b005782a814c08ebe05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bbbc15e08f017f782fc15e08faf053823c05fde0af053823fbc15e0ab047f402e01600a90530290111700b005482981480880147402c01520a60520220051d00b805802a41480880147482e4152029e605b02b81500a7051009b9816c0a8053828810c026e605b02b814e0a2043009adc14e087013f382dc14e087af053821c04fce0af053821ea414e087013db82a414e087af054829c10f6e0af054829f84142091010e08284122021e10608284123c20a104c808704142099010f08304142099a104c8244043c20a104c824704142099048f0828413e091c1050827c123c20a104f82670414209f04cd0827c132091f906c82e4133820b90508266e014009904b0250110018d8050026412c09404400636017009904b0250110018d805c02801320960440063601700a004c8250110018,0xea50e760e470e180de90dba0d640d350d060cd70ca80c790c4a0c1b0bec0bbd0b8e0b380ae20a8c0a3609e0098a095b092c08fd08ce089f084907f3079d0747071806c2066c061605e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702c80299026a023b020c01dd01ae0158010200ac00560000) else (0x10006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b00500102000c105f02e01600a00204001820bc05c02c01400408083041720418083041720a180830417e041c105f82840830106082fc143820bf05c8106020c105f82e70417e0b9050e002fc1740b6057027807dfc0c005f82e815c09e01f7f030017e0b6057027807dfe0bf05780fffc17e0b701fff82fc16e09fbf05b82bc07ffe0bf05b82bffc17e0bb057ff82fc1760b7ff06082fc07ffe0c105f827f0417e0af01fff830417e0afc105f82bc13f820bf05b80fffc1820bf05be082fc16e09fff06082fc177820bf05d82bfe01800b905b02d0150038f905c82a4133f20c105c8267041720a904cfc82e416a099b905a82a4133f20c105c82d7041720b504cfc82e416e099b905b82a4133820b905b8266e416e0b504ce082e416e0b5be05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbd81700b7059029812c036f605f02e016e0a604b00dbd817c0b7059029812c036f705b829c12fee0b7059825efc16e0b304bfb82e416e037f705c82dc14f720b7059829fd01780b805a82c8148094bc05c02d41640a404a00d3d01780b805a82c8148034f405e02d41640a404a00d3d01780b805a8290128034,0xefd0ea60e500df90da20d4b0cf40cc40c940c640c350c050bd60ba60b770b210acb0a750a460a1709e809b9098a095b092c08fd08ce089f08700841081207e307b407850756070006d106a206730644061505e605b705880559052a04fb04cc0476042003ca0374031e02c80299026a023b020c01dd01ae0158010200ac00560000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0xee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013b3c18e08f027f7833c18e04fef067831c11fbe0cf063823fbc1be0cf063f7833c19608fcf065831c11fd80dc06803341940c404676034019a0ca0620230099d80dc068033419408c0267603701a00cd06202300999a0c504681377419a0c5026e6832c18a04dea06d03301960c2045012ba81b40ce065830811404aeb067832c097b60cf065812fac19a0cb025ed833419604beb06d8334197e20e90688327601a00c90630310110048e8068032418c0c40440123a01b00c90630310110048e806c03401920c60440123a01b00d00648310110048e906c832418bd20d10648317641a20c9062f483641920c7e9068832418fd20c90638317641920c7062e8832418e0c5d906b832418fcc0d6067031c18408602364831c10e047d7064831c08fae0c9063821f9c1ae0c9063e7832418e047cf064831c10fce0cf064831f5c19e0c9063ee835419a0c5e406a033018a0c204201135418a085022f2833418a085d5066831408baa0cd06282172418a085022f2832418a045e5064831410baa0c90628117541920c5042f283541920c5cd064831408b9a0c906282179419a0c9062ea83341920c5,0xe300dda0d840d2e0cff0cd00ca10c720c430c140be50b8f0b390ae30a8d0a5e0a2f0a0009aa0954092508f608c708980869083a07e4078e073806e2068c065d062e05ff05d005a105720543051404e5048f04600431040203d303a403750346031702e8029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1f40de06e036c1a40ca02d7c03801b20d606a02600b1f20d904c81676419209902cfc8364192059f906c8324133f20e106c8267841b20c902cf08364192099f90708364193b20d504c8167e41b20d504cec8354192099f906c8354193c20d906a8327e41b20d704cec835c192099f906c835c193b20d706a8267641ae0d5064fb03781b00d7069031812dec0de06c035c1a409602b7b03601ae0d206302580adec0de06c035c18c09602b6b831c12e057f706b831c12fee0df06b825f7c1ae0c704bfb835c1a6097d7069831c12fee0d7069831f7c1ae0d304bfa03701b00d50690310129b80d806a834818809402a7a03701b00d506902500a9e80d806a834818809402a7a03701aa0d206202500a9e80dc06c035418809402a7a835418a095dd06a831412baa0d30628257741aa0d304aec83541a60c5da06b03501a60c2049014bc81b40d60698308124052f306d83541a7ae0d5069814fcc1ae0d5069ed835c1aa0d3f106882440a3e20e1068824744192091028f88344192051f10688324123c20d10648247c41c20d1064f8834419a091e10688334123a20cd0648247c41a20cd064f8834419e091d10678324123e20d10678327b81bc0d0067832818c04e,0xe090db30d5d0d2e0cff0cd00ca10c720c430c140be50bb60b870b580b290afa0acb0a9c0a6d0a3e0a0f09b90963090d08b708880859082a07fb07cc079d076e073f06e90693063d05e70591053b050c04dd04ae047f045003fa03a403750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4008500560000)) else (if page < 11 then (0xf1077839c15fe20ef073833ffc1e20ef073f883bc1d606ff107783ac15fe20ef075833ffc1e20ef075fd03b81d80eb06502a80d50107c83c41d3f20e906481a7e41d20c9054f883a4192069f10748324153f20f107481a7e41e20e9054fc83c41d20c9e90728324153f20e90728327c41d20e5054f883a41ca0c9f907883a41cbf20e90738327c41d20e7054f883a41ce0c9f907883a41cfec0ee074039c18c0a60337a03b01d00e506202900c90007083781b80d80680282000e106f03701b00d00307083781b80d806802800c10007083781b00d00500182000e106e03601a00a00307083741420618083841ba0a18083841be0a1e106f8374143c00df06d035819c09e02f7f03801be0da06702780bdfc0df06d035819c09e02f7f837c19e09fff06f836c19ffe0df06d835f841be0d702fff83841be0d7e106f835c19fc20df06d833f841be0db06bf003741b40d406602700b9f80e006e836819809c02e7e03741b40d406602700b9f80e006e835019809c02e6e835419a05dfd06e835419bc20dd0668177f41c20dd066f083741aa05dfd07083741abc20dd06a8337f41ba0db066fe83741b60d5dd06d835419bfa0e106e836f841ba0db066f083741b60d5,0xe100de10db20d830d540d250cf60cc70c710c410c120be30bb40b850b560b270af80ac90a9a0a6b0a3c0a0d09de09af0980095108fb08a5084e07f707a1074a06f306c406940664063505df05890533050404d504a604770448041903ea03bb0365030f02b902630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3e41ea0e906cc041f20f505cc041f20f5074fc83dc1d20b9f907b83a41b30107c83dc1d30107f83e41effc0f707903981ac0b603b7b835c16e077ff07b82dc0effe0f706b81dffc1ee0d705bff83dc1e60b7f907b82dc0eff20f706b81dfe41ee0d705bfc83dc1ce0b7f907b839c1affe0f907b81dffc1f20f705bff83e41ee0d7ff07c83dc1cff20f707982dfe41ee0f306bff83e41ee0f3fc07c03d41e40e405a01d3f01ea0f20720350168074fc07c03d41c80d405a01d3d41ca0d505afe83d41aa0b5f907a83540ebf20f507282d7e41ea0e506afe83e41ea0b5fd07c83d41cbea0f306a82d7e41ea0f303afc83d41e60b5f907a83cc1abfa0f907a83cfe81ec0f407983481640728003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c2020f106882c7c41de0d1058c041e20ef068f883bc1d20d18083c41de0e9fe07803bc1d40e606701bbf81e00ef073033815c06efe07783a81cc0ce05701bbfc1de0af037ff83bc19e0afff077839c15ffe0ef07582bfc41de0af037f883bc19e06ff1077833c15ffe0f107781bffc1e20ef057ff83c41de0cf,0xdc60d970d670d370d080cd90ca90c790c230bf40bc50b960b670b380b090ada0aab0a7c0a4d0a1e09ef09c0099109620933090408ae0858080207d307a407750746071706e806b9068a065b062c05fd05ce0578052104cb0474041d03c6039603670337030802d80282022c01d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 14 then (if page < 13 then (0x4001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706983401980cb065032018e0c44041fc0fc07c03801800808083f81f80f007003001010107883841830107c83041030107c83c41030107c83c41830107c83c41c30107e83c41830107e83c41c30107e83e41830107e83e41e30107f83c41830107f83c41c30107f83e41830107f83e41e30107f83f41830107f83f41e30107f83f41f30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f40f6077037817c07eff077837c17ffe0f707781fffc1ee0ef05fff83dc1de0df8083fc1be0bf8083fc1de0bf8083fc1ee0df8083fc1f60bf8083fc1f60df8083fc1f60ef8003f41f40f40760370179fa0f506e81f6020fd05e81f6020fd06e81f6020fd07a81f6020fd07d81f7f01f60f2075036817407afb075836c0f7fe0fb05d81effc1f60db03dff83ec1e607bff07d83cc1770007c83d81e80e806c02e2000f907b03d01d00d803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078f907482e40f3f20e906c81e6020f905c81e6020f907481e6020f907482e7e41ea0e903cfc83d41d20b9,0x1747154f1357115f0f670d6f0d180cc10c910c610c310c010bd10ba10b710b410b110ae10ab10a810a510a2109f109c1096a091308bc0865080e07b80789075a072b06fc06cc069c066c063c060c05dc05850556052604f604c604960440041103e203b30384035502fe02a7025001fa01a3014c011d00ee00be008e005e002f0000) else (0xf783bbde06ef483a3d2068f08383c2060ef837bbe05eee8373ba05cec8363b2058eb835bae056ea8353aa054e9834ba6052e88343a2050e7833b9e04ee683339a04ce5832b9604ae481238e0c6e3811b8a0c4e28113820c0e081037e0bedf80fb720b8dc80e36e0b6db80db6a0b4da80d3660b2d980cb5e0aed780bb520a8d480a34e0a6d3809b420a0d0808332018cb825b2e016ca82532a014c880431e08ec7803b120888003fc1fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c188,0xd080cf20cdc0cc60cb00c9a0c840c6e0c580c420c2c0c160c000bea0bd40bbe0ba80b920b7c0b660b500b3a0b240b0e0af80ae20acc0ab60aa00a8a0a740a5e0a480a320a1c0a0609f009da09c409ae09980982096c09560940092a091408fe08e808d208bc08a60890087a0864084e08380822080c07f607e005e803f001f80000)) else (if page < 15 then (0x6a02400a8010ce04801380219809002600432012004800861824002120043008600240080010b604800d80216809001a0042b812002e008540240050010a30480042400460109804800600212609000848004c021f008b03c7c01e0017e008b0387801c0017c0060005ea01500179804c005e4022c09190048005e0010001750028005cc022c03130018005c8022c02120010005ff83f41f207f03e81e7f41f20ef03e81e40dffa0f907081f40f2061fd07c83540fa07902afe835419a07d02a8137f419a0c703e813408ffa0f906081f40f2041fd07783040fa06f020fe835417e07d02a80fff41f20b503e81e406bfa0c105a81f4082035fd07c82cc0fa079019fc83bc16607903780cf4c19e0b3029813c067fa0c105981f4082033f506382a40ea047014fe830415207d02080a7bc1660a903780cc053fa0f904b81f40f2017c7054825c08e02900bc02080ff83fbfe07efe83f3f60fafd81ebf20f8fc81e3ee0f6fb81dbea0f4fa81d3e2070,0xb730b440b150ae60ab70a950a730a440a1509e609b7098809660944091508f308d108af088d086b08490827080507e307c1079f077d075b0739071706f506d3068a064105f805af0566051d04d4048b044203f903b00367031e02d5028c024301fa01b10168011f010800f200dc00c600b0009a0084006e00580042002c00160000) else (if page < 16 then (0x33015004c0146402a0090028a802180a3001500400145b02a006c028b405400d00515c0a801700a3e0146078f803c008fc0146070f0038008f80146060e0030008f50146054d402a008f30098023c8051812320090023a3021e0028c08180040011d400a0047fc09803f0063e013007800c7802600e0018e004c0180031ac09802b00635013005400c67026009c018cc04c01300319009802400630c1300189802180630013004000c5b026006c018b404c00d00315c0980170062a013002800c5182600313002300c7c024c0f1f0078009f8024c0e1e0070009f0024c0c1c0060009ea024c0a9a8054009e701380279804c009e4024c09190048009c9810f00126040c0020004ea0050013a3049cc024c03130018009ff02400fc010f804801e0021e00900380043801200600086b02400ac010,0x99e096f0940091e08ef08c0089108620840081e07fc07da07b80796077407520730070e06ec06d706b5069306710642061305e405b505860557052804f904ca04a804860457042803f903ca039b037903570335031302f102cf02ad028b026902470225020301e101bf01aa018801660144012f010d00eb00bc008d005e002f0000) else (0xe00660180099ac0cc02b01335019805402667033009c04cfe06401f8091f00c803c0123c01900700247003200c0048d60640158091a80c802a01233819004e024660320098048f806181e3e00f0043f006181c3c00e0043e0030010f50186054d402a010f30098043c8061812320090043fe06001f8081f00c003c0103c01800700207003000c0040d60600158081a80c002a01033818004e020660300098040c80600120081860c002060010c081f00b603c00dbc016c07001b7002d80c0036d405b015006d9c0b602700db3016c04c01b6402d8090036c005b010006dfc0b403f00d3e016807801a7802d00e0034e005a0180069ac0b402b00d35016805401a6702d009c034cc05a0130069900b402400d30016804001a7c02b80f002ef005701c005dc00ae03000bb5015c0540176402b809002ec0057010005dfc0a803f00a3e01500780147802a00e0028e00540180051ac0a802b00a3501500540146702a009c028,0xb240af50ac60a970a680a390a0a09db09ac097d094e091f08f008ce08ac088a086808460824080207e007be079c076d073e070f06e006b106820653062405f505d305b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then (0x5580af580bc057d80bc0574a025ca035012ea025002e501480969012801750148096b011ce023fc04201f8403e00fba01d00ac201d00aed816eec0773e01fb601fec03fd80763401b3403a00d9a00d002cb005e802e3802400f3802400f7004801fc0120078a015002ca015002c50048016a009002d1808e1c00f0a005e046efddc6dbd886b1fe07c01f80f1fc0f003f01c3e01e00780387f03800fc060f807001e00c1e00e00380183f81ac07e02b7c03580f0056f006b01c00adc00d6030015bf81a807e02a7c03500f0054f006a01c00a9c00d40300153581a805602a7f03380fc04ef806701e009de00ce038013b8019c0600276b03380ac04ed4067015009dfc0cc03f0133e01980780267803300e004c,0x897088208610841082c080b07eb07ca07aa078a0777076407440724070306e306ce06b906a40690067d066a06550634061305ff05ee05cd05ad058e0570054f052f050e04ef04da04c504b00498048004680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x18a0a5042e2825410b4a095042ca823410b840a2049022810c084a3043c9821e8c10b2608587042fb03980cfb81cc067dc0e6053f6077039fb03a81cfe81b409bf40da065fa06d035eb02580afd81ac057ec0d604bf606f035e7023809fb819c04fdc0d2067de069033e90328117a81a40cbe6073eb035f3819f940cbac0cfac0cbec0b604bf605b029cb021fd01e8077e80f406bf408203dfa03d01dfb01d80afd80ec067d80cc057ec07e03bfc07603382031014c101880bf101780a7b40db7a03db1018fa00dda0259401be8097680c71006fa031c404bb405758037d015d6025,0x70d06eb06c906a70685063c0627061205fd05e805d305b205910570054f052e050d04ec04cb04aa0489046804470426040503e403c303a20381036c03570342032d0319030502e402c302af028e026d024c022b020a01e901c901a80188016701460126011100fc00e700d400c000ad009a008600730060004d0039002600130000)) else (if page < 20 then (0x7e82f416bfa0c105ee082f416bfa0bd05dde82ec16b820bd05dfd82ec1677e0bb055df82ec167e20b1048e082c4123e20b1054d882a4123e20b1057d882bc123d80bc05802a814808ced046f682f6f411bda0a5a5046de8297b41636208dbd058d88297b41575608dab052d882afac1760abeb05782aeec15e0abe50528216d414a085a90528216ac1474e0a3a5051ef827c11f7e09f047ef827c12f7e09f04bcf825c11fbe0a104fdf828413f4209f047d0827c12fb40ba04f027012408adb05ded824f6c13f7609fd3049cb824f3411a085cd04882364411a085c7053821f1c12e087a704b821f1c11e087a7047821e5c11e087,0x7a30781075f073d071b06f906d706b506930671064f062d060b05e905c705a5055c05470532051d050804f304de04c904b4049f048a04750460044b0436041403f203d003ae038c036a03550340032b030902e702c502a30281025f023d021b01f901b0019b01860171015c01470132011000ee00cc00aa00880066004400220000) else (0x3fc1f60eb04f027012408ad806b82e0140099048821c031b00d706102e016a0a2050026412408a04400635c1840a204c825c12408a0424d816c07601f00e006e02900b001e000ff07d03e41bc0d705f01fad010807402200f007002400a0030013f419a0bc058028c123820bc05c02c015e0a003f80fc06f7807c01fc0f2074034018406e035ff07e83ec13c09c049022be817c0bc05d82c8155c80d4066031418408402a8137901a80cc064021008802400a0030012000ff07c83d01d00d806b81e2000f1076038419e0b005781c2000f1076034019e0b005781c2fc0fe04001fc0dc05e01f00dc066027e406a03301900b404201d008803c01c009002ba01b00cf064823c11004f0247c835c14609901b5901c80d4066032010807403601980880253303901a80cc064021008a800c002080f806a0300148082500a803400e00520260045e01f008003f81e40e806801b80d7cc1a60b3fb07982cfec1e60d3f707982cfdc1e60d3f507982cfd41e60d3fb07a83cfdc1ea0f3f10768337f41e20edf10768397f41da0ebf107683afac1960abfb075832fbc1d60cbe7063829fdc1ce0a7f7073831fbc1ce0c7f50728317b41ca0c5e90728297c81d40e60720308145e60a3f3075f9839fac1cbce0e5fb06d832fec1be0dbdf06d832f7c1b60d3fb06e836f741b60cbdd06d834f7c1ba0db,0xf8a0f340ed10e3a0dd70d660d020c860c3d0bcd0b5c0b060abd0a5a09de097a091608b20834079e073b06ff0675061e05ba056304f204d004ae048c046a04480426040403e203c0039e037c035a0338031602f402d202b0028e026c024a0228020601e401c201790164014f013a0125011000ee00cc00aa00880066004400220000))) else (if page < 23 then (if page < 22 then (0xce057025c11e08a043013c05f8c0a604b023811008780030416a0b00500264081a80b403e81d00c205802a81100700350120053941aa099046022010a004f1070826412208c0440043c41c20a00488230110010be03f019008002e015409a04801e00d7f41f20c105c02c0140040ff07c83dc13c097049021802dfe0f907a03c41d00b805b81e2800c8060020009003e01e00e0061f00a804001e40e806802c00d40600290044a015007903400d40600290047903581a80d306102480ae055d7064829813208e044021e000ff06082f01700af0207c82f01740b805b02d41480a204a02480680328003fc1f20e706c0324170078e106e835417409e049022af80fc04001f40f407402e4840e406a0330190084022be03f010007d03d01b00aa03c90816807401e00e00480150007f83841b00d706802800c1c00d604001d80c205e02e01600ae050023005ab81540a604201d008803c01c009002800c004f906a82e016a0b204c80d2000f907b03a81cc0d806102e016a0a203c69831c16c09e04b824802d7c0b005782a812e09104380bbb019e0cd06503241180850266a8334148094046022010a004b0038010006102e015c0aa050027d801c008003e81840ae0550280083341920c5061028812408a0437a02f01700b504c8214069fe0fb06d027813809204501ef241840a20490244114089ee81f40aba00cf06102c01440a0049024411408800876828012208e0440043d01700b504a02340699e0c2051024812208f0450212000f107703a01a007087816807401e00e0048015fa0f907a83a81cc0c20517c83d41d40e606102d4145f00d904c81e00c2059be03f010007d03a01b00b8025f707903c41d00e406102f815e0aa05102841220700177903c41de0e406102bc145dc0e605f02d81600af05502a014402e0137f83c81de0e6072030815e0a28003fc1f20e806c035c170078f207883b41cc0e4061028bb817c0af053023805ddc0be05802bc15408701768028012208e0440043981ac0ce063830810c057027d802bc140099048823010e010f405c02d416409401a61028813209204882281134c07403601920c604401b00b8055028013409000c,0x18e0187d183417dd174616f0169a164415c61570150d14aa143913af134b12e81292123b11a4114010ea1093103c0fd80f810f1d0e860df00d9a0d0f0cb90c560bf30b900b1f0aae0a4b09f50992093c0919088f084607fd079a075006f906a3064d060405a004ef0499040f03ac034802f202a90253020a01a7014400fb00a50000) else (0x1f00d404001f40d006102180e2800c004001040780380148083c419a0a00488230110010f9078835419a0c904401231c1840a2049023c114084f1064828012208c0440043fc1f20f1074034019e0708003fc1e20e8068033c0e1f20f407403601ae0b805b81e31c1840a204b8248114084e806102dc1600a9051026412408a04400a3581a27c41dc0ec0680324152070ff07083701b00d00500183e41b00b7050026411008700c4001f20f4074036016a09903c4001e20e806802f40e12906a01d00b805802a8148089d00b805802a41100850144001f20f10668324160070f907a03041780b505202500697c07c83d41aa08003e81b00b803cf405e02e016a0a904a00d3e41b80d5064831012807502a7883701aa0cd0648230099fe0f107603a01c20b005781c25206c01e00c00540240067883b01d00cf05802bc0e0051fd07a03c41ca0c904281929a08003e81e80e806c02e00f2980cc02e014009a04a02274307901cbe41e20c105e02e0140040f806002000f207603a016008203e01e00e0061d00b80548298110028f107403601aa0cd0648220091b00d706a83081700a2050026412408a0440063601ae0c105c027c13208800c4001f20f6074032418209903c7f83e41820be05e02c0140099d506482ac132088042e482ac1400910470042f80fc03e81e40d805c02a81075816c097049023c10c05701bc001fa0e106c03341920a00307f83841be0ba04e0248115f20e106c03041320940440063a81740ae0558288115e20ec074033c1920b005781c3fc1fa0f107402c015e070f906c035c1840b5051028013209204882280318c0b7053026411c088043f402e01600a9052021c051a00cf05782441180880087e83c41d00d006082c00e1f20e8068033c19a0c906102881320920450123a01820b005482901320880144001fe0f607303901bc0c205f02bc14409e04e024811407ed805a82801320960440063c01d00b805802200e004101f80a2980cc03601840b60500278134019f20f105a82a414c088a0030010004101f00e00416007002000c205b02c014009e04d,0x17ed178a172616d0167a162415ce1578152114be146813de13c61370131a12b71253120911a5114f10f8109510240fce0f6b0f150eb20e5b0df80da20d3e0ce70cc20c6c0bd50b8c0b290a920a2f09cb0968091f08d60872080f07ab075506f206a9064605f00559050304ad04570401036a0307024801f20182011100c800710000)) else (if page < 24 then (0x1a28cbe0c80610120085a20cba0c806101200859841900c2024010b451984184042d1065f061010b318308085bb8d8a0da02d6db06d016b761b176d1acf591a2f3118ef3018e72f18df2e18d71d184f1c18471b183f1a183709175f08175707174f06174675130e4c1177de1dbf14363c385a76902300193ac200080cf06482bc1400910440043941b80d5068033411804cbf03f810007f03d01b80bc037be02000fe07d03a01b00b604d01e4b815c06e01b80c005e02a0077f03e81ec0cc064021008803c01c009002af80fc04001fc0fa07402d8156f01700b505202500fa07903aec02dc1520a004c822010e018d506682a412808c0440216980cc03e816c0a004f02681129813406602d00e806c02e014009a04401e00e006a014e5813c09bf80cc03e81e40d805502801340880410065f01f807d03c81b00aa04d020f803300fa06df806c03001680a8050026412808801c0062680b403a00f0070035009f402e015208d04400a3c41d00e106c83341600a10384b815c07f037010406002f015003b541920c5061028812408a0437c83601ae0b704c82501100188003fc1e20ec07402c015e070f907402a414c09904400a3a01a00cf064831011008702474035c1aa0c9062022010e0489402d015007401e00e006002a0120050012c20c0040010407803801800835419a0a904a02301100850025e01f008003c81d00b005701c00de000ff06082f015e0a00207703b415e0a604700bba015e0a9052022010e028,0x111d10d11085104610140fe20fbd0f8b0f660f4e0f360f1e0f060eee0ed60ebe0ea60e8e0e760e5e0e460e2e0e160dfe0de60dce0db70da00d890d650d400cea0c940c300bbf0b5b0ad20a6e0a0b09a8095208ee083c0819078f072b06fc0672061b05d2056f04fe049b043803d4037e031b02b8022e01ca016700f6009f00560000) else (0x2a207203501980c804201152c0e406a0330190084022a381c80d406603201080454503901a80cc064021008a2a07203501980c80420114240e406a0330190084022aa035016807402e015808803c01c009002af605a01d00780380120055bc0b403a00f007002400ab4816807401e00e00480155902d00e803c01c009002a6605a01d00780380120055a4084022009002800c004a28108044012005001800933021008802400a00300124e042011004801400600245c084022009002800c0048a81080440120050018009cc07603701b00d006702300f006002a01300900194107301d80dc068033811804d7907301d80dc068033811804d7d07201d00d806803281100494107201d00d806803281100496107201d00d806803281100495706d01e80bc05c02d81480957d03600f006002a01200326a06c01e00c00540240065040d803c01800a804800cb082780bc03e010007c02c00ea082700b803c010007402800cb082700b803c010007402800ca0821808c02600b0038010007864409069014a040f7c19404aed87160bc05c00f00711708660dc02e6c4339053009b3818782900493089320ec0365d62d5828813c02200f5d42d4828813c02200f5d42d58288045748b520a20115a82be827013001c00c5aa2c082700396a0afe09c00e5a62be82700396a0afe09800c5802aa824812001200857e2a9824812001200857e2aa82480255f0aa60920095540450210014004aa808a043002800d54811400ae860f003870307503981c806a0330193a11c5c1d40e6035019ba11c0c1cc0e40330193a01c5c1cc066e2c6ed07201933118e417403acc063705d00eb1d1844168034,0x131612bf1268121111ba1163110c1082102b0fd40f7d0f260ecf0e780e210dca0d730d1c0cc50c210bbd0b590af50a910a2d09c90972091b08c4086007fc07980734070206d006850653062205f105bf0573052704f504c304770445041303e103af0363031702e502b302740235021001eb0192014600fa00c80096006400320000)))) else (if page < 29 then (if page < 27 then (if page < 26 then (0x7002d010007403081780b805802800f00700350148052820e004001840bc05c02c01434e02f014f8024411e070017803fe015008804001e40e806802c012008403801a80c005e02901100600240100050013c01ac0b604b823c10c070d806a03401980c9063030811008402a8134091aa0d006483081440a004c824812208a0440218021da0d00500244110010bc830015009004402000d004801f00e00300100026b02d812e092048023c10c010fd07d83c41d20c9061028813c09c049022a580b403a01b007803801800b8048014006f207883a81d20c9061028be018008003f81e40d006102b8104078038017de418008002080f80780380186c02dc14009904a02200317807c02000fe07903401840ae038ae05401b80d004101c00dc06002f014809001dfc0ef073033815c08f04302100dd320890240043fc1fa0f1074034019e070e806b834019e0c904c822009128054024011006802400e006002400c00400092805402200d004802100e0060029012008803001200800280092805402200d004802100e00600290130088030012008002800db00d0064830c110048d7068033c1920c404c82200917e07f02000fe0790370178082037e0066030015c09004001fc0b805802780e0020004ec06282f01600aa042cd01f00d806002d01500a004c824011007402a80e0030010ce057027812608f045021b601400990498220031ac0c20450218108056cc045021810804cfe07c02000fe07903701a00c205802b80f8071e20ef06702b80de04f94830010004101f00f0070030fe06b01840be04fd4061022810c08402a7b03cc16e0b5053026412c036f807002000f207403401840b8057028013c0712805401b40d003801800a4011e00e906481e40e0069fe045021810807ef805401e40e806802c015c07003701780a4049e20ef06702b80fc06ff1067832018209902400433012408a0430210099e20e906401e40d2048aa035011007402e01600aa04802100880300120080028012006f807002000f207403401840bc05c02c01400714c06602200d805c028013409004201100600240100060028012006c005702000fe06d027810407002f0074001fe0fa06f035c17c0b703f7a02f016e0b504a023406910048021008803001200800280120060024d016807401e00e006a023fa07903a81a80cc04201100480140060025501c80d4066032010807402e01580880157b03901a80cc064021008ad207203501980c80420115640e406a0330190084022,0x1c871bd61b721b4f1b0619fa19a4190d18691820177b1718168e160415ae151714b3145d13ec135512e512b6126011fd116510990fcd0f840f210eb00e0c0dc30d040cae0c650c1c0be00b490b000a9c0a600a1709b4091d08b908700834079d075406fe06b5066c05a00509043003b3034f02f9026f0218018f010500ae00570000) else (0x8003c41d00d005802801220880380043e41e40ea07483241840a2fe066032016c0ae054022010007602f01700a004f02400e0030010bf03f810007f03b017809e037017eb82e014009904a0220031bc0be050027c132091043f403601aa0c9063022010a048d605b027812e0900430043e01c008003f81e40e806102e01600a004f01c00df581900b604b823c10c048b4e0c804f01fc0b404802080ff901a80cc0640314184055026fc02d015008804001e40e806802c012008403c01c00d406002f0148088030012008002b10148094046022010bfe0fd07a83c81e20ef06102d41456106d01e80bc05c02d814809e04dff07903c41de0e4061028afc0fe04001fc0ec05e027810405ffc0ee06002d81600af053027811c03e0177f030010007f03c817809e04101e00e006e02fc705d5ff07e83c41d00bc05d02c01480a204602280e1b00d706a028013809904a82401100870420060021b00d4050027013209604a824011008400c00435016809c04a8240108010fd07903b01d40e806c03541920c406102901440880438123e01e00e9072032417c0b005782a815007001778026412e07001b805efc0fe06082bc154097048821c10007f03b017809e02ed706482e016e0a004c8220031b00d705c02dc1400990440063041780b805802800fe03f017ff02d810007f03b017809e03801b80bc052016a002d010007402100f0070030012008002b601820b7050026411008700c4001fe0c105e02dc1600a004cfa83501980c506102100aa04de9815c0abb301b80d7d41ca094046022010be00ce057025c11e070b083e016808003c81d00b003f01e00e006e0350127f83e01e00ea07203801b00d4063031015208804001d00e005c02b014009e04801c0052dc1600af05482901320880144a016807403400f0070030015009002800934078026412a08503c81c00aa04101c00a6680b403a00f00700350148053e01800b905a02bc14e08701c7f82c015e0aa053023805dfa0f507503981aa0c20517f83601ae0d206302580adc80cc06402d010807402f015808803c01c009002bfc1f40bc05d82dc1540338083fc1be0d705b829813c09c04b0248114036019d501a807402e01600ae055026810807402200f0070028012005001ac209c030817009a04100e8053ee07902bd3019806c02e01680aa050026810807402200f007002400c005001b5c1920b8050026412208700c78035016809c04a82100e1ae0c905002641280880438063e016c08003c81d80e805801f00e006e02600b77c1fe0d7f807002000f207403081700b0057028013c070037,0x1d9c1d1e1cc81bf01b7f1b291ad31a701a1a1976192018ba1857173e16f51685161415be154d14c3142c1414137d12d9124211ec112e1097104e0f9c0f390ed60e730ddc0d520cef0c8b0c280c050be20b990b500aab0992092f08a5081a07b6075306fd06a7065105ae055804b303da03760353027a021701c1015e00c700a40000)) else (if page < 28 then (0x2c00e004001e40c20550280134041d00d80680324160091046022010e0480086c03541700b50500264110018fd07c83201700b00500120081fa0f905c02c014009002000430416207000861028812e092048823c11a08af106482e01600a2048022006c0280086783241840b005102801240910450220021e20d0064830c1100480147f03f41f20ec07003601a80ce06603201800b4058028013809504781c00a004801e00e0030010ce06402b813c08f0430123e41e20e906402d00e804802080f007001800a0040009b00d5061028814009f04c824812208f0450063e01c008003f81e40c2055028013c09a03801b80d7f41e80f1072832410bfe0f907b83c019c0c704301c2000ff07e83d81bc0be04f027012408a03f7c83c01b00ce057028011e088038010407e018ba457d05102781380610208088043c0c1e00e403901c00c9d041e00eb03901c3e41aa0c906002d01600a004a8244118070030812007803800c00432411204800c0043e01e20e906482d012008804001600aa04802080f00700180087403601920c406102f414409704a02481140880247c03c41d20c905a024010007402c00f00700140087402e01600a40480220050010fd07c03c41d80e006c03501a20cc06483001680b0050027012a09004401c009003c01c0060021f00f607003601a80c005c82dc1680a004802200fc056028013c09a04801e00e005e01800a0043e01cc0e006c03381920c706002d014009004402180b805702a81400700180086c035419e0c606282e814009c04b024812008802b0060021fc0d80690318180099048021c0f206102780f007002f0087f030010007f03b018409e04101e00e005fa80cc05a01d00b805802a814009a04401e00e006a014f0060026412a08504001e40e005501f00f0070029f783c015c04fe006001fc0c205c02c014009e04101e00e005ffa0f907a83501900bc05002701320950380120030010a084001fc0f907a03a01b008003f81b80bc04101bfc83a01900c2051026412408a0440120082031bf04001fc0f907a03a01b008003f81b80bc04101bff83f41f60e607203081456a42c014c070033013209704801fc0aa04f02080e802a010cc4639061016808403af907883801a80c906002d014009c04c825412007f03a017009003800c0042c00f007403801b00c9050026412808704001fc0e005c02a8120030010f907803a014809904882200e0028f907b83a81cc0e406b8308145f20e805802a414809904400a3e41e00e006a03301920c00500270132095044021c0fe07001c0060021fc0f907803a41920c0050026412807003081200700180087403601aa0d006483081440a004902441140880240042fc16009a03f81fa0f407803a01c00d806a83441980c906002d01600a004c82500e004801c00900300109a035416807402c815407803801a8093a01b00d006482801220880438120021d007803901c00d406903301900900420114001e20ec0740324122070f507403601a80cc0648308144097049022811008402a81340910007f83e81ec0de057823c0fd40060018408203e01e00e0061f20f0074832416808803a01c009004101c00600280100027f83e41ee0ea07203081450007883a01920a004882200e0010,0x24fe248d240323a0233d22da22ab224821cb214120eb1fb81f621eb11e1a1d761d2d1cca1c3f1ba81b351ae91aaa19d2199618cb18271783172015ed14ba13bb12fd123f11b51104106010300f990ee80e430dac0d070cb10bf00ba40ab209cc095c08f9089607b106f3064204f4047603f9036f0318024d01e9018500c700710000) else (0x2c00e004001fc0c205c02c015c0414c06601700a004d02200c7d81e20ef072030816e0af051025811e036019f403401920c30440123a01c80d406803301920c2047822010e08402a8134091c00c004001840bc05c028010407c0380107f83c41d80e806802c00e1f00b0055029811c07f03c010407ffc0ef06b03381980c005802a814c08e04001e40c204c02080e0041980b0055029811c07f026010407f6007002000c205e02c0134041e20ef06701fc0de04efe06002000fe079037017808203801b8082820b405402200f2074034012008403c01c00d406002901100600240100057f83dc1ea0f107783901840a2b003800c205702a813c09a020ae0540104063ec0de06b832413208702b7003541920c0054026412208504001a00c004801c0080030010c205b022810c08401b7f03541920c0054026412208a04302000fc068024010407002000c0043581aa0c90610300150099048822810c080034015809004101c0080030010f807002000fe07903401840ae04d01c0083d81b00d706a83401920c604b02541100560246b83501a00cc0648308132088043815409a048b0038010007f03081700ae0550105e418008002080f00700290107c038010007f03c81a00c205c02c015c070020bc838010006102f01700b0020bc8380100079030815c0a004f0104001fe0fa07b03801ba0d406602f813807e02e6803381840c005802b813c0910440218080010fe057010407e037e0061022810c0840306202d412809104402170818008a0430210081c00c004001840bc05c02c010407c0380107f83c417c0b005782a811c02efe07b03801b40d806b834819c09e04b01780ad4c06601b00b80500268030012005d406103001680a8045022010c080034015009004101c0080030010db06c035c1aa0cf06302580adfe0fd078834019e0b0038670308114086042013bfc1fa0f106802c015e070fd06d83601ae0d506202500a9b80db06c035c1aa0c404a0153401600910458220021a00c20540244110086027010406201088024010804401800a804802000a004801be81b40be05e02c815409e04e0248115780aa03e01a808003c81d00be05c02c015c0aa04401c5501a807703a017c0b805802b81540892805402200d004802100f4070030014808803001200800280094007803a01800b8058022010007001e00e00417807c02000f2068030815c070037f0053821c0e0029013e802c01560910470220021e00d806a03401980c906302201080700246b83541a60ba04f027012408ae806c033c192091044021c091d00d8068033c1920880438122c00e004001e40c2057028013c0416007002000c205e02e016009e04d,0x1e821e111dba1d231cda1c291b9f1b491ad91a011991192d18e4185a1767170416a01671161b155015071422133012a6120f1178110710a3100c0fa80f370e9f0e080dcc0d830d3a0cf10c670c040b6d0afc0a2409c1096b092208cc0869080607bd074006b6063905870509043d03a5033402eb0295020b01a8014500e200710000))) else (if page < 31 then (if page < 30 then (0xfd07a83c41de0e906483081780b50580288118085d806a03401980c9061023c11008702a8134091740afa0a204f0270045fe0fd078833c1220708003e81f20f106f03200fc04802080ff8019c0c806001fc0c205c026812008203c01c00c0041c00c003f81840b804f02681040780380180082c00f1070034419009104001fc0b80480105042000f907a03c41de0e6072036019e0c805401fc0f006802401040700180085041900ae05401b80d004801f00e006002600c0043fc1fa0c804881c00c20510268123e018008003f81e40e805802080e006e020c405a8264122088042f703201600aa047012008203f01beb83541700b704c82501100188003fc1e40f107603a01c80c205802880e1f00f107483201800b905b02d00fe0740308120070020d7067829812c091044021ff81de0ec07403901c00d806a03301920c105f82f01700b005702400f206e02781200400180087f83e41ee09002b0043a01bc0d806a832412c095048022010e05602400438018007f03081700a004f02080f00700300107c83801800a804802200f205c0280120078038012008003001000270030010006102f01700a004101e00e0060020a0838010006102f01700a0020e807203601ae0d40660324184088043815409a0488003f41f40f907b03d41e007e038010407e037ff07d03b01d60ca05781aa000ff07c83c01d00d806a033018a0b804f02200f007000c7c83c01d009904401c0082031b003c01d00e0068032413208804001fc0e005502681200416007002000c205c02b814009e020f907403401920a904c82441100870240043e41b00d505a826412c08800c7c83c01d00a604c82200e0028f005b02b80e004101ffe83e41e00e907003501a00cc064830010007002400e00400180084a0150088034012008403801b80c005e0290110060024010005001bf81f20f407803a41aa0d006783241800b00508244100070030812007002000c0042fc0fe04001fc0dc05e02b80f806f6007002000fe06102b815409a020e006603000f206102a814009a04402080e00416007002000fe079030815c09a020fd07c83c41d00d005801c3f41e60b805b82d4148034e0060028412202100c7c02d015007802080e6d015007902080e7f41e60bc05c02d414809401a6a83241840a4051026412408c045022010daa0c90520264118088042fc03c01d20e006c03401920c0054024411c087038013409003801800bc04001800874035c1aa0d0064822010e048c7813c05fae0c905c02641280880438062000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1ae0d0066032c1940c7062016809001b80bc021ec0de064826412008702b0042800c005c826412008003f80e0040010ff07883bc1d00de06c035c1aa0c9061028812c0880438123f81f00e807003781aa0c906002f8132096048023810e080028013c09003801000600214e09004381fc08203f00870033815c09e047822810c060a703380dc05e027813408c00efd07983b01d40c505c02d41600ae0510250114085,0x234c22a8221121c5217c20fe204d1fb61f2b1e2b1d861d161c8c1c431bd31b701ae51a3419de18ab186217be1727164f15b8155414b0141813c2130312a011e1117010e6108310200fd70eff0e260d1a0ca90c380ba10b300ada0a840a3b09f209b6095308c908730767070406e1067e04790416039802da01c1016b010800a40000) else (0xfd07603541a00cd065023010bfa0ec05a82c015408c042f783201800ab04f024411e08604001fc09003801064030015008804001a009003801a80800300100027503a41c80c205f02e016e0b5053028812c036fe07c83201800ae0530278132096037018409e04801c00a404000efe06403001700ae053027812c079030813c09003c01c00836014009904a023c11008700c7c03c01b00cd064828013809104381c009003800c0042000ff07c83d01b00b704c81e3c01b00d4050027013208f044021c0e0018d806802d4140099048822010e0180087c03001680ae04001e40cc06402c015c0aa04f021010407c03801a80c005e024011004801c00a0037c030010007902c015c0aa04101c00dc06a030017ed02dc16a0b304f027012408afe078030015c07903801840ae04f01c00c001dd00d506803341920990440123a01ae0d006482641100870247c03c01680a804402000f207003401600aa04802080e006002f00c0043e01a80a804402000f206802e01600aa04802100e006a0300148088030012008002800dd00d806683241840b0051024812208a04401200210007d03c019e0c7048823c0fc07002080fec00f0070033810007003081700b0020f0060029411008504001c00d004801e00e004001800870030014209e04e0260122018d506803341920c604c8220091f00c005401e40d006102b810407003701780a7b01b60d3068033419408c0267c030010007903401600aa04101c00d4060020f807883a41920c004001e009003801a80800300100027883241840b4058024811408803c8104073a00ce06002d0150091044021410006802701200820380120080030010ce05a02b811e034007f3035819c0c70600214081fc0c005702000fe07602f013c08202f010003bf81f00c0057029813c09603c01dc072029fe07c03801b00ce064831816e09e04c825810e07803b815b0016807902000e4053e20ec074034016008a04302100fc070fe070035819c0c005702000fe0790300104070020fe07c03c41de0e806b03381800b8057029813c09604402000fc07902080e004000efe07c03bc1ac0b8057029812c08003f81e40e806e02f016008203801b00bbf81e20ef06b03381800ae04001fc0f20610270104070020fe06002b810006e02080e006e03001780a404000efe07883bc1ac0ce06002b810007f03b018409c04101c0083f81e20ef07603a01ac0c906103001700af051025812208f04502101000790380104070020fe070035019c0c9063030015c09e04c825810007902a0104070020a082d015008803a01a00aa04802100f007003501800a40440180090040015f00e004001e40e806803081700aa04f01c0083501800b4054022010007903a01a00a804802080e006002000c0042c00e004001840b80580278083601a80c8050027012c0880420120031a80c805a027012a0840247803841be0d006482b814008f04402180e004800c003be41b00b5050026411008500c7802a013209504402140f2070034015409004202080e006a03001480880300120080028009a00bd0500244110010d806082d41400990440214031b00d406803301920a004e024010804800c0043601a80a004e026412c0900440210030010e606b033818e0900430043f41f20b504c8214069f00d406803301920c0054024010e08003a01a00b804801c00800300109402a00d003d01c00c0052008,0x26b0264d25f7255324af241823402282221f216e210a208020031ec31e1f1dbc1d251cc21c5f1b7a1a6119bd193218b4180317a0173d16a6164315ac14fb1471138c134312ed125611cc110e10c510480fa40e980da60ce80c440b860a600988089507fe072606c2064505ef053e04db03b5036c0309027201e80192014900640000)) else (if page < 32 then (0x7c03c41d80e407083401800b0054029813009603800fc07002f00c53828c0ce06301b80cc05e02b013c09a048021003800d4c06601f40c204f02681100190007f83d81de0e106c03541a00b7059029813c09604902280c0036f107703b01c20d006783181600a104701c009d7807c02000f2074034015c0717c07a835416a08003e81e40d805c01e6a832416a0910440216820b4054026011007d03c81a009003c01c00c0030010ff07883b01c20d005802bc0e12805401a008a03801800a400b3405a01f40f203c01c00d4052014d806a03401980c9061030011e08804381200814107c02a011008003e81e40d004802100f007003701a80c005202200c004802000af807883801920c206002d015009904882180fa068030012008203800c0043f41e20d506803241800b005782a0132091045021810007e03801a009004101c00800300109403541920c205a02a013209104502180d004802080e00680180086a830814409904a82481140869402a0110068024011408403801800a404802200c004802000ae606b035419c0c906383081800a804c824411408604001a009e04802080e00400180084501aa09902a00700300150090012820b605a02a011007d03c81a009003c01c00d806002901100600212e057010406e03001780a805200ec2057022810c0840177302d815c0a805382880534106602a011006c034017009e04d024011008403801800a403001200853019806c02e013c09a0440065302500cc05402200d806802e014009a04802201080700300148060024010ff07702c015e0aa053010407e037fc07003741a60cc04e0172500a804401a009a04802100e006002900c004802000dc20450218108013bc03e010007d03c81a00c205501c7c03801a80d006102a012208804301f40f206803081700820380188080021840b30450218109c80d4066031418408a043021009be20c906102c01500990450218108028be05801f80e006b035019c07d03c818409a0410107f03801ac0ce066030015007d03081580820380106703301800a804402000d8068030817009a04802201040780380148098040018008003000df00e006701fc0fa07903a01a00c204f0268118078038010003ac20f804001e40ec07403400e2680d505a026412a07401e00e006a024d805b82d4132094044021c031c00cc04001b00c205c02c013c09a0440100033e01c008003e81e40d006102e015409e0380104e01f00e004800c0043e01c00d606002d012c08003c81d80c205702a813c08404101c00d406002f0120088030012005001ba01ae0d006683241840a204c82481140880247e83e01e20ef070036819a0c406082c015009c04802300d0055024010007003500c00400090007f83681820bc05802701320920450103e01e20e90700300168090046021409003800c0043e01b00c005a02a014009004602140d004801c00600219a0c905a8264110085bf050026812807f03bc1d80e806002d01600af050025012008704001e40ec07002f015409003800c0043e01d00e0066830016a0b004e026412008704001c00900380087f03e01cc0d605a826412008704001b80d006102c0104070010f106482e01600a204802200820360188043f81de0c004001fc0ec05e02080e005e020f807883a416809004001600aa04802080e0030010f806002a012008e04382000fe068030812007002f0100060021c00c005082781380900086403001680a804402000d004801c00800300100027b03781ae0c605c8284132056,0x2807272f267d2619254024a9244523c7237e22cc22692205219420fd1ff01efe1dd81cff1c9c1bd01ab71a46196d18fc18b3185d17771713162015b0155a14a8146c13fb130912cd125d11e0113b10970f710ea60e420dc40d610cca0c330bea0aaa0a1308ed086207be070d06c4057604ab03e0035602cc0228015d010700630000) else (if page < 33 then (0x1f00d806002d81500a004c825811003800c7883a01a20cc064028413809103c81c009003800c0042d4027012408a042013402400d0054d01aa0c804c82540e804801e00e0049f40f2075033013c09a04b021008802400a0030013c41d00d1064030013209104001fc0b804801e00e0041e20e80680320142099048821c10007903801700a004f02400f0070010b083f010007d03a01b00b803cff07883a01a00cf06081c3f01f00f50720350166074fe07c02000fe07903b01d00dc05e02c00f8071e20e8068033c15e09104401c0021d00d5068033c1920c005802841380980488120030010fe07783a01c00d006603241600a004c82441100840300120021fc0ef07403541a00ce0660324140099048822811008403e81840900100066a033018a0c2051822810c084026f883a01c00d5064830013209104402000f207003001200700200087403541a00cf06482881320920488228110048be03f01c00cc064831410a08003e81d00d806102e016009e04d010544188064026012008a0420025f41f00e006a02000f207403081700ae0550268110070020f807002000fe07903a01840ae05502680e0041e20e806a83301920c0050826412207d03c81c00d206102400e0030010e0066030010007f03e818409e04d0220104070020f1074035419e0c9060028413209104402180fa079038018409a04801c00439815c0a8053821805e029fe07003381980c004001f40c204d022010004000cfc06a03381980c005a01f40f206102a013408804101c0083e01c00d406703000fa07903401840b804001c0082f80f107683a01aa0c206002c0152099045022010c08404001f40f206c02e00e00417d066030010005c028013408804101c00830816808a0430210069fc0e006b03081800ae0450218108080030816009a0380107c03801ac0d406001f40f2068030813c09a03801480838019808003e81840bc05c02781340880200067f03c41de0e006b03381980c004b02000f20610270118070029010006000d75014409e04e024811408402a813408a02200f007002400aba80a204f027012408a042008803c01c00900280097907002000c205c02c015c0a004f9a83e010007903b01d00d0038f807883541920c1054026012208604001f40f2070034013409003800c00433815c09e04c023c1140860278063e01a00cf06483101680a804c024411e08003c81d00d006102400f00700180086c034019e0c906202601100560240063f81e20ef075039819c0ae027cd016807d03c80e006a02900a7f83c41d80d00678304160070ae045021810802ebe03f010007d03c81b00b803c01aec03541a00c90630220090045c40320150090045021008802400a0030012520b603b00f8070037013005a000e407083601a00cc06282d014009c04a821c0fa0608003fc1820bc058028007e021ff06f835c17409e04e02481153405a026412a08503a00f007003501273032016c0ae054829c10c048a003301900c0054027813808804382000d8068030814009e04801e00e005e0180087203501980c805a02100dc06a03301100780380120056c035416a0a904c8258110018d806a82dc16a099044021c0314c094033015007d034018409e04d01c00c005200c002d041900b405402200fa079034012008403c01c00c005202200c004802000af107003201800af055029812208e02e013409003c01c00c005c020,0x26a9261f256e24fb247d23da2329224421e0218a2134209d202d1f7c1eb11dbf1d4f1c771be01b071aa319e4194d186817c416d2167c15d8151a1476136912de129511d71126108f0f9d0edc0e350dc40d600c6e0bfe0aff0a820a1f09bb0958091c08ab084807be075a06a8064405e10563050003f3034302e0027d01cb00d80000) else (0x7c03c01c80e006c035c1aa0ce06603241880c206082e41680a20500278138097049024411e08a04402000fa07903a01c00d806102e014009e04d02400f007003701a8090030012008002be01e00c105e02bc1500a004402000fa07003601a00b804801c00dc06a02f0120060020004f8066027012208403801200700180086c03541820b50500264110018f8066030013809103801200700180087803a01b00d006483081440a004902441140880380120030010f006702c015c0a004b824411808803800438019808003e81840b6058028013c09a044f807403601920c6054022010007903a01b00d005c02c01540a004d02401080700300148060024010e060f007201c00cc064ddc63707f83501840bc05b82d015409e04e024811408003e81d00d805c02c015c0aa04402100f007403801a8093c01d00d806802b814008f04402140e004800c53019807d03d81c80cc055028013c09a04201d008803c01c009002800c004b404d021010407e0370110078038012006802800df00d806203001680a004c825011808804280e00314009a03e01e00e906002c414009104282000e005802400f00700180087c03541920c0050026412208804280e00314107c03801a808003c81d00c205c02b815409a04401c0083c01800a8053822010e08003801a009003c01c0080030010f8078833013809103801200700180087403201840b8057828812408a04401200510007f83c41dc0e806f035c1840be05802880fc070c405202641180880428057a01700b505802a414c088d506082dc140099044021c0314c06601c80d806602e01540a004f0268108044012006002800de20c80578280132091043812008203f0087c038010007903a01840b8057028013c070037,0x140f11be1098101b0fb80f3b0e700de60d5c0c1c0bd00a6609cf08dc0839079506af0625056604a8042b03a102fc02a6025001ed012100970000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2140 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10228 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x101001101a052160210000550868501221110021001a10011a0001001050400
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10229 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10229 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10229 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10229 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10229 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10229 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10229 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10229 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10229 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10229 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10229 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10229 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10229 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10229 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10229 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10229 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10229 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10229 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10229 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10229 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10229 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10229 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10229 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10229 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10229 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10229 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10229 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10229 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10229 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10229 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10229 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10229 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10229 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 28, refAt (2112+i.val)<10229 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2140) : refAt i<10229 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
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
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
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
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10229, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2140) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10229, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2140
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x161026180b5405a20dca81c6c1d9419ae078703a281d8c0eee076903bc82c2c06060307016680b5412ee0425022382bf40ace0dcb01dd80584071a0e5103c04297e006a078303bd804a40efa077903c28125c022a0fa303b9824c40f0e029900b681d9419ae074503b181ddc0ed201d900eb8076c0ede02d105858337c0602077101d881dac098609770205826ec19920445025a812e41d36078102b48280c0a3e09df04e883d2c0c560a5f03b64130e0ee6076b049181d9419ae0cdf03b881e1c0ef20d0702128261c0f02044700b0807e40ad2021d07a5808bc0eda00c9021ec27940b0e00ad01aa404561f46003503b9824c40f0e0783014c81dec02da0765066b81da40ef2078507c2800cc134209a304d28269c087a0115027c8137c09ce02ff00cd81e040efe01ab011b8075c1b11011583b9824c40f0e0783014c81dec02da096103bc81e14161e0115026181dfc02c60fa506ff815a40356023701358031416060221012a8096c12320921013981db4163a07888261c1dcc0f0e0783014c805b412c20765066b81d140ec6077703b481de418f20977020582cbc059a030507c3811241d9e078902618246412420e3503b64130e0f120773049881e0c0532016d04b081ddc0ed20ed10062805ec0356026103c0837fc04aa025b0214819540496064d03258130c0ae60d1d025c43b3e0f060183076783a321f0f0773049881e1c0f060299066b81ddc0ed2077902278159c0aa2055902b482cd4089a076b07838248c018a0ed50117809840f120223012a817ac0caa0e8986d58193218f30773049881e1c0f06029903b28335c0ef20c79074483a2c1daa0e748745c24641246092103b581db41702058304e3c271c06ad0e7583b9824c40f06077703b481de41da200c500bd809840f020255012d83a2c0caa0de381258192a1b7701830697c02ac1ce90c7983b981e0c0f0e056702b481dac1956092303c083a3c018a0ed5011781e24041f05eb0111404560ee6093103c180a640ef6016d04b081d9419ae074303ba81d9c0ec2077900ec8075c03aa01cf03b781dfc05a21009018281dac074a092303b883b44018a01ab0066804441e360213010783f0c1ff6010b020683fac01b600ef008b8045418ca0c79001f8316612860c588587c1dcc1262078703c180a640ef6074503b181ddc0ed2077903b281df409060ad5058782cd412ee040b020983ab40efd043d83b981e0c0066093103c380a6412c20765066b81da40ef20785024b804a40efa0d2f027c8137c09ce02ff03c081dfc03ae105503c48160408f6043d055381954174e026d013083626044200c500fc8352e12320f8c8697c1e0c0252077d03bc81e14092e0773049881e1c05320765066b81d140ec6077703b482b54161e0977059a8102c0826097d03bf80c14190a0789082a83a340f02022f0669815a41f7d0c8583bf81e0c0252077d03c28125c0f0e029900b6825840b02047b021c81084154e0781032a8415c174d0b3583b98335c0f0e07790222833240ace056903c081dac1c960ff48587c1df40eca0cd703bc81094088e047b02b3815a40b02058703c483e1c0ed90ad583be81dcc12620787014c81d9419ae074503b181ddc0ed2077900ec8075c0ede077f016884024060a076b01d28248c0ee200c50117810fc12ee040b0222833240ad20ad1870881e02087f04250223811ec15fa055102c383f3a006b0fa3084881fb40eb607ab043182e9410e607cf0440822ac156610af04f580c641bde088d085982634058a049902498229402da0299001a813e409be04e7021f8227c112e0ee700bd8075c105201a10680824cc046e026b041d8088404aa01ed04fe8195e115a055f832b834e2006b0fa30848822ac10e610af04f58218c0f56075b03f682acc0f9e0319085982634058a0493045280a641102016d024c837bc111a0f0d0414824cc03b210b7044b8058c006a083b01d38337c1a8a02cf04bd8227c02f60cab00d08329c03520fe901f9400d6212208ab0439842bc13d6086303d581d6c0fda0ab303e780c642166098d01628124c114a10b7044b8058c1f460f0d041480764126602990440805b4093202c904b6837bc111a0ba506f1822b40abe00350167825ec07e60fe900d4808b404be01a101108095404b6018700fe8195c04960d8903268205c079a0cf9015d40fce161e0808801ac3e8c2122086303d581d6c10e607ed0559842bc13d607cf018c837bc2166098d016280b2409320493085b8157c115608a5044b8058c1102016d044683c34105201d9014c83404113e0de30456824cc174a07a9043081fac0eb20301018380ed413520d2f040480f2411de0ad5022483594099a04c90214826f4161a065701f98095404d6025f0580806841fd2007700c28005400ce0ad1001a42b5602da093300ec8058c05320de306a5823bc086a00d906dd842a4002a0b3500db806d4168600ef056a80884046e022d01368068400ee025b00c2825ac20150ad580ec824cc0532016d00fe807a415aa0c85001a80fcc2172026b012f837fc00ee002f0805442e604aa025b0535809241b121013846f8404a006b0163014c805b4216a02550135837fc03420185001a442d613fa10a7832b82e121a97029900d6808c404c601a1011080954030e01fd032b834ae14d60d88859ac086c214e0a1d8118839f20abf08ab04528225c02c6088100b6822340f9e0f0d04148076405320d01044f8378c115a093304b6821cc174a075b0653810ec0882021b064b808b40462026d012a8096c13fa024b050e80b3c00e60fe9048982024021603b502af834ac01de00f1008c82cd414660ec9015d4287610e608ab065381f3c1e1a0829045b80c04060e0d6501da834bc138e08f9050e80f24216a0d4a885bc424411560fa3043181eac0eb6087303f682acc0f9e10b3085780c641e1a082900ec824cc13d6098d01628124c114a02990440805b4093202c904b6822dc1bde088d05d281ea40eb20af701668102c1d360de5066f80c04060e08f9041d842dc19e9) (ReplayFast.packedGroup 2 0x765066b81de41616030706e78297e12fa044481c6c00d40f06077b009481df40ef20785024b804541f460773049881e1c05320765066b81d140ec6077703b48297c071a0b0f04bb8102c059a0b35022683324088a0cdf00c98063c084e078102b481dc4005601f907fa831e6046a01548587c0e340eca0cd703c381de4084a02e3022381e040ace))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc8503c4438d6116e078700b18075c0ee60931014c81d9419ae077903c28159c0ad20dcf07df80b2c04da0ced066f809540ee200a7005581db40f120d8984f28389a161f) (ReplayFast.packedGroup 0 0x190b002b00fc826b40442023500aa8063c02fa))))
def a0 : List (Nat × Nat) := [(26,0xf8066027012207002400e0030010), (138,0x3e01c00cc060028413807002400e0030010), (263,0x2f00ff07c03dc1ae08003c81d00d0038), (454,0x1f00e006c03541980c004e02380e005102400e0030010), (505,0xf007403041600a404c82200e0028), (542,0xf106782bc14c08e02080fc06e02e), (543,0x7883781b00d0067832416c0a8051025811c0880438138090029), (609,0x7c03c41b00d006783001500a004b825012008e04382000c204801e00e0030010), (687,0x7f83f41820bc05b82c0140099), (811,0x1fa0f006082f016e0b005002640fc070), (1251,0x3b817c0b0057829411c02e), (1294,0x5e419805c0280134088031), (1327,0x7403601a00c904a822010a048), (1384,0x5e01f00d604802000f206803080e006e010), (1386,0x1f00f106f03601a00c004b024011c07d03a818409c04801c0080030010), (1415,0xf807883601a00a004b024010a08002c015409004101e00e0030010), (1434,0x7c03c41b00d0067831018009904802000e804801e00e0040010), (1580,0x5040ec06e034019c08c026), (1596,0xbc83580ec05e02c015c08c016), (1602,0x1f00e006b03501920c504f825c12008e04001f40f207403801840b0057028813408c04402080e006e010), (1685,0x8003fc1fa0f606f02bc13c09c049023c11407e), (1687,0x70030010007f03081780b805002080e006e020), (1701,0x1e20c905c028812008802080d8062010), (1732,0x1fe0fd078834015e070), (1757,0x70030010007f03081700a004f02080e006e020), (1777,0x10007f83f41dc0de05f01f80fa07b), (1818,0x1f00e906c03401800a004802140fa07003601840b805502400e0030010), (1850,0x1fe0f107403801bc0d806a830017c096048022010e08003f01f40e806c02e014009e04801c00c0040010), (1860,0x4001fe0fd07b03981c80de06102f814407e), (1861,0x3fc1e20e805f024011c0880438104062010), (1895,0xe006002e413209004001fc0b805002780e0040010), (2057,0x7f837c1ae09e04e024811403b), (2131,0x3fc1fa0c105e02bc140040), (2138,0x1fe0fd06082bc140040)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x923047780b541fd2007b008783f0c15ca0e310667403ce0eca07790273822e40ee6093103c381e0c0532077b00b68335c0e86077503b381d8405a20b0b07d480c041a0e098903b880ec40f02076b00b08248c01e604490223810340906077d00bd842a41da201a10018800bc035601ad0064842741ff500f383c381e0c0eca0cd703bc8341c0f02016104c08113c0ad204c30708840cc0ef90009808a83e8c006a0773049881b040f0e0783014c81c640ef6016d037681bdc0ec2076303a281d0c18260c1d04b081d9419ae077503b381ddc0ed2077903c281b4c0e1a06cb03808125c025206db036a81df4032604f9026f8139c0dd206e703c081b8c0efe0d0f069a8075c0e0600f3007a822dc12da0045037d809e40c6a071503c4816040dfe0aa7032a81c4c174e026d01308097c04ce0269011080314019201f900fd800c4005e018f03b8830940de203db061582f5417ba02b703b680294065606c502258108c084e046d023981b1c0d9e064700048091c0ed609e905b54091e0eda077104b681dd40ece077703b481d940d6e068f05098091a001309a9017480afc02ae000905654091e0d260cfb0354830ac17aa0bdd035e81acc0d3a068905fa81a640d2e030901d280ea40d6206a5082680e5c13e60c05060182f7c17f20bd705f5830bc17da0999015c82fc40d16024701afc1c3c0cf1032b84b6822dc0826032b00a582fb4025e0beb053982fe400120c0304cb80afa056f077d03c281e240b0204e703bf8075c09be0781027c81dd40ece077703b482794056e0e7306178276413be0bd705ef82f9c17f20beb05f682e1c0657043702098052c025e0bf1017bc14bc0567064705078120201eb00f307d1800d40f0e076503bc8064c09ce077f00eb8137c0f0204f903c181dec0252077d03c28125c022a0773049880a6402da077703ba82fd417d20be105ec8258419ae074303a281d9c0ec6076103b4825dc056a02b30212826040eda0921007a8112c0c6a00d9053381e24071a0941050f816040062002f05b382a9c1862076b032a8309c174e0c1f01368098404ce0c1707df808840192014700a582344118201b500f380294025e0d190626403d60ee60921045c81e1c0efe01d7049880a640ef6016d03b28335c0e86077503b381d840ef2056702b48373c0ed60f0307df83d2c0062002f0117808cc0ee200c901d280294061202d30689403ce1f46003503c381d940ef20193027381dfc03ae04df03c0813e40f06077b009481df40f0a0497008a81dcc1262029900b68258419ae074303a281dd40ece076103bb81da401e60045013c818d40f120581055381954174e026d01308097c04ce0fbf0110803140192094f00fc8079c0062002f03b880f6c161e0e7301af8272c13b209df051880bc405ee032b06b2837c40eda01b70052803d2161f04e703bf8075c09be0781027c81df41262077b03a181d140eea076703b081ddc13a209cd04f2827a40eda076b0052806dc161e00f58209803d40296094500978296a06bf077101ed81dec12c20765027381dfc0f0a077d02c082a9c0caa0ba701338097c03ae093103b4839cc139609d904ef828c40656076d005280d7c170f0d65016580b3c05fa076f07f4837c206bf0765027381dfc09be0781027c81df40ef6074303a281dd40ece076103bb825f401ea030900db80ea40ed5032b827381dfc03ae04df03c0813e40efa093103bd81d0c0e8a077503b381d840eee035701af802940656076b00db803d4161f0d650509c0b2c059e045d87f481dba01eb04370209811fc08f6014b050581174025e00f5052d418d60ee6093103c381e1403da0221059e809b40162025503b6814c6146e043d84f282c7a04f3078700eb825840f0a0919049182484161e076b03b682764146e0d290075c2e9c0ee2026d05c340116116e078703b281de409ce077f00eb8137c0f0204f903b9824c40532016d04b08335c0e86077503b381d840f0a056702a8815a408860dcf03b583efc059609bb0491808a4045e026d067683594018a0cd1012a8096c11d2092704e8800c411e60e2b03c4809e404e60bbd05dc829cc01d60045062b403ce1f46003503c381d940ef20193027381dfc03ae04df03c0813e40f06077b009481df40ee60931014c805b412c20cd703a281d8c0eee076903c2825dc084a00f3058c81dc403f20221013680954146e043d058782cf4015600a7005681e240eda05810547410f60f0e01f903b98159c0ad2076b07a58248c0eda043d059e403ce006a078303bd804a40efa077903b181d140ed2077704bb8109411720fa303c381d94032604e703bf8075c09be0781027c81e14092e0773049880a6402da076103a18304c183a077505fa82fa412c20cd703b380cd4089600d905338284414260a1f01c6800c4005e0c25058783a1c0f1205810739811fc08f60aa705b38273c138a09e50505811740a620635031e819540ed60fcf04cf803cc185e0ba7046f829a417ae02670689829cc06c60017060043a1e0ee60787074382d2603da0b3c8587c1e141232092105a481db2071b078703bf8075c0ee6093103c180a6402da096103c28415c212a1055012a803140f120919071540cd611720787014c81d9419ae074303ba81d9c0ec2077902b3815a40ed60fbf0491808a4199a0335001e81db20327003503c181dec0252077d03bc81e14092e011507d181dcc12620787014c805b412c20765066b81d8c0eee038d00c981dfc1e160163077e838d4161e04450669833ac190b097d066f4064e0ef2049703b28335c0e8a076303bb81da403260977020580b3419920cdf067580c1a03270779024b81dcc12620787014c81d9419ae074303ba81d9c0ec202b50212826040eda0447058580c1c1242056702b481dbc05aa076b00ec8372c1cca0193006240e36006a078303bd804a40efa077903c28125c022a0fa303b9824c40f0e029900b6825840eca0cd701c681dfc1e1601d700b1825b4161e0e3502228111c19a6041304be8109c0f020cdf03b8832141ae1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x76103a18304c183a0961066b81d9c0f020d07017182cdc171e042b074b83b5c081a04af02418346c0efa078900c3836fc20a2076d0018800bc184a0d210570826c418620c2f029a8309c17ae099d060f82f7c182e0c050468808fc168a0106807ac1dbc0eca0779027381dcc1262077b04b08335c0f0e074303ba81d9c0ec2056702b481dac1746) (ReplayFast.packedGroup 0 0x63e0ede01d903b281de409ce0773049880a640eea0bf505f482f8417b2))))
def a1 : List (Nat × Nat) := [(4,0x3e01c00cc06002700e005102400e0030010), (34,0x7c03a41b20d0067830012008503e81c00c204d02400e0030010), (117,0x7e03e016c09004001f40f207403601600ae0550268104070010), (121,0x7c03c41c00d5066030016a0a0048021c0fa05002400e0030010), (122,0x7c03c41d20d506603001680a004801f40b805002400e0030010), (199,0x7c03c41d00e006a83301840c005a028814009c049024011408704201f40f206102e01580a004d02400e0030010), (316,0x1f00e8067826412008804001f40e005802b81540a204d02080e0062010), (345,0x3fc1ec0ee06f036c1a00cf06302f80fc04e), (347,0xb5215409a03d81d00d9068032417c0af04c824011e08804281f80fa079038017009c03c01c00d803c010), (379,0x1fe0f6077036c1a00cf06302f80fc04e), (410,0x1f00f1074829c12008703e81840aa04802080e0030010), (431,0x8003fc1fc0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06b83501a60d0066032c1940c8063831007a), (542,0x3c41d80e8067832415e070), (558,0x2680b404801f40f203c01c00a4028010), (664,0x3f41e20e8067832415e070), (794,0x1f00e8067832418009004001fc0fa07403801b00b805802b80e0060010), (1289,0x4d013209504802140fa07901e00e0052010), (1444,0xf806002000fe07903a01600ae04101f00f0070030), (1602,0x6c031416e0a004c822010a018), (1859,0x1f00c0053824010e08003f81d00b005701e00e0060010)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e700fd8309401aa014903b880b3c07b606470122814bc061202dd061782f5c17be08c1046f80294133e076d050780adc08f9052f81d280ea40ede076b0477801da048b092506348230414b6006d05ef82514048a09f3052482f5c0c4a09990617403ae0ef60919049181714057e076b006c8276413be0343017e83592008b076503bc8137c0f02078703c180a6402da07850227815a4008a0cab03be401d6006a078703c1803d40efe016307d18075c01e60009008a81dcc0532077b00b6825840eca0cd703bc81e140a5e007503c081b540efa048302228104c12fa05c5066f80e3c01d50acd8136808820dab078703c18058c03ae0773049880a640eca0d0100bd81dc403420cdf00d480b2c12f60a130660827a40752034281c7c1e1409060635066a81e2200eb0fa3001a81dec12c2078300b68045401e600f503bf814bc12da000903b981d9419ae077903c2819e40efa06d50224810a40372007501c78370c099e0b0a803ac1e1c0f06016300eb81dcc1262029903b081d8c0e8a07430609830740eca026b01368098404be0dff0580808840192003100178309400ea0771066f8351407520acb850981daa00eb077503b381ddc0ed20765003f8028c11820bdf05eb830bc05be0b0b018381dbc059e00748460c2fd41b4d038f801a81d9419ae0fa303bd825840f06016d008a803cc01ea077f029781de400120785033c81df40daa044503c38058c03ae08b703b9824c405320ba7051b80e3c0ee20cdf06a280ea4059602cf06e38330413ca022d03b683314044205ef06e240e3e006a077307d181dec12c200f503bf81e1c174e0783014c8075c1262016d012d8092c0eca00090079804540a5e078503bc8335c0cf2077d00dc81b540892042d00b1822dc0e86077503b381d841ade0789032a80e3c05ce02df0266813240ca2064d02c181614015a076d006482cf407c601ab0093807a411be0dff0580800c4005e0c71053980924000e073180778047a071f003503c281d940ef20cd707d181dec12c2078300b68045401e600f503bf814bc0cf2077d000481e1c03ae0163014c835bc146e06d5022281dcc12620b0b018180c1c059e0dc704f2827a40eda03bb01c7837120373078703c18058c03ae029903bd805b412c20cd703ba81d9c0f0a090d048c8248c124205c503b581db401aa09b9069481dc41ade0789058e82e9c04da026307df808840216094f00dc807a401de0c82836ac1e1c0f06016300eb81dcc1262029903bd805b40ec2076303a281d0c18260c1d04b081ddc0eea0bf503b381da40eca07850209825f41d5a0cdf0183800c4005e0771016f83094185e0bd705ef82f9c17f20beb05f6817141ade10a903c482fc4133a052d06028028c01920b3d0130807f4174e06550535819440c9a058301f1419e609060cd282e2c1e1c0f06016300eb824c40532077b00b6825840f0a090d048c824841cfa0ba903b6806b404620263058e806840442025b013881e220a5f077903c28113c1c6900f58079825b40012011507d1800d40f0e0783014c81dec02da0765066b81d8c0ef2078502738102c165e02cd066f80c1c0ee200f503c0835c419d601610015807e4135604c30222811240906077d00bd8039c159904c383c081dcc0f0e077902278159c0aa20569022681dac1e960f0703b6811ce13ca03b182c380d5a01eb0035008a81d9419ae07790273803cc059a0cdf03b880c1c06020b2f0205825b4116e000907d181dcc1262078703c180a640ef6016d04b081d0c0e8a077503b381d8c0ec2077703b481e1405be00f5022281124090604c50266813240852077d0134811cc02c60d6f03c480ec409860ba70135809841bfe0b010064800c4005e00a700568028c14e6076d04f28160c06ae000b015e4130e126206550535819340ca2073102b98160c167a0d1d01f1807a41bc209ef02d78357a0763093103bd825840f0a09090486824641246092103b581db407620b1d03b782e9c1752025f00a2801ca08e70773049881dec0f06016d04b0812e4097a062f012a8147c04c2025f04708281c098600c900558029c015a0789023981db20987077303a181d840eca09090491824840ed6076d01d881dbc00e6007700338130c0062002f05c64130e0ee60b030746802b40f12047382c18191a04d301d700ed812e201eb0035008a81d9419ae07790273803cc059a0cdf03b880c1c081608b7000483e8c0ee6093103c381e0c0532077b00b6825840e86077503b381d840eee076903c28113c0ace0569007a838d4089a076b02628248c097204bd00ed816e40b8a0ff306728147c04ba026d01308251411c20ccf011180314019208f300fa807a40062002f00518296a01e70009008a83e8c006a0773049881e1c0f06029903bd805b412c20765066b81d0c0e8a077503b381d8c0ec2077703b481de40f0a0977045c803cc0efe01d700b18091c09be07810134811cc0efa017b065580684035601ad011b809ac0442025b04a78079c210a090d0469823441da200c900178249c213d047383c381e0c0efe016300eb81d8c0e8a076903bb825dc0ee6029903bd805b412c2077903c28120c084a044b006c8299c143e02bf031a81e240b020aa7032a82e9c071b026b01368099c06570e1900d040afe0f0a0919049080ae6163e076c8134c1e1c0f06077f00b18075c11720773049880a640ef6016d04b081d9419ae074303ba81d9c0ec2077902278159c0ad2076b078183fd4192e09230018800bc0452022f0118809b402ee00c907e18096c124e0d0c8123c1e1c0f06077f00b181d8c0e8a076903bb825dc0eca0cd703bc83c2c0906077d00c781e041a02077101708354419bd018f83b181d140ed2077704bb81d941aa60d068079c1d8c0e8a076903bb825dc0ee6093103c381e0c0532077b00b681d9419ae07790273803cc0ede01d9007a8063c02c2019303be805ec1a0201a103b8806a419be0bb3016a83fa40ed50193824183812031f077b03c1805b40ec6074503b481ddc12ee00f3007a8063c0f0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa1b05fc82f7c168e0beb05eb834c417da0c2f046a82664160e0bf0806ac1d9409be078103c381e0c0efe016300eb81dcc1262029903bd805b40ec2076303a281d0c18260c1d04b081dd40ece077703b481e140efa0483007580e3c0c6a0ba703c4809ac04da0261012f8099c0b020dff00d080884019200310017805dc03020e1900a9807e403e6) (ReplayFast.packedGroup 1 0x245846082f7a01d7076d03b381da418560bd505ee81dc412da077703ba82fd40ef60765018480ea40a5e076b00db84134072e036f01b88300c180a))))
def a2 : List (Nat × Nat) := [(34,0x7c03a41c00d9060024010a07d03a01c00a004d02400e0030010), (58,0x3e01c00d8066030013807002400e0030010), (106,0x7c03a01c00d906a03301920c0050027012008804281f40e005002700e0030010), (117,0x2d485302680fd07b03c41d40e6066032417c0ae050025812809004402140f207403601a40c205002780f007403801b0078030010), (121,0x3e01c00cc060027010807002400e0030010), (122,0x3e01c00d5066030013807002400e0030010), (199,0x3601ae0d406482801380900440210030010), (201,0x7883a01b00cf064822010e048), (220,0xf8074038019809904802140fa07002a814009e04802080e0062010), (290,0x611061016808403a), (291,0x1f00f107003601a80cc050027012008404001d00b805002400e0030010), (308,0x6c03541a40c404a01f40f2075), (348,0x1e20ec074033c1920b004801c005c010), (351,0xec074033c1920900380104062010), (405,0x1780b005501f00e006a02000f207403081700b005702a8140088038), (454,0x5f41f00e006a02000f207403081700b005702a8140088038), (455,0x1fa0f8074033c1920c004802000fa07403801b00b805802b80e0060010), (472,0x78833c17c0b005782a811c02e), (569,0x3c419e0be05782a811c02e), (609,0x1f00f107483601ac0c406002f8154090047022010c06102400e006e010), (663,0x2680b905b826412007401e00e0064010), (828,0x7883a01ae0cf0648264110048), (920,0x14e06701b80d6050027813408c00e), (1120,0x639061016808403a), (1381,0x4d015009904a824010a07d03c80f0070010), (1382,0xbe83e010007903b01d00b0038)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74503b181ddc0ed204e7003a825dc116e040b01668084c089a062503be804a41f4a0321085881dbc126608ef06e583344028a0e7c8090c00241f46003503c381e0c0532077b00b681d9419ae068903a281d8c0eee076903bc81e140e1a06b7036581c040efe04e7003a825dc116e040b0166827cc0df6044502248125c0906077d01f681a7421620cdf018080c1c0ede06b503b8807642102076f03b280ed40ed608ef03c3807640e06093303bd81df4175606d7036c81a4c0d8a077f027381bac0dc20783014c81c6402da06ed037b81d840ec6074503a18304c183a096103ba81d9c0eee0769036981c340d6e0699037281e04085a02eb026281334099202df036381a540dbe04b9025e81c240de6062f028f8281c0e260255047081c4404d6026d012f809941fd200770033801a411820bdf05eb804840e2a0789032f819440c9a058302c280f3c07d206d48090c060c14da019d00db806d411c60c25000e830bc18ee08e700778048207db077903c281d940efe04e7066b81d8c0e8a076903bb825dc08160445024181df40dae0497022481bec042602cd0597837d41f460783014c81b2c0e020321018580c44060a0dcd050580fb402c2017b00738133c1c060f0706b8806cc144602e900aa816b403da065f03c440fb60e06076503bf8139c06160305019081a6c0ef60bab036c81a4c0d8a06eb037081e0c0532071900b681bb40dee068904b081b4c0d3206e503c0810b408520ee3017581314099a04c9036381ad40ee20695036f812e4097a07090379818bc0a3e0a07050281c4c0e2205c703b7824cc04aa026b00ce8060c0e2a0789032f819440c9a058302c280fb4079e06d5835481db40dfa06d482e3c1a6c0db20719037681e0c0dee077703b48171c0b720925050d8060c03de094500ce815c4051a057302bb835e40ed90a0b80ec8076c156e076e84f9c00d40eca0779066b81dfc0ec6074503b481ddc00ea0977010980b34081608b70273800241f46078703c180a640ef6016d04b081e140d96070102278159c0aa2055902b481b6c089a076b031281b5c0efa0f07021681b1c13e610b1066f80c1c0ede07710262813340992093300ec823bc097204bd03178147c140e0255012e809b419a20a6d048f81e240eda065f02c18194213e7078303bd804a4175606f9034981b140dd6077f037081e1c0532071900b681bb40dee068903b281b4c0e1a06b7034c80c840616069b018283b8c05d604c5026681324099e06b503b881a540dbe0269025c812f40dca070303178147c140e071304928060c03de0fad00ce424960e2206f3038481ddc0ed2071503c48197c0ca2064d02c1816141abe03ed01e781aa40eda06fd02dc81b560d7e06bb074a83a420c4b0df503c181e1c0eca078502108109c2046078103c48058402fa01ed07298337406420235066f80c1c02aa002b03b84084e13b209df074d401d6006a076503bc8139c00120df507d181e1c0f06029903bd805b419ae0785003a8064c0efa01290109842c4210e076f03b8807642102078703b28335c0ef204e7085881dbc03b20933084381dc41172077b04b081d0c0e8a077503b381d8c0ec2077703b481e041a0e02e3059b82e3c085602d501da81034095e076b02698346c1fd201fd03c4808b4021e025f01118041c1686025b00db806d411a200ef011c829920427078303bd81de40eca0cd702738064c0efa012903c380a6402da0769019080c2c042605a100b08380c1a0201a903b8837c405c2030502e2c0b5405a2102503b7416860f06077b009481d940ef204e700b68335c0f0202e305c783a4c081a02d5016883b5c0ede0187049980674207601a90489801ca04270765018580c840f06077b0094822e40ef204e703c380a6402da0cd703a181dd40ece076100ec8076c0ede09fb01688168416a6030507498084c0ed6098903c08066c036a044900bd806b4081a103b05a18234420ed0075801a81d940ef204e7000483e8c0f0e0783014c81dec02da0cd703c28113c0ace056903b5801d4025205c508588421c0ede077104998076419560781068380b8c085602d5072883fa403fa103082e2c1e1c0f06029903b28335c0ef203210185816840ede01d9065581e04085602b682d0c1d9409ce078303c380b441d260fa903c081dc4071f0e450708401d6006a077903c28159c0ed605690227800241bea0fa303c381e0c0532077b00b6825840eca0cd703be8109400ea047f019080c2c071e02b7049883fd41ca6026d03c4838ac04a9047f83b281de409ce0cd7022781df4084a044d02b381dac0ad20787014c81d0c0eea076703b0842c4210e076f03b8824cc11de047f008a8247c006e0d6700288058400f6078107f4814de05aa0d06823fc10940eca04e703c381d8c132e02db01838370405aa016106e540e3e1f46003503bc81dec0eca0cd7000481df400ea04e703c28113c084a044d02068159c0ed6056906fa81e1c0f06029900b6825840e8a077503b181d840642030b018880454123e02b700b083fd41ca602370114808c40f12019f07e1804240cbe102302c08060413ba0481022b83e6a056f076503bc8139c19ae044d03c381e0405c60e93016a80b44095e0e5103b78346c12660fe903c4808b4037301f10111404560efa074503b181db40b0e00f5815a811ec08fe0a0b0079c267c01d703bd006ac26fc06ad007583c2815a4089e07650273837d40f0e0783014c8076403b6076f01d6827ec05a210b101c083a4c064209d903c08394c008b102303c4400261f46003503c381e0c0532077b00b681d840ec6074503a18304c183a096103b28335c0eea076703bb81da40ef2078503b9824c4022a00090079825b401ea077f00eb8058c00ea04df03c08011401aa01b90680805ec1956077100d083b44035201ab00d6808dc04d6003100178032404420ba7012d8309404e601fb01c78092c124e0789032a80f6c0c9a064f02b98160c0af60f07015b80b7401d6097d017e8284c089605a106f840ade185e053705eb823840489) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x783014c81dec02da012103b28002406420fa503be80c44028a0fbf0136808cc0452056703b58113c02c601d706fa8258419ae074303ba81d9c0ec20777045c8393c084a0c9903c0804541ca6091f03c48013c1c560a9c80a2c3e8c0242003503c181e1c0532077903c2815a41f7e023101148159c0ed6044f00b18075c0012077b00b681d9419ae) (ReplayFast.packedGroup 0 0x99f078703bc81e140ad2))))
def a3 : List (Nat × Nat) := [(4,0x1f00e0066030013807002400e0030010), (34,0x1e20ec068033c1820b004801f80e0010), (58,0x3e01c00d5066027010e07002400e0030010), (106,0x3b817c0bb05802bc11c02e), (117,0x3b81820bb05802bc11c02e), (121,0x3b81b40c105802bc13c09c049023811402e), (122,0x1dc0d006783181820b00578278138092045021c09c02e), (138,0x78834018c0c10580278138090043813805c010), (144,0x1f00e006602700e005402400e0030010), (162,0x3e01d20e006a833013807002400e0030010), (220,0x17807c03dc10007f03c81d00d0038), (265,0x1da0d50648264110085), (347,0xf806a834018c0b8048021c10007d03a01a00ac04801c00a4030010), (455,0x7c038010007903401840ae05002780e006e020), (502,0xfc06e01d00e0066030414209c04802180f207002a0120030010), (575,0x1f00f107483541820b0050027012008703e81d00c204e02400e0030010), (615,0x1f00e9070033014209c048021c0fa07002400e0030010), (667,0xd706a8324140099044021c030015), (720,0xe807003541980b8048021c10007d03a015809e04801c0080030010), (738,0x2680d504c825412007d03c80e0052010), (1285,0xbc05c026412008503e81e40ea010)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78700908058c1f4601d7000480a6402da096103b28335c0ef203e901d380e7c0ee20d01037240fa60eca04df078681dbc12660df503c381e0c0532074503b481e14141e0d7706a2825ec12f20a1303b88097c1ade025503c4828dc13fa066704f080ffc13e20d5481cfc3e8c006a0765066b801d403d2000903bc8137c1e1a076f049981e0c0ef600b903be804a4028a078700908058c03ae0df5014c805b412c2074503b481e14076a03a703b581dc41ade0789032f81c940342018701cf825ec12f20a1301168097c04420255012d807f4146e09fd0125827841aaa09f1032640e7e1f46003503c1800241bea012100a2802e40efa0765066b801d403d20779026f83c34076a076b01d381dc40ef6012903c38058c02da01d7014c835bc0f120785032f81c94073e06a5036b81b4c0d320307016f80bac07d1072583b7824cc0ef6012903c38058c03ae029900b6825840e86077503b381d840f0a0237013583efc04aa01b504f940fa60ede0771069981e0c0252016d03c380a641ade08ef049981ac40db20bab037681bdc0ec2076303a281d0c18260c1d04b081dd40ece077703b4806841602018500c380fa404aa025f07f4801dc11c600670390c30941182057b86ab830ba07d30695034981e241a060785032f81c540ee206b5034e81bec0dd2070306fa81c640d12078703a281d8c0eee076903bc81c340d6e068f036581c04146e09fd058e829ac0b5a06a903b681c440ae6058502bd83a5419f60037037e840540d760d0500fe81c240c9a03bf01f48267c164206bf066181b140892042d026281b1c0dbe06870371834740a130509025f40f3e079e03f881cfc1e0c0ef6012903c38058c02da01d7014c835bc0f12076f0499825840e86077503b381d840f0a0fa5078d806d404d60a4880f4c01d412da003503c181dec0172077d0094805140f0e012100b183e8c03ae000906fa80a6402da096103b28335c0eee076903c280c8406160f1b00d4808dc04d602210507829b403d2078106808415403f6077103c48197c07860a9d03b7824cc11de0255003b828dc13fa0b1d02d680fec0eda057b039081c94209a039e854ec0f0c0cbe096104fd826ec07f60ba70396828dc1d4e0ab706b1816b214db02cb0509810461266076e80f4c00d40eca0779026f8335c00120df500a2801d406160a0f07d181e1c0172077d03c180a640ef6016d009080c841f4a016300eb83c6c046e022104a7809ac035a01a70188804a412c2074303ba81d9c0ec20785018280b9c0ee20d6f00fe807a40f120411032f81dbc12660a49812a827ce146e0b1d02d681db40b0a09f28507c2d6c0ed509f3811b8088403d201ad00d3823bc123e003706968018c00ba090500038421208230df504dd8372413f6078503c48197c0efa01d706fa81dec12c2074303ba81d9c0ec2041105d38095415be03fb04858240c122e076d01e784214006e00070032410461376078503c48197c0efa0df503bd81d0c0e8a077503b381d8c0ec2077703b481de4146e0b1d0535816b40eda0ca1048f800dc0822044906b28132411aa064d084280f3c000e005c8208c15cc146e040f07408357a048f016d078d809ac12c20b13082d8111200eb003503c181dec0172077d0094805140f0e012100b183e8c03ae000906fa80a6402da0765066b81d140ec6077703b481de40f0a0977003a81044048e04df03c0805ec1a0201a103b8808dc074e02e1011080c2403da0d4f03c4827ec124b065f069c410460ec6074503b481ddc12ee08b903c181dec0252078700b18075c0532016d04b081d9419ae074303ba81d9c0ec20779019080c2c1f4a0f1b00d2806b403620237064c80884129e041103c08340420aa01e700fd81dc41be20789084280b840786090d048980e64067208e781978014a0823076303a281da40eee097703b28335c0ef60779026f810ac1d260ecd02248353c082205c781698051a01730145001a81e1c0f06012100b183e8c03ae000906fa80a640ef6016d04b081d9419ae077903c28120c19a60b1303c0802e412da106f03c48415403da03210110809b4174e0255048d824cc0ede03ad0165826ec07fa038701848133e1356039106b8402e6006a076503bc81e1409060cd700a28334c0f02000906fa82c4c0f0e078300908058c1f4601d7014c81dec02da096103a181d140ec6076103bb81da412ee007502128112c01b20a67050f816ac20460b1f02c481e240eda017d082a807b4064202210147808cc04da027f00a382e9c176e08e9005c8113e11c60d3c80a2c00d40f0e078300908058c1f4601d7000480a640ef6016d04b081d9419ae077903c28159c0ad2076b07df808a404da014502678113c02520cab064b81e04030604df03c48091c1e1a08b703b783e240b8e08ef012a83344216a06d5848f81db2089f0fa30090800d40f060787014c81de40f0a056907df809b4045a022902b381dac089e016300eb800241bea077b00b6825840eca0cd703a181dd40ece076103bb81da40efa06d5045b8171c04aa0a13051b827f40cce05a902c3815d40eda0ce5048f8333c19ee08f903b780eb41d3d06d5801a81df4099e014507d1804840f060787014c81de40f0a056907df809b40466022902b381dac0aa2044f00b18075c00120df503bd805b412c20765066b81d0c0e8a077503b381d8c0ec2077703b4825dc11720e4f021283264149e0115036a8353c05a60147006b8171c04aa0a370333838ac15f605a902c483e3a022b02e1016d81dc4006e0114836ac1d94061203a703b8800dc0086076d0312c0ad415f904cf87d180484006a078303c380a640ef2078502b483efc04da022d0114808dc0ace076b02278058c03ae000906fa81dec02da096103b28335c0e86074503ba81d9c0ec6076103bb81da40642030b07d28067c0efa04cf04bb822dc0b8e02550509828dc0cce0e2b02d481e240b0e057500be81db419ca0781048f8332419ee0e8103b74171e0ed60765066b81d0c0eea076703b08242c1c2904cf801a8133c1f45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x765066b81dec0eea076103bc80584032a019703c080314199200cd0088810341f91000987d1800d40ef6096103c381d940f0a078300b680a6400120df500908075c02c600b903be804a403d2007503c0805ec1a0201a103b8808dc04d603a70110807b40f12065f01e180fdc1a7209fd05d3401d603d20075001a81e0c0ef600b903be804a4028a) (ReplayFast.packedGroup 1 0x1218205825dc11720fa9068380b8c0ee20033056a802e6018a02b5006683ad40ed9007583b981dac1246))))
def a4 : List (Nat × Nat) := [(4,0xf8070033013807002400e0030010), (58,0x7083541a00cf066030015009004001e40d806803081700b204801e00e0030010), (92,0x678300150090047822010e080034012008404101e00e006e03001480880400180090040014006), (138,0x1e20d0063030416009c04c825c12008702700a404e010), (144,0x3e01e20de06c035c1aa0d0067832418a0c206002d41500a204c8250124090045022010007d03a81a00c204e024010808203c01c00c005202200c004802000a), (291,0xf107403801b00d006603241820b0044021410007d03a01c00c20580278134090020), (487,0x8003fc1820bc058028008003f), (520,0xb404801f407a010), (551,0x2800b404001d008403c01800a804802000a), (615,0x35817e0b304b824010c010), (644,0x7e83d01b60d806a8348188094), (701,0xc705a9051027804401e), (739,0x2a80d405a826412a07402e01600aa044), (786,0x33c18c0af0530258110087), (874,0xae04800c4052010), (912,0x15fc1840a204f02700b404201d008803c01c), (1139,0x2500b7053821c0700300148098048008), (1170,0x7f83c41820bc05b82c0140099), (1287,0x7402e01600900440214050010), (1334,0x26809904a824010a07d03c80e0052010)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xccf07fa8088c14da08f90480823bc0f02076f023d81dc405ce048181d280c1208f7076f03c28159c0ed6056903c380a6c092204ef04b081d140ec6077703b4807f403de0789032e814a408f6077f07df82e9c0a8e0ce904ff814140c5e064d04cf811f613de0382823dc1e140cba092302488084c1d3609d107f6816a40eda0585015bc00dc014e006280ccc1dcc0ed6092303c380a6c12620779024881d9409de0cd703a281d8c0eee076904bb806641e1602b703b782e8c05aa0fe9011683fd40446078101ba80b8c08560e5102f781dc2056f077303c381d9405a20fa905858341c0ee2098104c381e0408b20ce107fa406660ee6076b049181e1c0536093103b281de409de077b04b08335c0e86077503b381d84064600c5011783fd4044607810215811340332017103bf80adc06ea02f903b883ea408bb0e6503b740dd60f0201fd00f783a3c0a52078880ccc1dcc0ed6092303b28335c0ef6077503b081de41e0600b9820683f3200b7003503bc81e140aa2002b07d181e1c0ee6029b04988002409220765027781dec12c20cd703a281d8c0eee076900ec8075c03aa01db03b781dfc05a200b904bb822dc081609bb01098113404d204b5074d8280c02ea09db04e88323c0706077105258339400b60307026283c1c094e0d7103938265c06e9005b83bf81dcc0ef2078502b381dac12460569024881d9419ae077b03a181dd40ece07610191814f4018a05a900668033c1f9a057302bb815e419a2019903b6838fc1202003f00038016a0173003503c383e8c03b2076f03b28075c0efe02d103b981de40f0a056703b58248c0ad2002b014d824c400120491027781dec12c20cd703ba81d841f520771005c80c1c1a0e098104c3826240f02044d00fc8103408b200c90144808bc1f9a0e1102888093c16ca039e822cc02ac014e00ad021fc1e240873076d00cac160c151d00b9801a81d9419ae07790004813bc0f0e0fa300ec81dbc03ae077f016883ea40ee208b900ed807540ee6078502b381dac12460569001580a6c1262049103bd825840e86074503ba81d9c0ec6076103bb81da4064603130062803340512011107e183334006e0043002081db413ca00b903c0807e4032a019907e581444049e039f032e8160c1fda054704e582c9407d303d301ad40e7e0f12018b013cc02ac05010199820683fac203500b98088822e4039e01db00ea8075c09220961021581134081a0fcb0288812ec0942049f06728267c128a09c1046f83224190e08f10624400ae1f46003503c381dcc0536078503bc8002409220765027781dec12c20cd703a281d8c0eee076903be800ac0172044506698064c0f02097702058104c0efe017100af804ac0f1206350486809e4057e0a3705d4404ae0cba0b70805cc00ac006a076503bc8002409de0cd703c283e8c0ace056900cc804ac0172036985d1825e41f2d00b987d1800d40012002b03c2806640256096d03bc815a40efa078703b980a6c1262049103b2813bc0ef60961066b82c2c05960cdf005c81dfc02e20e3501aa81e041ae20ff504d6809b40a86066505d340d560922052702108150c0a8a059b03328120403ef0a05028e402e60eca0cd703bc813bc05960cdf03b882c2c12da08b702b48159c0ee6049103c381d8c08160b2f005c81e041ae20b2907fa826b413560ced0261802ac0a86065d03c4404ae116e077303bc81e140ace076b0491815a40efa0787014d824c409220765027781dec12c20cd703ba81d9c0ec20323006282cd4019a022f00888098408160413021c83f0c19a20ff5010d8088c0efe08ef047981e0402e2016305d381dbc0a4e025b0083804240cca09ff04b2804ac12ae0547063f818bc03ee0f81055b406660ee6077902b381dac1246056903be81e1c05360931024881d9409de0cd703a281d8c0eee076904bb807a4045a022f006280c8c1e16019901708337c161602b5816a811720333077902b48159c0eca04ef066b81dc40332107e80f4c1e1c1fea022303c08149c1d1e05ef00fe81dc20057003503be81e140ef20009024881d9409de0cd703c381d140ec6077703b483e8c03ae077f001580486088a007580c982e620057003503c383e8c03b2076f03b28075c0efe02d100ed807540efa0773014d824c40f0a077900048124409de077b04b08335c0e86074503ba81d9c0ec6076103bb81da40ace056903b58248c00ea00b903c08048416160cdf03b8807e40056019904bb835c4165208b704dd8102c1aca09ad0134812d413b608d502a1805d40706065d02cd8292c0f12047d0672802ac08b200c9006980444011a0109001f8406a0333077303b58248c0efa0779024881d9419ae074303ba81d9c0ec208b9021280b6c1302098700cc800dc014e0cb30666406660efa074503b181db413ca058701ac80d5408f609f100c8c1494133d012183b981de40f0a056703b58248c0ad2076f03b281dfc05a2077d0248813bc19ae074503b181ddc0ed20323018980314019a012104bb826ec0816021306b2812d413b609d1029e82b64070605a901b4815d419c9012183b581df40f0a0779024881d9409de0cd703a181dd40ece0761045c810941f520ccd03b8800dc0086076d04f28161c056a0b8307fb402e60ee6077902b381dac1246056903b280b440efa049102778335c0e86074503ba81d9c0ec6076103bb81da40a4e0cc90205825dc11720fa9068380b8c0ee20323005c810fa00eb077303bc8159c0ed6092302b481e1c03b2076f03b28075c0efe02d100ed81df4053609310248813bc0ef60961066b81dd40ec2016d003a804840f02019505858337c0ee201f90708800ac0452022f0118808d41f8600c500c88066402aa0107021384072032b076503bf80b440ee604ef03c381d140ec6077703b4800cc0a7e00c5025a808bc08160e1104bb805161f5207708090c1dcc0ef2056703b58248c0ad2078700ec81dbc0eca01d703bf80b440efa029b04988124409de0cd703a181d140eea076703b181d840eee07690293804841991) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x76b049181e1c0536093103bd81d0c0eea076703b08032419da00cd0067809841fca0ff501118333c0f020901016f811ea0987078500558029c0f120fed03b64129e1f46003503c2800240056077902b3815a400b60199045b81dcc0ed6092303c380a6c1262076502778335c0ef6074303ba81d9c0ec20323018980314019a022f00678034404c2) (ReplayFast.packedGroup 1 0x511805681e240eda09e502c18130c1396050581ad8010c152d047b87d1800d40f0a0009001581de40ace0569002d80664137607650165813bc094e0cd70585822dc0ee6))))
def a5 : List (Nat × Nat) := [(21,0x1f00cc06002700e004e02400e0030010), (45,0x3e01d20cc06002700ea07002400e0030010), (58,0xf107403601aa0cf06483141840a20490228110048), (92,0xa083541980c906282a011006c034017009e04d02401080700300148060024010), (144,0xf107403601aa0d006783241840a20490228110048), (149,0x3fc1e20e8070834019e070), (162,0x1b00b504c825012008804380d8030010), (200,0x70837c19e0ba04f027012408a), (202,0x3fc1e20be057829811c02e), (204,0xf807883841980c0054027012008403e81d00d004f02400e0030010), (244,0x17807c038419e0c904c824010e08003a01a0070010), (251,0x3f01ba0d4066032c13805c), (316,0x17e07f02000fe07a03b0178082037), (346,0x9a035416809904a82400fa07901e00e0052010), (347,0x12e05701b808203701800bc054029), (426,0x1e20e907083601ae0d406783301920a004e01800b804e), (436,0x3e01b00c005a02a0140099048022010a06802400e0030010), (442,0x1c20c904c824010e07903b815806e010), (463,0x5f81fc09004001e80ec057027810406e010), (500,0x7f83b81760b005782a814c02e), (540,0x7f83c417c0a6048023805c010), (543,0x7882f814c09004701f805c010), (556,0x78829812008e02080fc06e010), (558,0x5041680a804802200f2074034012008403c01c00c005202200c004802000a), (573,0xf807483301800b504e01c009003e01c00dc030010), (574,0x7a02fc1780bb05a8290128034), (576,0x6c02dc16a09904b0250110018), (595,0x3e01d20cc060028413807002400e0030010), (609,0x1d80e106802c012007002080fc06e010), (642,0x77039817c0b605802bc1540a805100dc05c029), (648,0x7883981c20d005b02a014409003f01c008203f01b80b8052010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54300b08328a0057078703b7807641266077902b381dac0ad2067103b280c7c092204ef066b81dec0eea0761069d81dc4005601e90114808b41fd202d500a8824341f8501e983c383fd406ea022280a8c1d940ef204ef03bd8258419ae0787068380c1c0f02098907fa811340462040d07e583fec00b7017502a0400ae0f0e01d9049981de40ad2067103b280c7c092204ef04b081df408fe01e902a0809b402ea050f012a40096006a078503bc8002409220765027783e8c0ef60961066b81e1c0e86077503b381d840ee60931014d800ac00b60447022280094116e096d02058104c12fa077f00eb805c402a2051100668033c01a20111013083f2c174e025b04898241411a60a3703328092c154e05a50511811dc13ca09e9078381db4196a076b0668806dc036a052703b880b9c060a052f04b5824ac0a7a00b1005981e240a520c90829ec018c00be00390006829cc04860a648293c1db4016a0525801b8018a0a23077303b28031401920323005a8144202a3017104b08243412320fcb013182e9c016f0a37033281692016b078500558029c0f12076d0057c197400930583055340096006a076503bc8002409de0cd703c28124400b604450223800ac1f46078703b980a6c1262077b04b081d0c0e8a077503b381d8c0ec2077703b4825dc11720f5d04c48262c0f02002503b88013402a2076f01b58248c11de00b503bf83c2c1a9e017105338057c01b20323018282504018a0f4701d480334045e00d100a780984036a02210039814bc02960c9905d38096c03da0015000b804bc00a60665049581e2418c20aa70539801240b06000d005783d9a016b003503b28335c00b607790004813bc0f0a0491022381d8c0e8a076903bb825dc1316002503b880dac1f46078700158111413120f5d03c0805440ede07730498802d4016e02d5006883fa206d7076b00ccc0ea4167500b7801a81d94016a02d503bc8002409de0cd703c28124400b604450258810241f460787001581d8c0e8a076903bb825dc088e098907ae81e04004a077100a881dbc009a098b04c281dcc0536093103bd80dac1766076b00cc806dc124601b5047783fa4018a00c90474802dc0cba03db0553815241abe0b2501b6c18fc050f036d01cb402de050e029b0498825840e86077503b381d840f12018b005b802c403da076d04f282a3c06ba058b047f80a0c0a4e0c4a81b5c1dcc0ed20323017c8352c018900b5801a81d940ef2000902778335c0f0a0491002d8111408120fa303c3800ac0ec6074503b481ddc12ee044704c483d740f02002503b8805440ede004d04c5826140ee6029b049881dec12c2074303ba81d9c0ec20cdf018280c8c062603a903b580664036e092300da823bc018a01ab0144803440a5e04a7029281e2406d6018b005b802c403da00b503b682794151e035d02c5823fc05060c490293c234c17710525832e82a9c1abe05e701b883fe2094f016d00b0804a4073f017b00d140dae0f0a078900c5807b41aba027f03b680724039f09e500b9c2e0c0b550151802681dcc0536093103bd825840eca0b0b07d480c8c05a202d303bf805c402be00d900a38053c02a200838062801be121a0fca8026c1d9403b201d703b78401c0efd0025801a81e1c0ef20765066b81e1400120491002d81d8c0e8a076903bb825dc1eba07810687813bc088e098b0350810bc0d8e0989034b826140d1a06e700c981b5c11720445037d81dec00560bab07d181dcc05360931036081b6c0dd60689036981c340d3206cb03808116403f206bb00378073c1fea022100b08057c0dea06e103bf81024081a06c3025381dbc004a069d018380b54095e04b1080b81b7c0dde054505b281994031a0789038981bc41ab206a703b682794009a0bb3035a8020c019200d107f4801cc02d308f901a24020e0f120717034881dbc1a6606b1038181c64126206b703478242412460073035180a1c0d06039f012081c42009b078703b980a6c1262076b00418248c0191002583b781d940ef204ef066b81e1409220445020481dcc088e098b04c2811641eba078104c4822e40f0e029b049880c8c06260b0301448034c019e00d101308020c004a03a9018282cec05aa0fe88012c1e1413d201f903b9811640536093104b081d0c0eea076703b081ddc0ed2036b032e839cc154e09d9051b8160c0b0a0d5f01a2809540eda094700db8248c009a01b500b9805a4011a008f00318009400ce0d188041c0344019a076f03b9824c40eca0cd703c381d0c0eea076703b081dac124608ef07f4801dc05aa030501dd8020c1c3a00528253c07e40f0a0773022c80a6c0ef6096103a181dd40ece076103bb81da40eca0b0b080480b440646031303b583ea4160601b70491806d4051200d300678044406d6065d05538160c0b0a0d5f03b68251c006e008d00478018c004a09290482823f41f96017300b48296a06d701f903b9811640f12018b0663835e40392076d00eac27941ab501cf83b981d940ef204ef066b808b4045e00c905818242406460f0b058580c1c1f56076e8037c1de40eca0cd703c2812441eba078100fc81dcc09de044704c58261408b20989045c811140536077503b381d840eee076900ec8075c03aa01cf03b781dfc161604090168810342012032307d481dac1606092301448034c019e01110253806d40a4a065d05538160c0b0a0d5f03b6800dc011e0063049480dac11fa0a5300374149603f2029b03bd825840e86077503b381d840f12039f0127808ec1f9608d106444129e051200cd03b58248c0ef20765066b81e1409220f5d03c0813bc088e098b04c2822e40ef6096103a181dd40ece076107e683334049e003701cf81db408f709e501b4c160c17060b4c802dc00ac006a076503bc8002409de0cd703c283e8c0ace0569002d80664094e03690165811ec0a230cdf03b840da60eca0cd701b4411ee094e0fa3001a81e140012002b03bc8159c0ad2005b00cc81dac0aa20773024881d9409de0cd703b480b2c19be047b00558029c0a21) (ReplayFast.packedGroup 2 0x76b0012800240ce20765018f837d415f6076f047781e1c1f4601d90499815a40aa20491027781dec12c20cd703a281d8c0eee07690015825dc081602cd010981134060e0cdf03b8805441e0e02df02648150c0a92016d02808143c15b2025504fa809b41f360375852681e2202a307850248816a40ace076b02b481e1c08420a61023881e040eda))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x77503b381d840efa047f03b68247c1ace015f00b180d540f01047f83c380764126607850338837d414c209dd051b82e1404aa078901368293208ef003503bc81e140ace) (ReplayFast.packedGroup 0 0xd560ad204ef04b08335c0e86))))
def a6 : List (Nat × Nat) := [(18,0xf8066030013807002400e0030010), (21,0x1f00f107483841aa0cc06082d016009c048021c10007d02400e0030010), (36,0x4001fe0f1074034015e070), (38,0x1b00b7048022010e07d03c81d4030010), (45,0x10007083601a00a003e81800ba04d), (55,0xa603300d805c0278134088031), (65,0x298140066030010006c02e013c09a04402080f0070020), (87,0x3fc1e20e8070834015e070), (90,0xe8070834012007002080fc06e010), (91,0x3f41e20e80708340160070), (168,0x2000f807603a41c20d8067832418e0b005002400e807001c00dc048010), (180,0x3a01600a90530220050025), (185,0x1e20ee07403401600af05302380e002e), (204,0x3a016e0a90530264110028), (231,0xf107703a01a00af05302380e002e), (234,0x3f81e20ee06002d815e0a604f023807c02e), (244,0x17807c0384192099048021c10007403400e006e010), (323,0x7b03cc17c0bb05b829812c036), (426,0x7c03c41d20e106a03301920c105a02a014009c04c824010007d03c81d00e005c02a813809a04802000f007003701a80a4030010), (436,0x1fe0f107403841600af05302380e002e), (437,0x7402dc14c0990480220050010), (438,0x1fe0f3077837c17c0bb05b829812c036), (442,0x5e01fc0f804802000f207403400dc06a010), (463,0x16004001840b805802b814009e020), (571,0x7c03a41aa0cc04e02000e004802000e0030010), (573,0xff07883a01c20af05302380e002e), (575,0xf8070833c1820af050024010007d03801b00d005c02000dc06a010), (595,0x16004001f40f206102b813c09a020), (648,0xa003a01c20d8068030012809004402000e003c01c00c0030010), (658,0x12e05701b807c03701800bc054029), (659,0x25c0e8070834015c09003801b808203701800a8052010), (670,0x12e05701f40f607203701980c804f02100f807403001780a805202200e0048014004)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34f83fc82134107e07d703c981d3402d60fbf078f808a4108e0ccf058a80aae123e080e803fc37440012048b0665827b41c420fa302b48263c058e0197071c83a6c13aa0b2f016681014089a07d903ca800940ab20551051c81c0400fe05a9023a839041e7a0a9901a881284097204bd0520828f40a0e0e1a803fc374409160ccb04f6838840ad2098f01638065c1c7202cd02b381fe41f2a081b0477824cc080a044d045b82134107e07d703c981d340f2a055902a88166c00fe082f026b819d40556091f067b8333c02c2007b0425801dc199202e702f483904069e03d5068a80e5c09aa036f070440aae131e0e9b04ea82cbc059a040503ec81e540aa209ed040780aac1e7a0ee301ea80d6c071605c9031bc267c0c37050707114172614d20a7f030d833920a3b056900b6804a41f5e0255013580674030e04d503238128414fe0ce4826bc18a40c5604b4803fc1b841ba2048b0665827b41c42098f01638065c1c720e9b04ea82cbc059a07f907ca8206c11de0933020281134116e083f03eb81e4c0e9a0795034781b2c00fe0ccf003d808a400ee0ff5011182934010e006b04258214c07760cc9032a80c141c8204c5025c812f40b9a0507051e8267c07a703d30534401fe165e02cd03fc83e54103608ef0499810140d8a07d903ca827b4091606db04c78243c123e080f015580ab41e7a042d003f82d3c0a2e05190283819d404aa099f01368097c07a60223003b80d6c010e0081019e401fe0d8e068b042381b5c101e06a7040d834cc0dfe069303fc823bc126606b1042681f640e0606f9035281c640d3606eb034481bdc0d82070d035b81a6402da0bab009483ebc0dda0cab038a8214c0dca0655068181c4c04aa026d012f8088c00ee05eb0043801fc01020085038481ad4077606bb034f82a5c0d2a0305031b813140e2206df033f4065e109a048b0152826141e9a084900b58411a004b0dd100048122c13da0e2104c780b1c0ad20567066583e8c03b201d70012824c4032e082303fa83d34124609850062803341fbd019787d1800241ba2048b06658263c13da02c707108076403ae00250498815a40ab20567051c83e54032e0895065782dfc0fca07a103aa81f8c100608b90152826140546098304c08248c10260f230062806ac019a022f013083334006e083701d280ed40b520d5f01b28179c073503b5841b80e94110e07a303f2822540ad20a39032a80ed408ba089300b0808741e3601fb00b780e640736046701e880d94133e0451067241176147205e901cc80e6c0c7a03d101b28135c133e0ce5022883d22076b016d07da804a4094e05e900ce808c6030e0e5c80cbc3e5403b601d70665810041e9a02d10134812d4130a09950501825dc006b099f04d9826dc005709f704f0400960916079503ec8212410360f4d07f882dda00130fa3001a81e140eca077903b481ddc0ec6074503c38335c001204ef001280c7c0af2019702b3815a40462002b03b5824c40536022f049183fd40f02034501d6829ea068b076b03b28335c0e86077503b381d8408b90197801a81e1400120025033881d94063e0df503bc8124409de0cd703c381ddc0ed20fa305898111c16be0aa702d28288c13b20a3505188286c032e029b014c80a4c07f20543032281e22032f076503bc813bc19ae0445022381e1c063e057903bd825840a3a093100cb81dfc1e16017105d383c3412fa026d012f81dbc0b920307066f80c04076a076b0477801dc0ee2077f03c3801ac068a06f583c081a0e03f2050180af80882068b094702804065e0eca04ef018f815e40ef6074503b181ddc0ed210b1020581dbc12ee019704c580d140ed5051d84a381e1c0eca0cd703bc813bc063e057903bd825840e8a076303bb81da415f603f901fa81dbc076a03a7049981dac0ee208ef00cb81dfc1e1605c900b8825b412fa025501838097c1356007706b8801ac0a0304c50266813240b5e05490261c281c0a3901978499813bc12c2040b04bb82624060e02d5080b83fa402da0151812f8095200570fa3001a81e1c0eca0cd703bc8002409de0025018f815e40e8a076303bb81da40f0a056702b481dac04620931014d800ac0ee203a7069d8337c1a8a050104bb400ae006a077903c28159c0ed60231049183e8c0f0e029b0498815a40eca0cd70004813bc004a031f02bc819c40922002b03bf83c2c116e0f0d03b78373c11de015f00b1833440f0205430114814a406e9002b801a81de40f0a056703b5808c412460fa303c380a6c1262056902a881d9419ae0009027780094063e05790338837d40922074503b181ddc0ed210b1001581dbc12ee08ef045b8102c059a0213066881134060e04c30114805440196021b07838065c0c6b04c902a1415e60eca01d900eb81dbc2162077e8118c00d40f0a00090012819c40eca031f06fa81de4092204ef03c381d140ec60fa3011880a640526054102a181e24140205458592811de13ea0f9a8118c00d40f0e0fa3001281e140012067103b280c7c1bea0afb03b7807641266077902b381dac0ad2049102778335c08ee0f0b011881dc4074e0cdf06a2814061426047f83c080d56045a0ff48118c00d40ef207850004812440eca04ef001280c7c08ee0f0b045b81dfc0ace076b0338837d415f6076f047781e1c1f4601d902b48335c04620cd1011483fd4149a0fbf03c082b3c0f11023181aa800d40ef207850004812440eca04ef001280c7c08ee0f0b04b683e8c0ef6077f00b88159c0ed6067106fa82bec0ede08ef03c3807641266056902a88258419ae074503b181ddc0ed2090d048f81db408fe023107e580364089a0f07029780c1c1426022d012f814020a5f01d90499815a40ab20491027781314099a04c9016f8150c0a920fbf0116809b400ee02550034801ac146e0ce90317816bc0a1f0a9902d4408c60f0e01d90499808c404c60501852680954216a078881aac3e8c006a077b023b81dfc02e20787001281e140012067103b280c7c1bea0afb03b7807641266077902b380d540ed5) (ReplayFast.packedGroup 2 0x8ef057283fa400a20077016a822f41192096900408000c00e2002100368235c0039037d8200828e405a2037d04d9826dc0f1e09e104fb818da06fb02d104bb8264c132a0305025c816e406fe037d06728278413820cbe803fc00941ba200090245827b41c42098f0163815a40ace0ccb07d181fe4032e0e39045b83e54103608ef01a7801fc1091))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xdd107a6826140802093102b48159c19960fb7049180314019a022f006883fd404460cbb066480df406ff0fbf071e40df60ace0fb707e083eec0ad20dd101be841041916) (ReplayFast.packedGroup 0 0x40f0207046b823941daa006d009480dbc169e03d582838267a06fb))))
def a7 : List (Nat × Nat) := [(4,0x7c033013807002400e0030010), (18,0x7c03c41d20e006c032418009e04e026412208003c81d40e004801c0080030010), (21,0x3b01760b505802a814808c), (26,0x1d80da05a82c014609e04e024811808a), (63,0x7c03c41d20e006c032418009e04e026412208003c81c009004001c0080030010), (168,0x9a83f010007d03a01b00b803c), (203,0xf807003341920c004c824411e08804381f40f20680240100070020), (259,0xbb04c81ec0f1070035419a0c906002dc13c09c049023011407703901980c2056027810407803801b00cc060022010007402a012), (280,0xf606b8324132087030817c0ac04f), (341,0xc00570100062029), (418,0x14105a02a012007903a01a009003c01c00c0030010), (423,0x1f00e00680300150091046022010007d03c81d00d005502401000700240100060020004), (426,0x9a83e010007903a01a00ae038), (446,0x7c03c41d20e006c03541a00cd064830016009e04e026411e08c045021010007d03c81d009004101c0080030010), (447,0x17807c038018408a043021010007d03c81a00aa038), (474,0x2f81780b004041fe0f807883a41c00d806a034019c0cd06483181840b5053027813809904b023011408704001f40f205402080e006c020), (489,0x3fc1f40bc05d82c815e0aa), (490,0x6e835419a0ba04f027012408a), (558,0x8083fc1e20e906c035c1a00cd06483181840b805b82d414c0a204f027012c0920460228098036), (571,0x4001fe0da06082ec16009c04c8248114040), (575,0x26a0f806b024010007903a01a0070010), (609,0x3f01f60dd06a033013805c), (619,0x8083f41b00d506202500fa054), (640,0x17807c02000f207603a015c0aa038), (647,0x4001e40f107603901a00c205802bc144070), (654,0x3fc1f80f807b03c41dc0e907003601ae0d506703241840be0510278138096049022810007d03c81d00d806102b013c09a04601e00e004000e), (663,0x2000f807883a41c20d7064831c1840b405802bc1440a004e026412e09204502000fa07903801b00b805501c00dc06a024), (674,0x8003fc1c20df06d030416009c04c8248114040), (700,0x1b00c1050024011007d03c81d4030010), (740,0x3fc1e20e9064830817c0bc05d82c81540a204f027012408a), (781,0x6d83601ae0d50668310128054), (794,0x10007083601ae0d0063828012e060), (795,0x6c035c1aa0cd06202e813c09c04a0248114054), (833,0x17807c02000f207402b8154070037), (890,0x5e01f00d604802000f207402a80e006e010)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d7043581a2c12420ce307b9805ec018a07150378806ac045e04a7078d8086c043a0e1103688146404a6024f00ec8076c03f606b3041881bbc08ca046705e081c4c0e1e06af040e81c14150a0399020b812ac06c6036701b2802cc0d8606df04cf81aac1abe06bb022981bfc0d9a06768106c210c12620871003f8075c1f7e016b011783c7c018a086b049082c54102100dd80048000410e6048f04c78215c0f3607df03e181d44150609ed016283a9419360fa3003f8037412ee08b701668065e1762041507bc838ec103900dd80048000410e6048f04c78215c0f3607df03e181d44150609ed016283a94058e09a307d18210c12620c9b0438801fc0e3206f70347826140546098304c080a94054e06a9040881a840dae068b049080314045e00d107df8022c2012081d00ec8088c1fea00dd03518065c20f202f900fec23e4068d0197843781b940e0607c30804820740d62087302a98156c0dc20697036481bac0d360689064d81be40db60a39042181e6c0ea2085703ef81b040e1a06b7034c81b2c0e020693018280ea41dbe06b5041881c5410ee0d3300fe8029c1a060d1b038481aec093e04a102518267c14360d5f036e8251413860a7f02b8811540dfe05a9038881b340caa071302e68065c0d8a04b5033f814640dd90197820b8107c08be06c3037781b440cf500dd83e184024103a03410477841e40609008b8066822e40f86085503ee81e640e9e07fd0666800dc106210070801400061f46007f00048263c1ba2048b00fa8000409f204df02738110c01160b75016281fb40eb6075903f5821840f5207ab04318213c114a0ca7044f8225c123209e304f3824c41f7e016b00eb8205c101202290116808bc04660f5b07a584264018a00c9041d825dc11d20031005280b84074a08b901848326405a6004f00a38344c11e608f10632803720117044302738137c09f2048b06e8801fc131e0ea5017d8065c109e08a506538225c1262008a80cbc122c1ba2007f04c7828e413da056702b480b1c1c42019704988083404e601d7010d808bc018a092306f68201c02d60fbc8139c374410ba0caf07ca838ba041b0931003f8263c054602a5072f803140356022f010d8075c112a08030443840f41e36016f80b781192032f048b06e8801fc131e084104248065c03ae0e39045b8359411f2034e80fac1f3c13da0b7501638268c1e9d000186e88002409160ccb07d1801fc131e000105ba83dbc058a0cbd03f681d6c109e08a50653825dc123209e304f383e54212e0817044b8058c1eb5000187d1801fc1d4a030f0000401fe053602990426400060012048b06e88263c1f460001042782294194e0931003f8225c011701d707df805ac045e0f1f00628223412420b15040b401fe194e08a5042781eac0eb607ed06e88122c1996098f020083d34000609770212826140856088d01638227c123209d304f18279c02c200c5040b83a64035604650012c14641e35000386e883d441d35000186e88002409160ccb07d1827b40ace05690710801fc126200010001800941f2a0e2f07f183efc02d6022f07de80312004b0931065783edc124600c5011780dfa0007000107d1801fc1262002506e880024091609ed07108263c058e056902b380a94130a02a304c1826041cbe00c5011783fd404460003078e83efc0eae07a503f38217c100e0e6504134000e1f46093102b38397c018a022f0066822e412e6056906e88000c1f7e075703d281f9c10be0807040a82274199a0037041c80e940bde008781cd8397409a6008581b1800761412099e8001c3e8c12620567072f8031404c2022f0066806ac117205690004828e41ba20ccb042d81e840eaa07e304018204c1e4608930666817ac006e0e5d041b80ed4074a05a9032280e6200030fa3003f824c4004a0dd100048122c13da0e2104c780b1c0ad20567066583d34130a037d072d801c400020fbf07d2808bc1c3e00c48000c3e8c0012098f02b3815a4091609ed06e880b1c1c420025003f80df41cb60071074d823e413aa0b2f016683e54116e096f04b883d34130a040104988156414720ccb000e80314019a022f0068809841fbe0ff50111801dc19160ba1072a83324085a0f410001800040fee02e702f7802140b520e7b015d8003c0fe5008582008135c0cea0255012c82584169e050704cf802060c420d168000c1d2c0ff6096901308261403ea0087004080214077603050262812f40a2e025504ae8257c18ea0a6500008002c1881001d87d180024131e056702b48122c13da0dd1016383884004a007f01be8396c00e20e9b047c82754165e02cd07ca825bc12e20f4d04c2810041262055106658243c12460e1f072f81fd408f20fd9000e81fdc0116022d0117809b400ee0b03012a80f5c1c4a0ce904cf8081e06de0a688045c01fc0aa20dd100048122c13da0e21066583d34131e02c704c28159c1c3e0569023c83f6412460fa3001280df412e20b2f072d801c4121e0e5f07ca81fd4003a07f7017383a6c11f202cd0200824c40ab20a390111817bc01160b0300688098400ee0255073d8135c0b51008b82b3801fc12460fa300048122c0aa20569001283744131e09ed016383d34130a0e2101be825c4165e0e5b00388243c1cbe0f9503fa800740fee0ccb070f811e41fb2022302f783fd405ce02cd0771810b4055a0921074d823e413aa096f04988156407ae008b02c18389c0a3a035b05a780e2c0a0e05c904cf4022e09160dd104c7827b4058e02ad07a6811e400e2098504988388414720e5707d7809cc169e025b028b8097c0cea0077073d816a2003b093106e8827b41c42001d0117809b416060255005583f82003b093106e8827b41c42022305268395c0b060e27000e80954011302610581401c602da0021828c82d3a003b0fc700448022c06790003824583744131e09ed016383d34130a093107108248c018a00cd0117803441fbe0051002783fd404460c8b05d083fa400ee08c904a8825a40102000307ea8083400e2002102f78081c0039) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x87303ef8215c0ea2079b03e18123c13da0c9b054180b1c058a068904d183a94041a06e104368037409d602d9026d80bfc05ea06e704378087412ee08b700cb408761a1e0697034981ba40d3606f9024781b6c10860931051c821c40f360751042b81f7c00fe0719037b81b04131e070d035b81b2c130a02a304c180a94054e06c90354820440d42) (ReplayFast.packedGroup 1 0x3760fd6086103d481eac109e0ca707b780b1412ee091904f3822dc080a0f95084b8426c1012082907888225a0003000904c783e8c0d1e06990380801fc0002))))
def a8 : List (Nat × Nat) := [(0,0x7c03a41c00c004e02440f207002400e0030010), (1,0x7803541920c004c823010a08003801a009003c01c0080030010), (14,0x37c1a60ba04f027012408a), (16,0x3c41aa0cd06482300ba04c), (18,0x2c00e006e835419a080030816009e020), (56,0x78835419a0c904601f40c205d), (63,0xe006002040fa079), (64,0x3fc1780bb05b82a80f6033), (66,0xdf06982dc16a0b304f027012408a), (67,0x1ec0d806b832418c0b805b82d414c09e04e026412c092045021c0ac036), (68,0x5f418008002080f8070020), (69,0x14106c03541900a8044021c0fa079034012007803801800bc030010), (110,0x7c03c01d20d806803341920c2060028814009c04c824411808a04401e40e004801c006002000a), (183,0xec068033418808c03e81840ba04c), (250,0x7003401920c004e026012208c04401c0030010), (254,0x2e01600a90530220050025), (259,0x3e817c0bc05d82dc154033)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c700cf8408c162a02a5015781f4c0f6e0977048f822dc199e091504808244404b6027b013b8017a01bf07cd00b281f3c0ad20559014c828e40f8207b30038813640f960e4903e98197c204605a903e3815cc0b060f1b03db808dc001e021b070880aec03b207bb04c08260c0f7203a301e183dda0033000100048122c131e09eb06e880b14063207cf02b483e8c064a07cd014c828e40f8207b303c680c9c1c4202c7000c81f2403ae016300b583c7c0f8e1023015281f4c12ee0e490202840a20033000100048122c131e09eb06e880b14063207cf02b4815640ace0fa3019281f3405320a3903e081ecc0f1a032701638268c1c4204010106801c4089a07b904c2824cc03b2102f04bb840ac169e0469045b81f1c0a2e0507078f8267c003207d3032f816a40b06102c800cc237c0f6a07b9047780764126607bf03d881e2c0e8e00190667801ec0452025d003b8088c149a025504b4807ac0f76095d04af80dbc14a9001984fa8237c0f8e07b9047780764126607bf03d881f040f16090f048f809540f6e026d012f826fc077a02230526801dc03d601e503dd80dbc00da0a690070828b401be045b062a803ec14a5000180048263c1f460001000c821cc0fbe085703a881e6c0f860843051c8123c13da0a83057a80a6c1ce605ab02d280b1c058a0871043b819d413460ea50316818a40c56034f043680b6409b602ff017a80bec10de01ed00be83e2c102202a302c580d44069a09770733822dc15ee0415041882a64096e0a4b01d040d3e10e20843014d824c40f360751042b81f7c131e016300b580d3c1ef6097704f08330c13720465023581ff408de0923077a40d3e10e20843015280a8c10d6081100c1802c41c6d02d983158210c0536093103cd81d4410ae07df04c780b6412ee02cd020a8135c0e720464816cc21dc10e2084304c082614054a02a30435820441b7a018300f6807c410de007f826981344093e0534800cc00040012098f06e88006400fe04ef03e7827b4173a0b74803fc37440012048b073c81114080a007f03a481e340f9e07b30129c27b41ead007f86e880024131e0af5018d81fb40eb607ab07b7825da00330dd100008002409160e7904c783e8c00fe01f507af8094c09f204df016c81fb40eb607ab042782294112e089f04988075c069e02c50545833bc1e1e091904e28273413c609e7040b820240776001904bb810141f2a0d650225820a405fa02f106dc834941eca00b30116820ec044201fb01cc806fe1452104c800cc213c005e0031040b833e40f5207ab03ad81d6418260c19024583d7c112e01d700b5824c41822086103f581fb41cf208b904c080a84130a09830152837640896088d05ea8101c08060f6105ee82f9417ee0b69045882fbc003200c9059e808bc019e014f00f98079c03f6021b00a5806dc025e0c0706eb822d411660bf305f68267417d60bf90601823ec00be01bf00e58107e0a9a041786048375418190019844b8075c02d6093103d4821840fd607590052802cc014e083b020b808cc029601470097829cc00320017018480e9410510417841d8225c03ae016b03d581ea410c207eb03ac81d6c0436022100db806d403ce01fb085280e64116a03a50414823bc21460af904ae8005c14c903bb844b8075c114a016b0427824c400fe00c500d5808bc029e0abb00cf83c6c1c32088d020380414076b044b01c5c11b408d1034f86e88122c1ebe02d9044b8075c114a016b0427824c409be089f03d581d6c0fda04f9003f839e4131e0ea5017f80bec069e0977020283594089609d904e680b1c1c2601ab01178053c1576019f078d83864111a0105023682b02069f089704528213c0916098f01a782464018a01ab01178053c033e0f1b070c8223406ff040705c840d3e114a02c7070980a94068301ab07a940b6609be04f906e88122c1ebe007f073c8263c147209ed05ba836341ce605ab0163838841d4a030f017f80bd405f606750316818ac14e202d9049880d04069e01d701bf80314045e022101c581014089604650511811d40e6e043081c5c329403da0cba81bfc122c13da0e2104c780b1c147205ab0739839e41242037d079283f4206fb09230245839e4131e040506b28112c13720a23023a8387c06b70a89040240d3e1cf20caf04498101408960a23023a80d1e1512088681a0c0b6400fe098501518260c054a02a7079183cbc03ae0f31077483cac02d60cb100e4838dc01620f2c816cc01fc109a084b04248214c02d601d700f6805f41c8e02208129c002400020dd102458263c03ea0f5f07d1801fc1cf2044502028094c0fda075b03d58213c114a089707ab825dc1262016300b5824641c0e0f6f044683a9417160f1a8129c122c1ba2044502028100c088e007f073c8263c147209ed05ba836341ce605ab0163838841bfa0ea5033a8329414460475065783eec0c5a06270314838a403ae0a7100e483d5c19b2099503d382a6402c6016b04a383c6c0b5e0237006ec07c40441000180048263c000200dd043981f7c10ae075103cd81f0c043b0a83057a403760002000904c783e8c1ba200dd02778138c09e207cf03de81f2415e6056702b4824c4053601d7019481ed41c96021a806ec37440012000102468263c1f460ccb006e81d240f1a07cf03a381e2c0f6607b103df81ef4147209ed05798159c0aa2055902b4824c4053602c7018b80ca40f6a092300628033404c20fef010681f2403ae021d04bb822dc080a0ccf048a8094c174e0b2b0139c145408c90253851c8144c0cca0ce904ff818c41dfe05a8810ec08bc1fea07cb01118049c019e00cd03de81ed41246048d06e88263c0f9e09ed016382bcc147207bf03d881e2c0e8e08b904c280a8c13060981015280a9c199a044d03db81f1c006e003b020383ffc0f7605ef0268814e40a76052b0294816a40fa60cb500f28324c00be05950480823f414560c53063d83ff408cd020d8665810041fe2019785bb8113201bb0dd1000480004091a0ccb04c782bd4063607ed03ad81d6401b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x97704c08260c054a07c7078d808dc044201ef00f880e640f7500df83e08100409b2044b03e58288c130a0475054481f1a00330fa30000800240916098f04f583744058a0325018c81f34053207cf051c81efc0f6207c103d981e2c0e8e078d019380b1c13460e2102b3815a40f6a001900b28037c0f9201d700b583efc1f4a02370114808ac04da) (ReplayFast.packedGroup 1 0xcc0b1c058a0e21018c80c94064e078d03e781ecc0f8207cd051c80a6400320f5706c6839cc0b56016501f580fc40fa600df03e4813f403ae016b02198112c080a))))
def a9 : List (Nat × Nat) := [(0,0x1f00c004e02440f207002400e0030010), (12,0xf806803341920c1058027012208c04401f40f207002400e0030010), (63,0x7f03d81c00d806b835419c0c604f02580bc056), (110,0x17807c03dc10007f03c81d00b0038), (203,0x6c03401920c4061028812408f0450220108048), (223,0x31c15c0a8053821805e029), (262,0xd806a834019a0c905a82881240910478228110048), (270,0x1e20e106102881320920488230114010), (297,0xf1074036019a0c906102881240910450220090010), (313,0x7603841a00cd06202300ba04c), (416,0x2820f0070033810007003081700b0020), (419,0xe606b035019c0c706102180ae054), (429,0xe606b033818e0c2054021809e028), (446,0x3bc1d00d60668324128091047822010c0850240104062010), (447,0xe8068033c19a0c9044021c090045), (453,0xec068033c19a0c7062023c11804c), (474,0x7603a01a00cf066832418808f0460220098048), (523,0x3a11c5c1e00e603901c00d4066), (527,0x3a11c5c1ec0f007703a018c0a603901c00d4066)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1650060800bc0062003304b6822e419ae074303ba81d9c0ec20d870158810dc130a042f04c5810941312045903be81dc402f6036b017a81dbc1a9e08ef018480ea41eb201b700da800b41f42022103b6808a4051e022d04f280f5c151e0e7307c9400b60ede077d03bf81e041262078503bc812240eca0cd7051c81d0c0eea076703b0807b403ce078907398274413ca076d00528015c002e0c5f053982994005a08e100978090c01ee0c4f00ab4015e11de01d707f4801ec024a014d064c805241a2600530097811a400b20057052d803ec023502f5800081de40eca006d027781e0c09be07810158810940efa017b03c281dcc13160985022c81dc41312042f000483e8c12620787014d813e409ce077f00b58075c01be01650017800c4006608b9066b81d0c0ec20f9101d2827940612076d0169802940166039900fd808840466023500a480554025e0ce68158c00040ef2000903c2828e40912077307d181e1c053607650036813e409be04ef03c18139c0efe01d7006f824c40f02016b00b280304005e00310019825b419ae074303a281d8c0ec2044b020380bd40ede0d4f017d80ac4184e0c1f060b823d4002e0af88158c1ddc0eea0bf505f482f8417b2076703b4830b418620bd704cb80b6c17be0afd060280ac4014a076c817dc1dbc1172078703bf8075c02d60773014d824c40eca0cd703a181dd40ece076103c28261c1d0e030903c4834841ce6076d04f4802940ed608ef001e82be4002e0c8d05398014c025e0b5c817ac00240002077902018101c0ece076903b081d8c0e8a07430609830740eca006d027781e0c0ee60fa3049881e1c053604f902738137c0f02077f00b58075c0f0a00df00b2800c4184a0c2b05ea82f7400660cd703ba81ddc1f2209e504f481db40ed600a70052802cc0ee202e101d280c2405a60147011983fd4044201b700da8079c03f6039d01cc80d8c06ca0337060182d0417f20c0b013dc2fac116a01eb845982fb20183078103c381e14123202bf0060839cc0b56077d03c4832c4039201ed0835405960efe078303b981e140ef20489066b828e40f0e01650062806ac045e014f078d8067c0efa037f070c407a6080e044a80b2c1dcc1246092100f581dac065a076c806fc1e1c0efe01d703c1805ac0ee6029b049881d9419ae074303a281dd40ece076303b081ddc0ed2077902b3815a402ca0dcf03b58086c12ee09230114808bc0466026d045c8031401920c9907ac800c4005e004f048a823c404b60c5d0493829cc1272014901698007a00db0fa3000081e1c0ee6029b0498800240f0a0779024481d9419ae0a3903a281d8c0eee0769006f807a41f3e0f5f0223811140f02077f02018101402be01d704bb8262c1312006d011180c8c1e11022383b9807ac0189006d83b181d140ed2077704bb822e40f0e015f03ba82fd417d20be105ec81d0c0ece076103b281e14045e00d10110807b403ce01fb00fc81e240ee2065d073980dac154e09e906af832b40ede08ef0039801dc002a001701b88305c18c60397060f801b4184e08d9061882694198101eb83b981e1c0f0a09190491839cc06d60789077481dc203d300df03c381dcc0536093103bc812240eca0cd703a281d8c0eee076902b3815a40ed60923013d81dfc03ae01e904bb826441f2a0f9701a280ad203d3077f03b981de40ace076b0491815a40eca0cd703c3825b403d200c9006280c8c031e078100af8373c161602e104c08261c03d501e984b6822e40ed60765066b81e1c0e86074503ba81d9c0ec6076103bc80334045e0345066683fd4044601e903c081dc4031e02e301d280ce40bde0313074780e6c05b3052307b1409ee0ee6076b049181e1c0536093103b28335c0e86074503ba81d9c0ec6076103bb81da40ef20401028683d3403b6027b04bb826441f2a0f9703b783994056b03230062409ee0ee6092303c380a6c1262076504c4810ac0f020ff50116808bc018a0323058580ad4060d01db80ec8075c03b6076f0115c0b44096900df83c381dcc0536093103bc812240eca0cd703a281d8c0eee076903c18037c1f3e0f5f0223811140f02077f02028058402d6097700c9826141316098903be805ec03e200330784407c60f06077300cf838dc03560459006281dc41246036a806fc1e0c0f0e0773014d824c40eca0cd703a281d8c0eee076903bc8159c0ad2076b04918059412ee00df03bf8058c1f7e033506e7808bc019200c5001982c2c05c2098100f5c11640ee100df83bc812240eca0cd7006f83d3202cb0765066b81de413220f9507cc4037e0ee6056703b58248c0ad20787014d824c40eca098504c5826240856078100b080064045e00c900628116400660771018382c2c009a02d506e5400660f0e0ff50708801340ee10001800483e8c131e000103e8821d40ebe07af045581fc410ce0cd7057a8122c147209ed05ba80b1c114e03190752821441262029f000c83d5c1ce605ab07cf83d7c153e02fb0457822841132017d00b5838dc033e00b100d582064018a02a301be825da003307d1066b8263c15ea08a7043a82dd406320851014f824c41d4a048b04f680b1c10ce07f103d781d7c0ace056904058248c018a01ab000c82a7c09ce089900b5805941e360f9505548223a003307d104c78335c10ea0b75018c8214412620af5045380a7c1d4a056704058248c018a00cd00d5815a4061e048b04f680b1c10ce07ef03d681d740fe207af03af821940032089900b5805941f2a0977045c82604130a0983015280a8c199a088f040c800dc1e36083d00ae80e94114200df02f48346c1cba039905048079607a2099e80b2c202c0fa20cd703f781eb40eba086504158038603be0f20806fc223c10a208a7045783cdc1b79001983e88335c131e0af5043a82dd406320ea50245827b4058e086703f881ebc0ebe0f4d01068261410560977045b83d120003000904c78000413d60019043981f7c10ae075103cd81f0c091e0a83018c80b120033000104f580024131e0fa306e88122c0031) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x77107398274413d2076b00db801640ede08ef07f4801dc002e0a6504ae8096c1256024305394016605c203a5018480b4c028e014902038054c089601a104c580414073603990232811a406c603d9002bc2814133d002d800081de400120785051c812240ee60fa303c380a6c0eca006d027c8137c09de0783027381dfc03ae00df049881e0402d6) (ReplayFast.packedGroup 1 0x5b074503ba81d9c0ec60761045c80594006600310017800b40356022f00688053c04c20ff50110807b403ce01fb00fc8253c0f12))))
def a10 : List (Nat × Nat) := [(0,0x7c027012207002400e0030010), (12,0x2f00f806c024011008704001f40d006102b80e0030010), (22,0x7c03c41d80e807003501a00cd0648300138099048022010e08003e81e40e807003081700b005702a812008203c01c006002000a), (43,0x3741960ba04f027012408a), (54,0xf806c030013807002400e0030010), (96,0xf807603a01ac0d0064824010007403801840b004101c00c4042010), (111,0x1f00f107483801a80cd06002400fa05802400e0030010), (112,0x5041680a804401f40d0055024010807803801a80c005202200c004802000a), (237,0x1b80d806a831013209003e81e40ea010), (242,0x7f836817e0b704f027012408a), (244,0x74034019a0c90630220090045), (245,0xddc6b3), (248,0xf107403801800a604c824011c08804001780b805801e00e0040010), (273,0x2800f807603a01a00c0053026412008804001d00e005801e00e0040010), (277,0x7a03701b00d506202d4132054), (317,0xe0468b), (346,0x2800e1060028413208002080f0070030), (364,0x1c20df06b82dc16a0b304f027012408a)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86f043682cdc1d4a00c5013080954001200198732820720013072f075e83c1414f1000187d1800240002078503b281de40ed2077703b081d8c0e8a074303c3828e419ae04890016837d400320b1307cf83d7c1ce605ab02d281e040efe0789014e819c402be01ed00eb81e0c0442016b00be808dc051e022d01368067c15ae0bb70190808fc024a027f0061823a40226076f049980954122a044f0039404960b12011580e4839a2022703ad04fd8350407fa03cb03b6401b60eca0cd703bc83d7c0efe074503b181ddc0ed2044702228101c080a014704bb80094008b0989018340066005a0df50004800040f0a0779024481d9419ae0a3903c381d140ec6077703b483e8c0ace055102b481dac00320977020283e540ede093300ec8044c063e06710277816a4089a004502a1811c41e0e04c9029480c1c06060789050980e9c0526022d052681dc2008b0009000081de40ec6074503b481ddc00320977020281d9419ae078502448044c09de044d0016819c4063e004503bf8159c0ed60f9503b7823bc0f0e0fa300ec824cc116e056906fa828e40532016300b583efc1b960229013680b3c19a20307066f8243c123e006d03b881db40a5e07808089c0004008a077f03bc81e140ace076b000481d9419ae076303a281da40eee001904bb83e540ede08ef03c383e8c03b20933020282644116e05690016837d409120a3903c180a6402c6016b07df83e24046e0229013683344121e091f012a81db40cce0e2702d481e240b0e0f9d03be8142c03060e01023240116005a0009000081e140ef2048903b28139c008a0783018f819c401ef050d02a0401160002077903b28335c0ec6074503b481ddc003209770004826441d3609d5059780b340f0a048907a68159c0ed60f9503b7823bc0f0e0fa300ec824cc080a08b702b4815640aa2002d06fa828e40532007100228086c0452026d06688243c04aa025b03338145c1efe024b002cc16a40c620a2b068e401160eca04e706fa81e1409120a3903c381d140ec6077703b48058402c60781021081df400b20b37018380b7c098a04b9025e8145c0a0e05cd04cf8285c14820a3d053480f9c00890059851c80c2c062203050262812e4097a0517028381734133e0a170520828f414d203eb0022c0ef4077e102702d440066005a0df50004800040f0a0779024481d9419ae078703a281d8c1f46096d000c80114063e067102778063c00b2029b014c80a4c0a82054303c48140c0a8900df84fa82c9200b3077903c2815a40f0e0df5000c81dfc03ae078100af81d9409de0cd7018f834ec0ee201f9010f809b4046602290338822e40ace076b0244828e40e86077503b381d8400b20541059381454193200c1012a8243c1951005983bc81e140ad2078703bf8075c0f02015f03b2813bc19ae031f069d81dc403f2021f0136808cc04520df50338816a41172056703b5815440e86077503b381d8402d60c99052780304006e006d03b682b9c1fda058b03b783e3c15f5004587d1800040f0e000903c2800b41bea001903bf8075c12da08b903bc8159c0ed6056902a881ddc0eea0bf505f482f8417b2048903b28335c1472074303a281d9c0ec6076103b481e0c0532016300b583efc046e02290119809b4193200c1002c8137c0f0200450190801b415ce004f03b78245411e203ad04fd80954182e0667060f80fd40b5203ff0018800bc0e660c2707c780f341861006d83c380a641bea078504878248c123e025503b6827f40cce10b502d480fe40f12058b01e5832da00b3000103bc81e140ace056903b583e8c0012002d06fa800640efe078703c180a641f7e022900b581d9419ae077503b0822e40e86076700eb8058c04660c990060808dc09120a390036801620183090b0780401b60f0e077f03c18058c12da07650215826240f020045019083c2200b30fa30000800240f0a002d06fa800640efe077902b481e1c0f06029907df808a40ace076b00b581d9419ae077503b0822e40e86076700eb8058c04660c990527809b4046a022d0147808dc12da0489051c81134080e01470012801640f0200450190834ec060e030103b880b94022a03ad00fc83404006e017b03b78373c02aa076d047783d64022600770487801f404aa10b5013f81e22008b078306fa81e1c0f0a0f1b0724801140ef9005984b681d94031e030b07494009605a60d4e800cc1de409120765066b81e1c09ce0f4d0215826240f020019018f819c40a1a0579085880c1c0a82076f016a80a6402c2093306e5400660ef20765066b812241e9a042503be810ac0f02098904c58261409ce040102b381dac0ad2078703c180a6402c20019011b808a4045a002500368016413920071078d80c842162030703b780b5412660d228036c1d940ef204e7045c81dac19ae078703a181dd40ece0761048f83334006e0771080381dbc12660d66802cc1e1c02c2076d01ae8347c06b203cb03c480724196d002583c180a640eca057900ed80c840049002d8004800040f0a0779024481d9419ae0a3903c381d140ec6077703b483e8c0ee60931014d801b409de04f9026f8139c0f06078103bf8075c01be002d04bb82644080a044b002c8030401ee00c9059e8034403da078907398273413d20acb06b2403de0ec6074503b481ddc12ee0787027381dfc03ae04df03c0813e405360785007b80494139a09e504f4835940eda076b017e80bc4014e00b3053681dc4045a039900fd80882024b07850739816ac0f120a23005880ae41e0d00f783c2828a41e0e00f7073982c7c0f120105805881db201ef09e504f481db4209a076a802cc335c0f0a0779024481d8c0e8a076903bb825dc080a044b045b81e1c0efe01d703c1805ac0f020773014d824c414720775002c806ac045e014f078d8067c15760ff5070c80414129610590096401660ee602230062828a4057e0f068016c3e8c0012000103c281de40eca006d0277813e409ce00df03c381dfc03ae078300b58137c0f020773014d824c409120cd7051c81d0c0059) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29f03fe8248c1262085703cd81f7c0f8607510541821540fba079903a7827b403b201d7040e821b41d7a02d1018082aac1d4a02c7006282604035600cd0067825dc1e3608b704358333c162a058902c080abc1202081105cd821da0013016d04b08210c053e07fd0491824c410ae079b03ef81f0c0ea20a83042a81f740f32074f010b8058402c6) (ReplayFast.packedGroup 1 0x14d816282a2c1be603028096c05b412c20843014f824c4018a01ab011780984033e019b01138095404b60eeb0061c09c410ed002d8004805b41086))))
def a11 : List (Nat × Nat) := [(0,0x3e013807002400e0030010), (4,0x1f20e006c03201800b805402440fa07903401840b204d02400e0030010), (12,0x5041900b405402200f2074034012008403c01c00c005202200c004802000a), (18,0x6a0270132095048021002a010), (22,0x1f20f407883bc1c00d806803201800b805402440fa07903a81a00c204d02400e0030010), (34,0x6c031c14009904a022010e018), (44,0x4001fa0fa07883b01cc0dc06a83401960c205e02c0144070), (54,0x2a80e806c034019a0a004e02400e805c02c0120030010), (96,0x4a015006801e80e0052008), (97,0x1fc0c803d81dc0be048), (111,0x7f83841be0c105e827012408a), (123,0x8003841b00d50680334140060), (130,0x15c09003f810407e010), (137,0x1820b5058028013209003f810007e010), (138,0xf107783380fe06f), (146,0x7883bc0fe06f), (150,0x70032018009103e81e40e807003401840b004d02400e0060020), (166,0x1b00d006102e01600a205002641240910450220030010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xccf0477820741dce0977045c8420c14e600a50408400260ac20843043880a7c10d2016d04b08158c0ffa092304988215c0f3607df03e181d441506085503ee81e640e9e054f02b2815bc13da000900db821b403ce081d00ef83c8415d2021b018083c5c003608b706f34086e0ac2056303fe823bc1246085703cd81f7c0f8607510541821540fba079903a78155c0a9e056502b7817e4075608310056802ac014e087704088193c21060dab04bb82bc4116e025d06674079e10e2085703cd81f7c0f86075105418210c07660a7b058583c4c10de097700bd8057416c6098100d0820c4059201ab04e483b9415d101b782b0821a40ac607fd04218248c10ae079b03ef81f0c0ea20a83042a81f740f32074f02b2800b4103a08ef00db8076e019a0fdb07e6406de0ac2087102b181ff410860923042b81e6c0fbe07c303a882a0c0aca0ae900db80c04060602cd04bb80b6c2106100d0408406de0ac2056303fe81f0c10ae079b03ef81d441506002d040e823bc10d20923042a81f740f32074f02ab8153c0aca056f04f6818040bf203ab0418802b4015600a7043b820440c92064f0841836ac141a0977028f822dc131a02cd066780b24060e025d06b682bc4036b04c1025d400b607660dfa8004c210c10e2029f0434805b412c207fd0491824c410ae079b03ef81f0c0ea20a83042a81e641d4a030f006283b441daa01ab006683f3402f60187043b8066c1fd6086f07bc8175c103a065101d9829fc00120ac6800cc00040ac2056303fe8210c1246085703cd81f7c0f8607510541815940ade09ed000c821c409e60af5018d8277c131a0a8b0557805340b520977043580ecc075602a701518207410620811065a823bc19b5001980008158410ae079b03ef81f0c0ea20a8302b1815940ade0019027982bd40636098f04c682a2c036a01da800cc3e8c0002001902b08210c053e056303fe8248c1262085703cd81f7c0f86075105418155c0a9e056502b7827b4005a04e9027d817dc09c2086d0437805ac036e098f051c80b140b520ea50062806ac033e0f1b00be821ac0b02087680dbc3e8c02d60843014f81ff412460931042b81e6c0fbe07c303a882a0c13da086904b080594058a0a8b05578263410d6097700bd804a4054202a300d0820440356100c80b2c258402d60843014f824c40f86079b03a88215c0fbe0ea50187803140356026100cf83c6c1d5e01810435821dc1df20581032882b4c14fe061d050d400b610860fa3014f81ff412460931042b81e6c0fbe07c303a882a0c10aa07dd03cc81d3c13da000100168263c147202c70162816a413460ea500628079c10da01b700b58210c1262029f03fe8248c018a02610066806ac10ae079b03ef81f0c0ea20a83042a81f740f32074f010d8059412ee08b707bc8333c1e0a021f848a8095202cb07c301d98215c0f3607df03a882a0c0ffa085503ee81e640e9e08b904c08260c05460165066680c1410220615001b80dec07360830810dc1f0c0766016b03cd81d4410ae07df00f08077c0c2a016504bb80b2c150a0a4500fdc2a641436057506f44059610ae079b03ef81f0c0ea20a8303fe821540fba079903a7822e4054a0ccd0435805941e3601f980ae821ba03cf07fd04218248c018a00d100668215c0f3607df03e181d441506012d040e823bc1ef200510027822dc117a0977003982604130602a7015180a940b86081104358072c006e0f7507b6820c202af05d9030a400b610ae079b03ef81f0c0ea20a8304f6800041f4608690016821b41ad20157018e80b141516098d00edc25dc13020f1880abc210c053e07fd0491824c410ae079b03ef81f0c0ea20a83042a81f740f32074f00628055c036f00e1040e4055e10ae079b03ef81f0c0ea20a8303fe8248c10d2085503cc803341f86026100d5805b412c2029f049881f740e9e09ed01d983b9c12ee08b906668055c04aa0a3702de816a40c2a0165043783abc15760eeb043b4059610ae07df02f08174410620a9900afc00dc1021015783e180ecc10ae07df00f08077c0c2a015702d48276413ba0a3101c2829141435015780f0806ac10d2016d014f8055c1e36015f04354055e03c201110434804e402ba0ffb0437821ac0bae01568016c3e8c10d2016d04b08210c053e07fd0491824c4000201b507528031404c20b55001680594103901b587d1821a412c20843014f81ff412460931042b81e6c0fbe07c303a882a0c13da0001016282a2c19de0aaf06f280534131a05a9043580eac12ee0831015182044196a0037005383bb40252100c80b2c21a41086029f03fe8248c1262085703cd81f7c0f8607510541827b4018a0f79006680444116e0feb0468825dc1ff6086b015280b1c13be05a900afc160402af0eef043b400b610d2016d042180a7c0ffa092304988215c0f3607df03e181d441506085503cc827b407660ebd0168805340c2a0ea500628033402220fc30016825dc116e0ee704dd83de408360381056483fec13ba0a450435816a402a70575050d400b60ffa084304918215c0f3607df03e181d441506085503ee81e640e9e09ed045c8401c130209870666820c4058e003704e4840041021001982b081f0c0f360751042b81f7c0ac6056502b7827b40c16060d030180534063607c304f681f7c10ae075103cd80534061e0843014f81ff412460931054183a94018a01ab01178098402ae002d04348263c147202c702d48054c044e00190096821b402d6019f078d821ac0b0202a5043b825dc1ef6027107be80962003307fd042a81f740f32074f000c404b61506012c80a9c215c0f3607df03e181d44150601d900eb8207410da012d875e8260402a5002d8421824c4053e07fd0491827b40fbe085703a881e6c0f86014d07528031402ae012d00ec8075c005a081d0436816a405a209d904ee82ed202af07fd04218248c1262085703cd81f7c0f8607510541821540fba079903a78085c02c201630004821bc10da0869000c82a0c1d7a02e300a9c25dc082a0ee680a6c2a0c0299) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x83b0666800dc102e09e3070680d620013000107d1815bc0ac2056502b18153c0aae07df042b81d3c0f3207dd042a81d440f3607c3042181ff415060931049180064091e049b024e8121c0b3a08690438821ac12c2016d014f8002409d204fb02fb8138410da086f06b4805ec02ca0ed100d0800c4005e01a500d5806b41f860ae907fd82c1c1fd6) (ReplayFast.packedGroup 1 0x16580ee824a4084a02a5058c820ec006e001b80208321a0033080903e7821cc09ea086303d581d6c0fda0ab303d4821840fd6075907f883af412ee098101708261c1172))))
def a12 : List (Nat × Nat) := [(4,0x1e20e9060027012207002400e0030010), (12,0x9403e41e00ee06a834016a0a804881c00d004801c00c0030010), (13,0xaa03901a80c804201d00dc05c02b014809c04400a), (22,0x7c83601aa0b50500264110018), (150,0xf906c035419a0c205a8288132092048823c114018), (166,0xd806803081700b005102801320920488228030010), (169,0x7903c41de0e6072033c1840a2), (171,0x8003fc1f20f406c02e016e078), (175,0x1900ae02400dc052027), (178,0x1e00cf06482a814c099048822010e07d03a81c80e006a02100d406602b014809c04400a), (218,0xf406f83701b00d706a825c128054), (237,0xa0833015008803601a00b804f026812008403801800a404802200c004802000a), (252,0x1ac0c803081640aa048), (253,0x7903c41de0e607203201840a204f023c10c048), (271,0xbe03f010007d03a0170078025)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42f04c48262c13be08d504e4836341ce605ab03368086c081a04090110824c41f66022d0829808a40ffe087904428248c1962012507368031405120233013f820cc040603ab0182808d6096606128114c08841f66093104b0805b404460923006280a240222026107e582d541122012500be808a4046700ab0758408b604420fb3049883af4045a0753042c81e740fc20e6f03ff8207c10f208850491823bc19620125073680314019a028900688333c009e027f045e8080c0402007304198170c045f03ab0309408b604420fb3049883af412c2016d01118248c1f6200c5047580334051200d100888098402120fcb05aa8233c126e082103cf840e4112208ef0092805f4199e004f045e801e4044e0229841a80eac0c26020302e982a641e4d02278055829720447080d0828820020443104b04224086e00320fb3010d8248c0ffe080304068200401b21050810dc24c4018a01ab0086821ec10f2016b00e5c05741e35010d8498803140356016d0028804a419620ed08028c221c1d5e0890800cc2114209600d904244002600020fa3000481fb40eb607ab0431821cc0f9e084f0559813d400320493018d82a2c01c2082900288263c058a09cd005c8225c1ed601df04bb822dc080a108b06c2402e61d360b7707a6401460012000103f681d6c0f56086303e7821cc156604f5000c8124c063600e1041482a2c109e0fa30028802e412ee08b704c680b14139a09e3074d8205c112e0cf900ef83c541b0a0543016781814060100b982ae813d4130a0981022680c1c06060605080b40146001207cf000c80c6c10e604930000815ac0ada0fa3005c8072a0033000904278000410e6056b04048248c1f46093102aa815740ada07cf027a8218c0f56075b03f682acc0f52086103f581d64114a029f000c812140916043b022082234174a088100b68086c00a208970086825dc116e098d0789820a411de01df00ed8333c1b0a0d87012e80b3c04aa025b06cc80c0419be0d6506d58194c04fa060102fc820ec13b209d50318802b41c85010d800480144112e0fa30000821cc0ada056b000c810ec0882021b04528122c1102016d05d281214111a0499042780a7c1012093103e7813d410c607ab03ad81fb4156607a9043081fac0eb208b904b682d8c1076010d00b2c227c16360d090683404361246017b00ae83b4403420031001780694035601ad07e18361c020e0b07005183fac14e5005187d1800240002087302b6815ac0032043b02208086c114a048b0440805b4174a0485044681264109e029f04048248c1262055502ae81f3c09ea086303d581d6c0fda0ab303d4821840fd607590016820a402ca08ef0018800bc03b60d870028825dc116e098d016683a6c199e0d99018380c0419be09cd00d2801ec0c0205f90302820ec059200ab0056837941bb60cf5058681304030e04b900d08077c1b25005183e782d8c1076088104048248c0f5207eb03ac8029c015a00a3040b8278c150e02a3046a8272406ba0e0f00288043416960b0700858256c18e5021b8452821cc0916088100b681214111a0499042780a7c1012092304988218c0f56075b03f682acc0f9e0ea50161805941da20ee700bd825dc113e109300f3c0b8c15f900198004822940002087302b5815b410c607ab03ad81fb4156607cf07d180064151601cb005c8263c1e9a02c504c2827341d3900b98427824c4174a088100b6802e203970009000081fb40eb607ab043181f3c10e60ab3027a8038410520a8b0427815ac1012092307d1824c40ada07a9043081fac0eb2089707b58077c12ee0f21045b826341b0e0d85016280b3c13c60cdf075c402e610c607ab03ad821cc0fda0ab303e7833c41102086303d581d6c10e607ed055982a2c109e0809049181f3c09ea07a9043080a8c130a02a506ed81134111a00b906c3403861e26008787b4825da00330009042783e8c114a029f0000821cc0ad608090491824c40ada086303d581d6c0fda0ab303e781ea410c207eb03ac83a94061e00c5000c8072c112e00870070820a2010f0009045283e8c1d4a07cf0187800640396089700b58263c109e0931014f8000410e6056b04048248c018a00cd00d5815b409ea086303d581d6c0fda0ab303d4821840fd6075901d983e5412ee08b908498333403ce088d078d80574113e042b017182b8405460817001b820ec0bc2008680f3c218c0f56075b03f682acc162a042501528205c16320037041d4072e131e0fa300048213c1262029f0000821cc0ad6080904918031401a200cd02aa815b40f9e04f5043181eac0eb607ed055981ea410c207eb03ac83d3400060977045c8424c084a098504c483334111a02c7075e8274c138a09e304148205c11de003706678013c107608bd01d5801cc00f20fe902e18086c0c2a039900f3818ec03960596810dc213c0bb205e506de822b203cf039b01cc80dbc06e200b304cf835f407c209450228804e614fe0570800cc3e8c0012084f049882294053e00010439815ac1012092307528031404c20111006780334035607cf0187815b409ea086303d581d6c0fda0ab303d4821840fd6075905d28220402da0fc300b280ecc00320eb7044b8095404ae051b00f08077c0272088d00db825dc116e098d077380b2c156e0ccf058a80364060a0a8504e7827dc12020817008480b1c133e0cf907e9824ec08ae083b017380d94113e0d7d0571805740c4604ff00c08067a027301ab07e6804e41e3501b78439825b4084a0e0a800cc21cc0ada056b042780a7c1102016d00b28218c0f56075b03f682acc10120923049880314019a086103d483f0c174a0261008881f3c09ea07eb03ac82d541fe20ebd000c825dc05c20989045c820ec089a0ccd001b81034102e0fcb04f1822340b220eb280b2c218c0f56075b043981fb41566084f04048248c126200c50066821840f52088107e182e94022200d103e781fac0eb2082904778333c00a2004f0624822dc1fd608bd047f825dc02120fcb0039801e42126095b04468074c02c9) (ReplayFast.packedGroup 2 0x40b0424825f4082608b70422805b412c2083f03c981d34088e0ea905b98296419a6047502368214c109605ab07578057413ba01ad00d8809ac0452025505db8051c15ae0917049a824cc003e023b008480406020200fc8114c077c03c2081b0110c0ecc156d021b824a8374409ea0445022383a941cf209ed04ba822e41d7e0e0707ae837f4130a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x96103fc820fc0fae07930429800640306090d00ce80694035a01af013583f0c16860e83012b80954129200ef04a6808e403ae0d8e8121c2894099a0f3c8116c13d4088a) (ReplayFast.packedGroup 0 0x4e3))))
def a13 : List (Nat × Nat) := [(4,0xe9060027012207002400e0030010), (12,0xfe070035019c0cc062830010007d030810004000c), (40,0x5801fc0e006a033810006102b813809a020), (67,0x1b00d006102d41440a004c824812208a0440210030010), (92,0x1aa0d006683241840a4051026412408f0460228110048), (112,0x1f20d8068030816a0a205002641240910450220030010), (128,0x8a83280d405a027012c08400a), (134,0x3f81c00d606a033818008003e81840ae04d02080e0060020), (156,0x3fc1dc0ec075832815409e04e024811406a), (178,0x3e41e00d806a03241840a20500270132092048822811008704201c00ac018), (219,0x1e00d806a034019e0cc044021c0e0048), (229,0x16007002000c205c02b815409e020), (243,0x35c18c0a604c8238110087), (269,0x1f20f107403801980c9060028413209104381f40e006102400e0030010), (272,0x3e41e80bc05a826410a034), (273,0x3f81c00ce066030015008003e818409a04402080e0050020), (275,0x2fc0fe04001fc0dc05e02080dc066027), (276,0xf906002f013208503e81d40aa040), (278,0x1f20f107403801a00cf06603241800b004c823c11008504001f40e00610240100040018), (279,0x7c83d81e80e806c02dc132078), (281,0x17e07f02000fe06e02f015c082037), (282,0xf907b03a01b00d506282e012a078), (289,0x3dc19c0c7060025c10a040), (312,0x1fc0fc07403801a80ce06603141800a804402000fa07003081700aa05002781340900460220100078038010006002000e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe210754839e4002604ed033480c6c062e03290223811141b1a0b5f055381e340f6607bd048e8276413be0a3505188288c1bfa02c7050d825dc08ea040b0209825f40f8e07c9004180a5c043707d3013e840b2010707c500b881ef41262010d01308098c0105010d80b8824c4174e025500ef807840f7200fd830b80196148a03828009c374413da049507108002400020fa307528004c109a07cd0187813d400ca066d014b83634154e08a904ef8160c16e60dfd074280b1a00cb049506e881f3409ea04450223821341262087f03d381fa41cf209ed07548388400ca097704c68102c12fa097f01638225401ce026100628248c1b3a08068073c05c412c2093103e681e9c174e025500ef80784104e03b301828184c150a04cd01c982274165208388032c12541ba207cd027a8111410fe09610426824c413da0ebf06fe8381c100e08d504458248c018a011100328225401b2017107e540196092a0dd103e6813d4088e098907038222c1eba089d04f6837f413be0e7304548062c109a0931075f8201c124600c50144816ac024a0233041c80eac060a0111006882354088a087f04b0810341d7a02d5082f812cc1f9608270309823bc00e60203001ec093c0505001387528374400120495073c8000413da0ea9071083e8c007a078d03d981ef403ea0f4f049880a7c13be08d504eb82634133209970739825dc0fa6001300628248c124207b50025c2e040f6d001383c581e341ba20e2103a38304c183207bd014f824c40f8a016d04b081efc0f6207b3073c8044404c20257011e808fc17e20bed05f582fe418060bdd05ea830ac18420c29060d83114182e08c3000983fec0f92106703e3400f61d4a0dd1024a839e413da0ea9071080c3c09ea044702228086c00ca03b90073824c4053e003d007e8088c12e2096f04c68103c0826097d04bf80b1c0692034305148248c009600c500d580984021a087b043c805ac1e36016300ae821f4172e02f1019d80954069a091d05b340436053e093104918031404c201ab0025828a4077204f501828258402da02550138810c41f6a0723038d80bb415d6029f00868222420a208a28138c28a4077204f5018282e5c099a033b01a682d9c13ba0a31050d816dc0526061300eb84122044702df065c403f6053e093101dc812541ba204f502228111c1cf209ed07548388416e6106906698108c01fa097104c68103c12fa097f016380c1406920343023a8248c00960b67006280cec123a09dd0518806ac04c20395050d8088c057d02298158821f20447016d012a816dc05260613014e8075c02b70eab044d403f6195e0cb9081f805741975003d814f824c407720495027a811141cf209ed07108102c081a0cb904b0805b4007a0e2900948414420860ca505aa819641ce610450307400f602da0961024a813d4088a0409020580a7c126203b90223839e413da0e2105b9841a419a60423082784084207e0cbb04908056c018a0289013082d540c26027105b3827641462034901a1826d4007a0a1b02e980cea01cf03b9024a8374409ea0445073c827b41c4207d9071c8103c01ce066d014c80a54154e060f03088398c10a500e784f68374407720495027a811141cf20e21071c825fc0692040b042482634058e084500b6825841d52022d07208211c04fa034d00948214c00320b6700c18245c13ba019d0114841c200cb021b024a8374409ea0445022380c3c1d4a0e7904f683aa41c4200e7049880a7c00ca00fd011181d4c10b2079d03f0832e410f607ff043c822dc12fa016b049180314035600cd0144809841e36016300ae821f4172e083301788095404b2091d048a8257412be05ab0667839cc0fc20859014f82214030600ab011c8049404fe01ff06c740bc603be01e101788207a0447029f0498813d413da049507548388412c2016d016f825c4131a040f0209825f412fe02c70111819641ce6027d05af82a9c14620e5f015d8357c1b0600c50130809540b6e0293030b807641e7d022380b682584053e093101118248c018a01ab01308095405ea0129082883c6c1da2089b00b1832c403be01e10178820b205eb016d04b0824c4053e0255044380144165601df00f083ecc104202f181d98184c099a0304816fc0a7c195e0fb9071480364143e10510799403f6053e0931024a8374416e6106906698397c018a01ab007e80afe10f602b9843e822140563016b0726403f6053e093106e88125420d20e5f006280984035604f502238108c19a60b730222839e413da0ea907108258402da0257012a803f412e2098d0207825f412fe02c7023a80abc0b5609dd05188286c0526029d0158820b403be089a8158c258c053e0931072f80314019e01ab011d83abc1d56085b03f1838bc1006081304a4802c400760d8e814ec224c03be08248149c16dc07660bb501c4829140c2500fd8657832941d5e0cba8032c3a94061e021b007380a7c1262049506e8813d4088a0e7904f6838840816040d065c83edc12c2016d049180314022200650714804a420a20fcb076882d0c194a08d5008c809f4057602c68032c374413da04950710839e4043604f502228102c02120ea9065c805b412c20ea501878039c053e093107db8248c018a0261012b8095412c60b55006780a24019a0fc107dd81034088e0b7308348334c209e0ca50810840fc19761051011d808f40162015b0138816ac13be0293016384104055e046d047780774007600fd04828233411a20fc30032806ec11d600390633404260fb6079704bb403f60222010906248233c126e00fd0476831f20077003b00e1c070c00b9029384ee827640766028f816880e2204e30ca5009283e2c0466020301178396201cf049506e8813d4088e0e7904f6838841c72098d01638039c0cda029505538214c08ea058307204039e13da0dd1024a839e41c420e3904c680b1c09ea044502098102c088e0ea9011683904108e02ad013e8006401ce091701384039e085a00e70425409f60cb200488138c2114108e01290424805b404e1) (ReplayFast.packedGroup 3 0x18e053e086900b6825841262031d01878215c0f3607df03a882a0c16e610690152821dc102202c70490802c413be09db04e48275c018a05ab01448033c01a2026102be8162404ae025505aa80904010603b901a482e7c13160987019880cbc060a0ebd0031820c407be02d5040e824041fd200790117801ac10de0e2d070d4020e108607c3018d821c4053e031d049882044124200c50144813a410ae079b03ef81d44150607fd0041808bc10de02e3011183b7405f20b6f07e7408be10ee084300be83e2c046602030117820c2044702e305cb83f3c1db9008383e1813a4042a008a8009c27b40012000107d183744092a))
def a14 : List (Nat × Nat) := [(9,0x7883301920c0050827012207002400e0030010), (29,0x12e05701fc0ce03e01800bc05200e), (30,0x2fc0fe04001fc0fa07603a81b80bc05d), (37,0xe8054829013008804380b8050018), (49,0xfc07c83c41d00d806a834019e0cc06403001600a104e026412208703e81c00c204802080e0030010), (50,0x7b83d01e60bc05a8290128034), (115,0x2f80fc07c83a01c00d8063825011e08804302000fa06002a8134082018), (126,0x8003e41e80f307403601780b505202500f0034), (132,0xc20450218108043), (134,0x2f810007e03e41e60e806c02f014809804a02000fa06c02a8134082018), (173,0x5801fc0e006a02000f206102b815009a020), (225,0x12e05701fc0ce03e01800bc04c00e), (269,0x1f20f1074034019c09e04c023c11408603f01c009e018), (276,0x5801c00d606602000fe07d0308154098020), (279,0x5f81fc0f907a03bc1d00d8064030013208003c01b80c205702400e005e020), (318,0x3fc1f20f1074034015e070), (327,0x7a03541780b805a82c8148099), (344,0x16007002000fe07d030815c0aa020), (348,0x5801fc0e006b033010007d0308154098020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb106da8361c09f600cf00a682d8c00ba03b90047c20c400c7003703fe4004e13da0dd1024a838841cf20b750545833bc11aa098f04c6839cc0b5605a503348004c0f1a07b303e281ef40f9a07d30557825dc02da093103e38364405460129027b836d40f6d001386e882a2c1cf20e21027a84194088e0445065e8364408ea0c9d04bb8418c20c1001184f68002400020fa30008828e4091e0e7302d2819a40cda0ea5000981f7c10ae075103cd81f0c10860877043882a0c1262024f0062806ac00c604e9027d8138410da086f00b5839fa00c70001000480044091e09ed051c816940cda0669075283e8c00260843049881f0c10ae079b03ef81d441506024f006280984051201ab04c780b1c0b560e73043b80494061e087107548018c10d601830047837a412ee0f7b01a680d4c06a2057f02bb822dc01f2086d00b583c6c02ba01630437803ec04aa025904ae8257c0472013f0055809fc0bc601ff008d806240c260aa1040e83de4045f09b901a4406260f8603b301dc83e0a027f083101d5804ce05ce012d82f080e620237085503ee8363a01f7085703cd81f7c0ea20a8300ef80784103a03b307738184c083205d1054d403e6116e086b042b821540fbe07dd03cc81d440e9e0c1303cd830641df60bd305ed82f8c17fa0b6904588210c126200c5006681f0c15060871043b8263c025a081d020a80b34157e0af7050d82e2413aa08f902d981ff4199e00f900b68146408c900f980c1824c4018a0261006880a2403560ed5078d804a408d2046505028267c08b600f9007d82fcc116a011b04af8303c129e028301208093414d20373003b4046e04ae025501208050414d200ff8525812e2011f085703cd81f7c0ea20a8304c080a8c130602a707ba82e4c0ff900638247827b4147205a503368210c126207c3042b81e6c0fbe075105418093c018a0261006780a24131e02c702d5839cc10ee01250334821c41d52106902be815d4054a02af02378204412ee00b1002f8241c00c6086d00b582cac04aa01df00f082074045e03b30773821bc0c26041906cf4018e0f860843012782044126200c50067821dc024a00b1002f8241c116e057502be80984051201ab0438821540fba079903a78215c0fbe0a39020a80b3415ee046905c48286c02da07fd02d98095c04aa0271013b4004e0002000900088123c13da0a3902d2819a4131e0dd100fa838841cf204f5000981fa40f4e0f568009c0004001200110247827b4147205a50336819a41d4a0fa306e8839e4131e01f5027a837f41c4204450202838e4126205ab01638111c08ea0a23073983294024a0cd901a68018c124600c501308049c051201ab01a881af406a606a7015681a2c069606fd05bc832bc02120fc1020381b0c1c5206d7020180c3c0dc6069b037b81c5c1d5206db036081adc0d1e0699036581c0402d6018303788004c025206d1078d8057402c606e5065d810b40d8e011b04678023c12ba095f0099826cc11760a1903c78295c13c200ab05df809fc047a023901268178c03fe0c7d0641803fc0376045304cf827dc208205cb079080ee40c2501338247827b41c42044502028263c1bfa0e79065d80b1c088e0475051183294024a0cd9020183d5c1532099b04c9826540ba20e328047c1c2c0d420ab107dd81ab40dd60689038c81c4c0df60257012a8090403be01e10099804fc0e2206af082081c140dba069101d982a1421120613017781a940bc205e3034b81ad40e0e067c8031c2e4c1f6d0013871c83b541b760923072c83edc07560b3a8008c27b40012000107d18004c0fbe085703a881e6c0f860843043482a0c0636031d04988258410e2016d014f8093c018a01ab0130800441de2049d0243841f410ee0ed100cd821ac0cb2017b027d8088c10de086d02eb8185c03c20255051b8011e0b7605b10770400460026084307d181f0c06360871014f80c741262000100048215c0f3607df03a882a0c049e00c500d5821a402da030f04f683aa400c6086d028d8004409f604e1078d821bc10d60eaf05b9821da002307c300008210c1f460871014f824c40012085703cd81f7c0ea20a8301278031404c209ed0754805b415e2081d01d98258404aa01e105d38095c0356060f03098196410ee0241011e808fc1d5e086f077a800040bc2083102f18177410ee07c3040e80ecc00120843042b81e6c0fbe075105418093c1f46029f049881e640e9e09ed0834820440022097704c680b2c156e02c701828277413ee04c70265816ac133e046f027f400461b7a1069005580314019e00d304f6822e405c602a5018283b74058e02d300238277c13b608d504eb83114067e008f02d580e14162e071f07c58017403120aa500084018e1f4600130434825840f86031b0438805b410860931014f80024000209ed075480c7410ae079b03ef81d441506024f00628098404aa025700d5813a416aa00630149821ac02520f1b010b8088a052709ed042b81e6c0fbe07c303a882a0c12ee098d0163822dc15ee02cd02748210c10e2029f04988093c018a00cf00d5821540fba079903a782dcc20d202af043b820440162029301dc826e4060a034301a4809c40c26039505138403a05270b73043b8210c102200b103e1813a410e2029f04988093c018a00cf006980a24019a01ab042a81f740f32074f042b81f7c0ffa0271013b816ac1462029301d58184c057f05d3014ec177c1435029383fe821dc108608110058821540fba079903a7820c41fa60f29001b8240404de005300468231c19190277840881f0c09d208430127816241e52022f0418821bc07560ee28138c00ec0476021706448067c00720277002e4018e002607c30000813a400120843042b81e6c0fbe075105418093c1f46031b043880a7c10d2016d04b0824c4063a00630435804a420e602228127c1e6c0ea2085703ef836ba04470843043880a7c126200c5076a83b4404c2087700bd82d54010706590531821ba00c7001303e18000409d2000904f683aa410860fa3018d8018c10e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x93103e1800b416aa081d007d819841b5a0115008dc28dc0b5900fb843b825841262085503ee81e640e9e0257012a82bc40476023d011f808e4042e01dd06358296c02ce01c10119403e6002607c3042b81e6c0fbe075105418210c049e093104f680b1415160cef05578263c131a0e7302d5821ac10d20977043b804a402da02a30153804941022) (ReplayFast.packedGroup 1 0x47307c30127824c412da0b630418802ac1b0e01ab014480984034200fb010bc21b41e32015d00c4c0b8c10dd00fb843b8258410d6))))
def a15 : List (Nat × Nat) := [(8,0x1e20c0050827012207002400e0030010), (9,0xf907883a01920c005002440fa07002400e0030010), (35,0x8003fc1fa0f907a83c41d80e806102c0144070), (49,0x1900a802400dc05e027), (65,0x1fe0f907a03c41d00d806401e00ac048), (71,0x1900b6054012005e027), (124,0x3e41e20e807003401800a004881f40e006102400e0030010), (125,0x2fc17c07f03e41e20e806c035419c0c8058028011008003e81c00bc05c02c813409004101b8078038018), (127,0x7a03cc1b00d506202cc128054), (141,0x4001fa0f107703a0160070), (150,0x7c835c17c0b805b829812c036), (153,0x7c835c17c0b805b8298132036), (159,0x7c835c1900be0530264090036), (196,0x19009904b821c0ac048), (267,0xd806a032014009c04c822010e0840308164090018), (273,0x1f20f107403801b00d506403000fa07803601700a004f02400e0060020), (279,0x3a01700b00548298110085), (284,0xfe07c83c41d00e006c03381900c0058028013808804382000fe07d03801840bc05c028013409004101c0078038018), (295,0x7c83a01900990440120082031), (334,0x7c83dc1e40ea072030816e0a2), (351,0x3e41ee0ea072030816e0a2)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61102de80d8405f203ab01dc80bcc1f0206b1041481aa4102e0db7034981ad4107606a5040481a5c086a042d0477801cc01660d33067d81b140d8e0135035d8045e0dba0686801cc1f3c109e0873027a82294053e086303d581d6c0fda0ab30762824c4018a0261044b805ac174a0881007c822b4049a01110067806ac088a00d9001c822341e360129073083fec02c6019d05a18227c120a0ec700c38045c023205d701d5819440c9a083b01b0804c617760816801cc225c1102087303e7813d410c607ab03ad81fb415660445006c8111c109e0ec5049882294053e00c50130805ac174a00f904568093404b2025b012a8053c01a200cf0066806ac0f52086103f581d6419a60e07044f825dc02ba08b704c68103c1cd6014700a582c5402fe017700c0804c4102e029301638279c101202bb0414823bc002a00770495829cc18e2003901248014c11fa09550030c231400c102bb83e780ecc1e0a072f076340a4e115a084f043181fb408ea046d07aa8192c0ca205d906c180f8c128a0a330141c270c0ae1025980ef8078403ae0b61041440936126205f3032982e9c04aa01df00f0820a407660612807cc213c018a01ab04528218c0f56075b043981fb415660ef307618011e090a088c8001c002c0f9e031d043181eac0eb6087303f682acc109e0009000083b141f460931018d82294053e00c50130806ac09ea001104468022c174a088100b6804a4008e0f1b05aa80674115a017b00c38227c0bae0e5d04bb82634081602cd0001808640c2e0613032980bcc04aa04d500a082d44014b049f028f4022e09160f5e8023c1fb40eb607ab04398218c15660011044680c6c114a031d042783b541de604990009c3d7c1101001182428417200170009000083e8c0022001303ef8215c0ea2079b03e182a0c001e000b04384003e13da049b0334835fa00170fa300008002400220013042180a7c0f32079b03a881d3c18260c1903e18215c0fbe0a830127824c413da00f9024781274090e086904358258402da000b0274813ec09c2030d0436821bc02f60ed100d0800c4005e01ab00d8809ac18460ae90007825dc131a02c90023821dc04b201df00f08075c103a0aeb0165835b40611004780b68210c053e017b00d0824c41b6a08110154835ac11c2023d009783582001f086d042b81e6c0fbe07c303a882a0c10aa07dd03cc81d3c1172096d08418085c102208310058802cc014a02e1043b80c240bb20f17016980e741a26037b00eb82baa00170fa300008002400220013007c8123c10d2016d04b08121c10d6049d042180a7c0f86085703cd81f7c0ea20a830127824c413da000b032c8011c0116086d0126825dc131a0f1301648207403be028306c38033c01a20261013b809540b5a0b1d02c28204415fe000f002f80c1c120210108141c21b40f8607df03a881e6c10ae097707898207403be065904348258410d60931012c8097c04ee05ad02c182044014e0aff0418809fe07560302813bc207410da0869042b82764146a0d6906b280b3c00e608ef06ce81ff204b3065904988095404b60b1d0125837a413620ef68126c21b410ae079b03ef81f0c0ea20a830421825b416c60f19041880b8c042e086f06c38057402f60cfc8045c3e8c0002000904f6800440026085703cd81f7c0f8607510541803e4093a048f04348121c10d6000b00238196402da0961042180a7c049e0931042a81f740f32074f00168207401160977045b82634059a02c9018380c0419be0de501dc820c41ada0de903fe8175c163a02ad02c1823bc0b5a09cb04ec835940836023b012e8098404ca0263082182ba4175e0b430018800bc07ba00a3005383f1c01de108d0539831bc00860187002980cf41196094300e683a0a04770b55011d4022e0002000907d180044002607c3042b81e6c0fbe075105418210c049e093105b1820c4042e0d87013083e8c0002000900088004c0f86085703cd81f7c0ea20a8300168207400160659007c8123c10d2016d04b08121c10d6049d042180a7c126209ed05aa8022c0b5a0a35051b828c41b06023b812a8088e03b206168045c210c126207c3042b81e6c0fbe075105418093c16c60831010b8361c022200d10066806ac005a081d032c821a402da0961014f8160c102202230017808ec03b2008b00d0805ec10de0b37017180ee4060e07fd0477841e20477085703cd81f7c0f860751054182d8c1062096d045c821a410aa0bfb05f382f7c17ae07dd03cc81d3c0c2e060f031f8190407720d7503fe830bc11de0037083d8325400a5008b83e181e6c0ea2085703ef8086402c2008a8111c06ac1086029f03e18093c1262079b03a88215c0fbe019d00cd8088c02f602190045c21bc011603b9059b4085e210600a704084011e0cb2016d04b08210c053e07c30127824c40f360751042b81f7c0306024d010b825dc1e26081d012c821b404760af1007d828dc008e06168138c16ec0b620d5e812cc1f0c1086024f049880b3404b20cdf0130820c401560ae8810bc210c053e07c30127824c412da0b630418802ac1b0e01ab013080684042e025983e1800b416aa081d007d8185a049b065902e7817540c8605ad011cc28d4152100fb80ec81d0404a9000b87d180004001200110009803e4091e086900b682584090e086b024e8210c053e079903cd81d440e9e0c13060c81f0c10ae07df05418093c1262085503ee827b410ee107500c1800c4005e0c23011c825dc116e098d078980b24103a00fb04368077c04760af1012d82ef4047e0a730005828dc0002086d07d18210c126207c303ef81d440f36085704bb83c4c103a0869014f805b4049e087704358060c04760af103308258403be0bbd06f5816b4060e0cdf0092826a4106202bb06b5815fc0aee0d870551836c20477084303e1809ac04c201a10574805740156086f041880eac1a8500fb8435821dc0306016d042180a7c0f86024f049880b3419be083100558361c035602890130803ec034102398435821dc0306016d042180a7c0471) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7ab03ad821cc0fda0ab304278002400020ec5049880a7c018a02610068806ac0e32069b037b80c3c09ea06eb034481bec0d8206b7034781a640d960701036982e94110200f9038a822b4049a025903818095414d60711001c81214093202c3036b822340db2019d00cd82aec1bfe068d05d58061c0dca089f038581bcc0bae070903288185c0c9a) (ReplayFast.packedGroup 1 0x1c3b140636031d045280a7c018a01ab00018225c02d60039024583e7c1622089f00e5822320073000b03e780c6c114a0fa300018225c02d60ab1037180c7410c6))))
def a16 : List (Nat × Nat) := [(1,0x1f20f007403241840c00510284138099049024411408803e81c009004101e00e0030010), (5,0xf1060027012207002400e0030010), (7,0xf907883a01c20a004882200e0010), (8,0x3a01aa0cf06482881320920488228110048), (9,0x1e00e806a834019209904401c0098048), (35,0x1e00d106482440e004e), (48,0x12e05701b806002f0150098012007), (69,0x74035419a0c904c8244110048), (82,0xfc07003741ae0d5069833013805c), (124,0xf0074038018009904882000fe07002e015409a04801e00e0060020), (125,0x5f01fe0f904001fc0fa0790360170078035), (139,0x8003fc1fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c80638310052), (152,0x12e07802b80e006e01b80c005400e), (267,0x3c41900a004c824410e04802080fc06e010), (273,0x10007c83d81e80e806c01f40ea035), (284,0x1e40f107683981840a2), (285,0x2f810007e03e41ec0e806c035410007d0360170078035), (294,0xbe04041fe0f907803a01b009904001f40e006c02e015409a041), (300,0x2000f907803a01b009903e81d40e0055), (312,0x7f83f41f20f507883bc1840a2), (315,0x2680f907883b41d00d406603201680b004c823011008503a0120078038), (319,0x7c836016e0a004c8258110018), (321,0x3e81dc0ec075832817606a)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27007d8225c11020ba5042780a7c126207cf027a83b140f52086103f581d6401f200310017804f41b0e01ab00668034c01a2012701308096c177a023f00a0825dc116e0f130539820a40302088d00c18082c19be01c7041d4082e105202cf04bd801cc11de0da080e3c22340f9e03070180800a407720809001f823bc00a6008d046582314037b026f07414060610c607ab03ad821cc0fda0ab3024282f0c21420a8a80a0c225c0002087303e7813d41b360da2809ec1f3c09ea086303d581d6c0fda0ab30058802ac102e083b04f182f0c07560b63066f82c24111a0d4504bb80b2c059e012900c18227c1052015d067f403ee112e07cf027a8218c0f56075b03f68077c03c201d7012c820a407660f1301808184c12ee05f306cd822b2004f000b044083e8c174a084f014f8000c12620001043981f3c09ea086303d581d6c0fda0ab3000483b141b2e002d0008812641052088d009e803ec03be002706c3806ac04c20b55012a809340e76061702eb801ae157a089e8013c002c000207cf043181eac0eb6087303f682acc09ea00030016820a41f4600fb00ef8002400220d97024c80464027a0027041d82204174a084f014f824c4015a00a7040b8278c02820977045b8263408160e9b059780b3415ee02c90224823e4137203070180837941bbe0d49067a82b14085204c905868194c049a05fd012f812fc00ee051f0034801ac00fa0a0702d782a54152d0141842781fb40eb607ab043181f3c10e60ab3027a80464107600a7040b802b4005a082900ef80044111a088105d280a7c126201c700de8098c049900fb87d1800040012000b043181eac0eb6087303f682acc0f9e04f50001800b400220d97024c80464027a0027041d822341052088105d28213c053e0931076281ea410c207eb03ac8050404160d8700d5803440222026100c082d5401f60977045c8036c033a017b00c38227c047b05d7072e4036e18ba09310018800bc01b6091307eb801ca01b70c65058383fec14e6040d006d8019c11ee00768105c002c000207ed03ad81eac10c607cf043982acc09ea0003008c820ec001200110446822041f460ba5042780a7c126200ad00538205c13c6020b00de825dc116e098d020580b3415ee02c9022480c1c1bca0ddf067a810a409920b0c80dec278c09ea02a300de8071c155a0b2d068f8276c04c60ac304c582d5404aa025b018381124049604b103184082e102e07ed03ad81eac10c607cf043982acc09ea011900088223411020ba5042780a7c12620653012a8098c038e09770166803ec0bfa030080e3c278c09ea02a300de82cb41a3e08d504c583fec0287040d0224405060dc2086303d581d6c10e607ed055981f3c09ea002d00088365c09320119009e8009c0e2a0829041d834cc0d6a088d036b81ac411020ba5037b8213c053e0719049883b140f52086103f581d640d8206b7034781c040b8601d900e9807740e160141035d8361c019a01110130803ec12ee08b900e38185c0c1e05d702e78176c0baa03b903738227c0e0e06a50404805ec11de06f107688076c02ce070f012b8082c037a09e3040b800dc00a6014306464082e0e0a0bab024c81b64174a06d3037681a740dd60689037d81a640d9609df04ed8235413ae02c1008583fec0d1a00ef0078810340d8a044902a5835341312042f04c5836ac0d2e0307036381a840c620ec9016a812b40d520db7034881b7c0d0d01c7845c809840356088105d280a7c1262087303e7813d41d8a07a9043081fac0eb205f303298184c04ae03b90404823bc03b6016700ce805ec030e01c1872e8227a02cf09310018800bc02cd00fb843181eac0eb6087303f682acc0f9e098d074d8273401f5016780668059c11a20c8d06338010600a6004100dd406f609ea002d06e983dc40591016780888033418920b0707fd824b412b20a73052d822fc0082005280a0c1fb40eb607ab043181f3c10e60ab3027a804641076002d04148365c0932088100568029c102e09e3007d825dc150e02a3046a8272406ba035705618262c0666032d02c680c1c08920809016a81034081204af04778041c1b060a1b00878185c00f206330035816ba01f7083b043181eac0eb6087303f682acc0f9e098d020580b3405920449025c80c1c1bca0d4905624009e1076088d041482204174a084f014f824c410e607cf027a83b141de601830055800c4005e0d8700d58098403420b55007d80504004d00fb85d2820a404c200fb05aa8223411020873043181eac0f52086103f581d640eb607ed05de8095404b601810329808fc14e60617045c825dc1bbe0d728013c2e9404c200fb00888034c051200cd00c1820ec1102087303e7813d40f52086103f581d6403a601dd00b38185c0c1e05d7010580ee4113e080904778076c02ee0285011e808fc177200410013405de037a01c106c74059e174a00fb041d8220410e607cf027a81ea410c207eb03ac817cc0ca60613012b80ee4047a023f013a82ee410120c6b0020823bc02ce0027802980234004e0a7300a1c2344117e0ffa809ec1fb40eb607ab043181f3c10e60ab3027a80464107600110446800b410520d97024c82204174a084f014f824c41d8a08ad00c1802ac1b0e01ab00688044403420177009e8050402860bac80bbc2e94109e0931014f8218c0f56075b043981fb4156607cf0762822b409ea0119041d802ac1b0e026105aa8365c0932001104468060c035601a1006880a2411020ef30017800c4005a082903d4821840fd607590128836b4038e01c1040b8278c02ee0bbd012a8096c0302023f05dc829cc11ee08b900398365405ae097680bbc077402ee0bb9012b4094604c2028900c182e940ce6062b00bb82ef404b6023f00c0829cc1172097700ffc102c033702cd025a40606022200d10468823d41ff6017f8461801ca02ef01d900e98077404a2028105df8080403fe01bd009ac320402cd011985b1800e61fba0cde8001c3e8c0016084f04988218c0f56075b043981fb41566000900008000c0f9d) (ReplayFast.packedGroup 2 0x92b003480594030a017900c3831c40492064d0328824f4127e095504ac80d840a7a081680b2c04a4053e0931076880684005e013b05d782d0c18e200ef012440506112e087303e7813d410c607ab03ad81fb41566096d06c88381c0932088d055e80592027b03b302de81cbc0c1d00f987d1800040012000b04398218c0f56075b03f682acc0006))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x75906c3806ac019e00d100888098404aa025b01268092c02820977045b83c4c0302082901058223406020cdf009482af40772083b044f820240bae08ef0039801dc002a) (ReplayFast.packedGroup 0 0x38f0ec503d4821840fd6))))
def a17 : List (Nat × Nat) := [(1,0xc0050827012207002400e0030010), (19,0xe006a833018009c04881c00c205c02400e0030010), (28,0x6c03541840b70510280132092045022010c018), (32,0x5a02500e805401e00e0069032012007003701800a4048008), (53,0x5801e00e006b02000e006102e01540a004f), (109,0xa604d01aa0cc06482d013207d03a01b00c2054028013c09a048021010407003701a8088042018009002800c004), (124,0xe0066030013809103f81c00c205c02400e0030010), (125,0xf907803a01c00d406603241800a004e02200fa07503800e0030010), (140,0x7c83601aa0c205b82881400990490228110018), (154,0xd803c01c80d406603201640ac0540240108044018), (158,0x10007e83e41d00d805a82640fa035), (160,0x16007c83c01d00e006a028013809104382000e006102e0120030010), (161,0x7403601aa0c90630220090045), (178,0xb005301f40e006603000fc07d03d81c80c205e02e015409e04d02080e807003000e005402400a), (179,0xa083a01980a804401f40f607803901c00d806903201840a004f026812008404101c00dc06002901200880420180090040014006), (187,0x7401fc0f007203801bc0d20640278120084022), (191,0x13405a01d008a03c01c00d4048005), (192,0x3c01d00d806782801220850380120030010), (205,0x7a03701b00d5062026410a054), (222,0x29c0ce03f81ec0ee05e027813408c00e), (224,0x7b03c01bc0c904c821c0e0056), (227,0x3fc1f20f007403801b00d406603081800a20500270132092048822811008003f01f40e807003601840b8055026812008203e01e00e0030010), (255,0x7a03701b00d5064826410a054), (261,0x2680f907803a016809904a824411008503a01c0078038), (286,0x7f83e41bc0d7064826410e056)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5650335827ac10d20d690027822dc12da098d077380b24103a093300ac80a7c052a03f7043b826bc038b03c906f4405660ffa08ef0438804a410aa07dd03cc81d3c157a01a501358333c15e2092306fc4013e0ac207c30013813cc10e204e102ff813ec09d203b7042b81e6c0fbe075105418158c0aca066b04f5825dc009e0137814f82cfc15f609db078b803ee059200e384c080c22009f07df03a881e6c10ae0977045c81f0c193e086b0438821a4025209610436805ac10de085505fd82f9c17be0bd701db81ff40fba079903a7819ac157a01a500d5806c404d600e3064c8030404aa025b051b827f41bf2024b01ff8248c0c6200bf002781484019608f104cc800c4005e10348071c06cc035a01a50434804a412c2086f00bd805ac0ffa07c3042a81f740f32074f00ef80744103a0afb0491833341f860ffb0842804dc12a2095300ac4009e0ac207c301db8215c0f3607df03a882a0c0ac607fd064f819ac13d6014d018080c0c091e049b0434821c402da0027045b825b4131a0f13016680b3c0592081d0436826a4126608ef00ef837a41bce007306fc80fdc04be03c9057880a5410ed002782b081e6c10ae075103e180edc13d607df00a68126c10e2048f0434805b40b3a049d054180c0c193e086b02b181ff410aa07dd03cc81d3c0aae054f02b2819ac12ee08b9069d8260414fa0987041880b2410de09db046a82724167e03ff014f8248c004e086d055e80694199a007b801b8017e06b208108013c1f0c0fbe075103cd8215c12ee0d3b041880edc06060981077281ff41246029f0498805ec05b609870172821a402da096101808215417f60be705ef82f5c0f32074f0609830640fba002d040e823bc03b600cb0018800bc1bb20c2f05ea8309417ba0c1b060b8009c20f2007b008784012004f0857042a82f9417fe0beb05f6822cc116a07fd0477820c410d2096103e180edc17f605c300ec8074c03ba061501028009c0b9e03bf01e482d04180608110605823ec006e01c500718316a004f083103fe821dc1af60d3f01ac4002e0cd609eb07d180c64064a0327018a81d240f86078d03d981f040f9a0dd1024a8158416b20d8d07548169c16be07c5048e8276413be0a3500b680b1c001604f7026e813940f9607c9002f81f1c1cc201ad01358060412da01a702258036412fa0ffb007d8245c004e025480d3c288c15110181873b825da017b098502254017e0f9207c3024a8374413d6056103358363413be02c703e682d640f8a016d04ec8247416be05a7075481f040f66078b03a381e340e920b73083480a9408ea0589015781f4c0f6e0977022580a54116e041304be83abc034e01b10135803ec028e025505db8242c120609350497824cc00be00bd0693403ee03be01e105ab81ee20017031903e1812541ba209eb02b0819ac1b1a09df0163828c4146a09cb048e8169c064a07cd03e081ecc0f1a0749018a80c9c1f46044706fe8288c08ea0977050d81f1c00160027814a8086a0017066b03e181584088a040b03e48002c1d520b5903e681f1402da051b00948104c0b4e0447051182d7c0f8207b303c681d24048e016300ae81f2c0ba206170308828f415420a3f052080f940f720a6904998267c04aa08e101358098c033a0b4300c3803c409fd000b80ef8078403ae07b901d78183a0013000107d180024001607ed03ad81eac10c6087303e7813d40006007d0440803e4092608a500b68009a01f3086303d581d6c10e607ed0559842b200fb0ab30245811141b220ab88013c002c109e0fa3014f800240002087303e7813d4000601810446824c410c607ab03ad81fb415660ec505d282204004e0897007d803e4115a01c70094808fc12ee013b041d801f4015a00c507688098402f60187012a8096c049a089f0125829d20277086303d581d6c0fda0ab303e7813d41e2603ab066f835140416089f0081c06a41579007d80058213c005e0031043981fb40eb607ab0431800040012000307d182e9411020027007c822b4038e023f04bb8047c156607cf027a83c4c105206b104c6822dc0302088d0094803ec0e060897037181b4c0dda06f7014f81c640d3a06eb0344824c41d8a07a9043081fac0eb206c1035b81a3c0d3206b5041d802b4014600a7069981af4102e09e3016480ab40552007d00bd805e4030e06e5044f829cc0de605d70384804ec04ba025f010581a4c060e030106a480ee40d2a06a50404823bc007e0077066781a7c00a6006904658040c0c92058f05868103c04cb09bd06b24040e0d8e0c6d063881a2c0d4e06d905d581c540dae06fb036581c040c1206530385806ec0e26025103878040c0dfe0680808fc1b0c082606c48081c1b1c04ca068b035381b64175606d702c980d2c0dfa011f063981a04189a0103036140946049201cd830f82ad20377093d049f806ea027708ad049881eac0eb6025501268377200fb000b04278071c107600a7040b8000c10c607ab03ad821cc0fda0ab30000800241f460ba504408009c01f208ad011f825dc131a09e3016480ab40146002f001881f3c09ea0f130414822dc0302088d0094803ec112e029f049883b140f52086103f581d6404a2026b012e8097c04ca026300d08082c060203b90404823bc00e600770667804ec00fa0baf05a18014c18de0a7300778232c1d06059304a68073204a3083b00538205c055200ad03e781fb40eb607ab0431825dc1e2608290094822b4053e0931012a8093414d6025100d48082c060e030106a4833d407720aed040483b2c0c9a064f04778185c0a5a034b003b81cac133e027584fc829a204a308ad055e80684113e016302eb83b2c0c2d023f843981f3c09ea01810446804a4112e0fa3014f8218c0f56075b03f682acc1ed60b6300a082cb4107601ad00538205c13c60d1f05438262c11aa0a8080c0c218c0f56075b043981fb415660e0700c0825da038f000b007c822b41f4600010004821cc10c607ab03ad81fb4156600030013803ec112e088105d28213c053e093103e7813d4038d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7fd00e3821b41e2e0abd0169806ac035a0d11006583fec005e103680e3c0c0410e2002d040e823bc02b2107900d48097c03420b5500b08183a02b305c300ec8183a004f056103ef8215c0ea2079b03e182a0c004e004f84c782dea004f056103e18009c09e608710274821b402d604e104378327c10d603b7042b81e6c0fbe075105418155c0ac6) (ReplayFast.packedGroup 1 0x71e17ae079b03a881f740f32074f03ef8009c0cd609eb04bb834ec14fa098104c380b6c1062086f0164805ec13b608d504eb82cfc06920931012780a7c042e))))
def a18 : List (Nat × Nat) := [(4,0x60027012207002400e0030010), (5,0x1f20f106082841380910380120030010), (19,0x7c83c41d20c1050027012207d02400e0030010), (39,0x1e20cd0500244110010), (47,0x7703201600aa053023809002e), (61,0x1dc0c805802a814c08e02400dc052027), (62,0x74036019a0c906102881400920488228090010), (94,0x7403401920c4047822010e048), (113,0x5c0280132094047822010e018), (124,0x1e00e806c03401400910380120030010), (125,0x2e01600a004c825012208c044021c030010), (129,0x13507002000c205c02b81540a004f), (143,0x714192085), (155,0x10007c83c41a80c806082e01600a004e0264122088043821010207d0308120030010), (157,0x7c83c01d00e006482dc14009104282000e807003081700aa05002780f0070018), (172,0x10007c83a01b00d505c01f40ea035), (192,0x7403901a80d006603241840a2049023c114088042015409a048), (211,0x77835819c0c706102180ae04f), (221,0x5a01d007803801ac0d2048), (226,0xff06703201820bf04f023c10c048), (227,0x61007c83c41c00d806603201840c105c028013809904b825412208804201f40d806102e014009e04d02400e0030010), (230,0x3fc1f609e04e024811407b), (296,0xbd03fc13c09c04902280fc07b03901a80b403a), (306,0x1ca0c404a0230110085), (314,0x1fa0fa05f02ec1640aa)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdbb06a54009e0cd20f85046e826640ee607830019819640f12066d0330824c40ef204f502b08335c0e86074503ba81d9c0ec6076103bb81da405f203b301dc83a340ede076b00688098411de0923001381dfc02d601df05db8095400e60077056b8258412be0017000a824ac0ef60a7305dc812241f3e0b11045c8250c1e0e04468013c1e0c0ee6093103bc815840e8a076303bb81da41672077b04b0805b404aa0ef3028f8077c0efa007505a84002600020fa30004827ac004e07ed03ad81eac10c6087303e782acc09ea03b7018c8053406060def02498229402a201a507d180004017e002703e7821cc09ea01510004827ac076e031900878225c04b207ab043181d6c0fda014d0249822940916088100b682e9415660def0446812640606030100a0825b4131a0f1304be80b24105204490499804ec04160cf5012f8133404aa0b33039a82bba02830897043981f3c063207ab043181d6c076e09eb03f6813d4029a0493045283e8c0916088100b682e94156603030180825dc1a120d8b00a082bec0c1e026b039a82e9a021f087303d58218c0eb607cf03f6813d4029a048b04408124c114a0ab306f78223406060301001680b3405aa082904bb824cc02b2098104c38262405920ebb02248235411de040d00398043c1ff50151805f8009c10e6000903e780c640f56086303ad80004076e09eb03f6813d4029a0493045283e8c0916088100b682e941566030103378196c0cc601c7044b8086c12ee0f130414824cc03be015101054086e0f9e0319043181eac0eb607ed055980edc09ea030304c38086c1d7501c783ad821cc10c607ab03f682acc13d607cf018c837bc111a03b7027a80534092608a5032d822b40306066f02458220406060301008c82cdc059a083b044f825dc1a92020104c08261c13120b2d016483aec089208d5069f81034102e0d47014583fea017f00270439800240f9e031903d58218c0eb6000101db827ac0fda04f500a68124c114a0ab306f780c0c1f4606cb00e3802fc034b029f014a80fdc07ea08ad04ed80f24215500bf801383e8c000200090439815b40ad6055503658071c017e0897040481f3c063207ab043181d6c076e09eb03f6813d4029a049304528122c1102016d05d282acc060201a5045b83c4c059e08290499823bc03be0d850102c01cc15de015080d2c009c1f4600010004821cc0ada056b02aa81b2c038e00bf044b820240f9e031903d58218c0eb603b704f581fb409ea014d0249822940916088100b682acc1bde088d024c80c040f52086103f581d6412ee0d09045c834ec1a16021b04fd82bec1076089f059880f2412460abd040b806941d6900bf8404821cc0f9e031903d58218c0eb603b704f581fb409ea014d0249822940916088100b682e9415660def044680c0c060207a9043081fac0eb2002d008c82cdc059a0829041d8227c12ee08ef06a4805ec1172098104c382cb4059209db046a80ffc07ea00bf014f8248c040a0277012e8098c200a0cce813bc24cc16aa0615039a8407a040b089f041d820240f52086103f581d64040a0277040b800dc20320ccc813bc227c10760205044680f24115a05f1069f8285c06b201c980e481662038f056b040481f3c063207ab043181d6c076e09eb03f6813d4029a049304528122c1102016d05d282acc0602066f032d8198c038e0897010d825dc1e2602cf04148091e126608ef0120c077c047f023f012a4086e112e075b043181eac0fda0ab304f581f3c06320def044680534092608a504568060c09320303069d83dac1a1602e5041d82cb4113e0201055e834fc042f028d06a38205a038f075b043181eac0fda0ab304f581f3c06320def044680edc09ea014d0249822940cb608ad00c181bc40bea070902fd81c140c0e070b033181c4c0e2e066f038c811040d8a043b0364815ac101206a502b681be40916088100b681bb417560ba5036981bdc093206d9036b81a7406060301037581a240d6e068f034c81c04005a0119059b80b3405aa06b1041481ad4107606e7044f825dc0d22093306a4834cc0402098104c381a541a7e068d059680b240d4206a7040b8351c13b603590561829bc051a029100e480fbc0d760abd012b81bf40d7e06e101208032e0e2206808013c002400020fa303358002c004e00cb03e1837441b0100cb80008002400160cd70027800040012000b07d18009c19ae000f03358360410e20c9f01db827ac038e04e90270821bc0196096d04c680b24042e029f01fb80764048d021784c6825b410da086b0438821a40252016d01db819ac13d60abd00d4809ac04360931010b8207403be0af1013b827f40b5a03ff0142c0d44048f09af06f44085e131a086d04348215c13f60ee701658091c156e01378698835a2019700010004819ac00160fa300138335c1b0201c70270821bc09d2086d0007821c40f360751042b81f7c076e09eb04bb804dc0cd60cd706c08327c10d6000f0438821a40252016d01db827ac157a01ab00d6809ac051a021b04988093c019603ff04fe827ec042d00cb8498836040fbe075103cd8215c12ee0869042a82fec17ce0bdf05eb821ac0fba079903a7802fc01960031001780a14054302a10617841ec184a0ffb060d80a4e01ae0c168142c360410d6017b04348215c10aa0bfb05f382f7c17ae079b03a881f740f32074f03ef827ac155a02c902d6823541ff600d7060b8306c184a0c2f01e680f04078e0877041880a06196a02328123c24c40e5a0af0810dc0edc0cd60df9059f82bec12360217857882072038f000100048002c1f460027066b8003c0cd60d810438821a402da0c9f01db827ac0602030300e3825b4131a0f13016680b3c0592081d0436826a4126601df06f480764042e021b014f82bc411de023f812f801ca0437079b03a88215c0fbe108e810bc0edc19ae030107d1827f41b6607350307407660cd60b3f01fb8277403a3035102d64071e19ae03b7018180c04193e086b0438821a40252016d04b08215c10aa0bfb05f382f7c038d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x97704be811140912048302d181dec017e077c8087c1e0c0ee60cd703bc8064c0efa0183008781dec1de60919005f4043e0f060cd703a281d8c0eee076903bc812241f3e044703c08262c02ba01f0805fc1e0c0ee60769009483bcc1b760f8c803ac1e0c0ee60931066b81d140ec6077703b481de4167202cd03bd825dc02da019303be804a41de6) (ReplayFast.packedGroup 1 0x13c1dcc1262076503bc813d40ac20cd703a281d8c0eee07690334819640cda078307c281e24006609a104d18009c060a007503bf805ac021e))))
def a19 : List (Nat × Nat) := [(4,0x27012207002400e0030010), (19,0x8083e41e20c0050827012007d02400e0030010), (58,0xf107403801b00d506002e013209504802000fe07d02400e0040010), (101,0x8003fc1fc0fc07d83e81f00f707a03c01de0ee07603ac1d40e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383100fa), (135,0x3c41d00e006c0300170099048023810e08003f81700aa04801e00e0040010), (155,0x7a83501980c8062830812808c04402140aa04d), (228,0x7f03c01de0ea07303380fe04f), (232,0x10007883b01d00bf05802bc11e070), (236,0x3e41e20e806082e01600af050023c0e0040), (258,0xf906082e01680b005002000fa074036017008003c01c00d4048014), (267,0x5841fc0f006082a812e09104382000fe076038017809e02e), (287,0x7e02d010007d03a01b00b803c01c00d4048014), (288,0x7e02d010007d03601700aa03c01c00d4048014), (291,0x3f016808003e81b00b805501c00d4052014), (320,0x17e07f03c41de0ce05702000fe05e02b813c082037), (322,0x3bc19c0c805f823c10c048), (329,0x155011408402a813408a00a), (336,0x5d40a6033014409c049024411e08a04382100fa06102a813c09a02200f007002400a)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x773049881dac124600ab006481d9419ae074303ba81d9c0ec2077903c2822e40326077d009483b3c02ce01da8003c00240ee6000103b281de409ea078502b08335c0eee076907d18009c001a029f014b80a6c0f060789024880c8c088a0aa702b98001c002f060f0308828841b05000783b981e140ef205610248809f40eda09210553815cc0256077d065a81d9409ea0cd70222824c40e86077503b381d840eee076901d980eac0772076f03b881dac11de00b5001b82944019a00cf00688014c00ba00070646822f400e601df00f181dfc0c2e040906c1400361f460001000481e14004e0773049881d940ef204f502b08335c0e8a076303bb81da4002e003303c18124406460313022381114154e0a23008381dfc001a097704be81014021e0305028881dec04c20961009383c1c099204cd02a3818440c32062f05d34049e0ef204f5066b81584088a076903a281d8c0eee0977020281dec12c2040f02238288c19a6057506b88286c0ba60611030c816c4174d000d8000800240f0a077902b081e0c09220aa7008381d9409ea0cd702228111c178a0bd107d181dcc1262077703b4825b40326098907ae810bc1316077d018281e041a9e0025058281dac124600c50144800340ef60b590201827940eda00ed03c48062c00a900ed86af815cc1b0605b5030c401560f120d5d01018068a001b0127008881e040efa077f03b481ddc0ece0775009081e140ac20783024882a9c16be076103b181d140e860c13060e82fd412c200d900d2805c41f960c45051c82d6408c2045f023183094184e0c3304e6827940a8e0bc7060f82f3c0eda0cb500c682f24182e0c390741823c4001a0c49061a830bc11f60055061b82f5c17960bdf061d8301411820bcd04ce803b4025e0c3d0254830fa020f076503bc813d419ae056103c181244088a044703b981d140ec6077703b4810240816097700c9826241eba077d018281e04096604b10307818640a8e063f0104806340f120125073383e2c0ee2076d003ac174c15310033800b83e8c0002000903c28009c0ee6093103b281de409ea0561066b81d140ec6077703b4800cc00ea077f00b58041c0ef60a39024482d641f3e0b11022381114154e091904e881e040efa040502038288c018a017b00ae8069c0356014f00cf826240a7e030502338353c004a0a2b05508051c03ae060e8083c3e8c0012000103c28005c00ea077f00b581dcc00660027049881d940ef204f502b08335c0e8a076303bb81da412c20107024880c4c088e044505538288c02ea097704be8043c060a051101308071c1e0e04cd030881cf4174d01c783bc813d419ae078502b0811140ed2074503b181ddc12ee040f022382a9c1446077305b98334c0aea058703c481e041ae20a1b03b6805f40ba60f8b00d1c07b40c21017583b281de409ea0cd702b08111c0efe077304b68064c13120f5d04c581df4060a078100948353c02f6015d05828068c0ed601ab05be4041e0ee6003303b281de409ea0561066b81d140ec6077703b483e14134209a304d28269c060a010704bb825f4088a0497024181df4021e00c5076883bcc0356017b03c4837fc152607808087c246412460a0e8083c1dcc0ef204f502b08335c0326010f03be81e2402520e8b0768805ec0f0205d70747401d60ee60033001381d940ef204f502b08335c0e8a077503b381d8c0eee0769059c81dec00ea049101898111c088a012102068102c034a097700c9826241eba077d018281e041ff604b300d68129c0c1d007583bc815840eca04f5066b82ce40ef6016d04b081dcc0066002703a281d8c0eee076907c282684134609a504d380c141d7a0075016681dbc0f12097700ac83a2c0326077d0094839d2002f0fa30000800240f0a002703b9824c40eca0779027a8158419ae074303a281dd40ece076303b081ddc0ed202f901d980eac0772076f03b881dac11de0923008381e0c092205110189802d4088a0b5f05538033401a600cf0068809840242017503bf8077c00e60017000a8309c183e0c1704b681014182a077b001f8258402e20053012d80954118e08c507548023413ca076d002e809bc0b0a078880bac1da40eee076703ba804840222028903bc813d419ae056103c181244088a093103a281d8c1672040902068102c0ef6097704b08064c1eba077d03c0806941f960c4900ba805c411fe054700c68071c1abe0a99014081e22038f05b3025d8291c094a0a4b04cf814cc037706450534406960e86074503b181d8411a608d106138307c182d012185fa82fa417c20bd900a08236418610107800481dcc0eca000101dc81dac124603b303b7823bc07560771017c83e8c0f0a0027049881de40ac20cd703a181d140eea076703b181d840eee0769001980314019a00d300678034402220261009081dfc02d601df0039801dc002e0015003380504184e0c1f060b825b4182a003f00298231c118a01a504e88273413ca0d6503b683f4c080a041300538241c120a077b00468017404b60ffb0083809bc0efa049705b981e22034b000903b2800040756077101d981dbc0772076b047783e8c0ee609310491800cc018a00d103c28009c0242077f00ef801dc00d20067003980054002e0cd703b381d840e8607750790805ac04c2077902b082d640ef60961012a8096c1d52024b02488125c09060f85076883b4c0efa08dd00bc8060c18e20c6d00a8c06ec0491014185fa82fa417c20bd9061682f5c17be0c0504608265c11b60c308090c1d940ef204f503c28158419ae074503b181ddc0ed2014102418048202830773049881d940772076b0491800cc018a026103c281de40ac204f5066b82ce40ef6016d04b082d54022200cf01d981dbc11de03ab03b880be40e86077503b381d840eee076903be8076c017e0491029f8111c088a0409020683fec120a0141055382794196a052680a0c2d541d5205a702d2808ec04aa0a2305188077c1436013b8521812ea017f012903b98031403560ef3078d83b440f12021900bd83b640c2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16b00ef8095412c2077b024483e7c00da002780ae81e02001b0fa3000481dcc12620765000080ee40ed6092301d581dc40f0a065903c4802ac0192026102fe818240cc2066901d981dbc11de0779027a8158419ae074503b181ddc0ed20b3903bd8258402da0255012b8077c03a601dd0006825dc059a040b025c83f1416a1000d83bd805b412c2) (ReplayFast.packedGroup 0 0x1b065903c4802ac0192014f0130800340efe))))
def a20 : List (Nat × Nat) := [(3,0x60028413807002400e0030010), (6,0x4041f80f907883a01b00c906103001720a20500270132092048022811008003e81c00c204802080f007003701a80c0030010), (11,0x4001fe0f907503a01b00c506102e0144078), (19,0x1ac09003081640aa010), (42,0x5f82000fe07c83a01b00b804802000bc057027810405e010), (58,0xf907b83c41de0e406102dc15e0a2), (95,0x4001f20f407403801b00c004802000d206102e013c09a03c01c00c0040010), (118,0x8003fc1f20f107783a01c80d806102e016a0a2), (135,0x7402e01200880428104062010), (144,0xb560c20510278084022), (157,0x7b83d01e60dc06c0354128054), (160,0xb560c20510108074022), (168,0x17a0b403e81d007e03d81e00e4070034816809003a), (210,0x16a8138090042013402000d), (221,0x7f83e81de0df05e02ec1640aa)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2f00c28001400460c47005481dc4172e03c503c080fec01ca07330741402a6015200bb01fd402fe076e09fb00568095403be00b580f082ada015b013d0782402ae059602cf03b78029e126600a380ef8348a011b0129055e837fc033a078105998060c00e705d703c4401a60eca0311019080c7c0ed2074503b181ddc12ee077903c2819ac1bea0b5903bd80edc09ea0561066b8120c19a6106f022381114154e078103c48109c0846097d0207815d402ba017d075780c14143601b306b88174c05d20b330033c07b402a9004383b28335c1bea078503bc81584076e076903a281d8c0eee09770507819ac09ea040b01668084c088a04490182816b409060a2303be801e41e0e0b33030c82e5c05d605bf02d981dc41abe0a9903c481db4030601ef069f400360ef6016d04b081d94076e066b03bc813d40ac20cd703ba81d9c0eee076904b68064c0efa0129000680c0406060989017180b6c088e0781009081244034a00428029c06b41579000d83bd804a412da016d04b081d94076e0779027a8335c0e86074503ba81d9c0ec6076103bb81da4063e0321018880484034a000d03bf8014c08920989021580c140f02002500bd82af4207600d7060b8307c184e005d849a8310a00a70d37006c8183c02c60fa68018c11140b4a0015851a8299a001b076503bc813d419ae0015075e810440019001583bd804a402da02e3008381e04035a0ec08006c1dec0252016d03b281de409ea0cd7018283af405aa076f00ac8168402f6019d00d4801cc11f208ef058b81daa000f000907d181dcc000e029f00184001e000e000903b28335c00020779027a800340606078502b081d140ec6077703b481e0c002a049107898010616da04468018c001c00120765066b800040ef204f5000680c0c06020fa303b9824c40f0a056103a281d8c0eee07690018825dc1e26010f04be80b34059e076f0222811240efe01df0248812240906016b06d281dec00f2078904b0819640c220619002980104019200d1050981dac13d20a0e8020c1e2400f2077d03a281d8c0eee0765002081dc41a8a02dd01ed81e041e0e01a70508828540c9e0a6b02e54014e0ede09d3051b8283c04aa025f07f4400c60eca0cd703bc813d40606030103b9824c40ac2077503b381ddc0ed2096d00c982d8c131202e304c08261c05b6077d022381e040242049102448125c0ef6096100b68069400620043801981dfc007f0abd001bc06b41501003383bd805b405c6078100bd8335c0ef204f504c481124020e04b300d68183c02c201a08018c1dc40ee60459032c8168c0b3e07890100836f41ab6076c8006c001c0012077303b2800041f4603b3000a80a7c001900158000800240eca0779027a81e140ac20cd703a281d8c0eee076903c1819a409220447022282a9c0a8205430511811c4002a09770783800be12fa0029826480c1a002b076504b682624060e04b106a7400360012077303b2800040772076b049180ecc0ede08ef01d581dc4000e0fa3049881d840ec6074503a18304c183a0779027a81e140ac20cd703ba81d9c0eee07690006800bc0efe016b00ef800cc12ee003100d58033401a600cf00688044404c20f210039801dc059e00150033801a4060e0c2500a08309c183e0c15001f800a400a608c5001b8010c092200b5022381114154e008d003c810141446021103bd83c1c0c2e09610264809540c5e05488021c1de40ee603ab03b880ee40ed60923001b81df40766076f000a8077c02d6093103c2815840e8607610021812240ef60da904b08096c04aa024b051b805940082018500bc8023418e20c6d010880542008703b903b58248c0756077103bc813d40f0a0561066b81114154e0405020981dec1b520ffb03c48241404fa058505dd81db2006f078502b08120c154e0b7302c3816240eda0e3f002e400c60ee6076b0491824c40f0a056103a181d140eea076703b181d840eee076900628361c006200ab0053802b40146004103c481db40282091d04e58274c146a0a3705188160c04fa0c27012a8360c06ae0fc703248120c183e025d0021826c4182a0053046280af200670fa30004800bc0efe016b000681dcc0eca000101dc81dac124603ab03b880ecc000e093103bc813d40f0a0561066b825b4032600bf00c78353c0efa00c903c080c1c03560989022381244092e0abc8017c00240ee60765000080ee40ed6092301d981dbc11de03ab03b88001c0ef204f503c28158419ae074503b181ddc0ed20fa3001781244088a003705cc400be1f46000903c281de40002056103b2813d419ae0b3903bd805b412c2000d03b980ee40ed6092301d981dbc11de03ab03b88001c1262074303a281dd40ece076303b081ddc0ed2002f04bb822dc059a0213020580c1c088a0449024b8120c0efa003300208032401a600d100888098403b60b55003c808ec0c2e0215039d81c7404220a77006d401e6144a04cd0783401060f0a00ab005381e240eda09e505ca400be1f46000903c281de40002056103b2813d419ae0b3903bd805b412c2000d03b980ee40ed6092301d981dbc11de03ab03b88001c1262074303a281dd40ece076303b081ddc0ed2096d00c981df4025200330018800bc017e00c9006680344022201db008380c1c05aa0fe90039801e403ba006700a08309c034a0c1f058383fec182e0c6d045f80102020f096d03bd8335c0eea076703bb81da40ef20989016d811240242040d00d283fea017f078500558029c015a078903b6827940b0605ad0036c272c1519003783bc81d9419ae019303be825b41672077b03b781dcc1262077503b381ddc0ed20447022282624130a098b020680c1c08b202d50064803440222007907fd8019c028201a48019c1dec02da096103b981d940772076b049180ecc0ede08ef049881de409ea0cd703a181dd40ece076100628098403b60b55005f400360012077303b2800040772076b049180eac0ee203b303b78001c1f46093103bc813d40f0a0561066b81d140ec6077703b4819840019) (ReplayFast.packedGroup 2 0x255012d828dc13fa05ad0011801e416660619039a81cfc0b6205bb01fd8357c15320eda8011c27f40ede01df03b280edc0ef204f5066b81da40e8a076303bb825dc141e01a9005580c14035e01ad03bd81df40252076703ba8048402da096103b081d0c18260c1d022482a0408260913046982ebc184a0c27060f8305400ee092b046082f7c17ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcd707d181da40e8a076303bb81e141bea066b05ac8003412ee056105078010c0efe077b00b680c7c0642006903be80234035200ab0182809ac06220961005f81dbc03be) (ReplayFast.packedGroup 0 0x8e0002000701db81de409ea))))
def a21 : List (Nat × Nat) := [(3,0x30013807002400e0030010), (6,0x3e41e20cc06082c013809004382000fa06102400e0030010), (10,0xf107683501980c506102100aa04d), (17,0x50827013209004001c00c204801e00e0030010), (20,0xdf06c035c18e0a004c8250110018), (23,0x1be0d806b831c18a0a004c822010a018), (24,0x8003c41d00d806a03401980c906102c0110084038015409a048), (25,0x8003e41d00e006a833017009c04c825c12a09004382000fa061028013c090010), (27,0x16107403601920c604401b00b8055028013409000c), (31,0xe807003601920c604402000d806102e015c0aa050027813409000c), (32,0x7403601a00c9061028812e0920450220108048), (33,0x7c835418209004302000e006102400e0030010), (41,0x14d07002000c205c02b81540a004f), (46,0xb082700fa05c010007402800c), (51,0x15606b01fc0f205e02c015c08c016), (52,0xf9067830414209004302000e006102a8120030010), (54,0x3b81da0be05802bc10e02e), (57,0x1f20f706b82400fc010), (60,0x3dc19c0c704b824010c010), (70,0x16008003e41d00e0064830413209004001840b80550278134040010), (81,0x13405a01f40aa03c01c00d4052014), (83,0x9a02d00fa05501c00d4052014), (84,0x8003041780b805800fc06e01f), (85,0x26809904a824010a07d02a80e0052010), (86,0x10007e83e41d00d805a826410a07d), (90,0xbc05c02d413208503e81d40aa034)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x6a9040c81b24089a06a103458101c0d8600d7036880344035600c70058802cc0e2a08af035e80e641eee03a102f6817a40ae60a7f01bd80de406ee0367038381b9c114206ff02d481c440e0a09e10355834d402f60655051781bc40e2606cf0342403461472085102b38202c012200ab004e815641e3600d100ae8048c114200d9022e817a401b705a906568357a01b30819042883ce41e7608ae806bc28e4113208510230804a408be00d100d58031c016200b3045780e641eee03a102f3817a40ae60a7f01b1822840b52099f0571818e401a708e1027f40346157a019d04508061c030604d10067c17a4115d00c984f6812540ab200c504478226402d6085102b38202c124609310170825b412e609750665838841106096106798393c02520efd04c582284157602c700d5806b413be08d504e48031c02160e710077803c4115e03db07bb815cc027100c5844c825b4199602a5021280b1c089a098f020e80364110500bf824a827b4017e009b0401805ac03ae01630064820041e3601ad00d8808dc028e014901128259c019e080300b581f540e9607fb03c8822e4199607ff04b08393c02520efd040280314058d00c98401825b4199602a5021280b1c089a098f020e803640ffd00bf824a827b41092016b00eb8058c017e0847078d806b40362023700a380524044a096700648033e131e0407016380336130a044c8064c212402d6083f03eb81e4c0e9a08b9024a8332c13da084507f3825841c9e012901638212c018b08d500f984212017f084904b68332c054a0425016381134131e0a670422402ae015608510405802ee0122083c8055c02ac01360093804981fda015707f9004ac0254105d00a1804f83d0c1e6a07f8804fc3a8c10a1009d800382144013a080a8003c027c014207f88002c3e8c0002000903c281d940ef2076903bb81d8c0e8a0cd702b0813d4000e0df5033580edc16b2000d03c180014052a029903c482ccc0c1e0adb051d8175c00860a3502df8170414420e730224801dc0906096d0783401de0efe077b03b28335c0e8a076303bb81da40ef20d4f06c580c1200870d8306af8008e146205ac8006c0edc09ea0561024880c7c16460447022280c0c12fa0b6c8002c3e8c0012000103bc81e14000e066b06fa82d640ef6096103b280edc09ea0561066b81d140ec6077703b4805b4001a097705078010c0efe0005018080c0c1e26097d005581dbc088a0449012f824cc03be0483003c809541666073506fb4001600120001000383e8c0f0a0df503bc819ac16b2000d002181dfc0eca0cd702b080edc0ed2074503b181ddc12ee0a0f03bd805b412c2076103a18304c183a04f503ba81d9c063e032101888048400d2077d009480234035201ad00d7802ac060a0023048d8245c126209350497824cc1ff60b07054080fec184a0c2703b78104c11820079060f826ec17be0b33060a83594070e0bd700748277c13de03910617816b415ba0185000281ca40239002380048008c0ec9) (ReplayFast.packedGroup 3 0x1f04b3807cc18ed00c584b08212402c601d700b580314046e026b0112807b410a60ef90068c02840193091b012a4031612c2084900b18075c02d6019f07578214c1df200a1048d80954017f026d0133802ce1c2e02248050c26ec05960387083682ada0137009f005083a840f290097804e827b41fe202d1071c83edc060a009b04c981fc412ed009186e881254199606eb00028159c0156009d035c815a40df206a504f6838840db60559034481c640d820fa3034781a640d96070104ba825cc05c2014d005081a5c060a031b018780c74200e02d3037b81a6c0dc60691005f821441016089904988025c012209230558805ac0d5e06b3006281b5c111e00c904c7828e4058e02a304c28260c054e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd7871582032017f096104018058c03ae016b00cf83abc101a0ef9005f82caa013309ed024a83884013600970055802740f2607d703ec820fc0ff20849071c805340132016b00eb8058c116e0f95016583b9c0636031d042280c140826096101738212c018a0847000fc3c6c02520fa700d6806c4046e0b4304898234c028e014b0112803bc18a2) (ReplayFast.packedGroup 0 0x2c6162a07f3072f802fc0356026b006382e9c0162))))
def a22 : List (Nat × Nat) := [(2,0x13807002400e0030010), (3,0xc005c82a00f2039), (6,0xf907883841920c206082881320920450220090018), (15,0x1f00e4070035019809404001e40e806c03401840b805802b815409e04d02201080680220100060024004), (17,0x4001e20ee07583a0160070), (33,0x8003fc1f20f707903c41d00e406102c0144070), (59,0xf507403601a80cc05c02d01380900420120030010), (72,0x7c03c41d20d80648300138099048821c1000700308120030010), (73,0x16c0a803c8104072028), (74,0x1800b603c8100072029), (75,0x7c03c41b00d506483081800b5054026412208a0440218072018), (76,0x3e01e20e406c03241840c00540264124091044021810007d03c81c00d006102000e4030010), (77,0x3e01e20c906103001680b00540228110039), (78,0xf806002e4150039), (79,0x1f00c005a02a00f0039), (80,0x3f01f00e406a02f01700b504c82140e8034), (85,0xf806002d8150039), (88,0x7c03c41c00d4068033c1800b0054024411808804001f40f207003601a00c205702a813408804101e00a0040010), (89,0x2f015407c035010007903a01a00be05c02c015c0aa044), (93,0x1f00b603c0104072029), (98,0x7c03c41c80e006a033c1800b805a826412208504001f40f207003401840ae04d0220100068020), (100,0xbe03f017a08003e81d00d805c), (102,0x6c03401920c4047822010e048), (103,0x1f00f706b82dc0fc078), (104,0x5f01f80f807203501700b504c821410007d03a01b00b8034), (105,0x1f40de06e036c1a40ca), (107,0xfd078834019e0b005401f80e0028), (108,0x3f81f00c0057029813c09604001e00bc04f01c80a404000e), (109,0x10007f83d81e20ec07203401840b705a82c014c0a204c82580e0036)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2141 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2141 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2141 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2141 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2141 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2141 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2141 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2141 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2141 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2141 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2141 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2141 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2141 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2141 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2141 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2141 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2141 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2141 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2141 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2141 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2141 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2141 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2141 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2141 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2141 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2141 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2141 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2141 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2141 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2141 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2141 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2141 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2141 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2141 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2141 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2141 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2141 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2141 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2141 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2141 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2141 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2141 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2141 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2141 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2141 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2141 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2141 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2141 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2141 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2141 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2141 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2141 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2141 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2141 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2141 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2141 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2141 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2141 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2141 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2141 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2141 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2141 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2141 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2141 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2141 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2141 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2141 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2141 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2141 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2141 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2141 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2141 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2141 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2141 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2141 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2141 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2141 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2141 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2141 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2141 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2141 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2141 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2141 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2141 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2141 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2141 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2141 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2141 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2141 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2141 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2141 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2141 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2141 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2141 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2141 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2141 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2141 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2141 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2141 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2141 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2141 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2141 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2141 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2141 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2141 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2141 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2141 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2141 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2141 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2141 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2141 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2141 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2141 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2141 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2141 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2141 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2141 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2141 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2141 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2141 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2141 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2141 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2141 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2141 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2141 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2141 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2141 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2141 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2141 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2141 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2141 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2141 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2141 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2141 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2141 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2141 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2141 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2141 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2141 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2141 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2141 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2141 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2141 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2141 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2141 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2141 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2141 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2141 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2141 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2141 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2141 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2141 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2141 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2141 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2141 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2141 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2141 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2141 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2141 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2141 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2141 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 2, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2141 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10306) : outRef i%2≠0 → outRef i/2<2141 ∧ newAt (outRef i/2)=i := by
  by_cases he0_81 : i<5184
  · by_cases he0_40 : i<2560
    · by_cases he0_20 : i<1280
      · by_cases he0_10 : i<640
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
      · by_cases he20_30 : i<1920
        · by_cases he20_25 : i<1600
          · by_cases he20_22 : i<1408
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
            · by_cases he22_23 : i<1472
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
          · by_cases he25_27 : i<1728
            · by_cases he25_26 : i<1664
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
            · by_cases he27_28 : i<1792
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
        · by_cases he30_35 : i<2240
          · by_cases he30_32 : i<2048
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
            · by_cases he32_33 : i<2112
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
              · by_cases he38_39 : i<2496
                · have h := routePg38 ⟨i-2432,by omega⟩
                  rw [show 2432+(i-2432)=i by omega] at h
                  exact h
                · have h := routePg39 ⟨i-2496,by omega⟩
                  rw [show 2496+(i-2496)=i by omega] at h
                  exact h
    · by_cases he40_60 : i<3840
      · by_cases he40_50 : i<3200
        · by_cases he40_45 : i<2880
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
              · by_cases he48_49 : i<3136
                · have h := routePg48 ⟨i-3072,by omega⟩
                  rw [show 3072+(i-3072)=i by omega] at h
                  exact h
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
        · by_cases he50_55 : i<3520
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
              · by_cases he53_54 : i<3456
                · have h := routePg53 ⟨i-3392,by omega⟩
                  rw [show 3392+(i-3392)=i by omega] at h
                  exact h
                · have h := routePg54 ⟨i-3456,by omega⟩
                  rw [show 3456+(i-3456)=i by omega] at h
                  exact h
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
              · by_cases he58_59 : i<3776
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
                · have h := routePg59 ⟨i-3776,by omega⟩
                  rw [show 3776+(i-3776)=i by omega] at h
                  exact h
      · by_cases he60_70 : i<4480
        · by_cases he60_65 : i<4160
          · by_cases he60_62 : i<3968
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · by_cases he63_64 : i<4096
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
          · by_cases he65_67 : i<4288
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · by_cases he68_69 : i<4416
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
        · by_cases he70_75 : i<4800
          · by_cases he70_72 : i<4608
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · by_cases he73_74 : i<4736
                · have h := routePg73 ⟨i-4672,by omega⟩
                  rw [show 4672+(i-4672)=i by omega] at h
                  exact h
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
          · by_cases he75_78 : i<4992
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · by_cases he76_77 : i<4928
                · have h := routePg76 ⟨i-4864,by omega⟩
                  rw [show 4864+(i-4864)=i by omega] at h
                  exact h
                · have h := routePg77 ⟨i-4928,by omega⟩
                  rw [show 4928+(i-4928)=i by omega] at h
                  exact h
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · by_cases he79_80 : i<5120
                · have h := routePg79 ⟨i-5056,by omega⟩
                  rw [show 5056+(i-5056)=i by omega] at h
                  exact h
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
  · by_cases he81_121 : i<7744
    · by_cases he81_101 : i<6464
      · by_cases he81_91 : i<5824
        · by_cases he81_86 : i<5504
          · by_cases he81_83 : i<5312
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
            · by_cases he83_84 : i<5376
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · by_cases he84_85 : i<5440
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
          · by_cases he86_88 : i<5632
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · by_cases he89_90 : i<5760
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
        · by_cases he91_96 : i<6144
          · by_cases he91_93 : i<5952
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · by_cases he94_95 : i<6080
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
          · by_cases he96_98 : i<6272
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · by_cases he99_100 : i<6400
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
      · by_cases he101_111 : i<7104
        · by_cases he101_106 : i<6784
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases he103_104 : i<6656
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · by_cases he104_105 : i<6720
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
          · by_cases he106_108 : i<6912
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · by_cases he109_110 : i<7040
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
        · by_cases he111_116 : i<7424
          · by_cases he111_113 : i<7232
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
            · by_cases he113_114 : i<7296
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · by_cases he114_115 : i<7360
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
          · by_cases he116_118 : i<7552
            · by_cases he116_117 : i<7488
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
              · by_cases he119_120 : i<7680
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
    · by_cases he121_141 : i<9024
      · by_cases he121_131 : i<8384
        · by_cases he121_126 : i<8064
          · by_cases he121_123 : i<7872
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · by_cases he124_125 : i<8000
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
          · by_cases he126_128 : i<8192
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · by_cases he129_130 : i<8320
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
        · by_cases he131_136 : i<8704
          · by_cases he131_133 : i<8512
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · by_cases he134_135 : i<8640
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
          · by_cases he136_138 : i<8832
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · by_cases he139_140 : i<8960
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
      · by_cases he141_151 : i<9664
        · by_cases he141_146 : i<9344
          · by_cases he141_143 : i<9152
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · by_cases he144_145 : i<9280
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
          · by_cases he146_148 : i<9472
            · by_cases he146_147 : i<9408
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
            · by_cases he148_149 : i<9536
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
              · by_cases he149_150 : i<9600
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
        · by_cases he151_156 : i<9984
          · by_cases he151_153 : i<9792
            · by_cases he151_152 : i<9728
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · by_cases he154_155 : i<9920
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
          · by_cases he156_159 : i<10176
            · by_cases he156_157 : i<10048
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
              · by_cases he157_158 : i<10112
                · have h := routePg157 ⟨i-10048,by omega⟩
                  rw [show 10048+(i-10048)=i by omega] at h
                  exact h
                · have h := routePg158 ⟨i-10112,by omega⟩
                  rw [show 10112+(i-10112)=i by omega] at h
                  exact h
            · by_cases he159_160 : i<10240
              · have h := routePg159 ⟨i-10176,by omega⟩
                rw [show 10176+(i-10176)=i by omega] at h
                exact h
              · by_cases he160_161 : i<10304
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10306 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10306 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10306 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10306 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10306 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10306 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10306 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10306 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10306 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10306 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10306 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10306 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10306 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10306 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10306 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10306 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10306 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10306 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10306 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10306 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10306 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10306 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10306 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10306 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10306 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10306 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10306 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10306 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10306 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10306 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<10306 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<10306 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<10306 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 29, newAt (2112+i.val)<10306 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2141) : newAt i<10306 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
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
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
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
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
