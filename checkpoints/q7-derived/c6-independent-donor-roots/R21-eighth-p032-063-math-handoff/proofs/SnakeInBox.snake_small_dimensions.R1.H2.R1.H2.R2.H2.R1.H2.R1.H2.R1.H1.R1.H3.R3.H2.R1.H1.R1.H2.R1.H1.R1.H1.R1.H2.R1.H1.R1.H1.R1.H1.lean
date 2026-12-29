import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x25b12d4f624d826b9bc49607dc26d1364de66f225888e8e922941499bfcdfa2903091840cc066333c85a02ce6610b0057ccbe15e309987c16e61105a02cc33e1a20d28c283662871ab037c2983ba1d88e9c74c3a50a385102861411450a0810808103f84c825e12d else 0xbbfdd51b2280f43d2c5990487465b33b552c7e061a1f89510a855469f7d864c2a3f0aa0d83c74839c2e3ce6ec1c3a12e00e6ab7fbbf5d4cc6a8fd31b18fcc6e672bb1dd48baa5ec2eb176d65ab2a5948df11d837d1c68e107b83db1ed0f341e81760ba2464a2c6fe) else (if page < 3 then 0x2e096dcb4aea32d23a78b5af582cc3a4cb665a074c3a42f38fbc1c78e6c7283f01f50fa6f037561a00d4068cedb76e3b66f01765baab7104a4254131897454029c6f0b771c20dd107c86143061820c0b844300e0970437b9bba04a06903341960ca064b761baf789 else 0x43121721ea87b43e21fa1e87d67e51fadf8314d3f6bf24fd0fc63f54375f811123d23db4f7107d3dd3d75eb91263de3db0f6ef6783bc1d222069b3c11db1d6877c3b53aa60daea73c09e021b2eae3bdc199d4d0d83289a05c457a730197edbe662883618a9be5016)) else (if page < 6 then (if page < 5 then 0xbb45d718d4c7963ab1b590d2e8627c39d87ac4662730f25ccc4c872c7e1748bbc8432e8d75ebba842ae897710845dbdedef637adbd4de82f2b78dbc2dde2ecf75b586abf160eafe91f28b5fa6aa5920aad1fa51f690fbb0dd84ebe7605ea2f3f78cbb35d69fbc869 else 0xa40cff686ed6b8e735c2550d7b8e035f6386d878e5ca89aff1c46c4c7325491d1954cc8ef7b79866a333d99acef8a833c6490cf38a8b3d62a5246bdf5ef2f737b3bd7deaef1f787baeb2c595ccac896c4ae670c9d88ac88657f7bbbdc5ed6f657a1bcb5e3af0d779) else (if page < 7 then 0x49b24ce8aa935aead1512695d4a29d74d107561a83555eab67aaa369b24dd66cb36b9b469087943c9d20aa526543451a26a8e687a255124d11544aa1d120c086303175024c5f52ca04519090c489a798e7c7423fda7a8fec7f5444a7953c69e03f9a1fd0f4547488 else (if page < 8 then 0xa2db8b68b2e2c6e6b72dbf8dfb6ffb7f682959169c3525a7ad3cacc3665b2d5996cc5926b2ecffac433e6c1558367e58c6b0b606b205822c5f5675fc2ff97f2c51aa6d5418a55dcaa6552ea26a52534a9514bf4fa55d57629f35d64b325d92cf48aa45d72e912908 else 0x86742fe1970e9aa9c3aaaad552aaad5460c104e82bc13e0a3053a9c423aa7967ba9d54daa73011b69407ada36d07fa3fc1fe4ff18034022a1750eb48d442d2750db533ebdf4d4feb435a169bef2879c3ca9e616a8772da6ad32e7773cbb45d9cecfb415075c56e2a)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x926c93e4a560eb06494ed8122590d480a42d218af45796bd55e6af646963651aa8d45b16ded6c7b7bc50627f1598abc576d796edb5c562ed7b58cb775ae62b96ec88e446e2716ac899560626b57cb57db7ed55139b7cdab620d103ab955ae20556fab855b61a70be else 0x9ddcf1a79164fb82d942ca76489c24e0a6ff3819ca4e567317029cbce667373329984cf667d340b7ed916dfd63b98ecc6663931b9964caa65d725995ccbee4d724b9ecb865bf2ef975cbbac69639b795bc65852c39634b665b96e6b72db92e6f2b8b00c8e646f233) else (if page < 12 then 0x9655cd6e65205b84c6f2e09144b80447ade96ea86bdb760cb6cf80abfd6d68fb7b52bd51db168f74559fdc0f66c6e7b536c9acdab1e58b9819626b0d58094de979ae9242eb2c872377d508cb4606a8253be8fd7c1be35f327ab3d7b2b595ecb9658b2ed97a77b3bc else (if page < 13 then 0x3b81da0ecc7633b11d84ec075c3ad9d68eb27583ab9d54ea87533a91d44e9c74439a1cb8e127083419a00cfa66a3109710b865882c315ecaf052a26893409964ca26413189884c326092f895c3e61f28f487a23c61e28f107843c19e95d26e8b7439915d0a5c773c else 0x234119c8c045f22d114489a44321e90d086442b205ceac60935c181cbfc6052631808bfe1682fe81f8bf5f3ef2017dba105f34d1184afcd6d02f55268bd29988c51840bc6990307176421db10d866b9b585abed5b6ad3565aaed536a9354167292e49524a524c77f))) else (if page < 16 then (if page < 15 then 0x82f36d9e96db074436b57bebde5ed2f597a2bcc5e5af2978eb625b0ad816b8b5a5acad616acb535a82d3d696a3f51f28f5476a33518a8b9458a2b5104ec91868c2460a30117d0d245ea2f1176f4545ca32116b3ac934c105f62e85a8f2fd16d6a67a8da3188da46b else 0xa584cc26008d04101f83200da0b684e417e089c016006ffd34397ccbde4bb25a92bc5aa2cf1628b0c2aa14d0a384ec266069032818c0ae048f977cabe4df1cf807bebc31e12f077833c05decef07753931c94e48723b909c80e3a71ab8c5b7b3206de4a69b76db7) else (if page < 17 then 0x7714881260e268fbcb064491ee889b6d5b5cdac6d5ae50f68cb55c9ae4542eb3750a95a962a56953e954245ccbe1b3b2f06c88e71af23986c4b144718d7d1c4a1e509a8451d08e506122c91628b01e61ece22cc9e3f79ef4fd87e41780bbc6d008e1ac8d601182eb else (if page < 18 then 0xae0d702b134f7a7b552aa934f4a9ad39294d643a69d342a4158eac3d32ea35580abcd32aa33576a8fd472a2f516a72d01a8094e3a71500860d4d2a67d31e98d456a26512e88b443a20502a8073e0a2bd14a88f43ca09d04280f4019f5ad0257cf737b948a1434a1c else 0xb6e5b6ee71736b59dac6bfb6a3b93d776bc15dfaef5a36e35719b3f5c56cfb712b88d6dab9366bb355cb6cd371eb345c5ee276d9b4fdbf2d436fab505b5edf1667b335996cc964aabd58fac835e3a6d53b2c994eaae8d39eb9f600a7457f2b9d5fbafc57368235c2))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x6a02e54caaa766a28966676ca4755d19a8ff19b8cba08e194f2d79b4abd07e824420c2246dc355240d6a50ba347ade06d99b73b912e4ea20894aa249211dc653a5a55c2c4d806b92ef1cd98665edaf72c158473334ba46be30b4c05d2d366348269372b0fd70cf4d else 0x8662c0cac77f90f1c69cd6e33f9d9d48c8f8ae885bbc9195f5b437d9ead9603337694ae8e677fa906903a70a9683619b7a60d184ab03570b1b190a5a06d014e9604afc0be6f93a3a562585a9138c74386e625f04d955921c69c000492be89a7267b554507d5ba058) else (if page < 22 then 0xbf6dfb2fd77eabf45f9efcd7e4bf15f86fc005707edf7efbb7d899080a22fa4a77a612a01c8c4458e92e632b2ac90212f484aa1f380c8323317c70571ad0bfeada6243a69eae4a66aac8b6096ae64b13a59d2ac5e2ceb6f98bafdb2c61d0091042160a10f9a66a51 else 0x44f22652063351938ca021e06402e018c0c006802e819dc0ccbf62aac421e52c93e81f38f967d1457a2b4f5c7ad3d61ebc04403a0778ba63df1e28f3b251926c92605b66db3adaa6d4c35a1aafb58ddc43221b0647a94f0e71b800bffdff2fef7f6bf9dfcafdf7ee)) else (if page < 25 then (if page < 24 then 0x1f1926a3cc8a936950aa69a84849c1b20724b181bd30c617742560b2131caa5eb21497c57115b936811dded33ec3e291c0cf46e33722a50d6d55f5c549912c8a55ad9c30270125f31e1904bb326063356d5ce4e68a093f208df3447874d9a05c76e45b1c09e082dd else 0x4af1fd9dfab890125699756fa75cf2bd4d5a43f7a3bfb0e00a568ee4df91568a8bf4947eab41d842fc32273ebfb230a5488bb4343633a248d8357452a238bb4bbba0c38f978cc0161bb90696a8dda933236abd3906fc31a1698343630a349a3f4b7a579f3ed2f49a) else (if page < 26 then 0x1a490829aef1567035797da924740871a412271b211f1e0c529f7e58312c971a056dab86818d287f4aec4142d23694a3ca8575242391ba5a844905d6ce202561be5bdb29cfa60981b5cbda7e68454233a3d6ce06d7a13d015bc5a74b734c0a421966541ba28c21d4 else (if page < 27 then 0x2ec1b5289c1a94213bb66221bd607093d5c80d46f652c84858038cb123cc1d30298fc319e2817e0561a9ce0d07b139a158f8d46836b1b32c08ab29054c0e6d33fe0fe2299de695c130525a7e896cadf8e66b7d3b405819114c70672c786604ed36808c4988d4adf9 else 0x53db4b8aca5198c8b28e3bebb08ccd0d608532496a2c215be82298d2054caca7969f07bc7444747564ae561caee578cbf22da0fb36abcc40b65e036d06c8446278a351afcab25b13e1500042848c194ceb4d833a0791aa89e793461b0ba381ac1ad1a2b9687ecaa3)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0x7762aaeb46940a8a54545ae2d51690b4059c2cc161801c01c01000d804c01e4a22508084002030163810c1e288a7a88cf18b42f89bd8a1452b3165d9cc04dcd3059a73ad5a6e6b335734ee6aa45346d099d1daca0300ce88626ad456ca9e9aad309924c63e61b4b8 else 0xa36171c27a26e789a0a9e4494f2ae2b809c314f777533476e20227581415e40dc9c94d15ca11ff4a0af9a2d822f81b2f252a804e6ce12a45074d4176c7ec42726d4a8cbf64bc37207715ea7225fe855bb22172eb001eb5da06a323a4f96f8dd51fd9000a30b513c2) else (if page < 31 then 0x9b1cdb445ad8f6c925a8a0e79e9d5452c9d8840182bca4b4c556857cf99ca211d08f52509c107ca4742c17b3181013b00dd18a430ee18004602b07802e61e4b1895e2a3109c45052b93934ddaf9a7550565e752e7027a224054e3097dce760d0f624554fca73c4f9 else (if page < 32 then 0x7dd2e098828f308084002a00296c200ac46651a634946d5c523f2da3095b80cd67930b2406c1943e4bd9470eda4004223d148a9f00f9f5d53a21c3a2d0b9d941f786a1658464129323b06ddde0fc02a2b25cd611708329c804b0ad811b16dc7e93e540baf1d76c12 else 0x2384103c020da0d208504a0e9011942c5cf2113bb4a985cb34f10c8b05bd3359a5c82ac430fe510852b843d3121542135af02d934f4f797ce0f643cb53cbece9f5f4453163203319c10351ec34fa0dab1560844739e905882e4152271258ca6509822a8c8ad08f0))) else (if page < 35 then (if page < 34 then 0x1f5cf90844b1ba1680fd4ee80b02ac3108a00528ba03188b0aca2dfcd5028526111a964d28aae3a64d3389e8414953ac7a47a0e66ef8ae91462b509b41709cc03483811788f2fe020390295ec491081d354d4880a5798ba031a50c685342da240f02c82f885e4300 else 0x9c40e920e37920d987a7ca40f242c0f2aba1231563430c0e56e29a8b164860200524c9972e41039d103172c56d5cca909c9e9445b1907d73a42e557a345578d1741693f0a273252ebc8552e7100081531451611a341394cc8c1127ee1a7e71e6a95ee8674058152) else (if page < 36 then 0x2e69070c04be923c0e781d09433552048bc85d33f82a194e121092257bc9f71530aa063ca605e70a69ffc1295184ab940e38a5040b61ff5ef95905ded0c291856f31a1d04ec85cf81da0ae69203549dba9472e6392e3310a6265f02f9d648f8293c29b4928d38882 else (if page < 37 then 0xe89e8c2b456b9fb95b2b486314a31ff05562aa187ad6d04eac068eaaf48b32c40be88da6b4ac14b92285ff427a4aebfec83b35b0488630de8ffc9ef923900d5829072f959ed3e94b2aafe6c45ea5241ae0bd0ba616517a574f1fc793b36238c9479bc1ced46e732 else 0x181134c95f211604684514c9b02d902972ef8a6703755f482ca6340d6c9c591ad26480c4048831c4d5))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 4 then (if page < 2 then (if page < 1 then 0x1c418003207d25631c25c07726438608818439a3890ad28d28b0c40261f802f16b1570a828524c13a00121109d0810184521c605e00e07a0300620ef08713e0f914d3100941e80578051cc11718126b04615506902815420213710b144014029 else 0x272731080070590d704702a0160660f710452e20812b1d50530a609c10a0240be07911021416410f0aa1861a01830372691d112d0fd1e10441311fc2520bd0bc3490200b10b80ec16303804b14004c30801530a2ba0a50700a212a01a0c75c1) else (if page < 3 then 0x1fe20708508e0fa04832f0b91330121fb04e08008c0390970d811318d2b304325103624317e00d04f14601c0030dd0950eb04220306447c4fd0c801e0c31430db0cd11213f0a71721f515b19319b0e730f44108a0a32cc1a60b305100600f078 else 0xd60b416f08d0d31153640dc1c32750680a02bb2a50490340fb1fa0000501900020170d500407113b00c18f03107b35b1f602b1a90b505407f01b0100cc20b20606f02e14b10909e0900191db09f0ca0c51d626d20c1141b006d041058005045)) else (if page < 6 then (if page < 5 then 0xe90a108f33017125921b0b20c00bf21c0e606725a15c09913d1eb2e40e80b001d03306a02305b0080250af15f1520a405f14110503f16847b30e00a0ff0d42dd34a0e11ad06b10321d0921d90212f43fe21926e0f621726a0fc0ea1275ed21f else 0x1451e41ae0842680c23323940602652b21df14923c07412f0e210214217d1501301762721b40ae2410131a81070c901f00b03b0b712416001170e2220890981fd06c25006e0c127b3451cd0bb07203c23625d2b01a715604d09606103d309055) else (if page < 7 then 0x2121261161001ea1e31951252471f12040221d215e38c1212380d127012e32934212834b0910ce26724830d0560091970ac0cb2bc25b05c0a917828324a0de0d239021a35e36503e0b60df2b11c13110c61990cf0f513c0e525e18b1741ee24f else 0x2102051d821317315807e)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x8e642854baf71d624e302a78ef0948f5c41a15b4f8fc76f1e000073f8b6486b93ed21853b026254a36c9099c20749dc9201b22dab4d8408714ce4afc6343253e20982e7513a848ed else 0x6d70079c77086cd2801c71f8f71e3d31cc456a549895488ca010f5999db8e9ce386687778f8778f9b9371cf6c20868a80db37f1d06ec52ad28a4b26f1de2ba3c829805a55a7987c7) else (if page < 3 then 0x9b1a8ac55a6f1d7051aee3db8fe424e0a52b91d98639fe39933428489b88d20439127cf466340446de3f1e6156585114012e3c3b4ecf9eaf1f8b2e3a22ae350bf1d7b7ce3f1c42b3 else 0x8bf1cb90477aec2bc73ac1f0fc7e3f1f8fc70c71f8e504fc0e7f2c45cd30bc7e3dbe27c7c765942f84af1f8eaf3d3fdd1167de575dc7c469928d7cf32ec29920e29942e4bdeaa337)) else (if page < 6 then (if page < 5 then 0x4905a5f86728978fc70271f8fc75bf1cb36ab86b0bbc73890f8fa9816fb715ce3f1f61c7e3f1f8fc7e3f1f8fc706ef5f4c65724f8e6832f1f8fc7019b1a27db171e3a74885bb8fbc else 0xe3a9ed9c7e3f1f8f99e3da78f82e124277c77ef1f8fc71571f8f1be3f1f8e6627f1f8f5b916cb8f314771f8fc114d181206e3c878f6be3f1c29c76971ee7c7e3a92fe024b5b63c4c) else (if page < 7 then 0xe3f1f8fc7e3f1f8fc7e3f1f8f67e3f1f8ec5e3df625c7e3f1dbb63a3a178fc7e3f1f8e62e3f1f8fc74671f13c7d071f73c746f1f8eeb71f1d5bc7c1f1f8fc7e398f8e3430f1c183e else (if page < 8 then 0xe3afeaa585abbb8e2ce3b7d1fc7e3f1f6dc7e3e078fc7976ef8e11e3f1f8f7edd71cb7c7ba71f8fc766f1e1bc4e3b24e1c7e3eccbdc7e3f1e9c0ee3f1f8fc7e387b8e3f7bf1f19c7 else 0xe3f1f8f72e3f1f8fafe3d2b8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3d638fc78071e1f359ce4e13c78371f8e67e1efc47c6e3f1f8ec76b71f8e725f3578bb54e8178fc7)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xe3f1f8fc7a871f8fc7e3f1dedc73f5a38fade3c2191c705c14bf7bd2f1eec37e3f1f8fc7e3e129239ce4ca75c7e38ef8fc7e395d5553c071f8e26e3e5f8fa4dbf1f8fc75471ecbc7 else 0xe3f1f8f9d7991f8fc7e3f1f8fc7565d71b48e3f1f8fc7e3f1f8fc7e3f1de5c7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1c61c717f1f8fc7e3f1c4fc7cc71f8fc7) else (if page < 12 then 0xe3f1f8fc7e3f1f8fc7e3f1f8f0be3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f2de3f1f8fc7e3f1e2bc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8e86e3f1f8fc7e3f1f8fc7e3f1f8fc7 else (if page < 13 then 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3de78f3c5cf1f8fc7e3f1f57c7e3f1f8fc7e3f1f8fc7e3f1f8e3ae3f1f8fc7e3f1f8fc7e3f1f16134546747c7e3922824ae3f1f8fc7e3f1f8fc7 else 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f22f9e3f1f8fc7e3e4b8fc77071f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7d4450a9c7e3f1e9fc7e3eab8fc7))) else (if page < 16 then (if page < 15 then 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e38cf8fc7e3f1f8f78e3f1f8f94e3f1f8fb1e3f1c65c7e38db8fc7e3f1f8fc7 else 0xe3c2b8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7) else (if page < 17 then 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7 else (if page < 18 then 0xe3f1f8e9b8d71f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e387f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1d13c7 else 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0xe3f1d35c7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7 else 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e39cf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7) else (if page < 22 then 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7 else 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7)) else (if page < 25 then (if page < 24 then 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1e03c7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1c81c7 else 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7) else (if page < 26 then 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7 else (if page < 27 then 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7 else 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3d678fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7 else 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7) else (if page < 31 then 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7 else (if page < 32 then 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7 else 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1c1fc7e3f1f8fc7))) else (if page < 35 then (if page < 34 then 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7 else 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7) else (if page < 36 then 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7 else (if page < 37 then 0xe3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7 else 0x1c7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0xc202100c804608084032011c204101080770808403a0118202100e80470808403a0198403a019008e1020808403f8404201f008c1010807c0238404201f00cc1010807c0330807c0320118c016007002000c80580280089902c80e40333205900c802664072019004cc81640420199901c80840333202100c8026640b201900acc808403201599010806402f3209700c805e5c0ae03700bcb815c02e0079701b805c00f5c06e01900bd700c805c00fb806402e007dc03e01900bfc032017003cc82540320159502a80d402b5406a015002d501a806402b54032015002ea01900a801620050018008002200e006002220090028008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c0040011006002244042011004c8804401e00d87023809c01e008003c0140068f027803c00f1e04f008803e780bc02200f8f00f804401f3c03e011007de01f008803e3c02200f003cf008803c00f7804401e007f804401e007a204900880264806402200992019004801648044012005c804401200592019004801e48044012007c8044012007,0xd000cd20ca40c760c480c1a0bec0bbf0b910b630b350b070ad90aac0a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b70789075c072f070306d406a506770649061b05ee058a052604c2045e03fa03cb039c0338030902da02ac027d024f022201f301c50198016c013e011000e200b40088005a002c0000) else (0x50426b41088c04182081020d0010004101f00f0070030010608204082021c104081040638208102080e704082039010e0820408203dc105f810407f7e07f01f80bff80fc05e01fbf03f80fc06ffc07e03700fdf80fc06e02ffe03f01b80bff80fc07602f8203f017807efc08203f01bff02080fc06f0407e03700fc101f80dc05f0407e03b01bf902080e4033e407203500cf902080e406b0407203500cf902080e406f0407203700cf901c80dc06bc80dc06a0198203901b80d66e1359b84466c0b601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00e006e032013005a6c0b603b00f8070037013005a6c0b603b00f806e032013005bf01b80cc02f3508ccd42233405a00f007003501900900293405a01d007803801a80c80293405a01d007803501900900293405a01d007803801a8090029d4072035019f301b80d4067d80dc06a0339702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00eaf01780ac01fbc05e02b007fe02f015803ef015809c01f26053019806c028013808800d4e067013801e9c06e027003d380dc05e027c2041010804708104042019,0xe5b0e450e2f0dff0d9b0d6c0d3d0d0e0cdf0cb00c810c520c240bf50bc70b980b6a0b3c0b0e0adf0ab10a830a550a2709f909cb099d096f0941091308e508b8088a0874085e07fa0796073206ce066a063d0627061105ad054904e504810453042503f80394033002cc0268020401d501a7017a014d00e900ba008b005c002e0000)) else (if page < 3 then (0x3440e2051008f10308144023a20510248047440e2051024f10288124023c40c2051024f10288134023c40c2051026d10268124023c40a204d024f1028813c0234409e049008f1028813c0934409e04d024d3c293c40de051027d3819c05e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460076f02f813c01f9e04f023803f7813c08e00fa684d69a111a601b00b8050026812808800ca603300d805c028013409400ca603300d805c028013408800ccd02e81340979a0cb026812ed813c09a04ba484d692119a48446900c803401600a00490230112900c802c01400920460220022900c803401400920460220022900c803401600a00490230022900c803401600a0049022002348164092009b2049022802748164092045c9028812408b92051024811ec812408e045a303180cc056027011c084006c7027811c00f8e049023801f3812408e007ae049023801f3815c0920479e049023801f3813c092047ae04f024811ee815409a045b20550248116880c403201300900450210013140aa045002e2812408a005ca0490228016a812408a0059a049022801728134092045aa04d024811682137,0xda20d730d450d160ce70cb90c8b0c5d0c2f0c010bd30ba50b770b490b1b0b050ad70a730a0f09ab097d094e0920090a08f40890082c07c80799076a073c0726071006fa0696063205ce056a050604d804aa047c044d041e03f0038c035d032e030002d202a402760248021a01ec01be015a012b00fc00ce00a00072004400160000) else (0x5801c008003081780b00500105801c008003081700b00500107081840ba059c205d02c80870817c0b2021c205f02e80870817c0ba059af03780fc05f02d015809c01edf03f817c09ffc0be05700fff02f815c09fbe07f030817ff81840be01fdf030817c09f840be04f00fff030817c09f840be05700fff030817c0af840be057027ff030817c0b75c06e01800ba05a02a0130039ba07d02e8137e817409a01ddd03e81740abf40ba05500eee81740aa04dfa05d02a8137740fa06102efd030817403bba06102e81370817409a01dfa06102e8137e81840ba055fa05d02d8157e81840ba05bac03600f005902b0150090018f206102c806708164092019f206102c8127c81640aa019b20550248067c81640aa049f206102c8157081640aa049f205902b8067081640ae019f206102c815f081640ae049b205702a8067c81640ae055b205702a81270817c0b2057ab03580ec05e02c015c08c016be057023805fb817c0ae047aa8536a80d403a01700b00550290052a80d403a01700b00550220053540ba055022dd02a811402baa05d02c8156e81640aa015ba0550298116d815c0aa053,0xd230cbf0c5b0c2c0bfe0bd00ba20b740b100ae10ab30a850a560a2809f909cb099d096f0941091308e508810852082407f507c70798076a073b070d06de06b006820654062605f8059405660538050a04dc04ae04800452042403f603c8039a036c033e031002e202b40250022201f401de017a011600e700b9008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x17908cde42237804001e40ec07403401600717807c02000f207603a01a00717807c02000f207603a01600717807c02000f20740340160071f207902c80e7e41ee07903bfb81fc0ee037f703f81dc0affc0ee05701bff03b819c06fee07903b80dfc81dc0ae037f703f81e40effc0f207701bff03c81dc0affc0f2077033fa81d40aa035f503e81d406bea07d03a8157e81d40aa035fa07503280d7d40f207501afa81e40ea055f207502a80d7e81e40ea035fa07903a8157e81d40e6035b88586e2155b8853ee214db88526e2141b884dee2135b884bee2119b88446e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40d806802800c2040fe071037db81dc07e03781a80cc04e0177781c40de04fe206f02780bfbc0fe071037ff03881bc05ffc0e206f027ff03881bc0cffc0e206f035f481e40d2049f20710348127881a40ca049e20690338126c214db08526c2137b08466c2111b0038010006102f01700b0050b0038010006102f01700a0020,0xc310c1b0c050ba10b3d0ad90a750a460a1709e809b9098b095d092e090008d108a308750847081807e907ba078c075e072f070006d206a4067606480632061c060605f005da05c405ae05980582056c055604f2048e042a03c603970333030402d602a70279024b021d01ef01c00192016401360120010a00f400de00c800640000) else (0x548264122089a904c822410b52099044821e040e2061020c04102079030c081e40c20418082040f20718103c81c4083020790388186040fa071020c081f40e20618103e81e40830207d03c8186040fa079038c081fc0e20418103f81c40c30207f03c8106040fe079030c081fc0f20718103f81f40c30207f03e81c6040fe07d03cdfc2e37f0a0df81fc08003f81e80ec06e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f7f037817c07ffc0ee06f02fff03d817c07ffe07f03d81bff81ec0de03ffe07b037817ff81ec0ee03ffe07b03b817ff81ec0ee06fbe85e6fa171be8586fa155be853efa14dbe84defa135be8446f80fc04001f40f407403600f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3f40fa07b02efd03d81d40bbf607f03e81eff81f40f603bfe07d03d816ff81f40f606bfe07d03d81cef2171bc8586f2157bc8556f2149bc8506f2137bc84d6f212f,0xaff0ad00aa10a720a430a1309e409b409850956092708f808c9089a086b083c080d07de07af07800751072206f306dd06c7066305ff059b056d053f051104e204b404860458042a03fc03e603d003ba03a4038e03780362034c033602d2026e020a01db01ad017e0150012200f400c600b0009a0084006e00580042002c00160000)) else (if page < 7 then (0x39c1520a7013d4829c10e027e7054829c10f6e0a9053809f9c16e0a9053db82a414e087af054829c04fce0af054829ebc1520a7043db82bc1520a7c10508264043c20c1050826704142099048e0828413a099c1050827c133b80bc050027412808c00e6c02e014009904b0250111700a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c6c826412a089a104c82540333209704a80666412e095044d0826412e095d605b027812e092043005b5c13209700bdb826412e017d705b826412f32097043805f5c132097043db826412e0879f04c825c02fae09f04c825edc13e09904bcf826412e087d405a027012a09204200535413209500acc825410a015d504c825410b3a09904a80575413a09904ace826412a085d0058028012208e0460222c01400910470230110010d0058028012208c04400434419e091047e7027812008f045021801d9c0ae04f023c1140860076782bc11e00fcf057827c11f9e08f043803ebc11e087007e782bc11e087cf057824411f9e09f048823ebc13e091047c8823c10e00fcf048823c10f3e091047821ea4132089004e482a4132089,0xde20db30d840d550d260cf70cc80c990c6a0c3b0c0c0bdd0bae0b7f0b500b210acb0a750a1f09c90973091d08c708980869083a080b07dc07860757072806f906ca069b066c063d060e05df05b0055a052b04fc04cd049e046f044003ea0394033e030f02b902630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x1ae0cf063821f5c1920c7023eb832418e087cf064831c08fc80d4066032018a0c20227203501980c50610210089aa0c504281173418a085022ea833418a045cd064831408b9a0c90628216000c105f02f01700b00506082f81780b805802800810006082f81780b80580102000c105f02e01600a00204001820bc05c02c014004080830417a0a180830417e041c105f82840830106082fc143820bf05e8106020c105f82f70417e0bd050ff830417e03fff06082fc13f820bf05780fffc1820bf057e082fc15e09fc105f82dc07ffe0c105f82df0417e0b704fe082fc16e0afff06082fc177820bf05d82bf0417e0bb05be082e4152099be05c02dc1640a604b00dbd817c0b805b82c812c036f605c02dc1640a604b00dadc14e09701bfb82dc14e097f705f82dc12f7e0b705380dfdc17e0b7053df82dc14e097b7059829c12fe40ba05b02d01660a20495f02c015e0aa053023805ddc0be05802bc1540a60177702c015e0aa053023805ddc0be05802bc15408e0177782bc14e08fbf057829c05fde0bf057829efc15e0a7047df82bc1560a7b805802a414c0a404400a3a01700b00548298148028e805c02c01520a404400a3a41520a5044f482a414e089e9054829c14b520a705282279816c0ae053828810c026,0xead0e7e0e4f0e200df10d9b0d450d160ce70cb80c890c5a0c030bad0b560aff0aa80a780a480a1909e909ba098a095b092c08fd08ce089f08700841081207e307b407850756072706f806a2064c05f605c705980569053a050b04dc04ad0457040103ab035502ff02d002a102720243021401be0168011200e300b4008500560000) else (0xf606f03601ae0d204b015bd81b00d7069031812c056f606f03601ae0c604b015b5c18e09702bfb835c18e097df06b825c0afee0df06b825f7c1ae0c704bfb835c1a6097d7069831c12fe80dc06c03541a40c402a6e03601aa0d206202500a9e80dc06c03541a409402a7a03601aa0d206202500a9e80dc06a834818809402a7a03701b00d506202500a9ea0d50628257741aa09502afa83741aa095f506c835418bea0d50698257541a60c504aee83541a6095f206d03581a60c2049014bcc1b60d5069eb83541a6053f306b83541a7b60d706a834fc01c00d10670330190050f006883381980c80480143c01c00d10670320120050f007003441980c80480143841a2091028f08344192051e10688324123c20d10668247841a20cd064f0834419e091e1068833c193a20cf0668247841a20cf066f703781a00cf065023809ddc0de067832818c08e02767832c18e08fef067832c18fbe0cf065831fb01b80d0066832818808cec06803341940c40460133b01b80d0066832811804cec06e03341940c40460133b01b80d0066831011804ced06e834419bb60cd065812fac19e0cd065ed833c19a0cbd8068032418c0c40440123a01b00c90630310110048e90688324093d20c90628127a41920c7024f483441920c7e606b03381900c7061021b5c18e087023e7831c10e047,0xf680f120ebc0e660e370e080dd90daa0d7b0d4c0d1d0cc70c710c1b0bc50b6f0b190aea0abb0a8c0a5d0a2e09ff09d0097a094b091c08ed08be0868081207bc07660737070806d906aa067b064c061d05ee05bf0569051304e404b50486043003da0384032e02d802a9027a024b021c01c601700141011200e300b4005e002f0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x1de0cf05781bffc1de0af037ff83bc19e06fff077833c15fde0eb06782bffc1de0eb037ff83bc1d60cffc07803b41d40e406601b3e81dc0ec075832815406af807803a41cc0e406401a3a41920a9034fc83a4152069f90748324153d20e506482a7e41d20e5054f4839c1920a9f9074839c153c20de06e03601a00a00304001c20de06e03601400608003841bc0d806802800c10007083701b00d00500182020e106c8346020e106e8366020e106f8346020e106f8367f81c00df06d033813c05efe06f83681ac0ce04f017bfc1be0cf02fef835c19e05fff06f836c0bffe0df06d833ffc1be0db06bef836c1ae0cfe106f833c13ffe0e106f833f841be0d704fff83841be0d7e106f835c19fc20df06d817f841be0db06bfe03801ba0da06602700b9f80dd06d035019809c02e7e83741aa05dfd06e835419bc20dd04e8177f41c20dd04ef0837419a05de106e833413bfa0e106e8337f41ba0db06aee836c1aa0cde106e836c0bbfa0e106e836f841ba0db066fd03781b80db06903280b5c20d904c8167e41c20d904cf08364192099d906a82640b3f20d906a8267841b20d704cec835c1aa099f606f03601ae0d2063015b781b00d7069031812c056,0xde90dba0d8b0d5c0d2d0cfe0ccf0ca00c4a0bf40b9e0b6f0b400b110ae20ab30a840a5509ff09a8095108fa08ca089a086a083a07e4078e075f0730070106d206a306740645061605e705b80589055a052b04d5047f0450042103f203c3039403650336030702d802a9027a024b01f501c6019701680139010a00db00ac00560000) else (0x4001fe0f6077037817c07eff06f82fc0fffe0f705f81fffc1ee0df05fff83dc1de0dfff07d837c17ffe0fb07b82fe000fd07d03d01d80dc05e4001fa0fa07a037017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807cfd07683740fbfa0f506e81f7f41ea0ed03efe83d41da0dd8083f41ba07d8083f41da07d8083f41ea07dfe07e03ec1e40da05d01ebf81f60f2075036817407aff07d82ec0f7fe0fb06d81effc1f60eb03dff83ec1d60dbfd07d83cc177fa0fb079836e000f907b03d01d00d805c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f407403601700788083e41d2079f907a83a40f30107c83d40f30107c83d41d3f20f707481e6020f907b81e6020f907b83a7e41ee0f5074c041f20f707aff03e01ee0f207302d80edfc0f707903981ac0b603b7f83dc1ae077f907b82dc0eff20f706b81dfe41ee0d705bff83e41ee0b7ff07c83dc1aff20f7079835fe01ea0f20720350168074fc07a83c81c80d405a01d3f01f00f50720350168074f907a83540ebfa0f907a81d7f41f20f506afe83d41e60d5f907a83cc1abfa0f907a83cfe81ec0f40798348164072fe07803bc1d40e606702bbf81e00ef075039819c06efe07803bc1d40e605701bbc01de0ea073033815c06e,0xf530efc0ecd0e9e0e6f0e400e110de20d8b0d340cdd0c870c300c010bd20ba30b740b440b140ae40a8e0a380a0909da09ab097c094d091e08c70870081a07c3076c073c070d06dd06ad067e064e061e05ef05bf0569051304e404b504860457042803f903ca0374031e02c80299026a023b020c01dd01ae0158010200ac00560000)) else (if page < 12 then (0xfa81d3e20f0f783bbd2068f08383c2060ef837bbe05eee8373ba05cec8363ae0d6eb815baa0d4ea8153a60d2e9814ba2050e7833b9e04ee683339a04ce5812b920c8e481238e0c6e3811b8a0c4e2811382040df82fb7e03edc82e36e0b6db80db6a0b4d982cb5e0aed780bb52028d3829b4e026d0828342020cc80632e096cb805b2a014c882431e08ec48222000ff07f03f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c80622020e10608206020f90608206020f90708306020fd0708306020fd07c8306020ff0708306020ff07c8306020ff07e8306000ff07d03d81bc0be03f4001fe0fa077037817c07e,0xc780c620c4c0c360c200c0a0bf40bde0bc80bb20b9c0b860b700b5a0b440b2e0b180b020aec0ad60ac00aaa0a940a7e0a680a520a3c0a260a1009fa09e409ce09b809a2098c09760960094a0934091e090808f208dc08c608b0089a0884086e08580842082c0816061e0426022e01fe01ce019e016e013e010e00de00ae00570000) else (if page < 13 then (0x1c20c904c8184092019cd063826409a04700cfc83141320790228067fc18209903f8104033fa0c104c81f4082019fb06082640f604100cfc83041320790208067bc1820990378104033c20c104c8184082019df06082640be04100cee830413205d02080675c18209902b8104033aa0c104c8154082019d106082640a204100ce7830413204f0208067341820990268104033960c104c812c082019c9060826409204100ce2830413204502080670416e09902080dc033820b304c8104066019c1057826408202f00ce6829c13204d01380670414e099020809c033fa0d504b81f40aa017fd060825c0fa04100be4830412e049020805f0414e097020809c02f920c104a8124082015f906f82440f205f008fc835c12207902b8047f418209103e8104023f20c104881e4082011cd060824409a041008e4830412204902080470414e091020809c023f209904881e4032011f704c82440ee019008ef826412205f00c80475c13209102b80640239a0990488134032011c904c8244092019008e3826412204700c8047141320910228064023820990488104032011bf04c824407e019008e0825c12204100b8047f418208f03e810401ff60c104781ec08200fd7053823c0ae027007e0829c11e041013803f3413208f026806401f82099047810403200fbf04c823c07e019007d3826411e02700c803e9c12e08f013805c01f008203fe0fefe83f3f20f8fc81e3ee0f6fb81dbea0f4,0x10a9106010170fce0f850f3c0ef30eaa0e610e180dcf0d860d3d0cf40cab0c620c190bd00b870b3e0af50aac0a630a1a09d10988093f08f608ad0864081b07d20789074006f706ae0665061c05d3058a054104f804af0466041d03d4038b034202f902b00267021e01d5018c014300fa00b1009a0084006e00580042002c00160000) else (0x3e01200780087802400e0010e00480180021ac09002b00435012005400867024009c010cc048013002190090024004240086010b604800d80216809001a0042b812002e00848008c021fc08b03f7f01f8017f808b03e7e01f0017f008b03c7c01e0017e008b0387801c0017c0060005eb022c0adac056005ea022c0a9a8054005e7022c09d9808b0266601300179008b0246401200178608bc3005db022c06d6808b01a5a00d00175c08b0175700b80174608b8b011d1802e3005c9822e4c01720010005fe83e41aa07d03c8157f41f20c103e81e4083fa0f706081f40ee041fd07083040fa061020fe835418207d02a8107e41aa0c103c8154083f20d106081e40a2041fd06683040fa04d020fc833418207902681077c19a0c102f8134083f20c906081e4092041f706483040ee049020f083241820610248107f41820b303e8104067fa0d505381f40aa027fd060829c0fa041013fd830414e07b020809f241820a7024810404ffa0d504c81f40aa019,0xb8a0b5b0b2c0afd0ace0a9f0a700a410a1209f009c1099209630941091f08fd08db08b90897087508530831080f07ed07cb07a9078707650743072106ff06dd06c806b30691066f064d062b060905f405df05ca05b705a2058d056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 16 then (if page < 15 then (0xd40618153500a8043cc061813330098043c8061812320090043fe05b01f806df80b603e00dbe016c07801b7802d80e0036d605b015806da80b602a00db3816c04e01b6602d8098036c805b012006dfc0b403f00d3f016807c01a7c02d00f0034f005a01c0069c00b403000d35816805601a6a02d00a8034ce05a0138069980b402600d32016804801a5a010c0696c0b401b00d3f815c07e0177e02b80f802ef805701e005de00ae03800bb5815c0560176a02b80a802ece057013805d980ae02600bb2015c0480175a02b806802efe05181fbf80fc023fc03e008fe00f0023f0038008f800c0023d6051815b580ac023d402a008f3809c023cc051813320090023c3011da00d0047fc09303f78024c0e1a809302a67024c09d9009302461824ed8126036b404980d2b812602ea3049c9808ff812007e0087e02400f8010,0x9ec09ca09a8098609640942092008f108c2089308640835080607d707a80779074a071b06ec06bd068e065f0630060105d205a305810552052304f404c5049604670438040903da03ab037c035a0338031602f402d202b0028e026c024a0228020601e401cf01ad018b016901470125010300ee00cc00aa00880073005e002f0000) else (0x11c01e0079c012007b802400f1401a005a802400ba009002c3801e1400b1801ec00f18016c00bc08ddfbb8db7b10d63fc0fc03f01f3f81f007e03c7e03e00f8078fe07801f80e1f80f003e01c3e01e00780387f03800fc060fc07001f00c1f00e003c0183c01c00700307f03580fc056fc06b01f00adf00d603c015bc01ac07002b7003580c0056fe06a01f80a9f80d403e0153e01a807802a7803500e0054d606a01580a9fc0ce03f013bf019c07c0277c03380f004ef006701c009dac0ce02b013b5019c0540277f03300fc04cfc06601f0099f00cc03c0133c01980700267003300c004cd60660158099a80cc02a01333819804e0267f03200fc048fc06401f0091f00c803c0123c01900700247003200c0048d60640158091a80c802a01233819004e024660320098048fc03e010fe0186078f803c010fc0186070f0038010f580ac043,0xa290a0809e809c909a80989096b09560941092e091d090a08f908e108c908b108820853082407f507c6079707680739070a06db06ac067d064e061f05f005c1059205630534050504d604a704780449041a03eb03bc038d035e032f030002d102a202730244021501e601b701880159012a00fb00cc00aa00880066004400220000)) else (if page < 17 then (0xde06b025fb03781afb819c04fdc0ce047ee06f033f981cfac0d7ca065f605f02dd3021cb021c7021c5021fd01e80d7d01a8077e810407b0407a035f4076035f603b015fb01d80cfb01980af880c4023c408203182031008f101880bf10178047b40db7a03dda00dda03df401bb404b28037d012e200df406388096b006d6025ab015eb01780afb01780ae9404b9406a025d404a005ac0473808e5011df00f803ee808403bb605bbb01dcf807e7403b6c03fd807fe00be802e3401b3401a0059a011006f402200d8803400be00b,0x66806470626060505e405c305ae059905840563054f053b0527051304f204d204b104900470044f042e040e03ed03cc03ab038a036a03550340032c0318030502f102de02cb02b802a50292027f026c025702360216020101e001c001ad019a0187016601450130011b010600f100dd00ca00b800a600910070004f003000110000) else (if page < 18 then (0x29c1474a0a3df05f827f7c13e08fbf04f823f7c13e097bf04f825e7c12e08fdd04e82567412a08dda05d02781380920456d82ef6c1177608bdb049ed827eec13f3e08b9f049ed8276ec13b3a08b9d049cf82774c1276609397049ca824f3413a08dcd04682167411a085cd04882367412208d9104682162c0179608bab045c7822e341178e0a7043e3825c10f4e097043e3823c10f4e08f043cb823c10f8a095042ca823410b840a2049022810c084c3043d1821e4c10f16087c3042d182164c10b1608587042fb03980cfd81dc0e7f40da04de206d026fd03881b75812c057ec0d602b,0x71a070506f006ce06ac068a066806460624060205e005970582056d05580543052e0519050404ef04da04c504b0049b04860471045c04470432041003ee03cc03aa038803660351033c0327031202fd02db02b90297027502530231020f01ed01a4018f017a01650150013b0126011100fc00e700c600a500840063004200210000) else (0x3ec1e60d3f7079834fec1ea0f3f707a83cff41da0cded0758337ac1960abef075832fbc1da0ebe7063829fdc1ce0a7ef073829fa41ce0a7e9073831fdc1d20e7ef074839fd41ca0c5f50768397a41ca0c5f50748397b41d20e5f207503981c80c205179828fcc187d60c3f3075f3830fcc1cfca0c3f3072f58397ec1b60d3db069832fec1be0dbdf06d832fec1ba0dbdd06d832f741b60d3df06e836f4c187960c3c7061e2830ff41820bdc105e82770417a0bbfb05f82ef041620a9ec05e02c01540a4046768237b417b7a08ded052d28236f414bda0abab046de82aeac14bd60bb055f582bc157ca0a9052d4829410b560a3,0x796077407520730070e06ec06ca06a8068606640642062005fe05dc05ba0598057605540532051004ee04cc0483046e04590444042f041a040503f003db03c603a403820360033e031c02fa02d802b602a1028c027702620240021e01fc01da01b8016f015a01450130011b010600f100dc00c700b2009d007b0059003700150000)))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then (0x1fa0f906082e01600a00204001820b8058028007a035ff07c83dc13c097049021802de00e004001fc0e206c03081700b005702800c005f0007f83041780b80578102900c8034015c0a00490220023f41f609e04e024811407bbe03f010007d03d01b00aa03ce406a032018a0c204201540939e0cd057828012208c0446102a414409904902281130007083781b00cd0500182000ff070836019e0cd0500183c01c008003f81c40d806102c014009e0300104041f20e906f03601ae0c604b015bb01b80cf066831011804cec06e03341940c90460133de07f038d801c008003e81840aa0500248083c01c008003f81c40d806102e013c060020b0038010007f030815c0a00490107740fa055b882b812006e02800c005e026010004401d2e05701b806002f013003801ba00cf06102c01440a004902441140880087903bc1cc0e4067830815e0a2b8838010006102e01600a0020aa83300d805c028013408800cfd07c83d41d40e6061028ae209002800c00400110060022000c105e02e015e04001fc001fe0fa07b033c17c07e8883200d005802801240880088003fc1d60de06782f813c09c04902280fdee0f406c035c1aa0c404b82500a9fa0fb075827813809204568028012208e0440042c00e003e81c40c205e0280134041d00e406c03501980c9063030811008402a81340910007f83ac1bc0be057827813809204501fbfc1f60eb04f027012408af606f03601ae0cf04b021c0adb00d705c02801320910438063601ae0b8050026411008700c5e416807401e00e006a02400a5e01f008003c81a00aa03801a8067041780b805802bc14007f01f80de680b403a00e006a03200a7d02f81780bb05902aae00f004001fc0e206b02800c2fc0fe04001fc0f406102b80f806ffc0fb07903a81be0ba03d7402e01600a30144001c20dc06d83601ae0a00304001f20e106e03401820990307e83841ba0ba04f0248115a80b404e025412408402a80d7f419a0bc05802a814808c8003841b60d806802800c14806401e40d0057028013c092008e106b82e016e0a004c8220031ac0b604f025c12408602b80def00f804001fc0f207403400dc06bb80d0066832818804c,0x18ed1897184017dd173916e2167e162815c41561150b14b5145e13fa136312f2129c1246122311b2112810b7109410090fa50f1b0eb80e540df00d9a0d360cdf0c880c240b990b290ad30a8a0a19097508ea0894083107ce076b07070696062605cf0586052204b1045b041f03bb03570301029e024801f10180011d00ba00490000) else (0x7f83e41bc0d806b831812c056b803c010007d03881a00a0030b803c010007103601a0092030008eb0344c4012005001800940400110047f83841b80d806802800c1f20d805b828013208804380629807d03601540a004d02501100190007f83e81ec0ee06082bc0fdc20cd05e028013a094d0058028012208c0438043c019008003881b00d0058028010c061ec0f506c035c1aa0c604b02540adb80d0066831014a08c0265f01f20f506a82000fa06c02e00f3fc1ee0ea072035c1840a2b0038010007d03081540a002000cfe838414009d04a02300394107e02000fa07a03a01b00794d03600f006002a0120033b01d40dc06d03341880c2046022809804ae860f20394d016809503a010406a03200cec4344dc02a414c08803c81c40d3520a704800dc04e010fd07d03d01d80e105e01f3a01700a90530220051b00d706a83081700a2050026412408a0440063601ae0c105c027c13208800c4001f20f6074032418209903c4001fe0e106e035c1400990307f83e41820be05e02c0140099be03f00fa07903601700aa041a603300d805c02681240880118003f41c20d80668324140060ff070837c17409c049022a8209002800c00400110060022900c803401600a0049022004400bd00c205c02bc1520a20490228110028e805c02c01520a404380a3e41ea0d403e81d40a90007e83e81c20cd05e01f2000ff07b03981c80de06102f815e0a204f027012408a03f7f83ec1e609e04e0248115d00c205c02dc1600a9051024811408801470830417c0bc05c02c00810007e83e81e80dc03e6c03401920c606202a40911007083441920300100044018008dd06a830c0fa05df406c030c128054c305f02a414008103e81c70c1600a00470230110010a603f41c20dd066030c0d80500248033f41f20c105f02f01700b00506182a414e037013f7037818608e0276182f81780b805802800812e08a04200dc02f9c0ae04b823c11408602780bf1814c096047022010ff00f004001e40ec07403881b00d005001c00c3941aa099046022010a004,0x1773171016ac163b162315bf156915061495143113e81392131512a5124f11de1188111710c1105d10060f7c0f570ef30edb0e850e3c0de60d9d0d060ca30c3f0bdb0b780b140ab00a4c09f60992092108a4084e080507ae06ef0699060f05b9056f051904a8046c043003da0384030602a30267022b01d50199013600ed00560000)) else (if page < 22 then (0x31a183719182f09175f08175707174f06174705173ee7169ed315fed215f6be1556a9021000954810c00698449b93445f86840ded60f803c554043021000c004e106e035c19e0cd05002640c1a00c2054828814009d0488043701a00c30266e03401840c1051028013a09100843819e0af037813803c00f005001afc0fe04001fc0f406e02f00dfe014009d04381e00e2031a004001820bc05c02c014008001e00d4032011e106e03601ae0cf06682800c1820bc05c02c014008103e81c7e01e00eb07483200d14008003041780b8058028010003c01c0064023820bf04800d805c010c105f82d006c0340174d016809503a00f00700350120066e01600a9052021c0f2071034c001fe0e106e033c19a0a00304001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e6072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c188a403200d005802a8140092011002ec02dc1520a004c822010e018aa03500fa07402c015409a04900a7c03c010007903a01c40d806802c0140070030f0070836018c09603c81dc0e0037ce064031c1840a7043013c093cb0278137401520a004e8264122010be03f00fa079036015409a041f006601f40dbb80d806a830c128054b803c00fa07903881400920410187402e015208d04400a3a41980c8062830810804d024f203301900c5061021009a049bc03e010007d03c81a00aa04901c53019807d036015409a049008ce81f40877807c032410007903a0144092038b0038010007f03081700b005702853019807d028010c0237807c02000fa079034016006a019d106782c014009104602200217e0b805802bc1520a405002441180880140042f00f804001e40e805802b80e006fc20c90608274086010f907083041780a90500103b81600af053029411c02e,0x14fa14e214ca14b2149a1482146a1452143a1422140a13f213cd13a8139013781360133b12fc1299123612071197112610c2106c0fd40f710f0e0ec50e2d0de40d9b0d2a0cc70c630a780a0709a40933089c082c07c907a6075006ec06bd0674060305ba055704f40483041f03fd038c031b02d1026001fd016600f500ac00560000) else (0x15d03901a80cc064021008a8a07203501980c80420115c41cc07603701a00ce0460135c40d803c01800a804800cb082700b803c010007402800cb882700b803c010007402800cbe821808c02600b0038010007a6821008802400a003001000588821008802400a0030010005a4821008802400a00300100059a821008802400a0030010005bc821008802400a00300100058c821008802400a0030010005b8821008802400a00300100058183e3063011be21db831017c04401f76c38b05e02e0078038e286c20b001845e21a83600b130c1e8074bac5ab051027804401eba85a9051027804401eba45a7051027804401eb9c0a204f008803d748b520a20115ce2d282880456a8b0209c00e5a82bf8270039698afa09c00e5a404e0072bf022810c08400500180095501140840050012aa022810c00a003552045002ba11c5c1d40e6035019ba11c0c1d40e403501938b1bb41c8064cc463905d00eb3018dc17403acbc63505d00eb0982d806da28cbe0c806101200859841900c2024010b451984184042d1065f061010b6d1b141ac056d660d602b6b2344833809dbbc1c0060ddc6c506d016b6d83680b5acc1a8054d646890660133b583f80fddac1f807cdd86c5db46b3d6468bd14663d10661cc0639cbc637c70611c6c60f,0xed10e7a0e230dbf0d680d040ca00c3c0bd80b740b100aac0a4809e40980094e090308b808870855083007e40798074c070d06db06a906770645061305ee05950556051704f204a6045a042803f603c40392036d032102e202b0027e024c022701f501d0019e01790154012200fd00d800c000a80090007800600048003000180000))) else (if page < 25 then (if page < 24 then (0xce05a02b811e034007e802f414009104400438b1a241c8064ba057d0510278138022d706a82e016e09904a0220031ae0cf0530258122088043c001fa0f9076035417e0bc04f027012408a03e5801c008003f81e40c20570268083a01ac0c205c02c012408a044015806c028d805c026412608800c53819c06e02f013c09a04600753019805c02801340880319702b807c030017809804a00efe057010407e037db06c035c1aa0cf06302580ad8c0b7054826411c088043de01f008003c81a00c205701c00dec00e004001e40c2057028013c0419c0c8057027811e0860245e416807401e00e006a03100a7702c01540a6048023805c010d406602d00e805c02c01540a004d02200f007003500a5d02d81680b3051024806e035ff07c83dc1d40e4061028b5c1700a004c8250110018d605b027812e0900430043f41e80d806a831012806102e813710148094046022010b988b520ba051027807402200f6a02d01380950480210021e009904b81c006e017d706482e016e0a004c8220031b00d705c02dc1400990440063041780b805802800fe03f017ec030416e0a004c822010e0188003fc1820bc05b82c0140099d980dc06be00ce057025c11e070b705802bc1520a404c8220051fe0b005782a814c08e0177e83d41d40e606a8308145fe0d806b834818c09602b7f83f41e80ec06e02f00f9e00d405a027012a0840387c02d810007903b01d00b003e01c00dc04c016bc82d80ec03e01c00dc04c016f805a02000f2074034016007803801a8090029e00d605b025c11e0860385e01f008003f81e40d006102b80e3f41f60e6072036c1840a2d806803241860880246b834019e0c90620264110048ec06282f01600aa042ff03580c205f027d1024010c0840087e022810c08403e6602481140860420132000fd07783b01cc0e406e03081780a203e7e83d41a807903a8153e01a80590248066680b403a00f0070035011cd016807d02a80e006a02400ce7033015c0710378132a80e406a033019008403a01700ac04400a,0x173816ef16a61674162815c5156f14d7146613dc1393132f12d81274123811d5117f110e109d10470fe30f800ecf0e6c0e160dc00d6a0cfa0cb10c4b0bf50bac0b490ae60a830a2009bc0999095008ed0897084107eb0795073f06a8064405ad055704e60490044703e4039b035f032302e7029e021301ca018e013700d3008a0000) else (0x1700b0054829011e08701450010004101e00dc06a0300178083841ba0cc03e8174099e40b605a02cc14409201b80d6aa02280140060027c83c81d40e906102a41457807c02000f2076034016006bdc0de067833418c08e0275f01f808003e81b00c205501adc01e007d03881a00c20500186c03141700a004c82140319a0c5048012408a010dc06783341880ab0265c01e008003881b80d0050b004882381180880308084033760b705802bc14c08e01770303901a80cc0648003f41e80ec06d82f00f9748afe0a204f0270045980afe0ba0510278138022c6c5d38003041780b805802640c2021008ea83341820bc04e826620090028008002200e0045801c007d03081780b00500106e836c1b00d706302580adfc0ce057027811e08603f7982f81700b7053025806d820a104c8180021e00b8058029814808803800a2dc13209704801580219e0c605b82bc132088043dc02801320930440063981ac0ce064031c091f20f706b82400fc010b5409c048021009a010006dab061028813c0420115ab061028808403a0117e02d010007d03a01b00b803c01c00d40480148003e41d00d806a82e00fa07501af14192085c804c825c10e0560247c835c1900be0530264090036f906b82f81700b7053026406d7e07f02000fe06e02f015c082037fe06401ec0ee05f0247f83841be0c105e827012408ab805802a414c0880140097f41e80db06c03541a40c404a639061016808403aff07e83041780b70580280133fc0fc07903a81b40be05e02ec1640aa03f81f754148099046022010a045bc03e010007903a01a00ae038fe05a02b808203f01a53019806c02e013c09a0440065e01f008003e81e40d006102a80e2680d505a026412a07401e00e006a0248003fc1b40c105e02c01380990490228081fe0da06082fc1380920456d030417e0af04e0248115840b520a204f008803d0007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e407183881c00df06e036c1b40d706a034c1a00cc06583281900c70620195fe0ec075833c19a0aa04f027012408a,0x17ed1797172616dd167a163b15e51581152b14c71463140d13c4137b132412c1126b122c11d511891130111810a7105e10070fa30f4d0ef70ea10e650e020db90d630d1a0cd10c880c2f0be30b970b000a8f0a6c0a2309c0095d08ec08a3084007ea0787074806e5064e05f80594054b04e7047603f8036d031702c10275007d0000)) else (if page < 26 then (0xa603c019807d030814009a0440067403081700a905102801240910450220050010fd06a828013a0990467603701a00cd064823010a04cf0054829c0fe07002080fef80fc07803300f207002a8107d817c0b805b82a413208701b7802a414e07001b809f5c1a00cf06483101840a204c82481140488802400c204902080c002200c0047803a40f2070034ec00aa0460220011f40ee07603ac19e0cd05de5e2d3828807402200f7c83cc1b80d706a83100a9c0c1e0070b803c010007f03881a00c204f9a02d00e805501e00e006a005fa07703ac1940bd8003841b80d806782800c1f00f004001e40ec07103601a00b005001c00c3f81e008003f81d80e206c030813c07c030e106e02f013a099042ff83f41820b70500264081c0c2e00f004001fc0f207203881a80c8050e0607d03a81a80cc035b881b007803501800a8022005c105e02dc1600af05002640810007f830416e0a004c81025c0ae03f81c4076030017809b3c19a0b00500244110087e1066830414009d04a6802c01400910440214021ae0c906102e016e0a2050026412408a00c4001820be05c02800817a0b0050024411c0880085f01f808003e81e40d805c01afe83e41e80ec06e03040f94806401a00c205702801240100078801840a004f02080c005e0110060022bf82d0069f80f804001f40f207603a01b00d005c02c00f2bf82d006801e8802400a0049018008002200597044015c09002800f806002f013008002200e8003f41f20f406e03601840bc05c02a414407c03c6a8310152099048822010b6007001f40f206102c014009a020b0038010007d03081600a004d01052019006802b81540a004f02681279816c0b4057029c10c0348882100880350120064018008002d7f0660270099bb81980ba04f0270099f00f004001e40e807103701b00d005801c00c2c00e004001e40c205e02e0124023f20c906102f41700a90510248114028ff07c83041700b0050027c0810006082f81700b00308084023550220090045014006002f0100044014008be03f010007d03a01b00b603cd806102e014e0a2050026412c0920450063841920b0050024411c08c0444802000a004101f00f0070030010004401c008,0x192818b7182017d71774171e16ba1657160e1584151314d71499144313f713a1137c131812b412781221118a110010b710610fd40f880f240ec10e6a0e060db00d670d110c870c3d0be70b830b2d0abc0a3e0a190982095008ec085407af075906e80677060605b0053f050d04c1042a03b9033c02d9027501e8018400fa00970000) else (if page < 27 then (0x13405a01d007803701a8090029f20d705b826412808800c7e83ec1f20e90548278138087ae038814009e03e01800bc04c02000880300116007803801aa0cd064031014a09004001840b00500260083c01d80e006e03341900c404802300a004cfd07c83a01b00d506082e00f11004801bc0a003001780ac02200c0045e01f008003c81a00ae04901c00dfe019008003c81d00d005802801240880380045c01e007903881340920410187f035418a07e0228017b01b80d5067833411804c022f0837c19e0ba04e02481151007f02400fc05001800bc040008ed4703fd07c83841b00cf06682800c1600a5050024411c0880086c03541700a004c82200300158003e41e80d806b82dc132078f907b03d01d00d806081e3e41e60d806b835418c09602b75833c19a0c904602140994806401a00b0050024811000f4806401a00b004d024804400be00d805c028012c08803800626c0b603c815c07c03801b809803300070836019e0a003e81740ab55011401900880280136007002000c205b02c0140041980b4e0db05100e804401ee106682c01400910470223541700a004c8258110018d8060826412c0940440063e81820be05d82c815ffe0f007781c00de02ff907803a40e00698003f41f20f606a82e01320788003fc1fa0f907303701840bc05101f3101840a90510264128092046022810b10048018409a0300100044011bb8afe0c20510108045d80d0066831011807d02e8154099700af054829011008701452019006802a81400920460047f83ec1ea0e6072030814409e04e0248115aa0cd0548250110085ef07382e01520880147e83c81da0e6061028a9c0ce03701780ae050027812401dfa0f507903b41cc0c20514001fe0fa07b037815e07ea403200f206802a8140092011002cd816c07f03b0104070037013005bb817c0bd057823805d7807c02000fe07903a01a00ae055a603c019807d0308134088011aa8110057027812008f04500c005e020008802801155011404900880280130007e83e81f20e606e03081780a203e440120050010005c022008003f803381900c705382180e1ec0de06c035c1aa0c505c026412c08802b006354148099048822010a045,0x191118ad185717f4175d169e161415b1153314c2142b13c7137e131b12c51254123c11d91183112010bc106610030fad0f490ee50e820e110dad0d610cfd0ca40c4e0bf80ba20b590b100ad40a7009f20975091108c5085507ff079b071106c8067f063605c5056f051804a7043603ed037c03180271022501a7014300ed00560000) else (0x5c01e007f03c81c40d806801800bffc1c20c105b82640817007802000e206802680c0023b00b804c82501100410108046000ff070836019e0c905001838185f01f808003f81f40d80660320154079c0c0fe07d03d81980c9c0c0f2075035019806bfe0fd070833c19a0a003067832416e0af04c822010fe80dc06c024c0a9820bc05c02c014008103e81e7f41ea07903adfc1e008003881b80d80500187e03c010007d03a01c40d806802e0140078030f007002000e206803081600aa04d0180083fc1f20f40740360170078a003f41f20bc05c02c014008002080f00700300106b02fc14e097049021802d7007802000fe071036014006002ffd07083041700b005001033012006c02e014009a0440180080022008ce05f829c11e08a043003b841920c1048822010a010e906a032018a0c20420154093f40f607a03cc1b60d505901cae00f007782000fe07103601a00617007802000e206803081340617007801fc0e206c030813c0615fc1f008503c57f07002140c11a085026001be41c20c104c8250110018fd070834019a0c40460133200d0058028012408802400a0030010005f805a01f40f207103401600700350120053841920c105c026412c08800c4401a00b00500230110050018008002200c0044401200610268104060011004554045012403200a004e803341820a00488238111c20c9061030416e0a204c824811408700c5c01e008003881a009e02f008dc01d20c905482000e204d008eee2d3830814405a02100e804401ecd06483081520a204a02481140858802400e204d0100044011c20c906082441180880086a03300fa07903881600aa050026811002800cfe06f83681ac0ce04f01fb601700a004c825010e018fe07c828410e07eec06e03341920c40488230099fc0f007303781a00cf066831815c08e038813805fd80eb06e036c1a00cd0460132000fd07c83b01cc0dc06582f010e07cb803c0100071034014006000dec074837019a0c904601300934c07f03300fc07d030812400b9809003601700a004d02200c00400110060022980cc03e81c40aa0500268110019b00cf066832418808804381233c18c0a604b022010e00fb803c0100071036014009e02f,0x194318d21889182517c2175e16d11685163915e3158d155114ee14bf145b13c4133a12e4123f11e911781122109810420fec0f890f260eb50e510ded0dbb0d890d5a0d040cae0c240b9a0b370a9f0a3b09ef0999090f08ab084707d40764070d06b7062005ca0574053804d5043103ce035002ec02890225018e011d00ba00640000))))) else (if page < 33 then (if page < 30 then (if page < 29 then (0xfe07c03c01ac0d406602b810007903a01c40d00500267c03c010007f03c81d00e206802b81540a002ff207503a41920c2054828a6411204801457c2a9824abf15541256f02d00e803c01c0055640b403a00f00700154702d00e803c01c0054cc0b403a00f00700151702d00e803c01c00543c0b403a00f0070015c80d4066032016808403a011007803800ab404201d008803c01c0050018009c80d4066032010804400a00300122a042011002800c004af810804400a00300124e042011002800c00487810804400a0030012c0155412409000857e2a98248120010b00092045021810800a003001220090042014008803000a00480180096808403a01780880380110078028009fc0fa07b033019008402200f00700151404a015003801800a80122c09602b00780300170034c816407201d00d8066022afe0cc0265f02980fc06602000fa06c02d814009a03c0067e03e01ba08003e81e40d806802a8124082038a603300d8050022002e000fd07c835419a0bc03e5802980e006602000d806102e014009a04901000440136007002000c205c028012408a020004c001f20f607983601aa0b803c70303f81f40ea07103780d7fc1fa0f906a82e016e09903c7c835c1700b705002641100188003e41e80e806483041320788003f41e80ec05f82f013c09c04902280f90007c83d01d00b804c81840b2049ff07c83041700af05001035c1aa0b804c825011008700c5c02dc14009904a022010e018ff06082f01700b00500103fc1fa0f4076030413c09c04902280f9e00e006883301900b0050024411808802800425c0ae03700f806002f0130096900c8034015c0aa05002781240112e05701fc0e203e01800bc054026be03f01aa08003e81b00aa04501e5501a807d03c81600aa04d0248052000ff07303901c20d706102f815e0a204f027012408a03f44013209002c81400600190088032e013507e03e01e008003f81f40f207403881b00d003c01c00c3e01e008003e81e40e206802c01540a00380187c03c010007f03e81e40e206802b815406002fbe03f00fa07902a8134083fe0f907403841b00b705481e2000ff07d03d81d60be03f01be000e106e036019a0c90500183fc1f20e806c03041700b703c7f83841be0c105f827012408a,0x19e8193718a0184a181b17f617d11787173d16f316a9165f1615158c151d14ae1464141a13d013861347130812a2122511a9112d10d6107f102810030f6b0ed40e8a0e330d810d030c9f0c460be30b800b1c0a910a2009ca0967090408ae0831079a073606c5065405e3057204b30442037602df024801f1018e012a00c600630000) else (0xd805c02801320930446702b813c0900478228023100480140060020008803000f4806a8320148099046022010a06802c0140092008cc0430210099f00e004001fc0f206803081600ae04d01a8083b01aa0d00458133c01900b805b82a414408804201e40d2028ae04f024011e08a04300bc023f80f004001f40e807103401700a003c0187802b812008003881a00a004f0178098040011ff06f81840bffe0f007783b01d60e006e03341900900460140099d80bc0580290117dc0d006180bc02200fb083c012008003881a00a003001000440115502c20f0048021810808003881a00a004901800bc040011cc049022810804c0027c03c010007d03c81d80e206802c01540a003088024011005002401080600280110080030011007002800dfb03f81f7f010c08403e64028810c0840247c03c01d20c8062829c0d1e00b805b82a411008403c81a4092028b6043021006dc00860420183c019008003881a00b00550268124022008d404302100a9d80dc068031016c08c02600dbe01e00c806182e01520a604401e40e2028fc061028812408a04201f0084004db465f0640308090042b882700aa04d02080740280118b00c80440135fc117100480140060020008802fe01e00e907303201440920450218108068f004802000e20680268080022008afe0f006102880e1f00f005482641120690147c02a413208903c7802181080708802400e204d018008002200eafc0920450218014006fc07802000fa07903881a00aa04d0208047f81f80fb079036817407f03ed501ba0d403e81d00b00550220053781b00c304b022810c08402b7303381900c7061022410c084024ef03601ae0c304b015af00f804001fc0f2074034015c093ac0ae02d015808403a00e004401e004be03f01c20dd066822c0f206c020ea022810c08402a5c413807d02680f004001d00a0033ac19a0cb05d02781380920456c030c1100710288047601700a004c824c031f00f007482a413209204502240d1f00f00748320186068fe04902280fc0490088026980fe06a03300fc07d03601240235fc1fc07e,0x17e8179f174916e516401611157a153e14b4145113c713301301125d122111d8114d108c10430fac0eed0eca0e9b0e5f0e090d8c0d5d0d2e0ca40c750c120b880b180acc0a680a390a2109ca094008d00891083b07ff07d0076c07200696063305c2055f04ef04a6043503b80347030b029a023701ee01a5013500ec009600250000)) else (if page < 31 then (0x7f83f41cc0e407083341840bc05101f2bf83f01840a203e6603200fa06802a81340920460088023c01c008103e8107f81e00e00408107e41ce0b805b82a4110028e006602000e206102a8134092020008eee2be830814409c02d010807402200f0072000ff07b03ac1bc0be04f027012408a03f6b021810807f030817e2009004582100a004901800bc040011b003800fe07d030815c0a0049010548264124089005f5837019a0ca06202300994c066021810807d0360154092011a704001fe0e106c033414008604201c40c005702480bc023ec0de06c034818c086042015aa9021810990086042012220090028011c040011004001e9011006402400d00580280124040011004001ff41f60e607203081760a204f027012408aae04802000e206c034013c06002f01300800230007083601a00a003e81740abb40ba05b8270132097049022b5810c08402b7c02a414e08403c00da000e106f035c1a00a004c8183580e406a03301900ac0420030012bf82d814409c01b7603a41b80d406683281900c204602100aa04c024d7021810802ed406401f40f206802c015409a04900a00440114906a01f40f205802a8134092014cc06401f40d005802a81340920110045540640240114086034016009a04902200c00400110054001d80e106d834019a09904601800997807c02000f20740340160082035ec068033418608c0264001c20de06e0340132060c8054829c10804801b548264112023f00570240100071028013c05e0260100047f01e00cc049024011408403881a00c204c0248080023e00d4064022c10807903881a00a004d0248104023c20d80648288124091045022010c08402470835c1700b70500264128018ce043021009df00d405b828013209404401640aa049f006402401000710340160092044017804400fd80e106d833c19a08c0267b82dc0f2077a4032012408b04201a00b005002481100095fc2fc0e106f833c100079038815c08202f01149022c1080060027083601860880260123e010c08403c7f021810807ebf83e010007f03c81d00d005702af483501980c806283080aa04ddb66602d415fc14409e04e008b841920a904c824411c088042c001fe0f6074837819e0c905f02a413c09c04281fbf01e00ce06602b8124090045021010007102600c0040011,0x1a6b19ee19af193218f618ba186417e7175a16cf168616081597155b1505149413d51372134d131e12ba122211981101109d103a100b0fc20f5e0eee0eaf0e0b0ddc0d450cd40c570ba30b250ab40a6b0a1409cb099c0912086107bd073306d006a10624058d05370508047d03e303a7035e032f0300028f022c01c6016300be0000) else (if page < 32 then (0x1e00e004001fc0e206803081700b0050027de010007f03c81d00d005801b80d6f00f804001e40e806802c00dff81e00ae04001fc0ec07102f014007c030017809a9011006401a00b005002480c0040011006002000f10028011c06002000880300100078802400a004d01800800220078b0420018009f00e004081c40831004801fc0fa07b03501980c805002100c00440200088028010007002780320100079038815409a0490088023841b00b804c82581280410108046e208003c81d80e806802c00e2000e106e03601a00990208084023fc0f004001fc0f407603881b80d805001f00c2f81540a9047021810807f03881bf3813c090047821809e011bf03f81ee08003f81e80bc03e01bc302100877e07f03841be0d7043021010007603880fbb01c20cd0618230099fc0fa07b02a812408e045011007803800afe07d03d8190092047021008803c01c0050012e20f6070836019009604302100fe07d03d81a00a0049023811004401e00e005002200a0045a7061028812408604201fc0fa07b021008803d0007083781b00a003e81800ba04d9702b80fe07101f00c005e02600763706d030817407f03e81ec085fc0fa07b021008803c01c0050018009a28b520c2051027808403b01168a2d483081740a204f0108045fe0e106a033418c08e03881bc0a804e017d701c80d406603200b80140060025a9067027810e04e00f7083401900c604701c40de048017f802b812007103601a00a004f01f00c005e0110045e01f007903b01d00d005501b80671817e0a604f8258110087e406a03301900c50610127501980c8048021810806802c012406002000880236d1ac41ac056a403501980c804902281080790340140098049008f8032010007903881a00aa04d02480440117906401a00ae05502801240100079b02d80fe07902080dc04c016bc03e01c20d806a028812408a043021010007e03c81a0070037ec068030814409204302100a804cfc04301f000df808703e0013e01e008003e81e40e206802c01540a003701874038419a0c90630264110048c804301a00aa04f024809802c011004001f2010c06802a813c09202600b004401c008003fc03c010007f03c81d00e206c03400e006e030017eb01680ac04201d00780380060027b036018609604302100adc20d904c81580a9f80f806e82000fa07903881a00aa04902080e3841b20c804c8158091c20cd06482e015209904381a4090028f807802000fe07903881a00b005001c00dc05fac0d403c8164093b00b8050026412c08803c81640937807c02000f206802b8154070037,0x1d811cf71c861c221b7e1ad91a681a0419d5199918b3183617c6176216f1165a15ea1594152315011476142d13a4130e11e7114d10dc106b10050f890f230ebd0e330dc30d770d070c630bf20b9c0b460aa20a7009cb094108d0086c07a00730070106d2063b05d8054e04b7041303a3034d0311027a023101b4011d00e100710000) else (0xb6051027012408a04200d80097106402400d00580280124060011006002000fe00c104c82000e206802681040400190088023c019009004001c40d005802801240880200088023981860c105f82b81520a7051027c10de00e004001f40e206803081540a00490180083c01c008003e81c40d006102b81540a003001057e088024812008a0280124060020008802800d5f812408a0050018009c00cc04302101000710308154092020008d54045021810800ae905481c40d3fa0e106483041700b00500264092019c105e02e01600a004081e40e35502e20cc06402280fa06802c01540a004d024802bfc1fa0ec06e030417809e04e024811407ca483c012008003881a00a00200088022aa03c019008a04001c40d00580280134092044008802bc01d80e006e035419a0c804802300a004c022ff83f41d80dc06082f01700b0050027012408a03e7f83f41f60c105f827012408af006402000e206802c0134092011002f8038012008003881a00c205c02c01400400110047c83c01c20dc06603201820a004c82400c0050f0070033012008003881840b804d02480800220088003681820bc05c02bc14009c049022ae20ae04801c40a004f01f00bc022008ff07c83a01b00d706082e00f155012208f045013c01e00af007002000fe07103401840b00500278083e01e00e004081c0083e00e006502000fe07d03d81c40c205f02e012c0840300100070015f20f007303381860b805702a414e0a2050026411e08804302101000680308140092018ea06702ac14e0a2047822810c084d606102d814409e04e025c12408a04300db0816c0a204f027012408a04300d800d7009904b0250122088030810404370078021810807d0340184092041f806a02000fa07903401700b00550268124070014f006601840a2049e606102d815c0a9053828813c09c049022810c036f606b830c12c07f030817e980d5066029013208c04402140b805002680c6900c804401a00b00500248110084028011006002000a0025c40d803c01d80c005e0240067f03c015c09004001c40c205702800dc0600260084b815c07103580f806002f0135301f00d406601f40f00500248033981860b605702a414e0a20437c03c010007f03c81c40d806802c01400700370185c01e00ce06602b81000710340140061fa0e106202401180710288124021f80f804001f40f206c03401700b003500ce803201700a9052028012208802400a0021c20c905c02a41480990488120050010fc07082e01520a404c81f00900280084001fe0e106c0324140090038814409a010e106682a41400910440042000ff07083701b00b6050026412e092043018002de00e006a833015209904402140fa071034018409a0490100047d01b80d706a831013209402a7b035418c0ae04c82580fc06102f815805d7007802000fa0710340184060011fe07802b810007f03881840ae05001b80c005e026,0x213420d120391fa21efe1e811dea1d531cb91c6d1be31ba41b751af81a9519ee196418e61832179b16f716941617157314dc143813ba133c12d9128011f611ad10d50fbc0f4c0ec20e450dd50d640cc00c840be00b8a0af20a3309cf092b08c7085607f3074f06d1066105d7054d04d0045303c8037202cd0202019f011500a40000)))) else (if page < 35 then (if page < 34 then (0x67021810805f023803f9816c0ae0538218109700a904c8224050010be03f010007d03a0170063ae0d505c0280132094044021e7012008700e00400097004001fc0fa071034014006002ff806082f01700b005001f40f206802c015408203e01b80c0041fc08703f0013fc1b60d806b835418c09602b7703781a00c6048023809c010e00438180009fe0e106783341820bc05c02c014009c04902280c1b00d00648318152055024011400bc20a004882381100510087c03c010007d03c81c40dc06802c015406e030f907002a41320710288046000ff07e83d01aa0c105f827813809204501f3fc1e00be05802bc154070017004401e007f007302d815c0a9053828810c070a403c01c20c8045821810808003c81c40d00550280124022008a40320116084034015c0aa050024811c023f00f006c02fc1700b00548290132096049022811208003f81f40e205802a8140051fc0f0077037818608e04001fc0ec071036018407c030d605b025c117cc0b6057029c117f00f006702400f0071034014009a02f0100047e01c20c905c02a414809903c0120050010e106082f01700b005002040f2071ae04801c4063f80ce05701f00e206f8003c01820bc05c02d81600a004c82000e2068026810808203701a009804402000c8044014006cc045021c0aa049022d7e078024812008a04001c40d004d024808002200ab020c205102781380420115540b8832012008a03401540a0049018008002200aaa814808803541900a404c824011408804281a00a0049018008002200a003d7f06a030814409e04e0153c01900a904c825012008804282000e206803081640a805002400a0040011f0048022010007103401840a004d0240108050022010006002200a0025c028013209604401e40b2055d906a82641200560087302d815c0a9053828812008600878038019c08604202000fe07103401840b805802870033012008003081540a00490188080021e00cc064030c13208804001c40d006102c01540a004902100c00500210085c01f80f006602000e206803081400619a0b0050024411c08800844012005002380c002200c004001f7718dc117920b805b828013208804302100ac018f807802000f207103401600ae055028010407c0370180083f81f00f005b02000fc07d03881a00b005502800c2aa03981840b605702a414e0a204f027012408a043002b981840b605702a414e0a204f027012408a043001ff01e00cc048021810007c03881a0092020008c001e80ec07003041780b004e026412408a03f01f00c0040f807a03b01820bc058027013209204502040e20610204001fe0fd07a03b01820bc058027013209204501f0081e00e0064024010007d03881a00c205802801240740350100044018006b883c019807d0308134088011f606102e01640a604b022810c08401b4b81fc0ae03880c004c00bfe05701c40de00b,0x20e7209e2055200c1fb51f521f091e981dcd1d9e1d3b1cd81ca91c051b951b3f1aa81a5219ba193018c017f41769165d15ac157d154114aa142013b013811338120411bb111410bb10140f1f0ec60dd40cef0c8c0c430bd30b2f0aa509b3093508df086e084907cc070e066a05b60512047b03bc030b0259017401100093003c0000) else (0x5540a7033812208f04501b80bc0500278124014007d406702fc14e08f0430153981820bf057029c14409f043009b77169c29c0ce06102880fe07d03d81c40b405002781180840220077c83c01c00c1054829814009904201f40e205802a80a0021b00b8050026411005501a8057fc1cc0c105f82d814e0860425c02a414009904200d005c02800858028011608800873035016c0ae05382180a9fe0f906082f016e0b00500267801900c1050826410006803081700b00500248044010007aa80d404502100e805c02c015409202400a0044015f20c105b82a414e0a004c821810807103781026c0b603b00f806e035013005802bf20f007003041700b005001f40e206803081600aa05001a8047e41e00e006082a413208804281f40e206002c0154050011be03f010007f03e81b00cc06402e010807802200f00700150007d03e41820b7054829c10c08403881beb80fe07d03d81c40de066032002800c004a4032016806802c01540a00340088017f41f20c1058028013207d03cfc03c010007903a01c40d806802c0140082035b0054829013209004400d805c0280087c03c016808003e81e40e206802c01540a003500cff03c015c09003c81c40d806801f00a804c010f807802000fa07903881a00b0055028010406bf00e004001f40f206803081700b005002080d40237c06803341880c105e823010007d03c81b00aa04c01adb82a414e08604200bba01b00b8051028013208a0440218108048f807803801820a9050026411008604201f40d005802a81400516808604200d2e015e0a905002641220870140042c20f807802000fe07d03c81c40d005c02c014006bf00f006b024010007f03e81e40e206802a80c005e010b803c00fe07903881b00d002f9a02e01680a004c825811007d03a015407003701a8093e01e00b605a02000fa07903881a00b005502800d0061f80f807803801820bc05c02c01400800207e038010007d03c81b00c205c02c014006a020fc07002000fa07103081600aa0350100047c01c008003e81c40d006102c0154040011f007002040fa079f805a02000f2074034016007803701a8090029e00e905481e40d36a0990147c03501900860420167e019009004001e40e806802c01400920380180044018008003f502fc1560a70457c024811408503c0124022009cc06402400d806802e014009a0490220080022008003eb033016c097026005ebf832013c09c0428123e016c08003f81e40e806802080dc04c016cc04802180d805c02c813409202f013008002c011004001ec00e004001fc0fa06102d81600a17807c03541700a004c825010c08404001fc0f20740340160092018fe07e03ec1e409303f81f6fc1700a705002641280880430210031f80bf053825c0f8036bc83f019008003f81f40e806802e01600aa050024808803c01c00500222009003f81f40f607203501980c805002100c00440200088028010004e0064024010006803081700b00500248080022007,0x21ef214820f220821fa71ee91e861e231db31d771d211cbe1c001b591ac21a51198618c81809177e16f416761613157c14ff145b13c4132d128911d7118e11041039100a0f9a0ef50e440de00d2e0c7d0bf30b5c0ad20a480a0c09750939091708ce080307c7076406b3066a061e059404d60465038c033602b90270018a00a40000)) else (if page < 36 then (0x3e016808003c81d00d005801e00d404801900a7c03201700b0054828011008403c81c40d20280087e03e01e00ec05a02c015e0a9053829011e08c04001f00f207403881a00b005000a7302d815c0a90538288138092045021806dcc0c105f82a414e0a204f824010c010fc07c83c01cc0e406703041520a70510280138099049024411e08a04301f80f807100757e088024011408604201400920300100044014006fd07682e01600a904b822010804c0145f82e014e0a004c825011008400c7e83e41e00bc05c02c014008003881a00c204d02080f00700300107c02d010007903a01a00b004101a8090029f00f005a02000fe07903a01c40d005801b80d406002f0120052c20fd07c03041700b405782a414e08604202000f207402c00f006a0300120082000ff06082f01700b001f80dc05ff00f0057029c10007f03c81d00e205802800dc06a030017fc032010c08403881a7f815c08604201c40dffe0fa06082f01760b205557e07e83e01e00e907303801900bc049824011408404001f00e206803081600aa05001a8080023fc0fb07903a81b40ba03f81dc0bfe00e906482a41200800388134040011003ff83981840c105f82a414e0a204f027012408a043001fe01e00e006403041520a104c82140f807103081540a0028008fc03c016808003c81d00e206802c014007003501800523005801c00dc04001900a004400f40080030417c0bc05c02c010007f01b80d40600209004201540a004901a80c00480200088016bf828813c09c049f4030415209904280a3e41e00e607003201820a904f027012008503e01a00c00550280110040011fd07c83041780b805782841080810388186000fd07c83c01cc0e407002f017409e04e024010a08003e01c40d006102c014009804901000478019008003401840aa04d024808000f4004001fc08203701a80c0041e00ee070037819e0cc065032012008e028013bfc1fa0c105c02c015e0a0d706a03241700b40500270132092044021c108035d706782bc14c096044021fa81d20e505f82f01600a70520230115fa0f007303501820a9053828013208503c81a00c205902a00d4023e00d406082fc1780b605802bc14e0a404602000f206802a0140070030013005bd81e40c105d02e016e0b40530288132096049010406c019f206082e81680b3051026412404100cda02000e804101f00f006e0350180090040014e606a030417e0a704f82180a9f00e004001fc0f206803081600ae05001a8083f41f20ec07303701840c1051027813809204501f2aa03c012008a04402000e2068030813409004201400880400110050013e41a80c906082e01520a004c822010805402400a3601a80b8050026411008703081640a8049a703380fe071030814009e0460074d816c07f03d817c06e035013005bf41f20c1058028013209103e8046fc0fe04001fc0fa07503701840ba05901bff83e41e80d806b8304170078be83c016807d03a01c40d006102800dc06a014fc07802d010007d03a01c40d005c02800e006a014ff07e830417c0b805802837715f41840a204e01f40ba05502100e804401ef905c02a4132097044021c0ac0480147c83c01c00c1054828413208804281f40c005902a80a00230007f83e81ec0d706781f80dfb00d4064030416809c04c824811008402b0154090018f9074830417c0bc05c02c014009904b02200c2021,0x267625df253b242f23a52328220f216820eb207b1fa31f191e4e1d4e1cdd1c1f1bd61b8d1b371a01199119071856178b16da166915c4153a14fb14b213c01336120211851121108a10340f900f3a0ebd0de50ce60c280bab0b140ab10a1a0976088e07ea076006ef067e060e05830520048803e4038e02f4027701b9015500a40000) else (if page < 37 then (0x4d02200c105a02400e805002080f006a03000a004401c0089a03841be0ba05b02d014409e04e025c12408503e81ec0e804101e00d4039f20f007083301900c104c82400d806803001540a004d02480c00220078003f01e00ec07083601900bf05d02e014e0a004e026411808804282000e206803001540a003c01a8047601ac0c505f82e014e0a004f0264110085cc010007803841b80d806a03041740a9053828814009c04c824011408803e81c40d006002a0140082035008fc83dc1d40e906b83081520a2cc05a709b036c16c0a201f00e006e035013008803c016f006a03201820a904c81840a00288882000fe04101b80d4060020aa80f007083201680a9050024411408804001f40e206802c01540a004901a00bc02000aaa80f007083201680a9050024411408804001f40e206c03401600aa05002480d005e0100055301900b0054829c14008804201b00b805502800d805c0100067c032016807103480d3e01e008003c81c40d005802a814008203e01a8083e01e00e106a030413208804382000fa07102c01500a004901a80c3b01d40e106082f01700b0053829011808a0207c03c010007d03c81c40d005802800e006a030d4058028012e08c04402100a8010fc07b83d41c80d405a01d3c01cc0e1061030417e0a9053828813c09c04c824811408603f01c0080007f006603200fa07003401600aa0110044001fa0f907303901c20db06102f01740a204f024811407cfc07801f40e206803081540a00350187803801a80c105482640514503f81c80e206f0320108045c00c805802801100710300146aa02fc1700a7050026412808a044021009200a004dc02c015208f046821c051e00c805802801100700308147c01d00b805482801100700140043f41f20f407603341820bf04f024811407cc803401600a00490220090028011002f803981820bf053827c10c070003da02000e805502080f807803701a80c004802000cfc83b01600a9051028013208c04402100e2061028e702fc14e08f0450218109600a004e824411c0880085001f00ae054829c10808003c010406a0300107f02fc1740b6057027bf01f00c803e01c40d37e0a704b8218108036bf05b02b80fe03fe7054829c1440920450212e01600a905182200517807c03c01cc0d606082f01680af054828013208704001e40e206802c01540a004001a80c3fc1fa0ec07303901b80c206082f014407cfe07c03c01b00bf05d02d015c0a9050027813208804382000f207103401600aa05001a80c0029dc0cf05802bc1540a604380bb5c1920b8050026411008700c7c03c016808003c81c40d005802a81400820350180053e01ea0f2072035016805501ae681a80b404e026812c08403a00f0070015f00f006402d816808003881a00b0055028012006a03000a7c03d41ce0d405a015406bf00f007483201780ba05802a414e0a2049023011408403476037018608c0264001fa0f907303701840bf05e02e81520a704f024811408403e00fb041780b80580280102071030dc02c01520a004a024811408804281c40c20510147e83e81f20f4076030417807cf807802d010007903881a00b005502800d4033600af055029811c07f03881bc05df00b404001e40d005802a80d4062019,0x24ef2430233d2258210a20801f231ec01e0c1d9c1d381c1c1af31a2719de193a186217cb173416c4166e157c14ff144013c3136d130912a611ff11a9114610d6104c0fcf0f5f0ebb0e170dc10d6b0cd30c8a0c410bf80bbc0b660b1d09f6096c083907d6077306c2065f05d5051704c1040303c702ee028b01e7018400ed007d0000) else (0x7e83e41e00ec07483981c80e106a03201820bc05c02d01600aa05482981440a004c823011008404001c40d006002a8140048011fe07e83e41dc0ec07483981c80df06e036019c0c105c02c01540a6051028013a099044021c0f804100c7f03f41f60f907903c01d80e106e03681900c105d028813c099049023011408604201800a0041008ea02d01380950490228108055b404902281080340026c03501700b4050027013209604402100abf20f006a03201820a9053826411007102800a0023fa0f906c03041700a9053828012e08404081c4083fa0e1066830c18208c03e8107e41e00d4064030415209904401c40a80500140047601a80b805a028013809904b0220108035fc07c83c01a80c806082a41320880388140050011d405a028813c09c04a8248108054fc07803b01d20d806a03201700b4053828814009c04c823011008404001f40e206802a81400780350184001f80f907403901b00d406402e01680a2049022810c08403a01c40d3f20f006a03201820a904c822010a07102800a0023fa0e105e0274132085e606c030417e0b8057029c1440a004f8264110086020fe83e41cc0e106c03341820bf058029014009c04281f00c1fa0f907303841820bf05c029c14409904402140fa060020c001fa0e607083601820bf05e02e014e0a2050027012e09204502180c002600b4001fa0e607083601a80c105f82e014e0a004e025c12408a04301800a8007b884001c20d806402d014007d03601a00c005502800d0022008003f303081820bf05d82a414e0a204f027012408a043001e9c0e106f83381900ba051027012408503e81ec0e205a0280120038011,0x12fb116010130ed30e700e270d9d0cf90c550bf20b4e0ac40a2009b00863077d06d9069005df0521046303630270019700e60000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2393 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (6162+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 6162 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 6162 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 6162 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 6162 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 6162 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 6162 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 6162 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 6162 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 6162 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 6162 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 6162 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 6162 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 6162 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 6162 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 6162 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 6162 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 6162 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 6162 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 6162 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 6162 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 6162 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 6162 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 6162 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 6162 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 6162 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 6162 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 6162 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 6162 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 6162 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 6162 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 6162 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 6162 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 6162 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 6162 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 6162 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 6162 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 6162 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 25, refAt (2368+i.val) < 6162 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2393) : refAt (i) < 6162 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_19 : i < 1216
  · by_cases hp0_9 : i < 576
    · by_cases hp0_4 : i < 256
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
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases hp9_14 : i < 896
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · by_cases hp12_13 : i < 832
            · have h := seedPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases hp14_16 : i < 1024
        · by_cases hp14_15 : i < 960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases hp16_17 : i < 1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases hp19_28 : i < 1792
    · by_cases hp19_23 : i < 1472
      · by_cases hp19_21 : i < 1344
        · by_cases hp19_20 : i < 1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases hp21_22 : i < 1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases hp23_25 : i < 1600
        · by_cases hp23_24 : i < 1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases hp25_26 : i < 1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · by_cases hp26_27 : i < 1728
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := seedPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
    · by_cases hp28_33 : i < 2112
      · by_cases hp28_30 : i < 1920
        · by_cases hp28_29 : i < 1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases hp30_31 : i < 1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases hp31_32 : i < 2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
      · by_cases hp33_35 : i < 2240
        · by_cases hp33_34 : i < 2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
        · by_cases hp35_36 : i < 2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases hp36_37 : i < 2368
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6162, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2393) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6162, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2393
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb04298221405da0d81011a808dc013603f7841982e1204af116f05c9848d41552031f091b4050600be0921092780da401de116f01dc8123c1dfe122702c7849bc224604b304298186c04ae0a4901c7813a412260915041580fa424b608f30955836fc00a203f7044f8229c064606e7035381bbc0dd606f1085d845d4019601af072c82d041b620109009a836ec047a01410423808a401ee006481fbc01440b1e03b901b48248407d208f30429845bc091e0eff089f82e4c114200cb080680c8c0642077b018f8185c110e031b01e580f04209a0f0d01a480b8c09620229026d808dc092e0b8505c84095e224603b9092780da4091e005f030d803bc0966092108b783bfc244e058f0937848a4115a03f701c582a7c1226025701f44186e1dfe035701af800fc066503f782c780ee406d2092102478214c09d203f7048c80fa41016116f077f848a41d8e0ed305c982284254e12ab0806823cc074e0dbf03bd843f400a20887008180f2c0726104d01ca80d241e1a04b101718136c141a022900e681846047e0c1081fbc248422de03b9077f848a404ae03e9048d82124125203f7077f83b1c227e08a105c88285c252d04b381dc82484244e048f02c780da422460a83065d8244c1232038b01c78137c04af025701fbc22b41152035f019182f1204af0ec705c984a9c064603a701c9843f200bf0921092780da401de116f01dc8123c1dfe122709378448c111e090308e380e3c09be04e300ad8017c12520dd7050884a2c251a061101b480ee4124209290508847dc20a2049704c88301c03df03bb08554056e1206089701b48249c19a60327046182a0c09420dbf05e48196c07ed005f82718137c09d2088f049080da422de03b9024783bfc00be015b017680b8c0e020fa1045e832fc0646043508fa8008c0f6d015b82748137c00be085302718225c111e092101b4845bc0772048f077f8163c04ae07c103af81e6c0e020fa10806822f4197e0323021a81eac075607b704438040c07d20aad008d8008c0452092508fa808e4047a0241010d83274027a0d2700ad81f2c035e07fb03fe807bc148a0e33026d823ac0ee20935006080364016a052502414095e09d204df002f8214c111e092101b4845bc091e058f01dc8221410c20a7d011e80ad404ae03e9025981846117a0cbf0191810d407260dd3030b8186c06ae03a701c0412ce112e088f049080da422de03b9024783bfc0b1e06f7037381a9c0dde06eb0378847dc21760255072c80a84167e01d106a48136c20a206f504628046c1a4e0db101ab80e9c1ac603bd08554095e09d204df002f8214c14fa02d3015a80904047a0237043082214112e088f049080da422de03b9024783bfc0b1e0919049281844201a0cbf0191810d413f604b3026d80744095a02a1051e824e4126e0255012b82f6c0a8e0d59028e8326c18ea0399066d412ce10c2088501dc80da41dfe0a37047c823ac096204b305ed80954145a02a101ab8072c0c2e07ad03cf81e340f46021b068e42f6e0e9e075103a9832740ead0a2d847c8218413e2088f012a80a84039e01cb093e81e7c06da0a07039d427ee10c2088502718225c111e06cd03aa81e440f4207af03098136c03aa04ad0150832dc11c20939049b828b4216a0547073a8411c0636036d01cc81da419b60c7505e8814740f8607bb047bc086c0c3b01eb06134184e0f5e06cd044b8223c146e08f903e1842d4043601ef073a845fc167d06118492824641236089704478123c0b1e0369037b81b9c0d4e06ef037581bc413e20b3d012a8395c054201d100e78072c09b6105105a4828dc169e0703057b80a6416020c3507e482d2c0962093b072c81be4083a0b3f00cd80fc607e20d50802fc225c111e092101b4845bc0772048f077f8163c15060cbb048c80eac00be02d7030880d5c0c3a0cbf0191810d411ee039306e98312c0c260dfd01c04187606d203b90381837f4158506118541824941232058f065d8248422de08f301d38358c11d604d9026d824d415860323021a80e4c1ba60bdb0625847e407020085030881cf4069209fb05568187409050ac38381838ac215503ab844b8223c22de06df038083df4197e0323021a839d41ba6104703db4017e0772092101b48163c19760a83048c803cc091e03c308ba824941092091b044783bfc0756117d00e880d5c06be08a5002f40f0e111e116f0375832fc0646043501c982ffc1ba503ab844280da415060925048c821240772058f065d8248422de048f077f8095422d602a106fe80db4075603c3015a823ac14fa098b042781d2415860435070e4017e1242036908b780ee4091e0eff02c78336409b60a37047d823ac0962093b002f81ae4195e06eb03a9839d417070323030ac411c1ba5005f82c780da4091e04db047d833641242116f012a8468c201a032301c98374c18960bdb030a8184c035e0e1d011a8090c00be0ab3041b820cc0e760b83004d4387614fa0c6504278086c0e79005f80d780954046e023d012182e141566005f03cf838740f4511a381b48123c0b1e0cd9037881c0c0dea105100d78086c083a0c65012182aca22fb092101d38358c09b601d108b581bac14ba0c9a88b5c22141242116f012a80a84056a02a9053e820dc109e0d7f05618297423f10d6388b7823cc11d603a7051b812c424620bcd052ec0e4c064500f3844781bdc197e0323021a845f201df03b909278123c06d20eff04908489c0b1e126f0891821542526129b04948375c1422129f095282924071e04e9026f8245c122a090b041584ac4159200f3007b80b8c01de0d63040a82354094a0a5d026d815b40ad2032b02ba8144c1e1a0761087781e741d0a00a500848402e10060b6a86b1c0da412520a1106eb8123c1dfe12a704798402c1132089f09558468c1b7e049703138301c1812074903b0843bc0f3a0e8506b18042410060c988805c24a4091e058f01b4844fc1da60f0d04c7845ac1b7e06270028806bc001a100b024f83ec2256304e3026f813a406d203b90490824a42561) (ReplayFast.packedGroup 3 0x621833084aba0c3f06eb04298221405da02550114808dc014a0d7f0065829cc0dd9031b81b48249c1506085302c780ee4124203e904688235c11b2116f024783bfc1d8e113f05c98228413fa11750806848d41552094f04a881dec063e088703fe8264409b6062102b6815a40aea0557012d83c340c3e02e3018d41886227e08530176809540c42031b811480c6c046e09fb81e0823e61afe0ecc83fec221c10a60b9101768095403960de283fdc0da4124e0a8302c780ee4124203e900768234411ae116f024783bfc24520257044f822b41152037d01b780d5c06be12350374823bc0dee06eb066c81bd40ff6120d038041fee0442))
def a0 : List (Nat × Nat) := [(47,0x7c83c01a80c806082a413208804281c40a0028), (119,0x7c83c01a80c806082a41320880388140050011), (121,0x3841a80bf058029c14008c04402140a8010), (160,0x7c83c01a80c806082a413809904401c40a0028), (173,0x3e41c80e106a03201820a904e8264110085), (247,0x3981820bf05d82b81520a7051024010c010), (299,0x5f82c01520a7051028013a0990440218108010), (397,0x7c83c01d80e106a03041680a9051027413208804302100e20680300140048010), (469,0xfc07082fc1600a7051028012408c04402140f8010), (481,0x38417e0b4058029c14008c0440214068010), (504,0x2900cd064031410a06802c0140092007), (507,0x9a02d00fa05501c00d4056019), (601,0x7c83841a80c105482701320880420100050010), (776,0xb883300d805c027813408800c), (777,0x14e070837c1a80ce05d0288138092048823c11408503881500a0049), (778,0xaa80ce05f829c12208f045021809e00a), (781,0x1b00d405c02d014009c04c8258110084), (782,0x17e07f02000fe06e02b813c082037), (783,0x3e41e00d805a0280132090044021c0fa07103401540a004101e0090028010), (784,0x3f81fa0f907703b01d20e6072037c1b80d806703341820b805802a814c0a2050027413208804381f009a041), (1021,0xf907803841a80c105a02a414e0a204e826411008403881800a0010), (1022,0xfc078022810c08403881a00aa0500268104078035), (1147,0x17e07f02000fe07102b813c082037), (1148,0x2680b605a021810807401e00d4048014), (1277,0x9a030417e0b4057821810807401e00d4048014), (1326,0xbf05802bc14e0a00488230110010), (1377,0x1f20e606082e016c0a9053828814009004301f8080010), (1473,0xaa80ce05f82c014e0a00488230114088043013c02000a), (1517,0x2900d606703301900b403401540a0034), (1806,0x2e00f006702b810007f03e81c40d0050), (2053,0x9a821008802400a0044010005), (2238,0x2000fc07803981c20d806082fc1740b4054829c1440a004e025c12408c044021810007d03881a00c005502800f0028010)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf21031c811120e13004501c180e1c11fe02fd017d83aac10aa113f018180bfc091e058f01b48248407720709076a824a407d207fb04648232c0e1e0e8b07f4819cc0a86054104b580ea412f209c7068d83b3421fa0907048f80f2c10160f0d001580b8c24d907fb82c780ee406d20921017e80bec1daa092901f4823fc05fe048f0914827ac129e095103fd84144092e06530603841da0ff7092901f48127c13d20a2b04bb841640e3308fb0491827cc13310709802280e1c11fe02fd017d844fc1d8e048f02c780da4124203b90384824a40cee115501f483a2c0a86054101d4848a4131e09eb02b283b34203e035b026d828240792047301a441c2605fa02fb089f83b1c04aa0eab002280bb4110a0387047f824840772058f01b4827f410aa0303017f8123c0e12021302a18150412f2051904a18251c12be095d04f58238c119208cb074583fa40196003903868074403961051032f8246410160713851a82b320cbf041d032f8295a0e1b02a1061980a9c14ed0709812a80bf405f60eab01768221411fe092101dc80da413fa0855018180bfc0ffa0229077b808c4047a02b504f48349c05420d4907908046c022e0f4d025c812c40ca608c9046581aa423920fe908f94194e11fe02fb017e824840772122904f5823ac124a03e9082680eec203d004581c3824840772058f01b480bf405f6113f04fe83aac10aa0ec7018180bfc091e0dd7065d83b54110a025500228239c0d56098f03298084c0a86054101d4825ac12f20ecd087e80f2c079a06e5016b809bc0a56048307908111404360de507ec4194e0d560eb9073a83aac1daa0885042a83b1c091e03990790811140c460229031cc08f41a4e10d70256843540a8601af0369811cc06b50623817280b5c0a86057982bc83c32095b0ab706938046c15b90445826c827a4088903998473822141a920cd902568279c007e06e48022c0bf405f6113f076380da4124203b906eb83b5404aa0eab04428163c19760387047f827f410aa048f01cc8084c0a86054101d4825ac12f20ecd087e81464079603c901e680dcc128e0f0d04f580b5c04de08e30354847241d16052b00618120c0e26021b0115808dc04720cdd005a801141685048386a483364096a048281ccc0bf405f6113f076380da4124203b906eb83b5404aa0a83048c8246c070e08ff075580c0c091e058f01cc827ac128e0951028c8150405ca0fab025dc3f5c0ef50399889f83b1c06d2092101dc8375c1daa0255065d823fc13fa0eab042a8238c11b611c9074580e640e2600ef86a48336401de048384f4812b2073301af035483aac110a085501cc81c240442022d011e8056e156e015a81ccc1aa4227e025507558221406da03cb038681c64018602d70114808dc047a0cdd00adc349c02360b428077c22141a9204bb038c800fe05ae0de28011c493c091e126f01b48248407721123091383bfc007e06d9036b81e141d62075b03de81e5c1cea1175007781bf42486100d027481e9c0206002306228245410560903019183aac168208a7040483534035e0db106dd4008e0dfa048f01b482484077200230454848d40245002383de81e5c06d206fd080681e9c020604e301dc8123c0eb6117504908163c13fa0eff03c283ac41cea06d7036c83aac167e015b045e832fc0646043503d98341400460dd301f180fa41252092503ec809540396061f01ab82ed411e2036d01cc823ac0eda0ba10060812c417aa04db00cd824e4126a093702418336c24e5061f80818032c035e0bd48077c0ee4007e07bd092780da4091e112303ad845d41dfe078504908489c1d620e7503cb81b5c0db200ef05248311409d2082b048183aac16820109091f8066c035e031b84d481f1a01df003f036c81b5c0772124f024780da41dfe078504908489c1d620e7503cb8342c0f7a112303ad845d401de092705418214402820eab05a0822b406de082700848200c1a9a074305b78189c00fa0c8880a0c471c09c6015a8077c00fc0db206d701dc8493c091e0369077f81e14124212270758839d40f2e0d0b03de8448c0eb6117502c7827f424de0123075582cfc238e04e9026f8138c01de08510034824a4124a07d9012a805040f660015008d8349c0286013f01848189c0c720357031183e6206130851093f405060f2e06d902478163c06d20d65026c827a4086a07a70552849ea00d306d7036c80ee4091e0369077f81e141d620e75059f8163c124203e9091e84a0c11d60069092981f6200d3048f02c780da40dae06d901dc83bfc0f0a0eb1073a82cfc247a128304758262c01de07970685801a41a9a065100d78495413d2042f025881ecc0f8e004707cc403be0b1e0369049080ee41bae0a83065d81f64123609190492803ba0247088f04568186a01df06d9036b80ee4091e0369077f81e141d620e7503cb8342c0b1e0eab059f848f411d6098b00348353406be01af04528495413d2042f024a812c4127607b303e381074002a0047032983e5a00d3098b036b81b640f0a0eb1073a82cfc0f2e0d0b01d381db421260cf105e180e4c072a0f9901a481ecc09620cd90217824dc0f4e0f7b002fc048c0855003f81dc8493c091e0369077f82484244e058f09378448c01de116f002f8050411ae08d1049382a0c07d200ed03fd82924071e04e9026f8138c122e09150485820ac0636089f030f84034227a0a6b091a810d4114e030901ab80d7c007e08ef026d819b400d2088302b6815a42446097b0298848c40cb211ac8441c227c0f82078b03cd83b040f5610bf00d78002c0c43080906dd401a610a60815044280bb4152a0229011a808dc047602410034804640d720caf03a781d441cea01af08314046601960b848034c0bb410c20853039281b340eaa079103d081ebc0e7e00cb01108025c157e00ab007c82fac02ba0883042b8091c04a60069008c80516028a0e66830fc227c124e08d1046b80da422de048f077f8163c0dee06eb0378827f422ea0dcf030f81c0413220d3306c88336409b6105105c6818840839) (ReplayFast.packedGroup 3 0x22c0c0c05fe048f02c780da4124203b9002281c24055e06e1049483b9410960977036484144100e010300e6815841b120541007b83faa055f048f02c780da4124203b90157824a422aa0ee502b181502055f113f0763809541d5602ed03558263c124203b902c780da413fa048f031c8084c0a86054104bc8146412be02af04ae80f5e07ae0ee48157c0ee4091e058f02a1825ac1d560885045b822d410aa0369049080fa4123607fb015080ad4055e02ad011583d8c1fc209e907868382420920577087e81b4c1ec20d1283fdc22e41166036900e88072c083a1050831cc3aac110a06ab075c839d410aa0ec7024780e640452))
def a1 : List (Nat × Nat) := [(17,0x1f20f006a03201820a904c82200a0028), (31,0x7e03c00fe07d03a01c40d806802e0140078030), (34,0x3e41e00e807083501900c105a02a414e0a404e026411208604201c40c00550280124060011), (47,0xee06f033c19408e027012408e007), (52,0x7c83c01cc0e407083201820bc054829c14409c04c822010c07003401800aa011), (119,0x8003f01e00e106d03601a80cf050027012607d03a01c40d006002a8140078030), (140,0x9a02d00fa05502080d4048019), (145,0x1b00d405c02d014e0a004e0264110087), (160,0x3e41c20d4064030415209d04c822010a028), (162,0x7203501980c804f026812c08403a011007803800a), (173,0x15f82900c8045021810806802c01540a004f0248044014008), (388,0x26811006082d0120074028010407803500a004401c008), (397,0x1e00d805c028013208804381c00ac018), (460,0x4001f80f007083601a80cf050027011607d03a01c40d006002a8140078030), (491,0x3b01820bf0580290116041), (546,0x4001e00e106f036019c0c805002400c0050), (577,0x10007e03841b40d806b835019e0a004e01f40c0055), (598,0x5540a4032010c08403401600aa0500278124022008), (605,0xec070830c11804c), (700,0x1ee0df05f821810807e), (783,0x1a80cc05a01d00b8055028013409204101e00d4032014), (784,0x3200d005802801340920440120050010005), (785,0x8003e41d00df06c02fc17008604202040fa071), (809,0x8003681820a9053828013c09c04c8248114089), (815,0x1d80ea06e036819a0c4061030413208c0450130082019), (902,0xfc05a024010007d03a01b00b805001e00e006a0300100050022008), (905,0x10006082f01700b0050024010005001e00d406002000c8044018008), (908,0x1fc0fd07d83c81d40df05f827012408a), (1021,0x3e41e00ec07083201880c104c824011607d03001740aa050), (1089,0x3f01a80cc064028812408a04382100f80680280090032014)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1205076d804d40b4e035700c18177c07120337019c81dac1a22109681c4c16ec0bb6059f03068225c112605d102fe823ac082e05d301ad80db406f20343078c80d14074a05b5077e8141c0b5a05e90202818140b4605b702ce817ec0b9a059881adc225c112610390157c046c0ecd01cd844981b6c1b8a07b5073a8052e02360b3e8056c0ee406d2058902c9800fc12ce0903044b8224c12420a23005681b5c1d6207d7073a806b4224a0d0b092a82b1c09da08c508d9402b612ce0903049080ee4110a1069053d82b1c09da023f01488447412ae091f04058231411461021054b80d54035a0091854681d42007f07bd03aa81efc0f86088508348215404960a7b014883a6413060f8f0011c1eec0ed2034301ab82e241519001b89378493c06d2092101dc8163c091e0023017e80bfc05f610fb001f8236411ae08d1046982354124e0a8301f48006c1daa04a5026d84144118e0a2b04bb849040aea050b09568011611fa0901048f4006e249e0369001f8249c1506058f01dc8248407d200ed00118234c1ece08d5089180bf405f6113f04fe83aac21f60855076380c0c05fe0f2d073c849bc110a0ac9002280e2409d20a7b000d808fc094a011307b18231c0d2e091f09078240413d50045892780da4007e092705418235411a60023017e80bec1d5603b9087d8215405fe0e79093782484224609970157827aa0037113f012a83aac110a0927046a8205410aa048f02c780da40ffa0eed053d83bdc1a920231011b808f4056a02d304f4829b41e420d27015280d3406560117018483d34003604b707ec83c340a4a0fd507e8400fe2246124f09378008c1cf203b9087d801141242058f01b480bf405f6113f04fe83aac10aa0ec7018180bfc007e08e7045a822cc11ba06ab045b822e40d820eb904c7839d4015a06e104948375c07d2051301c68245c1056090504f780d6c0d92105104438201c020601cd00a583624047e0151052c80e6401ee022b00178024415ba06b701ce8005409fe06ca81adc24a4091e058f01b48127c13d20d5f0515810740aea0661034a81a4c06b6056582a18132e08e604ca8289c24a405fa02fb075582154060602ff01b482484071204e907728212c12ee06c908288201c0206127b00e68052c1fe2082701ccc00ec16e100ad88918008c05fa02fb0763844fc007e06ab04c780bfc249e048f02c7849bc06d2092101dc802b412520dd7033b8455407d2035b008983b940712054302a080eb40aca10cf00c2c11cc09b5011381b4825dc0ace10508056c448c004602fd017d844fc1d8e0255001f8493c24de0e7901dc843ec008a092102c780da413fa0eab01818123c015a02ed038483b1c04aa0eab044281aac1d720e75042a80e6404520eed0790808f41a4e04ad008d8044c030a0ff101e8c209c015f080305b2402b622460023017e80bec227e0ec7012a83aac110a003f03608493c24de0e7901dc843ec008a092102c780da413fa0855018180bfc091e0a83065d8246c1226038d02748373c073207fb079083bb405ae0f0d071580f441f720f40801fc448c249e126f0011839e4077210fb0022824840b1e0369017e80bec227e09fd0755821541d8e0303017f8123c007e0ed506eb819a4132e038d041581dec11b608c9046581aa423920e8b07f4819cc019601af001c8472c0a820b43028980294015e00ad0452c341c00c9077b82c780ee406d20921017e80bec1daa092901f48375c1d560855018180bfc091e072904f582e3c20a2088704038040c092e01cd0509841341b12023f00a8829641e8200f7039ac35c40455066982c780ee406d20921017e80bec1daa092901f48375c1d560855076380c0c05fe048f02748137c09c6073503838238c11b608c904658233c0e1e0e8b07f4806bc1f62049f04f48357c12ee0f7f02b4819b41d3a05310265819a408f90735876a83aac10aa048f02c780da40e520b8f08288221c100e010300e68052c1b12023f007b829ea0e530929024f827a41456097702b4823ec124609f304dc8415c127a072184bd8155a007f11230927849bc00460e7901dc843ec008a02fd017d844fc1d8e0eab018180bfc091e058f01b482484007e092906eb819dc22aa03e907458263c06b608f30390841a4132e038d02a0827ac122e091502b28483c0d2e10508390c3aac12520ac906eb8221410aa058f0114808f4047e0d2707b1827a41abe0f21008b812e60c7204b107a6400fe22460023017e80bec227e0ec7012a8493c24de0e7901dc843ec008a0eab018180bfc091e058f0490800fc0972070988348084c071a054302a08241424b104b9875580bb404aa088501b4827f410aa07fd011483bdc047a02b504f48349c05420d4907908045c1e9a04b90258818e40e0e06a908e483a2c035e015a831cc23ac124a03e90826803b401df104b07a0400fe22460023017e80bec227e0ec7012a83aac110a124f0937839e4077210fb0022824840b1e036904fe82154060602ff024782a0c1976091b04868244c1232092501c6813a4007e070704718236c0d5211c90745806bc01de0eab042a83c841fbe015b011e808b404420577811180e1e073a0f40801fc138c09d202fd017d844fc1d8e025507558221410aa03030247800fc13d60dcf04a981464070e0721079d83d8c035a019b011f8151c1e9a0a7b028f8158e05ae073481c3c27a4146e08fb039a823ac05ae04950258824ec083a072900cd83b22007f113f0763809541d560885042a825440a32003f03bd83cec1ec601ad00cd808fc0a8e0f4d053d8147c070702d70786400fe1d56088504f483f5c146e01cb001f83c32008b02fd017d83aac10aa02ff02c780da4124203b9047f80e1c07060045046982354124e09eb054180fa4129e111d015783b54094a1051046382632055f095104a38235411a6048f02c780da4055e04a508288231c2541056184bb83f5a055f113f0763809541d5602ed044281464252a054102a4808a4035a00cd013883f9a008b038301c380bf405f60eab042a801141d8d) (ReplayFast.packedGroup 2 0x343081c40e261126111a80c1c221414f60291011e8224c0bea0d2700c181ae4195e075d03b0839d404920d11059f83bb40eae011b00e882b2c0ea501838442829ec047a0d2704498225c1a62032f02d081724052205f902f5827540c1e059b0305818240bba05ab02df816e404aa0eed00e88072c083609e102ea8107409a205f300e6806b41f3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x76505df81e8a09a30885053d80a440fe2089300068000c1d0a0357014a80a4c071201ad012483e741a220a69076d80974071a0f468202c1b441cc5038d844b8224c148a) (ReplayFast.packedGroup 0 0x60e0c0204d100c18141e152e0e8303a881ea404aa01ad07ce83444240a))))
def a2 : List (Nat × Nat) := [(13,0xf907803501900c105482640a0028), (17,0x17807c03601a80b8050026411008003e81e40d005602a012406c035), (31,0xfe07c03c01d20e106a02e01680a9050026411008003e8150092011), (34,0xec05e02c014608c), (72,0x5e01f00cc05a02000fa0790340160098019), (86,0x8083e01e00e907083601a80c806082f01680a9053828813208a04402140fa0500248100060011), (87,0xb8821008802400a0044010005), (119,0x5c415c09004302100e205002780f8022008), (137,0x7e83e41e00ed070832018209904801f40c0050), (165,0x1550114086027812408e00a), (193,0x3a81c00df06a02f014c08083f81f80f807a03c01d80ea07303841b00d406403101820ba05c02d01520a705102801380990480230114088043021410007d03d81c40d806803201800aa05002480f0060011), (194,0x10007b83841b80d806b828012e060), (230,0x7c033811408604281e0092047), (343,0x19c0b6024811c06c007), (429,0x33816c0a204f0270114086042812408e036), (449,0x1fc08604202040fa071), (451,0x7702c01540a6047021810802e), (452,0x3e011408503c0124022009), (454,0x3601ae0c105c028813809904b822811008604280d8030006), (460,0x14d04201540880350120030010005), (488,0xb8821008803500a0044010005), (514,0x1ac07203501980c8056021008800c004), (604,0x2e2100070837c1820b8058028013c09c049024011408604201c40ac0500278104022008), (613,0x7f03dc1be0da067027812e05e), (616,0x3f81f00f006c03201820b80510280138099045022010c08504001f40f607103401900aa05002480c0022009), (643,0x5e02980fe07c03c01b00d406602e01680a004c822010007d03881b00d00550280124060011), (688,0x1fa0e1066830c11804c), (689,0xfe05182040fa071), (690,0x10007f03e41d00df06d036019c0b804f025c0f005e), (699,0x1600aa053023810c08403881bc09e02e), (796,0xb884001b40c105c02c014009e04e024812008a04302100e20500278104022008), (912,0x3f81f60f5075036817407a), (916,0x10007e83841b00cd06082fc14009c04902280f8060), (922,0x2e01100780240100071036014006002f0158044018008), (1106,0x8c044012005802800e004001900a0044010007)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73a820bc092406d20921053e83e741dda029100e580c34201a032303b280e4c1bfa0e7e8186c1be40dda0d11012ec37f40e05018988918493c06d211c708348046c035a0885049080ee41206038f04b38489c03d60a7d070780ad4031200cd0553809740dd50189844b8224c06d2092101dc80f8c07c20849048c824941a6203c301978481422fa035680b1c471c0036092101dc8240c071e09670834813b412b609570563822140fe2124f01b48448c0b120593008d806b404920163024381354197e06e7035381bbc0dd60703037c82194240a0d11012f839f405060289076d832b422a21029041b806241afd016388918493c06d211c708348164c023601ad02c482214124203b9048180e3c244e01eb053e83b6c1c1e0f9d00b180ad4023e00cd055380976201a075080f5c0924035a11c70834824840772090301c78225c1126122701b48448c106e0839041d8213c03d6100d045e834c4065e0243039d80db40ea2112703b24090e035a010306cf407ae124203b9089181bac22a2117508934058e06d20593008d80924035a058904428240c112e0893049080ee414fa0edb07ce808d4048602b5008f84034117a0cbf0191834c424be0435019782124156609f1072381b1c0f5a076503cf80ae4057a0e7501b680de4208e0095039d4047e0dd6070303768481404be0c4301ab4046e110a075d037f8219404aa100d03d48040c03960eed015080ab417d1002384b38225c11260369049080ee40f7a0755037b81efc110a1069012584034117a0cbf0172813b40f4200f30191810d412b607af069880cbc00460cbb01f48033422a60853055082494231e049101208184c1f99002383de81efc05ca024b01b48162409aa07c3010d8319405220983074c8008a015b096704818225c11260369049080ee4015a079103cb81d3c0f32088508348215410ca0255017282b1c09da0a7d07768255c12b60291015a80744039e01cb00de827c40f1a08c50698827840836032f007d8046c019a114b060a842bc0f260343052081d8c1306079c808dc23140f2e085503cc80b9414fa0291012081d3c04aa089301b48497c124a128104f48121c09220793090a834441bfa079c807dc09540f32036902c4813540f3a0983068881d8c0f26034301ab842bc151900ad84b38225c1126036900568057c01f60163036b83ac40eb607d7073a80334035a02e9089282cfc1a160a99092a80a241a4e011b008f81ecc0f8e04b5021783d2202c70851044980da4110a10690176829ec09da023d011f80ad412ae095b00b18121c0922059908a58383c1d4a0a3d035c832bc0ea200f100e8839d4118a01eb00a34058e05da08510442829ec056a029104308224c02c601ad075282a64147a114b0078807440d720caf03a88135c1cea01eb821c842e202c70885053d808f4071201630693403ee02be086104288259c112e089301b48162401f601eb036b83ac40e5a075b03eb81f6c1cea02550066806b4224a0cf7059f8342c15321255014380a2401f201370036801dc023e011b088281f1c0f6601d1056d407ae01f6058900af80ee420d204ed0438807ac090e04d5026980c3203d708610442803ec10a20a7b015a827c40522023d02c480da409a20d2700b1806b41f3a0a9908a583b6c01a2076103a58097c06ae01d581a181d5a02c70885053d808f40eba059900e6809541dda01d100e582b2c0f51015f84308214406d203b903de81d540f7e0885083480bb404961153001f83bb409220f8502c4812dc148209e900ea831ea015b0967044b8224c06d2092101dc802b407c20cbb048d82464124a0507012e81b5c1d6207d7073a806b4224a0b3f0685813b4247a125504ad823ac1a620495019783cfc1e6e0f1b020e810e40f66093b020b811140236001502438349c0f8e016300af807ac24ad025d81b480ee41976050704b38225c112610690276821c412b6025d017280b5c0acf06db06e281f7c1cea0dfd01e580f3c2129025d844980ee406d2092101f082464112e0d31019782154110a092504248246c19760a7b011e808fc04860291015a827c40ace04870248829a40b32024907ce8385c1db60eed00e8809741bfa05bb81e580f3c205d025d8445809240fe2089300c1827840b760003074283444052a025d07a3416ee11160d27043c8349c0b7607b904c481f320b770249068880a540e4e06d103d88046c1cc50599844981b6c1b8a038903e4839d41a4e0575808f82cfa0acf0885042a829ec11261279035c832bc1cea0b3f068584a120a0f096701b480ee40f7a07bf0172800fc1bfa03cb08b6402b612ce0897044980da40772058902c9800fc015a0487026a8134c061a06d7075881d6c0fae07db03e3839d404aa1125059f8342c08470fa9068840c36110a1069042a829ec09da023f01488255c12b6030d00a382a5c1d0607a303a881ea404aa0d1080a3c108c0836014704038040c14e1030d84058231420420a9700c1c3a0c0f4602490688402b60772036902c48164c007e0967044b8224c124203d500568060c12360849048c824940a0e06d7075881d6c0fae07db073a845d4035a1125059f8342c24aa050b027683cfc1a82043901448256c08360137024a8046c11d6030d03d94141e0772036902c48164c007e089704498221420d20a7b0276808fc052202b504388256c13e20d31026880cbc0a0e0885053d808f41a4e043902b3806b404920f3f069583bb20acf089303ae8073404aa0d6507768144e03a204dc81eac20dc10720855042681d6c0fae074308ba80954035a112501b682e8c018a076c80c1c0ee406d2058902c9800fc0b8a0967044b8224c015a091b042482464124a03d502e18060c0dae0eb103ad81f5c0fb60e7508ba806b4224a0b3f06858495409da0f3f04ad8142c04fa0289015b804dc023607ff03d9800bc085e084708a34142e04aa07d704c183444151a076d05df81f1a030703b901b4816240b26003f04b381794110a1069053d82b1c09da023f014880ad410e2095b04ac8060c13e1) (ReplayFast.packedGroup 2 0x106902768256c02c60189017680b9405ae056701f140626238e1069092780da42246011b00d6809240312048701218218422960853037583bb4201a01cb03a84090e2246124f01b48471c20d2011b0124806b4124203b9048180e3c112e0893091380f8c07c20849048c834c40786032f020b820dc1076084f05d18031422a2100d01918090c0726))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe7500d684494201a08bd059f813b40f4e095b0081834c41aa2032f079e4058e2246124f09378006c0772092109138471c1206038f02d8802b400460967044b8224c06d2) (ReplayFast.packedGroup 0 0x8e1206038f00568259c112e089301b48008c02c606d7075881f5c0dfa))))
def a3 : List (Nat × Nat) := [(17,0x1a807e03e01e00e907083501900c105c02d01600a9051027013208a044021810a07d0300140092028), (86,0x6a01f80f807803a41c20d406403041680a90538288138099045022010c08503e81800a0011), (125,0xbc04041f00e106883201820b804c822010007d0340154090035), (141,0xfc07c03c01c20b4054828011008003e81e00e206802a8140092010), (143,0x7f03e01e00d805c02d0140099048022010007903b81c40d005802a814006c010), (163,0x14c07603701a00cd06202300fa06c02a8140092011), (175,0x1f80f807803a41c20d406082d015209904401f40c00540280124082011), (193,0xbc05301fc0f806b035019808003e81e40d806802a8130092011), (234,0x16e0b404c825c0ac034), (245,0xf807083601a80c406082a413208a044021410007d03c81c40aa05002480c4050010), (302,0x70830416e09904801f8080010), (390,0x5e01f00e106b030413209004001e40e806802a810006c010), (490,0xf807803a41b00b805a02a414e0a004c822010007d02a8124062011), (529,0xf806402000fe07903a01a00ae0550280124010007), (643,0x1f00f007483841a80c105f82d01520a704c822010c07d02a0124080011), (645,0xbc03e01e00d805c028013208804001fc0fa07003401600aa035), (649,0xe106f03601a00a003e81800ba055), (698,0x155011408602b812408e00a), (716,0x14807c035819008a04302140f006802a8140092011), (733,0x1fe0e6061030417e0b6054829c14409c049022810c036)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d1044d8223c0d2a04170494816341bae10c701f48214c01da00fb095581b2c23fa1265052782af40426024d04fe847bc10560f2f0384c01f4247506cb8891813441136088f007d84aac249e0369049080ee4082e0dd704948163407d200ed000d8008c0d2a10c703648048c06ea037d08f78121c01a206cb0248848140e9d06cb80d6848140eae074b06b780a141a9506c9849480ee4249e036904908163407d2089b089182924071e09170482813b412920965034b838bc086b0de7028d403ee249e0369049080ee4082e0dd704298006c004604d1034a824a4218e112303aa81e44019a021303648048c06ea08a901b7803ec1f1e0769037b835bc201a09b70148810d4203506c9849480ee4249e036904908163407d2089b089182924071e09170482813b412920965034b838bc0d6f0b8b028d41a5e066a0fb4807dc03ec0426075500668214c024603750454822c406de0f8f03b481cfc1ade0f87014881f0c1ad60c6506d583f040f41041789278006c004604d1034a8227c111e089b01dc82484244e0369089181b7c1efa07c103af81e6c1f3e122f059e84aac049a01ad0413800ec0212123f072b840340f560883044380d74082e08a7065c841920d2b089f04478226c07720921091380da42246075d036d81cbc0f0e07bf056f81e640fba098f06b0824a40b1a0dd703f380fa410a60d2d073a82d04104e003b0084819840d0a10690524828c423de074506d881a4c10060627003e8326419110693844f8226c19fa06fe8342c448c0eba06db04478226c113e0787039780ee412421227056f835840fce0d2d073a82d04104e079901b4848fc0dfe100d03d4820241b760db101ae847bc114e066986ae80e3a0cc3049105c480d5209a303b904908489c0046001b092780da4224604d10763844fc23c20f0f089083b541252058d06eb8431c07d20853090d84814007a0c3f08f783b0c114104d181dc82484244e0023000d8493c06d20893044b8240c238e038f083482b1c12ce04ed04a28255c12b2015303e081f741f4204d102c980bc405b60cbb03f0837f40c2703cb02fdc0f3c212504d183ee81e6c035a112303af809340dbe0b3d044b80ee41242122707be8471c20d2090301c78259c09da095b04ab8224c06d204d1072b84034117a0cbf019181eac17920435008180cbc1aa211fb011e8430c18c904d183ee81e6c035a112303af8471c20d2120501268224c112e03b904908489c1efa0e75036f8240c071e096702768256c06d20855068583b240f5608c505e480cbc23a2121b006281dc41bfa0bb303f081d1c1cfa098703e54054e1252058d06eb83174149603e90717841341812092302ab81a1422f50023800d8493c06d2092101dc8448c02a6002306eb8134405fa0ead075783aac1d8e113f0890817a605ca114a8268c054c0046092901dc8493c06d2092102c680fa41bae0677000d8448c244e0c3f02688159c0dae0785075881d6c0f2e07d70755839d4019a01ad06f48240c238e0b3f01c784494158e0967054c8447409da028904ab83544123e0103046281e9a0acf092901dc8493c06d2092102c680fa41bae001b0891822141592085302b3809240bd2113f08f08448422a505e981dc819dc187e092904908240c238e038f083482b1c12ce111d02768255c123e08a305e780d740b93064d06ed4159e1242124f01b480ee415920885000d83c3c0f32090308e380e3c20d20ac704b3808a4223a04ed011f8255c123e080b04628408209a3124f01b480ee41242015300118375c0cee0c3f0913824a40b1a03e9000d849bc224607bd03bf81b340eaa0791074981efc1592085300668084c120611c7092e80e3c0922096706428469c250e0189885a83a9a02a7001b092780da407721123044e8226c111e089f017d8062402a606d7075881d6c0f2e07d7073a8219404aa01ad05a0800ec02120243037e840340f4e0aa500e58202413920e168121c1d6c0dae0b41041381e5c1a160803091f82dac1d9e019186bf81db202a7112304478226c031212ab017d8227c113a001b092780da40772088500a980b9404920191021c81d3c04860416821cc0ee412420369017d8223c23fa02490172822141136112300d68105c0d720caf08b881bac1cea1268820bc0ee4124202fb0447847f42246120508a980d74115a033d045382924071e0913048a8242c120a0e250191813b40dda07030690803141f0e0bd680c8c06240772124f01b48006c113a089b04478227c05f6112309558054c049202e50490821540322074f04328090c082e1069052782af41de20a310091822b406fa0f2f0489820ac0e72048701ae8031423c60793001c802940f3a00490132802fc0b1211e5005a4105e0e9e02e507ce848141c4e07628121c12440362019d08c14064610aa02e504428223c1136089d00d68084c1f3a0a7b011e80a441a2e107f019e80d74151a12a880a9c448c0eba06db039781e1c15be07990432809541ac207e70696839d416820827001d80424048606ff080681ea410120d8700a9806441afe0ab3078f81dba04870799036d82d040212112303ae800ec104e0d0b040182db416d60d7f07a581dbc14920f1f083482ada031302fb000d8493c06d203b9089181ef40eaa079103df80b9401f61261042a8213c02c706f7089e81cfa01f7088f024883e14015b033f030d4008e0036124f01b480ee422460023017e843ec1d5a0eaf075583b1c227e1121042a80b940492088508a9848141db60f9d0766837f41e1a025f07a68121c1e460e8b04c74008e0036124f01b4824840772112309138008c1d560ec7089f847841e1e112104428095405ca11530902830fc114212ab04a58251c1d8604ed08f780e2c12260a0a8011c0ee412421227000d849bc249e03690891816c4120611c701c7802b40046079103cb81d3c0de20799080a8221420d20865012a84034117a0323017281e3403960eed01508214c109e02b7039c803ec072603e28011c16c42246124f09378006c0772092109138008c238d) (ReplayFast.packedGroup 2 0x11230913803ec0dae0785075881c5c0eb607bd03cb81f5c0fb20e750126806b41252058d06eb80fa413fa00cd020b81fcc111e0c7705d4800ec02120cdd01218050c248611250364849240269041783ec81f5c0e2e03b904908489c06d20eab04818471c071e112505638259c09da094504ab8256402a500fb80118006c249e0369049080ee42246))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcd090d809d422a60fab0076800ec0522027d01448211c1dee12630632800bc1a4e111f00368200402aa0e5b079082b4c1bde11de807dc008c0036124f01b4824840772) (ReplayFast.packedGroup 0 0x2f86eb8431c07d2))))
def a4 : List (Nat × Nat) := [(17,0x3c01a80c806082a413809904501f40a0028), (23,0x2000fd07c03c01c20c806082f01700b4058028012008604201e40e807103401800b005502801240840350180088022008), (86,0x3601ae0d405c02d014009c04c822010e084), (125,0x3c01a80c806082a413809904502200a0028), (169,0x1fa0f407903b01d40e607083041700b0053828814009c049022810c07c), (177,0x1a80b8054828013208702a00b8050010), (196,0x3501840a204f027012408a0430150014006), (200,0x2680f005b02d00e807001e00d4048014), (289,0x15501e00c805c02d015208a04402100f207403801600a004401e00a0028011), (523,0x1f00f007083201820a904e026411408804301f00e0028), (538,0x7e83e01ea0f20720350168079), (540,0x1f00f007083201820a904c825011408703e81e40e20550280124050010), (691,0x3f41e00d40640304152099045022010c07d03881540a0028), (740,0x1fa0d606082fc14e09704902180fa041), (756,0x3e01e007d03c81c40d005802a8140082035), (765,0x3fc1cc0c206082fc16c0ae054829c14409c049022810c007), (777,0x1fe0e6061030417e0b6054829c14409c049022810c007), (816,0x1f00e106a02e014009904a02200b2049), (820,0x1700b005482981400910470220050010), (834,0x1f00e1064030417e0a904c825011408804381e00d00580280110050014), (841,0x7c03a01700a9051028011408804381e0050010), (843,0x31817e0a604f8264110087), (859,0xfd07c03d41e40e406a02d00f2054), (900,0xb404001d00aa04101f00f006e0350180090032011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeff02c78489c172606f504818471c1aca038f026f8249407d2104d00f74008e0f7a071503bf81b3c0f22017700b3805e40dee09cf03d74006e249e0369049080ee42246001b00118234c11aa0927005380bf41cf20303017d843ec1d5a0eaf074483d9c1d8e113f089083aac132e106b0863827ac1cea0fab001e8391c1bae0a230712829b4118e0fd7076a83c3406a6034d048b8434a014f002304938235411a6001b09378493c06d2092101dc8448c02aa088f005380884061a058d06eb8129407d206d306f4809240486079703a7810e4019a114b052782af4115a0f2f0342820ac226a0a41014182a1c0f2506d384478489c11aa08d3046b81b2c0716038f0892848a42422068502768247412b20baa8365c245c120a06bd82b4815b412f60434801ec214c11aa08d301268454c24360887001e800ec19820edc8121c06b406d2092101dc8375c0b1a089f04478489c22460de90124819dc10c206bd036b83ac40eb60e7505a08209c0076010908f58090c19d61242835ec0924124203b901b4837a4035a021304428214c22a60f9d076d81d2c17720ab503b081356090e042f812f81d5a061b0221005380554113e088f01dc82484244e002304938235411a6001b092780da42246030d03cb81d3c0f3610c7044280934087206b7026a841a4149e0abd0518822b4115208b10797820ac0e7200c508f1844d40f3a02370154838941b02022b055381e3c1f76042f03c64135607720369021c81d3c049a0797044282484218e115309028389409aa079c835bc2154109e06f1089e81ce209ab079707ce83b6c0ec6025f07c582ad20873019d0616842ba061b02210053805540046092704688235c0036124f01b4824840772112300d680c340fb2075f091783e7c218e024d09028209c0076010908f5848fc07c20a23071281c04227a0aa90918813541569030d805380884035a0155044f8223c0772092109138008c124e08d504698006c249e03690891837a40492030d036b83ac40eb60e75043282d04104e003b00848090c248606fd0892848d4155211eb05d18229c07c200cf026a83532061b00a7049080ee4249e036900118249c1bd2022100d680554111e08d504698448c04260885018681ae4195e0e7505a0810e422e2126b0375410e610aa0a7b011e8455a061b00a70109808840492092101dc8493c06d200230493837a4035a0155044f8223c244e08d504698006c2246086508a58481407c20a23071281a141492038f06e78245c122a082b035b810e4065608ef05d1803140d7a0ab506648121c09aa0ad5037480c340e06084f0364c0a4421e506bd84688235c2462113d037641ade110a02130124806b4111e0369042a829ec1f3a0eed011e808fc052201d100e58345c1f5a10ef00a38344409aa035705dd81a56067e076a8342c234411ae037501b7848c2044300a700aa8008c124e08d1046b8006c24de124f01b4824840772112303de81d540f2210c700af816341bae04a501f4803340d0a022101c78245c120a056902b6825ec0d6d022183de8214c0426037501b781da40e7e1231052081eec1ade029106b5831940f4202210345c37bc0f5d068583de8214c06d206770930812440acf09a907c24057e0772092109278249c06d207bd08638448c0eaa088f03e08159c1492038f048a8057c0dee125b089e81cfc109e1261024883e0a02bf07c101b4824840772015f0712800fa0acf07c10125821940f7a0885010980ee41242092701b48431c06ea036f03b481cfc018a084f07ca849741dda07c307c28129c09a3058905204029e02aa089f044780ee41242122700118249c11aa08d304688235c0036124f01b48448c0fae075d036d81cbc0f0e07bf056f81e641ac207e70696839d416820827001d80424014e1069052480e2c144a0a31034983d2c2452091704828342c10060b6b00cd81f740b1a04a501f48488c2461019b8432809541afd00a7800d81efc2246075d036d80554111e0023046a8234c113e0787039780ee412421227056f835840fce0d2d073a82d0400760827092780da40fae0acf03cc8249c24de011b02c68375c094a09fd00538066c1492038f048b824140ad203b38909813b20337092701dc80da4124203e903cc81b6c111e08d504698227c0f0e072f091382b7c1ac207e70696839d416820109089181d740076082704688235c06ea08a901b7848c4148207c900cd81a14247e08ed019181bfa014f112303ae81f5c111e092101dc8095415920a7d011b835fc014e0f4b03b781a2c1492038f019e824140766049f84b1813b2023706db05a0804240eba003b041381f5c124207dd0564829f402360d0b0057405560772092109138008c124e08d504698006c249e03690891800bc02aa02ff089f83b4c224208a10755809340426094b04a3825441d8610c702768146c240a038b054f8245c093e058d02528159c0ad1049f81dc82484124e036907558431c049a08d3046a822841daa086508a58288c04ae11ef042a823bc1dda01cb090740bfe124203b904818471c064e08c301c7844941da20bc880aac249c11aa077f03c883a4c120611c7066980c9c118604a105e48050e12b60fb28017c249c0f1207bf07878240c238e0cd301938230c09420bc9078481ea20047001b092780da4124203b908918008c11220899036c81aec0d9e06c5036e847842242024d001780c0c21f600fb0370824a41bae10c70066809d4051210d6807dc1b6410aa06c5044c8224405ca0a7d011e8435a005f002303678006c0dba1123035d8093411320891089081b6423c206ab04c781b140d8208b904598493c06d2092101dc845bc10aa002f0370824a40b1a0dd7086380fa41e4e11530902847bc1dee084b05248127c1e85002f836e81aec049a06d901b480b94229e0f9d053e8452c179e06bd014881b4c1bfa0d1103724008e0036126f092780da4124203b908918008c01f602fd073c83cb405fe0303017d843ec1d5a0eaf07ed83b1c227e1121076a83aac10aa024d049481634005d) (ReplayFast.packedGroup 3 0xc361326017702478227c111e0899044d80da4124203b908918048c2556061b025982924071e0dbf04538373c122a082b03358438c2032070103758221405da0861012a845d401960c328181c006c249e03690490801a40fae0f0f00bb805e4014f0cbf037f401a61242124f01b48006c0772122700118163c091e0eff005381b64248a0eab04818471c0282038f02748137c09c6022100b4805ec00d207b3026c8090e124a0d648110c1bf403df043f065f4029e07720369024783bfc0b1e09210913805d402ee016700bc805b409b2098b00aa82e4c028200a680aac45bc201a0cbf05c74029e1242036908b780ee4091e))
def a5 : List (Nat × Nat) := [(13,0x7803501900c105482640a0028), (17,0xf006a03201600a205002200a8051), (23,0x7c03841a80c806082a413a09904402180f0028), (30,0xf807803841820b4050027410808003c81c40d005802a8140082035), (52,0x3e41e00d406403041520990440218092028), (83,0x7c03401600a004402140f0010), (125,0x3c01c20c804581f40f206802a8140022008), (141,0x2aa03f01f00f007083041780b805a02a414008a04402100f006802a8140092030), (161,0x3a41a80cc0640314184049), (170,0x3841a00b005482801240910440218098010), (175,0x7e03e01e00d406082a413a099044021c0f206002a0140092028), (205,0x9a02d00fa05501b80d4048014), (247,0x7082c014009104402140a2010), (272,0xf007082c014008804281c00a2010), (289,0x70837c19e0c105e827012408a), (383,0x3e01e00c806082a413a09904402140f2028), (385,0x3c01a80c806082a413208804301e0092028), (390,0x2000f907083501a00c806082a4138099044021c0e206002a8144092028), (473,0x3e01ea0f007483901a80c805a01a00aa035), (535,0x1ac0b403f81e40ee034), (540,0x1900b8050026411008703c81640aa048), (591,0x3e01ee0f00748390190068), (616,0x7f83841b80d70608280132060), (618,0x70836416809903f81e40ee034), (691,0x3601a80b8050026411008703c8164092018), (834,0x1fc0bf054829c13a087), (837,0xff07e83841a80cd05001800a804e), (842,0x16c09904b821c0ac036), (859,0x1900b805482801320870388120062028), (862,0x4001fa0f807603901b80d405e02d00f8079), (868,0x17904001fc0fa071034014006002f), (869,0x4001fa0f806e03501780b405482940f8079)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bd015281ea409ba098105a380a64118a093b06d38106c102e0011048d823ac25060a23031d80c220073048d018080da4124203b908918163c09ce0a4307188471c1492038b089f83b1c1226082b08ba827f404b60a8301f481a0c0cba068f007680ea41b6e0ecd0325803041afe001b805f802d2001f03b9000d8003c05fa0e79017d843ec02ee0eaa8007c006c249e0369049080ee422461227001180c0c001e079703a780934007600e30769800e40de2043f0535824542029003981dc82484249e036901818003c0f2e017f000d8489c0046112303a780934007600e30769810e40d6e017d00b5805cc0f1e078d001c8249c198204a1019582b6c0f2600d5052782af4115a0f2f04158031404ca02770141844d40f36058d03654035609420927049081e5c02fe074f01268035407c203e9055d847ac0d0a0c20806ac24840b12058d03ce805e40f35003981dc82484249e036901818003c0f2e017f09138006c0046112303a780934007600e3076981adc0eee06c5038884aac02f6003904fe841a4149e0abd0518822b41e5e0913041581ce406ba03e1006a81c2203df007d08d4405fe05e202e506eb81e6a0073092101dc8448c001e074f092780da402f609fd000d80c0c244e0023012681e5c007600e30769802b40f260711036284aac02e6078d00b581e3c02fe017d035b800e41492038f048b8244c120a10e701f4813b40f3a09650909805e40d2e0e2f03cd400e60872074f012681e5c115a08a9045880dbc1e5e035d039c8031400720fbb05d1821041925017b80078448c0772124f01b48006c0606092109138008c0e9e024d03cb800ec01c60ed3005681e4c02e6078d00b581e3c02fe06b703bb81b140e22058902c68164c0f3a079b00bc841a4149e0a310091848a4115208b1039c8133c1b2900ad8243802b202f307970442834441c1a0291039c808bc06de0d2901888050609fe0a808071c448c0e9e0369049080ee4120611c7017f80e3c224a096702768255c12b601ef03cb81b140e220369049080ee402fa016b00bf805cc10aa078f03c6823141b7a0f1b04f081e6c094608850172832dc056a02b7007181e740b120c0904f380f8c09220f348071c1e5c1bfe09830034c1ce406da0762801dc0da402820927024782a0c0de2069905544003e06060921092780da4003603b909138008c224601ad00348038c0db206d703c283ac40e2e075b0922839d4049a017903f98223c18ee0827001d8042409a6016900b78003c1006116700bd81ecc0f4e0b6b05b48129c124e0adb03e38105c13fa03e100668337209a7071703c281b640dfa100d021f8273c096707a700b2c05940f65017b80848448c0eb6003b0413809340e2e078501dc82484244e0eb1073a81b5c0db201ad092780da402d2017b00b78003c1006116703d981e9c16d60b69025182b6c0f8e041704fe83cc419ba0d6500668249407c1041783ad809340b12058d02c981f6c0fb20d1100cd83b3c0ed90179889181d6c049a071703c280ee4124212270758839d40dae06d900d680da41d560b3f04818471c05fe0221000180e3c224a0ac7020b805a402f6016f04b3849540f6604ed04628255c12b60f1b0698836f40836032f0251805e404ba09250475848f407c600cd0174847ac06a70841072140976123e111d01f4405e60eb60865012681c5c0db2036902c48164c09a607db028580a0c056e0cb70420847ac1746019b092f8033c0eda092507a78353201c70069018182484249e0369000d80ee4244e002308918084c02ea017700b3805e402da116f012e80c3411360307037381a9c0dd606f503798038c167a024d02508231c124e0e57056d8431c0df203530374812941e620abb01f083c541e1607028252c213c0b12058d0381838340e010353844f8226c14620d2906e782992060f100d04db80c1c0f3d00e388918493c0036092101b480ee4244e00230181801a404ba017700b680c341136116f09558227c02ce0213037581bd40de60353002482924071e0dcf048b8244c122a101904f080f84218e0701006683e32009306eb012680da407720123045680dd406fa036f024380d740dda06e9037c80124019e026507db80a14016a00d50071832ea06a7001b00b6805dc0de60167037a8448c0dd6124f049080da407721227001180c0c00d2025d01868226c22de12ab044f805e4042601ad02c4816340b260701044280d4c1492038f06e78245c122a09e102518134c202e035481a9c1bd4113601230914822a41162036f0267836540dd1030d85c9840341ded025d80b6805e402ce01770109806b406d2092101dc8448c120611c7065f80e3c0dd606f503798259c049a08c502768255c12b609e1080c8128c0e0208850172832dc056a02b7054c83fec019a11510376844dc04b900698186801a206070921092780da4003603b909138008c0606079703cc80504091e035303784123e0b1e017d00bf805cc132604a103c6405060772036900a081adc111e048f02c78448c0e9e06c5038882484244e012309558186c071e0dbf019e8229c231209170489824540ec60a8301f4848e40cca04d904c580c940cda104d060481bc40e72079d06fc8087405c611bd0168c0b44184d014182478163c07720921091380da41eb6090308e380504071e04df01a6807be03de06f081a6c3d6c0d860777036281c441242017d00b5805fc0f1e04d906b2812f4124a111501f4839d425060b3e8181c006c249e0369018180c340fae017700b680d060dfe100d03d440c361242124f01b48006c07721227001180c34248a034101a681bf406a7043f055440d360b1e017b00b78264c094207a681a0c1b5c111e0899044d8227c07720921091383ac41cea0b4100848448c0eb60827092780da4091e1175009182ea40c360c4506df80cf4114e0341048982454035e0db103b682a0c01860665019281bf410060df905b380192061b058f044f80ee41242122701b4805d402ee017900b68264c061a0ad9025081bca061b017502c7805e40619) (ReplayFast.packedGroup 2 0x98b00e883bb405ae02ed03ef8035618120cba805fc0ee406020369024683bfc1242092906eb80fa40cba068d06db8135c11e6128304c8400ee0db606dd078781fc41b8a0e75063b82b7c1ac207e7059e839dc0712078903c381cbc0eba085500bb824840b12058d02c981f7c0fba12510442829f410ca02550776808c4046e02b500e580744039e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x40b0206800ec064e08c30698400ee0db606dd078781fc40772030101b4812341dfe0dc5073a831dc0eba117503c48215402ee0921001d827f4017e07dd09288095409ae) (ReplayFast.packedGroup 0 0x1dc3bfc124212270891800e40f1206dd03df83c3c120611c701c78138409d6))))
def a6 : List (Nat × Nat) := [(7,0x3c01a80c806082a4132028), (13,0x9a82d80ec03e01c00dc04c016), (28,0x3e41c20d4064830415209904301e0092028), (29,0xf007083601a80c906082e01520a004c822010c0780388124050011), (36,0x2000f807083501820b4054829c13809904a024011008703c81a00aa010), (52,0x1900a9053812006c02e), (86,0x3841ae0d405c02d014009c04c822010e084), (95,0x10007e83981c20d006483081820a905382881380990450218092007), (106,0x2000ff06d03041700a004e0248114040), (160,0x6782c015e0a605282380de02e), (178,0x1e00ce038014409a049), (191,0x1c20c806082e01600a004081e40e2048), (247,0xb404001d008203e01e00dc06a0300120064028011), (302,0x8003b01d40c105e02e01600a7052028011808a), (360,0x14107f02000fe06e02f015c082037), (387,0x1c20d005482801220880438138098010), (390,0xe105482881400880430210098010), (416,0x7c03841520a004401e0098010), (422,0x10007303841b00c806082e01520a705102801380860388144090011), (425,0x7e03e01ba08003e81e40d00550248104070025), (594,0x2020f8078038418209004001e40e206802b815405e010), (601,0x1e00ce06601c00a2049), (617,0x3c01c20b005482881400880380144092010)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1175077f81e141d620e75036b81b6412420d0b031d80f54025a012b00b4805bc0f6607a704628059c031a01eb03258074414460c670066833dc19d20b6305b082d7c16b900bf818083aac1206040b02678103409c206d7036c81fc407720369024683bfc0f0a0eb1073a831dc124200bf03ec819b405ce02d506f481364184607da8336c1e140db204e1020681b5c1d5607f101dc80c0406d2048d077f83ac41cea0c7704818102c099e00bf03ec813ac0f7a01ad03ad845d4049a066d03468033423d60353026b419b60f0a06d90270810340dae0eab03f880ee406020369024683bfc1d620e75063b8240c081604cf005f81f6409d607bd00d6845d4049a092101f0832ec123201eb04c5819fc037e0db701d381db4018a0ffb081980adc02ce07a6831dc1b640dae03b9018080da4091a0eff03c283ac41cea0d0b07558240c081604cf0206813ac09c207f1063b82cf41cee07bd00d6833840fce075b08ba809340f06072d0490816240b1a059303ed81f640a160865013e80a0c051602b7055981e9c118a016700f58192c1446063b08f580c2410820011065b827c40532118a8325c1e9c0eb6086501b48123422ea024d036c83bfc124a114704758210417460d7f006781db4066e0db680f5c1b5c0db20eab03f881e141d620e75063b848f40307128304754059e081a040b024a836341302084b049d831bc09b9011f81dc8493c06d2000f0180800e404ee048d077f82484244e112300c18047c227e0ec705c980c3408760aa900b68263c0c960354808fc2484249e0369000780c040306116f01dc812341dfe122703f88225c120611c701c7813840816040d0267832fc023e01eb00ba8059c02da04d9037a81bcc1aca066d0247c249407d101eb81dc82484001e0301092780da4238e040d065f81bdc091a11230375845d4007201ad0109809dc03d6085301788486a03d7003904908003c0602124f01b48471c081a0cbf037b806b4081603b9048180e3c22de0213013b8489c091a112306eb8123c0e0202e500f54047e112e018304908003c0602124f01b48471c081a0cbf037781b9c07721227024683bfc22de06a7059e8395c1a5a07e7037b8448c0dd61175001c80934035a090302058133c09c2038f03f88084c04ee058902c68164c0e060701044282194023e012d00ba8059c02da06f50379823140cda068305118214c019a11eb054981a3e19260829015b808641be9068381268246c228e041b015883a820cdb06ef035381b9c23ee10bb072c831dc25060665847583594092a04dc808fc2484001e0301092780da4238e040d065f816340e02059302c4800e40dee01ad0205845bc042603b9013b81234224601eb07ce8047c1db50183801c8084c0772124f01b48003c06020277024683bfc1242112300bb821540306113f0763845d4035a02fd032580d54131e092708638486c07c1064b80d6844fc04260369032e848141bae02e5076a40bf6227e058902c68164c1e1a0ed5090283e741db60db707668097c05f7034307a64060e10aa0177001c8084c0772124f01b48003c06020277024683bfc124212270891822440fe2089704818471c071e04e102058103405f601ad02678060c091e065d017881a341b6e0355026c8262c065e08f5090d823ac0d720caf017e4123e0602090302678225c112203b901b4812341dfe092106eb80f8419760849048c824941a62032f024780bbc05ca02db026c8141e146e07e08247c123406d2048f03af809241ea20eec8247c0da4091a0eff01268481423a20db70062823cc074e08eb03b88494413150183800780c04120611c702058133c00721123092780ee41242122701b4809dc071e02fb00d68103409c2089703f88224402ee02130246816240b1a059300c18123c078d04cf81938124611860bc88247c06b4112e0891042a805dc04260eff032e80d54065e121b03af81d841f3a0edb03a58097c090f0cbd03ab4060e249e059302c68003c238e040d02058240c112e0891042a805dc0072021301dc80c0406d2048d077f82484244e1123048d8212412320d3101978060c0ebe024907768072c03a2043f820d81d420307124f02c9816340b12003900d68215402ee021301dc80da4001e0301013b824842246024d0902847441b6e00c500c181f840ee20bb301a18105e0e8e0e7d03e54060e12320849048d8215402ee02130442829f41dda023f01488072c03a2041b00c182f041d8903c782c9816340b12085501dc80c0406d2048d077f8248414460417035c832bc0ebe0761073a83e7414fa0c7703a582b04046a0cc901bc80f1c00260fca820bc164c0b1a03b9018080da4091a0eff0126845d4240a11d106db8031411e603a703b8840ec23f21251043283bb4180e01d101aec12c409b902fb820681384112e07f1044880ee406020369024683bfc007e02fb032e81a341b6e0355026c8262c11ea03270181c1b34124208eb085a80bf6124a0e7501f484a0c18ed02fb801f80da4124203b906eb832ec0a0e07c0801fc0da40772058902c68164c007e07c0813bc248409ce0691007bc0e2c007709130541400e6001e124f007b800ec0fae00e3001c403de0772092101808489c06d2116f007b8038c0d2606ff0206805ee1b4201798923826da01ef0301001c83c3c1ba206fe801dc0ee4001e0301092780da4091a0eff04908489c22460177042a800ec113207f304478227c01c6075d036d81cbc0f0e07bf056f845d41ac207e70696839d418ee0d0b04138042410060b6505b5805e4124e00f70834829241e9608ad00cd836dc20ce07dc807bc1d74104e085500bb824840236058d06eb818ec0d1a11cb051c803dc1bf607a880bcc0ee4001e0301092780da4091a0eff044f8038c0f0e072f04908489c15be0d6103f3834b41cea07bf044782264224612ab009180d541492038f032e813ac12260dd7008d4038e113e089901dc80c0406d2048d077f82484244e058f02738323c07c20a49032e822b41b6d003b81dc8003c0602124f01b4812340075) (ReplayFast.packedGroup 3 0x57e1b6e065d0511404b6111e03b9018080da4091a0eff04908448c023e0a4901c781034122603e1032e81a3406aa04d70323804ae11de0332808fc123406d2012304568249c1b6e065d01f0400fe22460755042a805dc017e03b9092780da4001e0301001c809dc091a058d02c9800fc0f820a4909308048c233a015e805fc0ee4249e0369000780c040072027704908489c2246011f07558240c238e038f0206802fc197e06fc805fc1ef4035a048d03ad8093409ca00bf02c68145c16b20ae5057182d6c15c203b901b481f64060205930275816240fb6050b015b80a2c0506086507558240c081604cf02068102409c2))
def a7 : List (Nat × Nat) := [(28,0x7803501820a904c81e0092028), (29,0x3e41c20c10548294140040), (31,0x4041e00d406082a413207102a0124050011), (95,0x7803501820a904c8218092028), (113,0xf907083241820a904c821c092028), (123,0x3e41d00e106082e01600a90500220080028), (143,0x10007083501920c105c02d01600a704c822010e049), (149,0x3741a80b404a8248108014), (150,0x2000e106a03241820a904c821c092028), (175,0x3841920c105f02f01700b004c8258110049), (188,0x3401700b0054828012208d044021c050010), (189,0xe106803241820b805802a4140091044021c050010), (193,0x1cc0da061030417e0a9053828813c09c049022810c007), (245,0x7803981b40c105f82a414e0a204e024810c070), (315,0x3e41c20c906082e01520a004401e4092028), (381,0x16e09904b8218108056), (382,0x4041f00f007083241820b805a026411008604201e40e206802c01540a0030), (385,0x2000e606d03501840c105c02a414e0a2050027813809204502180a8004), (430,0x7083701b60d806b8340140060), (483,0x4041f00f007303841a00c906103041780b4054829c14409c04c822810c07903881a00b00550280100022004), (523,0x1f80f8078035815c08003f81f00f207403881a00aa050), (543,0x7603701a00c405a0230098034), (579,0xc906102e016e0b405102801320920450158068018), (583,0x4001820be05d82e01600a0), (584,0x1880a404e8250110085), (615,0x1880a404e8264110085), (643,0xfc070837c17409c04902280fc07c), (818,0x7083601a00cf06682e814009e04e0248114060), (839,0x38185e41f80f807802000fe07d03c81d00e206c03401600aa03c01c00d4060025)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7d015a80a4410ca058d012683bb403a201cb092882214112e07f104488163c0b12048d018080da40772018908a983fec151a0db701aa831ac114601d300cf81eb41a2201ac80e9c163c124203b901e38288c086e03a703b24062610ca058d02c9827c4049a089102c7816240772030101b4812341dfe01b100ce842bc06aa0c6b0451806b4086e019f026e82604143e041b047a81094127604710488806241b3a08eb01d380e94037b029b04cf406b60f5a07a304c182f040ec9019f821b8451a03130437026e82604143e0425049d811c41b3a012584c181daa017f059302c68163c10aa07dd012a82194017e0927066981284094e016703d4402fe0772030101b4812341dfe089102c781b6c167a0e7703f8837141cea0c7702c681f7410ca0255044281e1c0e5e058903ef845d409c2089702c982154124200bf021e805f402d6017303da81ea407d608c5050f833bc1aa607c9073d821d4025a01d1015080ad4055602a90158808bc043a0217010c81d1406da037303b78066c024a082906db82df4033e011100c6404960b1e07c902c481f7c0ede026b02c681f7410ca025500268376c024a0a2300608345202ef042504c0404960b1e07a902c681f74110a058903ef8164c12360925020d810841e3601d10213810a411d602a1019b80ad40ede022f0043808741a260380805fc2b7c1ac207e703ee8219404aa088503c381cbc112e0855092883bb414fa01cb00e88073c037a0241015a81ea4168e09f101f5810dc05320a1f026e8260423160425000881ed4024a1178801ec00e4001e124f01dc83b1c1206003d080981bda007b03b904908493c06d2000f07638471c09ce07bf00b7813ac09c204e501808240c071e112303aa8489c007a00be80b7c0bc405ca015f86eb81f02017f07bf07638123406020369049080ee4017e0927066980c9c252203e102508129c06aa0df903e081e84154a10170030841ea017f0ec703f881b3c0efe03b9018080da4091a0eff005f810f402fa016b026c8262c0f5e04bd0181402fe124203b901b4827f410aa07bf076381fc40d9e06cd03bf80c04091a0eff005f81f0412520dd701f480334234e0303085a8125c173a0e7502b6815bc18ee084b06f3808a41562023b08d882b34250e0db6805fc24840772036904fe821540f7e0ec7048180c04091a0eff04428092c14fa029100b783bb402be00bf08a983fec0f860dfd03b4405be1d8e0369024683bfc12520dd7033b81a1c07d200cd06db80d54074e003f01a38228c235e116c80afc215414fa0291011d808c40f7e024b044281df40efe0b19058682ca40d9e048d018080da4124203b900fd8057c124a016f01f1803341406017703358189c24e9017783df80ee41242036901f180334182a07bb076381fc40d9e077f0180812341dfe0bc10522845b40ed2030304c18099c09620a2903e1405be03f60ec703f881b3c0efe03b9018080da4091a0eff08d380c0c13160499021b810ec09b607a102588201c007e0e1306db4057e124203b901b4827f41d8e07f1036781dfc0602048d077f80fa4159a11a706db80c0c007e049904ca400f610aa000f07638471c09ce07bf02758448c0eaa003901dc8248406021227092780da40b12058d02c981f0c0f82024b04328057c007a0927066981284094e07a100b3c05cc1dd9015f83e0821940f7e024b0442821540602048d077f802fc087a017d00b5805cc0f5e07a101f582e64143e07bb012f832b40946012d84c080426084a04dc805fc1efc0d9e077f053e84974052200c50067831cc0ed20cbd003bc097c0f75003d800783b1c238e04e703df8448c0eaa124f02c681f040496088502c481f0c0b2604eb027080c04124203b9048180e3c0d9e077d039281dfc00720369024683bfc244e003d021e805f402d6017303d781e8407d60da5046282e64065e0d5303dd839ec034e025f043a836dc007e007705118246c124a041b078d8128c11d60cb7019b80adc13060768803bc219404960885042a8033404f20291014180a1c056e022f0052832dc190e02a5010b8086405820829025182dfc01f2007700eb400fe0f7611a701d3826140ed1003d889181d54249e058d03e082194001e0ec708e38139c0f7e024b0442816240f860593042a813ac09c20301049080ee41206038f03be81dfc16320b0d059481b3c06d2048d077f8489c14fa0eed0118808d4046e0291015a8260c054a0769014c82ecc06f2073f010e802fc06aa0cbd045181eec182a00cd001e8246c124a0b33062b800fa017f021d00678015c140600a5015e8387a007f073f02c681f040b1207c301b4812341dfe06cf036682cf41cee07f1039281dfc1b6e0c6b019b842d411d60e75024c831dc00260095004c803a4106a0b5305a38207403a60efb06cb81e82007b073f036781b340efe0bbd051180254234e001300c4400e60772000f01808493c06d2048d077f82484244e1123001c809dc017e0899044f804b40b12058d02c98057c1492038f0415800f40fb204eb03ad81ef4049211750432806b4174600c50067836b40ed9003d800780c04124203b908918493c017e012d02c48057c071e082b048a8164c0b1a089f044c80da400720277024683bfc244e0213001e836840dee06eb0380806b4049a1175043282e8c018a00cf06d681bb2007b003901098003c0602092101dc8448c249e00bf00968162402be038f04158244c1492040902708164c0b1a089f04478226406d20277024683bfc244e0177042a800fc035a0169046b823440212065d001e836b402cd010980d68215402ee021304478123406020369049080ee4144602e703af83e7c22ea016f00848200c00120b688173c06b410aa017701098226407720301077f824841f3a0a7d0707808c40522016f035c832bc0e960ac1073a82ad417c20cc90685818b400b60d0c80b7c0c0407721175090284884243a122480b4c223c11320eff030d84aac067a035509028059e2266075e80afc123406020369049080ee4024608ad049381a1402bd) (ReplayFast.packedGroup 2 0x983013080a0c140601d78420835fa03a7058902c681f84049a03b9018080da4091a117502c98163c124201d308e884814243600c506db8441c144501d387d08093407720301077f824840362019d085781f2c17820a4501a381dc4212600c504c1809841346008705d240626049a059302c68215410ca0eed00e880624124e0cd280c4c164c10aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x38f005f8093406d2048d08ba81384112e089102c9816340b1e0589042a83bfc031207e1013380d54064e01d30424807ec0ee20bb3065e8105a04cf01b10902407ee018a) (ReplayFast.packedGroup 0 0x313000f01dc8248406021227001c8471c1206))))
def a8 : List (Nat × Nat) := [(28,0x3c01a80c10548264092028), (30,0xf006a030415209904301c40a8028), (31,0x1cc0d606a030417e0a704b824810c054), (59,0x1ac0d403f81e40ee054), (95,0x10107803a41c20d406483041680a9053828813208604281e00e206802a812006a011), (132,0xe106e03601a00cf065831c140060), (146,0x5e01f00d605b02000fe07903a01a00ac035), (150,0x3841b80d8068033c19a0c706202800c004c), (175,0xe106a03041700b005001f00a8040), (179,0x7e03c010007d03a01c40d005c02680f0060011), (180,0x7e03e01e00d806a02e01680a004e026411008704001e40e206802c01540a0030), (183,0x1c20d406082e01600a004081e40e2054), (187,0x6f83701a00cf066831c18804c), (196,0x10107803841a80c105a02a413208604281c40d005502800d4050011), (207,0x5f01c20cd06483101820bd04602000fa0790360154098035), (214,0x17807f03e01980c905c028013208804001e40e806802b013006a018), (222,0x5f02f01760b205501fc0fa07b), (235,0x9a02d00e806d01e00dc06a014), (253,0x3e01e00b404001fc0f207403881a00a003c01b80d4060014), (307,0x3e01e00b404001e40e206802a814006a019)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cb00e88135c09b60437047a8325c0d8e0e75059f8011c08ea0d1100ce801340f5a114b066380d22008f07a3025b806b20003112300078493c007203b9049080c04244e003d08e38240c071e006d0273813ac1122085501b4812341dfe05e502d8816240b1a059303068011c0ec2075f0124822140002016b00b9810f402fa075303a880fac099e041105cc804b40eae04950251838341a22025f00ce81cdc056e0cad0603828f4017f084901f340006112206b901dc80c0406d2048d077f832bc1cea0b3f03af82214049204e702758215414fa0231011a802fc03620001055883e7400b6074b01b680de40e6e0013010e8044613a20032805fc139c0ebe02490275829f405220d1103ab8179c047205dd02ff822440d7203b9018080da4091a0eff0657839d4167e09d50442827740c1e05a706db80d5418d60bc1052280d1c065e08a3019381d2c0b420f9d01308021c0356060307d3802fc109209250776823ac039601d1025881d44086e04dc805fc17140bea0891035c80ee406020369024683bfc195e0e75059f81d2c010e05ad01a38168c112e04e10849816f40ebe0ed703058139c0c1204eb02fc8139412060c2f02d5817ac0b3605cf02fe816fc124205b901f38268c180e128301cb80e4c072205c10258816cc0b3a0f05048f817cc0b3e00bf020882e6409ba046d01fe8176c092a093702f08172c0bae0c02805fc16f40c1605fd02dc810cc086e040702ed81d4c0bae07510278817341556094d02cb80e8c0b6d004781738493c0b26058d02c48448c001e003901dc8248406021227001e8471c1206038f00368139c09ca04e102758225c0fe20891042a80da4091a0eff08ba80624049a016b00b9810f402fa00bf03f081e2c1f420731058981edc0f560d6101f5823140fce04cf020882e641aa603f9009681f2c12aa049502518344404be019d043a80a440506028b014680634031e01810088847ac0a260db700678011c17460197042e8218c03da0f708289c1f2c1f42004d06ed80f9c1092092506bf823ac066e07708088c21041052022f092680442017f000f08e3813ac0312017d0927810f402e6016b02c9816342246003901dc8248406021227001e8240c071e006d02738138411220369024683bfc110a00bf00d88405c03a204dd02898246c1232092504938359419f2079e8289c0934019e085502c98221403620c93043281634151a02b704f8821f40772030101b48123422ea028304d082234202e01d1026e80a1c1746082904108162411220eff04908334c0bf603e702898195c06da06590054417ee06d2048d026e8225c0fe2089101dc80c041dfe08fb02fd849dc07d60613825a81e7a0bf7041102fd81eb4025a07b882fdc137411f6021d010c8317c0fce05fb03bc81b1c192a12830731417ee09ba09810096824ec0a970c07039e4144e0b26058901b480f9c0ca2007d032b819d4070200f9069d80b0401bb0d6503dc402fe001e11c702758493c06d2048d018080ee406aa0327006e401b609ce04e102758225c112203b9018080da4091a0eff049081d741b8a06db005f839d4167e051300368152c0fba0dd7049484a4405c603e903ef846e4078a05fa82a5c248405da02d70564832ec0fbe051b84938145e078a06128289c248402d60173021e805f40f6a07a9025ec136409ae04bd0250835942506048e8036c224409ce06db01dc80c0406d2048d077f837141cea0b3f03ae8139409c204eb044b8248400da07dd06eb824a4252203e90289836dc074e08f3023c8424c0ede1283012d80e4c209a004b04c88146c1e0a054b06ed828ac096207a9026d8020c23ad051384fe821540c4e0acd003e8142e047600fd024cc363c1df504798490824a407d203a704798424c25060e2f0826826441a3e054b0510401b605ce04e703c38225c15be0d6103f381f94161e0b0d0594822440db603b9018080da4091a0eff06e2839d4167e092104fe845d40e5e04e102758215414fa023902148375c0d3e0a390343819dc0c820929094881ea41b6e03e908eb83af40c9a03a7047984a0c01da00f1003682d1c0ede12710475410a604aa125107768072c03a20e0503d4400f6007a07bc8158c10a4111e02b103f482ba2085302b103f682b9a056302b1059e4109e15da02e782148223c05ce07e9021382ba2085302e703f68109c15cd02e7821380b9c167904278575810241ced0425821281c3c1ce90425844f81b04112e06bf08354108615fa040b857980ec6081608d101d88203c15e20aef020b80f5416a1040b81d88203408420b4481d8c102c07620b3c8205c108415da040b073b4108615e20aef020b80f5416990417820681c141ce9040d83f581fbc0d6206ad063b4102e08120aeb057681c140e0e0b4c8204c1aa4113608930355841aa07c7070704698236c239103d581e381c1c1ce903c7835782274112a06b3083540ec605ce0aed035881acc169903a581738235411ba06b1035982fe205cf02b10355839da057b0eb90355839d205630891044c83d7201bb086504428062402e6016b00be8003c249e043d001e8448c0772092101808489c007211c7048180e3c017e024d01b48123422ea089102c9816340b1e0589042a83bfc1b6e035506358228c143e02b1023c80674057a02e705d980e9c066e03a500548288c123609250475803740f720f1b03d640376110a024d02c98163c1a220e0d015b8067c0e7500a9843282214049a08550066847ac04ea0c93041080a0c050e02b70840802a413e20cb706438223410b201cf0724839b400da00f9006e80b040e9102e780ce81d9c0eca077300968097c03a20cac815ec06740762004f013280d24195a08f5028940ac6249e000f0246800e406d203b906358287c06020db70442809341206089704488164c0b1a058f02c483bfc1242122700e980744196e02b5015b80ac413060dff015e82ecc197a0740815ec225c11220767067781daa05630897044881ee419de07cc80e9c137408e207a3009681ec20313003d089180624249d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4db024b841341812102f01c0807ec010a074880c1c248407d209fd00d6807ec1c020e81037181f341cea04b100c182cfa035b076b0817812c42099018f818080ee404ce0db701268248406d209fd0246845d41dfe0fa100c7806740f960bc1052281dc4212601fb03f080f2c1c29019784d882982031f024d08e88486c018a1107065d4062610aa03690246822140312043d00be81364131604d700e88063403621017033b8375a031b089101b4812341dfe0db701aa831ac11ea03270208823ac08e2092501f480f84209a03a706ed819240701018981b4827f41122048d077f8099c1b6e03550193806041bae069f0343824a40c9a128901f44060614fa029106db8093406d2048d077f849441dda) (ReplayFast.packedGroup 1 0x18f8493824a403070d6503db40216049a092101dc80da413fa03010246845d4112e0891077f8099c1b6e035501938063c1bae0929090d80fa4033a01ab01d3823cc0306))))
def a9 : List (Nat × Nat) := [(0,0x4041e00d406082a413208604281c4050011), (30,0x7803501820a904c82180a8028), (35,0x2f00f8070837c1980c905c028013208804001e40e806802b013006a018), (54,0x1e00e907083501920c105a02a414e0a204c821810a0780388154090011), (66,0x8003e01e00e607203841920c105a02a414e0a204c821810a08003e01e40e206802a814006a030), (84,0x3f81f80f807802d01640ae04001f40f207103401600aa04101b00d4028011), (95,0x30417c0b8058028008003d), (110,0xfe070837c17409c04902280fc04e), (136,0x97044015c06e02800c005e026010004401c008), (192,0x8003f01f00f007083241820b804e026411408804302000fa07903881a00aa05001e00d4060018), (193,0xfc070837c17409c04902280f804e), (196,0x10007c03c01cc0e106483041700b4058029c144099044021810a08003e81e40e206802a812006a011), (198,0x2000e6070837c1b40d006483041700b005382881320880430214090018), (199,0xe106f830417a0ba04902280f804e), (203,0x4001fe0f707203781ae0c205f02bc14409e04e024811407e), (233,0x7083701b00d00638310140097030015809c04c), (344,0x552), (350,0xaaa08b), (371,0x57c), (466,0xba008b), (472,0x5ce), (483,0xaa80a3), (490,0xafc0a3), (497,0xafe093), (516,0xaa8093), (517,0x60a), (518,0xaa8023), (523,0xafc023), (528,0x632), (530,0xafc0c3), (531,0x5a4), (532,0x2000fc07c03c01c20d8064828010007d03c01c40d005502800f006a030), (572,0x4001fa0f407303841840c105c02a414e0a2050027012e09204502180f8007), (588,0xb804401e009004001c40d00500180080022007), (606,0x8003981c20d8068033c19a0c206082e01600a9053828814009204502180c0007), (645,0x5041e009004001c40d00500180080022007), (651,0xff07303081820bf054829c14409c049022810c007), (653,0xff07303081820bf05e82a414e0a2049022810c007), (677,0xda067030417e09c049022809c02e), (777,0x1c20df06b833009c04c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f1065b80a64039607a701f58133c23160067002080192013b075b02c681f6410ca058903ed8164c0fae024d036c81b5c0772030101b4812341dfe07850758839d4167e11750755824841b6e035506358228c064e043b01fe80f9c12360925005b82f04066e07c7047583444056e009d044482a9408db04370072c12540835009d82c681f640b260cb700e58067c0f4d00998420820cc13e20099016080272016f02e703ec81d6c0fae024d067081f9c0f0a072d03c181db419e20bc304c18031404c20285014180adc016e00b500cd8027c01ca084108c5832da07fb085101fe410ee0db206d703c283ac41cea0b3f03eb848f4074e109303b680dcc079a0bc304c18031404c20ba481fec1d6c0fae024d01808033419ee016101b680de41782074303e38004c033a0d1105d180a0605020be680b0c1f5c0eda0cf105e18444a000303b9000780c04249e0369024683bfc12421227001c8000422de016101d1c3c9417250181821d82e6a02c30921092780da4001e03010000845bc007a03b9024683bfc244e003908918225c238e090302758138409ce10c901c78404c0dd61175012680ff413fa018d00c08099c036200cf04d2810f4174612010148821041066022f00b081bd407460dd7049484a440ca2066f01f481044131600ed082684532074701b1080883524202d0181815880ee4249e036904908003c06021227024683bfc0002116f044b8471c09c204e7001c8240c2192038f001e80ff4031a1123080981bac049a0e570275836dc0302092901f48104403f60e8080c0c003c0602124f01b4812340772035501938228c18d60921091383bfc0002116f044b8471c09c204e7001c8240c2192038f001e80ff4031a1123080981bac13fa04eb080880e8c0e06041102368060410a6084f065d80f2c0dd1046d8492828dc12360885021e8403c0de61147020d80adc092a04d906048303c086700cd065d41046124203b901f482ee4079610aa81d1c0ac40002090301dc8493c00721011000780c041b6e036904908489c091a0eff08b78225c238e04e1027384324071e003d01fe80634202606ef03738395c1a5a07e7089181bac049a11750275807ec19760853012d80e8c1782113908a840ff605620897092780ee40072000f04818404c0dde06e7049080c04244e0369024683bfc1cae0d2d03f38471c09ce10c9089181bac049a11750275816240b1a059307408404407fa098301d180a0c080f083700cd40ff60562112300078471c09d604e701dc8493c0072090308648404c0dd6030101b48123422ea0897037781b9c12421227077f8395c1a5a07e702c68164c0b120e81080880cec0dda115105e080fe6094a06f881d1c2194110a024d04c180a44050602b701178066c13e202190414837ca06770865044280934036200cf04d2836e42402068e8145c08641be5025b885581bb406e61113019d80d1c179901fb88fb80e9c215606ed05e680dcc079a0983006280984068e0ba48042c07ec130600c505ec40006007a03b9000780c04249e0369024683bfc12421227001c8448c10aa0001089f845d4010a09fd012d809340666028b02758293c071611430489820ac11aa03e901f08263c0c3600ed01d3837e4039d033381728431c05e30929076a40a2e001e124f001c800f400020085012d80a2c2246113f012680ee4060203690246845d41dfe0921091380bc4071611430489820ac11aa03e104c7847ac036203548178c003c249e0039001e80004010a025b01458448c227e024d049080ee406d209fd01808123422ea0eff091380bc4071e0913041580f84019a11eb0052806c4046e035506d480ccc1e22032f846a8228205e3113f0126824840772036904fe80c04091a1175077f80bc411aa098f030d80d5400a2026700d88033c02d60173021e805f4134a0ba3079083bdc09b204d7015b82104147204b5074a80bf61bb60cba8178c44fc049a092101dc80da413fa03010246845d410aa0eff045083a341e22026706d4836dc06aa029101998249c07d203e101d3803341d9a01fb07d240a2e2246113f01dc80c0406d2048d077f82484244e04e701c58292422860913046a82a0c07d2098f03398442204b7092101dc8448c227e036904fe80c04091a1175042a83bfc244e0f0f027380e2c1492054302a08450c1226082b0482825e404b608d5054180fa40a32098f030d837e401da03a709518073e23520ecc8042c0ee4007a000f01808493c06d2048d089180004227e1175077f82484244e003902c68163c0b260ed5078780924110a08650042813ac07160a9f08a18245c105608d5045c8263c06aa00cf06198072c03a209df077b40216227e058d076a82194110a058f0787809240b120f0d02c980da4091a117507ed821541dfe008507468228411aa08bb03588263c0c360355002883aec036200cf05468405c17460c93013f80adc039e0829010c8019413e2018f80338393a010b113f02c683b5410ca058f0787809240b120f0d02c980da4091a1175013380bf403f6019d0036c426c1d990001801e80ee4001e0301092780da4091a0eff04908489c0072112304488225c238e090302758138409ca04e701c7801b40002018d0042832bc0d720e75059f8063c02d60173021e805f40ea604bd03a84063e112206b901dc80c0406d2048d077f832bc1cea0b3f044b81384031a04e70275821541242018f06eb824a4252203e901458093c1b6e0627003e819bc23ae0a3903a84093e1242092901f48375c0d720caf073a82cfc074e047903a58326c049e00870025846e4051b111303b040a2e06d20dd7053e81a1c0cee023906db80e9c0c9a074b064d83e9c03db11b903b04063e0ebe02490442829f4056a01ad01f0821241dda01cb00c7406b60ebe0a3d05538063e037e01d1070281d42031b0921016d80b94218e02f10493824a419760fa100c4c145c0fc10085849080ee406d209fd0448821540602048d077f80624010a016b021e805f409b2098b00c68033c134a0287056682494031d) (ReplayFast.packedGroup 3 0x5bc2494146e00b701b680ebc066e074307818160c0afe08eb02a7834e40a0100b7836c80ee406020369024683bfc0fb60eab01aa80c9c124203e90492828dc0fae075b065d803340fb208a306358093422ea076d067880e04016e0283015b8066c19ea0e0b04208067a016f07db03eb81e140db20c15013c81f1c0a520a45051440276124203b903ad827f40fae024d036c81b5c0f0a0eb1073a82cfc07fa043b065d4010605ce075b03eb809340db206d701dc80c0406d2048d077f81e141d620e75059f833840fce0eab0481845d40e5a078302c4816340b2607db03ec82194013a01b10067826941a8e0ba3013f80adc1082))
def a10 : List (Nat × Nat) := [(0,0x7803501820a904c82180e2028), (32,0x10107c03c01cc0e106483041680a9053828813208603801a00aa011), (54,0x1920b80500264110086042015806c018), (66,0x1f00f005a02000fe07903a01c40d005001e00dc06a014), (76,0x2f812e07e02b810007f03e8154078030017809804a00e), (78,0x8003e01e00e606483041680a9053828814009c04c825c12408604001fc0e006802a8060028011), (91,0x2000ff07e03e01e00e907303901c20c906082f817a0b4054829c14409c04c825c12408a043021410007e03801a00aa018), (114,0x7603841b60d0066831011804c), (176,0xf807802d81520a704c825c10007f03a01c00d0041), (192,0x3841b00c90618244110048), (196,0x3f01cc0c206082fc1520a7051027012408a04301f80f8007), (198,0x8003981c20c206082e01520a7051028012408a04302040f2071), (199,0x3f81f40f6066032010804402100e006402200a), (214,0x17c08003f01c20d806482d01400790360154082034), (231,0x16c0b4043021010007402080f80780350180090040014), (246,0xfd06082e01680b005782800fc034), (253,0x1f00e606082fc1520a7051026412e09004302000fe07903a01a006a010), (295,0x8003f41f00e607083081820b805a02a414e0a2050027012e092045021810007c03c81a00aa034), (301,0xf807302d81520a7051026412e09004302000fe07903a01a0082010), (320,0xbc82b807c030017809804a00e), (325,0x1c0c0fe07d03d81c40de064), (326,0xfe07c02d816808003c81d00d004101b80d004c016), (376,0xc105e821810807c), (382,0x4001ac0c105c029c1400970490218080016), (407,0x1840a204e824810c084), (409,0x1c20c105c02c014008604202040f2071), (413,0x1c0c1f80f807802d010007f03e81e40e206802a80d4032014), (465,0x3841b00c905102481140880430210090010), (508,0x2020f807803841ac0c104802000f2071034015405e010), (515,0x9a02d00fa05501b80d4062014), (520,0x10007f83981820bc054829c1440a004c824010c010), (537,0x80030417c0b805001e4072035), (541,0x3e01e00e606082fc1520a70510270132097049021810007f03a01c00d0035), (566,0x7603841b60cd064831011804c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc907c080a441b520751021b8135c1fca017d084c4011e09d60369024680c04124203b904fe80934019a11eb0052806740356023701418136c09ae0da9021b8011a006f03b901b48248407c204eb044f822640602048d077f81d740f0e072f036d82b7c13fa0d6103f3834b41cea003703378189c00fa00cb05668351c1d6600ff03d482e14147207dc801bc24840772036903ae827f40602048d08ba80fa407c200ed0272813ac111e0899077f80d54156a12ab047781dbc006e016902b6815a412f6121880b4c1d740d3e019b051c808dc022b0da903d4400de0eba0853024681f7404aa042908d4810f41fc9000781588227c0772030101b4812341dfe058902c68164c000e0da1037f81bbc0dce06eb038181c041cae11750126821941a5a07e7019d84874156a06f901f581bb2000f059302c681624111e089901dc80c0406d2048d077f8248410aa0361008a806c4000e0caf035c81d840ebe0e7505a08351c006e0169012481cdc02d608a7019e80e740e96021f0870405ae11ae003700d880da4091a0eff01af823bc02d6017303a5409261006003704428092403620855044781234043a0e0d089b8324c0eae023105b28016c07f60a1d0872405ce199203c101db831242355016b84018092410aa0ffb07ce82da402e6043d0087c043c087d0169835c8223c11320301024683bfc195e0e7505a08200c0ebe0249042a802b40c36016903ab822bc02e6043d06888287c045e07508003c06c4111e117501268033c04ce027506dc82e8c02d6017307cf8210c0f6e07ab000383614045f03ed05b44045610aa059302c681624113e088f044c80ee406020369024683bfc1242075d03c381cbc0db60adf03ef81f7422ea0d61044281f9c1a5a0e7505a08351c100603fd01af84a7411de040f008a829f4045e016b010e81ed41bda0744808ac200c0eba07dd04328095404620237015a82d9419ba02a1008a8043c00b607a9050e8106a081f07dd03ae8223c0ede032700cd822ac046e0b6b053e8043c087a0a1e81fec229c067a032681b0c164c0b1a05890447822640772030101b4812341dfe092106db80d54243a0ab5045380cd4255608d7019580c9c06c2074b03b081d5c0ebe019d07068438407eb1203039b40d86064e024d01b0848c407ce085f0066847ac014a019d014181dac130607cc81b0c0c9c049a036103e581dc40fc2019d0062847a4056e039d04228087c1925036181938093410ca036103b981f3407d700c5015b40d86110a024d019b81dac1c1a0d1101ce80a441b950337843280314034e0d7e8193c1d740ede07df03ee8221403360237011780ba6043e021d0068c0e740e8900a9801e8003c249e0039000080b54111e07f301b4812340602092101dc8448c115a08a9009180dd406de037d06db80d7c124e08ed04778320c015203e901f081a140cde00d1053a837dc086e043d017481bfc0dd610c7013340ba607720369049080f8400fa02e9086381d14219607a88174c0ee4124203e1003e8214c20360231011d83adc01b6026703a681c6c0e9610c103a84036e2466075c8054c0ac4000208a9000780c04249e0369049080ee4091a08ad01af8448c024608ed064180cac124e08d1046b836dc06de0375001e800e405aa089f077f8489c0b12058d02c9848c407ce00d100548395c150a06ff037381bac0e060701069680cec0fcd00d1818080ee4115a0db704588227c111e048d0490813ac1f12038b02078241401b500a9803e8214c06de037504568223c124203b90174842bc01520c1303a5843c40ebd00a98068801f410a6085f0126826941746028301438209c14a600f907cf8195c17ca00a88174c214c0eba0745091981f7c0fba021d016fc08ec110a022e816ac227c111e089901dc80c0406d2048d077f82484244e04e702c78323c07160a4901f082414115a08b106db83e6c081e00db832d80fd2007b000f0180800e4249e03b9001e81bdc00830da1048a8404a007b03b904908493c06d2000f001c80004111e003d03df805bc2246075501808489c091a085500208293c1492038f048982454105600db04fe80f84019a02d50562819bc04760da903d0810dc147204d703e081284020102d583df81d54122603b901b48248407c200cd04fe820ac111e0301024683bfc1b6e0355090e82ad4066a07bb03b484a6411de032b015b8092c0d9607c0815bc305404ff028306bf4036e0772092101b481efc02de0755024680c040b12058d03e181f040496088504328036c019e0101040a8069c157e00a501b08015c094e101680d3c2214046e0e108080c1efc0eaa00cf03668227c111e0899077f846dc0c3607bb019a8069c216a0db9073a800d6006a0b40806dc1d540b1a07c1043281efc0496058903e18223c0772030101b4812341dfe0db701aa82ad4066a0769094c803141306032b04d34010610aa03b9049080da40f7e016f03aa81234060208ad009180dd406de0db701af823bc124e032b03b481cfc019e00db02c481634008207c3034281f04157a00e101f38092c10ca082b00f74036e019e037503b48249c06fa0369049080ee413fa03e901f082b140d0a00db0337804041482009d86a581eea008307bf02c4816340f8607c10125822141f29003d818080ee4233d000181dc82484001e03010913800e4249e1123001e800041d5611c7048180e3c00821013037e4010609ce07d70270813ac06d2092101dc80104013a01cb03ed809e4078a03cb086c409e61976118d00e8c0ba40fb101cb816a80b7c016f0dd703ec40276124203b903ad80da409d604e102738010413fa07d7012680c04091a1175004e806c4019e09a505d180a1c056e08410566824a40fb20c6f080b8072c03a20e0503d34027609d604e10273801040772030101b4812340eb61175075583bfc12420db701aa80c9c013a07db00cf84634016d019f836c81b5c0f0a0eb1073a82cfc247a11d4805bc1f6c1d56030101b481234077203550193836dc09ce04e50270813ac0db20eff0490802dc07d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3d83e380fac0ed90037812680da4091a117506db842bc23fd000780078493c00720001016a8227c113203b9018080da4091a0eff04908489c2246003d005482924071e04eb027081394122e0913048a8242c1056000701f480f8402d6003706d081bfc0dd600ff00bec06740362121d037c405ae218e0ac9017181f7400fb07df01df80f3c008f09910911400de07720369049080fa407c200ed0429813ac111e08990180812341dfe00370023806c40cde0627003e803fc195e06b9073a8351c1d660751021b828e409ae075f0250843c40c360169819e81d2a01ff11750064c093423d500478429813ac111e089901dc80c0406d2048d077f80d54243a0ab50955823bc0656004703ab81d2c033a) (ReplayFast.packedGroup 1 0x676116209b280b5c1d6c0b1a07d904328164c0fae00a9812680da4091a1175001b80cfc067a))))
def a11 : List (Nat × Nat) := [(0,0x3c01a80c1054826410c028), (3,0x3c01a80c105482640e2028), (26,0x155011408401a806402a00a), (27,0x7c03841920c105c02d013209604402000f206802a80f006a024), (30,0x1f00f006b02d816808003c81d00e006801e00d4048014), (32,0x3841920c105c02a41320910440120050010), (35,0x3fc1fa0ec07303901c20c206082f01740a204f024811407c), (62,0x7e83e01d80e607203841840c105f82f014409204501f80f8078), (78,0x4d81ac0d405b01e40a803e01c00dc04c019), (84,0x1f00f007083241820b805a026411008704001e40e006802a80f006a024), (91,0xf007083041700b005001f00e0040), (100,0x3e016808003c81a00b005502080d4048014), (104,0x7c03b81600aa05302380f002e), (109,0xa003e01680ae054829c10808003c0104060020), (127,0x3e01b00b805a028013208804001e40d005802a810406a024), (128,0x1f00d806a03241700b40510280138099044021c0fa0710340150048019), (135,0x1d80dc06802d01180550260114068005), (138,0x2e00f807483301920a904001e00e2011), (180,0x16809904b821c06c034), (181,0x4041f00f007083241820b805a026411008703801a00aa024), (185,0x6082f01740b805b82d01600af053028814009904b024806c019), (190,0x3241700a004c824011008703c81640aa010), (206,0x1d00e406c03501980c9061029c110087042015409a048), (207,0x7f83c01cc0c105f82a414e0a204e024810c070), (211,0x26a0fc07c03c010007f03e81e40e807103400f0070030), (229,0x1e00e106082e01600a004081fc0f2070), (232,0x1f80f004081e40e0041), (279,0x2f20cd064831410802400a0030010005), (316,0x4001fe0f006082f81700b005002040f2070), (319,0xbc82d00e803c01b80d4048014), (347,0xf805a02000f2074034015c07803801b80d4048014), (362,0x1f20e106a03241820a904c821c090028), (367,0xa083c010007d03881b80d0030), (372,0xf805802a814c08e03f81e00e206f), (403,0x1fc0fc07c03c016c0b405802a814c08e04001e00e206802a80c0048014), (411,0x7e03e01e00b404001fc0fa07903a01c40d003701a80c0048014), (501,0x7c02d010007903a01a00ae03c01b80d4048014), (506,0x1680b0055029811c07f03881bc06802e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfdb02c880edc048a02090159829f418ca1035087c80a8c1076084f08b280864058202b9012982ddc1e820ecd072780dcc01860043005a4106e1d9601b502c583b540b0e0f0d02c88215400fe0a7d0822809141e4203b700fe82284038208b5046a83bdc06c2043106d7402ce0b160005076a8161c1e1a0ecb049080b8c07720489077f8164406aa035701948106c22de08a10495824c4125a046b050d802cc087b04190257824cc1ebe043780d082a4208530e2101904106622de08a104a782e4c2142049b0460823c411d60321049281064063e103d048f402ce0b160ed50432822140b0e0f0d02c880914041202b3053e83194206a10f901518213c22ca02c1015c83d041d9a03730051c2824016600a3005a4106e05ce048901dc80d540652058b076a82194110a0587078683b2c124202e3077f8164410aa0a7d015a80b4c07f6006f003c82d1c03ea092b04a781c7412a209310212811ac16920a1b015080a8c04a60247014b80a5405320a55059c81f9c0fca0b0f058682c2c081f03fd0584829e40fc60b1d0470823a4178d03fd85a782bdc16020b07059982c0c11be0c0480fac3b5410ca0885078683f6c114208e70472823740d620b5307e782bdc054602a50580807d40376109d058d81f9c161e0e37058682b44059a0b29076682ccc06da00df07a040fee1daa02e3042a829f405a602b50122808fc046e048901aa80ca406620865044283c341d960fdb077f80edc114208b50459822e406c208bb019280efc1e42043101f6c3bdc0382080704da80a8c1d22104100a640efe10ca0885078683b2c13b209e5010d806841e9a0e330766846541afd0361845083b5410aa0a7d0118832a406c20f1307f983bda076f0ecb0495824c4125a046b050d807f4040201a101b4c07a41ebd0361817383b5410aa0a7d0118832a4056a023d044283b2c1fb608a1045981ac41e260003065983bec1d660c5107a6820140ffe001105a3804e41f9e03ef0151807241aea0351867180cae12ea09548002c248405c603b9024483bfc0b16058702c88225c065a0d2301aa80cac1efa0fa1036f81f4c0f560e75000280cec05920700819dc06d41122007f07598340420b9032b815880cb41a46089703f880b8c110a0865003380b2405aa06ef037381a9c1cae06fb038181bcc00aa0059002e8016c00d60075069680704231e07e70129838dc18ca023d015a80c06026e0fd3015140b8e02ea124a816ac0cb41a4608970164806c40df606f301638230c0382024501068305c17d210a28164c32fc117a0e208163c1bec0de6007380da8327a00cf02e7043282214065a0d23044b8437c10aa000d053e808c4046e023d011f80ad4151e024d002a8019c00e6007f002e8016c0e560b1f03d2804d401560807060b82de41c8a08c3042b83dc2049b000d01268305c101608bd001540936001a08910720804d4027201b506e181e941cea080707fa82cfa0357058b02c3816440002048901dc82484244e112301b580d9c06c6036501ec806ac122e091504858240c070a0ecb076a82e4c02ea0855053e808c4047a0eb7065480934055706ab01f182fb41686027580da800341ead024d817383b2c02ea0b93042a83b5414fa0231065480b4c056a023d0432822141e1a0fdb0126822d40d6206c107b583c4c1fc20f41000183bec06da0c51040283b340ffe001105a3804dc1f9e02a300f982b42049b0ecb00ba82e4c10aa0a7d015a80914046e0865044281224245208a1013a8093406620283850c82a8c14360a62813ac24bc125a094f04958215414fa0245078683b2c06da037907a083bac043a0eef07908274c0a06042b0771807a40882020104da807241ae9024d84988254412560865078683b2c09120ecd06bf814540a8a0a190235809bc06960a1b0295807f4040201a100f483a6a0357036501b380dac0b16058702c880004091203b904908489c2246038b04b38138c0a66053900d580d44143201b1076583b54172601b500ba800341d66105f009a8414c1dee03ef0124c072408c101b181588224c1a46000f037781b9c1cae06fb038181c040de60d2d00da805d4038207e700fe80914056610a30632838dc21f101ab81ef80f6406ca036301b380dac0b16058702c881224124203b905f6806c406620a1901ac8012c1d960ed505c98228402ea0885042a822d4116e0ee5053e808c4047a0ca907b583c4c1e82039b000180db412de0c5108678255409e207ff0225804e407de04648025c0ac40662089106918003c0dde06e703538395c0df60703038081bcc21760d2d00ba8221403820e5903f382cfc03560701037d8070410ca0885037682934009600470632838dc054202b30155826d4059202c708b1406c605ce048905f6806741fb60ecb078683b541726017504428219410aa0a7d0118808dc047a0245015a80b4c195201b10450822d4116e06b107b583c4c1fc20f41000183bec06da0c51040283b340ffe001105a3835fc026e0fcf08ca80a8a03630ecb0495824c41432046b01a58286c03fa020100d0840b41e99019d81588122417da0891044b80cb41a460359000781bbc0dce06a7072b81bec0e0607010379842ec1a5a017100e0822141cb207e7059f806740357036d06be81ba40df2084f00d0827e2033b07010432822140df601c100b881bb4149a004b0023831941c6e119101504011e10ca088500e0805c404720245015a826d40073119901514003e065a0d23086f8215421220a7d0118808f4000e0e7506e184024192d0007875b82244216e0b3e8000c24840772112300078493c00720301024680da4244e0eff000082264111e089f016a8001c0fae07bd03ad81b5c1d6211750126839d41682082700ce805ac13fa00a900e581f6c04f203c501df80f3c0eda0d7f0141806ac14920c45027081394122e091306f48011c0fb101ab83eb81234115a08b106db82abc1f6d00a983eb802a40eb5019d800381ef40002089f04478003c249e048d0180800e4124203b9027583e2407160a4903d3824140339) (ReplayFast.packedGroup 2 0xed50432802cc036a041b08b782e4c1142092b038e81afc12620a19023580cc4069e0329050d83ffc1e420043002c8016c231e02530123808241dee04af049983a7c03ba020301228082c18ca013506598085c043201070731408261182043101904010e0b160ed50244824ac1262046b050d8286406520331035f81c7410ca088502c383c341d96))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xed507658070403920fa3020e810c408be036104b58151201670921017180ee400020489077f8162c0b0e059109138448c071609670271814cc0a72000507ed83b2c1e1a) (ReplayFast.packedGroup 0 0x2b981718215414fa02b5044280ae414c6054504b580d8408620324815cc22841172))))
def a12 : List (Nat × Nat) := [(0,0x1e00d406082a4132028), (2,0x10107c83c01c00d506403041680a90520288140099044021810a071034012406a024), (3,0x5540a404401aa0c8052026412008804302140d005002480c0040011), (7,0xfc07c83c01c00d506402a414809c04c824812008804302141000710340124040011), (28,0x5f026c0fc05b02000fe07d036017c0b803c01b80d404c016), (33,0x4041f20f607a03c01c00d506183041520a7050026410c08403881a00a805002480d4040019), (35,0x5c41f80e005b02000fe07d038818409a03701a8098040016), (37,0xfe07e03e41e00e006a83201840a9053829014409e04e026412e092048022010c08504001c40d004901a8080030015), (51,0x7e03e41e00e006a83201680a90520288132092044021810a08003e81c40d004901a8090032011), (57,0x2c00e004001f40c20500268124040019), (81,0x4d816c09704502100ec07501f00dc06a026), (84,0x7c03c01c20c906082e0168099044021c1000700340154078024), (89,0x8083e41e00e006403041520a7052028013208804301c40d005402480d4050024), (206,0x7f03f01f20f007003541900b805a02a414e0a40510278138099048022010c08504001c40d004901a8080030014), (213,0x8083e41e00e006403041520a7050826411008603c01c40d005402480d4050024), (216,0xfe07e03e41e00e006a83201840a9052028813809904a024011008604282000e206802480d4040019), (250,0xb4e17e0be03f81f80c2054829c144092043021010007103080d404201e), (260,0x33c19a0b00500244110010), (292,0xf406c035418809403e81840ba054), (294,0x14c0a404401c00d50660320148099049022010c08503601a00a00490180080032011), (314,0xa4044019009003401840a00490100064022007), (321,0x5f01f20d806a830c12808003e81b00a803c), (341,0x5202200d806402e0132093048022010c08403401840a00490100044014004), (348,0xfc07c83c01d80e807203801b00d506783341900c205c02c014e0a2050027012a092047023011008604202000fe07d03c01c40d005402480f0040011), (355,0x5801c00cc04802000fa0500248080032010), (356,0x3c01c00cc06402c014009104402140a0010), (362,0x1fc0fc07c83c01c00d506402c01520a40510280132088043021410007d03881a00a004901a8080032010), (369,0x7003201600a004401c40a2049), (384,0x2f814807e032010007f03e81b00d006402e01600a004902100f004401e00e0028010004), (405,0x3c81da0e607203341840a2), (413,0x15501e00d5064029013208804282000e2068030814009a04900c8044014008), (424,0x7c83b41cc0e406e035c1aa0cd0620308144054), (432,0xfc07c83c01cc0e407003541900c20510270124090043021010007f03881a00a805002480f0040011), (436,0x1ec0d8069031810c08403f81840be056), (475,0xb003d81e80e006c035418608604202000fe07d02a0140092020), (479,0x17e09a03f81f20f007002e01680a004c822010c08404001f40e2050027812406a0300120080030014), (502,0x2f81710b005301f80f0070033019409c043021010007f03e81c40d80610280108078030010005002200a), (509,0x1fc0fc07c83d81e80f007303901c00d506402e01680b00510280132088043021010007103401500920350120080030011), (510,0xcc05a905100e804401e), (519,0x3771988b520a202d00e804401e), (524,0x6e835419a0c1058029c1480a2050027012e0920440218108010), (525,0x2020f907b03d01e00e607203801b00d506403041440a0049022010c08403881a00a805002480f0032011), (532,0x3c01c00cc06402c014009104602200a0010), (539,0x16007002000fe06102e015c0a0049), (542,0xb003f01ec0e006e83601aa0d206303041600a7052028814009c04b824811008604202000fe06102e0140092010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d70564832ec0faa092704798475202a30921017c80b8405d6120b065d827fc0fc209270479847541f410067849080ee413fa032d024480d5410aa10df06918240c1126015103d2837ec0462023b011e808fc159a049504948019c0fa501518196812240772035500068215421be0d2304818225c124201b500a88089c117a0627060b827fc026a023d08514089e00fe01b500068437c091203b908298417c212204ab009a824a40a220ca5033d8118202a3007f042a8224c110a10030118808f4047e024c809fc215421be04e3026f80cb41a460903044b822441126036b01b380d8c06ca0479025881b541b8607a5073a8221c100e0b3f068583bec0462013f00a8808b4044e07d508ea812f405ca07d30711824a4123a0d33060b812ac147502e5817280bb4096d04bd8286814c41a4a0e0704aa412de112206d504498370c1cea0b3f04818225c091203b902a38464c0a4207c50849827d413ee04b5848c8305a0963085501968348c1206089704488224c0912092101dc80be405de02e10175812c41252051101f2832941c5e04ab024e8212c123a0c09060b81eb41d0a0dd48258c21540fc20fa103d58000c110e08070015808c4027e022d065981f2c0a3e119302868349412aa1185027a829bc2185047981b380dac065a0d2304488224c08f204a7836a8370c217a07a4823cc0d9406d60893048180d9c001e051104948437c065a0d23044b812240242041b02b7832d408ce043d84bf8347a08370511049480d9406c6036701b582154112e08910449812ac093a08eb019d829ec10960f55090340cee10aa08930118808f4047e02450003807f41cea0c97044383acc06030131051d4048610aa032d06918240c112610030804808c4047a0c970059c39d4000d00338000812240772092109138448c0b22058702c58010c0066053f01c582924153e11c7048b824141d960f0d076a806cc02ea00b3077f8048422de0b930450810a40642043101df842a20243058b089180004091205910021800cc0a7e11c7076a8221404960ecb00d98161c1e1a03b9049080e2c120a082b04898245c153e053b029a8489c10aa0a7b023c80a441eea0ffd0766402ce0b160ed50432822141d96017500d9814ec0a6a0591024480ee406d603670059844bc1726037100e48215414f60f4106f5808c41ed612288021c24840772070b089f81aec195e06b903ac81d7c065a09030691839d402ea0751002180d541b6200a3819d80226059206ea8021c0ac4065a0d2301b580d9c20120e568019c162c0b0e05910000812240772092109138448c014608370420820ac1042083d041f820a4104e038b01c78259c09c60533029c8125c1fb60ecb078683b5401660175063683bfc047a02b500198106c036a116f0450824ac0d7e09310021811ac00b2006b003a8286c0601003382c583b541d96017506368091407720489005983bfc0b0e0f0d02c88248406aa03570194800cc22de08a10495824c4125a046b050d810f20067058b076a83b2c02ea0c6d015a80914047a03b900598161c1e1a0fdb02c8812240066092b035f824c4076e046b0037801e4143602a3072783f1c04320121004482dec00060cb301348128e1e9a0087871983b32006702e7024480ee406aa032901ab8162c1daa0ecb00ba831b405a602b5011e83bfc0b0e0f0d02c88248411420f130001832cc1e9a0e3301a383b34010e02c107668000c114208b3076a83b2c02ea0c6d011880d841b6a00330023800541dee04a1821883c82092f02b10413820a4107a0821041582104106e058b02c3816440912092101dc8224c112e032d06918123405c603550114808c4047a023f015a81254059206ef037d81c0c0e020e57035381bcc036a02d506968070400b2006b003a81f9c0546013706f9804841f8d049584488224c107e082b0420820dc001a024d003f801740daa0dc3009b804d41cea0c17059f822f4213d048d81968225c1126058b02c381644091203b901b580d9c06c6036500d8c06c4033a004b01ac4028e0b16058702c880004091203b904908489c224600a3052480e3c09be04e30299814e4122e0913048a8240c1d960f0d076a805d410ca00b3077f811e422de0b93045080c8c085203210218824ac1262092d01df83c8408d60fff00f08126c036a01a101ab83d7c11e204cc823cc0b9c0912058b076a8219401660eff044283b2c02ea058707868164410aa041b053e80d5406ae03fb011e80ad4066203290037801e401060b4701f3823cc08f2094f038e82544084a03bf05a483bb405460b5501298091c052e0295014c82be414aa03fd058182ce4161207e7053c81f940fc60b0f058e82c3411d20b0b059a411e600de0ed507ed82284117206b107e780a8c038201f900e483bdc083a03ef00d5c48fc1e2d00b38765805d40b160ed502c383c340b22048901b580d9c06ca0b93042a829f404620245075b832a4076e0361035580f8c17da0deb05a1806d4039211008051c162c0b0e05910000812240772092109138448c03560eff0171802cc122e0913048a8241412060385076583c341daa088504328028c22de0b930914822840646042901df808241e420fff066f806d4056a103f053180db40726054507668282c04de09a30429833520147058b076a8161c1e1a0ecb049080b8c0b220855053e808f4048a00a300da8003400fe104500fe804d41e42047580e08072405730d67077b4028e0b160ed502c88248405c60855053e80ad40472086504428161c1e1a0ecb024480ee406ae02b903608252c077e0a63077681514075e101f076680dcc04de09a30051411c61d9a0245011c83b2c03fa020100d083d3407db034708cc40efe038201c9090740ae605ce048901dc80d540652058b076a81644124202e3042a829f405a602b5076583bfc0b0e02b90160c01bc00f201f505a340ae609120eff0450822ec11720355019480cc41daa02e3042a829f405a602b50122808fc046e0865044283c341d960fdb01df83c8407da08a1045a80ae41da9) (ReplayFast.packedGroup 2 0x55302c0406761206032d044b8224c091201b08025c0cb41a4606f300e08219402ea0903044b8224c09120dc90776809140a2a024b0163807f40a8e035900d081be40a3e004b00ce4019e09be032d044b8224411260489049080ee4027e035501af8019c02a206d506e1839d4167e022703e9827fc12520f77032882ee4237203808113c248405da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1c104328221c02ea036501b180dac12060891044980ee400960853042781ba4033a03cb04fb82464124a0c17047582fa4047e020d015683194136a02a3027e80b0c1dd2) (ReplayFast.packedGroup 0 0xd8c1194033b090705cb4012e065a0d2301b381bcc188e))))
def a13 : List (Nat × Nat) := [(25,0x4041f20f007003201820a904c822010c0710340150092028), (33,0xfc07803801b00d506403041680a904c822010c08003881a0092034), (37,0x8003f01f20f007003541900c105a02a414e0a2050826411008604282000fa071034012406a010), (51,0x2000f907803a41c00d506403041680a9053828813208804302140e206802a012406a011), (67,0x1f20d705c0280132088043021006c018), (68,0x7803801980c805a02c01400880428140068010), (81,0x2aa03c01c00d506603201680b0052028013208804282000e2068030814009a04901a0064014008), (89,0xafc14808803541900a404c824812008804302140d005002480c0040011), (144,0x7803801aa0c80548270132090044021810a08003e81c40d00610280124040011), (159,0x10007c83c01d20e006a83201820a90538288142099044021810a0710340150092011), (168,0x10007c83981840c105c02a414e0a2050025c12408a04302040e2061), (206,0x3b01d60c505e02c015e085), (213,0x148064024811608403401600a00490220090028011), (216,0x7a03b01d60d806a83481780b0057825010a054), (275,0x4001cc0e006103041700a90538288140097049022810c08103e81c40c0007), (348,0xec06e035419e08c0430210098045), (352,0x15f42fc17c07f03f01840a90538288138092043021010007103080d4042011), (384,0x14c06601b00b80590268124022009), (413,0x2e20f007003541980c80520270132090044021810a08003881a00c205c0280124040011), (479,0x1d80c304601f40c205d), (502,0x4d81ae0b604c825c0fe07b02f80dc06a026), (525,0x1fa0f907803981c80e006e83541980c806082901440a104c822010c08504001f00e20680308140092011), (542,0x3f41f60ed073034c1840a2), (568,0xb8838016c09904b821810808003f81ec0b805002480d404c020), (570,0x1d80d5067823010c08403e81840ba045), (582,0x10107c83c01c00d506403041680a905382901440a104c822010c08503881a0092035), (587,0x8083e41e00e006a83201820b4054829c144099044021810a071034012406a025), (592,0x1a20cd048821810804e), (593,0x1f20b80500264110086042015806c018), (595,0x1e00e0066024812008a04282000e20680300124040011), (600,0x10007c83c01cc0e406a83201820a90510278138099048022010c08504081c40d00610280124040011), (602,0x35417a0a404c822010a045), (606,0x10007f83e41ea0e907303901aa0c205f028813c09c04902280fc06f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92101dc827f409120eff0765805d4114208b3045c845bc10aa1003011d808f4048a02b501fd80d5406ae0047022f8143414c6045b04aa807041eca0ef68023c0ad4048a023b0490845bc10aa08b3045a80c9409be08850765805d4091203b900d8814dc075e10cf0766843f423260347029280dcc1e1a004708de83bdc1976043101e6833541e4103fb845c822cc13fa0ecb075d806d4159a013500fe8246c0c5201c100e480d3e083a0ef680d8c22cc116a032508b7822e41d96048902a3806cc0c6e063f065b807fc1942035501ab832ec07c201c9032283bdc074e10cf048d8107408620643022a83c84155a0f5e8051c24840772003308918019c227e04b704fe83b2c00020489091382e4c10aa1003011d8028c13fe11550494834d40106067706ee80fa4069e03568051c0b9c00ce0ecb01dc82484244e0b93042a8400c05a602b5026f8221400661123089f812dc13fa0001024483bfc0146007f0037801e401060c8b062a80d5c12360913048c8249c11e6038f05a380e9c1d9a10fd071580e4c072a03cd0786807d40d8203bf05048298c196e034902a38149408e610d08051c019c1d9603b904908489c17260855080180ad4048a023b01188138c09be088500198448c227e04b704fe8000409120eff00ba8028c0362038f048b8244c122a082b01f480f84159a03bf007680d5c14c600f901b080fec069f00c101d683b320363092101dc812241dfe09fd026f8138c1d960b93042a8400c046200a3036080ad4048a088500ba80edc14c60531012c80704037601c9015282a8c15ae03290221806c41e1a034f00ff83ba408f20c0901f48246c123204da81a7c06d4034204e701ab406c606520ecb0244806c4069e09d70273c24b4126206c1077f83d341ebe0a4501a1812fc21fa04e18475811c6124a104c81dbc10941262092b015a8091409be048901dc80d8408d60e81050d806c4076e02a301d7811c406e610fc8051c228411aa00a2825bc019c1d960033000081224124203b9025b80be405de02e1017583c341daa0e3504948144423860d3501f28150412c604d982b9843f4240e091701c7412de00ce03b904908489c06ce0b93042a80dac1d9601750891844fc00660001024481384200604d90118808f4048a0a4901c783adc195204df02718245c122a02ab025b8144402720f13045082864077e034b00fe806c4036601a10272c0bb41e1901398765805d400060eb3062883bdc0ffe04a906ba80fbc027104e181b382e4c10aa036b0765805d409120ed50494814441c7e0ef7044383acc1bf6000900068000c047e024505f683c4c1142092b0498811ac09560e3c826cc019c07720921091380d9c1726085501b280dac1d9601750891844fc0066000102448219420060231011e80a441d6e0ca901558136407160a9f06188245c1226090501388136c06e2122907b583d0204e304890618814440a820549071681a8c04e203e5013d80ea409bb00c507664136e1d960b93042a8400c04620175005180efc1dd904d9849080ee4070a04df027183b2c02ea036701b582e4c10aa10030118832a4048a023f044281224096e092902888135c1142092b0498811ac09520a1b077b828ec03fa013108274135e1e260ee50001825dc09930eb3077b412de1d96036705c982154200602b50122808c410ca088501b280dac02ea0489005180a0c0d82086501b280d8c06ce036b076581224069601b1078680d8408b60a63029880964038201bb07c880a9415ae01a10221807fc09920479047583024092b055504e0411e6125e093102a98124a06c30931049583b2c08d60a1b00fe832dc034202ed88c983d3203630931049583b2c027e01c90235814c413ae0f90809fc1b041d9601fd01008068403d20e9e8051c3b2c02ea0b93042a832a411420361045a822dc1ed60f13078683d04000603cb062880e6c002a04f907904019e00660001024480ee41242122708918224c1122089701968471c12060d23026f80e3c00ce0caf035c81d640ea20e7500ba804fc06aa035f06d8805440145013f81588224c06ce013f072b4019e124203b9048180e3c238e04df000080cb41a46089704488224c0066048909138448c00ce01b1017180d5406be09fd016481bec0de60151016a81c0413fe09290172c214c0196008108f640b56065a048901dc80d54124202d5033b827fa05ab032d06918248405c602c9037981bec038203b9044982244112e048901af8054406aa01b500288110405aa0055002d80204231e0cbb028a8092c074e0ddb02a3842ac15860477023980e4c072a0fff087540b56065a0d23049080b8c059206f3037d807040772089304488225c0912035f00a880d54120602d5016381044048a020d048c840ac14f901b1889180004077209210913800cc238e090301c78019c09be089704488224c06ce036301b28311c0dde06a70373842ec1cb20b3f00d880be405c202eb038181c0405af11d5049480f920363036501b38448c000203b904908489c006611c7048180e3c00ce04e3026f8225c1122089300d881c041252022d04298213c07ca06e9060380b0e173a049d0684408b600020367038081444112206a7044981bbc06ca06e701dc82484244e089701b1842ec1cb20b3f0623805d4065a0d23037980dac09120dc9011d808f4048a024d00d9806d403420d350116830ec0df1024d8122808f4049a0d508116c0d9c0e020511037380cb41a4606f3035381bbc188e036b049080ee41206038f08e38137c112e07f104488224c0912122701ac808b4036610290126c07f407e60bca8116c0d9c0e020511049480d9406d60489049080ee41a6a0ca501d7812740dda10ab06038473203630c4700ba80cb41a460367037980d9406d60891044981224124203b900e08012c1252051100d880914041a0a7d05f48214c109e03f301f281ba408ca0461049a8301a03630511049480cb41a4606f300e08225c0912092101dc80b1c03fa035900d9806841a6a06f901d78147408de10ab04aa8347c0361) (ReplayFast.packedGroup 2 0x1035011d8091401f200c1006583b3417720e33078680ede13ae0f4c8023c3b2c02ea092101dc8011c076e0a7d081a8213c10aa0cbb01f083d0412320a5c81dbc24bc12560885049080ee413fa0ecb00ba81224047602b501db8298c038201c9077b82304083a091b01f480f8401da0853007c8030401960ecd00d8c0e9c06ad004782718137c110a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8d508b78318c00de0079064580d5c168e03a708b9807d2008f00a3049080ee4006611230033844fc096e09fd0765805d4244e0001002380e3c122603e901f0803b410a6) (ReplayFast.packedGroup 0 0x9cf026f086840fee05ce02d3015a80ee41dfe09210450822d41166))))
def a14 : List (Nat × Nat) := [(35,0x3f01f20f007483801900c1054826411008604001f40e206802a0124050020), (51,0x3e41e00e00640304152099044021810a0710340150092028), (81,0x1f20f007483801900c1054826412008804302000fa0710340150092028), (156,0x5202200fd07803b01c00d5064024011808604202000e20680248080022007), (159,0x1600700360186096043021010007f02e0140092020), (216,0xd805f82e016e0a70500264110018), (278,0x10007c83c01c00c806082a4142099044021810a08003e01c40d004901a80c0050010), (294,0x2e20fd07a03801b00d5064025010a08003401840b00500268124040007), (312,0xbc04001fa0f907403541820bc05c02c014e099043021010007d0340184092035), (353,0x4001fa0f907303901b60d506102f014407c), (362,0x4001f20f007303801aa0c806082d01520a7051028013208804302140fa071034012406a010), (363,0x2000ff07e83981840c105c02c01520a705102781380920450218080007), (370,0x7e83e41e00bc05c02c014008003881a00c204d02080f006a019), (374,0x1fe0f907a03601820b804302100f0056), (423,0x7603701940c4046021810804c), (432,0x2f816007f83f01f20f407003601aa0c306082e010c08404001f40d8054028012406a020), (475,0x5801c00d6043021010007f0308140092020), (509,0x17108003f01cc0d806103041520a705102801320910440218108080038818406a021), (568,0x2000da06082ec1700af050027012408a), (572,0x3fc1bc0dc06d830c0f605a), (586,0x8003fc1ec0cf05f02ec0fc07b), (603,0x3e41e00e006403041520a104c822010c0710340150092028), (612,0x3c019809004302101000710340080022008), (619,0xfd07802f01600a4049024011608604202000e20680248080022004), (620,0x3fc1fa0f907b83d01cc0c105f82f01700b605802b815208804302100f8028), (621,0x3f01f20f007603981c80e006a83201820b00510270124090046021810808003e81d00e206802a0124078020), (622,0x16c08604201e4072035), (624,0x2000da06082e015e0a004f027012408a), (626,0x1f20f406c030417008604201f80f0056), (627,0x3f81ee0f0077037818608e04001fc0e206c03080f806e030)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x113f076a821941d9602eb044283d6c02ea0fdb018e80e6c1a7e035f00da8030c066201fd061980814040e024706548473c1cc5039b845c822d4219e00d90239846ea063b02e7077f8228411aa0ecd07908087c227e0ed5043280bac110a0fdb00e0806ec038e0ef705a38036406be0331009981f9c1c6e0df30172c0a94044b02a906bf404ce074a0af5057f81ac411ba08e5047384274163a0b0103f182bdc14f20b53059382044166100d9845a8433c08e6047706384004605ce0b9302c383c3407720489077f841a41eb6021306b983b5410ca0ecb0175822140422020f07ed80ad405a60011003f801bc00f20355019482d1c03ea071d035f80efc22b90011815a8091404620b93042a8161c1e1a03b90244841a41eb6021306b983b5410ca0ecb0175822140422020f00ba83f6c1d6e0ca9000881c74077e02a10151807f4048e029500998440a002302e707ad805d404620b93042a832a405a602b502c383c340772048906b983b5410ca02eb044283f6c124208a101d68237411aa06b107b583c4c07ba0f41000183bec199203cd0628820141d9a001105a383f3c16a602a504cd82bdc0a2a0f4d0580815140a4a109d07f18035e1c6e07e68069c0d9c1726085501b180dac1eb6021301088083c1d960175089f8241412160913048b841a40912092101dc8221410ca02e50618815040a86050d0288825ac09e2022b00ac8255409ea087305f6806d4001a00d301d4843f4072a03cb07868442c13ca04ef0790810541dee01c108274034e0d5606a901dc8150c12d60865042a83b2c124203e50065819c401b20679070183b3421fa065501cd8185c063a0c5106408198c040a00d700698089403fa0d4500e3839ca01b3085507868442c1fc2115b030b83b3401b20c8080acc25ac110a0ecb00ba824b4077e02a1015980a9c03fa020100998068418a20da307a6805641dee05230790843f4063204c7027bc13fc18e104f582a1825ac12aa08a104398239c11ca08b9027a80ea4219a039501e5813bc1d460f0c827ac22e4116a087302a1825ac10ca0885049080f941fc20f0d0701813d41d9a10cd027780e6c0aa20a5b063e413c60a22050d05c983d6c1d9604890118808f4056a0eb706548298c054a01c100e480efc1dee095506ba80fbc09e206ab01f182fb4168601b50006804ee1eb2013a8278c21cc1eb60b93065483adc1fb608a107d1822d40d620f6b07898110c1e820003027b83fb409d7039b01e583c3205cb113f04328221406ce0b93042a80d9406c6036b07ad80844041e0ecb00ba824141216048901dc8161c0b1603d9078680b9404560dc704ce808741fc20f2107a0822d40632037101b6813ac119608cf05f6806d4001a0c510102807f403fe01c900f4807741bd60f4d0297811fa09d70ecd0786844fc10ca0b9307658245c1142094f038e82544084a03bf063c812dc11d20c590584829e40fc60b11059b82cec14aa0293015180acc054e01fd009983142096f090b04898306411d502e58786822141726085507ad83b2c02ea090b048b812240462023d012283adc1952041901d681aac07c60bed05a1806d4001a0da3062883bdc1aee07ff017240eb6172603ad045041066056a0245076581224077e013f053180d2c143103ad87ad805d410aa0231065483adc05a602b5011e83c34110a0fdb045a822e40d620f6b078983f841e820003077d80db41b460c51040283b341dee07ff00088393c05460ad100e4807cc083a02e581f7804ea00670001024480ee412421227001981c441eb606c503bb81e54065a11c704818137c071e006701af80b940b2201508172c0004065a048901dc80d541a46078d03ca8448c0e9e092100b881e6c0b1609ff0494827f405c9017183ca80cb41a46078d00b88240c03820271045e80b24182e08550843837ea04e3079500b881bc410aa007f06fd842cc13950067800083d6c065a0d2303c6824840772090301c78471c09be07f103bb81b0c0e3e0775036281c44244e036b01b380d8c06ca06f1088a839d4167e11a102c880be405c202eb03ce80b5c0f350033849080ee400ce0ecb025b800cc05f202eb0023c27fc1da9003381dc80004091204b7077f8019c1d9601750891844fc0066092109138011c1daa09ff04948144410a603e9071f83bdc1b92023b0051845bc17260429048e82454117e0bf301c780f242452128e8051c24a407d209ff04fe8020c159a0ddd01ab80304019a0ecd01d68151a008f092101dc800cc22460067089f812dc13fa0001024483bfc1d96017509138011c07160a49054f830c4122e091301f480f8401da0853081a808ec05220271077680efc1142116f004182b3401f203570060848b2008f03b9000081224096e0eff003383b2c02ea1123089f800cc12421227005180c7c0472004708cb827fc22aa09290288834d422de06a1033b80fa4114203570076824ac1262064d01d6811ac1d9a04a90060802d4085206870190c2454071d031f80ba8248414fa1035042782154197603e107a08244c12320a888023c011c01460885049080ee4006611230033844fc096e09fd0000812241dfe0ecb00ba8489c056a031f01c78245c1226091501f480f8418aa0429019180c840102116f02188314c06ae08a10790824ac126203bf0531811ac09360c0701fdc281c1e81031f815a80914047a04df044283b2c02ea0489049080ee4070a03fb03608139c083201b5002c80204026e0cbb01f08246c12320bfd063180efc063e0dd3087f8080a0833092f049580ad4124203b904fe812241dfe0ecb01aa80d5c0652041905318116c03820ad7077b823040862041d08508246c207e039301f441066126206c1049580ad40472092102358286c08320cb702148151c123203af01f480f841d9a10fd0076803c4141e0a0901e5802d404de0f0c8273c24c40d82092b0442827f409120eff042a801fc01060c8b062a80d5c1236091904928249c11e603a701df823ac1d9a10fd0531832dc1c56039301ca80f3408d605470786824cc09cd) (ReplayFast.packedGroup 2 0xf0d010e83d04172604890109835cc1daa0865076580bac0422020f048b815141432015901948091c082a0a5501e4c2c2416760bfa818bc08741e8203c9018b83f82082b0c59047480ef4096d020787868087c09120eff06b983b54114208e70472822e4040e0d57028680f7612aa0ea302774081e1dfe08a10358822ec1d9a0f21010f82e4c10aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x21306b983b5410ca0ecb0175822140422020f00ba820ac12160917010382544077e0c7900ac8096414c602b30154807f41afe01b506ad40566084a0951038e8253c0d82) (ReplayFast.packedGroup 0 0x159877f844fc1eb6))))
def a15 : List (Nat × Nat) := [(8,0xb884041f20f007603801aa0c806082f01540a90538288140099048023011008604201c40d2035), (25,0xf907803801900c1054826411008603881a00a8028), (35,0xf906082e01600a004302100f8040), (51,0x1f20f006403041520a104c822010c0710340184090028), (81,0x5002000fd07c83d01b00c105c02c0140099044021810808003080d4060011), (105,0x1f20f007003541900c105a02a414e0a5051028413208c044021810808003e81c40d2054), (107,0x1bbc0fe07d03a81c40de035), (108,0x7b83b819e0cd05b025c11604e), (153,0x1bb8b4e0c2051022c0b4042), (157,0xa4044019009002c01400920440100044010007), (172,0xfe07c83c01d00e607203801b00d506403041700b605a029c14a0a20500278132090046022010c08403881bc0d406902a013806e020), (184,0x1e00e006a83201600a9050026411008504001f40e206802a0120050019), (274,0xbe82d00e803c01b80d4048014), (312,0x1e00e006402a4132094048022010a08003881a00b80540268120050019), (370,0x7e02d010007d03d01d00d803c01b80d4048014), (395,0x19e0c105502a413e08604201fc0e206f), (398,0x3f01ee0d806a83081700b605a0288140099044021810807f03881bc0cc064030817409c024), (399,0x2e010007803041700a9050024411008604202000fa0710340184092028), (400,0x2e01600a90530234110028), (461,0x7b83c01dc0e0067832016c097048022c0a004e), (470,0x17107f03f01d80d5064030817c0aa054829c144092048023010c08404001f40e20660320184078020), (484,0x3a119841d40e607201a80cc064), (494,0x7f03f01e40ee07603981c80da06503081740aa05101fc0fa06a), (509,0x6702b812e08f045021810804f), (522,0xcc057f07f03f01e40ea06082c815e0a5051027813809204501fc0fa022), (524,0xb883e41d80e006a830c142099046021810808003f81f40d80540280124078020), (603,0x1fc0fc07903a81b40be059029413c09c04902280fe07d), (627,0x17c08003f01f20f007303541860c105c02c014e0a004c822010c08404001f40e206102a00d4042011), (629,0x1dc0c105802bc15408e04302100fc02e), (635,0x6f033c19a0c605782380de04e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe2300ba81fc41402091904ad825142246085508e9804bc0956033b06e481ea41b8201b300a8c000c22d1012f842a800cc02ea032d044b81fc41122089302b58118408c6048502458250408a208eb04368206402420dfb07598091406760389000183a1403fe0d4500e182fc403ce0f928090c1d440f5207ad08d281e8a020707f104488224c0eea071f036181e340de211150069c39d42341006781968348c1206112300ba804840dfe06eb0379806cc04960ca1012280a3c14fa0ffb04278454200230891044980d9c06d60795036a8370c0f4a10bd0623400160002092101dc81224000a0ecb00088164405d602f9017780b841daa0d73069a83c3413fe092902888470c09be0521026c80f920023000507ad83b2c02ea001100d48448c227e0fdb0000812240772092109138010c00ce0ed502c5827fc12520511071f8199c0d360853077b80d541ae6045d0274832941bc20c5508524019e000203b904908489c002200050891844fc1eb60043003381a7413fd00678008800141d9601bf0891844fc10ca0255044280ee40002048904908489c1eb6004308ba83bfc02ea01a9063780acc055209db0033841a407160a490489820ac1afe0c3307668016c01e20e3301ab80f9c068a0dda8033c0ab4037e0255044280ee40002048908ba824842246125108b0846441076084f0933845da00870ecb024480ee406d6036705c98003c1daa058b0494838fc20d9000f842a805d40352112d083a81a9420d20d728002c00440002048901dc82484244e089304488225c065a11c704818137c071e00050007816440086035501af8199c02a2004b84ff81f4a0087000f00028471c09c604df027480004065a0d23000880ee41242122701b580d9c06c6036500338012c0086051104948164411220893049080ee402ea02f90170812c407ca10dd03814012e0b2207d30380805d40961000f815880014238e04e9000080cb41a46089704488224c0022048901dc82484244e000f01aa8199c13fe079b07be81b7c0f5602e300d7839d40206105d01648395a001f000508e38137c09d2000101968348c0022036b01b380d8c06ca006700078010e0f4a0c4700b68040c2389000f8891800040772092109138471c09d2090301c78019c001e036701b58001409c604df01968348c0022017500218429c045a06ea8021c05d40352036b01b3800cc0a22092901b280d8c112e0f73020d84704196a0a2102a68347a0067109103804003e0b1600328002c24840772090301c78471c09be000101968225c11220893000881224244e000502c880bac0daa0dc3073a82cfc001e022701af4003e188e118708af40016124203b9048180e3c238e04df027480004065a001102448489c2246000f01aa81a040096004300d78001405aa115f003f844aa00970001019680ee406aa068104428224411260921089181d3c0f2a1175012a806fc18de120908c780acc00b60a5e8002c240c09120043024b80012001f092101dc8240c071e11c7026f813a40002032d044b822441126001102448489c2246036301b28019c001e06a502c581a240d02069d0494814441a6a0d3d01f28193c075e034901c08147408de039106038347c172e0c1e8007c0d9406ce036b04818224c091200430007800cc00950067803381e5200670903024481234008500118000812240772092109138448c0066106901c582924153e11c7048b8244c12160905089f83b2c1eb601750109835cc1daa088501758219401a60eff000880f841862054102a180fa410a6050d04b5803b407520ecd087e80f2c077a039301ca83c3404de0cd502958004c077e0a15050680a8418aa04730159804fa00270f0d076a8228412aa08e7045c821cc07b9001181dc8122420d20f5b0109835cc1daa0ecb01758034c227e0865044280844041e01750482820ac12160913048b824840b0e0f0d00088004c077e0159009783d040457084f06ec404be1daa088507ad83b2c02ea012f021480c8c04120393079080f9c10a60dc68097c3b2c1daa02eb0442805d40912085501158371c043e0f2104f680c3c1dee0a0d00f480b0414c602b301568080c025e0d0e8160c24c412560a19023580ca405270933025740566122e0ecb01dc812241ae60ed501df82544129e094b0786844fc10ca02eb0442805d4120a0913049080914056a02d301518298c0526029502a28286414aa0329059d82cdc162207e3053c82c2402b20f41087e80874177a0523015fc149c054b0f6d016540566122e0ecb076a80efc084a0951038e8253c129606c1078680ee41dfe113f049080db41d9a0c790137810540a56030b019c82914142a007f009f4004e1e1a03b9024483bfc1d960d73076a80bac110a0f5b00ba82484114208e7045a8239411aa08b908b780c9410aa001301158371c133a021d010f83c841e8209ed01b883bdc153601c1025780f740a1a05450013c25f408d5001381738248407720489077f8228422de08d5078683b2c1ae60ed50175805d4227e02b501698004c058201588009c08fc046a085500ba8248406da037907a080874177a009500098009c003e0f130790810c41dee029b8083833fa02b302b50122808ec124203b9024483bfc1142116f042a81ac4117608b9046e823941e1a113f06b983b5410ca0ecb0175822141fb60ecd08de80f9c01ce123101b880e5c072a020702a2809bc19aa0159018e80a8c052f02bf01004081e10ca050d012c82554054a0873014d813ba02b302d3042a80bac110a0fe3016580a5c05320293014a8079c17020e67040282de200230587078680ee40912106907ad8084c1ae60ed5076580bac01a60eff044280844041e0175089f8241412160913048b82484172608550008808ac1b8e099d010e8087c1e420f4101b880db41d9a031700ac8020c00fe006f003c80f9c06aa035701de80e4c06520207036082834141208eb025f80d22040f0f21078683b541fb608a10473822e4117606b101cd8393c1aae050d04aa8156409dd015987668122402b1) (ReplayFast.packedGroup 3 0x5b61e1e01b30000805b4122e091506bb8483c07de0f170450405b607720921091382e4c1eb6038f05d98259c1e8204ed07b580566128e08a08008c0ac406ca036301b380dac000a03b904908489c00021123044982244112e032d08e38240c1a46106901c78259c09da095904ad8255c0022010300ba8019c00660e2300ac81bfc0dd60e57037981bbc0d4e06e70381806cc1a5a0887085d83bd40fce0e59037c82cfc090a024d05e583194226e01fd010c8085c22a2028f06f88260a02b311c70002841a4124203b9048180e3c12ce04ed04ac8000406d6036701b280cb41a46001101b18040c00ce089104ab8224c0066))
def a16 : List (Nat × Nat) := [(2,0x3e41e00e0064030415209904402180e2028), (7,0xf907803801b00d506082e015208003e81c40c205502480d4040011), (8,0xf007003201820a9050826411008604282000e2028), (9,0x1fc0fc07903b81d80e607203081740aa051024810c084), (19,0x7b83d01e60dc06c0354188054), (25,0x3f01e00cc048021810007c03881a0092020), (33,0x7c83c01c00d506082a41440a104c82181080800388154092035), (37,0xf907003041700b005001f00c0040), (51,0xf807803801aa0c805802a4138099048022010c08504001f40e20680308124050020), (105,0x15f81e0092048022811008003881a00c204d02401080500220100044014004), (129,0x3c01980c804f027012008804282000e20680308120050020), (144,0xfe07c03801ac0cc05a02000d006102c0140098020), (151,0x3f81f00f407903c01d80e006e03541980c806202f01680a404f0270132090044021810a08003e01c40d006102a0124040011), (168,0x1c00c8060828413208003401840b80580280124022007), (172,0x1ca0a2049022810c084), (182,0x2c014808803e01e00e9070037019a0c806082dc1520a204c82481200880430210100068030814009804901800a0040004), (259,0x2f80fc07c83d41dc0ec07303901aa0ca06102a814408003f81f40d8035), (277,0xb803c010007f03881b00a002f), (329,0x3f01c00df06e833013805c), (331,0x2c00e004001fc0f606f03081700a0020), (333,0x2980f006601f40c20500268124018005), (338,0x5f81fc0d6043021010007f03b01b80c203e), (351,0x17e07f03e41ee0d605b821810808003f81b80c203e), (352,0x3f01e80e006f83601aa0cc06182640b8054)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x929042a83d6c1d960f0f00d98248405c611e101dc812a418a6012f0759837ec001a0211069f8416405aa0339078683bd41e99012f87ad8483c1aea08a101f7804bc1e260009083c404be00060103882f8354201730007003383b541252085507ad83b2c000a0f0f00d982484002202e308f08448c227e03b9091380004045a0c3f000683acc1dc2105f0829804d41dee04ab01f7809341aee00a184b380e3a00cf0855000383d6c1d9600050787806cc124200110171847842246113f01dc8400c0496125d0118808f4048a029107fd8033c1d9a0c3f00b64001e0022000501dc82484244e000108918224c112207f1044b80cb4238e09030691841a4158e038f04b3813b4128a095904ad8255c140204cf06518246400ce000703a781dd40e3e06c303ca81e340f360799037884824110e08550027842c41bf6010300678099c036e024504708237c19ae027100ff807140ad6105906128155a000f02b10033800040fe2000508e3841a4124203b9048180e3c12ce04ed05008202c1232095b06518133c10e2032d06918225c1126001109138448c05c60007002e804bc0dfe06eb072b81bcc0dde06fb037381c041a5a07e700c5831cc0522028506e48319410a6084f01f3838940dd21151038182ecc06e603cd00628085c017200a106674062e02e20485037c8099404be0f45060d81c0a02e3035501af8020407ce0e2501d3805360e060139813081bb2025f032d002e80b8c112e0891044982154009e06d506e181e941cea0dfb059f8342c20f9005d802e8122c06a9004f842a8020c00fe03e7071280d541a7e0bcf04798122c074e0ddb081d8013c222e075703e481f34110e00c5080e4001e05620921000880b8c00ce000103f880014238e106901dc8240c071e09670276828041016091904ad8328c099e095704ac82514158e032d06918225c1122089309138448c00660007037f81bac1cae06f3037781bec0dce01b30443834b40fce012f00fe80914041a028f06e483194029a0c730427821dc10fe115106f883fea025f06fb037f8071417961059024281c0c1dea06f88003c2244112604a7042a800cc05c6080b048c8133c065a08910449804e41d660f7306fd80e240462023d012280a44067601b300168001c03fe01c5040f839d40ad610590231832ac025e0e8104a0831cc11be11d8809cc0cb40f520dc100d98000c2202105f0659804d4095607a300c58401a00cf000103f880014238e1069049080ee41206038f04b3813b41402091904ad8328c099e032d06918225c1122089300088489c2246006703a781dd40e3e06c303ca81e340f3206f10432848240382024b042a803c421620eed0340805c200cf0885000081fc4000a11c70834824840772090301c78259c09da0a01048c8256c194604cf01968348c112e0891044980044244e112301718019c01e206ff037581bcc0df601b301258070422a603e7071281c0c227601fb010180d7c03ba10ac8078c215401e203e7009c801fc00b6005d03ac849740fa1013981aa834fc179e048b01d3823cc1bb6103b002781d5c0f9200c5092e403c610aa008306fc803c40eb207d102458497200cf032d06918224411260067036a8370c0f4a10bd037d40046000a03b904908489c0002112301b580d9c0022113f076583d6c23c20f0f05c9805d40366085500df83b540272038b052482a7c122e090b041582414044e06a9035580f8c04aa0dc90114831941dee08450423812a41aea03ef0128825ac12da037701b880a841d9a0f41013283c7418e60b43013ec09f419510251838783b541252036705c9821541eb60ecb0787806cc02ea11e1089f80dac07721223078684114234a021d079083d341e820251024280c6417da002d0006826fa044f0ed501b382e4c10aa0f5b076583c3c0366017508f0844fc06ca036301b580b54116a08b9036080af404220dc90114831941dee0ef30422812a408860d7501f78094412d2096d01b880dfc1e820f2b010e8089a04a30ed5049480d9c1726085507ad83b2c1e1e01b300ba84784227e036b01dc8488c1e1a11a507f0808741e9a03d901ed83d04090a09c302b480dcc06da050f012883b3423ce00c50130807fc1ada052d05d38131c001a0347068140b561daa092905c9821541eb60ecb0787806cc02ea11e107ed822840e3a06bf01568221c1bf60eb3082a8201c0462024501488000c1d5201ff00fe8351418e60e55040f8070c038a0b4b07328418416ae085d078682bec16f202610597820b4228902ad877b812a4241d01398008806fc1daa092907ad83b2c000a0f0f00d980d9c07720921091382e4c23c2036b0000808b40d5206ab01f1804e41dee0eb3082a80aa600060b42809cc0ee412420001000280dac06ce001100df83b541252022d01f181aac0d5208cd0465847841d0e122705c9821541eb60ecb0787806cc02ea1123089f812a412ee024d04b18259412ce108501c780314122a02a105ef809f4051201388150c233c11960f4d0242811f204ab03e3035581aa410aa0ecb07ad805d40462023d009cc32a402720b428126c0f8c0d5608cf046483a1c158e04ed05d78476c12b604628116c47841d0e0f5b076583c3c0366122705c9808b411420eb3082a8000c1e25022d891382e4c10aa0f5b076583c3c0366017508f083bdc095209770107824541216090501c28483c09da08a104b082594116a08b9015e83bcc08860211063280e1c043a0dab0113c3b7c1e1a042b0109c3ba403fd0211842a83b2c1eb601750118808f41952013907894083e244e038f07728259c1d6901bf81b380ee412421227000882e4c10aa0f5b0765800141e1e01b300ba847842246113f01b58000424ba024b08018033c018a0231011e8091405220ecd063983c6402da08c900d482fdc078a0f4d074c83c3202db0ecb07ad83c3c036601fd00e48328407720921091382e4c02da038b052482a7c122e036d01df83d04035f0f6b0450406a6119608cd01da405b61dee0f5b01dc82484244e0b930654805b41d95) (ReplayFast.packedGroup 2 0x9170415804bc1dfe0c3f012a81214001a0dc907a683b8420be0ef704fa8062e07de0d768097c3b5410aa0f5b076583c3c036609210171847841fb603b9009783bdc110e1055040383acc1bf6000301188091405220211075b800b41a8a01fd00ff831cc1142081f00e181c741cca085d05bc820b41e8211b901b6805b61e1a02610766404be1daa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11a505ee83c341e420e2502188246c1e660fa28033c2154000e0f5b0765800141e1e01b304908004405c611e10891844fc0772122700008019c1daa00b901c582924153e) (ReplayFast.packedGroup 0 0xb981a1823041e9a))))
def a17 : List (Nat × Nat) := [(3,0x7803801900c1054826411008604282000e2028), (8,0x7803801900c1054828413208804302000e2028), (39,0x3e01e00d506603081820bc05c02d01600a7051028013809904a024811408804302000e20680308140042011), (46,0x6a82e014009904a02200b2021), (51,0x1e00e00640304152099048022010c08003880a0040011), (80,0x74839c1700b00548290110028), (92,0x5801f00e006683041700b7058028814009904b824812208604202000f206803081600a8050026010006a020), (120,0x3e01e00e006a83081820bc05c02d01600a7051028013809904a024811408804302000fa0710340140042011), (129,0x1e00c804802000e206802c01400920440100044010007), (156,0x16c09003f81e40ee010), (166,0x1fc0b604801e40ee010), (182,0x1fc0b604302100f2077), (184,0x6c03041780b8058029c14009904a024011007903b8184042010), (197,0x5801e00e006a83341900a504802000c2058028013008a020), (212,0x1ec0be05c02dc126036), (215,0x110061028812409004302100a004901800bc040011), (263,0x7c03c01d80e906402f01700b0054829012408804302100d0028), (264,0x2e20fd07803b01c00d5064024812008c045821810808003881a0040011), (265,0x16007f83801be08003081600a0020), (318,0xbc82400a00490180080022005), (336,0x7b035418c0990498218108056), (340,0x57e04502181080490088028012004), (342,0x7e83b01aa0c3046021810804c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7cf03cb80004065a0d23081881e9c0fe2112303ad800540fae0215017f813b412b2095b04ab8280419460919037e802f4019a0067003f8020c1a7e0bcf01f381f1c009b004d06ed4019e0fb206fd03cb81f3c0fae01b308808071417960bab0033403360db206d7038b81e141d620e7503cb8342c0f9e07d700d982cfc1d56032d0691840c40f4e0903049080ee40382024b0018845241a7e0e2501f3810ec0fb500bd83cb81f3c0fae01b301b580544237e01c100e281f64175604610033c1f6c090a11a503e3400560db206d7038b81e141d620e75059f81f3c0f2e0eab01968348c206207a704818248407720d3702448005406aa0db10033800c4038201c503ec8162c13fe09290288819cc1949006783e781e5c206202c9037e400c6036a007f0880807f4117a020b077c4005609120d3704b381b640dae071703c283ac41cea0b3f03e781e5c1d56032d0691840c40f4e036b01b3846fc0dfa0015029f806cc0a7a110100e0807140fb20cb50233810f414410015836c81b5c0e2e07850758839d40f2e0367037e8342c06ca036b0244834dc12ce0b3f03e783aac065a0d23081881e9c124203b9000a81f640b1609290288834d4194a04ab024e8054403d601b500d080f941a7a07c70428836cc075e1193007e81db4237a07da800ac1b640dae071703c283ac41cea079701b381bf41a160eab01968348c0f9e1031022082cfc0f4e0d3701b5846fc06ca036302448259c1206092101dc82a9410ca01c100a884464036a01a100948305c07e60d3d03e382464121e0d7d01a381db421260cf10888800c4002a07db00cf8464c21b60b730531400c60912058b02888005e13760d34800ac1db419e207a703e780704154a06fd04038138c12ce06d9036b81c5c0f0a0eb1073a82cfc000e0d2f001880054002e07b3005e8214400cd00bd8257824cc089209370232810b40a1a09cc8033c259c0e2e09210230811a40a72044900f580f92000f08650102802f4054e0006801cc219404720245015a8001e007202008002c0014000e0067076580bbc1e1d006787f780004124203b90449822440fe211c70481841a4071e096702768256412b6095705008133c1232108d03e8844a405e602db084740046181607d48003c00140772092109138000400220007076583d6c23c20f0f0171806cc00ce00cd08b782e4c019e0ed5049480524119208cb035480f8c1dfe0c3f081b8121400b2005b071283d341e1a0b9f014880a2419be0135065983c8416860209008383bda02930007006783b54125203b904908489c019a0b930008845bc1eb60ecb000283c3c036602e308f08448c227e0001045083a1c07160a9f048b810a4064602ad01048314c09520f21082c83c3404360fff00f08337c0292024101488057418e606190113c06fc1a7d00cf849080044019a116f000383d6c1d9600050787806cc05c611e10891844fc07721227000082214228200cf0489824a40716038f07438259c114204ed04648233c187e095904ad8405c039204628067c0014000e11e10891844fc1eb60ecb0787806cc124200110171822140496115308a080ee4244e00cd05c9800041c4a113101f083c340abe055b02ae8033c1dee0429054f806ac1d0e0a9d0107c2324032708cf02314033e1e1e024b05c9845bc1d9601b30460808241e420fff066f80efc052208a1054682324221900cd80338001c1eb60ecb000283c3c03660921000880b8c23c21123089f80004077208550041801fc1a7e00cd00148033c1daa0929071283c34037e0c7301488372418ca0cdf077b808741e4208c104f683d02019f085507ad83b2c1e1e01b308f08497414fa00c5011e8091405220ecd009b804d418e6034300df83d341e1a098900c9838941e420c91048d8246408e900cd800080ee400220067000383b2c00fe0d3f061f8020c10aa0f5b000283c3c036611e10891844fc12421227006683b5412520e2501f383c34037e0c730148837241dee11f100d58033a037f025f0113406ae122a020f054f4033e095209770494834fc187e0f5b076583c3c036602e308f080ab41aea08a101f783b94105600cf07a080f041d9a10cf013082f3c18e603310144806aa019f021d078e831941e26023d051940336000203b900088019c000e0ecb003f834fc0106085507ad800141e1e01b3049080b8c23c21123089f822140496125d053e80314052202b5076680d0c1e9a0e9907868389419a2091b048982464196e038b01c78070403920967077b813b412b60d748033c001c1eb60ecb000283c3c03660921000880b8c23c21123089f80ee4244e0001003382e4c019a0eff061f81214019e0f4d08d283c34037e0ed5049481614231a0e2505dc827f401da08530766803e403ff028705ef406fe1d960f0f08d283c34110a024b05468454c051e0e2505ee8246417fa0a8b079040336000e03b904908489c00ce0b930008845bc1eb60ecb000283c3c036602e308f08448c227e0001045083a1c07160a9f048b8244c08520209062983c84208a0f0d07128214c019a125d076a802e6095210588033c001c1eb60ecb000283c3c03660921000880b8c23c21123089f80004077208550033802e41dfe0c3f02428033c0c4e0f4d092e846941daa0f0d04948389201730067042a8001c1eb60ecb000283c3c03660921000880b8c23c21123089f80ee4244e0001005c83b54125201bf077b84154100e0dfb0118808f4048a029100fe807fc18e601c5000183c4c11420931049683a1c07160a9f048b808a41e1a0cfb082c408a61e1e0ecb077a8098c03d20f4d024283d7a0007000307fb406fe1daa0929042a83c3c1d9601bf031e837ec0c5e0e250148834fc1e1a0c73077a8089e04c201c387a680d0c1d9901bf876a825dc118204a9049483b2c055a08a1045c83bcc083a04310790841141e1a0e2505d58189c08b2012f822f80d5201730855078783b2c2246113f01dc82484244e00010442845042006024b092e809140522115307fd8033c19420ecd069f802e41ded) (ReplayFast.packedGroup 2 0x785038b81f3c124201b300d0832940f8e049d08c9807ac1eee03e4805ec1b640dae071703c283ac41cea079701b381bf41a16036501b582cfc0f9e0eab01968348c206207a704818248407720aa5016c807041ef2111903ed8305c033e0067848c80f92002b000507558471c124203b9048180e3c12ce06d9036b81c5c0f0a12270758839d4167e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6d7036c81e5c124203b901b580d9c06c60365037e802f40fb2092902888033401ea03e50161807aa01eb00f507bb83ce41c4600cf848e8305a019b07d90288824a40b22) (ReplayFast.packedGroup 0 0x2f61d56032d069181e9c0e2e07850758839d41206))))
def a18 : List (Nat × Nat) := [(1,0xa4044019006802c01400920300100044018007), (2,0x1e00e0064030415209904402180e2028), (3,0x8883f01c00b604001fc0fa06c03081700a003701a8098040016), (8,0x10007003681820bc058027013209204501f80c0040), (10,0x1e00e006403041520990440218100028), (11,0x2000fd07c83d01b00d706a831017009904b82500f0054), (24,0xe006a8320148099044021410006803081700a004900c8044010007), (28,0xb883f01c00b604001fc0fa06c03081700a003701a8098040016), (38,0x6b02fc14e09704902180ae007), (51,0x4001820be05c02c011a040), (92,0x1fe0fd076035419a0c105e02e01600a004e024811407c), (94,0x8003e41e00e607203801b00d506403041520a7051028413208804302040e0068), (103,0x3b41aa0a404c822010a045), (151,0xf506c035418a0b80500264110018), (201,0x3d01b80d50620250126054), (213,0x3e01e00ec06402f01700b0054824811a08804302100d0028), (223,0x26412e08604201fc0f2077), (225,0x13209704302100ac036), (255,0x14107c02000f2068030815c070037), (263,0x1e80dc06a8310126054), (275,0x3541700a004c822010c08403f81e40ee018), (276,0xf807003541a40c604c821810808003f81dc0d005f02c013406a020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x481001681d0404de0835010e8025e01be00968045c175411360175042a80dac06ce0231075b822640fe60ca9063b839d41d02112306578219405a6023702cf80d9406c60489044f817440b6201b300da806841a7a03310132809c4050e01bb00e38072403e60d75022f80a24051e0b23039381e040e820b0d072e8087402ba0b2900458316410f608190165803a404dd015d83a080874046a085500ae8274a051f0c2901ec835620513086506bf8094c048e021708ca40a1e056a0245042a822140fe60201015182764019a01d900f3807a405320b4907de809bc050b052304d6409c60662089b042a80dac06ce0231075b822640fe60c77073a83a04195e08650169808dc06ca036302448227c0782027100dd807241aea045f012a830a41646072703c082c3418b60b29057b83164160208e9013dc2c1416360b2705928294204ab0865012a835fa04e302b5012282154110a07f3010080a8c13b200cd00ec8079c05320b4907de8310407fe026f83c083e4a04cb05a102f38169c0c0e05a5044d822640fe60c77073a83a041dae09dd03068182c195e0865016980ad4048a023b011b821540b5e05dd02d4822140bd6060f0447817dc0b3605fd02df816e40b7a107f05db846f41afe05c5028a8094c048e06010132816d4042e119502f680804054600f504ec8033403ce01e9015d80b14104605d907e3817cc0c0605c10433821ac10d2086d02e38174c0b9605df02ca4085e042e021d010c83efa04cb089b044c81fcc18ee0e7507408219405a602b5012282154110a0255010080a8c01ea09d900f38208c019a0b4907e383ef4236a0780812ac07cc232a029d010e8087c073e03d9007383f740a8d00158158805d406ca036301b38227c111e0899044d822b4115208b101ba80dbc06fa0015072b81bbc0d4e06e70374830dc2176084f072c829f41682023f012a8098e192e0107061c833fa04ab02b101b580d9c0dd60865037681ba4109e0175053e808ec18fa0899044781a9c113606ef01b280d8c113e06e7085d83964168208270122808d41cae048903f9824840772025100a48161c181611e5040d807c4189e01fd07748071c1692021500ed8077c0dea0b55063882be409f60b03004d820b418390215887681be203e3048900d9806d403420d3d013081be20293017501b381ba4109e0a7d0122808d40dda06a7037580dac110a070308128087401c20cc5004d80254106a00c506278351403fa104500f38071c004b0e6900124031605a60245011b8219406ca036b00da834f406620d7f08ca8080400720b7500f380764017b0e6b07254005606fa036f01ba822b402ea036501b180d9c06d6088502448223c0fe60899044d8248407720855053e808c4046a023f012280ad41d6e0ca905a0841fc1cea0caf04328005403820eb304da807f4001a013100cc806cc1a7a0d0f01988094401ea0255087740056113608990447805d406ce036b042a829f404620ca9075b82d041cea0caf043280d9406ea107f014880914046e0235045481674070a037d01b7822c4115a04e3026f80d8c110a0489044f81fcc124203b902dc83b7404a2014902c3802f414d20c4f06a2808541dd20015029b8092c018a0b87013d8397c04ca01f108024005606ca089b044c8223c02ea036701b58215414fa0231065483adc16820e75012280ee4124207f3044f8137c09c608ad045880dd406de037d01c2841fc1dba03630128802f403fa01c705a48313c1dd20587045481224002a01db00ef83ef418e204f3063a82f441c71001581b2805d410aa0a7d012280dac03fa01c705a48221414d203670118832a4046a03630244800541016002b08448003410320d3d013082c8c0e4e0b0d07e1402f610ca017501b380dac10aa0a7d0118832a4056a0245011a80d9406c6048900d9806d403420d3d0198802f404aa01bb00e3800541692080b0016809841646072703c083a5c161a0fc48130c464c04bf045705d6409560b0e0855075b8221404020a63015183ba42326086f039381e040e820e5f00f8c3d4c23ca0ca7000c807c2002b0587075b806ec038e01c9000a82c8c0e4e078103a082c3423ca0ca7072882ca410320c58805ec161c10aa0231075b808ec046a088508de803d407ca01bb00e3802f40af6057d0405811ec02ba002c80a4c223c1136089900ba80d9c06d60855053e808c419520edd075b82d041cea0365083f841d40bc6036302fc81224113e07f3074080854036601488128c162c1af605110126c25dc045b04a902b840856111e089b044c805d410aa0a7d0118832a41dba0eb705a0839d4048a0235044f81fcc189e0d4500fe8411403ba01e700e3802f41692080b07de800b42112015d0105c2064040b0be30475405260c16023b042a80dac237a0ed702ea82edc02ea03670118832a41d6e02d3011a8167c0b52036501b182214091205f702cd81744036a01a102d3834f4066205a1007a806ec038e01c900f9802f40bde091d0405800ac005a013102e380574029201c582988299a02bb085503c081d04198a0e9680a4c18040be2060704ee818340b5a05b502de817740c1e05fd06aa82554029203d90073848c40a8e092301378335405960ff9010f8339c0e79014982f3817140b9a05a502f5816fc0b8603e502998181408fa0ab9007ec11340bbd00f5843280ad4048a0201001c80a8c03b201e7014c8392c1cd600cd840282dd2017b0855075b806ec038e01c9000a81c9c0f02074100708329c00a30cc50728400561aaa095504ba8247c1212097304758107c17c604428002c0ee4124212270000800140f9e0797038b83aac0db211c7048180e3c12ce0015002881f5c20860215089480bfc05ba02f7027681f640fb6095904ab824a42115005184b383aac065a071703e78248407720d3702448138c017a035501af80144019a07d904ff824a40a220a11017a83ddc23260dda8066c16440db206d7038b81e141d620e75059f81f3c124202d907bc81f6c07c20cbb06468249c23a900bd82c8812240179) (ReplayFast.packedGroup 2 0xc590580823a410320b050593829e40fc60b25006fc2c6c1e0e081301fe4022e11360175042a80dac06ce0a7d011883adc113207f30654831dc1cea0e81083a8178c048a023d011a820ac12160915048b80d9406c605f902448022c189e0d4500fe835dc208a01dd00f3807a4038e03ef05a4804f4026a0fbd0006810041a7a0a05022a80c44062a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8b00e08201c1d660ea904da807f405460b790006804c4103e01d9014c820941a7a014f0198821ac1d220e64809ec0774189d00e9859181c9c0f020b0d062d82ca415ee) (ReplayFast.packedGroup 0 0x8b811f820ac06ca0363044281224113e0e8107b4803a4067e))))
def a19 : List (Nat × Nat) := [(2,0xf007003201820a904c822010c028), (10,0x6a01f20f007483801aa0c806082f01680a90538288142099044021c10007d03881a00c2049), (18,0x11c05a02700e803c01c008003c014006), (40,0x4b815c07f0388168084030017809804401c008803c014004), (69,0x15fc2f81710b004401fc0fc07c83c01c00d506683201820b8058029814a0a2050826412008804382000fa07103401840a004901e00c0050020008802800c004), (75,0x12e05701fc0dc03b01800bc05400e), (94,0x12c05a02b00e803c01c00c005c014006), (98,0x5c41fc0fc07003601aa0c105b02d014209904b022010007f03e81b80d806102c81580a004901d00dc06a0260120030014006), (102,0xb882700b803c0100074028011), (111,0x6db33015fc1b40a204f0270074022), (116,0x15fc1ac0c20510278138056), (122,0x5c41f80e005b027012c08003f81f40d806102e01580a003701a809804001800a0044014006), (126,0xe9835c1aa0d3), (158,0x16007001fc0fa06102c015c0a0020), (164,0xfe07e03c01c00d806a830416c0b40570284132096047022010007d03881a00c20490130090020006), (174,0x2e20d605702400fe07102d01580a00260100070022004), (226,0x1f20f507483601ae0d5063025812a056), (248,0x1fe0f906a83181820b804c82581200880308164092010), (258,0x6c035c1aa0cf06302e813c09c04b0248114056), (261,0x6c035c1aa0cf063027813809604902280ac03b), (266,0xff06d83601aa0c604b02400ac010), (267,0xae03f81c80e206f032002800c004), (278,0x8003f41f40f4076035419a0bc), (294,0x4001fa0fa07a035419a0bc), (296,0x3f41f20e906a83341820bc0548278138087), (298,0x2fc13407f03e41e80d806082e01680b005782a814c0a104001fc0fa07803881840ba05901b80d4048014), (303,0xff07a83601ae0d5063025812a056), (304,0x7f83e41b00d706a83181820b804b02540f0056), (305,0xb5457f0a603c019809c04802100fa0610280124020005), (311,0x6b01680ac03a00f007000c004), (317,0x18dc1b40d606101680ac042), (322,0xf906f03601ae0cf05b825810e056), (324,0x5f82680fe05a02b810007f03e81c40c205d02c80dc06a02400a002800c004), (327,0x7c83d01b00d706082e016e0a605082640f0036)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36702448227c1132089b0891806cc036a01a106b9834f40662002100f8809841bbe085505f781d5c04b20a7d00c3c2194029f023706bf40086091201b5069e80cc40342017501b280d9c06d60885044781fcc1132089b06cc8052410aa0a7d0118808dc05a60eb70654831dc20fe0e75065780a2401e90015817380d9406c6036701b582214000a089f044782264113603b904908489c00021123026f8138c002a074f03ba81c7c0d860b2b037882194160e10df042a82c0c14fa0af901188091400420c4f06a2807f4038e0b47002b81e740b0e0ee900318076c03be078f05aa82d4c16920af7073a82c0416820b0504018332c165a002d041882c34062a008f058782c6c1a86082d0049c2ec40e71006383ce8161c06ca036302448227c1132089b01dc82484244e118903c98147c08fe044b02248255418120f6e802bc1c7c0eea0489044f8411403ce01dd03c782d4c2312079301ff82bdc17c60b01058d83afc1609002181b3800540de210df042a829f4056a0245011b808c42246074f043281b0c0e3e077502718137c06d60885000081224000a07f301dc82484244e0061000e8161c011e038f04158008404020a6300cc81e4c00ae119307148092c04e60c0c8010c24840772038f048582454122e112303a780d9406c60367000081224000a089f044c8226c244e018700e0807240f1a0d7500318068c034a002101ac80cf40ec6014f02868349412aa0c7904398024a029f058702338151c12fa0bd1063c821cc135e00938773813bc23ba0e8e8010c161c06ce06f101b280d8c0912089f044c8226c0696045f08c98151c17a20c0103c7830f400420a048031c24840772038f04158448c0e9e08650244822641136118903c98147c00ae0d3d068180cc408be04c108c98302404960d7f06154015e10ca01b700318015c03b211928047c0b9c04760231043280d9c0de20775044f82cac0d86071f01b280d8c06d6088f044c8226c1242036f079781ce418fa00190605823a418b20e7505a08322410060ccb03fb820b4011b0d4305a3800ae038e0b74800ec00140fe6036b01b381dd40e3e06c303788437c10aa0a7d01188018405a60245011b8448c0e9e086501b2822140002048901dc82484244e079d004580e3c122e09150485820ac029e107300d280664040209b500e481e341aea001d01ac80cf40ec6008f04018332c005607f706bf814540119008f80e38227c0fe60899044d831dc1cc20e750726834b4050e07e6800ec071c0376079d0169808dc0eea089f059582c1c16060af901b381bc410aa074f043281b0c0e3e036501b1822140912088f03f9822641136092101988117c011a0ccb063b839d41a5a0c5905a481f9c10320b55014383944003a107f063081ce2011b02e701b28071c168e019900d181e7406ce06f1042a81dd4113e0b2b038f80d8c1132089b049080ee401260739000c80234105a008f08008350c1ff207630475809b407760cf28049c1e740e9e0255004980c4c0ec601b981e080e82029f092101dc80e3c1056090b048a8245c0f3a036703788215421be036b0442800140002112308c481e4c029e09d903c780ffc1b050061876c8018418a1014f83a78219406ce048900e0807240f1a0d7500dc838a4036e0063002b8053c03b302590052406e60e9e0865024480cc408be014f0125809cc0149014f83ce81d3c10ca014f012a835fc0e72021d08ca4053e051e07628045c1e7405a60245011b808d4046206f1042a8448c0e9e0865036181c7c0eea088f03f980dbc06fa0f2f039c8087420020cc504e9803840032009b0419820d400560e13072981fdc03360d7f012584654037202010066807641ce1001581588138c06ca036301b380dac110a0001024480014113e088f044c8226c0772092109138448c0b620175000a80e3c122e09150485820ac011606eb072b81bbc0d4e06e70432842ec1cb20b4100a7807cc0e0605870131829f4047a024506278351403fa0ee900e08071c1c8e0d7705a4831a4026a000b03fa8099416f201db00ef81bd416aa0c01057c831d417a20b030513830741a32082d03744098e10a6084f04fb81ba203e702b1044d8395c1216017508228087c0dea023d01228313c03fa0f6900f4807040df20e4706bb80cfc07fe0c690240804d408aa000b07144053e0562036703758219411360e5700ba80d94110a0489044c82484077201b300da806840df2033f07148053c0b0e051f08c9834d404b20457023f8130418160853053e83bb4056a01c100f98391a029f02b1044c8223c06ce06a7044d81bbc06ca0363044f81b9c21760e5905a0830dc1cae0175049081c0c043e023f013180ad4048a023f01b381c0c066201a100d982264111e06a7044d81bbc06ca0363044f81b9c21760e5905a0830dc0dd6086500ba80dac110a03b90128809c4020e01c104da830e41d2202a300ec8079c03c2014f014c80a54242d027181588091406ce0703037c80cfc0dde089b072b8227c0dce0d2d03f381bac06d6048901388080403d201e1037a80ffc090204550148c114c1ae90271819880d9c091201c90143835d408be0270810fc29f418ca0cdf04278087c0dea121f037440a1e10ca02370169835fc1c6e11948138c0d94051e0f448045c05d406ce036b00028223c1132089b042a829f40462023f0122832a401160edd0687807041c760eb28045c448c000a089b00ba8215406d60367053e808c41d6e089903f9832a418ee0e75065782194056a0245011e82484077205b100008489c002a038f048582454122e04e301b280d8c110a089f01288022c0b0e01f306278351403fa0ee900e08071c03920d7705a480fbc026a000d01328077403b601df07de8300418ea0bd105138160c1812041302278124a04cb0489044f803a4067e051f0681407ce06ca036301b381224113e01b300da8068401d2119307148298c08b6045f0098c07041ae9008b88918226c02ea085501b580d9c14fa0231075b822640fe60ca9063b839d4195e0865015a809140115) (ReplayFast.packedGroup 2 0x24501b5836641ed2017501b583664208a036501b180d9c091207f3044c8226c0476024506278351403fa01e900e08071c039201a3037581ba40dda0149037c81bd410ca084f063e8162c0a220571014f8355417c603e504dc806961246055680d1c08f40462088f044c8226c10aa0ca900ae83b7409020d7501f781154026a000d07144066602ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xca9075b831dc20fe0edd073a835d4195e03ef0432830c4026a0d7f0006806ee06620d3c80dbc227c0fe60899044d829fc0df200e90368841c20367017501b38431414fa) (ReplayFast.packedGroup 0 0x7660912))))
def a20 : List (Nat × Nat) := [(10,0xf907803a41c00c806082f01520a104c822010007d03881a00c2028), (14,0x1fc0f907803801900c1054828413208804001f40e20680308164090028), (16,0x1fc0fc07c83c01c00d506082d81680ae0510284132096047022010e08003e81c40d006102c812404c024), (21,0x17104e01f40c203c010007402800c), (43,0x5a707c83c01c00d506402e01520a204f026411008704001fc0e2068030817c0b40580280120050020), (48,0x88026412008802c814009004201800a00440200088038014006), (49,0x7c83981c80de06a83201820a9050826411008703f0158090028), (69,0x2e20fe07803801b00c8054829c138099048022010e08003e81c40c20590280120050020), (70,0x1980afa17106d828813807d03080f0074022010007802800c), (71,0x17108003fc1900c105e02a414e0a2050826410e08003e81b00c205002400d406000f), (73,0x7f83201600aa053023809002e), (152,0xf007603801b80cd064031012008c03e81840ba050), (167,0xb882d00e803c01b80d4048014), (195,0xb882d00fa07401b80d4048014), (204,0x7c83c01d00e006a83181820b805b02c015c0a2050826412c08e044021c10007d03881a00c205902480a004c024), (209,0x5c41e00ec07003781b80d806a832018c0b8057026412c090046022010e07f03881a00b405802b01400980490130080038011), (210,0x3f81f60f2075036817e07a), (217,0x3f81f20f007603801aa0c806303041780b805b02d01600ae050826412c08e046022010e08003e81c40d006102c012404c024), (219,0x11007f83e41bc0d8063028813c09c04b024010e0560280124060020), (220,0x6082dc1600af055029811c02e), (221,0x6c035418209904b0220030015), (236,0x14809a04402000f907803b01d00e006e03541900c105c02d81680a204e026412c092048023011408804201f40d005802801300920300120080022006), (249,0x7803801b00d506402e01600a6052826412008804382000fe07d03881a00c20580248080020005), (271,0x5c01e00b0055029812008704001fc0fa07103401840a0010), (305,0x10007f83041780b804801c4062010), (323,0x1c0c2e20fe05a02000fe07d03881840ba05901b80d4048014), (328,0xf007603801aa0d3066832018809504802300a004c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f3003dc126c1ae9007980da807f4058e01c100e38072421ea0d750005831a402690071837681bac018606e90862822140e06021d00708026c2046083306bf8333404d20fe3005a80a7400a601fc802ac06d402ea0a7d0122808f40462007f0006832a403fa0eb3009a83b740392105a800cc0ac402ea0009000081224000a089f044c8226c0772092109138448c003206eb072b81bbc0dce0865002a8161c04c60a3f071282ee414fa03cf01e581bb4046e023b03748030418fa0071003d802041b360331019482d2421ea0c0905aa8209c10360af9005582c0c013e0c1c802ac006402ea0005049080ee40e060055053e8431406de0d2904858087a00ab02b1000c81c0c0772000104908489c000a04890004801bc0dde089b072b8227c0dce0d2d03f38448c0dd6086500ba808dc047a024501698443c00f2005500ee8080c038201c700e481bcc18a610f50413802c4071e0917048a835d418d20135002c81fdc14e606ed00db835fc07ce0e370613402c606ea036f01be81bb4218a1024802ac08f4046e03b9000082484244e00050244801bc224606eb0432805d4110a089f044c8226c0df2033f0523843dc01020053002c8016c00d60075002a80ca407ce03e1009a804dc21ea07f900858041c021a0403041381bcc157e00ab0123802c41492038f02998245c122a0291023e402c6047206e7035381bbc06ea036f01be81bb4218a06e90915802d4013e0b790417809a41ccd0079815880b4c048a0237011981c0c0912006f03778226c1cae089f0373834b40fce06eb0432805d411320c4f00fe841141ed201e900e08071c0dea06f9037980cfc148e10f701ff811ec0a4a0c5301988148c21ea06ed04138002c1afe00c3071b80a7400ca00ab005880b3a00df089f044c8226c036a01a1052381be2003302e700ba80024110a0001024480014113e088f044c8226c0772092109138448c10aa10030118808dc047a023f012280ad405a6001905348052400fe006f003c8020c1b360a73069f8291c07ce09ff071280cc4065208a7045680cd4168e038f048b824541216082b00d9807c40ec20e85039981b8c0ee610ef0432835fc026a013706658353c1ad20d8b01298091c023a0d7500e480a8c0406086f012ac220410b60e6680f8c2154200602d30122808dc02ea01dd010180704039201f101358039c036e02cb00fcc087407e901f781ce81cda03e3107f03b2848fc03bf010d06ba406de10ca0d7f007380a74133501b3807481c9c0da207cd073a82d4c221e0b41057b8353c247e0b0103d180434160a0d7505938126c14f2015d858d83eba0293000100028002410aa10030118808dc056a02d3000c8091404760175044781fcc1132089b01dc82484244e1123065483adc03fa0c7700e0839d41dba0caf06298219402920e8102c3828fc1c4a0bb90076803e40182107e80a4c448c000a089b00ba8215420060231075b822640fe60ca9063b839d4195e086500008223c048a0009011b80ad405a6001900fe807041dba0c5300e38313c047a0489044f80ee41242122707b4807a4011a038f06bb80fbc026a000d069f8291c066a00e88046c448c000a089b042a808c41d6e089903f9831dc1cea0caf044783b74048a0d45011d800040912092101dc822b41162036f01be834fc06be015d0016c2b3408f604810299811541aee038a800cc215402ea088502448227c111e0899044d80ee4124212270891806d403420d9b0539834fc148e03310194822b4066a00e9039381e040eae06d103b580e3c1cea0865041582d041a160d7f0401832a404a60ced0037801e403ee01f901f3827fc1c4a02a303e68393c01ce0219000ac09a40595000984428001406d60367000a81e5421d206fb00048200c21be085504e2829ea002b02e701b280d8c06ce036b044280014113e088f044c8226c0772092109138000422460015048d8212412260919049280f7c125203d3063f834a4145e038f047584314115a08b101ba80df40292074f03ba81c7c0d860b2b037881ce418b210df0801839d404620b4106448200c199607f70016820b40032008c80a4c0d8c06ca0899044d823ac103604e3026f80d9c218a036b02448227c07720175053e808c4047a024500d98313c03fa01c100e380724029204c500db8077403b601df00f881bac0dda06f505e9826f418ea0bd1043a8289c0a1a0dcc80f8c05d409c6036501b180d9c06d60489044f8223c0fe60899044d83adc19520f29063b841fc1aea0e7501f7832bc1692013505e983ef4001a09bd069e831d417a20455022f8068e10ea0a2702844052606ce10c500ba829f4048a036b00fe80724038e01c1062780d94091207f306cc83da403d201a303758052403b30827087a406ce06ce10c500ba829f4048a023101b280d8c06d60489044782264113601a100d9807c4036e04c50261824ec126609b502218107c1e0101b38244806d41a7a033100d080d9c218a0175053e808d406ca036301b58227c111e07f3044c8226c1b3200210841820cc003a06e903768015e01c20e1a800ec08c402ea10c50442832a418ee107f073a832bc01d200f506aa82f8c189a01c104aa8110c1b260f00800ac0b9c06ca036301b380dac110a0005044f8223c1132089b01dc82484244e000108918005407160a49054f828c4144a09170485820ac120a08ad0454822c406fa037b0862806cc0e9e06f1079781ce421be10030118808d4048a001d06278351403fa01c705a38015c0f3a008f82c38023c23ca0ca6800ec0d9c0772092109138001411360899044f80054146210c5000082a7c144a038b048b8242c105609050524822b4115208b101be80dec036606f10801808c421be06c3038f81dd42246074f01b5822140fe6001d00308161c011d01b381b38431406ca036301b581224113e088f03f9822641136112300ba8066414fa0231011b808f4048a0c4f00fe80704039201b302c383ba4036e01db00ec81bd40de60c0104aa8092e17a2020182868152203b3036501b380dac03b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbb101118026e0a0a0971003cc126c083900198158805d400120885000081224000a089f044782264113603b904908489c22460019048d82124122609190493834a4071e10c5045680dd406fa0a7d069f80d7c046a0237011c808f4048a01b50198829a400aa0e570373834b40fce007102c3801e401020059003a832ec026a10f506048041c021a) (ReplayFast.packedGroup 1 0xfc2d9402520107008681e8c198607b10055832c4003e0e2508cd81f32015707b103d1822641136074101d080e74180e))))
def a21 : List (Nat × Nat) := [(4,0x1f20f007003201820a9050826411008003e81c40d0028), (10,0x17e07f02000fe06e033817807c037), (12,0x7c83c01c00c806082a413209004402000fa0710340184092028), (14,0xb883f01f20f007603981c80e006d83601aa0c8063030816c0b4057028813c09c04b024812008c045021010007f03e81c40c2056024809804001800a0044014006), (15,0x5c429c11007803b01cc0d606a83041780b805802a814c0a004e024411c08c044021c10807103081640ac05002480c00480140088030010005), (22,0x2c014007c83c01c00de06c035c1aa0cd06403181820bc05c02c01520a004b025412008804001840b005602801300780350140080032011), (42,0x3c01d80e006a8320124090046022810808003e81c40d006102480c0032011), (43,0x12e05701fc0e203701800bc054026), (55,0xd806a82e01440a004c82401100870308164092010), (56,0x381858026c13409703f81e00e005b02d015c09904802000fa07103081600a003c0130064028010), (60,0x76036c1aa0cd065031011804c), (61,0x7803b01c00db06a83341900c404802300a004c), (70,0xb883e41e00e006f03201820bc054829c140099048022010007f03881840b005602801300780280100070022004), (71,0x5c425c11007f83e41900c105e02e01600ae054829c1440a104c824010e08003e81b00c205002400dc06a0300178098040011), (77,0xfe07803bc1d80e606d835419c0cd06202300dc04c), (174,0x6b106d03580b4056), (209,0x1fe0f607a03cc1a40b204f027012408a), (219,0x5f82680fe05f82d010007f03e81840ba05701b80d4048014), (236,0x27012008701a8094038010), (239,0xf007603801b80cd0640240118050026012408a005), (251,0x7702d01600aa053023806802e), (252,0xb405802a814c08e03f81c40de034), (256,0x8003e41ec0f307403601aa0b8), (293,0x8003fc1f20f307503a01c80d806a83081700a2), (298,0x1ec0e4066032016808402b011007803800a)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x10a104db8420c0f5a073b03b28111c043a0bbd088784004198a00b5004a839bc04d2015700934002e000203b9000482484000a00190006800a41a7e01b5089e805d4110a07f30005829f418ca0839041d8214c109e09ff071281ad40e9200b1010c8330c0e7601c100fe8083405660cff01518041c020a11588005c0b9c0002048901dc8002412420005000c800340052035f0194834fc036a113d00ba8448c0476024500fe8071c168e000b02c3828fc1c4a0bb900768214c10c200f9006580096018e074a8005c06d402ea024500fe8071c03820d450627808d412420029044c8489c1136089f067e80654004a038f05fa82454105603230455802c4109e000b07b48076c0f7100b1839e841140e91000b80ba806d4048a0c4f00fe80704032a0d45011e808ec110a089f0534802c40ec20b150399843bc0e9207b9043283584001601e303f3804d41b4e07f90813402c6208a01e9005881d4c0a46053303b38020e237a03e08012c1fcc124208a901be842840d8e07ad039d8411403ce021d05de8213c198a0025004a400a6114e08ad0334400360032017500048000409120005044f82264113603b904908489c224608550801808ec048a001f00068161c147e0e2505dc8315401da06270430803e4189e01fd052380704005201db003f8330c0ea200c103b2401fe0ea600c103b3400a60ed600c103ab40036000a0009000c821542006001f0122808f402ea000102448227c0fe60899044d80ee41242122708918003400fe008300148366c14e60d3f052380f9c026e03310194822b4066a038f04158043420aa01c108778080c03ba06d10074841ba021b02d3011f808dc02ea00e7008b8043405a60245011b80774040601a1066181d44036e076480d0c0b4c046e075300db81d9a01cf076b03ab81f3401560865010d8039c1ffe0b9506bf80526053a02cc8006c001400120019042a8400c003e0245011e805d40002048901dc82484244e11230627807f403820149052480654067e09ab0318800340c4e0633009b80f840c5609e280cac0914047e0b95005583da4021b10ef00868362a029302e7042a8400c048a017500fe80724038e01c106a28313c13b608850534808fc047a0235011981224124203b90456822c406ea036f01be80dec1a7e035f0841800340c4e0633019880ca4026a013701f380f84168e0629031280194018606350297811ac12fa052b022482c6c161e00e1087781d241b1601298401835e4021b0cc303dc40386113e104500f3803840fd6011d066182c5c021a073a808ec1cf41642010d86628042e164e0ce48070c223c0fe60899044d83b7419860723039e833141cc900c3823d82e5401610065862783da4032a076103b98030c00c900b1823d802ae0f460cc303d84007e04820231042a805d400020489044f8223c1132089b01dc82484244e01b500d08366c1a7e0a47036880cc4065208a7045680cd401d20a4901c7839d409be0917048a8242c10560b4106858200c003d) (ReplayFast.packedGroup 3 0x1e908878078403ba00a501c78245408520209033e811ec0f6100a5844781fcc1132089b045880dd406fa047b0915841fc0eae026f004fc027c01750095800080ee400120921000280064001a0029069f8002c00b2017500da808f4026a0867009b80b4c048a0239011b808d411321227044d8227c19fa008101f0814e40a660e2508c0801d400d6005b00298122406be03290198844f4110a088f089180254071e1177048b824541056042901918082407de08ab0182802d4022e07b903a981cf403ba08650052803ac043a014904fc402d6016a00c300f48030603ca07b8805ac0b4c048a0237044c8226c040601c9023581074127e04cd0475811ec077600e6804ac1fcc124208a9045880dd406fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd3f00058020407c2053902998389413fe1181003a801ac00b6005900298122406be03290198806d4227a017504428448c0472023d012280ad4026a0137005280254106e08390427838640e7608c108508082407de08ab063f80c140e7a0917008b802d2014b000101dc82484000a002901af80ca41a7e01b5089e8489c224601c100838080c21de) (ReplayFast.packedGroup 0 0xa7))))
def a22 : List (Nat × Nat) := [(5,0xf907803801900c105e02a413208804001f40e20680308124050020), (6,0xf907803801900c105e02a413208804001f40e20680308124050011), (15,0x17107c83c01820bc0548280132091044021c0e206102c8124050011), (18,0x16c0b402080e4068019), (20,0x1700b0054828012e091044021c050010), (41,0x2e20f907803a41c00d506403041780b805802a414009904b024411008704001f40e20680308124050010), (50,0x16008c03f81c00b605a01f40c205802b81400920470100064028008), (63,0x19c0b605a0138082039), (65,0x14008003041780b8058028010007f01b80d4060020), (79,0x13605b00f807603801b80d404c016), (85,0xd60580280122088043815809c04c), (88,0xfe078038019c0ae04001c40d006102c014005c020), (96,0x1fc0df06701f80c205f), (97,0x3f81ec0de06c03181600a004b0244110087030817c0ac04c), (112,0x359169c25c0f007002c015c0a2050024411008704001fc0e2068030817c0b40580280130084030013008003800a), (133,0x344169c1840a202100e804401e), (142,0x1ac8b4e12e067030815c0a203f81c409c042018009804401e), (148,0x3f819a0b0057028012208804381f80e205001f00c005e0260100044010005), (164,0x2fc0fe04001fc0fa07503701780ba03e), (202,0xb883f81c00d6058028012208804381f40c205f0280130092020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2393 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2393 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2393 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2393 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2393 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2393 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val) < 2393 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 7, outRef (448+i.val) < 2393 ∧ newAt (outRef (448+i.val)) = (448+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 455) : outRef (i) < 2393 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_4 : i < 256
  · by_cases hp0_2 : i < 128
    · by_cases hp0_1 : i < 64
      · have h := routePg0 ⟨i-0,by omega⟩
        rw [show 0+(i-0)=i by omega] at h
        exact h
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
    · by_cases hp2_3 : i < 192
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
  · by_cases hp4_6 : i < 384
    · by_cases hp4_5 : i < 320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
    · by_cases hp6_7 : i < 448
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
      · have h := routePg7 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 455 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 455 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 455 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 455 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 455 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 455 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 455 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 455 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 455 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 455 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 455 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 455 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 455 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 455 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 455 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 455 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 455 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 455 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 455 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 455 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 455 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 455 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 455 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 455 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 455 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 455 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 455 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 455 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 455 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 455 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 455 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 455 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 455 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 455 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 455 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 455 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 455 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 25, newAt (2368+i.val) < 455 → wantedMask (newAt (2368+i.val)) = get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2393) : newAt (i) < 455 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_19 : i < 1216
  · by_cases hp0_9 : i < 576
    · by_cases hp0_4 : i < 256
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
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases hp9_14 : i < 896
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · by_cases hp12_13 : i < 832
            · have h := newPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases hp14_16 : i < 1024
        · by_cases hp14_15 : i < 960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases hp16_17 : i < 1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases hp19_28 : i < 1792
    · by_cases hp19_23 : i < 1472
      · by_cases hp19_21 : i < 1344
        · by_cases hp19_20 : i < 1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases hp21_22 : i < 1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases hp23_25 : i < 1600
        · by_cases hp23_24 : i < 1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases hp25_26 : i < 1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · by_cases hp26_27 : i < 1728
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := newPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
    · by_cases hp28_33 : i < 2112
      · by_cases hp28_30 : i < 1920
        · by_cases hp28_29 : i < 1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases hp30_31 : i < 1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases hp31_32 : i < 2048
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
      · by_cases hp33_35 : i < 2240
        · by_cases hp33_34 : i < 2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
        · by_cases hp35_36 : i < 2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases hp36_37 : i < 2368
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f h i hi
  by_cases he : i < 6162
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-6162 < 455 := by omega
    have rr := routeEq (i-6162) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 6162+(i-6162) by omega]
    change Replay.Sat f (wantedMask (i-6162))
    rw [ne]
    exact good _
