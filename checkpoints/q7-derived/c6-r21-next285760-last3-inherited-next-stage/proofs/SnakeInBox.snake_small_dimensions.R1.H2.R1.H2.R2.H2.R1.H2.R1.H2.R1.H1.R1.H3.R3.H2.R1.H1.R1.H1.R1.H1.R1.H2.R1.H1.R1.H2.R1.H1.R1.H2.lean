import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1a6c6931a48aa32a6ca9a194c652194467e2a186802a26a092a901fd07f8200201820108542090b4088b221c8862208881251493e250015924e07d702f40bc02e00b702d80b502d0191064c1980df81ab0ae440812fc4b903a00e912ec4b612d44ad05101430b482c8023008904dc133 else (if page < 2 then 0xa99954439e490c23f8ed4254496f3afd546a996a3ea8308132054e20205c82122d53084be87dc4bf92fba992a3da82c44939b044b11dc46113dc4dd3ae44dc13bd10744184ee3ac44db3ac2a3ca82823608e4e1508f424b4070e4b3920eaa3a94eb53abcea30598e9b3a681653a64d95 else 0x6a2d9106436a20040817f65c017765a996764480de03700da03640d8035d9050359903aa66a8ea9d2a67a902a0e324cc9549d8cb632a8ca258a8d89363d1dc47e0c48558d1da47b954d2b156292d00b3f405cac42c20b063fa4fe82afd4442c14fe74010ac1551cb27400cb023f8d41e)) else (if page < 4 then 0x64c1dc664b08d464ad92a742879673ec7931d5da921d587556a347736f1c74d69b9a6d1e1878571e07536a01a7f1dc5bb76ed9a6aa845c7a652c49a12505166618521144d978ab5aab7a9a6a42a8403c60fb03d71081914ab303596c22ab6a9a2a41a83c26b635826e09cc2790a2427e else (if page < 5 then 0x6758f2942d905d42d1ac9417205a42bdac642a5ac142aeaedab6aabbaa52a46a850d3b3534d463500db1369cda87251e6d7210bfe7c75bf16fb9dc47709bd42f00b826ac4b802ef8bba2dfdaad2eb8b7b6a69db72eb1a992df5aa62ed5e636a95dab798098f664c98cabaea1221808d7 else 0x7f758546191fe061ba154acb2abea9c2a175b196b789b966eacaeadcaaf6a6f58355fd57ddeb95921ec2818deb87afdeb65621592ac99d5b52594c052554ad52f149452e94b8ac8aaf5abbaadbaaf2a95a9baa47a8552984ac929d4ab52a6816e04f82e124972ad22548f9241ac76053))) else (if page < 9 then (if page < 7 then 0x959e611984255f9198a4729f4a4a297ca522f88bec2facbe596aa5ed26cc9b2911c9b526c2443910a441971486c21bc8eb96e48e8239e5af8f625a995ac5ff18087d61f507d31f2e484949654194fc543150a53d150243790da3c50c0c3090c22427909986a7f9184c61c98518561861 else (if page < 8 then 0x98967c2979d50b545d51197f659c4f6d4084f713e69e392ef4dcd3724dc27934ad118746c518b9cbe46c3ddcf793de8f80433249b43550ca435249992564944338f033c0a44e913644c3594d6635b0d6a3708dbb36ea56a36f8dbd9868db9958a561991a565959260e983655e995e568 else 0x6cfe8a26cf689fa27a4706961a2d68b9a3168eda366b8596066999a4915a455915282d63b58ee63c1942651e3ee65163eca0d1944a0b97e361f988199e987f61f267999f971d5c6d7195d85766997276a9db27c3585d650595a624597262a9cb964d989e72a98867a5989a6299cb67c1)) else (if page < 11 then (if page < 10 then 0xa492630a421e3678dde43968dda57621d9b7629d9497325d3972e849a12290a973dd22a3ea8f67391ce8739dd0f7439d0b744e578744a577a20a57b95ea8b47442575a1f687c95fa8d095da87fa1fa579a2c68b0a1ee8d17131c537136555a1ae86a6e21b986e29b9094c25326bf1b41 else 0x829a0ca832e773a3660d5a36e073810e06581a206b9cd606e9cea88f9cde88c9ce688e7f41fb57eedfb87fe5ffb9a1668d9a1a6899a2df72998a8d3a3569267cedf3e9945f38a2e1f41a2edf3da43e8b7a2d9ec87b3262f7b4a635a225ecf98c9ec998b288698c690ba215ed198d2888) else (if page < 12 then 0x8dc237e8dee37fa04e382a05a960a0529618e16819a58e9a69fe22f58bc22ed8bbe7e789767f29fd223c88d223388b623188be7da9f629839f7a9819f2a7cc9f3a92ca6ca1a89eb27afa44a1ab86be7aea4461b59ed69159eca9139dfa13f84d2136858616485a27859e261669e2e788 else 0x2b24ac02af889c1eb06c91b206c61b146bc1ae86b71ad06ad19e467619b0662195c63c13923768d7e9cea72e23e87069b0a6969a08129fd37d56945a4c292176a9d27a379c676ed1b05a1ea86063e2811a01561f54ce7a19d8672299de60c97a887418d84ac0a6ab508dd23738dca371)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x22808506000e10146bafaeb6ba9ae8628a879a0e97e05e1475a5c396da19e48d5d8ce5e454f54ed115e3d363323834a0b8c987ff174c0010de21557c95a715d5d0be42f50bc42e10a24275068419106140f903a40dd03640a900c36dcbd62becade2b70ada2b60ad72b58ad42b40acd else (if page < 15 then 0x64dd936807217d8216039808db2651496d1303545059f911044356854c5c6ec4b0c6ea3f506ac3f491c91b451c782656e54b504265b74418398041439652cf1058e50446041539351194414e6103280c93918c1a109c0a00278409027015e053814a05180cb02f80ba027c09d025008f else 0x94d67ff94ba70694ae7029e2a52d9e0a6fd9d7a52c9d6a6fc9d567589d527529bee6f997da658995a544991e64596e24d6999a6529926526914a448911a43d90ee43890b642b90a24248f1a3c18e2e453912e43f90ce3a24d8e1784d85c06701608e807e07a445d116667599c3bea02d)) else (if page < 17 then 0x5f65f980c782494a84290374cc6a1a2212d095d7d86eb679d9e829059e7e904a6b69a9a3028bfa67296fa2fa75da2ba75ca2b6998a2b2993a5e671ea1de976a5d27039b5e999a5ea96ea40a8a89eae7fa9eaa7eb9ea67e99e727ed9e6e5749e125739c9e5719c9a76495ca7639c8e51c else (if page < 18 then 0x6e6a2fb805022729702054a1e46f32681b506d0ce0261240349fc82c5f1d0fd0980ac38e3e2d74b5c27b93de47588354000135b8d34710b3340247401e4cfe33fe14c91cc3f70c8c3883f2e6e19ad138a9aad3b246486134ff8d0f4fce4720f861dc91d8a7372b19e2296e74534d9fcd else 0x2c0a2d49f43e74a20f6869f41ba1d456134a80a5868113ee67f8f586935a0b5ed1c574610f8e8424f566914b514f5865eae88aef28e612634f95f35af93ec9b50a946e5a3e06e483ad0ecd28f6baa2eb08820568bc8f8a6910a401cf8a5a83cc0ae82b8f613194f5c91de2e53d957e1))) else (if page < 22 then (if page < 20 then 0xd00e3601583ab0ebc3b10ee010a043006501740640184063017c05e01a406a309cc2637c8c021f887e100ec0f20d6e028805d676627989b6269ee07b7dda88d76bb3aeb2baaaea2ba5ae6ab99ae5ab95ae3eb8eae1c1f932221928645f956e740a27e806500cc5fa11abe51629401db else (if page < 21 then 0x39d4a6384e0f1a50323ac68219f928a8caf123cd1a92d0d0566f63785589e095580ca19d3a41992ec3cd90364d267e9a06348cd0c168484216945a283dd9fc49cc81d6fc11259b48a263f224b5293a6d692c45a989200ec724e0a98aea2e97bfda3a625620e2aa164a0cf8de00c7434f else 0xd4c81123851c171412956e9dce14635a148ba81cb350a328097a4af767e1c3545a338157055e3240cb717c19b652f80c828fda119b89a0e29b5a0791b8a2f68403f364f8a6128d83cb57ad6b88ec540703348320f295e928a03a38b0456168919fd169da223d2ddc39af26e6295a297)) else (if page < 24 then (if page < 23 then 0x70d24f48eb4db305562d976580a11b4c13b5f505cd52822f604a412828c4a4106e1a210a840a533d842833de1de07bcd6908922ca8b9e0c00388d0d365caed147819f8ed1a2301bc61d68f9a3d063c0f03e681880a660f80c616a929d8187060c23b3714c790a70317084829e00a66a0 else 0x34dcc2432b4c992978a4b06382a08b800c445b00a378c642087da3c807d818237a01f387e8a8f0c58f5531e845f9b90cb00301d7590b95ce1cfc31b0a762be31b05ea0f6c57268681f13e163b553f916d75ce399026e2c71c71d7e9fb8c2576980d09455fad49fa12929f80aa27d09e0) else (if page < 25 then 0x8a252a84a5839f29e82291e5c7980e89a911d2d9bf36e14f60d441be2ef1e1008b42311e542308a11fb153e8a9f3318d5304aabb2619c18c8a142254f8004b6d6a2826f591c347140540315a188b000710e8056f31ac07a87c02443d89a3888d622078f058502bd3ef6dfda0a0a6e2d3 else 0xb148b6f8c9c8632129b67038020d21adb8f890cf4c8a0e2888cdda893f24b078dba08f6da5b65)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2dc4196b4c1058c619f36aa98416c351d3174d1e18ba688d1f080853fac68621f861409c805711f0abc1dc825f358d33e2c4824e8f65c6834a03da00012030dbc0bb2cc4d9139393a10760a4503ec08e186a3e503913356a219c18785aa81d25de7038c35909e2232907075c90fa43d else (if page < 2 then 0x454c0762fcc1b803881c503348ad09f0d1941aa0cab59426003306bc04180564d802bd224a061970807d043e0c038044ae66ba57918b470f8c49a878679d031548b1518301d93fe20c7076902bb594606b59520c1546d6540a949673180da5290cf610602471b141fc22202901ddc8f7 else 0x6b60080b595a99047425022b00a63536d6507e6d65b596d65b594d3eb595c5fb59421fb596d65b596d65b596d6504cad65b596d6566f0d8db594326293ed655f9ad65b596d65b595352b5961240206d650706d6503d2d65097a440b594d1a4872d650e5de384086d65b594a6cb594054)) else (if page < 4 then 0x7054a8a6aa631408ae3fab596d65039ad651f3c70e949ed651966d65b596d653412d65b596d65b5963a26c1ad65b596d65b596d65b594f476b1c4fd1d281f2037e37db59651e516ad658fded65b5963ff617ed658fd99b7b5940b90dd2d656b6d215b59410e6492d65a18541e4726d65 else (if page < 5 then 0xb59408f8c56d658f800c9b59408709cc0ed7c41c2b7a7ccfa2aded65b595214b596d6549c2d65b594acf715ddbd0972d65b594d97b596d6502bad65b596d658b35c140ae923809d8518b5940f1b59520049cad65b596d651a14b00b594893b59663d56de380b595d133f86d65b5951a5 else 0xb596d65b596d6522a8b4f0b42d65229ed65b59418a529410c6b0cd2673fd45b05381f0743ed65b5965d6b595067042c07257c0589b596d6502bce62b596d6568c81518fe6d652ae10b604360c6042a3f802b02b8459ed6505361ce873ed65b594d9573040b54b35cc24bd0084367e3de))) else (if page < 9 then (if page < 7 then 0xb596d65b596d65072d5ab7046d658b420ac25f6d65b596d65b596d65b59442ab5940c3b596d65b594abb69cad65b5961788c2e3d5b596d656b45ad0b59408ab595c63b5940518c7e2ccb596317b5954a8022425db596d65b59565771f22cf222ad658e16d65b596d65b596d65b596d65 else (if page < 8 then 0x7efad658e0c1d7b5941c7954813696ead651e4ed6541a6d65b594210083c43d10e6d65b596d65b596d65b596d659752d65753e3b42a3423fa01022ab5940abb596d65b596d65b596d65b59424ab596d658b2c277b596d65b594882b596d65b596d6503e6d653452d65b596d658dfad65 else 0xb596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d656dc6d65b594adeb596d6503e2d65976deef10e2d65b596d65b594413b595c4db596d657132d65b596d65b594d3d)) else (if page < 11 then (if page < 10 then 0xb596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d657bced65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b59612cb596d650556d65b596d65b596d65b596d65b596d65 else 0xb596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65) else (if page < 12 then 0xb596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65 else 0xb596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d653f12d65)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0xb596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65867ed65b596d65b596d65b596d65b596d65 else (if page < 15 then 0xb596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b594292b5941548f4ed65b596d65b596d65b596d65 else 0xb596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65)) else (if page < 17 then 0xb596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65 else (if page < 18 then 0xb596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65 else 0xb596d65b596d65b596d65b596d65b594241b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65))) else (if page < 22 then (if page < 20 then 0xb596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65 else (if page < 21 then 0xb596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65 else 0xb596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d657992d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65)) else (if page < 24 then (if page < 23 then 0xb596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65 else 0xb596d65b596d65b596d6504c6d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65) else (if page < 25 then 0xb596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d651056d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d6503fed65b596d65b596d65b596d65b596d65b596d65b596d65b596d65 else 0xd415f9441404e0137b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65b596d65)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x142061010804684082021008e102080840234206101080668408202100ce102080840334202100c8047080840320118202100c80460808403a0118202100e80660808403e0118202100f806632111a104c80840331802c00e004001900b00500111804c00e004001900b00500111804c016004001900b00500111804c016007002000c80580291804c016007001900b00500111804c016007002000c80580111804c016007002000c80500113205900c8026640b201900acc80e4032015b203900c80566404201900ad9010806402b640ae01900bf203700c805eb80dc032017ae01900b801f700f806402f1404a015006801c00c00540252a03500a8016a80d402a005aa01d00a8017500e805400b2a01900a8016a806402a005d4032015002c400a0030010004401c00c004440120030010004401c00c004440120050018004401c00c004440120050018008002200e006440120050018008002200c00448814402200991010804401b2208f008803e8813c02200f87023809c01e008003c01400687023809c02e00f003c0140068f027804401f1e02f008803e780bc02200fbc03e011007cf008803c00f7804401e00799044806401324052019004c900c802400b12011004801624052009003c48064012007,0xea10e720e430e150de60db70d890d5a0d2c0cfe0cd00ca20c740c460c300c010b9d0b390ad50a710a0d09a90945091608e708b8088a085b082d07ff07d207a40776074906e506b60688065a062d05fe05d005a3053f04db0477041303af03800351032202f40290022c01fd01ce01a001730145011800e900bb008d005e002f0000) else (if page < 2 then (0x4dc2530407e03901bcd816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601f00e006e02600b7701f80dc04fb80cc04e017fc06e03300bfe037019809edc07e03901bcd42533508ccd42233403a00f007003501900900293405a00f007003501900900293405a01d007803801a80c80493405a01d007803501900900293405a01d007803801a80900296a07501a8056d4166035019f203701a80ce640b203900e806c033011004acc06e035019f603701a80ce5e1299784665e1119702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ede03f017803f780bc04e00fde03f017809ff017809c01fbc05e02b007d780fc05e02bde03f01780aff01780ac01fbc05e02b013de02b013803ff01780ac04f2908cca42232803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a006002901300900112805401a007003001480900115206901c80a6a40d2029012d480e4052025a903480a404f52039014809ff01b80bc04f520a7014809e9c06e029013ee029013801e9c05e029013e701780a404f780a404e007dc05e029013d08184082021,0xeab0e950e670e030d9f0d3b0d0d0ce00cb30c860c570c410c2b0c150bb10b4d0ae90a850a2109f209c309960932090308d608c008aa0894083007cc0768070406a006720644061605e905bb058c055e0531050304d604a90493047d041903b5035102ed0289025a022b01fc01cd019e01710142011300e600b70089005c002f0000) else (0x1a40b2051024e481a4092045d205902481168e115a303180cc056027011c084006c702b811c00f8e057024811eb812408e007c7027812408f5c09e049023e48314092045c502a811400b8a04d0228016a813408a005c5024811400b94092045002d5024811400b8a04d02481166812408a005aa04d024811682137a084d68212fa084a682119a084468008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407c03c0180082800c0040010407c0380180082800c0040010407803801800830410204101ce08104072021c102080fc0437e03f01b80befc08203f017c101f80bc03f7e04101f80de080fc06e02f8203f01d80be080fc076037f20390148066e40f204101cdc8104072019f204101c8067c8104072029820390148066e407203500cf901c80d40337203901a80a7c80e406a029e406a02900cf902080e406b0407203500cc101c80d4053e4072037014f20370148067c81040720378203901b8066080e406e029e406e03500cf203701a80a6080e406e035,0xc610c330c040bd60bc00b5c0b2d0afe0ad00aa10a730a440a1509e609b80989095b092d08fe08d008a2088c08760860084a0834081e07ba075606f2068e062a05c6059705680539050a04db04ad047e0450042203f403c603970368033a030c02de02af02810252022401f701c9019b016d013f011200e400b60088005b002e0000))) else (if page < 4 then (0x1aa07502a8117540ea05d02af502e815408baa05902a8057540b2055022f502c815408be20d10388147440e2051008e881c40c2051e20610288047440a2049008e881c40a2049e2051024804708144092011e206102881270814409a011e2061028813688134092011e205102681270814409a049e205102780470814409e011e2061028813e8813c092011e205102781270814409e049a204f02680478814409e04dc205102781368813c09a049a78447881bc0a204fa703380dc05e028013c094046a703380dc05e028013c09400ea703380dc05e028013c08c00ede04f023803f7817c09e047de04f025803e7812c08e00fde04f025811e9a149a685069a129a684669a111a603300d8050026812808800ca603300d805c028013409400ca603300d805c028013408800cba0510268036e8134096045a5851e940ca035016809c04b021002b5813c09a04ba4850692129a4846692111a401a00b00500248118088008a403200d0058028012408c044a403200b00500248118088008a403200d00500248118088008a403200d00580248118088008a403200d0058028012408c008a403200d00580280124088008,0xd750d460d170ce90cba0c8b0c5d0c2e0bff0bd00ba20b730b440b160ae80aba0a8c0a5e0a300a0209d409a60978094a091c08ee08c0089208640836080807f207c4076006fc0698066a063c060e05e005b2059c05860570055a054404e0047c041803ea03bc03a60342031402fe02e802d202bc025801f40190012c00c800640000) else (if page < 5 then (0x2d00e803c01c00d20660320122d00e803c01a40cc06402400a3a40f2069014f90348124053d207103480a7a40e2069024f10348124053d207903881a7c81c40d2029f20710348127881a40ca029e20690328127881a40ce029b08536c2149b08506c2135b08466c2111b003800c205e02e01600a0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020e10408184043c20610288087081740b2021df030817c09fbe06102f815f0817c0ae04fae03700f806002e81680a801cdd03e81840bbba06102e8137e81840ba04ddd03081740abf40c205d02ae102e815409bb207902c8067640b204900cec81e40b2049f20590248067640c205900cf90308164033840b204900cf90308164093b205902a8066c8154092019f205902a8127640c205902ae102c8154033840b2055024d902b8124033e40b2057024e102c815c033e40c205902be102c815c093840b205702ae102f81640afdc0ae04700bf702f815c08f5c0a604700bd5429b55088d501a807402e01600aa04400a6a81d40aa015,0xc820c1e0bba0b8b0b5d0b2e0aff0ad10aa20a740a460a1809ea09bc09a60990097a0964094e093808d40870080c07a80779074a071c06ed06be0690062c05fd05ce05a005710543051504e604b70488045a042b03fd03cf03a103720344031602e702b9028b025d022f020101d301a501770149011b00ed00bf00a90093002f0000) else (0x2040f2071030c081f40c20418103e81c40830207d0388186040fa079020c081f40f2071be85c6fa141be84a6fa111be03f010007d03d01d00d803cbe03f010007d03a01b00b803cfd07d81f40f77a07d01f80f60720350168075790b8de4293790a0de42537807c02000f207603a01a00717807c02000f207603401600717807c02000f20740340160071f20790348167e410207901cfc82040f2059f904081e40d3020790348167e40f207502cf903a81a40b3e40ee05701bf903b819c06f750b4dd01e807c03c01d40e406402a7a81d40aa035f503e81d406bf40ea05501afd03a819406bea07903a80d7c81d40aa035fa07903a80d7e81d40e6035b88586e214fb88536e2149b88506e2135b884a6e2119b88446e008003881b80d806802800c2e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40d806802800c3c4102071034c081c40de069f107781c40dfde07103780bfbc0e206f027f1037813c05fc40de067017f103781ac05f690afc081e40e2069,0xc560c270bf80bc90b9a0b6b0b3c0b260b100afa0ae40a800a1c09ed09890973095d0947093108cd0869080507d607a707780749071a06eb06bd068f0661064b05e705b80589055b052d04fe04d004a20474045e04480432041c040603f003da03c403ae034a02e60282021e01ba018b015c012d00fe00cf00a100730045002f0000)))) else (if page < 9 then (if page < 7 then (0x30414209f048f0828413e099c1050827c1334209f04c8247601700a004c8258128088d8050026412c0940440063601700a004c8258128018d805c026412c0940440063601700a004c8258110018d805c02801320940440062e413208900cec8284132019b905082640334209904a8066e414209904adc8284132097d704b821c02f6e097043805f5c16e097043db826412e0179904b821c02fae09904b821edc132097043cf826412e087f506a82d412b6809c04c025412408400a6a02d01380950490210029aa0b504a80575416a09d04aea826412a015b504c825402baa0b504c825754132095042ea8274132095e10688284123a00a004882381180880086802c012208e0460220021a20b1048804744142091008d88284122011b10488224023a20b1048822744142091046e882c412208fd1050824411f9e08f043803ebc11e087007e7827c12208f91047821c01f9e091047821ebc12208f043e482a411208591044821401352089043802664112087004e48244112087a9048822410f0104081c40830104081c40c30207103081060208103c8106040f2061020c04102079038c081e40e2041,0xd4a0d1b0cec0cbd0c8e0c380be20b8c0b360ae00a8a0a5b0a2c09fd09ce099f09700941091208e308b408850856082707f807c90773071d06ee06bf069006610632060305d405a5054f04f904ca049b046c043d040e03df03b003810352032302f402c5029602670238020901da01ab017c014d011d00ed00be008e005f002f0000) else (if page < 8 then (0x1720b705a8267e41ee0b905bfb02f81700b7059029812d7c0b805b82c814c09601b7b02f81700b7053025806dec0be05b82c814c09601b5f82dc166097f405e02e016a0b20520252f01700b50590290128034f405e02e016a0b205200d3d01780b50590290128034f405e02e016a0a404a00d2e416e0b5059f902e816c0b30510248065e60b705980ceec16e0b3019dd82d4166033f305d82d4167e00c005882b81500900185f02c015e0aa053023805ddc0be05802bc1540a60177702c015e0aa053023805df20e905c82a7a01700b00548298148088b805802a414c0a404400a3a01600a90530290110028e805c02a414c0a404400a3a01700b00548290110028e90548224053d20b90548227a41620a9014d882a4112029b905882a4053720b10548227a41520a5044dc82a414a089a905382940535e0a7043809ea414e087013f382a414e087b7054829c10f5e0a9053821f0014209e04e0260120020e005082781380980480083801800a104f0270130020e0060028413c09c0480083841820a1010f08284122021c10508244043c20c1050824784142099010e08284132021e1060828413342099048808784142099048e08284132091e1060828413bc20a104e82470414209d048f0828413a099c105082741334209d04c8247841820a104ff0828413e091,0xf410f120ee30e8d0e370de10d8b0d5c0d060cb00c5a0c040bae0b7f0b290afa0acb0a9c0a6d0a1709c1096b091508e60890083a07e4078e0738070906da06ab067c064d061e05ef05c0059105620533050404d504a6045003fa03a4034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xeb066832c097d60db066832f3c19a0cb025f5833c19a0cbdb0678334197d00d8068032418c0c40447403601a00c90630310091b00d006483181880880247403401920c60620220091d00d806483181880880247403601a00c90630220091d00d8068032418808802468832418a049e606b03381900c7061011b5c18e087023e4831c10e047e7064831c10fae0c9063821f3c1920c7043e883341920c5e4066032018a0c20420113901a80c80628308108044e406a033018a0c204201135418a085022ea833418a045d5066831410baa0c90628117541920c5042f283541920c5cd064831408baa0cd0648316000c105f02f01700b00204041820a1020c041820b1020c041820b1050e082e4162041c105e8284083820bf05882870417e0bd050ff030017e0ba05b027807dfc0c005f82d815c09e01f7f02fc1740b6057027807d7e0b705780ff0417e0b701fe082fc16e09fc105f82dc15f820bf05d82bf0417e0bb05bfc03001720b60540260071f20b904c80e7e41720a901cfc82e4152099f906082e4073f20c105c8267e41820b9054dc82d4132039f905c82d4133f20b905a82a6e416a0a904cfc83041720b5c105c82d4133f20b905b8267e41720b7054fc83041720b7,0xe340e050dd60da70d780d490cf30c9d0c470bf10b9b0b450aef0ac00a6a0a3b0a0c09dd09ae097f095008fa08a4084e081f07f007c1079207630734070506d6067f064f061f05ef05c005910562053304dd04870431040203d303a403750346031702c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 11 then (if page < 10 then (0x7c83841b20d7d906b8354133f20d906b8357781b00d7069031812c056f606c035c1a40c604b015bd81bc0d806b831812c056f406e03601aa0d20620253d01b80d806a8348188054dc06c03541a40c404a0153d01b80d806a8348128054f406c03541a40c404a0153d01b80d806a8310128054f506a831412bea0dd06a8257741aa0c504afa83741aa0c5f506c835418bea0dd06c8357741aa0d304af903681ac0d306102480a5e60db06a834f6c1ae0d5069f0034419c0cc06402400a1e00e006883381980900287803801a20ce06402400a1e20d10488147841a2091028e88324122051f106883240a3e20d10648247841a20c9028f08344192091f10708344193e20d10668247841a20cd048f883841a20cdd106683240a3a20cd0648247c41a20cd064f0834419a0c9f1068833c123e20e1068833f4419e0c9048f8834419e0c9e1068833c193a20cf0668247c41a20cf066f0834419e0cdd10678334193e20ef068833fb81a00cf065031811c04eee06f034019e0c6047013bb81bc0cf065031811c04edf067831c11fde0cf065831f7c19e0cb063f6034019a0ca0620230099d80dc068033419408c02676037019a0ca0620230099d80dc068033418808c02668833418a08dd1066832c11bd40da066032c18408a02575833c19604b,0xef30ec40e950e660e100dba0d640d0e0cb80c620c0c0bb60b600b310b020ad30aa40a750a460a1709c109920963090d08b708610832080307d407a507760747071806e906ba068b065c062d05fe05cf05a005710542051304e404b504860457042803f903ca0374031e02c80299026a023b01e5018f013900e300b40085002f0000) else (0x1fc0ef075039819c0ae03777833c15e06fef07382bc0dfe20ef06782bfc41de0e7067f883bc1d606ff107783ac19ff40ee07603ac1940aa0357c03c01d20e607202a00d1d20c905481a7e41d20a9034fc83a4192069f90748324153f20f107481a7e41e20e9054fc83c41d20c9f90748394153f20e90728327e41d20e7054fc83a41ce0c98003841bc0dc06c03400c1c20de06e03601a00a00304001c20de06c03401400608003841b80d806802800c1c20d10508187841ba0a1030f083741a20a18083841be0a1e106f8344143c20df06c8287841be0dd050f0837c19e05fe106f833c13fc20df06b833f841be0db067f0837c1b60d7fd06e83340bbfa0dd06a8177f41ba0d504eee835419a05dfd06e835419bfa0e106e8177f41c20dd066f083741aa05dfd07083741abc20dd06a8337741b60d5066fc8364132059f906c83240b3f20d90648267e41c20d902cfc83841b2099f90708364193f20d906a8167e41b20d504cec8354192059d906a8324133f20d906a8327841b20d504cfc83841b20d5e106c8354193f20d906b8167e41b20d704cfc83641ae0c9,0xcd50c7f0c500c210bf20bc30b940b650b0f0ab90a8a0a5b0a2c09fd09ce099f09700941091208e308b4085d080707b00759072a06fb06cc069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 12 then (0x4041fc0f807803801800808083c41c20818083e41820818083e41c20818083e41c20c18083e41e20818083e41e20c18083e41e20e18083f41c20c18083f41e20e18083f41f20818083f41f20c18083f41f20e18083f41f20f18003f41f40f407603701790007e83e81e80ec05e01f2000fd07d03b01b80bc03e7e83e81e80ec06e02f00f90007e83d01d80dc05e01f3f81f80fb07903a81b40bafe07d83c81d40da05d01ebf41f60eb05dfe83ec1e60bb8003e41ec0f407403600f10007c83d81e80e805c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c4041f20d905cfc83d41b20b98083e41ee0e9f907b83d4173f20f707a83a7e41ee0d705bfc83dc1ce0b7f907b83cc16ff20f7079835e020fd07c83d7d41aa0b503afa83941aa0b5fd07a835416bfa0f50728357e41ea0b503afc83d41aa075f907a835416bf20f50728357f41f20f503afe83e41ea0b5fd07c83d41abf20f507982d7e41ea0f306ac001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ec0740340160070f106882c40e30107882c40e30107883440e3e20e906882c6020f107482c7c41da0d1038c041e20ef058f883bc1d20b1,0xe9f0e480e180de80db80d880d580d280cf80cc80c980c680c380c080bd80b810b2a0ad30a7d0a2609d0097a094b091c08c5086e081707c1076a071306e306b406840655062605f705c80599056a053a050b04dc04ad047e044f042003f103c2039303640335030602d70280022901d3017c014d011d00ed00be008e005f002f0000) else (0x31415209902280a40336a0a904c80d4052019b3054826406602900ce482a412a0490148057c41be091038817c023f20a904881e4052011f705482440ee029008f882a41220710148047bc15209103780a40239a0a90488134052011c90548244092029008e282a412204501480470415209102080a4023660a904880cc052011f904c82440f2019008f8826412207100c8047341320910268064023820990488104032011a904c8244052019008e4825412204900a80470415208f02080a401f008203fe07efe83f3f60fafc81e3ee076fa83d3e20f0f783bbd2068f08183be05eee8373b20d8eb835baa054e9814ba20d0e7813b9a04ce5812b920c8e3831b8a044e083037e0bedc80e36e036da82d35e0aed482a3420a0cc82632e096ca805322010c7803b120088003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d035c1a80d306803301960ca064031c1888083f81f80f807803801010107f03f01f00f00600202020fe07e03e01c00c00404041fc0fc0780380180080,0xc960c4d0c040bbb0b720b290ae00a970a4e0a0509bc0973092a08e10898084f080607bd0774072b06e206990682066c06560640062a061405fe05e805d205bc05a60590057a0564054e05380522050c04f604e004ca04b4049e04880472045c04460430041a040403ee03d803c203ac03960380036a0354015c010500ae00570000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0xa802400ba009002c3801e1400bc00bc08ddfbb8db7b10d63a68d0ffc0fc03f01f3f81f007e03c7f03c00fc070fe07001f80c1fc0d603f015bf81a807e02a7f03380fc04efe06601f8099fc0c803f0123f818607efe03f010ff818007e0207f02d80fc036fe05a01f8069fc0ae03f00bbf815007e0147f028c0fdfc07e011ff02600fc018fe04981fbf80fc013fe04801f8021fc08b03f7f01f8017fa0f907881f40f2071f907883740f207102eea83341920550268127f41f20bf03e81e407ffa0f105481f40e2029fb07882a40f6071014fc83c415207903880a7e41de0a903c81bc053e20e105481c40c2029f106f82a40e205f014c041920a90408124053f20c905481e4092029f106482a40e2049014e4831415204902280a7e41820a903c8104053e20c105481c4082029ef06082a40de041014e4830415204902080a7bc16e0a903780dc053fa0f905081f40f2021f907882640f207100cea82cc1320550198066020a904c8204052019fd05482640fa02900cfc82a41320790148067d415209903a80a4033e20a904c81c4052019ef05482640de02900cef82a413205f01480674c15209902980a40339a0a904c8134052019,0xdb00d910d730d5e0d490d390d210d090cf10cd90caa0c7b0c4c0c1d0bee0bbf0b900b610b320b100aee0abf0a900a610a320a0309e109bf0990096e094c091d08fb08d90890084707fe07b5076c072306da0691064805ff05b5056c052304da0491044803ff03b6036d032402db0292024801ff01b6016d012400db009200490000) else (if page < 15 then (0xea065022e90328117a81a40cbe6073eb035f3819f940cb740b604bfa03d01afd02080f6080f403b0407a0358203d01dfb01d80afb01980afd80fc077f80ec067c4062011e2041018c10188047880c4053880a402304062029e2031017e202f008c101880bfb40db7a03db1018ed006ed01efa00dda0259401be8097680c71006e2025da02bac01b58096ac057d80bc0574a025d404a005a404a005d4052025b601d8d006cd0068017a00d002cd0088036200d002ce017003c7007801e7007801ee00f003c501280162805400b2805400b1401a005a803400b1401200594012005,0x70406e306c206a1068c06770662064d062c060b05ea05c905a80587056605460525050504e404c304a2048104610440041f03ff03de03c903b4039f038b037703640350033d032a0316030302f002dc02c902b602a10281026c024c022c020c01f801e301c201a30182016301430122010200e300c200a100810060004100200000) else (0x1da08ded05ede8237b414b4a08dbd052f682c6c411b7a0b1b1052f682aeac11b7a0abab052d882afac1760abeb05782aeec15e0abe50548296d41520a5bf04f825f7c14209fbf050827e8413e08fdd0508276f414209da104e82576817409e04e0248115b609fdb04edd82773412208dc7053821f1c12e087a704b821f1c11e087a7047821e5c11e087c7044821e9c11208797044821e3c112087c5044821654112085c2051024811408604261821e8c10f260878b043c38217d81cc067ec0ee073ea073019fd0368137881b409bf40e206de206d032f103681afd81ac057bc0d602bee067023ef033811f4819c04fbc0d2067,0x7950780076b07560741072c0717070206ed06d806c306ae06990684066f065a0638061605f405d205b0058e056c054a0528050604e404c204790464044f043a041803f603d403b20390036e034c032a030802e602c402a2028002370222020d01f801e301ce01ad018c016b014a0129010800e700c600a500840063004200210000))) else (if page < 17 then (0x2000c105e02e016e0b00578102000f907083701a00c104c8183901a80cc06402d010807402200f007002400af005402000e206c034014007003001480900112907802000e206c03401400614806401e40d0057028013c0920089981c80d4066032010804540060010407c03501800a404110048013c09a02f0100046000f1074038419a0b00384a015006801c00a404c00880030417c0b50548103701a00cd0650310099e60d3059fd83cc167f60f3069fb83cc167ee0f3069fd83dc1e7ee0f5079fe83b419be20ed066fe83c41dbe20ed072f683ac19bf60eb055fd83ac197de0eb055f783ac197f60ef075f683ac197de0ed075fb83bc1cfd20e7053f4839c18fee0e9073f783a41cfca0c5052f903a81cc0e4061028bcc1d7e60e7eb072fd836c1a7b60d3065fe82f416bfa0c105ee082f416bfa0bd05dde82ec16b820bd05dfd82ec167f60bf05ddf82ec167e20b1048f88304163820b1048f882c4153620a9048e082c4153e20b1057d882bc123820b1057d882bc153d80bc05802a814808c,0xc0a0ba60b420aac0a1509b1094008e90885082e07d70780073606ed06cb06a9068706650643062105ff05dd05bb0599057705550533051104ef04cd04ab0489046704450423040103df03bd039b0352033d0328031302f102cf02ad028b026902470225020301e101bf019d017b01590137011500f300d100af008d006b00490000) else (if page < 18 then (0x3b01c20db068033c19a08c0264001fa0fa07a03700f9fa0f407403941880a40324a015006801a80c00520190046c02d414009904b02200316809803a016007803801a809004001900a0022e00f003c81c40d80500248104061f20f105a82a414c088e006002000c205c02c014008203c01c00c0041f809004001f40e807102e014007802000880300111007083441920300100044018008a0030010004101f00e00412e08a04200dc02f8c0a604b0238110087f807802000f207603a01c40d806802800e0061a80b403e81d00c205802a81100700350120053f41f20c105c02c0140040ea05982b81560a204500aa500a803c81a006a0300148022f00f804001e40e804901c00a40339809c04802341140848003f41f40f907602f016a07cf905e02e81700b605a829014409404900d00654806401a00ae0500248110011c20dd06a82e813c0920456102a414409904902281130007c83a01b00d505c02d40f1f20d505c02d416409901a6a8334148094046022010a004ec06e033c19a0c40460132c00e003081700ae055028013c041b00d0064831811007103480a6c00e004001f40c20550280124041920c2051024812208a044c401200500180080022008002d801c008003081540a004d0248082c00e004001840b805502801240410007883b81d00d00386102a414409204882281134c06a83301920c503601700a004d00643c0b403a00f007002400af004802000e206c02801240520200088032e00f004001c40d805002480c0053fa0f907a83a81cc0c20517c83d41d40e606102d4145fc0f905e02e016a0a404c81f80a8034f207883bc1c80c2057828a000fd07b83d01e60b805a81f0069dc0be057829811c02ed0050024411c0880087c83541780b805a8290132034b003800fa07103081780a004d0107a02e016a0b204a00d3081440990490244114089a603a01b00c906302200d805c02a814009a0480064001fc0f907403601700b503f01f00f1920c2051026412408a044ec035c1840b805a82881400990490244114018fe06082c40fc06f027ff03a01b00c606202200fc048d805c028413a09904b0220031f40be05e02ec1640aab0038010006102f01540a00208003ec1c20dc06d83601a0060,0x1982191f18d5187f181b17c5172e16bd167415dd153914c81471143513ec135512be1268121211ae113d10f410900ff90f950f3f0ee90e850e2f0dcc0d760d050ca20c310bdb0b770b060a950a4b09f5097709200896082507cf077906fc06a6063505ec05a3054004cf04860430038b030d02b7022001d70174011100c800640000) else (0x2900c803401600aa050024804400bb00b705482801320880438063e01e008003c81d00e206c03401600a003801853019807d03601540a004d0248032e00f003e81e40e20500248104061d00b80548234110028e4066032018a0c20420134093480880320120068028013c09604902200c002200c00453019807d036015409a049008fc03001720b505982a0130038b803c41de08003881b00d00500187c83601ae0b704c8250110018e806b83541920c4044021c091f20f405e02d415209401a7403601920c4053822010e048e806382c01520a4044021c051f20e806783341920c2051026412408a0247403601a00c9062022410e048f907083041780a90500103b81c20d7068033c19208e0277702c015e0a6052823805df20c905a82c01520880147c83c41c20cd05481c3a015e0a9052022010e028f9078835419a0c90440122c00e004001840b80500248104033e80bc05a82a413209401a50018008002080f0070019008eb0344d0018008002080f807803000cfc83841820a004c825010e0188003e41e20cd06482c00e14d07002000c205c02c01400414907c02000f207403401600717c07c83d41aa08003e81b00b803cf405e02e016a0a904a00d3e41ee0f207503901ae0c20515801c008003e81840aa0500100067c41b80d5066832411804ce106a82f014009d042f883b01c20dc066831011804c9481b007803001500900194d03600f006002a0120032e00f004001c40d005002680c3b01d40dc06d03341880c2046022809804afd07c83d01d80e106e02f00f91804c01840aa03801a8080032008b8054829811007903881a7f41f40f4076038417807ce805c02a414c0880147883a01b00d50668324110048d806b83541840b8051028013209204502200314c06601b00b804d0248110023f20e106c03041320940440063c41d80e806782c015e09103852019006802c014009a0490088017f81e00ef075034418e06ee806102e015e0a9051024811408801478030015c08003881b80a004101f00c005e0260107402e01600a9052021c051920c2054828812408a044c001fa0fa070833417807ce806102e016e0b0054828812408a04400a3841820be05e02e0160040,0x192618b5185217bb174a16d91690162d157b151714b4144313e0137d132712c4126111d71174111e10bb1065100f0fc60f700f1a0ea90e530def0dd70d730d100cb90c550bf10b800b2a0ac70a560a0009b7095408fd08a6084207b8075506e4068e063805ef058c04f50491042e03cb035a0304028701e3018d013700e000560000)))) else (if page < 22 then (if page < 20 then (0x43c15406a01d00b80560220055c41c807403601a00ca0440124201b008803c01800a8048014006002000b1103600f006002a01200326a06c01e00c00540240065040d803c01800a804800cb881b0078030015009001911043011804c016007002000f29043011804c016007002000f4d0420110048014006002000b110420110048014006002000b490420110048014006002000b350420110048014006002000b410420110048014006002000b290420110048014006002000b190420110048014006002000b610420110048014006002000b710420110048014006002000b748b4e0a204f008803d740b4a0a204f008803d740b4e0a20115a62be82700395f8aaa09200957c2a982480255501140840050012aa022810c00a003552045002ba11c5c1d40e6035019b8b1bb41c8064cbc63505d00eb451984184042d1065f061010b431974184042ddc6c506d016b761b0c1b405adb46b106a0153b583f80fdda8e87bb0d8bb68d67b08d37ac8d17978c6f970c6b8d8c1f8d0c1b838ba7830ba3690afb8009004001b40a004101c0080022008a0030008203e01b80d40600208003e41d00e106a82e00f00758003e41d00d806a82e00f0075e106e035c19e0cd05002640c1ca0dc06a834019a08c02646013005801c00d40400190088017841b80d706a833c19a0a0030780300120080038812408202901000640235d02d00e803c01c009002b841b80d806b833c19a0a00304a015006802480e006a029008f083541780b50500274119c20d505c028013209404400630013008002c010407803800c8050022008,0x123f11db117710ed1096103f0fe80f910f2d0ec90e650e010d9d0d390cd50c710c0d0ba90b450af90aad0a7b0a490a1709e509a60967094208f608c408920860082e07fc07ca0798076607410729071106f906e106c906b106990681066906510639062105a4054004dc0478041503bf034e02eb0261020a01a7014300ed008a0000) else (if page < 21 then (0x12e05701b807c03d01800bc04df20d806a82d41320960440063f41f20f10740340160070fe07403081700b0054828812408a04401f806c028fd07982e016e0b505200d3541920a404c8230110085e806b83541a00c9044021c091d00d5068033c192091044021c091ae0c905c02641280880438062800c004001b408203801800829c0ce037017809e04d023003ac00e004001840bc0580268083f41f60e6072030817e0a204f027012408ab003800c205702a813c09a020d706a03401980c9061026411008702a8134091fc0f80700300103fc0ae02080fc06ffc0f807303781b00d706302d812c07602b7f03b814c08e02080fc06f29060020008203c01c00c0041f40ee07603ac1940aac605b82bc12c091044021fe81b40be05e02c815409e04e02481154c06601b00c2055028013408800cc605b82a413208e044021f5c1aa0d305d027813809204574036019e0c9048822010e048e806c034019e0c9044021c0916007002000f206102b814009e020b0038010007903081540a004d0107403601a00c905802441180880438120021a80cc05a01d00b805802a814009a04401e00e006a014e806c03541a00c9061028814009204882281100480087403601a00c905002441100870240042000f107603a01920910387403601920c404b822010e048a003000c204101f00f00700309a02d00f206902c80f00700350120053f41e80d806a831012806102e8137f81dc0c005b02c015e0a604f023807c02efd07a83a81cc0d5061028b5c1920a004c825011008700c69c05e029fd07d83c41d20c9061028813c09c049022b6016e0a004c8250110018fd07d83981c80db061028bf41f60e607203081660a204f027012408a990448120021fc0e006002040f32805402200d004802100e00600290130088030012008002800dfc0d6030817c09ffc0f0077833815c06e8003f41de0ec07303901b80c205e02880f90007e83e81d80d505e01f2000fd07a03b01c00d406602f013807c02e7403541a00c90630220091bb0c6a0c204e810a000f907403841aa0b805a81e2680b403e815407003501200670417207901cd501c80d4066032010807402e01580880157503901a80cc064021008aa80d405a01d00b805602200f007002400abd82a80d403a01700ac04400a,0x1a1d19b919561900185c180617b0174d16dd167a161615b2154e14c4146013c9138d135112c71271120d11c4116e10f11080102a0fc70f640f010e900e1f0d950ce40c330bb60b5f0afc0a980a1a09aa092008ca0867084407ba0764070e068406550619054d051104c8043d03e6035b030502c6026201fe01cf014500ee00640000) else (0x2aa02a414e08a017809c015800b403e81e408203e01c00d406002400a6a832414808c044021402b4006001e40c204101e00dc06002fee06f033c19a0c6047013ae00f003e81c40d006102800c37019e0cd06202ac0997007802000e206e0340142ec16e0b0057829811c02ed5066832418c09904882200910007e83d01d80db05e01f220090028008002200e0045801c007d03081780b00500107f03ac17e0b605582780fd2805401e409203501800a4011d00c205c02c01520a605202881320920457c83701aa0c405a82640a9fc0f703f01e40efe60be05c02dc14c09601b7f03dc1e40e606b02d80fd8009c038012003001089024006002140060020008203c01c80dc060020b0830010004101f00f0060020d00678334160091044021c0210007883a01b00d406803301920c2058022010807002a81340910007c83a01b00d505c01f40ea0359a02d00e804501e00e006a024002fc83601aa0c205b82881400990490228110018e806a833c1920a204c824812208a0440123c81e20ed0730308145aa0d006683241840a4051026412408f0460228110048f906c035416a0a004c8220031e20e806c033c1920880438123a01700b505802a414c088d506082dc140099044021c031d00d5068033c1920a204c824812208a0440122980d5066032418a07d030813c09a00cd505202641180880428117601aa0b5054826412c08800c6c035416e0b504c822010e018a603300fa061027813408800cbc03e010007903a01a00ae038be03d41aa0b504001f40f206c02e00f3541920b5048822010baa0bc05c02d41640a401a4a015006802280e0060029002cd016807d03c80f00700350148052980cc036017009e04d0220032820fe07c02d810007903401840ae038d805b82d4132094044021c031c00cc04001b00c205c02c013c09a0440100032000fd07d03a81cc0d5066830814407cd806802d4140099048822010e0180087403541a00cd0648264110048e806b8340192099044021c091d00d806683241840b0051024812208a0440120021aa0d0066832418c0990440123f81d00b805302200fc028fd076034019a0c404601840ba055fd07d83bc1cc0e406102ec145f20f207883a81d20c20516b83541700b704c82501100188003f41f20ec06a82fc17809e04e024811407c,0x1a5219f9196f191918a8185217ee17a5174e16f81695163e15e71583152d14c9143f13e913ad1357130112b81289121811b41151108510140fa30f0c0e820e390d880d250cc20c6c0c090b720af40a9e0a3b09d8097409100892084907f3078f071e06ba063c05d9054204c4044703e4038102dd027a022401b4015100fb00980000))) else (if page < 24 then (if page < 23 then (0x2020f106f033c18c08e038813bf41ba0cd05d027812408ad5066829013208c04402178014209103080863009802c00e004001900a001e000fd07603841aa0b503e7c83d01c20dc06a8310128054cc04801b00b805002681240600110070016e012e07802b8100071028013c07c02f008c4012005002480c005e011006001e000c105f02e01400408003f41e80dc050024411c08803e0042f80fc04001f40f206c02e00d7f41f20f4076037018207ca403200d006102b8140092008003d2019006802c015c0a0049004001fe41920b7050026411008700c7c836018209904b02441100188801840a004f02080c005e0110060023e41e20d00648310132088024554045012405200a004c4012005002480c0040011002c441f80e004001f40d806102d814007802097044015c09002800f806002f013008002200ea083f01c008003e81b00c205b02800f00410007e83e41e80dc06c03081780b805482880f8078f0060024010007103401400820380180080022008e0060028413009001046013005702a80e006e02000c8022000fd07c83841aa0ab03e4001fa0f907603841aa0bc03e7883bc15c07e037d5404802280d005001c00bc05202601000440140080035801c007d03c81840b00500268083001420910208086800c0050820008203c01b80c00335e06f01f80be056027012c01f800a804802000d005002080e00600290100044018008c40588250110085e106a83341920c604c822009111042011006a02400c8030010005e106682c01400910440043e41e20e1068032418c0880247c83a01c20d00648318110048aa812805402280d003801780a4014008aa808a0148094014006f9064830817a0b8054828812408a014554088024011405001800bc04001100500232015009804802240110007c83c41d80c904881c2aa046013008a030812407003701a806402200abe03f010007d03a01b00b603cd806102e014e0a2050026412c0920450062aa044012008a030813c0600190088028011550220090045013c060020008803c014008a082a00700300148098048008cc05a705d028813c04101f80dc04540040010407803701a80c005e020aa808a0148044014009aa811804c02280b003801b80d4040019008802a300a104c01e40c203800c805001155011402900c802801355011400a0030013e41e40ea07483081520a2,0x1afe1a9a1a4419ee19b2194e18f71894180a177f170e16c4164615e2158c151b14aa144713e41366130312b7125311c8113010a510000f5c0f130ea20e4b0de70dab0cf70c860c4a0bd90b750ac40a880a2509b4095e08fb0898081807cc074f06c20679062205880524049a040d0380031c02a9023801ec015200e1009500560000) else (0x5801c0080030816c0b00500106602d3836c14403a011007b8018007d03081600aa05002080e0060020e006002000c205c02b814008203c01c00c0041aa0b8050026412c08800c6c030413209604a02200315502220a804501a007002f014802801155013808a03801200700290050027f41f40f406a833417807c8c02600aa04901c0080032005be05802bc1540a6048821c05d80098040016008203801a8064022005f906f03601ae0c605b82580add00b805782a4148088043c001fa0f907b035417009903c6683241840a9051025012408c04502162009003081340600200088022aa04a015008a01c00c005e0290088034014008ddc57f061028808402288024009e04d01800800220088003e41e40ea07303601840b805a82a4144078a003000fa07902080c0040019aa811804c02280b003801000640280110055c02bc1520a4044021c05140060010406e03501800bc0411105701b807c030017809801dfa0f207683981840a2a003000fa07902080e0060020d805c026412c08802a805400bb80d806b83541880ba04f027012809204501533c1920c205b82981440990490238114087bc03e010007903b01a00ae04901c5301e00cc03e818409a044008d54088024011404f02480c0040011005554045012402200a004c001fa0fa07c83981b80c205e02880f940060020008203501800a4041a00cf05002441180880438042980f006601f40c20500268110019d00c205c02a41440a004902441140880140043a01b00d5066832412208802444012004d02480c00400110045b82d41600a90530220051aa0c90588250110085f605f02e016e0a904c821c06ddc0be05802bc15209104380bbd01b80d806a833416a08502a61029c14409704902281094c06601b00b80500268124018005fd07d03d01b80a503e500180080030810407c03c008fc83701ae0d506202d4128054fa07703b01d60cf06682ef2f169c14403a011007be41e60dc06b83541880549a02d00e805501e00e006a005e106e035417809d04c8232000e106e036019e0a00307c03c010007903b01c40d806802c01400700308003c41dc0ec06482c00e1ae0d505c02dc14009904a0062e206c01e00d406002a0088017d01b80d806a83081700a205002641280920450150031ec0d706a830817c0b805b8288140099049022806c018,0x1aab1a4719ee196418cd1877182117a1172e16d8167416111594153114db147713fa139612fc12b0124c11b4115010c3106d10090fa50f5c0ef80e950dfe0d740d030c9f0c1f0bd30b550af10a8e0a1d0986092308bf0869082007bd075a06f706a1063005e70583052004ca047e042803c4036e03170280022901c6016200b10000)) else (if page < 25 then (0x3f81f20f4076037018207e03e5c02020fe07c83c018207e03401400617007f03f01e007e03881a00c20500184401fc0f906c03541820ba05b82c412008703f014003200cd806a83241840b705a82c414409904902280314009403f81800ae054010407003701800bc0520200047f03c41a207e0288047f81f20d906a81f80a2011fe07883a01b00d506802c411207e02601200700200067f03e41d00d806a834016207e0380144093fc0f907883a01b00d506802200fc0510240047f81e20e806c032411008703f0138091fc0a104c81f8043fc0f907b835c0fc036aa80f406a82f01700b504500a404a00a94044415006f03600f007003001780a404800c0047f03580fc06102c8067f81f20f407403601700b703f01e00ad1007f02400fc05001800bc0400089404401fc0b105781f80a00380100023f81aa0b103f01c40a2011a004401fc0d505a82c412007e03881400700200044001fc0ec06a83341780b503f01f3f41f20e106a8340140060be05c02dc16408f04380dbf816207e03080840332907f02c412007e03881840700350104401fc0c105882400fc0500105201fc0f407083601aa0c806202c412807e0340140098008003f6a381ff038010207e0388107b504a01840a8051024811406802100e006002f014808802400a0044001fc0ec070835416a07e03e55407f03841b00cf058824411007e0130094032008f405e02dc16a0a404a00d3f81aa0b5058824411008503f0144009c20dc06c034019e0cd058828011e0600267f03e41c20cd05a82c40fc07cfe07c838416a0b103f01740aa04db803f81e008003f014009e04d01800bee00f004001c40d805002780c005f3008402200e004802000c805802800c0040016680b403a0104070035012006400bb00d5066832418c0910440123f41f20f207303701aa0c206082880f950084034011006a0300148064018008002f8033018008003e81840a004d02201040700300100033a015e0a905002441100870140042520c0040010406a03001480833010806c02e014009a04401200500100058003e41e80d806b82dc1320789402a00d003701800a4048008f907403081820af054828812408a04400a3601aa0cf066832418c0880247c83d81e80e806c03040f1fa0f907a03a01b00c105c01e3e41e60d806b835418c09602b7a03401700b504a024411c08801a0042900c8034016009a0490088017d01820b50548250069d80e106a83341880910460133a01c20d70680324110087024554045006402200a004fe83e41d80e106e02f016a07c,0x1d1a1cb71c391bbb1afc1a6519b3196a1914186317d9174216c51689164015c0151b14d2145513e413661310126b11fa11a4114e1105108710230f570f3f0ef60e1b0db70d100cba0c3d0bb30b500ae00a6209f1095a08e908860809077f06ce065e05fa0570050c04a8041e03bb03650302029f022201be0175011200af00630000) else (0x55407f03c01c20d506203081620a2049024411208003f01e40e20380180022800fe07083541800b505881f80fa04500cff03d01aa0c005a82c412a07ea083f81c20d806a830016209804202000fc0790228053f81aa0c0058826012008404001f80f204401e0053f81c20d506202c412207e0267f035418a07e0228016520fe07083601aa09104201f80f20590120064028008fe07803541800b104c024010808003f01e4029fa0ec06a834019a0c40460133f81d80d506002d410207e03cff02c412207e0144001fc0f406e02c40fc07c8003f81e80ec06e02f00fc07cfe07c835416a0b103f5c01fc0f907a03c01b80c105881f80c2050024dc01e007d03881840a004901800a7f816207e01c80d40330107f03c01ba0d50668300101fc0dd06a81f80e206dfe07e83741aa07e0267f03b01b80cf06202300fc04c,0x9df08ea085f07fc074a06a6064305fa054804b1044e03eb03af035802f402ab021301a2015900f500ac00630000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1622 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11346 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004001000200200014000200040006020142020000000000000101000000000100
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11347 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11347 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11347 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11347 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11347 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11347 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11347 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11347 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11347 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11347 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11347 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11347 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11347 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11347 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11347 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11347 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11347 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11347 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11347 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11347 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11347 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11347 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11347 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11347 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11347 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 22, refAt (1600+i.val)<11347 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1622) : refAt i<11347 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11347, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1622) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11347, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1622
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cd036581b640db609b7062281bd417b609d3036081afc000206e70301800740dba0a5900ae8056c03b2081504068201c139e06e9036781b441666031703c9809b4164e02a30479400760c06000103738323c0dd606d70653804a40fe60c9703a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc003a08150406822f40dd206cf055381e4c03be026f04e7821dc1545001d8301800040dce0c8f037581b5c194e012903f98325c0fda07ef03a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc0d86007b00f0800740d9e0b0b05ef807dc029a026f05db8050c0dd203e901f58202407ce0caf852f81b52003b0001037381b5c0d86007b02258323c0dd60ca7009481fcc192e07ef03a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc101e09070599800720c07000103738323c0dd606d70653804a40fe60c9703f881fbc0e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf036f8113c166a06dd065781b0c00f6049304078241c17c2001d83d38273c1936094b028781da4003a01408249c1b9c0dae06c3003d81b740dbe06eb03f881fcc0e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf036782c2c096e026f013d81ba410120933025981b440a5e048f03768180c0eda0bc9045a80534164201d503708124c14220473044781444130206c8825bc1b040d7e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8606cf058581b7c0dae07f103f981d1c03ee0c57025b81ba409120809029781b440dda0b270658c054417910caf836f8113c0fe60c8f03758325c0dae07f103a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc102a080d0403822f4096a06e9036781b44154e048901378273c0a5e0c85038681c1c154606ed0151805440eda029b0656c051c18a700b3049642cd60dce07f3064781bac192e07ef03a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc14b2081504068201c0dd205ff036781b4404da01e305ab82c9c05460af50629429660dae06c3003d8079408a1012983f681fbc0252011501f4411460d8206bf036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c305dd81b5c0e8e0451040781ba404da0b4a8228c1b040d7e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d860bbb036b81b3c077b027900fbc2cd40e7a07410005c296401390001865381fcc191e06eb064b81b5c0fe206c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf00008142c001603bd03618247c111e08cd036e81b3c16ae027900918307c139e0b030228825dc09d2015900fb807fc0dbe02d7024480b8403d60c4684bbc1b3c02460279035f81b040d8a06c7036681b2c0db206db04db831140dea0bdb04e982d5c0d86074702928149c0dbe06ed038c8077419560977040481b4417e70bf305b6425de12ee06e88655c0a7c05460ca9801481c460e22086a860fc327c02b6015f036f82ace0a4a04e8848fc323c0dd606d701de81b0c0a1607f3064b81fb40fe20747036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f82acc0f4e09cf055781c0c0daa010b048f8203c1562040b037481eec06da0c5705bbc248412db007d05a54247e0dae0c8f03758142c0d9a06db036381b040fe207ed055981e9c155e06d5008581afc0d8a06cb036c826dc188a06f505ed8274c139e0c9f038381c0c0e1a03bd03a381b3c07b60aa300518239e04de00830374820240da103db836b8323c0dd6050b055781b54021607f3064b81d1c02a203db04048297c028e076d037681c3e0bda0b7481edc0544014e02a3036781b5c021606c3028581fc40fe60747037480f6c04de0c57001280a5400520af101cd81d0c0f260c85019180dd4028e06df03dd8296c118a0693814581b82077b050b03f681fc40e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf040a82034100e0393044a81ba40d9e06d101ba8289c1566026f009181b540f4e09cf05518297c010608e701aa803fc06d700f7018cc0b1c0dc9000b82858329c0fe60c8f03758325c0dae07ed03f881b140d8e06cd036581b640db609b7062281bd417b609d3036081afc024a000b05598273c0e060c9f018c82054101a0807065081ba40d9e06d100b2809bc09d20b27029380544195206ec818cc1afc0d8206c5036381b340d9606d9036d826dc188a06f505ed8274c0fe207ed064781bac0fe60c9706538002c156609cf064f81e9c0dae0125028581fbc0d86006f000e832a4129206ed03b48247c0a4e03e901f58218c103604e901ff81a4c07c9001d836181c1c0e06074700a880534004a002b062b800740dd206e1040781b3c15460279013d82af40db9000b836b81fb40fde0747036681b1c0d8206db04478225406d608cd000581b740d8603e90367801bc183e0ae28000c329c0fe60c8f03758325c0dae0747036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f81b24024a03bd00a780544029a096d037c8114416060b330000832940d86006f05bb8017c04620715038781b7400560319039e8028c0d9d0ca5840a832aa12db014f036b81b24024a06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf04e7832940e060c9f011b8141c00aa06dd00378056c194206c281dec1b24194e07f3064781bac192e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf065481bb416ea052702f680ef4139e0c9b064f8328402ca015b02748141c0db903bd8364832a40dda07f305ba817b4191e06eb036b80494194e0c9703f681fbc0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b040d7e06f9022882c0c16660001065581b0c1292076901f480fac077a096c8655c1ba40e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c1955) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d3036081afc102a080d040381ba40d9e06d1013682d5c164e02a3005480544032602dd000e81b7c166a0ca1025d81494089a07a704e781c9413c6074503a081c5c11e6014101278073c074206e1018e8263c113a06e5044a808640d920059016c8083408860184800ec1e4c03b608f28000c323c0dd606d70653804a40fe60c9703a381b140d8e) (ReplayFast.packedGroup 1 0xc5e0886024f825881222037306e704688061c0dca01b904ca81b8202bb07f3064781bac192e06d703a381b140d8e06cd036581b640db609b7062281bd417b6))))
def a0 : List (Nat × Nat) := [(0,0xfe07a03541800b505881f808a014), (5,0x6002a010006802080f00700300148090040008), (14,0xb803c00f20710268124082030), (148,0x3d016a0b104a01e4082039), (174,0x3f81aa0c005a82c412207e0248110070014), (220,0xa403f81b80cd064028013207e03781a00c0050024811001e008), (251,0xc0054024010006802801040700300148080022008), (295,0x7603841b80cd064831011804c), (395,0x7603841b80d5066832411804c), (396,0x1fc0d603f01e40ee037), (437,0x4d81fc0d605b01f80f203e01c00dc04c016), (478,0x1800a804802000f205002481040700300148080022008), (493,0x2520fe07083541880c005a82c415009904a024011008703f0060018008), (552,0x3f81800b104802000fc0790280124070020), (585,0x3f81f00e006a83101800b1054024010007e0260120070014), (603,0x3f81aa0c906203001620a804802000fc0790340130070020), (841,0x1fc0ef06701f80e206f), (903,0x3f41e20ec070835416a07c), (904,0x9402a00d0038014803c010007), (1139,0x7f02c40fc07903480dc052027), (1167,0x7f03841aa0c005a82c413209404401f808a018), (1206,0xf0060028412008003881a00a004101c00c0022008), (1211,0x7f03841ba0d505882a012007e03c8124082007), (1324,0x1fc0c0058824010007e03c8184092038), (1369,0x7a03841b00d50668310128054), (1434,0x1fc0e006a83341800b505881f8092038), (1467,0xf006002e01520a6050824011008003c81c40a004101c00c0022008), (1529,0x2aa02a012008a034014009203801800bc0520110060028010007), (1551,0x1fc0f407083601aa09403f012408a005), (1577,0x12903781b007e03c01800bc04800c), (1618,0x7f03841aa0c4058824411208003f01e4070008), (1620,0x12808802a012006802800e00600290088030010007), (1621,0xb882a012006802800e00600290088030010007), (1622,0x140094830010006f036010407803801800bc04800c), (1623,0x1fc0b605701f808203f), (1624,0x9483000fa07902080e0060020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa700a6805660146008b839d8252200070719036081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b3c161606f9058180004191e06eb036b8329c025207f3064b81d1c000606dd00ee8056406260a590228805740dce006f003e81b240a160b83015a80ffc0f5606d5048f8022c10d600a700c9800a40927071300c340c4e0d9e07470366826dc0d8e06c1036581b140d7e06db036c82054100e06e903688007405460c4080aec05740dad02b5836081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e981be4160606d70599813a4065e015d84bb829640dcd015980ac8088c01cb0201006cc24f403010003836081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b3c161606f9058181b5c0fda07f103a382bec111e08bd0364801bc09250001864781bac0dae0ca7009481fcc192e0747036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f8000402ba06dd015a8036401ca06cf018981be417520b030447822f4000606c90361801bc0e32049380fb8315c0dd2080903688310407e3000d01bbc029c00550313836781b740fe60c8f03758325c0dae0747036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f81e9c139e071d016482c2c160a06c3036482054100e050f037481b4418ee0793036a8297c01060313037d8287405460151014a8050c09920b3b054a40b260e4a09e3004e4039601b202b500ae81b74191e06eb036b8329c025207f3064b81fbc0e8e06cd036381b040db6080f04068241c0dd206c305d48315c0f260c9b014a8143c1296040b015381da402820949003e80db201b302b500ae81b7400020ca703f98323c0dd60c97036b81fbc0e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf006c8203c101a0907037481b0c0e320ba903d38273c1936050f04a58102c0ed20727049080ebc0f7606d501bb82ac4180609e5059c40366056a015d036e8323c0dd606d70653804a40fe60c9703f681fbc0e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf0367809bc0dd20815040481b0c0da20b0b038c8124c0dce050702b680fa407e20c6303b4803640e2a06d5043b801bc1292014f00a88053402aa00a3001582f6401ca00850044800540dc202c904e682f0c17a50877836681b1c0d8206db063b81b220e2b0a5f004182c44028d056d815a81b0c0e3206c1035f81b140d8e06cd036581b640db609b7062281bd417b609d3036782c2c02ba06dd00008323c0dd606d70653804a40fda07f103a3815b40daa041f00418223c14ea09cf03928278c0145056d836081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b3c0d860b0b00008323c0dd606d70653804a40fe60c9703f681fbc0e8e03ff01f381b2407d6006f039181da4176e0ca300a7805440df2005f005181c5416050493836081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b3c0d860b0b036881b5c0fda07ef03a38078400f60c5b005380534176e0c7501f480fac07ce06d4815ac05740dba0c8f037581b5c194e012903f98325c0dbe0317022180ad40ada06cf0249809bc102a06e882b6c1b74088607f3064781bac192e07f1036681b1c0d8206db040782034120e0be102b681ba40f4e0c9b01378143c0816060384b182472056b015d036e81b7c062e06e7064781bac0dae0ca7009481fcc192e07f103f781d1c0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b040d7e02b50301801ec16160c03036781b24120e0be102878252c081607a7055781da414de0141054e81b920c0706dd036f80c5c0dce044303f98323c0dd60c97036b81fc40e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf036182054101a08bd025a81ba40d9e0aa7024482c140f4e052f029881b240dda050f057681db4152a045b022e80e540dc206e50170c074c17f102b5836e81b7c062e06e7022181fcc191e06eb064b81b5c0fe207470366826dc0d8e06c1036581b140d7e06db036c80ad40d86081504068201c117a04b5037481b3c0da20aa70244831040f4e0c85029780a8c02a2029b037680a5403820bc9037082de4176902b5836e81b7c088607f103f981d1c0d9a09b7036381b040d9606c5035f81b6c0db202b5040a82034100e04b5037481b3c0da20489062b83104190a0876815ac1b740dbe0317037381b5c00f6044303a38124c101e06e9062b82d2a02bb0001064781bac0dae0ca7009481fcc192e07f103a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc02ba06c3052c82eec0dce02b504048203c0da206cf013c831040c0606df025c814940912044d04e781c5c05c10603805382eec0e3201dd05b6827341606079d0170c1c9413c502b5864781bac0fe60c97036b8329c0252000100ae829640dce06c1035f81b140d8e06cd036581b640db609b7062281bd417b609d3036182eec0e8e06e901368315c1696006f003e81b240a1602b503c9800740e32029f015180aa4055600290170806840a520603011182e0c081606cf004e81ae619560b248301c1b24191e06eb0374809b40e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf00c08063417160c77044781c4c0daa037504e680b1c09770355037240b860d92050b036081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e982eec0a4a04bb011181ae4030102b5864781bac0fe60c97036b8329c0252000100ae829640dce06c303a381ba404da0c57036081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e982eec1696006f03648142c00fa07ef036f81494062e04bb01118060405520193017080a5405ae073f015a8252c013a06ce825dc1b240d8a06c7036681b2c0db206db04db831140dea0bdb04e981b040d7e0ba305c18273c081603ff038b81b3c0daa072504f183062062f052503f881fcc062d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f103a380c5c0dce007b025b809bc0dd20809049981b440a5e000d037682f2402a2014d05ee800aa000706c1035f81b140d8e06cd036581b640db609b7062281bd417b609d3036782c2c0df20b0300008323c0dd606d70653804a40fe60c9703f681fc40e8e07190001809e404de06dd037482bec102a0809044781b440d9200850006801bc0056) (ReplayFast.packedGroup 1 0xad60dbe06c1035f81b140d8e06cd036581b640db609b7062281bd417b609d3036782c2c0dae))))
def a1 : List (Nat × Nat) := [(0,0x7f03d01aa0c005a82c40fc014), (1,0x3f81e80d506002d41620a804281f809a011), (69,0xa0030010004101c0094032011), (108,0x7c032010007903a01a00b00500248110070008), (114,0x1f00d506402000f206802c01540a004902200e002a008), (172,0x140094030015008002080e00600290130064022008), (174,0xfe06e83541800b1054024010007e03c8124070007), (346,0x3f81aa0c906203001620a804802000fc07902600e0022007), (356,0x2a010806802200e006002900a0030010005), (368,0xe006002000e206102e015c09e04101e00e0060020), (393,0x7f02c415009103f01e40d004d0248104070008), (395,0x1c20d5066832416204c), (443,0x9482400600200088038018008), (504,0x12904800c005e0200088030010007), (585,0x14806401a00a0049022003c010007), (605,0x1fc09904b821c0fc056), (769,0x1d00d806483101700a9044021c090028), (860,0x15502e20a804802280d005001c00c00520250088030014008), (906,0x1fc0c005702a010004101e00e006e03001780a4048008), (1083,0xfe06c03541920b705a82c40fc018)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74703648101c0682050f044780fa406da08db01cc8029c18b50003836081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e9820440d86080b036782c2c102606e901378315c100a06d103a3804ac164e02a3005380a5418920793062681b7c062e06e68000c323c0dd607f303a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc0dae0c970653804a400020003040782034100606e903618315c002e06dd048382ea40f4e09cf037f81c14007a06c90017801bc064a0025036a8053400970a5f0474400f60dfe080d0407804a40fde074702878252c0816002f01b880db40f760b76800bc203c0dd2080d03618315c0fe60c8f03758325c0dae06cd036381b040db60a59022881b9c00de007d03648102c119a09828001c0004191e06eb036b8329c025207f3064b81fb40fde0747036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f81b3c000607a704e781c240dfe0705000b81b7404f2009d00a880ad40daa003d001780fa4083e004b01ef8050c100e0a5e801ec323c0dd607f3064b81b740d9e0279037f81c240e8e009d016e81b54058e06e500a881b5c0d9a06c7036081b6c0d920355001e813f4100e0895052f823dc167608e8801ec1b24191e06eb03f98325c0dba06cf013c81bfc0e120747004e80b740daa02c7037280d540e0a070b01518029c02a20193006d806ac0df606d7036281b640d860a5901ef801b400fa06e70285823dc0f6604b700fc800f402f204c3036f80774030e03db00bb81dd409d103db83a381b0c0dba06df00ee800a412e2001300d281b440f2603da8274c1b940db206e100bb814f40f0e0a5c8261c1b9c0a16052504c480fac0dc104b7837381b7418160181036f807440a4a0989037040b1e058e0bc081f5c1b0c0dba074700e8800a4002601b903688202415e206e8806dc323c0dd606dd013c81fcc192e06d703a381da4176e00db00a380b5c14be02290403820240dce06c303748007407360c57036f800a415e2052500dc40ad6191e06eb036b8329c02520001035f81b040d8a06c7036681b2c0db206db04db831140dea0bdb04e98000c139e06ff038481d1c0d9e0017036e809e4013a070503d380ad4062606df059a80c94005e06c9044a80d460a160aae8192c1fb40fde0c3a815ac1fcc191e06eb064b81b5c0d860a59037380c9400de007d036480ffc06a6050b01b94005e000206bf036081b140d8e06cd036581b640db609b7062281bd417b609d300018273c0e0a06ff038481e9c191e06eb036b8329c025207f3064b81fb40fde02b503618005c0dce007b01ef81b5406a2050f028881b2417d20c3a81efc1b0c0dae074701ef8029c02a2002500a18315c07b60a5e800bc00040d7e06c1036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a6000304e781bfc0e1206cf064781bac0dae0ca7009481fcc192e0747028380d440daa03df01518005c098604bf025881ba40dbe03e78137824a207bf06cf03a38028c11ce009c81edc20240dd1035180008329c0fda07ef043b800bc18750017864781bac0fe60c97036b8329c025206cd036d81b1c0d82000303d3800040d7e06c5036581b64136e0c45037a82f6c13a609cf038481bfc0e0a02b5036180c9400de007d03648223c00f600168192c0544014e06c3036b8323c0dd607f303a38009417920c57037681c3c0dd1001780538323c0dd607f3064b81b5c194e0129036681b6c0d8e06c1000181e9c000206bf036281b2c0db209b7062281bd417b609d304e781c240dfe0705015a81b0c0e8e0325007c801bc002e06c8807cc2c4c0055001783a381b5c0d9a06db036381b04000607a7000081afc0d8a06cb036c826dc188a06f505ed8274c139e06ff03828323c0dd607f3064b8329c02520709015a8141c014e001703f881fbc130a0151036181b3c0de609b104d68270c139609d101ed82abc11ee0a2d022181b5406a207bd03dd81b940dbe00ff01f382f6414b600f90034801b4028e07c904ea81d9c17f9001783618005c096d032583f881fbc130a00a702838323c0dd607f3064b81b5c194e0129036681b6c0d8e06c1000181e9c000206bf036281b2c0db209b7062281bd417b609d304e781c240dfe0705015a81b0c0d9e074703708116c01fe03eb01ef80c94096f07b50015801bc11ee06c881f5c1b340db606c703608000c0f4e045b028381fcc191e06eb064b80f9c0dca053d02aa8154c0a4e0583030240f9e191e06eb0367803fc05ba07f3064b81b5c194e0129036681b6c0d8e06c1000181e9c000206bf036281b2c0db209b7062281bd417b609d304e781c240dfe0705015a81fb40fde0aab006d80fa407d603e7036a8107c058e02d900288086407b60a110223816040933083702b740f7e0dc2045b036381b0409320959029d814fc0dca00f903e4403fe04f2027b0508403e605ba00ff037581b5c025207ed03f782aac01b603e901f580f9c07be06d5020f80b1c05b20051047b80d5c0f760a5b007c40ad60d9e07470366826dc0d8e06c1036581b140d7e06db036c82054100e08bd037481b4404de0c4101518054404460793014a80a6c099201c900ef80a340dc206e7018e8116c093202b5062b82272056b06d703a382cec0a92054305e48324a0447015101518201c0da20815037481b5c0fe207f303a381b7c096a03170221812240dce052f064281bb40536076d04968080601660a368001c0004191e06eb036b8329c025207ed03f881b340d8e06c1036d8000c0d860201036e822f415f50201864781bac0d9e08150374809bc0df207f3064b81b5c0fda07f1036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f82d5c062606df046381134194a0b348001c1b040d7e06c5036381b340d9606d9036d826dc188a06f505ed8274c0df20b03036780004191e06eb036b8329c025207f3064b81fb40fe20b0b000181b7c118e044d019780ad40dba0b1f013c82cd402ba050b0244813a403d602230100824f4188d) (ReplayFast.packedGroup 2 0x26f062b820140da20747009582c9c054600a7014a83124190a079106268324c0dda05ef03734005e0fe60c8f037580004102606e9001e8000c002d003d817f80bd406060c3f03734005e0d8206bf036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a60001040881b0c101606cf05858323c0dd608130374809bc18ae0805036881fb40fde))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x88b036f8324c0dda06e102f7823140dce044f01148060201b706c1035f81b140d8e06cd036581b640db609b7062281bd417b609d3040881b0c101606cf05858204c0dd2) (ReplayFast.packedGroup 0 0x4a60f22))))
def a2 : List (Nat × Nat) := [(0,0x3f81e80d506002d416207e), (1,0xfe06a83241820b104001f80f2019), (11,0x3f81e80d506482d416207e), (30,0x7f03b01aa0b504081f80f2071), (37,0x14007f030015c08002080e006e020), (109,0xfe07a03541820b104001f80f2019), (124,0x1550220090045013c0600200088030014008), (127,0x6a83401920c604401e40d2029), (148,0xa403f81e80ec06e03541900c105882300fc07903881bc0da0680280130092008), (256,0x2800c0037818408203c01c00c005e02b), (273,0x2520fe06a83241800b104882000fc06802600e004800c), (355,0x17807c02000f206802b8124070037), (402,0x1e80b705a82c4128034), (424,0x70835416e0b504c822010e018), (493,0x29814808803f81980c805882400fc0680278110018008), (499,0x17007802000f20710280134060029), (501,0x5c029011007f037019a0c8058828013209004001f80d00600278110018008), (588,0x3e01e00ef0748390150068), (609,0x5c029011007f035c1aa0cd06402c414009904802000fc0680300110018008)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x541024882274005e062d010d818fc0c52089503d78184401ba00e300c28185400b20613015e80ae40562020d01048192410e6064b031a803540c1203e101f1817640c9d004983738132c05ba01930075802a40546081503748315c000206d3040881b5c0ed2080d0367804440e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf000b81b740462001d00e781b7c194206e1029281134089e098f03d38273c030a06e5018e800bc113a0aa1044a81bb400b20c51010680b62002f06e70265820540dd20c57040881b5c000206d3040681b3c022207f1036681b1c0d8206db045e80ce4007a031300e48005c0dc1003d818b81b7a002f06e7028381b1c0d8206db0366822f4000206d3040881b5c0ed2080d0367804440fda07f1018e81e9c15f604490550811c40dda0495029381552000307f303a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc191e06eb0000816c40b5a034f03768005c0dae0c9703b6800f4024a013d00fc81b3c049a0815040381ba40da2079101378048c164e06dd01518054405ba08bd014d80a5417aa0945016b82ea403820075005d808dc009206e10373830f41939024d801e804f4191e06eb000b81b5c024a000102d681bb40eda07f3064b81b0c1292006f00a880534049a06d104048316418ae06e88126c323c0dd6003d03f98005c192e01f90367800040b6206d70092816b40dda076d03618252405be08d9036e8053402a2006f009e81fc40e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf062082f7418b6026f013d803e4005606e9037080034098e09cd05818116c0e4a0a110051802b413ea0795036f824cc09ba0c6e80fcc00f4027a0c8f03758005c0dae01250000816b40dda076d03f98325c0e8e080f04068200c0dd206c303688315c1292006f00bcc053418b5013d836281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f82c141806013c8091c236404f200f5816e82c9a007b000102d681bb4002e06d703b681fcc191e06eb064b816c40e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf0364800f4102a0809040781b0c0da206cf05858048c02f206dd013c82964164e00f503738054405ba01d100ee80504155606e1036f801f40dca052504ca405e6002e06d7064781bac007a080f03678048c0d8206bf036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a60815036182c2c101206d10364800040b5a06ed03b681fcc192e034f03a38143c111e0ba9043b8273c0daa0725038a403d60dae06eb03678048c0d8206bf036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c3058581b440d920b2700fb8054405ba007d00a380b6c15560a5f009b82b740dca06d501ff82e02007b06c903f98323c0dd60017064b81b5c000205ad037681d1c0dd2079100bc800f4052a08f3007a8143c0db9003d801e81b9c002e06d703a38323c0dd6000102d681bb40fe60c970374805e403f206cf040681b0c00f60803036881b240eda06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf014f80a9c16420af905dd81b540dba02198287831da03f3079103b6816c404de0123014a825ec054e02f300a08093415510179801e81b9c0dd206c90000816bc191e0c5700f18077c03de06c3036e828840dbe080d028782ebc151a00f50094c20ec0add003d837481b240d9a06c7036081b6c0a16003d062b81b0c112a0393026582a540f4e06f9061c400f60dd206c90285803d40d8a06c7036681b2c0db206db04db831140dea0bdb04e981b040d7e003d009481b7417760b57009ec32540d8501298000816b40dda06e903c881fcc191e06eb000b8325c0dae076d02d881d1c0d92050b007a80a5405e602eb0153800f4069e05af03f181b140d8e06cd036581b640db609b7062281bd417b609d3036081afc111e0c7705d48247c0daa09cf008581bf40e0208e300a3827cc13fa0799016281d840262010f83c58281a01eb06c9000080d3c191e06eb03f681b340d8e06c1036d809b404de0271036e81b3c111e040b055882ea4174203ca801ec1b240a16000102d681bb40dd20791000b81b5c0eda07f3064781bac192e034f02d881d1c0d9a06c7036081b6c052a029f0153803d4007a088f063b80db40daa039301cd8042c18a900f5837480a54054e02a3036b81bac0822040b01ff8238c028e06cf036a803d410d5003d864781bac0dba02a90171800f4043206e503648142c0d9a06c7036081b6c021e06c301c982232021f06c903f98323c0dd60017064b81b5c0002034f006d80db415060331003e81b5402160450806dc0a8c0e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf046680cbc0d9e0123004e81cf40d71003d836e81b240fe60c8f03758005c192e06d7000080d3c0b6206cd036381b040db602d700c08048c123e08cd03674005e000205ad037680d3c191e06eb03f981d1c0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b040d7e081104028204c101606c3036881ba40d9e0c57001e81e4404de0b0b014a80a7c054602a90624831041412012b008781b240daa039905c381b94002e050b043b8289c06e606dd03d78086416c209cc800bc2044102606e903618315c191e06eb040581b3c04de07f3001e81d1c000205ad037681e44052a029f062481b640db606bf036281b2c0d8206c704db81b34100a06d1062281bd417b609d3058580a8c1882012b036480e641412034f008781b54170e06e503f781fb411b603ef009e80aa40fe206e703038085416d603f305fb80dcc111e04df026e81b7410ea0b63037082c0c18160c808000c323c0dd607ed03f881fbc0fe60747036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f8000410220813040581b0c0dd206cf062b809bc1616003d000b81b7401b606c9020380d0407d208db01518064c052a0af103c9832140251) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x651032181b540c3e06e70265818cc0c8201930054820540dd20c5703078185c0c420769040381b4414560625030d818640c8e060b030e81fc40fe606c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf0329818ac0dba01db031781b7c19420525047f81134089e063d02468263c0aaa0c3703d38273c0c4e0479023d818e40dca) (ReplayFast.packedGroup 0 0x598505818dc0c76))))
def a3 : List (Nat × Nat) := [(0,0xfe06a82d416207e), (11,0x13407f03541920b105002440fc07903401800a2008), (30,0x3f81c20d506482c40fc04c), (36,0x2520fe06a82c414009104001f80f20680300144032008), (44,0x10007e03dc1ce0df063826812907f03f01b00d506783201800b405882a014009103f01f40d406803301800a204101d00e006c0350148090032008), (109,0xb883f816209904481f80f20680280104022008), (122,0xaa817905402280d003801780a4014008), (135,0x2a80f6072033019008403a01700ac04400a), (145,0xaa80f8054022810007903a012407002f0148064014008), (148,0x3e01e00e9072031c150068), (158,0xfe05881f8032009), (188,0x14107f02400fc05001800bc040008), (268,0x3541920c205b82d41620a204c8248114018)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x111000b81b0c00de06c90289801f40d8a06c7036681b2c0db206db04db831140dea0bdb04e981b040d7e0131036a81014158e088f036e809cc164e00bf03d3827340f520085000680dcc170e0359037280b6e02e209ee805fc1b040d7e06c5036381b340d9606d9036d826dc188a06f505ed8274c04e60b27005380a8c0d92001703618315c0fe207f303a381bec0f3a0353058180dcc0e2e0345001480b24002600bf064f8056c0dc2029d036f83214118902d9836181b140d8e06cd036581b640db609b7062281bd417b609d3036081afc02a2014d06208028c17ba002901398021401060089000a8004c0dba09cd036a80b5e178606e08162c00040da6072300888005c0d86006f03648144c00fa076903a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc1016080301e080efc07860ac705fb80db40daa0345019f8297c010607a704e78051c0f7a071700a882794014a0c9f01398222203ff00170361802ec00de06c90289801f418ae0001036981da40e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf03678203c10160803020c8233406da0ac705fb80d14067e06d503d38273c02020a5f03dd81c9c0e2e0147048e80a9c02aa09e502b58037401c6077f00ff80a5415e205a703cb81e340f220287015ec2814058100bb800b81b0c18ae0001036981d1c029606d1062d802ec029a0813040782edc0d9d014b83a38200c100a06cf008882edc02a2014d062c402ee002e06c3062b800040da6076903a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc18b6029f00a682c340daa014b03678202c0806014100a283224026e06c90466802ec057a0ba701d7824740ad605c102de80a54190a0791064940af60d920513000b81b0c0fda07f1036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f81e9c139a0a75019f800340dba096901b881b94056b0359014dc05c413e100bb857f802ec123a024d82b582bc202970747000b81b0c18ae0c5b00a68029c053e0001036981da40d9a09b7036381b040d9606c5035f81b6c0db20111039182edc0296080b021e810e4188200a30139809dc017606dd014b814340f22023782e3808360b3a06ec800bc00040da60747036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f82054101a0807040881ba40d9e06d1036b804440e46001700f782edc054e015106208028c04e6026f013b802140dba06eb04e6822f40a1a0a4b05d781b840dbe01c90618407be102206d7040a8067e0dd207ef03f980c04061a02fb018481bac0dda0b430373400860b3a05da800bc00040da60811036b81da4101a06cf039180444100e06d1040a81ba40e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf059d8005c00420c410051809cc04ee0085036e82734160608bd00f78292c175e06e1036f81c74041a030900cf813040dcd020d837481e4c0dae0c310153827cc038300ab00a340086002e0811036b82cec000206d303b4820340d9e072300888201c0da20815037481d1c0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b040d7e02a300e080cd400de032f0010801ec033e06c9037381c540a1606d505638289c0dd60345019f809bc139e0295016481e4c193e0ca080e0c0a8c002e0811036b82cec100e06d1040681b3c102a06e903a3807040652032d0106807e404e606dd0111c12ac096a06e1061881b7a041b0301018680bec061206eb037681b9c0b3a052705b4407e60dd20295057881e4c051206df025281b82038302a3000b820440dae0b3b040381b44101a06cf040a81ba4000206d303f881fcc0e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf00cf807040dba0273014a82bc40e8a0793064280a240dbe06e1046281134089e07a704e783094063a06c9044a82272038308150374820440dae0b3b00cf80a8c101a06cf00f7807e404e601c080cfc0c24033d01f98151800040da6080d036781c8c102206d70088820540dd20747014a81d140f26022280f7c143c0a0e06c9003a81b9a038307f1040881b5c167606c7036081b6c0d9a08bd019c8201c0da2080d0367820540dd207ed03a3828fc04ee01c103d3829d40d92007503738067c1252003c80e0c1b1c0d8206db0366822f40dd2031d03dc81b8418520289036f801260f260298800bc20440dae0b3b000081b4c101a06cf039180444100e06d1040a81ba40e8e0c57002480544002d0049836781b140d8e06cd036581b640db609b7062281bd417b609d3036081afc188200a30139809bc04ee0085036e81bac139a08bd02648143414790017840a81ba418ae0811036b82cec0fda07f1036681b1c0d8206db0075801240d920895000b8078c03be01ef036e81b7c01670ac1019c4005e0db606c7036681b040d920895040a81ba418ae00010369820440dae0769040681b3c0e460111040381b440fe2074703738132c0a1600b3019c8067c0e2a06d5051382b1c067e06eb03d38005c063a06dd00e781b82033f019f037340126102206d7059d820540dd20067003a801ac0dce04cb00248067e060202fb03758035618a206ec8024c20540dd2080d03678315c0dce04cb0059800040da60811036b81da40222074700248051a016706cd036381b040db60273013b81b7400b308bd0283828fa00930811036b8201c0da201370311804bc0e8e00010369820340d9e0111039181da40e2a06d5032a81b9c099602ef007580a8c102a06e9062b81fb40fe207ef036d81b64136e0c45037a81bcc136209ad04e181b140d8e06cd036582f6c13a606c1035f8272c13a20049032681bac18a20509037681e44053601c1014680a1c050a00b3005f818c40dc2064504968183400b208bd001e80ce40e3a019f01908273c05d20afb049880ae4056200e304ea821cc17fa00d500c2c0f840f9100598075820440dae00010369820340d9e01110391801640dd9) (ReplayFast.packedGroup 2 0x7d062b800040da6076903f681fc40e8e06cd036381b040db601ff008881c8c058a02d9005f8051c100a0813021e810e4019e0273013b81b740b8e088f053a82fdc122a07a70171c139c147100cf837381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc164e02a3006780a5416de0c85016fc2e340dc100bf8162800040da6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1ad04fa80a5c0052078900ff800ec0e16037503de82cc4142201a5025380b16036a06e080ffc037401c6079700688281a017f00170361802ec00de06c90289801ec0dce) (ReplayFast.packedGroup 0 0xb660fc6074701538053402aa))))
def a4 : List (Nat × Nat) := [(11,0x1fc0d505882440fc008), (16,0x8003f41f20ec06e035417807c), (36,0xb803c00e206e034014009a030), (44,0xe807083541a00c906102881400920488228090010), (89,0x6a834019a0c906102901440a004c824812208c0450220090010), (93,0x3f81f20d505882000fc0780388104040008), (95,0x3f81f20d505882000fc078038810405e008), (103,0x10007f03c01b00d505702a014008003f01c40d006002800f807003001780a4022008), (106,0xfe07c83841aa0d005001f80f8060), (165,0x1fc0b105782000fc05002080d4040008), (194,0x6d02dc16609e04e0248114033), (207,0x3f81e00d505882040fc041), (224,0x2800c0040010407803801800bc056027), (247,0x1fc0d5058824410207e), (252,0x5c01fc0f0068824410007e034014006002f), (255,0x13405a02a80d4066032010807803801b80d405c02b012008802800a), (262,0x1fc0f907a83540fc07c), (273,0x5c01fc0f0068832412208003f014006002f), (283,0x2000fe07c83a01b00d505c01f80f8078), (294,0x17007c83c01d20a904001c40dc050), (333,0x111043015c09202600b0038010007), (346,0x44416e09904b82180ae0490130038010007), (350,0x3d00f807803a81c80d40660320150084022), (354,0x1fc0ce03f01bc09600f), (363,0xfe064830816e0a6051026412408e045021c0fc04e), (364,0x2820fe07803a01c20d806a83241680b1050026412008804382000fc07103601980c8050026812008403c01c00dc06a02e01200880300110060028010005), (365,0x129043015c09202600b0038010007), (367,0x10007f03841b80d805001f80c004e), (369,0x1ea0e806c035419209704a822010e048)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x769000781ba4101e06cf008881c8c0e8e00cf004e803ac002e06c30409805440282007b03738052c01b601ab038580b740a4a0529029381b7c122e0795037640b760e8e000103698003c0dd2080f036781c8c101206d1040981da402220715036a8005c0d8600cf004e80544129206c900a0801ec0dce050b003e81b040d7e06c5036381b340d9606d9036d826dc188a06f505ed8274c0dee09cd01a9803ac0296003b01b98101406ea088f038581c5c028e012f0036801a405de02dd00d58064c014e02a303f881fbc0de609b104d68270c139609d105c782754172a0bfd04e08251c0de209bd0174817b40dda02b3055582c640dca0795026181b7a05d306e702a882e34097203db03704052e000206d3040781b3c0e460aa1006e81bb4056e052702f68324a01b7000103698003c0dd2080f0367804440ed2001703618204c0e46074700678027402a2094903648050400f606e70285801f401d60809036881c540daa06cd036381b040db606dd005f8223c097e0587051381544068a0527055081bb2019f000103698003c0dd2080f036781c8c0222080903688204c0ed20017036181d1c0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b040d7e027b013c802fc0d92094900a88055401460085058182fa4005e0a34805fc1b740e8e000103698003c0dd2080f036781c8c101206d1040981da402220715036a8005c0d8607ed03f881b140d8e06cd036581b640db609b7062281bd417b609d3036081afc111e0a7502878246c0f4e09cf036f82af40e2e06e100098072c0052014d00a08252400fa007b051381b9c068a04bf04f580066089604688007c00040da60769000b81b0c0e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf062b800640dd60115005f801f400de007b036481b9c0a1600cf000781b3c101e0803046681b44029609cd05818036c12fa0727038b809b40daa06dd052f800f4028e0793015380b66029a029704fa806e6016e002880a5c1b0c18ae07ed03f881d1c0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b040d7e06f704e7829d416f606dd036f800740e32029f05b64036e001e06cf040181b440db606c7000b81b0c000206d3062b800640dd600bf003781b240d9a06c104668203c019e007b03738142c00fa011503b481fc40fe60747036281b2c0db209b7062281bd417b609d3035f827341606097d038b81b5414be014701538054c029a0195017880a5415e20b6f00148036c0f2606e1036f800f4118a06dd0227806e2001f00170361800040da60c57000c81bac017e007b0373801bc0d92050b003e804540e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf0391809bc001e08db00528200c078206d100428020c139a013b84be81b52001f00190375809bc000206d303918033c002e06c3062b802fc00f606e7003781b2400da0069003e804540ed207f103f781fcc0e8e06db036c826dc188a06f50379826c4135a09c3036281b1c0d9a06cb05ed8274c0d8206bf04e582744054600a7007580544032602ef00a38036c171e09d5009d81634052a0af1030281d140f260791001481b7c007a06dd00dc8113c091608c50370806d4001e0b0303858037401c602b703af82fbc17fa084b0493404ee000206d3037380bbc01b6019300758029c0546026f03918142c002e06c3062b81d1c0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b040d7e055105c68163c0dc2029503a281e4c0f220029036f800f41926000f01f580adc15920b02806dc14a40a4e0c8505b381bb2019f00170361800040da60c57000c81bac017e007b0373801bc0d92050b003e804540e8e080504098202c087a013b036881b3c04de00ce805fc04540ed2074700a581b4418b600a700a680504101606cf01378236a0033001703618315c000206d303b481d1c00320115005f8036c0d9e080f04058200c0da202d900bcc05e4028102d9836681b1c0d8206db003e801bc0d920513020c8233417ee036d056380cfc0daa07a7052f81eec028e09210096c0a9c052900db805f800040da60019008a8005c0d860c5703a3809bc025a06e7028480b6400fa006f01748036c052a080f02c68163c11b60c5102a880bbc0dda06bb05b34036e0d920001036981c8c022a0769000b81b0c0e8e06cd036381b040db602a301538036c013a014705638200c195d02e9800b81b0c00fa000103698315c025a074704028204c1016043d009d8033c0da102d983a38052c0da20c5b014f80534052a081305db404b60e4606c303a3801ec1896009d04078202c169500bf800081b4c00320115000b81b0c18ae07f3064281e440dda059d063f8324c133a05e7005dc01ec0dcd0019800b81b0c18ae0001036981fbc0fe60747005d801ec0dce00bf036882024100606cf008881c8c0032009d015180a54190a079103768167412490019800081b4c017e06d1040181b3c0e460111040282024002e06c3005d801bc0d920513003d81b9c00da0069003e8315c0ed207ed03f181fc40e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf0139809dc04d60267036e8223c14ea003d056381e9c139e0793038e81b540df602d900a3804cc025a02e901ba80d14065202970196803ac01ce09f70051800a40f12008d0191827fc14b6028b000c40cb60e4600e300778028c125a078900ff40ca60e4602a3015280c860146031380778038a05d306bf036081b140d8e06cd036581b640db609b7062281bd417b609d303f881fb40dba088f053a8273c007a071d03c981e9c000206d303688200c0d9e0723040481f8c0e8e07b503de81eec113e0b310508811b4094e044b037080a2c052e02ab04f980684034a077100cbc065c140502d9835f81b040d8a06c7036681b2c0db206db04db831140dea0bdb04e981b240fe207ed036e8223c14ea09cf001e81c740f2607a7000081b4c0da20803036781c8c1012001703618315c05b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcf83a3800040da6000f03748203c0d9e0723040481b4410260769008881c540daa0017036181fc40fe606c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf006780274014e00eb00a8805041292007d003d81b240dce050b006d8052c05ba034504e782c0c144e07ab00ae80ba4125e06de8174c07740e320b6c816ec00040da6) (ReplayFast.packedGroup 0 0xdb828980cfc06e6036d05c380d64111e06e504f7805c40db9))))
def a5 : List (Nat × Nat) := [(7,0x7f035416208003f01c4082008), (12,0x7403601aa0d00648220090045), (93,0x1fc0e003f0104042011), (95,0x1fc0e806a82c413208003f0120082008), (103,0x7f035416208003f01e4082008), (109,0x9483f81f20d506102e016e0a2050026412408a04302140fc02600c0038010007), (150,0xa083c010007103601a00a0030), (157,0x1fc0d8054828013208804381f806c018), (165,0x4d01fc0f1070835416207e03c80f0070014), (188,0xfe060024010007e028010407803801800bc040008), (203,0xaa02d013c09a04b01d00b805602200f007002400a), (220,0x220090037814006002f0158044018008), (364,0x5c02820f004802000e206c02800f006002f0120044018008), (372,0x88024009a04901800bc022007), (393,0x2680b401f80f007003701a809c048014), (400,0x26812805a02a007e03c01c00dc06a0300148090028008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a3015483124130e0c19004f81b54010a09cd058181e740e2e00290009802b40dc20375047c8046c02e209dd00c081b240076051501cc80efe06a6037281bac00040da607f103f981d1c02b60c9f036f823140a5e0c85037680d660ede0b8480bfc204c0dd20747014a831f4190a0791019a4033e001e06d7040581b3c102606e90001809cc002e06c3062b820140da20001036981fc40fe60747036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f82b8c054600a700c980a5415e20c4903a281e4c190a088b05b681b7c0dc209cd0581823140f3a044f022183094030208d10364808a40dca039902614000e001e06d7036e8033c0a1a050f03758000c0d9100cf800781b5c0dba00cf00b8800040da6080b036781c8c002e06c3040981ba418ae07ed03f881d1c0d9a06c7036081b6c02fe06eb01378000c013a06c901518223c052a0af1053a81e4c111607a701a7c1b7c0dc2033d822d8305202ff000f036b81b74019e0171000081b4c101606cf03918005c0d86081303748315c0fde07f303a381b340d8e06c1036d805fc04de0003004e81b240546088f020a80e64052a0c7d05b582fdc06da079103eb80cf406630a810376405fe001e06d7036e8033c02e2000103698202c0d9e0723000b81b0c102606e9062b820140da20747036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f80cc40d920c4d003981b9c007a05f703c981c6402fe034f001480034002609cd058181b840f3a07b300178129c171a0525029483074193e0473013b821e2069f0017036181b74019e0c4d0373800f40e32000f036b8204c0dd207930039805c4000206d3040581b3c0e460c57040281b440e8e029f0053830c4052e06e106308129c0ede00d480bfc005c0d8606dd006780cc40d920c4d0373800f40e32000f036b817dc00e60171000081b4c101606cf03918204c0dd20c57040281b440e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf01a7802740146027700428020c139a06d5020082dac0b8e042102ce831e40dda076f00bf40d3e0d860719037481e4c0dba06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf01518029c18620295001481b8404ee000d025382734067f045b050840cc6001e06d7036e8033c02e2000103698202c0d9e0723000b81b0c102606e9062b820140da207ed03f881d1c0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b040d7e088f020a829d40f4e09cf038b80cfc0daa0083005180a8c014e0029000981b8408b60c15036f81e4c052e00b7049681dbc066205e9037640cfe002e06c3035f81b040d8a06c7036681b2c0db206db04db831140dea0bdb04e981fc40fda06dd0447829d4139e071703d38003c0dae00cf01cc8105402e2081303748315c101606cf055c831340dce05f705b58108418f2029f0198805fa02e3080b0367800040da606cd036381b040db60c890081804640d9206d503758144c111e039905634033e0dba000103698003c0dae080b036781c8c002e06c3040981ba418ae07ed03f881d1c0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b040d7e0c49014f8033c19120103008c8046c0d9206d503758144c111e0a75056381e9c139e043b01cb80d4c0e2e06e701b880d1413d60c9f00b8809dc052a0af5064280cd60dda059d0649405c60dd606dd040981ba40e8e05c702368167408b601708198c1bac0dd20001036981d1c0e86076f014a81bb404ee032f82ce8171a019f000f036b8005c0d86081303748315c189200a7036e800040da6080b036781c8c100a06d103a3802740146026f013b8020c0dd606d5028681004019e076f0196c1bb40653059d06084033e001e06d7040981ba4101606cf000081b4c0e460747000b81b0c18ae0c4900538027404de06eb040281b4401460083036a810040dba050d036081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e980214160609cd013b8039c00ca00cf01a98223c02fe0bf701b8810ec068a05c70177c169c01b9017f800781b5c102606e9040581b3c000206d3039181d1c014e009d013781bac100a06d100518020c0daa0401036081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e980214139a079d036e8143416060277000b81b0c17ba00e7014f8315c005e0b2f006e8327c0b4e046d02e38116c0bd20171837081bb4111600db83c880a5a019f06eb036981b24005e0991002f80374008e05a70372802fe0b760c128007c005c0d860001036981d1c0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b040d7e0769000781ba410120813040781b440d9e0111039181c540daa00cf03758036c0dee06f9038b8273402e206dd028681584017e06c9003782524005e017904f2831cc18d60c9f04ae405c60e8e00170361800040da60769000781ba41026080f040481b440d9e0111039181c540daa00cf03758036c02e2009d017781b2400de0be900bf805e205df000f03748033c0dd6000103698203c0d9e072303a38044402e2009d02b281b040d7e06c5036381b340d9606d9036d826dc188a06f505ed8274c002e06c303b48204c101206d1038a81b5401b606f704e6810140a2603530178805e400fa02ee8178c1ba418e60c6c8177c1bac0a260717037c81b4c0ed2006f003d80dcc0dce034502f8826640b8e00dd02728279c0aa2015b016ec12e40dbd0171836081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e981d1c002e06c3000081b4c0ed2000f03748204c101e0809036881b3c02220723038a81b54019e06eb006d81bdc139a0717037c81fc40fe600eb00a8805041292007d003d81b240dce0405028980d4c0be2037301a28278c01ba015b064f826640dbe058900aec1494091100db836781b140d8e06cd036581b640db609b7062281bd417b609d3036081afc139e0b0303ce80214001a00a300a8805041292007d03648101401b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x103698202c0d9e0723040981ba404e6001703618315c100a06d103a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc01590003800b81b0c000206d303a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc001e06d704028204c101606d1037481b3c18ae07230001809cc019e06eb00bf802b6053e) (ReplayFast.packedGroup 0 0xbfc1fc40fe6015b064f81b7c019f08c50292814bc0dce00ad817c81bb2001f))))
def a6 : List (Nat × Nat) := [(1,0x1fc0d505882000fc008), (7,0x17107f03e41aa0c105881f8092008), (86,0x1fc0fc04081f80e2061), (95,0x7c83d01d00d806b830416e078), (103,0x3f81d80d5067833418808c04081f80e204c), (109,0xb803c010007d03881b80a0030), (174,0x7603841aa0d0066831011804c), (184,0x7f03541920c105881f8072021), (191,0x1fc0d506782c410207e038812408a005), (366,0x1fc0f107083440fc04c), (375,0x2680f907a835416803c01c00d4048014), (376,0x3f81f20e806c035416207e0380144092011), (404,0x7e83e41d00d806a8304170078), (406,0x1fc0f907403601aa0c105c01f80f8078), (407,0x8003f41f20e806c0354170078), (408,0x10007f03e41d80d505f82f013c09c04902280fc07c), (410,0x8003f81f20dc06a82c40fc07c), (414,0x6c035419e0cd064822010e048), (415,0x7403541a00cf064822010e048), (423,0x1fc0d806a832411008703f0138098048), (428,0xb881f40d803501800a8022005), (479,0x6c02e016e0a004c825010e018)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72300a58028c010a09cd03ce82c0c002e06c305ee8003c0dba0561028681da4111e07b30364811cc005e044b04f282cbc0292002b805c800aa0327091b0259805fe0886095c80a5c03ac0dd60003036b802f40dd205f5000b81b0c0e8e00a700a581b9c05fa007b037680cd417be0c8280a5c06ac0dae000103698000c01d606eb005e81ba4101e06cf008881c8c001e06dd02b0814340ed20017036181d1c0d9a06c7036081b6c007a04bf038c8052c0a4e0525029481bb40f2a092d0058801bc0d92088f0635822c416b100b180a88029c0161014b800b81b0c001e06dd001e81c64000606d7007581bac017a06e9025f80544014e000103698203c0d9e01110391817d40a1a076903a380cd405fa079502a8824b400fa00b18015802c4029100eb800081b4c0dae0769000781b7400060017036181fc40fde07f303a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc143e0301008a80c14060e02f7001e8141c0dd206ed038c812fc142a052702a88155c00fa07d500bf8029c01d600f900158052c0dc2000d04e682c0c005e06c905c78223c14520abc80bfc1bb4192605ab000081b4c0dd2080f036781c8c001e06dd00018005c0d8607ef03f981d1c0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b040d7e00a306208021404f602cd04e682c0c116a0a1702bb8117c0dc200ff007c8223c00ca099103644003e00060001036981d1c001e06eb00e881b4402fe023304078202c03250233857181b3a03a3080904028064e0dd20301036b405fe0356015100758029c0006000f017881bac002e06c3000081b4c0fe207ef03f981d1c0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b040d7e03bf0128805fc18ae01d100f5807740dd206e1036f8204c0bfa08c5047f812340dae044d023c81da4022a02f703d38273c029606ed064982414005e04df051781b24171a057705c7801f406fa08b500a482f3c0f920839041e804dc0daa081b01a980fd202ff0747000b8000c001e02f1005380944035603bf00c980a8c0dd606c3036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f8316c05ba06e9018080a04060606d701d180f8c16da002905818004c0dc20b8d00bf8141c0466018081f1c1ba40fe207f303a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc0e8a0719038b80a640dbe09cf04458113406e708c5037040b760e8e0017062d8000c0d86081302fe81b5c00fa006f03648142c07c60551038c80b7204a306c300f28094418b502f1837581b9c14c202ff040981ba2001f0003000b81b0c0e8e000f036b802f40dd20809036880dcc05e200a700d580efc0dce01e5003d8316a077f06c3036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f8149c0a4a0529037681b7c03ba0719017481e54173e0b028178c0dcc001e06d7000081b4c000600bd03748203c0d9e01110391820240da205f5000b81b0c0e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf05718261c0146056500428020c139a06d501f580fbc078202f102728316c00fa006f036481014077d03ef83618144c18e206c900378316a07d706c1035f81b140d8e06cd036581b640db609b7062281bd417b609d300018003c0dae00bd03748203c0d9e08090368800040da6011103a381c8c0146008505818005c0d86006501f58144c0a2a06c900378264207d701a7007381b040d7e06c5036381b340d9606d9036d826dc188a06f505ed8274c0006000f036b802f40dd2080f0367820240da200010369804440e8e07230051802141606001703618261c0aca0bdd057180dcc0bea076901e080bc40b4e059d006e81bb40e1602fd0373814940a5206df01edc1e5403410373800781b5c000206d30001802f40dd2080f0367804440e4608090368817d40ed20017036181fc40fde0747036d81b64136e0c45037a81bcc136209ad04e181b140d8e06cd036582f6c13a606c1035f8272c13a20335017b80bf40dce050901ed8261c17ba00a301e0815940112008500418169c05e209cd058181b5407c6014d00738037401c2003b001a800bc0d920b8f020280d4c13aa0373003e80df4029201350097804dc17fa018501fc40f8e0dce06c3062d800a400fa0013016f40f6e001e06d70001802f40dd205f5019a80bf40dce0509040481b44002e06c303a38029c07b602f1062d801f4171a05510370812e4002603e1836f80f7e0e32002881edc0544014e000f036b8000c017a06e902fa80cd405fa06e7028480bdc101e06cf040481b44002e06c3000081b4c0fe207f303a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc0aca058902a8801f4175a0bbd05e781b7c0dc206d5024481234089a044f023c8273c150a071702cc816dc184a05cd01e1c10140d9103c1836781c8c130e00a302b28020c06eb05c702e880ff40da900bd818680bec061206ed0373816740a4e0c928007c005c0d8607f303a38204c101606e903678315c04e6000f005e81b84111602990067c32140f2206ed02ce831fa017b000103698202c0d9e0723040981ba404e6080503688000c002e06c303f881fcc0e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf005e81be416060085004f8029c05d206df02268033a017b000f000081b4c101606cf03918204c0dd20273000b81b0c18ae080503688000c0bf60747036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f8273c0e2e017f061281b240a2600bd01ba81b9c072e0b8c81bac204c0dd202f9010683232017b06bf036081b140d8e06cd036581b640db609b7062281bd417b609d304e781b3c0dd2027303618321405320375037380be40dda052f029a81b7c122e0b7100d5802f4013d0375836481afc0d8206c5036381b340d9606d9036d826dc188a06f505ed8274c139e07a701cb814940a520943036f80d141839) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbd03748203c0d9e00010369804440e8e072300a58028c010a09cd03ce8020c0daa0b03000b81b0c17ba000f036e815840a1a00b90635811a408d60c5b022581ef4165e09eb036480d1404a3040501b8402e60d8206bf036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a60003036b803ac0dd600bd03748203c0d9e00010369804440e8e) (ReplayFast.packedGroup 1 0x9ee0b8e03fd02e8402e60d8206bf036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a60003036b803ac0dd6))))
def a7 : List (Nat × Nat) := [(7,0x1fc0d505881f8092008), (21,0x22009001f80c005e0270100044018008), (88,0x129060024008203c01c00c005e02b0100044018008), (92,0xfe06a83401800b103f00bc040008), (94,0x7f03e41aa0b104081f80e2041), (103,0x7f03e41d80d506081f80e206d), (117,0x7f03541800b103f01e405e008), (165,0x9483f81aa0c005881f805e008), (191,0xe806c03541a00cd064822410e048), (201,0x7883a01b00d5066832410e048), (232,0x1fc0b105782040fc079), (281,0x12807f02a00fc07902480d4060008), (296,0x7c836016e09904b0250110018), (317,0x4001f20f4074036016e078), (376,0x1fc0f807002c410207e), (441,0xfe076037019a0c404601f809c04c), (442,0x10007f03e41e80e806c01f80f0036), (480,0x12808003f81f20f4078836015007e03c012407003501800bc022008), (481,0x1fc0f905c82dc0fc018), (493,0xa603300fa05c028013408800c), (495,0x8802400a004d018004401c008), (496,0x2200fe06602400fc050018004401c008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf036782334101a06c305dd81b7414ea09cf038081bf40e0606ff03d38143c000206d3040581b5c0ed2080f03748315c001a074703758045400da015500d680374056e02b303768005c0bfe0c930642814bc0a6a01a1036f4005e00d20017036681b6c0d8e06c10001804f40d9207f103f68003c0d9e08cd035f81b140d9606d904db831140dea0bdb04e9820340d860bbb036e829d40f4e050f040781ba418ae000d036881d1c007a0793061880a540dc20271003dc129c1491006d836b81b6c0d8e06c9036681b04119a014100a3801f414be013a8034c003c0d9e080b036b8203c033d0017836081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e98000c001e06cf040681b0c177606dd03a3800040da6013d0364800340da2080f03748202c0dae0c5703f881fb4119a0a7503d38273c0dfa00170373800f4054e029f028781da400d206e10437801f412fa06d500808297c028d00698001800340da206bf036081b140d8e06cd036581b640db609b7062281bd417b609d3009e81b240fe207ed000781b3c119a080d036182eec0dba0a7504e781c040dfa000103698202c0dae076903a38203c0dd20c5703d38005c0dce003d03c9827cc0e5602ab015380a940e0606ff02878129c08b60c15023580684034a0567029481dc40dd60115006e8050403fa02b30034801b413160244800bc0a9c053e0769036181b340d8e06c1036d80c2400f60b0d001381b54002a001301d780b5a001f0003000681b44027a06c9000081b4c0fda07f103a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc0e460b57058581b7415aa06c3053a82054101a081100f78273c0dd206d7037f81bf40ed20111000b80a8c054a02a7006e8051c001e06eb013782a84056e00a10055827cc0f260c85001e817fc19250017836081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e98000c161606c3040a81ba4027a06c903f881fb416ae06dd056a829d40f4e00b9037380e4c007a04c1019c8005c0392011b818e81b82017306c1035f81b140d8e06cd036581b640db609b7062281bd417b609d3000182c2c0d8608150374804f40d9207f103f682d5c0dba0ad5053a81e9c0a1e0747005e8005c017206df037682ebc01d70277057a402f60dba01df00e981b7c0dc2045b0576402e60d8206bf036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a60003058581b0c03de081505ab81b74001a06d103f881fcc0e8e0223000b81b7c00830443064c4005e0e8e0003000681b440d7e06c1036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a60b57036e82c2c0d86081500f78088c0dd2013d056a81b240f260c31014a81b8404ee0ab68007c00040da606c1035f81b140d8e06cd036581b640db609b7062281bd417b609d3000182c2c0d860811036b804440ed201ef009e81b2416ae06dd028782b54001a074700a08051c16760a5f056381b52001b06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf04038200c0d860b0b03674000e0006000f000681b441012080500e881ba40dae00bd03754003e001e06dd0001814340a0e02f08006c00040da600b9040581b3c0e46001703618204c0dd20c57000781b740006074700758010404ee000d03b781e4405f206e7001e81c6401120c490014805c4013a02a304968027e016e02988044c0a7c014e09f9014c80216015e009e8006c03ac001e06dd0020815740ab200b9040581b3c102606e9013b8000c0bf60001036981c8c002e06c3062b81fbc0fe60747036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f81bb4066a0a150642814cc001a029f005380a64188208f9004f830641116011b036480224010a06d503708223c139a0ac705e180dec086a0a23062740036002e06c303768000c017200eb02fd80cd40a5e06df038c8204c0dd20527037380bfc0fe607ef050a8003c0dba004102ac8315c0e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf0624800a4189a007f000681b24139a0415044782f8c15720919008cc216c15b100eb800081b4c0172080b036781c8c002e06c3040981ba418ae000f036e8000c0e8e06eb017880a0405fe02f5018180464007a009d037681c64014e0527001483124002603a3016f40106000206d3005c8202c0d9e0723000b81b0c102606e9062b8003c0dba000303a381b140d8e06cd036581b640db609b7062281bd417b609d3036081afc0bf60041036a8020c020600a30053806ac189200eb03c880be40dce003d01d181c640052000d0009827340dc204a705c68116c0a4a05290458811ca01d705fb040981ba40dda033502ce8149c0dce02ff06268171c082a06c88020c000c017205fb040981ba408020041037680cd40b3a052702e380bfc0dcd0041805c81004000605fb000b81b0c102606e9062b8202c0d9e000f036e800040da60747036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f81dbc05ea02f90565809ec0b9206e702dd800f40dca071900208129c0dc2001300148029c01ce00eb036480e5c111e0ac68075c1c8c022e00a3006e80214005e0b028020c005c0d86000f036e81b9c007a0719005c8204c0dd20c57040581b3c0e8e06c5036381b340d9606d9036d826dc188a06f505ed8274c0d8206bf0075811cc08d2088f03d981b24139a008500068010402ea014b84f8800a201d7001703618003c0dba06e7001e81c64000605fb000081b4c101606cf03918204c0dd20c57036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f81124089604e104e78154410fa03a3036482cbc189100b9800781b74000600170361800040da60747036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f81b5c01d606eb0286802f40dd2080f02fa815840d9e072300888052c014600850041827340daa027b02ce81bb405fa06e7025f802e400fa006f03648223c16bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6cf04078202c101a08cd037481b5c0d860c5703b482eec0dba050f053a81e9c139e06fd0380801a4002e041902b380f2c075e03b303df81eec0daa046d01b78040414be0443003e801b4121606df00a9805340f260b51001ec02dc13e9001780348000c0d7e06c1036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a6013d036481fc40fda) (ReplayFast.packedGroup 0 0x1c000c027a06c9000681b44001e))))
def a8 : List (Nat × Nat) := [(1,0xaa80fe06a83081620a4051024811808a03f00d406000a), (6,0xfe05882bc0fc009), (30,0x14103781b0078030017809001e00c), (32,0x7e83b01aa0d0066832411804c), (61,0x7403841b00cf064822010e048), (66,0x2500a803781a006002f01580a4048008), (68,0x2220f005401c40d806802800f006002f0148090018008), (79,0x2e00f003881b00d005001800bc05600f), (94,0x3f81aa099048822010e07e03881840a2048), (117,0x17007803a40fa0710308140060029), (140,0x3f81f60f7073035816c07e), (141,0x1fc091047821c0fc04e), (165,0x4802180a0046018009802c0110070030010007)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c90466810640a26091d04868240c0f7606d1036a82c5c06e2075101a28051c0dae0b5d01cc81b0c02e30b5505dd827aa028f06c903cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606015b038e81c9c0f3a013b036182eec00fa09eb05d6404ee16ba039505e74026603b6079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c02b6071d036781c9c0f3a001f03648233408320513048e824340f7606d1058b80dc40ea2034504f282eec0d860b5d01c981b5c0dce07690184802640db606c7036081b3c0d9a06c3045981e4c000601ad00aa81afc0d8a06cb036c826dc188a06f505ed8274c0df60b0300ad81c740f3a0563005781b4c0e4e001f0364810640a26090905d88247412ea090303fc81fd4072607bb03db81b540dce0371019b80404068a04bd02c58037403420acb02d38090419210099836781e4c000602a7036081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e981bec1606071d03ce80074052e029503c0809a404ea00af036981c9c003e09f5036481e240a2600988057c1f64081a0908804cc0554002e06db036381b040d9e06cd0361822cc00060261015381afc0d8a06cb036c826dc188a06f505ed8274c0df60b0300ad81c740f3a001f03648106412120bb1048e825d4121a090303ec82cec072607bb03db81b440daa06e701b880cdc18620101045c80d140dc200e3006e812940f2e05a7061180af2003f015b038e800bc000e09e4800bc1b6c0d8e06c1036781b340d8608b3000181afc0d8a06cb036c826dc188a06f505ed8274c0df60b0302098242417620903039481f64087e0391036a81b4c0b8e06c900808169c001f002f006e400160f2602a7014b80a540d8206bf036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606fb058181c740f3a000300028005c001e0bbb01398056c04ea06cf0209824240fea072904fa804ec13ca001f001d81b24119a002981b881eec1239000f83c980a9c052a029700028005c029a0151036081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e981bec1606071d000181b74015e000f058581c9413ea072d004c8199c0d3a0029032b802dc0da200a181d680f52001f06c1035f81b140d8e06cd036581b640db609b7062281bd417b609d3037d82c0c0e3a014d036e802bc0f2602a7014a815a4052e0005000b8000c0d9e0147020981b4c123a090d039381efc0da209f50618802dc003e06e1000781b22000b0003036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f81da40da60005005082c2c17760147036e40286000a076d037681da40da6073b03a4806b4029a014f036081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e981bec1606071d03c98000c027606dd02b48051c01420121003780094005a0baf052581b84036a01a500d18327c0e160165029a811a412ce0adf047581b9400aa021703734051e12aa06ce809dc1b4c0b4a06c1035f81b140d8e06cd036581b640db609b7062281bd417b609d3037d82c0c0e3a079d009d400160ed206d302d281cec0e92014d036081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e981bec1606071d03ce80014015e06dd009dc09cc02b606cf04f280d2412c900af836081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e981bec1606000500574005e0f2602a7014b80a54029a0151036081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e981bec1606071d000b81b3c161607250139827d40dba00990057c0c44111e0025003781b220133072d0367809dc04e606c1035f81b140d8e06cd036581b640db609b7062281bd417b609d3037d82c0c0e4a0b0b000180264014206d300888028c015e06d101da801b40052032301ea802ee051600b982be81b8200db06d1003681b720133072d036081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e981b3c1616006f004c802ae016e002c8050c09cc0dba06c1035f81b140d8e06cd036581b640db609b7062281bd417b609d3058581b24157e0a7d003e81ef4004a03330460402660da206dd036081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e981bec160606cf039282c2c0242006f005180094076a006d852580c6c00d9001783c980a9c052e029500a681b040d7e06c5036381b340d9606d9036d826dc188a06f505ed8274c0df60b03038e8000c0ad60017036981f64081a0909004c82c2c04e609f5036e8241c15760be503df81b44118200b70111800a2002f0793015380a540ad60297036081afc0d8a06c7036681b2c0db206db04db831140dea0bdb04e981bec1606071d000181c9c13ea001f03648005c119a041900808044414f1001f839681b040d7e06c5036381b340d9606d9036d826dc188a06f505ed8274c0df60b030393805340e3a079d0037800bc180600250016827941166001f005b8056c0da206dd052580eb400db06e10034c0a2c07a9001783c980a9c052e06c1035f81b140d8e06cd036581b640db609b7062281bd417b609d3037d82c0c0e3a072704fa81e240e5a029502b581e0402aa014d000181b24119a0419000b81b44075a090d055d82c2c04d60069003e800940636066f01ea401a60db606c7036681b040d9208cd039681afc0d8a06cb036c826dc188a06f505ed8274c0df60b030393825f406da06d501a2807fa002f06c900a680a9c0d8206bf036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606fb058181c740f3a0c31005b81b8400d206dd05dd8056c13ca0029001680d14002d00698364805340d8206bf036281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606fb058181c740f3a045b000782eec02b609e50014800b40cb20017859d80db2001f06cd036381b04158a046b00138129c01750003836281b1c0d9a06cb036c81b6c136e0c45037a82f6c13a606c1035f81d1c0fe207ed00008000c0da5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6cb036c81e94136e0c45037a82f6c13a606bf03cf822cc120606d5008282c6c0dce01a381ce8256a033f06d702098056c033e0b5501c88197c11be095b048b81bb4047e06e680cfc1b5c00e2039900bac256c0dcd0147804c8076c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d305818056c0e3a06cf000181c9c0f3a) (ReplayFast.packedGroup 1 0xe3071d00ad81c9c005e079d0003827b413c209eb00cf806ac16aa00710039805d2035706cf036b8104c121207f5036281e840f46))))
def a9 : List (Nat × Nat) := [(1,0x7f035416207e), (2,0x5041fc0f907803601aa08704001f80e20500268104060011), (7,0x13405a01d007803801a8090032005), (11,0x2680fe07c83a01b00d5060821c0fc07802080f0050010), (15,0xa0821009a04901a8090032005), (20,0x1d00d805c02a4132094044021c050018), (52,0xb005782a814c08e03881bc09e02e), (54,0x1fc0e806c02c01540a6048822010e07e03881bc09002e), (56,0x7f03e41d00c105e02c015208703f01b00a004d024810006a0300140064022005), (76,0xa083f81f20e806a821c0fc071026812406a028), (80,0x7702c015e0aa054823810e02e), (85,0x22006f02800c005e02b0100044018008), (87,0x3e41d00b505802a410e028), (92,0x1fc0ef05781f80de04e), (93,0x1fc0ef05781f80e206f), (157,0x2800f906c0284132096048822008203701a80c005e018), (163,0x7f03e41d00d504381f80e204d02480d4050018), (184,0x155012008a042014009204401800900400140088030014005), (209,0x3e41c20c105e02a4122040)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75d00398079c03de01a700c780a7c0dce05f7028480dbc0dca033501a481d2c027e029481b7c1b9c0dba021b06058060c0dbe016d029281b8406db04a102ab40d260f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181b0c0dd2075d00398079c03de01a7014f81b9c071e038302848000c0f5e07b3019a813d409f207fd02dd81354120206d503e480414102e0aa5036940cc604e206e701c780e0c0a120413000181e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03018781b0c0e2e08cd0364801cc120e06dd018a81eb40f5e07b301988158c0776056b037481d7403ce01ef014f80194031e01a701788086c0dca0c0f058080cd40e96084f04208210c053206df019c8056c034a018700d88125c0dc10335837281b0c0dd201e703ae81b9c071e038302fb814240006079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0e2e07af03d98033c052a0299019a80ce40aae04f5027c814940a5205bd026d81b7c183e01a0819cc1eb40f62079f03d0814f40a7206e103e480a2c051207e101ea81b42066b0777037280e3c07060509000181e740f3e07a102a58151c09ea04f902de8135418fe07c9017d820740fc2090104008108c103208d7024281b44051a05708198c1e7c0d8a07a103d181b2c0db207a504db831140dea0bdb04e981afc0df60b03046680c3c062a0907036e81b0c0d920073013881b9c0646038f01c1817dc0a120413000181e74015e0909036981fe40fea072903ed800bc060e034d00f5807bc0eba075903a781ba410da059502c8824040da206df04b98152c084608a303e48166409ae04f280f5c079c03d60591037440c8e0bee0413036181b240e4a03c703aa80bd4060e01ef05d68079c062306df04a981ba2060f05f702848104c0d920065007380bc40462099905068171c0da6059d001780c0e0dda02f783b78037205eb0117009580b76141a06d28138c0c3c0d8607a503d081e8c0f3e08cd0364801cc120e06dd018a81eb40f6606bf037d81b140d9606d904db831140dea0bdb04e982c0c03ca022b015b809c40eaa01ef014f8096c00ca018f017880484022e010d004d81b4c0daa091102d281b7c18120347016e8215410ae0c7b037440b760d860755036e81b24045601e50039806d405ba02cd04a980ea40be60427043440bc60d9206bf04c882f4c0da603490173c169410460964816ec1b74036a02cd01398033c05f206ad00c180954053a06ab0147806dc05af0af7037040b36191606e8815bc1b0c0dba01e502b1815ac0dd2075d00f780a7c031e0af5063e824440dda06df0159c1674054b08250140c14bc04ef085702ed409c60f42079f03d181e94120e06dd046681b240456030f03618079408260003003980c540f5a07af03d881ecc0d7e06fb036281b2c0db209b7062281bd417b609d30581802bc121206d303fc81f940e52002f013881ba40be6059502c8812740a9e06e10269806d4049601ef03a781b4404ee03d90212804140da9027783b7800bc132208f5012e82b2c15ce04fb050d4092e0d92025b003282b9c00aa0a1b01238092c020a04fb0632813d204e3079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0d92002f039481fdc0ff2022b0361807940e2e007303ce81d74002e01ef036f8096c00ca0b2f00da80154193e02f9008281b5404d20253012a814c4118a06e1050d8091c0496026b827d82f9a04d307f703fc8153c0a9a04888122c1fdc0ff20253011ac14c403ff08c502678122203fb0bf703644074600ce0017036f81b5c000606cf0209824240ff201b5006781fd40f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d305818237c0bd2059d0297811040bc607d301738206403a2026d035b81a5c03fa06bd014a80c3c053e01ee80fec1e940f3e07a103d1824341206042c80f7c2d540d8501d1800181b3c121207f703fc81b7c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181c9c0f3a05c702e78144c09f60509042d81b240dce002f0003801e403a2030f036182d540752071704f581f14193e05d704258122a03a306cf03d281e7c0f4207a3048e8240c07620ad880dac1bb40357059d00cfc14bc16c90071836b8000c0f3e07a102fd80be400df033102204019e0d9e07a503cf81e840f46075d03a881d6c0d8606d1036b822cc182d001783cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606072700a3800bc0e3a079d00ad8001c13ce09e104f5802640f2601db000181b3c015e007103b48044c01c600dd02d38005c00de0b55003380154185a02310115808d40dce00750209801de0bee05c6803ac01bc0292019f04a44019e0f4a07a103cf81b3c0f4608b30037810640cba090d0481832bc02910017800181b3c015e079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0e4e014700ed81e4c00e20113001781c740f3a015b00038279c0ed200dd02d3827ec01c6076304f6802640d8608b300338005c08320bb104868240c072206d10035c2f3c0da9006783d281e840f3e06cf03d181b0c11660793035f81bec0d8a06cb036c826dc188a06f505ed8274c1606071d0001801d400ce006b003b81b9c18420bb105968104c080601a100d281b5403fa052903b88297c13160945017d80912002f079d03cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606000704f38278400aa0c2d0118808d4002e014900a08067e01e2030d01ba401c60f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181c9c0e3a002f00ad81e74000e09e1036781b5c082600710361822cc1762090301c880e7c073a06d503738041402eb022b002a401c60d9e06d70209824240fea079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e9801c41605) (ReplayFast.packedGroup 2 0x6dd03cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606007300f3807bc053e0349014c8063c0dce038f01c18000c066a054702a180ce40dca021b04688302c03060c9f036f805b410ce0479037040d260e9600ce819ac1b740f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181b0c0dd2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb0302b180eec0ad606e903ae8079c03de029f00328063c06920295016980cd41602059902e6816d40b6e06e5036a8086c11a20045019cc1c2c00b90335836181ba40eba) (ReplayFast.packedGroup 0 0xb4e120e06dd018a81afc0df606c5036581b64136e0c45037a82f6c13a6))))
def a10 : List (Nat × Nat) := [(11,0x7f03e41d00d504381f80e204d02480d4060028), (51,0x7f03e41d008703f01c4062028), (53,0x2800fe06002d80fc04101a80c005e020), (55,0x8003f81f20ec06a83041780b8058027813809204501f80f8040), (56,0x1fc0f907603541780b804f027010e08103f01c40c2040), (58,0x2800fe07c83d01d00d806001f80f007102080f0070033018006402e011), (59,0x7c83d01d00e106c0304170078), (186,0x11804c01840920380100064028008), (207,0x7e83e41e80ec06a833418207c), (213,0x3f41f20ec06a833418207c), (218,0x7f03e41d80d506683040fc07c), (232,0x1fc0fd07c83a01aa08704001f80e2050024810006a028), (245,0x10007f03b01d00b003f0144092011), (247,0x11007f02400fc05002480c0040005), (254,0x7f03541700a004b02200fc018), (255,0x3c01d80e006e03341900c404802300a004c), (282,0x7803b01c00d5066832018809004601740a004c), (290,0x5801e00e006a83341900c4052824010006102c0140098020), (293,0x2220fe07c83801aa0c604c02580fc07d03081600a004f01a8080028008), (308,0x38419a0c405282840c204c), (309,0x7c83781ae0d506302dc12c056), (312,0x1fc0f906a83041520a1044821c0fc061), (315,0x4001fa0f406e033417807c), (320,0x4001fa0f406a833417807c), (338,0x4001fa0f406a833418207c), (345,0x4001fa0f906a833418207c), (347,0xfe07c83a41aa0c806082a412007e0308160040005), (358,0x2e00fe07801f80fa0610280124060029), (361,0x8003f81f20e906c03541840c105c02a41440a104c024812008a044821c0fc06001c8080032011), (363,0x7f03b81bc0cd06302380fc04e), (366,0x2000fe07c83a01c20d505c01f80f0034), (371,0x3e41aa0c105a82a4128034), (376,0x15502300fe07c83541820a904c02280fc05801c0080022005), (378,0x4001fc0f907403841aa0b803f00e4052019), (379,0x9a02d00fa07401c00d4048014), (385,0x2680fe07e02d00fc07401c00d4048014), (387,0xaa811107f03e41d00e106a830415209804501f80920380120080022005), (392,0x3f81f20e105481f80e004c), (401,0x55407f03e41c20d506082a413009004502240fc0490148080010005), (408,0x1fc0f906a83041520a1044821c0fc038), (412,0x11804c016008a02000c8058010005), (420,0x3f81f20d506081f80e206d), (438,0x8003841bc0dc06c033c19a060)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11701e7406660ad6056302b381b740f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181b0c024a06e903ae8047403de029f037180d24052a02b7037381424072e06c901c780e0c18fa0bbb038b80f4c05a2021b03728066403360437017d80eaa033706e303648202c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181e7408820869040e81b4c119e07c90393800bc09aa0b2f01a68327c09dd019982b381b74056e06e701cb81b24043606e502b58158c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181b0c024a06e903ae8047403de029f037180d24052a02d1014c81424071e0383063e8069c031e0bbb038b80f4c0f3a043301d58066c0b4a0599036982c040e4e002f03b780664165e09f901a68056c193e072d036f80eec0a4a0bc480cdc159c0dba021b0372815ac0ac6029f037481d74024a06e301a480a5405a2029903738142418fa01a700c781e7c0d7e06c503d081e8c0d9606d903d2826dc188a06f505ed8274c177606fb058181c5c1016055f01e9817340b6a05bb058082b94033203bb046780f1203330777037281e7c0d7e06c503d081e8c0d9606d903d2826dc188a06f505ed8274c0dba0bbb037d82c0c0e2e084f042181b7c02b601a500c38245c0ee201b1023181e1402ef019900cd805da078b06e303738069c0dba079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0f3a03bb03e4814e409aa05570278813b402c6003304f58115c0e5203bf82438200207770777040c8108c0da20289014681b840ae20b97024081b7c0773015b00d240eae0a1207a503d180e8e0dda036f829380c560b3a0b4c815bc15ac0ac60567036e81b0c024a06e903ae81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03008e807bc053e0c7d00c78202c07a6055b057a81bb4104a0275037180d24056e059d014a808ac0a2a0229010981734061206c903728110406f6038702da80c3e17960a80813ac087412fd011d803f80e8c0dcd009783cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c16060907046680c3c062a06dd036481b0c00e6011d037180894024a009705a4809d40ac6056b0374825fc0eba018f00f7409d60826080b0361804940d92022503cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606003100af81c5c0f3a026d04f58278403de0bed002e81d740eaa075903a7801140dd20909036881b540be607f5043f409b60e52072504844025e0f42079f03d181e94120e06dd018781b0c024a08cd0364804740dc60225035f81bec0d8a06cb036c826dc188a06f505ed8274c1606003100af81c5c00e6031503d681ebc0f6207b303ce806cc0eba01ef014f80194029a018f00d3827ac03ba0bed002e806040e7e0729039d81c9c012e041b0022809b404ea06d3048481b5410160803036b81b4406220c35017d80a5c028a02890146804dc0dc20adb01fb8128415ee049b02dc815140a92047905eb40c460dbe0c33048b406ce0dba06c3009281b24044a079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0062015f038b81e740dd2080f02b18254c0dbe01dd00f782ba40e6a073904f6827a412de01a500c481bb403660a7b0104c12b40dc101dd82b18203c0d92079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0062015f03ce8019413d60bed03938025c024f00af03694049603ce01dd00f281ba40dbe0953037340476061e06c303d281e840f46079f046681b2400e60907036e804741692012500f3807740621012583d281e840f46079f046680c3c0d8606c900398047416920509036b81d640d7e06fb036281b2c0db209b7062281bd417b609d3058181c5c120e06dd018a81ebc0f62079d00f78049c0ac603c502b581ba4024a0b4b02fc80c0405f606ed02ce8149c169a07cd041381b4c0e4e002f059780d34183d0125837481b740f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181b0c0dae07590364801cc03de018f014f82d240a1201130092804240da606d502d2809c40412073f038680a5411a205f9037280d1e0b7605cc8138c1c2c009b004d00c0408260d9206d7008981b4c0b4a0109036a81b740f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181b0c0eb2007300f78063c00ca0b49028481c5c0f3a09eb00ad8057c193e0c1f036f80d1c0a4a03ab027881f1c0fa60adb01fb816ec0dca04d9010d80174041201828093c1e840f3e07a303d28241c0dba06bf037d81b140d9606d904db831140dea0bdb04e982c0c061e06c3036b81d6403de0003046681b24062a027101b780484024e090881b7c1b740f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181b0c0dae075900f78039c029a0065036480dbc081a0403036980ed60daa0727001781da40753099b002f80e6601e200e281b7c1b740f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181b0c0dae075900f78063c01ce0065000181b2412120725019880b4c0bf205f104c681ba206630231013c82f4c0647070b00c040b4e13320a0d061581b4a04e300e700a6801940dae06c9039481f64077206d300178044c0ed2005504a480374046205f904cc404760006079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c061e06c3038b823340d920073048381b74062a079d0209809c40dce050902fb80e0c071e0323019880b4c015e0909036981fe40fea07f7039481f6c020a011d0089807ac120206d502e481094084205b702dc81b44119e07c9041981d3c18b60b2f00ad8327c0dbe0335823e8122a05a70331013881b9c0bee0509020980c3c0d8607a503d081e8c0f3e08cd0364801cc05a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x56302b381b740d860125037481d740f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d305818047403de029f063e8063c00ca0bbb01e98025c0dc60349014a80a6403320181048880bc4193e070b036f804fc00ba0525002281b54075e019b0212810840da207c9014481b8408ee04a104334066e10160441043481fd40da6) (ReplayFast.packedGroup 1 0x9fc1b0c024a075d008e807bc031e02b7037380e5c0d92013f00ccc089412fd013f815b81b9c072e06c901c780e0c0ad6))))
def a11 : List (Nat × Nat) := [(38,0x2900c8034014009204401c806402a008), (75,0x3f81f20a9050822410e07e), (142,0x1fc0c105081f8042011), (146,0x3f81f20a903f0144092011), (147,0xfe07c83a01600a904381f8068028), (159,0x1fc0f907483201820a9050824010e07e03881a0092005), (187,0x6503180d406602d015809c04b0238108014006), (204,0x14806401a00aa0500248064022005), (217,0xfe07c83841900a904c024010e07e0380154040008), (238,0x11107f03e41e20a904c021c0fc0550248080018008), (260,0x1fc0f107083440fc04e), (310,0x3a01700b0054821c04a005), (312,0x2900c8034014009203900c8054010005), (314,0x14806401a00c20550280124022005), (361,0x4d02000fe07c83a01c20d505c01f80f004101c0090032005), (391,0x4001fa0f907903981aa0c205f82f014409e04e024811407c), (392,0x14c07f03e41c20cc05a82c40fc06c02a8124088011), (394,0x10007e83e41b80d806a83081780b805482880f8078), (401,0x14806401a00b00500248054010005), (408,0x5540a4046019009804501e40a004901c00a40400190088028010005), (410,0x7603ac1b80db066831011804c), (419,0x8003e41e80d806b82e016e078), (439,0x10007e83e41c20d806a83081780b805482880f8078), (460,0x2680b401f80f007003701a809002e014), (465,0x2000fe07c83841b00d506102f01700a905101f80f8078), (468,0x14009a04601800b404c010407803801b80d40600240100064028008), (469,0x8003f81f20e106a82f01700a904381f80f8078), (474,0x14009a04601fc0c005b02d013007e02080e006a0300100064010005), (476,0x14c06601b00a004d0250124018005), (479,0x76034419a0c505e02c01540a4)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5020ac1db413e5016f836f81f04075e000302b381b740ad603d302ad8158c0f4a07a3060381b9c080e0ba70527816ec0b6e016f05808104608f2040b82528123a02df06dd0370805bc08c90407837481b5c0eb606c9011580a1400aa02a10200c053c02c30a6d014a40206027e007d001680ebc07e6009702b181ba40ace06dd01d081e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0300af81b8c00060163038181b5c0eb6056b0361807bc1696029f00a680a540e960743064281e44028a00fd004081b4408560161036480a160226012105d581b4a02c306e3037681674075e000302b181ba40dae075b01e982e9c15be05c103698176c176e010b83fa80f3a01030567036e81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0300af81b8c0ac606e902b580fcc027e06d703ad8025c0742007d00f780a7c052a07910376816740e0606c305a5805340e860145007e832140e960af100168056c0dbe016301e980a24026e06e1046281fec0bb605e702e082e9c1691007d836b801f4167606c28016c04fc0dae06d5004b8158c0dd20567036e80e84010203ad052f81b440f6e07bf01d980fcc0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d305818057c0dc6000300ad81b7c02c60161038381c0c0eb6056b02af80f4c0ab6090b014480a340dc20af703ea810bc005a06e702928142409420549029d8219c15e60479058081664183e04f103e58219410ba086103e481734110a010b03fe81d240ff60c0700bc400b60dd206d703ad81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03000881b0c07d601ee8008c1ba40da206d703ad8242c051206e1014682bdc0faa0285014381e7c0d7e09cb03d081b1413a2099f04db826d40d9606d903d281e8c0f8203e3019b8126c08f2047704e48271c136606f104a382704135609a704d180fac005a001104ec8276c134209a504d48283c137e09d5037781c8407ff09bb04d740fae0eb6029f00a680faa07e7013f036b8158c0dd2030901f981b9a07f30289000980fd6179a002c81f1c1b5c167606d1037481d6c067604a5037381b8406120289048540e860f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d305818057c0dc6000300ad81b7c03ce01e900e781b0c159e06e080f1c0c74066d0081836a8159c0dba079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c02be06e300ad81b7c02c605630374804fc0dae075b02b5802040dce03f300f180a7c054e03a100f781f0407260c0703648215c1672076d037640e8600fa03a103614078e0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d305818057c0dc6016300ad81b5c03c603e3003e81b0a07e70567036e81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0300af81b8c0a12015b036f814940e160163009f81b5c0ac606e901e981e740bf20301017d80eac0dda07fd03fd81f34104e082102ce8122c183e04f101a6820a407df037d03e440f8e0daa079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c02be06e300b18056c0e0606e9036b81d6c052a01e303a181b0c03de0b4b00a682b4a010306d503cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606070302b181ba4027e06d703ad8159c0dba056b004080c2407c606c300f782d2c053e014d007e80fae052a074305cd40f8e027e06d702b181ba406120081036a8159c0dba079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c02be06e300ad81b7c0e160163038181d6c0ad603d300f180a84054e037f01c280de4071606d303ec82b7c1136052301e5c207c0f91038b83b4804040281037f8364808ac0212005480f1c1b7c0f8206d5000181ba40dae075b014a82bc40e960c85024482314064e01f9037081b4405160a5b05d28060e0fa60a30809fc159c0dba05630374815ac07a6009703cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606079d0405804fc0722039f01ce80e2c06fe06c903738001c045601e300c181cd40e6e075d03a881d6c0eae06d105e880c6c075a07f903fa81fdc0fca07d9019b80f6407aa06d30212800bc0daa0105002a80a8413c2015b00af81b7c0dc604a5003881b84078f028b05784060e0ac606e902b381b7403c606c9011581e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0300038202c0ad6055f01e98156c0f3a018303718057c00620181015480644035e0c7d057a82fb400ba06ed0022820940daa03af01c780eec13d20745014a80c240882042103e482df4078b0a2505dc40eee0e52072501e740e3e0dbe071d01aec1e4c14a1018382b181ba40ace06dd00f18202c0ad6055f01e98156c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058180d24030602a900d7831f415ea0295037680c24104a044100388215c0dbe071d00ad8068404820a6705dc4060e0ac606e902b381b7403c606c9011581e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b030003815ac0302018300ad81c2c0dbe035d015082bd4070706ed042b806d206bb079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0ace06dd03648001c07a60055002e801140daa03af01ae80adc0dca04fb0231816ec07ee04f70168c1084149902b780b6805cc0dc201b1818e82392034b079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0e2e06dd03648001c0f3a015f04bf800c4032209e905e9801740e520725002280f3c033703af036a404fe0ace06dd02b181ba40ad6079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e9804fc1605) (ReplayFast.packedGroup 2 0x6cb036c81e94136e0c45037a82f6c13a60b0300ad81b7c010207c1009f801f4005a03af01f98025c0ac606e901d08057c0dc6000303858058c0e0e070d038181b5c0ad603d3018d810ac016a0c0700b781b9c02620a5b020382bbc07b2038501bc8293c0f9207e503ef8148c079e0489034c8243a016b06e903ad81d2c0fd60857014a80f640dda))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3d30603805bc0dce0327018e80c7c0f6a0489024781b8415b603f7064280a24160205bb014a811fc143601bd8156806f2016b0567036e81e7c0d7e06fb036281e840f46) (ReplayFast.packedGroup 0 0xb7c1d6c0ad6))))
def a12 : List (Nat × Nat) := [(8,0xfe07803981c80cd06303001600ae050824411c08804382000fc06803201840a003e0130080018008), (22,0x1fc0f907482d81520a104381f808a020), (62,0xfe06002840fc021), (64,0xfe07c83a41520a1048021c0fc045), (90,0x1fc0f907482bc1520a104381f808a03f), (133,0x2f41700b00548298110028), (159,0x7f03e41d20c1054828410e07e), (176,0xb805001e00c004001c40d005002080e0060020), (183,0x3f81f20f007603a41aa0cd06203081800be05b82a414c0a2050824411808804382000fc07102801300820360178080028008), (193,0x7f03b81800bf05b02c015e0a6050823807c02e), (205,0x1fc0a9053821c0fc036), (210,0x3f81900b805802a413008804381f80d005802a8140040011), (216,0x33c18c0a604b0244110087), (222,0xb883380dc05e028013c09400e), (241,0x68033c160091046022010e010), (322,0x1fc0b705802a414c08803f0104072019), (347,0x1fc0a604b024411008703f015c092047), (360,0x1ae0d5069830417e0b704f027012408a), (430,0x14c06601c40c2055028013408800c), (447,0x4601fc09803f018409204101b8080028008), (449,0x3f81f20d506683040fc07c), (453,0xa0030010004101b80d4060020), (455,0x2980fe06601f80e206102a8140088005), (464,0x7f022010e07e0388144092045), (477,0x2e01600a9053022004a005), (482,0x4001fa0f907303901b80db06102f014407c), (483,0xb803c01de08003881a00a004f), (485,0x36817a0b504f027012408a), (497,0x7f03c01a20cd06002b814209103f014007c026), (501,0x4441e00c004001c40d0061028010407c011), (503,0x7083681740a104e026412408a), (505,0xfe07c83a41520a104382040fc045), (506,0x5701b80a003e01800bc04c0200088038018008), (508,0x5701c40a004f01f00c005e0260100044018008), (511,0x3761a6c1b405a), (512,0xb804641e00c004001c40d005002080e0060020), (515,0x1fc0f006002dc1600a9053026011008003f01a00c20500248080028008), (517,0x76033c19a0ca062024411804c), (520,0x7603ac19e0cd062024411804c), (522,0xb881f40d804101800a804800c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x743040680a14028100358008804fc0dae03d3001a81b540316013703728083e0b760ba6801ac0044027e007d02b181ba40dae075b02b381b740ad606c503d081e8c0d9606d903d2826dc188a06f505ed8274c0d7e079f007e800d40d86003785dd82d2a006b079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c012e03d3009f81b5c14be03ad040180eec02660131007e800b400fa0563037481d6c0ace06dd0379826c4135a09c304e5827440f3a038501bc80c6c07b207e703f281f74079e0b0f05ab827540ed6071b00a082794006a0037045281b4a026f042b009b81b42036f003b01a181b4a0317035301d78083c005a013f003e8158c0dd206d703ad8159c0dba056b004b81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0300c580a5415e2074b03c8806dc055e06c300f782eec05e7018f046840abe0dda013f003e8158c0dd206d703ad80f4c0ab60097040680e1406f203f301fd81fd4104e03cf05db81b4a031706dd03cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606029f0154807bc072602b703738084c0315020f8008800b4027e007d02b181ba40dae075b02b381b740ad6009703cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c160607cf01a081bb40eda0791014a80a7c054e02af0179807bc0282080d007e81b54075e0285036480e4c0dce0601045f8090c0dc6093b012b8094c0a26020f0219c08a408430c1b037240d060dd206d703ad81b740f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181e740682029503a181e4c190a06df0371814ac0a6e06e702108087404b6026300c08062c11de01ef037f82d5c000e00fd040681b240daa035301d782eac056e034b0372810b60a06096881a0c0aac0682052b029681b7c084f071d020fc1e4c03410341815780aac08420407036f81c7407b900118016804fc00fa0563037481b5c0eb60567036e815ac0abe03d302ad81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0304e5827440022029f015380aa4055602af00f78050c028a074903a181d040ed2076d03b381dac0da606ed03ec8167c07d207cb04ea8275c134209a501a080f740a5604078297814dc083e06e681eec1b7c03420241029681b9a068306ed03698167c07d207cb01f681e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0303798101c10ae0bcb053b8218c07ba06d5047e82714021205e704e081b240dce094701a080e3c1371040783768167c0dba079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0bba0c01051181b9c06f206c9000380e86045601808008c00b4027e007d02b181ba40dae075b02b381b740ad603d302ad8025c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181e74052a0af103a581d0c0f220145037680984029a019500f782034036e06d501d080e4c070a037900088108407e6035503dd80fec0dca07f5046882d5c079d03a180ca8053c0f2206ed03a281cfc0e9606dd03648001c021203a08008c158c0dd20793036f8159c0dba079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c027e007d036b81d6c0e86014500a6807bc0f82080d013081e440dda078f03a281cfc0e96002d02b58157c07a6055b004b80e4c070a0379037380fcc084203fb020380eb4076607bf03db80f8c00220bbb019b410860dce0791037681e4c0dbe0c85029b8107e116e06e28203c06540dba079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0f3a07f5041380f3c0da60b5704f28060400a2003b029080dc207f707a503d1817740b660bb881f9c157c0ab607a503cf81e840f460a2503e48174c0baa0b0080dbc00b4027e007d036b8158c0dd2056b02b38025c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181e74075e03f301a9806da07e706dd03ad8053403de080d00ca8053c0f2206ed03a281cfc0e9606c9000380a14074309e500c082fb4005e022b037181b4c0dce0c8501a2c209c180101b782b181ba40f2606df02b381b740f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d30581804fc00fa06d703ad8053403de07c104068065404c2074b0016815ac0abe009703ce80e4c070a0379037380d140dc60455010e8220c04a6018b00db808f406e5034581d78158c0dd20791037681d140e7e074b02b381b740ad6055f01e98156c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181e74190a059d0289802d416ae03cf03fa82e740bb60a250511817040f92081901fd402d6032a09e500c0801440103034501b8400b6027e007d02b181ba40dae075b02b381b740ad6009703cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606070300ad8057c02c6070b036f81b8c000603a101f9800b4075e008103e0802d4083e0c0703738101c0a26038501bc80d4c084202a7014a82bd4190a06ed02448122c0b3a032700fc813c40da20aef0211c20a40f910421800181b5c02860145014281da4156206d2820fc1ba40dae075b03a58215c052a06ed0153805be0eda0144805ac04fc00fa002d01d780fcc012e056303748159c0dba03a103cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606015f03718000c02b606df036b81d6c0ad603d3005a81b4414be013700b781d2c0ff20857042780a54079e06ed058080a9c0eda0adb00a080d4c055b01210364405be027e06d7005a81b44026e0a5f02b381b740f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d305818056c0dbe008103e0801f4005a03af01f98025c0ac606e901d08057c0dc6070b00b181c0c02dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x79d038b819bc15e202a3015382774014a038b0019803bc11a606d280c3c1ba40dae075b0142403b60f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181b74000e06e9036b81d6c075e013700c582344030e06e50231816ec06b603f700768297c14aa028585a581b0a031706e9036b81d6c0552019500c780a5403de) (ReplayFast.packedGroup 1 0x18b81d6804c401fa0187018d80f640fba07e503f382e940dd2075b03cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606))))
def a13 : List (Nat × Nat) := [(8,0x1fc0f907482a414208704001f80a003e), (22,0x7f03e41d20a9050821c0fc045), (26,0x1fc0f907482a414209904382000fc050), (27,0x2aa03c018009004502000e20680280124082038018008002200a), (64,0x6c035417009904b0220030015), (90,0x14106c03541900b804c825811008403401400920440120030010005), (118,0x1fc0f907803201800b805b82a411008704001f80d005002200fc040019), (155,0x1fc0bf05b81f808203f), (183,0xa0030010007d02080f8060020), (195,0x3f81e00c004802000fc06802800e0040008), (197,0xfe07c83c01800be05c02d81600af054821c10007e034014008804101f80dc0520240100064022008), (219,0x1fc09904a81f802a005), (263,0xf906b82f81700b7054826410e036), (342,0x1fc09803f0104072029), (377,0x8883200d00570280124088008), (418,0x3f41f20ec070837016a07c), (464,0x14806401a00c20500248110032008), (494,0x2980fe07e837419807e036014008800c), (505,0x7e83ec1f20e90548278138087), (509,0xfd07d03e41d80e606e02f010e07c), (515,0x5801fc0fd070037419a08003f0140092020), (527,0xa603300e205c028013408800c), (528,0x2000fe07c83d01b00b704c81f80f0056), (529,0x34c1960ba04f027012408a), (531,0xa603300e205c0280134088005), (534,0x3e41ae0b704c8250110018), (537,0x8003f81f20f406c02dc13207e03081640ac049)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80101f6807460bba072d042682372013306c9001680e4c0dce0391036b80c240eb60395040681b7408320011004b81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0303ce825d4123a090d01e48240c049203b303fc81f6c0daa026100d68297c013206e300af80874117e038f022a8094c0dda0a8900b9c12f407c500998364800b4072206d7004b810640f4207a303d2800440f3e090d04068240c0daa0a5f005781b4c0ed2075b01ca80e4c0dce030901248055404c203c903fa81fe4123a07b703dd81efc07660975035f81bec0d8a06cb036c826dc188a06f505ed8274c1606026d036e8144c01320371036f806dc01ae05a7006f82b2c0dda040702ed4037e0dbe06d1037381b5c0612079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0f3a00df01f18321c066e0489038b82eec024f016304f24037e0dbe014d013081b9c0612075b03cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606079d025e80cdc0e2e0bbb05ad827940dc20b7f00b1823140cee0531012b400b60dba06c9020c80044012e079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0f3a06c3038b82eec0eba002d0373801fc03de029f012d8039c02e606d70405809b4024e06e301a48144c05520285048e80f24015e090303dd81b4c0daa0bf5000b80744036e06df0376827ac0ede0163006b82b2c0be6029500bd8091201af00df006b80372055302ff02fd80be4046d0285813980d240f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d305818202c04da06c303ae807bc05da00e7014f81b9c17760717045680a740d6205f301478171c0b3a05a502d381bb40da6076f04fc82d4c11da02eb039681d940f12023f035981b7c10aa0597025181b84051206d1050080eb405ca03d703cd8109401c20103036a405ce0dba079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0d86075d00f7805340dce0717036481064061201730405809b4024e06e301a4809240d3e08ac8124c1e940f3e07a103d182434015e0903036881b4c0daa01db83b482c32024f018f03cf81afc0d8a07a103d181b2c0db207a504db831140dea0bdb04e981b74177606fb058181c5c0f3a015f013a827ac04e600390093405ce0dce030900d38063c029a00cb012d81d740f3e06bf036281e840f4606cb036c81e94136e0c45037a82f6c13a606dd05dd81b24083206fb05818076c0a260503029081b8c0dca025500af809d4071e024701248062404e606e100b982474121a03af01d981edc0da206d5057b8297c051a01e9853f82e6a03b7030900c7805340eba06dd0364810640f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d305818076c04e60bb7013a81b4c0dc607d9000182ac403cf07bb01e84076e029a079f035f81b140f4207a3036581b640f4a09b7062281bd417b609d305dd81bec160607170364810640f3a091d048680ebc0f7606d1036a80dc414be0bcf00db82e6c0da6073b053e827ac02be06e28016c1b0c0eba079f035f81b140f4207a3036581b640f4a09b7062281bd417b609d3036e82eec0df60b03038b81b2408320011004b81e74072e039b028c81b5c03de00cb00a68073c005a0273048e82434075e03b303dd81b440daa0371052f806dc13d6072f039d8031c0522014480e7c1b5c0a32041903cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606015b00af8058c0dbe06e300018149415be06d3008a804fc061a018b817d808da027f06d703d281e7c0f4207a305db80e2c14f1011583b480c0401db011500a0400b6034e018f014f81b240a32075d03cf81afc0d8a07a103d181b2c0db207a504db831140dea0bdb04e981b74177606fb058181c5c0832079d046881b9406aa037100db827ac0e7e0727013681b4c0002080f037180a54062202fb061a40046012e079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0f3a056302b38156c07a6056b037481b74027e06d703ad801f4005a0035000880c24061a0301017d81b9c0dda00ed0361807bc0e2e0bbb00c78069c11a2018103728146c031606c901be80e2406aa03f301b8806dc13d6073f039381b4c104e0bb9048280f72031706ed03cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606079d011281b8c075608270369803f60e4e0b2e8076c158c0dd2013f036b8025c0ace06dd001a8004405f606ed018481b9c0602030d0016801f40eb6056b02af80f4c0ab6079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c101a039301c080e34067606c901f98001c01da00fd019b8062c0dc601a582938167411f9018b836481b74044a01a4807ec20340dda06e9036e800d40f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181edc0636031d01dd81b440dc20289050c803f4120a0857029581f9c104208fd03e4822a4030f047d052b403f60f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181b74000e06e903ce81b7c08ae071d03c980a64055202ab04ee8234407ba00310017800cc0dca06e305cc81b4a01db06ed03cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606079d03ff81fec0e3e07c102ef80eac11aa06df029681b8c0da6079300d0800c40e4e09ec801ac079c03b601e900e781b0c0dbe06e1040682b3a0023002d009f801f40ac606e9036b81d6c0ace06dd02b580f4c012e079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0022003503648001c01da06d5007e8297c02620133040180eb407760187018d80f640fd207e501e78062c066e033b0373808ac030202a900ca80a540e860b3880c5c1b5c0daa0a5f00998200c0315) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2e58130809cc080e01270358807e60bca027a8093c1f04054e029500fc81d140f260127024440abe1576026383dd82ac2035f06e7036b80c240eb6080d036e81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0300af808740302026300ca806bc117e0253009f80e3c0dda023d036981f0410ae07d902cf8209c17ca) (ReplayFast.packedGroup 1 0x8dc06dc01ba05a7008d80b940dd9011b83e0809cc101a0791016680a740ce204bd01448046c066d))))
def a14 : List (Nat × Nat) := [(8,0x3f81f20e9054828410e07e), (22,0x3f81f20c8054828412008703f01c40a0018), (26,0x7f02a411008703f01c40a2049), (76,0x3f81f20c8054828410e07e0388140050018), (107,0x9a02d00e803c01b80d4048014), (111,0x28210107f03b01c00d506303001600ae050824411c08c044021c0fc071028013009203e0130090040014), (118,0x14006002000f204101e00d4060020), (126,0x88821008803500c8030010005), (138,0xa003000f207102080d4060020), (141,0xb805042680fe07c83b01d00e006c035419a0b705a02a4132095048822010e08404001f80e2061028012407803801a80c005e0290120080010005), (147,0xa083f81e00ec06e033412208404001f80e2068028012406002f0120050010005), (159,0x2800fe07403001700b0054822010e08003f00d4060020), (185,0x3f81a20cd06002b814209103f014007c026), (195,0x3e81dc0ec075836c19a0aa), (197,0x8003f81f20e806c035417008103f01e00e2041), (210,0x4001fa0fa07c83841aa07c), (215,0x1fc0f907403801900c005c02a412208804381f80e206802a8140040008), (231,0xa003f81f20e80708300152099044021c0fc0710248114060020), (232,0x3f41e80ec06e02f01660ae055828811407c), (237,0xa0020008203701a80c005e020), (243,0x7402e01600a9052025c110087), (244,0x140097030015c080037018408203e01800bc04c011), (252,0x7e83e41e80f1074036016e078), (292,0x5001fc0f907402e01600a9044021c10007e02080c0050020), (305,0xd806a82d41520a704c822010e018), (322,0x1fc0f907403801b00d506082e015209004382000fc0710280124052020), (340,0x3f81f20e806c03541820b804081f80e2061), (343,0x3a01b00d505c02d41600a904c822010e018)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f005a81b0c0eba079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0e2e06c900168147408320011004b81e740e1601b701b881eec0f7a0abb0570811ac08da06d303fc81fd40fb60459004c8114a00df06c901cb81b9c070e014700d3801fc005a051d020c80044012e079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c00de06e300c6806bc039f046b022c811b2035f079d03d081ef40f7e0371055d80d2a031b06df00b280e3a00df007f0364800b40a3a0011004b801bc1526046902258063200df0011036481064072e06e70016814740552034900a380a7c00fe00b5036181d74012e07a503cf81e840f46006f048d8116412be0297023681b840512028b03df81ee40da209570570401be0d920397037380e1c06f60147012d801fc016a0c6700168147408320011004b81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03036f8063402ce046d04b38116c0f7e06e1026882a2c15c20a1b034f817cc0b0a07f5044c801ba031b0097000881b240832002d028e80abc0da60147005a81b0c0eba079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0e2e026d03ce827ac161603c9059181fe401310147803f802d40d86075d03cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c160607170364810640022026d0633800b40a3a009703ce80094004e06ff038182c2c123a090d01e4802bc120607bf03dd81b440ff206d3036a811ac08da03710009811640f96034b027381b840dbe04e302548129c0f2606e700a380aa418fe076f05df80aac125600b7805b80a5a028f075d036b80c24000a0bce804cc1b7c0f26041900088025c029a01a700d080264047e06e701cb80e6c0dae02fb009f40266034e014d00088025c0dda059d01ee8176c16ca05eb003e804fa00ff00b5036181d740f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181c5c0d9204190008809b4005a051d004b81e741776007f037380e5c073606d700f78051c029a030d018080bec039e05c70376827ac0b3e059d0369800e40dc5007f83cf81afc0d8a07a103d181b2c0db207a504db831140dea0bdb04e9802d40d860bbb03ae81bec160607170364810640022026d001681474012e079d003f807bc053e01af004c82474121a03c900578240c076607bb036881fe40da606d501b881f2c036e034b04f58005c02fa06df024f812cc0dc20af501fc806d414be06d6804cc06bc031e014d014f81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0303648106404da051d03ce81a9c04e606a5057a81bb4013209eb00ad8057c0dbe06e302978215c055e059d05b281b4c0b8e06a9009f402660d4a0273035381b240a3a041903cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606070b033c80dc414de07bb037282aec042606d300c6800e402da06e3037081674093e009902e3406be053e079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0d9204190136814740f3a016b054582aec15c206a7013981a940da607f903fb82bd40dda01af04f5819e400720371037181ef40b3a047502e38110c013305e9004c406be02b6015f035181b7c193206e280b5c1b240f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181e740f7e07bb023a80dc402d601b704f54051e0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181b0c0eba01ef00a682eec0492069b013981a94176e0b4b03698041c03360aba805ac1b24005a051d020c80044012e079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0f3a039101ca80e4c070a06d7037381d6c061200b5048e82434015e024903df81eec0da206d3015380dc4036e034b008d8284408ea0147022181b7a023704c50111402d60dce06d7018481d6c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d30581809b40d92079d005a8292c0dc2011b036f81c740f2601af015781b4c0ed2013f0153827d40e5a02e50508811a40f7a07bf022580dc415c201b703fb8279416160a428172c131404460297036880eb400d901af83cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c160606df038e81b9c0dc6023900b280684153202ab00d680844027e06e503698298c0fb204c505f28088c0da1011b852581b840dce079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c04da079d05d7812d4151e06e30548811ac08d2071705858286c0f7a0669044182f1c13bd00b5836481e740f42066b013981a94013207c1025a80cdc0f6a07b903db80dc408ea0abb033c8110c06950099836b80c240eb606c903cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c160606df00ad81e4c052a02a70155804fc071e06d3015781b8a005b06c9020c80044012e079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0f3a06dd0016820340722039501c980e1406f2026d036b81b9c0eb60309004c82d5c04e601af03718144c055e06d303b4804fc02220195008d81b7c0e3a015b005a823440975011b83d2820340f4206c9020c81e8c0f3e06bf036281b2c0db209b7062281bd417b609d305ab81bec1606026d00a8809cc014a008f057081fe40fb607e503fa80a9c0dce011b036880c6c07aa03d9017281bb40f22096b016640b9604e602e5035a80b3205cb059d03d281e7c0f4207a305f782a04103205e503e482bc40af60a24808dc1e94101a07a10364810640f46079f035f81b140d9606d904db831140dea0bdb04e982d5c0df60b0301368054404e600a5004782b840ff2015501538144c055e06d3037381e74010606d501a98046c06e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x71703ae801fc028e014d004c801bc0dae02490585827ac035e044b0157811b40da607bf009f8045415c20309018680bec0fea03ab0373406be0d92079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0dc60169023681ef4110e01ae8124c1b5c0f4a079f03d081e8c121a00af048181b4400d7006b036940266028e) (ReplayFast.packedGroup 0 0x6f83d2826dc188a06f505ed8274c1606079d0136802d40d86))))
def a15 : List (Nat × Nat) := [(22,0x1fc0f906402a414208703f01c40a0018), (53,0x2800fe06002d816807e02080c005e020), (55,0xfe07c83a01b00c905c02c01520a2050826412408a044021c0fc071028010804402000c0048014006), (91,0x2e00f004001c40d805001800bc05600f), (141,0x2e00fe068832412208003f014006002f), (181,0x8883f81d00d806803241700a7044021c0fc0490120060018008), (198,0x14c07f03300fc07103081540a0005), (231,0x3a01b00cd0648318110048), (292,0x2800fe07c83a01800b805802a411008703f00c0050020), (370,0x5c01fc0e806c03441920b005502a412208804382000fc0710360140090030)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f00b48059401be06ed036e811a40dbe045f022d81efc0f720857022e801fc096206e1057081b940da206e7050d81fd40fca07db04618220c07aa023d01858285a01a30117033e81a240f3e06bf036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0503ab80da400c606fb058181e7407220393032d81b5c0dce076901848087c176e08ef015380554035a00dd00c6807ec13ca0745014a809cc00a70a8f036e4006e002e001501b48018c08320011004b81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b030033802bc120606d3036a804140036000700298300c0dba06c3054780e44072606df036b81b9c04720769001fc0c2411dd001b83cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606009700088005406d20017020c824740f7e00df005781b4c120606d50082824340da207b701d98019c04da006f003181e7402fa027d01c880e4c0dae0249037381da414be030901308053c02a6015504f28087c01c60731038b81c6c00c20bff00688031c0192003f045780a240035017d8008802bc0da6079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0832026d00318025c0f3a014d0597809240e2e039103614037e02be016904444005e0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d30581810640022026d004b8005406d2006f003181b8c04ae0067048e82434079200af048181efc0da206d3036a8041401be06c3038b8300c004a014d007380924072e0349037380aa4002e069502f98171c02e705a702ce80c0a002f06e703cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c160606c3038b8300c0f3a0067001282cbc193e025b014f80844052a00170115805f4048a06de806fc005400220257005781b4c0f42079f03d1810640f4a0097048181b54020a03c903fc824340da2091d03db81efc0766006704ba81b8c0d7e06fb036281b2c0db209b7062281bd417b609d30581809b406d2006f003181e7407220393036b809240dce0769052f80a9c02aa0309006e8169c02e603370331819840b8e0005006f8300c0421017383688019c023606dd000b805cc0dbd0257837181e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03020c8004404da0097000a80da400de0365003181d5c160a068d03448095c15760ae1036981fe40fea07f703f281f6c022e028302e38172c0d220267036b82edc054e026100a6809f40726038501bc8196c0c02068f0142813b40bba085d0341820ac0f9204d902ea824da050b06e70642814d4129a06dd00d78290a04cf0015020c81a340022036903cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c16060063004b801bc160a06d3008b80a0c0b8e0691034481d5c0f3a039101cb80d240bd206c3014281bb40e2e06dd03b780094053e00e70597827e4052a0297006e8038c0896077d03c48099c0562076302368281c08b60287814481b82050706d303ab8169c0b3a06ed03b78037402aa00e7013280e4404fb08bb0361409960eae06d7017d82eda04af0015034681e7c0d7e06c503d081e8c0d9606d903d2826dc188a06f505ed8274c160a0757037d82c0c0832001101368025c06d2006f003180ebc075a06d503688051c0da6025702e38169c0b3a06ed03b78035c02aa00e7062d80e44179e06d6812bc051c0da603af036a80434075a06d103df80ecc0d12079f035f81b140f4207a3036581b640f4a09b7062281bd417b609d3058281d5c0df60b03020c809b400de079d03488084404e600a501518054418fa013e8108c1b7408da046b02258110c0dbe071d04ee827ac04460c5a80d7c0b940db9014781db80ebc0d1a041903d081e8c0cfa05a504648226c0b96067b040f800b200df041903cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c16060031001781b8c0da60003046481f64015e0abb02d2819ec1136068d01d78207c0b96002d842f80f92002b0011004b81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03036481064005a051d0633801bc0fde07ed00018202c100606e3036b80054029a009900db82f1c007207bb01a981b4c151606d501f48297c020e059f047480bec0dd9001583cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606006f040681b0c0e2e080303688202c0dae000303718203c0e8e06c90633800b40a3a041900088025c0f3a01ef00128009c0e060b0b000980054123a06e101d780ecc0f7e07bb04af81b5408da046b01b881b7c08a60a5f025381f2c0f26082d03b981b9c074a030900c6808e40f8e07d5048580aac04ca0253012b80a1c051a029505228084404fa0497014182cdc0905009983cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606080d036181c5c100606d1040581b5c000606e303a380534034e00b5004c81c0c17760b0b048e80ebc0f7e06d50236811ac179e0459036981b7c071e07930449830cc0dcd009983cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606071703ce8026402d209ea805ac1b5c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181cec0e4e0725036982474075e06d5052f80514061a0301017d822420133014d03cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c16060717036881b5c0f3a007f00af827ac0e760725048e80ebc076607bf036a811d414be014501fc80c240dc204a70373401fe0386079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0e2e079d0234811b408ba045b023081efc0dc20a8b000980a240e4a01bb04f58286c02ca06e7025881b7a00df06c90633800b40a3a041900088025c0f3e06bf037d81b140f4207a3036581b6400dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b303df81edc0da206d5006f8043402fa039101c981b5c0dce0309052f8087c0286090b0130806b40d0e0289012a80e3c0dc20685057b405f60d86027d0068c1c5c13d5007f83cf81afc0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c140eae06fb0581809b406d2006303ce819f4022e00d10361809f40e2e025b0073827ac1416) (ReplayFast.packedGroup 0 0x3f707d9055d82f94075e))))
def a16 : List (Nat × Nat) := [(10,0xfe07c82a414208703f01c40a0018), (11,0x3f81f20b0054828413208703f01c40a8050), (13,0x3f81f20b0054828413208703f01c40a0028), (22,0x3dc1740b60598288124032), (31,0x7003000e206102e01600a004101e00e0060020), (41,0x1fc0e806c03341840b0051024812208a04401f8090010), (55,0x3f81f20e806c02a413208804381f8032015), (63,0xfe07402e01600a9050826411008703f01c40aa05001a80a4032014), (76,0x8883f81f20e806c03241700b1054822010e07e0388140040014), (90,0xa003f81f20e806c03001700ae054822010e07e03880c004a020), (104,0x88821008802400a0044010005), (111,0xfe074036018c08803f015408a005), (163,0x3e41d00d806a82d41520a704c821c052019), (185,0x4d01fc0f907a835416807e01c00d4048014), (190,0x7f024010807e02801100600240100050010005), (215,0x2e00fe07403601a20b005502a412208804382000fc0710360140090030), (253,0xfe07803a01b00b805a82c01520a104c822010e08403f01c40aa05001800a404802000c8050010005), (264,0x3f81e00e806c035418c08804202000fc05002400c005e0240100050010005), (306,0x14007f03000fc07d03880d4052020), (318,0x11007f02400fc0500180080010005), (323,0x1fc0ce03f01c40de02f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b7062281bd417b609d30581800bc002e022f002a814540316013f00aa80a9c00be0047037281f040e4e079d019d809740f220285011880b4c0be202950139805ec123a09e503db80a360e2e03368142c30140db9025d83b4800bc0e4e06ed02f38215c05a60b750165803720317030d01808062a045f06d703b481d6c01d2014f00fa804fc0a120c428066c025c00220015000d802d40f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d30581800bc0e4e006b00828005c0f3a041301ce81b9c019a022f0115801540542025d04f08057c02b60163037181b7c06920285017c80e0a050b06df03e081b8c0dce0253012a814c4050a06e1018e81294118a033703fc8215410ae075d01e480b340dd90285836f81f040dc607a503cf81e840f460a1b05c980a14097a028b0368824340eae08aa8145c1d44185d028583d281e8c1326048903fc8213c07a203b10419408be012e0011000a8005c0036006b008280e74019a06e7020981e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03001781c9c0f3a06dd009c81b7c045e025d00d482784031a016703718259c0a1a02a903728292c042e06e10141c286c14d1022f804b80044002a0017000d801ac020a041301ce80334027206df03c981b740dce00b503cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606002f039381e7400be005504918011c045e06e303728292c06be045d05398050c0dc20c0f0193827b4183a0aad0472809040dda03b10613404e60dba06e7005a81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03001781c9c0f8204b5009c80a0c1246007f05d781b8a050706dd0373802d40f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d30581800bc0e4e079d012e803a413c204450234811bc0a1a0501022d81efc0dc606e5037082aec07a208c3050581fe404cf0a890376404e60dba04b503e081e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0303ce82a3c066e050d028f81ee40dc600550237805a413c100cd83738104c016a079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c005e0727039b81c7c0e8a073103a081c5c0e3a0707036f807ec00aa02a1012e8033401d20191009c8099c0dba0053025a814340a020337037181b940f6e031d055d80f440dc200dd050581fe4118602bf011e831fa04cf0267013980602027307a503cf81e840f46091d048680f24120603b303db81b440fea06d5019b812f4094a06e1014480a5c018e03090185804e408810267825a80cdc0f6e031b018e82a2c0da206e1013981a9404af0289014c4014e0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181c740dbe07170029407ee0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181c740dbe07170115808bc00a501f5805a81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03039381b5c022a013f018480c3405f606e702e380b4c0dda06e302cf8047e0b420b908082c0e7c00f900b583d281e7c0f4207a3008f8041200d7001b000b800540022009703cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c160606c3038b81d7400e6002500328053401ce00630136801ac016a019b0082c045c020a0a7880cdc1e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03038b81e74165e002f00328264400be00470372814140286015f011581b8c060e06e680a1c1e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03036e8117408da00df022581b8a016b079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0d86075d038b8009400ca014d00738018c04da079d036981f64015e0abb041182f94075e03b303df81b440daa010d059f809cc0dba007f0235811b408b206df00b3805f4006200330371802660b4a03e8803fc1afc0a1a051f0371800c417a5007580fa80b2c132e06e28035c1e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03000d80044002a0017036181d7400e60717001280194029a00e70031809b4012e06d705a4809240242006b036a80ebc157606d3001781da4022a026504c88017c01ba00e303768146c0b4200748035c1b5c0d86075d03cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606071700128053400ca00e7003180924024200cb003581b4c0fb20abb05f280ecc0da20a5f059f8050c02920291053f401ae0dae075d03cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606006301248048404da002f058481da4027e099b008a8099400be051b01868171c0dda00f102d08167c01c1006382068106c08260403036980ed40dad001b800b800540022009703cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c160607470405820341006013d036b801f41692027d0368805340036040d0201801aa0037079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0e8e013d0406809f400ca00030371800c40d86080b036b8006c0a360bd30090804240336091c800dc1e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0303a38203404fa014d000181b8c1006080b03ce8006a002f001500088025c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181e740832006301b4801bc002e074700018202c101a0803009e81b8c04fa014d000dc0264016a06dd00af805f2002f009700088005406d2006f0031810640f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181e7404da0017000d81d5c160a0689003f807ec0da5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75b02d38167401ba06ed00aa80bec167101fb85d781b72027300cd004b80044002a001b005a81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b030017801ac020a0017011780154046206e70115807ec02710231804b80044003600cd036b81d6c00d60105000a802d40f3e06bf037d81b140f4207a3036581b640f4a) (ReplayFast.packedGroup 1 0x79c1b640f4a09b7062281bd417b609d30581800bc0e4e079d00a78054c02aa09e5002f8038c0e6207170078803cc066e031b018f80326019206d08117c1b5c0ed2))))
def a17 : List (Nat × Nat) := [(11,0xfe07c82a414209904381f80e2050), (13,0xfe07c82c41520a104381f80e2050), (41,0x1fc0e806c02c012208804381f809000d), (49,0x28013408c03f81f20b905482600fc0300100064010005), (53,0x1fc0f9054828412008703f01c40a0008), (58,0x2000fe07c83a01b00b803f01d40b2045), (63,0xaa811807f03e41b20c904c02280fc0380100064022005), (76,0x7c83541780b805a8290128034), (90,0x1fc0e805802a411008703f00e406a019), (100,0x12e07f02b80fc03e01800a804c00e), (102,0x3f81f20c1054828410e07e038814006a008), (121,0x5041fc0d005a02c0144098049024411808a044021c0fc04401e00e006e03501800880400190090028010006), (130,0xfe05082440fc021), (143,0x2680fd07c83d416805501e00e006a005), (156,0xfe07c835419a0b8054828410e07e038814006a008), (161,0xfe07403601ae08804381f8090045), (197,0x1fc0f907403601aa0b804081f80e2041), (205,0x11107f03e41d00c1054826011008703f00e006a0240100064022008), (250,0x5002680fe07c83a01b00c005c02c015208804381f80e203c01a80c0040019), (253,0xfe07403601aa0cd04882200fc048), (279,0x3f81f20f506a83001680a103f01c407003701a8090032014), (299,0x17007801c40d8068028013c06002f), (307,0x3f81d80d0066831011807e03e01840ba055), (321,0x2c00fe070035810006102c013c09a020), (322,0xfe07403841ae0d0044021c0fc048), (325,0xb803c0100071036014009e02f), (326,0x6802c012208e046022001a005)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d105f280ec400ce074b042a82b0c10a606df02cc81bb402b6023f060e800bc00660c0903694019e0dd2059502c8812741682032b025e81b840afe06df042481c7402b608010411820940da606ed0017827b41559004783748203c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181e740ff207d902c881b4c097a002f005a8019a0087079f036281e840f4606cb036c81e94136e0c45037a82f6c13a606bf037d82c0c012e0011000a8104c0dd205f3000d801e4101e026d03ce802bc123a090d01e48240c0da603b303df81b440ff206d50017802d40b2a0591024e82d040a9e0043036e808ac008e0391025e8019e00aa0061836f81c7402b609e08023c1b840da6002f036881b0c09a6074f0009806d404fa076f00328032c01ce00e30030803c4018100438374828ec1282050d036181b7c0e9e017d00ad8327c08d9001b83748203c0d7e0b0500038300c079206dd03618005e0ff20a3a800ac0044012e079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c002a001b002381c0c0dfa070105828001c18060067005781b740d8606d30082802d4002e050d00fd8292c00d606df0370813140676079303738010c035e0413048680f240da207f9014580aac17660a9f0147c1bb40513024100fac167416c901af836e8143403f606df03c981b5c03ea07690153827d40e5a01ae8103c104c16ca00a983fc80f2200870309036b8104c0551001783cf81afc0d8a07a103d181b2c0db207a504db831140dea0bdb04e980054008e0c03036180414003600110582802bc0da606fb05818001c0dba06fd038181bfc012e06e3000b8292c151e06e1036f81e4c00d6033b03738010c043e018d011c81b5c040e0203054c8104c057e00e88035c290c08d6005f83fb82582008706df03738087c031a02390184824fa002f00970008800540036079f035f81b140f4207a3036581b640f4a09b7062281bd417b609d3002382c14015e06d3005a8300c0d860105037d82c0c000e06dd003381bfc002e0227028b814040dce06e5002f8104c080606d7036a81da406120043059c8016e029e005a802fc1b0c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d30581825d4123a090303db81b54066e0043025a8016c0352018c8023c006c002e001500088025c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181e7400d60105002381b4c081a00af055d809b40eae03af01d981efc0f6e06d500868017c0dc6003100548029404e606dd008d8089c0a2e00550373806a4031a07c1025a80a1608de033700b481c5c13c1011b836e81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0303ce8037c00a6046b04f6812d4067600cf80c681b9a0153079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0062079d005482fb4168e005503728089c0286005304f14017e00360011002381b4c015e0015004b81034157603af036a804340fb20be5036881edc0f7e03b303ab81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b030136801ac020a001702d28017c02360273005280a8c015200cf01378062c01d206d701ce81b9a04df04fb028a81b9400af0043002b4033e021a06d103ab80414019e0295014e819c4051e028903708012c095e05f3010dc0cdc042307ff02cb4012e009606d68067c1d2c0e8600cf059c81b5a02370047036981694012e040d000881f6417ca06d1000d82aec0f7e00af03ab81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b030136801ac020a001503ce81b741422050d0614812ac098a033b0029811b40dbe06e103738112c01d2011b010880aac00660aad049c8209c0dd900e9817f80336061605c6802fc1d5c054e01510052809cc04de06dd0508814340236033b02e380c2c0dcd004780358041400360017000a80044012e079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0f3a07270017802d4019a00e9036f81c74027206e300fa8053c003e09e5002f801540dba0c9f00238259c0dc901f5836b81da40eb6011500a0805240612030d017d81b9c0dda050902ce82d1404f606d505e78297c0266019181d682faa0273079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0e3a002f039381e74045e016504f0403a6019a06d703b481d6c012e0011000a8006c016a006b00828005c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d30581804e40dc6021b0117803a4029e0191009f8092403ea030903738145c09fe06dd03728057c04e608d08117c1e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0300178041400be0055049182fb4008e022e810dc025c002200b5008281e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03020181b540436014f05a38248c17da022f837281b9c06760284810dc100c0daa06d703b481d6c012e0011005a804140f3e07a1059c80524179e0309018680bec14be0133037381bb4075a031b01ec80cec0702038d02958215c0fce07dd02ed824140f9205c30440404e6019a06d703b481d6c012e0011000a8006c016a079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c005e0727003580414002e013902068100c0daa022f010d80154029e0b3900a482f3c0612030d017d8297c026606e7037680eb40636022585a280f62043707c1036b81da4012e0011005a81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b030017804140f3a051500fd808ac044a021b037381b940676038101c681494069a0c1f0276813540f9200f300a482f3c14be013301d6809760636023183ee80f6201e7079f035f81bec0d8a07a103d181b2c01e5) (ReplayFast.packedGroup 2 0x17382d380bda00df041300088025c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058180ebc0daa010d017880da40d1a006f00a38171c01e3017303694019e0456079f036281e840f4606cb036c81e94136e0c45037a82f6c13a606bf037d82c0c012e0011000a8104c0dd205f3000d801e4101e026d03ce80e44008e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15020981ba40be6001b003c8203c04da079d01158019c0d86071703aa82d5400ca00e7003782aec07a206d303fc800bc016a0b2f00cd8056c06d2068d036f8171c036a) (ReplayFast.packedGroup 0 0x6785818025c0022))))
def a18 : List (Nat × Nat) := [(10,0x7f03e41520a104381f80e2050), (11,0x4001e20e80648294122070), (13,0x55408003f81d00b8054822811007e0380064012005), (33,0x7f03e41aa0c1054828410e07e0308140050019), (35,0x10007f03a01520a504c024411008703f01c00b00490120080032008), (37,0x14007f030015c08003f00e006e020), (43,0x11804c01600ae03801b8080032008), (45,0xa082600b0038010006402c014), (47,0x74031c1600a9046822010e028), (48,0x2320fe06602100fc0490120050010005), (51,0x55407f03e41aa0c1054828411408703f01840a00490148064014006), (53,0x7403601a00c905802a41220880438120050010), (55,0x26811808003f81f20d506082a414e0a104381f80b00290120080032011), (84,0x3b41d00b805802a4110028), (102,0xf907a03a01b00b804081e00e2061), (103,0x14c07f038019807e03881540a0005), (116,0x7c83d01d00d805c02040e2061), (120,0x2680fe07c83d41aa0b403f00e0048014), (121,0xa083f81a00b4058026012208c044021c0fc04401e00e006e0350180080032008), (141,0xfe074036018c0b0050824411008703f01c40aa0500240090028008), (156,0x1fc0e8050826012208804381f80aa04d01c00d4032008), (185,0x2680f907a835416807d01c00d4048014), (200,0x5f02c015e0aa054824410e02e), (250,0x3f41f20ec06e035418207c), (259,0x3f41f20f407403701820b005482200f8028), (264,0x4001e20ee074034016008d), (269,0x2000f107703a01a00b00488238110010), (274,0x8003f41f20e106a82f81600af05302380f802e), (279,0x2300fe0740284130091044021c0fc05501c00d4032008), (280,0x2f81760b0057829811c02e), (302,0x5f02ec1600af053024410e02e), (311,0x8c03f81f20d906a82600fc03801b8080032008), (322,0x11907403401920c6058024411c08c04402100aa0480120050010005), (324,0xfd07c83b01aa0c103e01840ba04d), (327,0x1fc0f9076035418207e03e01840ba04d)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6df0165c1c74057f0795011fc08fc173d02ab8257812f40dc206df0153c1c740547015b0556408a60dd206bf053d816740bca04bd02628171c0dbe06dd011482d5c02b602a1813c80602001306d7011581ba4101e024900048144c053e06d3009f80bf4060a05f5011b40a7e0a260147855d8051c055d000983748203c0dae022b012481b2402420009036981f64157605a505f280ebc076206d5002580bf4060a05f503768171c0b9e04fb045082b620013079f035f81ba4101e06d70115809240d8a07a103d181b2c0db207a504db831140dea0bdb04e981b24160a0121037d82c0c04da0009009f81b5405fa030502fa80ebc0dda03d1053d81674098a05c7036e81454008d022b83d281e7c0f4207a303a981d34121a06d08083c01f40dae06e9040780044012e079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c081a041b0201810640da606d50364800bc020e029d000481d4c0e9a06d101d680c6c12a207f703f280cdc07b2054f03e9804cc0283043103e180e9a0013079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0d92002f036b81da40e4e06e9040781e7413360bcf00a08297c026602fd01d680c6c0dda03d9053d81f94097a04c501e681b7c0dba0009038e8056c13c2022a814ec1ba40f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d305818053c035a022b036e805e4053304c5014bc29ec0dd9022b83648001c06fd0179836e81434129e04c505258014c0dbe0469055a81b82020f04190364810340da6041b036b81ba4101e0011004b81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b030199829ec0dda02fd05f48085c045606e5053981b72004f0043003e81b5c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181b0c0eb20027020c81b2418060093813e80194029a00e700314009e0086007d006581b5c0d86075903cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c16060717000a81ba400220097004980ebc075a06d503688297c020e05e502fa81bb40eda0b9b00a6807bc004e06dd055e808b2020f06d1036b81b0c0eb2079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0e2e06e90407805e4020e03c9012481fe4029a0595001381274045b001303704041e0dae0a5f036181d640d7e0b0b0083809f4029a004b04cd80c14035f08cb0369405e60dae06c303ac81ba4101e06bf02c8829ec0ff206ed01e480bf40eda0b0b0083805e201970513028482d2201270043036b81b0c0eb2007d000a81ba4101e0011004b81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03054582aec07a20b0b036981fd404fa0769008880534028202fd0182817d40dda03ab02ce82d2400cf051302e34010e002a06e9040780044012e079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c082605f301368010c0d920c67028980e44072e037b01c380abc0d8606d300d782eec00ce022d054580f440eaa07f903fa809f40b2a0591012d8032c01ce049d026981b84036a0acb03b78024c036e037101aa80a560dca0a1b0148c084c15cd009383aa81b4c101e00dd006b80444012606d5022081094085206d105a080306002600c08116c1e7c0d7e06c503d081e8c0d9606d903d2826dc188a06f505ed8274c0d860bbb03648104c101e0513015781b4c0df60b030136817cc0f3a03af01d681eec0daa06d101b881d3c036e027d00be8039c02b606df042a806d41596021583b78035a00cf079f035f81b140f4207a3036581b640f4a09b7062281bd417b609d3036182eec0d920513037d82c0c0dd2080f013681e74128206df00ad80854075a07bb036880dc40e9e0066810ac1e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0303748203c128206df00ad81b0c177606c90289809b40f3a0a8b01e881d540d4e07f900be8171c0b92059500db81664107e0371053780d4c15b101af836181b240a26079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0dd2080f0209809b40be6079d036e8064c157a06df0370808b40ff207f503ed8165405220967023681b941436045f03de811840f7e03710545806dc1616075500be809f404b601c300d78171c0b3208330451815d40da201bb8009806ea035f02150357806ba052306df03cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c160606c3038b81b240a260413022580a4415160b0b03aa809f4034e0aad037682a040b3a044103508171a052306df03cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c160606c3038b81b240a26041301d681eec0da2037104378139c09c601a70556831fa045b06dd036181b240f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d30581809b40f3a03c901e882c2c0eaa07bf03dd811b406e2044b0033c06dc02f90043800a81ba40be60413040780044012e0067036e8143400860b1d026281fe4037f046b03df80f4200870067036e80044002a06e9004b81434157a06e103cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c160605f30407825040dbe071d00218104c00360079013681e740d860755058a8019401ce01bf01e881efc00de046d01168112c0b8e0b2f02d281b4a037f079f035f81b140f4207a3036581b640f4a09b7062281bd417b609d3036181d540dba0011000a81ba4012e0abd037081bec1606041302f98006c162a01c3012d8203c128206df038e801e404da079d03fc81f640b2a059103698153c016a0b2f00cd819fc02860687023681b9414360461010b806be04b2019d80ce806fa00cf004303cf81b140f4207a3036581b640f4a09b7062281bd417b609d3035f81bec00cd) (ReplayFast.packedGroup 2 0x79f036281e840f4606cb036c81e94136e0c45037a82f6c13a60b5703748203c06aa07b501a980d5c0dca0337036a8084c0cd6025500c480604048e020b004a81b8401ee0913052f40bb60f8206bf03cf81b140f4207a3036581b640f4a09b7062281bd417b609d305ab81bec1606079d038e819b40d02015b019b827940f6a02eb80db80dc205cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15500a981e7401ba0aa104f28169c056202b903a281cc40e2e071b02e582d3c066e083f018d80c74063e06d105a0815fc018600c5009a804bc0eee0087043d402560d7e) (ReplayFast.packedGroup 0 0x87817e804440ed2))))
def a19 : List (Nat × Nat) := [(4,0x5001fc0f907403541800b8054824411008703f01c00c2020), (19,0x1fc0f906a82a414209004381f80c2050), (33,0x1fc0f906a83041520a104381f80c2050), (51,0x8003e41e80e806a82e0132078), (67,0xa083f81f80f907883bc1d00e006c03541a00b805a02c012208c044021c0fc07d030814008804202080d406002901200880400140090028010005), (73,0xfe07c82e415209804801f80a00300100064010005), (74,0x2c014809b03f81d80e8070034015209904b824411808804382000fc070030814009204402080e0052020), (96,0x12e05701b809e03e01800bc04c011), (101,0x3e41b20d50600284120020), (131,0x7f03e41aa0c005c82a414209104381f80e0061), (160,0x1fc0e006002fc16c0a104f026007c020), (163,0x7c83a01b00d505c02d41600a904c822010e029), (188,0x2980fe07c83c41d00d5058024411008703f01f40c2048), (206,0x29c0ce03701780ba050027813408c045), (215,0x2000fe07c83a01b00d505c01f80f0034), (221,0x14e06701b80bc050027811805e011), (223,0x3a01b00d006482e01600a9052022010e048), (266,0x9a02d00fa07401b80d4048014), (276,0xaa814807f03f41f20e806c03541700b004882280fc0700308140052005), (277,0xfe07402e015208804381f8082031), (278,0x1fc0ce03f00bc02200f), (287,0x2980cc03e81b00c20500268124018005), (328,0x16007001f40c205e02b8140092020), (330,0x5801fc0e006b01f80fa061028013c092020), (331,0xfe07c83c41d00d005801f80f8070), (332,0x1fc0f907883a01920b004881f80f8070), (334,0x14107f03e41d00d5058026012208804381f80e006102080dc040014), (335,0x3e41d00d505c02d41600a904c822010e029), (336,0x14806401e40b00500248110052008), (337,0x14c06601f40c204f0268124018005), (339,0xa603300fa0610278134092005), (341,0x2980fe078834412207e03e8184092005), (351,0x14c06601f40c20500268124018005), (357,0xa603300fa0610280134092005), (370,0x14c07f03300fc07d0308140092005), (373,0x1fc0d805c026412c08803f006002a005), (374,0x14107f03601a00cd05c02c0152099048822010e07e0268124052024)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14d00c7807740832026d00be806dc00720bc703698140c0a3a00af0372806240302016d004d81b84012a05f306048166c114e0ac302b981652012b06d3037381b5c14be0bfb00a481bb40e92009382cf82592008f002f037380eb40da203af036a81edc001206e3000a81ba4101e0011004b8011c0dbe07c1025e82154066e0a7b02c881d3c0dda05f302fa81b5c117e0a5f03b682b42008f00090371800bc0dce021d03cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c1606015f01d781b54076603ad01d8800540dd2080f00088025c0f3a071d00498104c0be60391013681b240062000704f08011c00aa010d01e44024e0dce0239036881b5c14be074d004980bf40eda0ad1045c4024e0da206d703a68297c0dd206ed053d8179410a604af025e816541682057f04228010c0da60bcf00a9806b4011f00c7003ec1ccc03410043841382352005f03af036a81efc001206e3000a81ba4101e0011004b81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0304a9817c400e606df038e800bc020a039d01c980cec0dae06c9053d81644021206ed03a582fb4035209788017c00540dd20953036f8025c0f7e007301d681b440f7600090371800440d86074f0017800ce023a007c8017c1e7c0d7e06c503d081e8c0d9606d903d2826dc188a06f505ed8274c0d860bbb037d82c0c0e3a015b040781e74175a01dd020c81464178e026d04f540026002a06e9040780044012e079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c001206e7001981b0c00860419063380e5c0dae0759001780ebc075a07bf036a8297c00e601ef00a68266c0492029f0369401ce0dba006f825f82caa005f0015000481b9c006606c3002180e5c0dae075903cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c160606e90407800440832026d06338254c0dbe05f102848025c0f3a08f1057082a2c0da607f903ed82c2c0b2a0591013e8018c097e054b00a681c2c005e01b7001c821c408ae037105b980d4c0b3206d504518297a00870015000481b9c006606c303748254c0dbe05f100088025c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181e740d92007306018010c11e206d30393800bc00c60413036b81d6401250063836181ba4101e03d1054581fe40eaa059100be812fc01ed004383cf81afc0d8a07a103d181b2c0db207a504db831140dea0bdb04e980054001206e7001981b0c0d920c03003981ba40be2080f00088025c0df60b0301d681b440e9e0c5b00328053401ce006301368010c015e02490369802d40335004383cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c160606c90601801cc00ca014d01d681b440e9e00e700318029c075e06d501d980044012e010d00528010c141a02d303698066c0dad004381d781b54021a03ad003980b54059e006f0025400ce0dd20953036f817c40a12080f00088025c0d8a07a103d181b2c0db207a504db831140dea0bdb04e981afc0f3e010501ce80e4c067606d70364829ec0b2208b5037681fac0ff207ff03b68010c075e03ad01d981edc0daa06d105a08297c066e010903a78052418060153006381cbc0066040d0057819d414190043836481b5c101e079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c07a208f101e68106c080606d3039281d4c160a06d50019821c4179e0a5f009982faa006706d3036481e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0303ce8007c01e606dd0013c327c08d10009800a81ba4101e0011004b81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03002181b5c00fa00270083809b40012014f00aa8023c0d920033054582aec02420b05036981da4005e029d006e80154160e06d502d381454042e0c5c8019c1b24035a019500ab80544029e022b03cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c160606e90407809b4075e03ad01d981edc0daa029d052f804240dfe002f0019809bc0da600af02d2808a4014a08970376805e40556027906068172c0cca0673007d4023e002a004300138041c00fa06e9040780044012e051301c980e1406f2008f03698051c015d008f828980024035a015500a681b5c0456079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0dd2080f013681e74011e00af04ba82474121a03c9048180ec40f7e07bb03db81b440ff207f503f281f6c0daa013102178025401c60179015580cdc0e2e0bbb00618279201c706e903d281e7c0f4207a30376816740bca0aeb02f08165401a70a8703e4402560dae0101009881da40dd2079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0e1600dd00718169c01a60095025e813140dbe00f780ad81b72012b079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c193e070b038381c0c0dae06e9053d80cdc0b260475037682d6c0dba0afd037080b9402b605cb02b98231410660523042d8294a011f06d703b48144c001201ad00ca8055402a2022b03cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c160606e90407809b4053e0111011481bb405fa017905ab80aac05ca07c1042a8164c05da009503858058c01ba0aa10247812240b4e084701218172c11de0bf9041f805ec0dca00a502da8023c106600c583ed80f42012b06e9040781e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0300d6806540a2602290376805e4055602e5042a8164c0f8202fd008880a7c02ae02610115809b4012a00870061c00bc05d5008783cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c160601ad0376805e405ca07c1015582d5c010d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f304a081b7c02ca00110209809b4012e079d01c881474014b017d023682c2c08a6009b841a80f22012b0031036481474178d0047801781b9c075a06d101d781b540f7603b1000481b8c002a06e9040780044012e079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0f3a015f010e8011c0d86071703a782eec004a) (ReplayFast.packedGroup 0 0x30e0d9606d903d2826dc188a06f505ed8274c160606dd000a81ba4101e))))
def a20 : List (Nat × Nat) := [(4,0x7f03e41aa0a9050821c0fc050), (19,0x3f81d00d806a834019208803f012008a005), (23,0xfe07c83841520a7050821c0fc050), (25,0xfe05081f8042011), (33,0x4001fa0fa07c83b016a07c), (35,0x1fc0f9054829c14208703f0140092020), (49,0x4001fc0e807082e01520a6048022010807e038014009a0240100050010005), (55,0x3e41e20e10648318110048), (57,0x7f03e41e20e106302200fc048), (62,0xa603300b8050026811005600c), (67,0x5041fc0fc07c83c41de0e807003601aa0b805a02c012208804381f80c2050022010406a0300148090040014), (71,0x29812e06602b80dc05c028013408803e01800bc04c00c), (73,0x3f41f20bc05a82a4128034), (74,0x1fc0f906482e012c08803f015402a005), (77,0x74039418a0b805802a4110028), (82,0x15501fc0e806c03501980c906303081700b0054824011408804201f80a004802200c004802000a0044014005), (97,0x3f81f20d406303041520a2050826412408a04381f80aa05002400c00400140090044014006), (98,0x3a01ca0b805802a414c088), (105,0x7e83ec1de0e607203681840a204f027012408a)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f03ce812a408b60abd0237828440a3a06e30364805a40062017c8008c1b9c0d86002f03d281e7c0f4207a30639807b403c201d500f281b7c0dc206dd042a8158412be0b4902f980026102605908003c025c00220007001a81ba4001200b5036180494002a06dd03738147403aa0c68805ac025c00220007001a81ba40012080f03d281e7c0f4207a301c9813340dce00b500928078403aa06dd036f8257c0dc100b5805a8073403b20022805ac1e940f3e07a103d181b740a3a0a4b054781b84038e06de801ac00d40dba0063036182034099200a5028b81b9c03a601df0011402960d8606dd03d281e7c0f4207a3052582a3c0dc201c9036f4018e0dba01d700f8807b40dc206e7022d82ca20013000700088025c101e0009001a81b74003606c300eb807b40dc206e7022d801ca003701f3000d81b9c03a601df00f68008e0dc20acf036f4006e0dba07a503cf81e840f460073028b8116c0dc201c900eb82a3c0dbd000984078001c00220097000d813340012095302f8800540dbe059103ff80cdc0f72031d0039807140dc1000980088203c000e001b0266829ec0dda0063036b81db40d920097001781e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0303ce81b9c05fa00a5038b804940046000900f0807540dba06df037082504129e045b055e81b8c08de051f02e2800c402d20981013682794024202488052c1b9c00360063036b80044101e00070266829ec0dda06c9004b800bc0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d305818038c0dbe07c1042a80cdc0fa207b7018e80e9c11e206e103e781b4c039a0489005a81b74088600a503714038e099a080f036481e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0303ce81c7403b201c7036e81b8408b6031d055e829c408de033700618147c0dc6016703fb81714006203c9013682c1401bb0121002ac278400a90063800381334101e0011004b8104c0be6039d02c881b9c0ff207ff042a80f440dbe07b700f080cda0037080f00038025c005e06c3009281b74002a06e705a4807840be60941036f40056024a06dd04a9801cc0dbe045b00e581b82001307a503cf81e840f46075903a781d540dae0c1703684001e00220097001781e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03000a81ba4101e001b047881b4c0e4e0007003181b9c001206c900718300c016a0b4902098066c15160755013e400260f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d305818001c0e2e00090371800540dd20097000d823c40da6003903938203c0022002f03ce8106415c20a8b03fc82c2c0eaa007904f2805f40666039102c8817d4027d007980b48059402be06df036e812cc0a3a04688031c001c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d30581800240dc6001503748025c003608f10369800e40e4e0011001781e7412a605f1036f801e408320393054582c2c00c50079800481b8c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d30581800540dd20953036f805940be20007038b8025c003608f10369800e40e4e080f0008800bc0f3a06c90601802d413c2013905f682f4c03660227025f82b32000f001503748025c003608f10369800240dc6080f000881e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b030361801e412a605f101ce80e4c0676038d036f81b5c0d920591008981fe4027203cd000382fc200f306c303cf81afc0df606c503d081e8c0d9606d903d2826dc188a06f505ed8274c160600090371800540dd20097000d823c40da60039040780044005e06e700718106407220385057082a2c0dae07f903fa804440ea60769003c82b5c02be021d05fd81bb414f605e5025e81b7c04720a4102d08284a00f3001503748025c003608f1036981b9c01c60391036b81da4002204190545804440f4a080f03d081e8c0f3e0ae103fc81afc0df606c5036581b64136e0c45037a82f6c13a60b03000481b8c00720727001781e7406d20b050346801e40b8e0591058e81a2c097a06dd006e81b7c02be071d04f34038e002a06e9004b8006c11e206d3000481b8c101e0011001781e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b030364802d4014a06ed053d812f4098a06df036e8001c027100a5810f800e40e4e02bb03b7823840e0608f4803cc1b9c0da605e502fa81bb4008f09350019c097c1415002f8019804140d85001b801781b9c00360079063381b220037002f037380eb40da203af036a81edc0f7e00090371800540dd2080f00088025c008e06dd000d81b5c0e9a00a503618030c098a05e5023580cdc0dda051d028f8171412ea06c9008682fea014b03ad03688006c0dae074d01d781b5414be0047036e800bc0dce07bf000481b8c002a06e900088025c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181c5c014a05e502fa81bb40476076d00a280984035a025301108037c08d60abd025981b84155a06de8052c0eb40da2001b036b81d34008e06dd001781eec0f7e00090371800540dd2080f00088025c0f3e06bf037d81b140f4207a3036581b640f4a09b7062281bd417b609d3058181e74128206df00b28038c16920419028e809b4012a00a48071c1e940f3a04c5051d811bc018f085102294006e008e06dd01d681b440f6e001503748203c0022009702f98030c0e9e001a8061c1ba40d8604c5051d801760ffe0336800dc1e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03004b800240dc607bb002381b7408260095000a81ba4101e05f304a081b7c02ca071d0008809b4005e06e701d781b540f7e079d006181b24003609e1010f82f4c008b0045002e4030e001206e303cf81afc0df606c503d081e8c0185) (ReplayFast.packedGroup 2 0x6fb058181c94005e046b022e81b9414360217012a82b9c0dda0a7b01498027411f2041703698167c01d10035836481b9c0a1a051f0280801fc0dc606e5050d8045c11860a65057381b4c047a06df0376821540b3e0c7e800ac1b740f3e06bf036281e840f4606cb036c81e94136e0c45037a82f6c13a60007036781b0c16160755037d82c0c0e4a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x12b008b8171c0b9206d50369816ec0b4a06e5053281b8a012f0813036e81b9c0f3e06bf036281e840f4606cb036c81e94136e0c45037a82f6c13a60007036782c2c0eaa) (ReplayFast.packedGroup 0 0x16b))))
def a21 : List (Nat × Nat) := [(3,0x1fc0f9054828410e07e), (4,0x4001e20ec0740340182070), (8,0xfe07c83c41c00a1048021c0fc051), (10,0x7f03e41e20e8067828412008804381f80a0048), (13,0x7f03e41e20e8058024411008703f01c40a2048), (17,0x1fc0d0058024411008703f0138098010), (23,0x7f02840fc021), (25,0xb082d00fa05501c00d4048019), (26,0x15502c011807f03e41e20e006c832418209804501f80a004f0148080022005), (34,0x11804c01600720370100064028008), (35,0x7002d010007d03081540a003801a8090040019), (42,0x4c02100b004401c009004001900a0030010005), (46,0x3b41a00b00488238110010), (49,0x1fc0f9074022010e07e0388144090011), (60,0x1fc0f907883a013208803f015408a005), (75,0x5802500fe07c83c41d00e006c03401820a1044021c0fc0500278120032011), (82,0x3f81d00d8058022010e07e0388144090010), (90,0x16008003f81f20e8070036017007e030813c09a03901b00a4040019), (97,0x2000fe074032416008e04401f80e0010), (99,0x7883b41a80cc0628308108044), (110,0x980420160088041014809004001900a0030010005)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x45f03de81184011a03630077802440b8e05c9042c816740b460833056181bb411320b890451815d40da200138009829aa012305f302fa82edc0dad008d83698039c029a00a7036780dc417ea041d020281b5c014606d5043881da40625003983ce81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b0300178001c0d9e0725036181d541616001100328013c0da60109036f800c40dba051d000a81b840e2e002500d380534014e025b0373805f4155a003900db81bb40dc605e50001816740222037105fa80384083a0405036b81dcc088e08fb005181b5410e2046d03f280244011a0a5f00998044e0f7203d88088c1b9c0f3e06bf036281e840f4606cb036c81e94136e0c45037a82f6c13a60007036782c2c0eaa002f01b080d540b8e06e50077c291c059e08da8070c1bb40dc6059d00018214c0bca06d3036e8147401ce014d005381e7c0d7e06c503d081e8c0d9606d903d2826dc188a06f505ed8274c000e06cf058581d540df60b030392800bc06e20bf5020e810140dae00a3004e81b5410e20bb703b481e0c14be00ef014980b3c01c20b8903bd8228c04fe07790086c0b0c05810109836e812cc129e0b59037181114020f003900be4013e0dba0065028e800440f3e06bf036281e840f4606cb036c81e94136e0c45037a82f6c13a60007036781b0c16160755037d82c0c0e4a002f03ce8103c009e04b304a782d6408d606e3022281ef4012a017c8027c00c40dba0065028e81e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03036f8013c00f2016703718041608da005183de829f2009f06df00328103c006206dd028e80044002a06e1036181e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03038b8001c0d9e0b0b001781d54004a01a700538096c0dce072503ce805f4155a01b7037682a6c14de05e502cf81b540dca05c7060c80b3c148d0031836e801940a3a0011000a81b840d86079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0e2e0007036782c2c005e075500128069c014e025b037381c940f3a036501b38041402fa0b2f0028800c4009e06d30371802740b4a094f036f82ab40dda05e504298209c0b8e05db0167814d404a50105836e814740dce079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c00f20143037181b941436094f02258085c15ce0259036f81bb4012f059d05194019600220015037081b740d86079f035f81bec0d8a07a103d181b2c0db207a504db831140dea0bdb04e982c0c0e2e0007036782c2c005e0755001280814014e0065012d81b9c0e4a079d036482d240be60035004b812cc0dbe00b5004e803dc0da6010185978264401f70143062f403de0be606e70204803dc0b8e02d5059e80b3c0dda025304298090416c900f782d4816940dc60031010f803ce047200e380b28080a016b06e7020b804340169) (ReplayFast.packedGroup 3 0x703cf81afc0d8a07a103d181b2c0db207a504db831140dea0bdb04e981b3c16160755011981b9c005e06fb0581817240b8e085902ce8168c0dda02e5042a8013c0daa05bb02dc800c4106606e10251801960ae605968027c1e7c0d7e06c503d081e8c0d9606d903d2826dc188a06f505ed8274c0d9e0b0b03aa81bec16060725060c8040c04e600a302ca8020c007308a30368400c6052a06e68012c057c020d0015836181e7c0d7e06fb036281e840f4606cb036c81e94136e0c45037a82f6c13a60b03038b8001c0d9e0b0b001781d540022002500e180534014e025b037381c940f3a06dd000a81b8400ca051d00188013c0da60109036f800e40e16007900a18059c0dc606e5050d811b40006))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6ed00be8214c14f6003b00278165410ba057902758119c09a500a380018001c005e07a503d182154009e05910417820c40b6a085b025181b8400620a9703764020e0006) (ReplayFast.packedGroup 0 0x1dc08cc0b7e03c1036880ff40daa009d01398000c0dce00a3036f80b9402b6))))
def a22 : List (Nat × Nat) := [(9,0x14e06701b80bc04f026811805e011), (10,0x3f81f20f10740380142090044021c0fc048), (18,0xfe04802100fc055028012406a0300120080010005), (24,0x2c00fe07003580fc07d028013c092020), (28,0xfe07903c41de0e406102880fc02e), (29,0xb0053025010007f03e41ee0f107403901c00d806a82e41500a1048021c10807e02a014009203801a80c00520240100044010005), (39,0x9404001fc0f207883b01d00e405802a010e07e02480dc06a011), (40,0xf906c035418e0b504c822010e018), (50,0x8003c41d80eb074034019e0b0), (65,0x58029812808003f81f20f107403801b00d505c028410e07e028012406a011), (70,0x11107f03e41b00b4054026412c09404401f80600240100060028008), (72,0x28010107f03e41e207e01a80c0052020), (75,0xfd07c83601aa0c404a01840ba04d), (90,0x5802000fe07c83a01c00d806081f809e04d01c80a4040019), (112,0x4441fc0f907883a01c80b4050826412c094044021c0fc07c02a0120030011), (113,0x15406a01d00b805802a8134028005), (119,0x5802500f907002a00f206102b814009e03501800a4040008), (121,0x15406a01d00c205802a8134028005), (123,0x1600aa03f81f20f107403801b00c105a81f80d20500268080032005), (125,0x3f81d00d8044021c0fc06102c812008a019), (128,0x11808883f81d00d804c022010e08403f018409003801a80900400190088030010005), (130,0x7c83a01b00d5064831016a099044021c090018), (134,0xb483d00f807803a81c80c8054), (137,0x6382f81600af055029810e02e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1625 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1625 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1625 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1625 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1625 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1625 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1625 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1625 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1625 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1625 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1625 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1625 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1625 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1625 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1625 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1625 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1625 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1625 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1625 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1625 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1625 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1625 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1625 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1625 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1625 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1625 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1625 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1625 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1625 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1625 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1625 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1625 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1625 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1625 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1625 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1625 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1625 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1625 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1625 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1625 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1625 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1625 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1625 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1625 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1625 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1625 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1625 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1625 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1625 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1625 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1625 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1625 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1625 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1625 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1625 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1625 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1625 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1625 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1625 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1625 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1625 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1625 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1625 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1625 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1625 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1625 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1625 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1625 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1625 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1625 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1625 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1625 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1625 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1625 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1625 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1625 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1625 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1625 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1625 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1625 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1625 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1625 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1625 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1625 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1625 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1625 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1625 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1625 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1625 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1625 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1625 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1625 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1625 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1625 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1625 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1625 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1625 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1625 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1625 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1625 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1625 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1625 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1625 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1625 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1625 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1625 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1625 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1625 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1625 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1625 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1625 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1625 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1625 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1625 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1625 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1625 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1625 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1625 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1625 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1625 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1625 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1625 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1625 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1625 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1625 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1625 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1625 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1625 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1625 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1625 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1625 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1625 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1625 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1625 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1625 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1625 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1625 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1625 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1625 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1625 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1625 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1625 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1625 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1625 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1625 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1625 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1625 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1625 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1625 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1625 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1625 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1625 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1625 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1625 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1625 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1625 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1625 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1625 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1625 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1625 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1625 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1625 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1625 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1625 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1625 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1625 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1625 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1625 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1625 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1625 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1625 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1625 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1625 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1625 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1625 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<1625 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 64, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<1625 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg177 : ∀ i : Fin 64, outRef (11328+i.val)%2≠0 → outRef (11328+i.val)/2<1625 ∧ newAt (outRef (11328+i.val)/2)=(11328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg178 : ∀ i : Fin 64, outRef (11392+i.val)%2≠0 → outRef (11392+i.val)/2<1625 ∧ newAt (outRef (11392+i.val)/2)=(11392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg179 : ∀ i : Fin 64, outRef (11456+i.val)%2≠0 → outRef (11456+i.val)/2<1625 ∧ newAt (outRef (11456+i.val)/2)=(11456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg180 : ∀ i : Fin 64, outRef (11520+i.val)%2≠0 → outRef (11520+i.val)/2<1625 ∧ newAt (outRef (11520+i.val)/2)=(11520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg181 : ∀ i : Fin 37, outRef (11584+i.val)%2≠0 → outRef (11584+i.val)/2<1625 ∧ newAt (outRef (11584+i.val)/2)=(11584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11621) : outRef i%2≠0 → outRef i/2<1625 ∧ newAt (outRef i/2)=i := by
  by_cases he0_91 : i<5824
  · by_cases he0_45 : i<2880
    · by_cases he0_22 : i<1408
      · by_cases he0_11 : i<704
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
          · by_cases he5_8 : i<512
            · by_cases he5_6 : i<384
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
              · by_cases he6_7 : i<448
                · have h := routePg6 ⟨i-384,by omega⟩
                  rw [show 384+(i-384)=i by omega] at h
                  exact h
                · have h := routePg7 ⟨i-448,by omega⟩
                  rw [show 448+(i-448)=i by omega] at h
                  exact h
            · by_cases he8_9 : i<576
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
        · by_cases he11_16 : i<1024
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
              · by_cases he14_15 : i<960
                · have h := routePg14 ⟨i-896,by omega⟩
                  rw [show 896+(i-896)=i by omega] at h
                  exact h
                · have h := routePg15 ⟨i-960,by omega⟩
                  rw [show 960+(i-960)=i by omega] at h
                  exact h
          · by_cases he16_19 : i<1216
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
            · by_cases he19_20 : i<1280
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
      · by_cases he22_33 : i<2112
        · by_cases he22_27 : i<1728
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
              · by_cases he25_26 : i<1664
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
                · have h := routePg26 ⟨i-1664,by omega⟩
                  rw [show 1664+(i-1664)=i by omega] at h
                  exact h
          · by_cases he27_30 : i<1920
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
        · by_cases he33_39 : i<2496
          · by_cases he33_36 : i<2304
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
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
          · by_cases he39_42 : i<2688
            · by_cases he39_40 : i<2560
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
    · by_cases he45_68 : i<4352
      · by_cases he45_56 : i<3584
        · by_cases he45_50 : i<3200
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
          · by_cases he50_53 : i<3392
            · by_cases he50_51 : i<3264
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
            · by_cases he53_54 : i<3456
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
        · by_cases he56_62 : i<3968
          · by_cases he56_59 : i<3776
            · by_cases he56_57 : i<3648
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
            · by_cases he59_60 : i<3840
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
          · by_cases he62_65 : i<4160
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
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · by_cases he66_67 : i<4288
                · have h := routePg66 ⟨i-4224,by omega⟩
                  rw [show 4224+(i-4224)=i by omega] at h
                  exact h
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
      · by_cases he68_79 : i<5056
        · by_cases he68_73 : i<4672
          · by_cases he68_70 : i<4480
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · by_cases he71_72 : i<4608
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
          · by_cases he73_76 : i<4864
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · by_cases he74_75 : i<4800
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
                · have h := routePg75 ⟨i-4800,by omega⟩
                  rw [show 4800+(i-4800)=i by omega] at h
                  exact h
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · by_cases he77_78 : i<4992
                · have h := routePg77 ⟨i-4928,by omega⟩
                  rw [show 4928+(i-4928)=i by omega] at h
                  exact h
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
        · by_cases he79_85 : i<5440
          · by_cases he79_82 : i<5248
            · by_cases he79_80 : i<5120
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · by_cases he80_81 : i<5184
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · by_cases he83_84 : i<5376
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
          · by_cases he85_88 : i<5632
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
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
  · by_cases he91_136 : i<8704
    · by_cases he91_113 : i<7232
      · by_cases he91_102 : i<6528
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
          · by_cases he96_99 : i<6336
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · by_cases he97_98 : i<6272
                · have h := routePg97 ⟨i-6208,by omega⟩
                  rw [show 6208+(i-6208)=i by omega] at h
                  exact h
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · by_cases he100_101 : i<6464
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
        · by_cases he102_107 : i<6848
          · by_cases he102_104 : i<6656
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
            · by_cases he104_105 : i<6720
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · by_cases he105_106 : i<6784
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
          · by_cases he107_110 : i<7040
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · by_cases he108_109 : i<6976
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · by_cases he111_112 : i<7168
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
                · have h := routePg112 ⟨i-7168,by omega⟩
                  rw [show 7168+(i-7168)=i by omega] at h
                  exact h
      · by_cases he113_124 : i<7936
        · by_cases he113_118 : i<7552
          · by_cases he113_115 : i<7360
            · by_cases he113_114 : i<7296
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · by_cases he116_117 : i<7488
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
          · by_cases he118_121 : i<7744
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
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · by_cases he122_123 : i<7872
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
        · by_cases he124_130 : i<8320
          · by_cases he124_127 : i<8128
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
              · by_cases he125_126 : i<8064
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
              · by_cases he128_129 : i<8256
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
          · by_cases he130_133 : i<8512
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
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
    · by_cases he136_159 : i<10176
      · by_cases he136_147 : i<9408
        · by_cases he136_141 : i<9024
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
          · by_cases he141_144 : i<9216
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · by_cases he142_143 : i<9152
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · by_cases he145_146 : i<9344
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
        · by_cases he147_153 : i<9792
          · by_cases he147_150 : i<9600
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · by_cases he148_149 : i<9536
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · by_cases he151_152 : i<9728
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
          · by_cases he153_156 : i<9984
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
      · by_cases he159_170 : i<10880
        · by_cases he159_164 : i<10496
          · by_cases he159_161 : i<10304
            · by_cases he159_160 : i<10240
              · have h := routePg159 ⟨i-10176,by omega⟩
                rw [show 10176+(i-10176)=i by omega] at h
                exact h
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
            · by_cases he161_162 : i<10368
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
              · by_cases he162_163 : i<10432
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
          · by_cases he164_167 : i<10688
            · by_cases he164_165 : i<10560
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
              · by_cases he165_166 : i<10624
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
            · by_cases he167_168 : i<10752
              · have h := routePg167 ⟨i-10688,by omega⟩
                rw [show 10688+(i-10688)=i by omega] at h
                exact h
              · by_cases he168_169 : i<10816
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
        · by_cases he170_176 : i<11264
          · by_cases he170_173 : i<11072
            · by_cases he170_171 : i<10944
              · have h := routePg170 ⟨i-10880,by omega⟩
                rw [show 10880+(i-10880)=i by omega] at h
                exact h
              · by_cases he171_172 : i<11008
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h
                · have h := routePg172 ⟨i-11008,by omega⟩
                  rw [show 11008+(i-11008)=i by omega] at h
                  exact h
            · by_cases he173_174 : i<11136
              · have h := routePg173 ⟨i-11072,by omega⟩
                rw [show 11072+(i-11072)=i by omega] at h
                exact h
              · by_cases he174_175 : i<11200
                · have h := routePg174 ⟨i-11136,by omega⟩
                  rw [show 11136+(i-11136)=i by omega] at h
                  exact h
                · have h := routePg175 ⟨i-11200,by omega⟩
                  rw [show 11200+(i-11200)=i by omega] at h
                  exact h
          · by_cases he176_179 : i<11456
            · by_cases he176_177 : i<11328
              · have h := routePg176 ⟨i-11264,by omega⟩
                rw [show 11264+(i-11264)=i by omega] at h
                exact h
              · by_cases he177_178 : i<11392
                · have h := routePg177 ⟨i-11328,by omega⟩
                  rw [show 11328+(i-11328)=i by omega] at h
                  exact h
                · have h := routePg178 ⟨i-11392,by omega⟩
                  rw [show 11392+(i-11392)=i by omega] at h
                  exact h
            · by_cases he179_180 : i<11520
              · have h := routePg179 ⟨i-11456,by omega⟩
                rw [show 11456+(i-11456)=i by omega] at h
                exact h
              · by_cases he180_181 : i<11584
                · have h := routePg180 ⟨i-11520,by omega⟩
                  rw [show 11520+(i-11520)=i by omega] at h
                  exact h
                · have h := routePg181 ⟨i-11584,by omega⟩
                  rw [show 11584+(i-11584)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11621 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11621 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11621 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11621 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11621 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11621 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11621 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11621 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11621 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11621 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11621 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11621 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11621 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11621 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11621 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11621 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11621 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11621 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11621 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11621 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11621 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11621 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11621 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11621 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11621 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 25, newAt (1600+i.val)<11621 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1625) : newAt i<11621 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
