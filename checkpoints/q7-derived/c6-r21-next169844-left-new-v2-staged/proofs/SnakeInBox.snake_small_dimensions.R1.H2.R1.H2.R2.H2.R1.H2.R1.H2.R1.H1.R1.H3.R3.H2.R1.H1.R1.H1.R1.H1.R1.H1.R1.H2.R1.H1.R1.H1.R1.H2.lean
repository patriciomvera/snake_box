import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1cfc7374230b7c2db0b6b1df4ee8857e15219c8aef1a100003b806403b9ced73b58ed50d803612ca43630de436f2d98b640f44c7b069cae706c4b5908a00dc04b4b632d4cb5204a4b4d04a0b4c29fc4402a009bc27a47ac04901231de47781ba404701206ea02886c602fc3ec0f30113 else (if page < 2 then 0x55fc2fd0bf83150c003070ce93750ce550354095014f6c13a4f680b34df137902c5378861a17b8586154283ca10398ca1444651d82758df54240de137bd1d527d49f437c8df127b508a42249f0378115f37b907e445911831e8c793f08c4c3ef8fbc312cc6841e4c673ea0fa71cc8b31 else 0x27e56245dec9fc5de9618587977656455a52715712563d5a15ef17bd5c197055dc56fd5bf13ad1d547505ac53e787621a685fe16585617074d246921a946a01c557081be93855c106f91c3c64319116a45a8958355e5577869617e855c38c0e383960e4d51410455114f361a48622156)) else (if page < 5 then (if page < 4 then 0x5f1904b430579342a90b642f10c05e490a942d578768ed0be5e4590142ed78c67ee2145b44f56401d02c5ca900a408171e40250285c995db3624e1e58e8e1d3869632386d63464a94192f14d123424d0b87de1f287861da86a218c8606167856965c2954a522934a482a4d6196121626 else 0x71f5c617181c800e8039f10d1bc46f0443810ddc7e71e84326efdbbe6ef4055631d2c94b392e56316220884a1fb877a1ac864218585ae15e60d91be46f51bb47d11fb47a997d47c584b65ed14f453116f680621087d21e387721aa860e16985717a844050fe43ed0f85f0d9255f017c1) else (if page < 6 then 0x780cb452eb1bd52eadbd42ec5bd36f49bd12eb9dfe6f41dfd2c08a5d296caa32a89c9c7285c9b278dd56751083620dc839211c83e7515ce47379cdd748dd20747dcda7365cd8749075a1f847e074887db6f25bc87479d1d6f1dce573846a91ca072773887226e1db861240493126dc63 else 0x754dd507a8105a417105f4175d327841d2b74bdd294345e0f4341e9e7839e74782de73734cf7e3e58f7f3e11cf14101df573d103c79c1e6d3b20f463d14f4479bde6e7945c7636a8dbf36acdb336b4e4f3939c8d392dc897220e4c722dc8a7218d576f98bf02fc8bf834c4d2a34b8d2d))) else (if page < 10 then (if page < 8 then 0x7d05f404d4d3524e693986e6139d6e5df0b765924349352454be5da14be1eb27681d7d47151c9471d1c64829d844835d86481de4d7609208482de4b4841d884825e50760d20c7a8dd857931ec97939ea1454d10a4419108441d13b44fdd4f44e9d5575391387549d4c4505d517551d4d else (if page < 9 then 0x5cd5d0373f1f207409f1f7f65f1e5a6d6ca5b25fde5b216c77f69fd77f5968b5a1d68f72c5cb75a35caf7d75c7757ad5ec57c5c985915c927245c94723d4f453d5f877d8543950e943d510d4417d7df097c21f467d0df427c0df017cfd3b74ec93b54fed3f96f693fe6f65f454ff5bd8 else 0x610183d60ed85d6191d8e6179d8a7ed58628029fb35ff582e7fb97dd5eb97d15f35d5a5f39d5d755dd5f7561d5b746d7645d517605d5575a5d5d79c5e61d375e6dd3674e9d347d45d397d41f537d49f4f7fc1cd65bdd6e95bc96ea5bb57385cd173c73fd73773f97405ce9f225cfdf21)) else (if page < 12 then (if page < 11 then 0x7a3dff368b1e927fda05a7a45ff582599f467299c86715e667f25e657f31fc8819997065ad98d6645e577965fbd6631e546659e5a7ef9e567eea05f6651e587ef208164f190b641993178a592d64c1e2864d9e2e7db5e267da993278a9f69814d92f789df6c64d1e2c7dae05c63d58e2 else 0x822202c7b65edb80c1ac06b0dac57b320237b3a0256b25ed0809e0848269eae6a2da886a1da816a11a836a61a9b7ae9a996a81eb88061a9a7ae5ebd6a8debb7a6da3368c9a3168bda426919a4a7aa1eaa8039ea67ab20106925ea98035ead80460627aae00f826209d6819a23689de8d) else (if page < 13 then 0x2165d1c1d89cd71ab84b771e43a26faa223889222a88ae23088ca23888e623b88f223d88fe2408906242891db426d4deef7bc60907bc20917bce09282a5edc6cb9b2b6ca1b276c99b257b8db3c7b920417b9a0438231b3a7b8a0426cfe0448235af26bb9aed6ba9aec7b5e02d7b6a02f else 0x38d870210960c76d220c66cc1af682d5ab082a1a8d8295a37826da0f675208a65d6063644604680f984480a1808804d7b5801176d7f996fb7f516a07efd66c7eb96037e41f7d516df3e4ef1f004d65ee9498dedd47411107a7107079fcfa479b0ed3791cdc97858c1677f0b4b766ca62)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x48d065441606523de06501938c067320664214c64911fc47d11f047b11e847911dc47311c846e12cc464118845d1170459115c4b2115045212c443f0af9ad20af5a590af19a00aed8720ae82b80adc2b60ad54500acd2320ac42af3dcc2ae0ab4c030b048520a9c4ab0a919265e5526e else (if page < 16 then 0x6b68ae069a0adf669cadd6290ad92b616f52b5d5fa2b5956b2b554522b513394954ad24190ad13e50acf36f0acd302481b206881920608152050810203080b20248561ff87fd1fd87f01fb48551fa1b121985ad41981a5a197d9a51979879197465b5b7465a57e465855a86575144656 else 0x489921f48792194855214497d2134159055414d050413504c4121047411904541110433dacf683d98f643d84f5e3d6cf543d48f503d3cf4e3d24d923644d90363cd873618d853610d8035fcd7d35ecd7835d4bd72f58bd52f50bd22f44bd02f2cbca2f24c102f00bbb2ee8bb76c50ae1)) else (if page < 19 then (if page < 18 then 0x8a5dacb6961a52667599c666986e61b586b61a97485d1d7465d157435b696d95b616d35b416cd57895e157815df57695d6575154b5525548551d544550554054f1423508541f5079418505941050314064cd9af34cc5a894cc19cc4cad3244c853204c61313515530e48c122f48ad229 else 0x2c40d703584d5e2c88b190004aca27d83ce27a07771b217f745c4a0227f86590d1833102482b4041810303fc0fa02280822b9014002d805c83360ca82f20ba8abe0948afa2ad81be06e8af62ac80da0358aee2aa7fedffa8ae62a97dcdf728ae22a87cadf2a8ade2a78ada2a68a7229a) else (if page < 20 then 0x6e31b8a6e01b596f5dbcf6f19bbb6e3db6f3c8cf3d3cf16c367f4f3b5b099fa56e0d6d54b19462e898ff63ed8f82c7d8eb680994d64118f2652190063f16b75f9d3114c249c13f1915c3bc4d66359ceef30d8dcd306596246a8eb4468c3382c843342c6ceaf0cd8ea62c4cd6f0cd4d6a else 0x7b21e3d7b29e3e72b5e6372b1e1b72a9e4a72adc5c71cded871b1dfb71a5df779a5c6b7985df27915c6a7905df178fde3b78e5b9377d9b9177c1b9077b9de57791de37789c857211d277205d7f7209d2570c1ecb7335d8f761dccc7325cc57311b7f712dc4a6f59bce6f31bc56f0dbc0))) else (if page < 24 then (if page < 22 then 0x410ef75a9c3b78e15990049a1909b0d21423d07309a901170f50ad18fcab430211d436e96de3ecde7b7f95fe48265fe38256058821a08081f9e438209e117d5df567849f55817605b77e9f297c9e0547765deb820e06181660558145fe27e25f8b7f85f8a7f8201e7be5ef87a25ed4 else (if page < 23 then 0x1eb8764388ce242d19ba748d405a4920fc91d6ce6706fc1c06d71baa3dbdabd6aec274369075d367039a595d15228d4f6e6530f706fb448e1284f7512899d209c5a5177857653dddddf369cb2e7714b2d36c04a0587448a70a5ddc6d91beb0c3427858f10dc0035c2f3edd6234238fb0 else 0x1944be96e8dc216cb4bde50b82726d952402ff0bdc1270be48a4882b20a8d79672ca1669d1b60775ca066381342494cf7c39819f33dc426b20d1b7301584af6ca50ac711c74212a848366a99b26ea596f2f9849f66d5b092f9daf4638dc752119bbc2efc3192fe545342fca27764d576)) else (if page < 26 then (if page < 25 then 0x3544b372bdd4ef0bac2ed0d4007627489d12b20ac72b189b826dc9b610f843d191864501080cf0a85998674d8f4637993f63758e66395157455915541b13004c053064c153085f857e28a662988a5228b8a2a2878a1a2858a0a2818a0160812901c50de068688d8b7e2ef082955f47fc else 0x58956cc01010e2645c0c85081b072bb843911bdacc07c40b96b619741131ae843a97fc02e03846b3dad1379d4120008e0765a40cd48fc1b45f78ad044d603182e209380cdf6e81a1f0f7dc1f247fc5f0c7c95f112b0cac12b00abf2aecab00a142840a0c2820a0427d00a00250084019) else (if page < 27 then 0x42bcb26667d40801644a603500d3121dc26099846070d845b5075dd068d8de8397883b6b550f03e39c287761c2560f90db20483730dc480211b5a952ca045e111143566fc03a031d43750d1201424c0450021b9411d4450122044837e9b9f20d574955350da58ed6ce5d08e6103451c4 else 0x234b114444b205910336b1dd5113975609a0f423b89aeb37a845a19bd796033882e667844220942882cccb3442ba01241c50eb43f4689207c44f398972230b803b0fb8e5b0da003c0a1c26919d0817)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x80d98b611a0eb70000e9f3b74bd449390b800f4f18126403c12e8acb43350fb4cfceca11e437738d4eb43b3039111f04f856c528a1314887123ceb013dc2d8472cf1611b84917718ca8130d23a133c27122b84d012884fa09dc14313d610212d84bb77d12a702e4488125c49660344a1 else (if page < 2 then 0x11d4afe0c5c46f11c925249c11c713d83bf6764ce41268cf8227d33711d08c809d8498961a5862baa5862300f99120c04312b84811c50f26617c0374639ea50bd11e24d84b2e56e91e19618aa80139cd32cb59df798528913393c3569c4d14a452934e78ce0422449e44291051f288a9 else 0x492e5866f01de296195a50ef1dd8138159f96199f49618cc375b08fc120a5869618ae82bc470e12181445389251031c4c44a3523833a525303855d13bad3a12f584e311a95cd2c443c073608f91c758d079a88860d880402bb9918141827462e049f2bbc4b811e839873acae448b831b)) else (if page < 5 then (if page < 4 then 0x9619916123a5860d8cbd83a010e801110b922f55c8961a5865166586577c4cb961850d1271ab08126586961a58696188a00ede58649a8aeb7394469961993b6df8cc674c65861215c791c790fc5ae9b9a75484775f965869619c2b6471c42961972c961a58670b124a6f393bf9619ba6 else 0x77807009618cc94d6dba713244b23a10484961a5863346586961a586144a586338447175b5cf83a1992b5bc5e714d065861be9e7b7a1448a3d225863aa258648f07214950053644808a4b11b7d477d490570258609d43b601325866e648ca9618ccf961975d2bca5865255ac82bf5250) else (if page < 6 then 0x3a88e9796195a676606fd5cc5cea4965ddc748d75f8088bd577919dd14019e296191ae738a5862a55b8611d849d4cbe5864a2c8f711e0b3f49044c13c6658613002791c6e586723d10696187fe96184e2961a586296c4a47431d44490a586961a0249618af3961901e6e6e58632890ca else 0x74b9b871202586961a58611c1e919619de35758b0564d1bb913297a103884ab12d04bc3469de14f603bd77507185bc1ce9961a0482c315af3b1070a4714ae096193d480edb886e265869618c393a0dac961844d47a184f00ee80457b58ecb47104a34404fe122795dd3a417a43a81dd5))) else (if page < 10 then (if page < 8 then 0x141b855d4e5860e59d0164bdcde9618ec82c2975c013572b3b7caed142d32d2cc452a0e0a5864658f980e30ec5803dcd71455cdc56f55c29618ee43c40f113a4d7511ffc03f7e3d19a74c980012a119f11f44d38038aec0e0592164b4b012c5933b48ec4e111fd5bb573a03832dd917 else (if page < 9 then 0x13c4ae59619265737cae612e5e72961a00a71040521298ae15e44b2f3b59919625c010573cef44d0a5865764b124d791a711cc273013d249826003b829c2f63276586961a5860c30b1043f9e79730979b5cba58614a5aae49c592e79e97df5f7602a524c4fb2c2d4f49618e9d62e6586 else 0x498038f2e904a56e45d4f2b8e586296a5865e68a842b065864d81ced5cdd3ab2b45e5d718046d9618af09619ddd74ac88e961991b9619913121cc4123ecc42574126712f90ad1c5db9514104bf4b0d9de70b848d228658669625860004d7811f8ae296184ea9619d9b80d0ae773a0abd)) else (if page < 12 then (if page < 11 then 0x961a586961a586961a586961a586961a586961a58674c172a9619e01961a58696188f87992586961a0168056586961a586961a5866e3a58680a2586961a586961a5869619b9d239e586961a586961a586961a586961a58680f2586961a5869619d999618cc5961a586961a5865680afc else 0x961827c961a586961a586961a58648625863f8a586807a5869618fe0961a586961a5863370ceb961a586961a02d331ce942e2cf17961a5861242586771ce71961a5869618e7047ba586961a5869619d22961a58696190fd961a5869619d96961a586809e5869619c61961a586961a586) else (if page < 13 then 0x961a586961a586961a586961a58696184a0961a586961a5869618cc4961a586961a586961a586961a586961a586961a586961a5869618ce7961a5869619c10961a586961a586961a58660811ed3d68c196072586961a586961a586538e586961a586961a586961a586961a586961a586 else 0x961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a300961a586961a586961a586961a586)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961934e else (if page < 16 then 0x961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586 else 0x961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586)) else (if page < 19 then (if page < 18 then 0x961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586 else 0x961a586961a586961a586961a586961a5869619ce37012586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586) else (if page < 20 then 0x961a586961a586961a586961a586961a586961a586961a586932e5861f4125a961a586961a586961a586961a586961a586961a586961a5863c555cc3e4e586961a586961a586961a586961a586961a586961a58696184a7961a586961a586961a586961a586961a586961a586961a586 else 0x961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586))) else (if page < 24 then (if page < 22 then 0x9618393961a586961a586961a586961a586961a5869619e5f9618e24961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a5862f9e586961a586961a586961926b3c25dd66e06586961a586961a586961a586961a586961a586 else (if page < 23 then 0x961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a5869619dd9961a5862a06586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a0391c3258696188d3961a586961a586961884a131e586 else 0x961a586961a586961a586961932c961a586961a5869618f4d961a5861f62586961a586961a586961a586961a586961a586961a586961a586961a586961a5869619825961933e961a586961a58696187d6961a586961a586961a58696193589619bc3961a586961a5863d8e586961a586)) else (if page < 26 then (if page < 25 then 0x3a94eec3b955e04ca25869619c1a961a586961a586961a586961a586961a586961a58696184b0961a586961a5863a79de5777a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586 else 0x961a586961a586961a5860efa586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a5869618ec3961a586816a586961a586961a586961a586961a586961a586961a586961a586961a58662d2586961a586961a5863a2a586961a58612be586961a586) else (if page < 27 then 0x6e3e586961a586961a586961a586961a5869619cc179a2586961a586961a5863a06586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a586961a5866762586961a5863caa586961a586961a586961a586961a586961a586 else 0x30c5348961a5867654e7f03712433298cb5961927596184b7662ccb6335258635e47119619b9e961a586961a5866872586961a586961a58673e6586961a586961a586961a586961a5869618701609a586961a586961a586961a586961a586961a5862e2a586961a5869618ef3961a586)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x9b02d80ec03e01c00dc0640169b02d80ec03e01c00dc04c016b703b80fc06fdc07e037013db80dc066027ee037019809f7019809c02fdc07e037019cd425f35094cd016803c01c00d406402400a4d016807401e00e006a0320124d016807401e00e006a03200a4d016807401e00e006a02400a5a81d406a0339902c80e403a01b00cc044012b301d80dc0676603701a80cf980dc06a033ec06e035019cb80dc03e01800bc0540260074b815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260075781bc05e027de03f017809ff017809c01fe40d2039014ca015003801800a404c0240044a015006801c00c00520260124a015006801c00c00520240045481a4052027d202901380264c0a603300d805c027011001b380bc04e007a701b80bc04f4e037014809f380dc052027dc052027003e701780a404f780a404e007dc05e029013c0818408202190028008002100f0070030010a103081040438408202100ee1020808403f2e05701b805e5c06e017003d701b805c00f2e03700f805eb80dc03e017ea05501a80562809401a007003001500900122809402a00700300150090012540aa03500ad501a805400b5406a01d00ac3811c02e00f004001e00a00347813c05e00f9e02f00f803e780bc01e007,0xfc80f640f000ed10ea30e740e460e190deb0dd50dbf0d5b0cf70c930c2f0c000b9c0b6d0b3e0b100ae30a7f0a1b09b7095308ef088b085c082e080107d3076f070b06a70678064a05e605b80589055a052c04ff04d104a40477044803e403b503870359032a02fb02cd029e0270024201de017a014b011d00ef008b005c002e0000) else (if page < 2 then (0x3081740a204da603300b8050026812808800ca603300d8050026812808800ca603300d805c028013409400ca603300d805c026812808800ca603300d805c028013408800ca204d02280376814409a0459a04b02280372c09e04d025eb02781340976c09e04d025e3815c09e047ae04f023801f3815c09e047c5026811400b8a0650268117140aa04d022d5026811400b940aa04d022d0426f4109ad0425f41094d0010004101f00f007003001050018004101f00f007003001050018008002080f807803801850018008002080f0070030010608204082039c105f810407f3e05f01f807e03a01b00b803d7e07f01f80befc0fe03f01bff01f80dc05ffc07e03b017df81fc08203fbf02080fc03ffc08203f00fdf810407e02ffe04101f80be080fc05e01fbf02080fc06ffc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b017c101f80ec06f0207902080e6e40f204101cdc8104072029f204101c80a6e40f203901af901c80d40537204101c80d7c81040720358203901a80a7c80e406e029f204101c80de080e406e029f203901b80d6080e406e0359b02d807c03801b80c804c0169b02d80ec03e01c00dc064026,0xdba0d8c0d280cc40c600bfc0b980b6a0b3c0b0e0adf0ab10a830a540a2609f809c9099a096b093d090f08f908e308cd08b7085307ef078b072706f806c906650636060705d905ab057c054d051f04f004c2049404650437040903db03ad037f0351032202f302c4029602670239020a01dc01ae01800152012400f600c800640000) else (0xc205f027807ff81840be04fdf030817c0af840be05700fff030817c0af840be057027e102f816c09f840be05b02bee81740aa04ddd030817409b840ba04d00eee81840ba055c205d02a8137081740b604d8103c81840b3b20790308167640c205902af903081640abe40c205902bf902c815c0ab840b205702ad581ac07602f01600ae0520235581ac07602f01600ae05200b5581ac07602f01600ae04600b7702f815c0a7dc0b2057023d5429b550a0d5426b55097d54253e40ea05902ad501a807402e01600aa0520225501a805c02c01540a404400a5501a807402e01600aa05200a5501a807402e01600aa04400a6a81640aa015d503a81640ab640aa04500af502c815408baa05d02c8156a814c08a015b20550298056a40d203901680a8053021004aa40d203901680ac053021004b4c0ae055029db02b81540a7a20610288137440a204f026e1028813c09b4f0a0d3c26b4f094d3819c05e028013c09404600753819c06e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460076781bc09e04bbe04f025803f7817c09e04bbe04f025811e9a141a684de9a129,0xd440d160ce80cb90c8b0c5d0c2f0c010bd30ba40b750b470b180aea0abc0a8d0a5e0a2f0a0109d309a50977091308af084b081d07ef07d907c307ad07970781075306ef068b062705c3059405650537050904da04ac047e041a03b603870359032a02fb02cd02b702a1028b022701c3015f00fb00cc009e00700042002c00160000))) else (if page < 5 then (if page < 4 then (0x1e40ee07502cdd81ec07e03b81c80cc05601b7b81fc0ee037f703f81dc0affc0ee05701bff03b819c06ffc0ee07301bfb81e40ee037f703c81dc0afe40ee05701bf903b819c06fe40ee06702bfb81fc0f2077fe07903b80dff81e40ee057fe07903b819fc81dc0e6037f2077039815ff81e40ee073ba85a6e80f403e01e00ea0720320152e80f403e01d40e406402a00d3a81940aa035f503c81d406bea07903a8157c81d40aa035f207503280d7c81d40ca055ea07302a80d7c81d40e6035f20750398156dc0ee03f01c00de06a033013adc0ee03f01c00de06a03300bbbc0de04f017f781fc0de04ffe06f02780bf7819c09e02ffe06f033813f781ac09e02ffe06f035813fe41d2079034da01d007803801a40cc0640245a01d007003481980c80480147481e40d2029f206903280a7c81a40ce029b0855ec2155b0853ec214db08506c2137b084d6c212fb084a6c00e004001840bc05c02c0142c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280083081740b2021fe05f02b813f7c0fe06102fef81840be04f,0xd250cf70c930c640c350c070bd90bab0b7c0b4d0b1f0af10ac30a940a660a380a0a09dc09ae0980096a090608a208740845081607e807ba078c075e07300702069e063a060b05dc05ae05800552052404f604c7046303ff03d003a20374035e03480332031c030602f002da02c402ae024a01e60182011e00ba008c005e002f0000) else (0x344142091047e8824411e08da1048823c11ba20cf048823f3815c09e048023c11400ece057027811e08a043003abc11e087007e782bc11e087af04f823c10f9e091047803ebc12208f007e782bc12208faf04f824411f2208f043803f3c12208f043d7824411e0879f048823c10f880a404a0230110085002404102079030c081e40c20418103f81840830207f03c8106040fe079030dfc2f37f0b0dfc2af7f0a6dfc2837f09bdfc26b7f097dfc2537e07f02000fe07a03b01b80bd7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807dfe07f03780fffc0fe07701fff03b817c07ffe07f03b81bff81dc0de03ffe077037817ff81ec0ee06fbd03e80fc07c03d81c80b403abd03e80f807b03901a80b403afb03f81ec077f607f03d81cef2161bc8556f214fbc8536f2141bc84d6f212fbc84a6f00f804001e40ec0740340162f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3e40f206902cfc81e40ea069f20750348167c81dc0d2059,0xcce0c9f0c700c410c120bbc0b660b370b080ad90aaa0a7b0a4c0a1d09ee09bf09900961090b08db08ac087d084e081f080907f307dd07c707b1079b0785076f075906f50691062d05c9059a056b053d050e04e004b20484042003bc038d035e03480332031c030602f002da02c402ae024a01e60182011e00ba008b005c002e0000)) else (if page < 6 then (0x1d20b9054829f9816c0ae054029c144026b7053821c04fce0b7053821ebc14e087013f382bc14e087b7057829c04f6e0af053821f9c1520a7043db82a414e087af054829c04fce0af054829ebc1520a7043db82bc1520a7e405a02a014a0a20420093801800a104f0270130020e0060028413c09c048008304142091010d08264122021c10508264123820a104f82468413e099048ef02f814009f04b023803df20d905c8267041720a104cdc028013209604a0220031b00a004c825812808800c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a0220031b20b905082676417209904aec8284132095b9050826412bb20b904c825f6414209904bdc8284132097d904c825c12b7209904b82568413209704aec835c132097d605b027812e092043005b5c13209700bdb826412e017d705b826412f32097043805f5c132097043db826412e087d704f826412f6e09f04c825e7c132097043ec8354132095b905a826412ba80b404e025412408400a6a826412a015b504c825402baa0b504c82566412a08500aea826412a085b504c825410b600a004882381180880086802c012208e0460220021a00b0050024411808800868828412208d,0xe090dda0d840d550d260cf70cc80c990c6a0c3b0c0c0bdd0bae0b7f0b500afa0aa40a4e0a1f09f009c109920963090d08de08af0859080307ad0757070106d206a306740645061605e705b80589055a052b04fc04a604770448041903ea03bb038c035d032e02ff02d002a1024b021c01ed01be018f0160013100db0085002f0000) else (0x6082e416e099b905b82d4133f20f705c82def81700b7059029812c036f605c02dc1640a604b00dbd817c0b805b829812c036f605f02dc1640a604b00dbdc17e0b704bfb82fc16e0a7bf05b829c12fee0b7059825edc1660a704bfb82e416e037f705c82dc14f7e0b905b80dfdc17e0b905bdf82e416e0a7f705c82dc167720b7059829efc1720b7059fa02f01700b50590290129780b805a82c814809401a7a02f01700b50590290069e80bc05a82c814809401a7a02f01700b50520250069ea0b50528257d41720b501afa82e416a0a5f505a82cc12b720b505980d7d41720b5059dc82dc16a0b3ba05b02d01660a204900caec16e0b3019f982d4166033bb05a82cc067e60b705a82ceec16e0b5059ff83bc17e0afee05f02c015e0aa053023af81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eef057823c05f7e0af04780bfbc17e0af047d7829c11e02fef057829c11f7e0af053823ebc15608f017f782bc15608fbf05782ac11f5e0ab053823fa81740ae055828811402ae805c02c01520a60520222e01600a90530290110028e805802a414c0a404400a3a01700b00548290110028e905c82a4053720a905280a7a41520a7014dc82a414e029,0xef30ec40e950e660e100dba0d640d0e0cdf0cb00c810c520c230bf40bc50b960b670b380b090ada0aab0a5509ff09a9095308fd08ce089f08700841081207e307b4075e072f070006d106a20673064405ee0598054204ec04960440041103e203b303840355032602f702c80299026a021401be0168011200bc008d005e002f0000)))) else (if page < 10 then (if page < 8 then (0x39c19e0c9063eb833c1920c7e406a03301900c50610113901a80cc0628308108044d5062821408b920c50428117941920c5042ea832418a045d5064831410bca0d50648316000c105f02f01700b00506082f81780b805802800810006082f81780b00500102000c105e02e01600a00204041820b9020c041820b9050e082fc17204180830417e0b9c105f82e4143fc0c005f82e816c0ae04f6002fc1740b6057027807dfc0c005f82e816c09e01f7f030017e0b6057027807dfc0bf05d02d815c09e01f7f82fc15e03fff05f82bc13ffe0bf05b80fffc17e0b704fdf82dc15e03fff05f82dc15f7e0b7057827efc1760af01fdf82ec16e03fbf05d82dc15ffe0c105f80fffc1820bf04fe082fc15e03fff06082fc15f820bf057827f0417e0b701fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc1760afc105f82ec16ff40be05e02ec1640aa01d7c03001720b605a02a0071f00b905b02d015009801c7c03001720b60540260071f00c005c82d015009801c7c82e4132039f905c82a4073f20b905482670417209901cfc8304172099c105c82a4133720b504c80e7e41720b504cdc82d4152099c105c82d4073820b905a8267e41720b704cdc82dc152099,0xe360e070dd80d820d2c0cfd0cce0c9f0c700c410c120bbb0b650b0e0ab70a870a570a2809f809c90973091d08c70871081b07ec07bd078e075f0730070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041103bb0365030f02b902630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 9 then (0x1aa0d304a8157d41aa0d304aea834c18a095f506a834c18bba0d50698257741aa0d3062fa83641aa0d3d906a834c18be40da06a034c18409202979835c1a6053db06b834c0a7e60db06b834fcc1aa0d3029ed83541a6053f306d83541a7e60d706a834f6c1ae0d5069f88344122051d106482440a3e20d10648147c41a20c9048f8834419e091d106783240a3a20cf0648247c41a20cf064f703781a00cf065031811dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c18c08e02777837c19e08fcf063823c09fde0cf063823f7c19e0c7047ef833c19608fcf065831c11fb40ce066032c18408a0257503381980cb0610228095d60db067832fc41d20d1064ec03401920c60620220091d00d006483181880880247403601920c60620220091d00d8068032418c0880247403601a00c90620220091d20d90688327a41a20c9062ec83441920c5e906c832418fd20d1064831f641a20c9063f4832418e0c5d1064831c18ba20cf064831f981ac0ce064031c184046d6067032018e0c2043011b981ac0ce063830810c046d7063821c08f920c7043811f9c1920c7043eb832418e047d7064831c10fce0d7064831f3c1920c7023e7832418e087,0xe090dda0dab0d7c0d4d0d1e0cef0cc00c910c3b0c0c0bdd0bae0b7f0b500b210af20ac30a940a650a360a0709d809a9097a094b08f5089f084907f307c4079507660737070806d90683062d05fe05cf0579052304cd0477042103f203c3039403650336030702d802a9027a022401ce01780149011a00eb00bc008d005e002f0000) else (0x1fc0e006f83681ac0ce02f7f03801be0da06702780bdfc0e006f835819c09e02f7f837c13e05fff06f835c0bffe0df06b827f7c1ae0cf02fef835c19e09fff06f835c19fbe0db06b817ffc1be0db06bef836c1ae0cfe006e83681a80cc04e0173f41ba0d502efe83741b60d5fa06f03701b60d2065016be01c00d906b0350190058f906c82640b3b20c904c8167e41b20c904cec8354132059f906c8354133b20d50648267e41b20d704cec835c192099d906b8354133ec0de06c035c1a40c604b7b03781b00d706903180adbc0d806b834818c09602b7b03781b00d706902580adec0d806b834818c09602b7b03781b00d706302580adec0de06b834818c09602b7b835c12e057d7063825c0afee0d7063825f7c1ae09702bef835c18e097f706b834c12fae0d3063825fdc1ae0d3063ef835c1a6097df06b834c18fee0d906b831f7c1b20d7063ec835c1a60c7fd07a83741abe80dc06c03541a40c404a7a03701b00d506903100a9b80d806a834818809402a7a03701b00d506902500a9e80d806a834818809402a7a03701b00d506202500a9ea0d504a81575418a09502afa835418a055f506a831412bba0d504a8157741aa0c504afa83641aa055d906a83140abea0d906a8317741b20d502aee83641aa0c5,0xea50e4f0df90da30d740d450d160ce70cb80c890c5a0c2b0bfc0ba60b770b480af20a9c0a6d0a3e0a0f09e009b109820953092408f5089f084907f3079d074706f1069b066c063d060e05df05b005810552052304f404c5049604670438040903b3035d030702b1025b020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 12 then (if page < 11 then (0xfd07a839416bfa0f50728357f41f20f503afe83e41ea0b5fd07c83d41abfa0f907a8397f41ea0f305afe83d41e60d5fd07c83d41e7f40f607a03cc1a40b20394001e20ee07603a01600708003c41dc0ec06802c00e10007883b01d00d005801c2020f106882c6020f10748347c41de0d1058c041e20ef068f883bc1d20d18083c41de0e9fe07803bc1d40e606701bbf81de0ea073033815c06eff07782bc0dffe0ef06781bffc1de0e7057ff83bc1d60afff07783ac19fe20ef05781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833fc41de0e7057f883bc1ce0cfff07883bc1cfe20ef07581bfc41de0eb057f883bc1d60cfff07883bc1d7f40ee07603ac1940aa0357c03c01d20e607202a00d1f00e907303901900a80347c83a4192069f90748324153e20e905481a7c41d20c9034f883a41920a9f907883a40d3f20f107482a7e41e20e9064f483941920a9f90748394193e20e907281a7c41d20e5054f883a41ca0c9f907883a41cbd20e706481a7a41ce0c9054fc83a41ce0c9f1074839c0d3e20e907382a7c41d20e7064fc83c41d20e7f607703a01ce0c6053019bd01d80e80728310148064,0xd740d450d160ce70cb80c890c5a0c2b0bfc0bcd0b770b200ac90a720a420a1209e309b30984095408fe08a80879084a081b07ec07bd078e075f0730070106d206a306740645061605e705b80589053304dd04870458042903fa03cb039c036d033e030f02e002b102820253022401f501c6019701680139010a00db00ac00560000) else (0x8083f41ea0edfd07d83b41bbfa0fb07a82f6020fd07d82f6020fd07d8377f41f60bb03dfe83ec1b607bfd07d83ac0f7fa0fb07582eff41f60eb06dfe83ec1e60bbfd07d83cc1b7fe0fd07d81effc1fa0fb05dff83f41f60dbff07e83ec1d7fe0fd07d83ce000f907b03d01d00d805c4001f20f607a03a01b00788003e41ec0f407402e00f10007c83d81e80d805c01e3e41ec0f407403601700788003e41ec0e806c02e00f10007c83d01d00d805c01e3e41d20b903cc041f20b903cc041f20e905cfc83d4172079f907a83a40f3f20f507482e7e41ea0e906cfc83dc172079f907b83a41730107c83dc173f20f707a81e7e41ee0f505cff03e01ee0f2073035816dfc0f807b83c81cc0d603b7f03e01ee0f207302d80edfc0f807b83c81ac0b603b7f03dc1e40e606b02d80edee0d705b81dffc1ee0b703bff83dc1ae077ff07b835c16ffe0f707382dffc1ee0e706bfb83cc1ae0b7ff07b83cc16ffe0f7079835fe41ee0d703bfc83dc1ce0b7f907b839c1affe0f907b82dffc1f20f706bff83e41ee0e7f907b83cc16ff20f7079835ffc1f20f7079c041fa0f907afc03d41e40e406a02d00e9fa0f505a81d7f41ea0d503afe83d41aa0b5,0xdc80d980d690d3a0d0a0cda0cab0c7c0c4d0c1e0bef0bc00b910b620b330b040ad50aa60a4f09f809a1094a08f4089d0846081707e707b707880759072a06fb06cc069d066d063e060f05b90563050d04b704610432040303d403a503760347031802e902ba028b025c022d01fe01cf01a001710142011300e3008d005e002f0000)) else (if page < 13 then (0xcc80632e096cb805b2a094ca805322010c7823b1e00ec48222000fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e03681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b834c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c80622020fe07c03c01c00c00404041fa0f1040c041fa0f1060c041fa0f9060c041fa0f9078c041fe0f1060c041fe0f9078c041fe0fd060c041fe0fd078c041fe0fd07cc001fe0fa07b03b81bc0be8003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83dc1de0bfff07d83bc0fffe0fb07782fffc1f60ef06fff83ec1ee0bfff07d83dc1bffe0fb07b83be020ff06f81fe020ff06f82fe020ff077837e020ff07b81fe020ff07b837e020ff07b83be000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807c8083f41ba0bd8083f41da0dd8083f41ea0bd8083f41ea0dd,0x29882972295c29462930291a290428ee28d828c226ca24d222da20e21eea1cf21afa1902170a1512131a11220f2a0d320b3a094208eb08bb088b085b082b07fb07cb079b076b073b06e4068d063605df0588053104db04ac047d044e041f03f003c1039203620332030202d202a20272021b01c4016d011700c00090006000300000) else (0x7f83a415e07f03480bfd418a09503a811402bf20d504781e40aa00f804201008203fe0feff81fbfa07cfd83ebf607afc83e3f2078fb83dbee076fa83d3ea074f881c3de0eef781bbd20e8f481a3c20e0ef837bbe05eee8373ba05cec8363b2058eb835bae056ea8353aa054e9834ba6052e88343a2050e7833b9e04ee68333960cae481238e0c6e3811b8a0c4e28113820c0e081037e0bedf80fb72038db82db6e036da82d36a034d982cb66032d782bb5e02ed482a352028d3829b4e026d0828342020,0x61b05d2058905400529051204fc04e604d004ba04a4048e04780462044c04360420040a03f403de03c803b2039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x300126040c0020004ed8126036b601b004ed0126034b401a004eb805c013a804980a28c1274601398049806260030013fe04801f8021f809003e0043e01200780087802400e0010e00480180021ac09002b00435012005400867024009c010cc04801300219009002400430c120010900218043001200400085b024006c010b404800d00215c0900170042a0120028008518240021200230084c024003001093048004240026010fe03f002ff011607cfc03e002fe0116078f803c002fc0116070f0038002f80116060e0030002f580ac00bd402a002f3809c00bcc026002f20116048c8024002f00116040c0020002ed806c00bb404580d2d006800bae017002ea0116028a3005cc022c03130018005c8022c02120010005ff83d41d207f03a81a7fc1f20d703f81e40affe0c706081fc08e041,0x99e097c095a0938091608f408d208b0088e087908640842082007f107c2079307640735070606d706a80679064a0628060605d705a80579054a051b04f904d704a8048604640442042003fe03dc03ba0398037603540332031002ee02cc02aa0288026602440222020001de01bc019a017801630141011f00fd00db009200490000) else (if page < 16 then (0x1f80a303e7e01f0047f00a303c7c01e0047e00a30387801c0047c00a3030700180047ac056011ea028c0a9a8054011e7028c09d9c04e011e6028c0999804c011e4028c09190048011d1810f00146040c0020008ed8146036b601b008ed0146034b401a008eb814602eae017008ea0146028fe04c01f8031f809803e0063e013007800c7802600e0018e004c0180031ac09802b00635013005400c67026009c018cc04c01300319009802400630c1300189802180630013004000c5a0260068018ae04c00b80315009801400628c130018980118063f812607efe03f004ff012607cfc03e004fe0126078f803c004fc0126070f0038004f80126060e0030004f580ac013d40498153500a8013ce049813b3809c013cc049813330098013c8049812320090013,0x929090708e508c308a1087f085d083b081907f707d507b30791076f074d072b070906e706d206b0068e066c064a0628060605e405c205a005710542051304e404b504860457042803f903ca03a803860357032802f902ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0xe00600180081ac0c002b01035018005402067030009c040cc0600130081900c002401030c180040c00218103f816c07e01b7e02d80f8036f805b01e006de00b603800db8016c06001b6b02d80ac036d405b015006d9c0b602700db3016c04c01b6402d8090036b602180db0016c04001b7f02d00fc034fc05a01f0069f00b403c00d3c016807001a7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034c805a01200696804301a6002d0080034b605a00d8069fc0ae03f00bbf015c07c0177c02b80f002ef005701c005dc00ae03000bb5815c0560176a02b80a802ece057013805d980ae02600bb2015c04801757010c05d800ae02000bad815c0360175a02b806802efe05401f8051f80a803e00a3e01500780147802a00e0028e00540180051ac0a802b00a3501500540146702a009c028cc0540130051900a802400a30c150028c005401000516c0a801b00a2d01500340145702a005c028fe05181fbf80fc023,0xb580b290afa0acb0a9c0a6d0a3e0a1c09fa09cb099c096d093e090f08e008b1088208530824080207d307a407750746071706e806b9068a065b062c05fd05db05ac057d054e051f04f004c1049204630434040503d603a703850356032702f802c9029a026b023c020d01de01af018001510122010000d100a20073004400220000))) else (if page < 19 then (if page < 18 then (0x6c4358ff03f00fc07cfe07c01f80f1f80f803e01e3f81e007e0387e03c00f8070f807801e00e1fc0e003f0183f01c007c0307c03800f0060f007001c00c1fc0d603f015bf01ac07c02b7c03580f0056f006b01c00adc00d6030015bf81a807e02a7e03500f8054f806a01e00a9e00d40380153801a806002a6b03500ac054fe06701f809df80ce03e013be019c0780277803380e004ee0067018009dac0ce02b013b5019c0540277f03300fc04cfc06601f0099f00cc03c0133c01980700267003300c004cd60660158099a80cc02a01333819804e0267f03200fc048fc06401f0091f00c803c0123c01900700247003200c0048d60640158091a80c802a01233819004e024660320098048fe03f010ff018607cfc03e010fe0186078f803c010fc0186070f0038010f800c0043d602b010f500a8043ce027010f30098043c8061812320090043fe06001f8081f80c003e0103e01800780207803000e0040,0xaf30adb0aac0a7d0a4e0a1f09f009c1099209630934090508d608a708780849081a07eb07bc078d075e072f070006d106a206730644061505e605b705880559052a04fb04cc049d046e043f041003e103b203830354032502f602c70298027602540232021001ee01cc01aa0188016601440122010000de00bc008d005e002f0000) else (0x56025ab015eb01780afb01780ae9404b9406a025d40520259c0477c07e01ffc03e00ffc04201f8403e017f403a015db02ddd80ee7c03f6c03f4c0271a00d9a01d006cd00680165802e3802400f3802400f7004801fc0120078a009002d4012005a3011c3801e1400bc00b74ab99080d52aa64203752b8507ed54aa141fb552aa5ba95c883c6ea5733552a99b995b883a6a654e20e9b995c8d4caa46e956fa0ddaa553e8376e9570b54aa85b855b68356a154da0d5b855bed42a9f6e456da0c9a915368326e456e3522a71b7d5b883169f54e20c5b7d5b6d3ea9b6dc56db4e2a6de046efddc6db,0x7330720070b06ea06ca06b506940674066106400620060005e005c005ab05960581056d055905440523050204ee04cd04ad048e0470044f0430041b040603f103e103bb0395036f03490330030a02f102d802b2028c0273025a0234020e01f501dc01b601900177015e0138011200f900e000ba0094007b00620049003000180000)) else (if page < 20 then (0x31412a085a504a82165411a085c2051024811408604261821e8c10f260878b043d182161c10bcc0a6033f6073019f703980cfb81cc0a7ec0ee073ea073019f5039814fd81d40e7b40d604dde06b015ef035812fd81bc0d7bc0ce027ee06f033f7034819f781a40cfa40ca025ea069032f981cfac0d7ce067e5032f3035f3033eb033df02d814fd81740b72c087140870407a01d8203d01ac101e80efd80ec067d80cc057f80ec057f80ec0670406202982031017e202f014f681b6f407b62031da03df401bb404b28037d012ed018e200df406388097680aeb006fa02b,0x6e606c406a2068006370622060d05f805e305ce05b90598057705560535051404f304d204b10490046f044e042d040c03eb03ca03a9038803670352033d0328031302ff02eb02d702b602950281026d024c022b020a01e901c901a90189016801470127011200fd00e800d400c100ad009a008700730060004d003a002600130000) else (0x3f417a0bbbb05982afec17e0bbbf05d82afc4162091f106082c704162091f105882a6c4152091f105882bec415e091ec05e02c01540a4046768237b417b7a08ded052d28236f414bda0b1b1046de82c6c414bda0abab046de82aeac14bd60bb055f582bc157760af055f2829410bca0b5052da829410bca0a9052d4829410b6a0a9052d9828eac1474e0a3a5051ef827c11f7e09f047df827c12f3e097047df828413f4209f047d0827c12fb40ba04f027012408adb05ded824f6c13f7609fd3049d9824e5c1272a0939104682163c1171a08bc7053821f1c12e087a704b821f1c11e087a7047821e5c11e087,0x7620740071e06fc06da06b80696067406520630060e05ec05a3058e05790564054f053a0525051004fb04e604d104bc04a70492047d045b0439041703f503d303b1038f036d034b03360321030c02f702d502b30291026f024d022b020901c001ab01960181016c01570142012d011800f600e100cc00aa00880066004400220000)))) else (if page < 24 then (if page < 22 then (0x1e40ea06a033019008403501100480140060025e01f008003f81e40e805802b80e3fc1fa0fb0518278139fe0fd07d82781380920457d02f81780bb05902ab901a80cc0628308108055026f203501980c804201100480140060027e83d414607903afd81fc0f607203501980c804201100780380120057c03a41cc0e406402a00f20298003041780af05001fc07e037bc03e010007f03c81a00b003801bf203501980c805a02100e804401e00e0048015a80b404e025412408402a80d7681820bf05d02bc1380920456b02d813c09704902180ae037b203901a80cc06402100e806c033011004a6607203501980c80420117883241600a304c80a35c1700b705181fc08203fee06d02f81600af05302781380920177a03701b00d50498152f00f804001fc0f207403400dc06be60d3059fd83cc1a7ee0f3069fd83dc1e7ea0f3069fb83d41e7fa0ed072fe83c41dbfa0ed075f883b41d7de0eb055fd83bc1d7ce0c7053fb839c18fde0e7063f4839c14fd20e7063fb83a41cfde0e9073fa839414bea0e5062f4839418bea0e9072f903a81cc0e4061028bcc147e60ebf3073f98397ac1cbce0e5fb06d834f6c1a60cbdf06d832f7c1b60d3dd06d832f741b60d3df06e836f1c1878a0c3fd05e82d7f41820bd,0xe8d0df70d860d3d0ce70c9e0c3b0bbf0b830adf0a7c0a1809a7091108ae084b07e8075e070706be066805eb05a20531050f04ed04cb04a9048704650443042103ff03dd03bb0399037703550333031102ef02cd02ab028902670245022301da01c501b0019b01860171015c013a011800f600d400b20090006e0059004400220000) else (if page < 23 then (0x4b822810803700be4025c0ac04800c005f3815c097047822810c04f017e702b813c08f045021809e02fef05b02b81500a7051009b1814c096047022010f0006082d41600a004c8103941aa099046022010a004fd07c83041700b00500102000c105c02c014003d01aff83e41ee09e04b824810c016a0032018008002400f80780380187c02a010007903a01a00b003501800a40112805401e40d003501800a40119809c0480234114084d7064829813208e044021ff41f20b805a826410a034fd07d827813809204501eff41f60da04f027012408a03dc840b403a00f007002400aee06382f815e08701769831c16c09e04b824802d7c0b005782a812e09104380ba9c0ef06381b80c2057028013c01d6007002000c205e02e015c0aa050fa06d02f81780b2055027813809204500eac00e003081700ae055028013c041e80bc05c02d413208501a7903981c80c205101afd01aa0bc05c02d410a034c9061028812409104502274019e0c205802881400920488228110010ed050024411c0880087a02e016a09404680d3401600a504882381100108003c41dc0e806801c21e05a01d00780380120054001fe0f807a03b017809e04e01f00f1fa0f907a83a81cc0c20517f83e41bc0d806b834818c056bc05c02d414809301a7f83e41ee0f207503901840a2be05802bc14c08e04680bbc81e20e6072030817c0b605782a014402e0137903c41de0e406102bc145dc0e605f02d81600af05502a014402e0137702f815e0a604700bb401400910470220021cc0d6067031c18408602b813ec015e0a004c82441180870086d02bc15609e04e0248115fe0f207883bc1cc0e4061028b0814409f04c825c12408a04261028813209204882281134c07403601920c604401b00b8055028013409000c9f816807401e00e0048015e00ef05701bc09ffc0f804001fc0f207603701a00bc05801f00e2d010807402200f007002400a0030013f41ba0d505d02781380920455e01f008003c81a00b005501c00d6000ff07d03d817c07e030817c09f820bc05c02c015e0a003f80fc06f7807c01fc0f2074034018406e035,0x183317f717ae174b16e81692164915f2159c154614ef148c141b1391132d12e4128e123811e2117f112810df108910260fb50f440eba0e490df30daa0d540cfe0c740c2b0be20b8c0b420aeb0a6d0a1709b4096b090808b2081b07c5073b06f206a9064605e3058d052a04c7047103cc0375033902a2022601c3015200e100710000) else (0x9a02d00e803c01c00d4027d00b80548234110028d506483141840a2049022810dd80ea05e02e81600ae052028811808a8003fc1f40f907703781ae07ec105b82d415208804380a3a01ae0d506483101100870244540b403a00f007002400ac205b828813209704902281090007f83041780af0500103e41920b505802a4110028e805782a414808804380a3c41920a00488230110010e806102dc1600a9051026412408a04400a3581a27e41b00b7050026411008700c6c02e016e0a004c822010e018fe06002e816c0b005782a814c09e04700f805d0007883a01a00bd03853418008002080f00700300104001fe0f907403601700b703c61028812e0920478228109fe0f707503901ae0c205150018008002080f00700250107e83d01e20e506482140c94c06601700a004d0250113e41e20c105e02e0140040bc05c028c128034f806002000f207603a016008203e01e00e0061b6c1fa0fb06d01fc0f6072fd06a82f01700b504280d3ec0fe07b03901980c804201d008803c01c009002b601ae0d506102e01440a004c824811408800c6a83241560990440217541920a404a02301100850026482ac1400910470042000ff07d03a41ce0be03f6b02d812e09204782180ae037ea05d02b81560a20455e41d00c005b02bc1520a404402000ec04101f00f007003700b6102bc1520a505102801320920488228021840b00578288140099049024411808a0420043c41d80e806783241600af0387f83f41e20e805802bc0e18c0b7053026411c088043ff03c01de0ea068831c0ddd00c205c02bc1520a20490228110028d006782bc12208c0440043f41e20e806803041600708003fc1ec0e607203781840be057828813c09c04902280fdd00c205c02dc1600a905102481140880144001fa0fa07a03700f9fa0f407403941880a40326f02f814009f04b023b6016a0a004c8258110018ff06f02dc14009f047021fc01d00b805802200e004101f80a2980cc03601840b60500278134019820b50548298110028d8068032418c0c40548123781b00d706903180f207701bd0018008002080f8070020fd07c830417c0bc05c02c01416007002000c205b02c014009e04d,0x18f01899185017ed1770170c16b6165315fc1599154214ec1496144013b6139e133b12d8124111f71193112f10d91083101f0fc90f720f1c0ee00e490df00d9a0cf60c5f0c160bb30b6a0b130ab00a67099b0911087a081707c1076b07150698064205ec052d04a30459040303ba0364030e029e022d01e4018e012b00d400710000))) else (if page < 26 then (if page < 25 then (0x5841d407a03701b00d604a0154a41cc07603701a00ce0460134a41c807403601a00ca0440125841b407a02f01700b60520254d40d803c01800a804800ca081b007803001500900194104f017807c02000f805801d7f0420110048014006002000b750b520a204f008803d748b4e0a204f008803d750b560a20115d22d48288045740b4e0a20115aa2c082700396a0afe09c00e5a62be8270039600aaa09204800480215f8aa609204800480215f8aaa09200957c2a982480255501140840050012aa022810c00a003552045002ba083c81e007203874307801c3a11c5c1d40e6035019ba11c0c1d40e40350193a01c5c1d406ae8470307303900cc064e8070307201938b1bb41c8064cc463905d00eb3018dc17403acbc63505d00eb1c183c16c036d1465f0640308090042cc20c80610120085a28cc20c202168832f830808598c184042ddc6c506d016b6d83680b5bb0d8bb68d67ac8d17980c73978c6f8e0c238d8c1f8d0c1b840bab838ba7830ba36007002000fe06102e01600a004fcf06482bc1400910440042500b405702a00f206801800b80112e05701fc09e03e01800bc05400ed406602d00e806c02e01600aa050026811007803801a8052000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807303901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c46402a414e04801b809fc01d00a6047022010e07002080fc06e028d805b82a4140099044021c031cb0278137e01b00c005a02a014009904a0220070018,0x11b7115310ef108b10270fd00f790f150eb10e650e190de70db50d830d510d1f0ced0ca10c550c230bf10bb20b730b4e0b0f0aea0a9e0a520a2009d409a20970093e090c08da08a8085c081d07eb07b907940762073d0725070d06f506dd06c506ad0695067d0665064d063505c4056e04fd048c03ce01e3019a011000ad008a0000) else (0xfe06b01840be04fde06a03481920c604c82580ac054b5009c049022810801c0090028009f00f507803801a80d0066031813208804202000e004f02400e3c01d20c903c81c00d36107a835015008803401700b0055024010807003501800a40440180090040014006f807483981c80c805401e4091fc08a04302100fdf00a803c81d00d005802b80e006e02f01480933815c093047803fc419e0c80608264090010fc045021810807caa035011007402e01600aa048021009c0440180090040014009aa035011007402e01600aa048021008803001200800280120068003f41de0ec07303901b80c205e02880f90007f83f81fa0fc07d83e81f00f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00dc06d83681b20d706a034c1a00cc06583281900c706200ddc00cc05e028013809803e01c009003800c0042000fd07d03b01aa0bc03e7c038010007903a01a00c205e02e01600a00388003f41e80ec07003501980bc04e01f00b9100480228108044018009004001400900370030015c08003f81840b8058028013c082038017803bfc1fa0f106a82f013c09c04902280f9fe0fd07a03c417809e04e024811407ce006002000fe06102e01600a004f02080f007002fd5068032418c095044015409110048021008803001200800280120060027883b01a80d006703301920c606102c015c0a904402100e0055027813409002ffe077839419c0ae0375a02a813408a04201d008803c01c009002800d820bc05b82d415e0a00204a01800a8034010007003001200234583680b53405a01d007803801a808f0417207901cdd42e11550a8408083f41bb750ba45542a902020fdba45cc2a9153010107e83c6e91708aa454203f41bb730b7054c29c01e20e9064dcc2e41530a9007883a6e416d8a9053603a41920c5b905b82a414e00e9064dc22db1508a6c06e835418b708b7c54229f01ba0d5b7c5b829f14e00d50648316df16d8a7c536035418b6e0b6c53829b01920c5bd81c80d406603201080457503901a80cc064021008ade07203501980c80420115a40e406a0330190084022a981c80d406603201080451503901a80cc064021008af605a01d00780380120055dc0b403a00f007002400aba816807401e00e00480156f02d00e803c01c009002ad205a01d007803801200554c0b403a00f007002400abb8108044012005001800969021008802400a0030012a6042011004801400600249c084022009002800c004,0x1c2c1bf01b801b0d1a4219f918ec1889184d17b6177a172416e8161c155014c512cd123611df114810bd10330f820f050e880de40d810cf70bf80baf0b190ac30a520a2d09d609a7094d090008a6085907ff07b20758070b06b10664060a05bd0570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)) else (if page < 27 then (0x7003741b00d706a033018c09c03c81dc0b8037bc8300150080034010407c03801800a404de00d605b025c11e0860386c03501a00cc0648318184088042015409a048c405882501180880428013b41a00a00488220021fc0d806a83381900c606002b814009904b022010007902f014009003800c003800dfc0ce06403181800b405702000f205e0280120070014007001b5816c097049024011e0860087e83ec1e20e9064830814409e04e0248115fc0fb07c03801800b404001fc0f206102b814008404101f00e006a029011005002400afd07d83c41c80de06d030814c0a004e025812409004701fc08203f0087e83ec1e60da04f027012408afe07c03981c80c20600270132097049024010e08003e01e40d006101c00c0021fe0fd07883601aa0d006482f014408803e01c0091e40f107503a41920c20514001fe0fe07e83f01f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d035c1a80d306803301960ca064031c18803b7c030010007f03c81a00c205702080f007002ffe06002000fe079037017808203e01e00e006e030d805b82801320940440062000fd076035418a0bc04a81f2f00f804001fc0f2068030815c071fa0d505e029014609901a7e83ec1cc0e4061028813c09c049022bf41f60e6072036c1840a2fd07d83981c80c2059828813c09c049022bf81f60e006f833813c05efe07c02000fe07903701a00c205701f00e3781b00d706a831818a0a004c825811005600c7f02b810007f03b01b80bc03e01b80c005e0290075fc15c06e01f00c005e0260076a83401920a004c823c11008702a8120031320890240043f81c00c004081e7f815c08003f81d80dc05e01f00c005e02a0137f03e01e20ec07403801a00cf06603241800b0048022010007903b01c00d205e02a8120070010fe07c03c41d80e807003501a00cf064830012008804001e40e006802b813409003800c0043a01ae0d006783241320880247f83f41e20ec068033c1600709402a01100680240108070030014809004401800900400140049402a0110068024010807003001480980440180090040014006d806803241860880246b834019e0c90620264110048c0057024c0fe03fbf03f810007f03c81b80bc04101bf003301800ae04802000fe05c02c013c07001000253019806c030814009e04d02100e804401e00e004801800a0030013b018a0bc05802a810bcc0d6067031c184090043013c0213407c03601800b4054028013209004401d00aa03800c00433815c0900478218021f00f107003501a00ce06603241800bc04e026412008804382000f807903801200700180085f81fc08003f81d80dc05e02080bf3815c09e049823c114086d8050026412608800c6b0308114086042015b301140860420133f81f008003f81e40dc06803081600ae03e01c7883bc19c0ae037813ff81c00d4067032418c09e04c82580f207702f0153f81ec0e006c035c19c0c604f02580bc05694830010004101f00f0070030fe07c03901c00d406803301920c6061030015c0a80530278132096044021010007903401840aa04f02681200700180080038018006fe06002fc16e0b505982b813c03e,0x247b23e423592303226c221621cd20c11ff61f931f091df01d0b1ca81ba91b051aaf18b71820177c172616c2165115fb157e1528149e144813be13271283121f11951166112a10930f600e3a0dd70d740ca80bdc0b930b300af40a8309df090608bd084d078e0745061f05ae0558050f04c6048a03f303aa0306027c021800700000) else (0x9a02d00e803c01c00d4052014f806a83241840c00578288140099049024411408804280e0030010ff07c03c01c00cc06002f014009c04381f00e004801c0060021e00d806a028013809904b02541100840380063e01800b905a02bc14e08701c7f82c015e0aa053023805dfa0f507503981aa0c20517f83e01e00e006603001780ae05002700f807002400e0030010ff06c035c1a40c604b015b901980c805a02100e805e02b01100780380120057f83e81780bb05b82a80670107f837c1ae0b70530278138096049022806c033ff07e83d01d80dc05e01f3e01e00e006603001780b604c82500e005702a814009e038017ea83381920c2057028814009704a024812208a044021809e02f00858413806102e013408201d00a7dc0f2057a605001980c004001840aa050027813408404101f00e0060022009002800dae0c905c02801320910438063c01a80b404e0254108070f807803801a80ce06603001500a004c825010e070028012007002f00c00435c1920a004c825011008700c7c03801980c005b01e40c205702a814009e04d021010407c03801b80c00520260110048015c00b604b82000f206102e01600ae05002780f80700370137b83d01ce0e4071035c1a80d306803301940c806383100ff07c03c01d80e006c03501980c606002f01720b605a827013209703e01d00e005002780f80700268003f01f40f807b83d01de0ec07583a01ce0e507203881c00df06e036c1ae0d406983401980cb065032018e0c403f41f40ec07003601ae0d406603181780b905a82700f807903b817006fdf07f835fe01c008003c81d00c205c02c015c0a004f01c00dfe01c008003c81d80e806102f01700b005001c5841f008003c81d80e805801c7803801b20d106482d01600a9052026412a08804001d00e005c02c014009e03c01c0053441920a4050026412c094046022010a018f807003401980bc05002700f807002400e00300109a830010004101f00f0070030f005e02e013208503c81d40e0055d380bc053f00a804402000f206802c015409004201c00d406002f01480880300120080028009e009104781c005e00ff806002000f207602c015408203e01c00d4061f00c005702000f207603a016008203e01c00c005e0260077c02a011008003c81d00d0058024010807003501800bc05202200c004802000a0027c03801980c005a01e40e806102e01600ae04f026811008404101d00e006a030014808803c0120057203301900b404f026812c08403a01100780380120057c02d010007903a01a00b003c01c00d4048014f006c032418e0ae050026412808f04402180e0018,0x1dfc1d981cc01bf51b5e1afb1aa51a4f1984192e188b18351790173a166f159715331510141d13ba13641272120f10e9102b0e340be10bbe0b1a0a830a1f0906087c07d80774070406e105d5058c04f50437032b01eb013b00a40000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1773 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9035 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000000000001000000000000000100000000000001120020000100000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9036 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9036 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9036 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9036 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9036 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9036 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9036 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9036 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9036 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9036 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9036 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9036 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9036 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9036 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9036 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9036 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9036 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9036 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9036 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9036 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9036 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9036 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9036 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9036 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9036 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9036 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9036 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 45, refAt (1728+i.val)<9036 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1773) : refAt i<9036 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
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
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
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
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
        · have h := seedPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9036, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1773) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9036, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1773
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31b018980c7c063a0685069081a3415820bd300df8079401560bb10106406fe0dce06dd0350836940dde06f303168195c095a06be808cc073407ea03f3051e8057415f2025904d180c04037e0119053480c5c14920315056b813ac17a604c90545811a40b0e0dc0808cc25cc134601cd04d78057402ce0af9012c8267414a60ac106068259c068a0d8d00658046403d601df010c80354020a0b8100c88082400d20bcd00bf8069c00b20d8481a2c26bc04b203cf005080cb40aa20aa302ce80b94032201810264811a415a20b4c8172c065c044200718034801c4041900ef851e822bc11c604cf0479823ac11b2015d00b3819c41102025904668300c0d6e089903fb80a34051209ff007781a5c10a209af00e680d1414d20ac5056080b94046a0987020f8101400ca030b05518065c0636031d02ce8064402fa0181031640d16115e0313052480c2c083e051d011a40b9602860869034d823cc11b201cd037082204135e06890354819dc115e08e30267823ac02ba06c9036281b340d860259037b81a940d72089903cc81cc40fee06eb033781a740daa06af036f82b1415820235020f81014081206d905d180c2c154606ab015980bac063a059d033e81a1405ca031b06c68032c03ca019b0316813dc032102e5837381b741b4a06ef01e7802ac014e06a1037981a340c5a0657025581afa046b08e30479823ac11b2015d0457822640fee042d067b8143c04120cdb05518087c0302059d009d811b409910143817280e0406190107845781fdc0e620799044c827e411b200c3047183694099e08f30475805740d9206c5045f8059c0ce208f5057c8250c11020259037b81a94119a0c03035b81ae40f2e089703fa81cbc0dd6066f034e81a0c0cfe06af036f81a2c103609a30077819e4059602c506ac830040556069b0434829040cf6025d020c80fcc084a03f5036c81a9c037e068d008381a7c046a06e100a1829a4062e0313036e81a1c1b4e0da90106800bc0432021b06db4050e1102081b04d1823cc11d608d900ae822fc02ce025903cb81e640e62072f062983164115e0899044b81fd40fee099d0560804641702019100c4805fc030200210630831b418320c1f0611830cc17c608ff061580d140286096304d68288c137700cb05e38269e02920b87030bc11ac027d0143818c8050c0271034584408268c11b208f3045f826bc1b1a00cb00ef82e1c0432010500a480824179a013f00d3803ac08da0c43062883122046b069f03fb82264115e08f5045f823ac11020259039881e6413f20af9046c8057411c609a304348250c1482025d00df81a3407ea06a7036c80fcc0cf6069b033c81b240d8a0167037781bdc0d4a0c03035c819bc0d3a06af036f80734039201cf034a80d44068a061106e0808d409ce0a8b054481bcc0c2e04c881a2c21a4110209a304758059c0f2e0799039881cbc18a60c59045782264112e07f503fb8267415820119019282e04032201890481805fc004209010630830a418da0c27060c830d4183e0c2506118308418660c1b05f1831bc11fe0c6306178316c14420c55061f800bc135a005f00658020e01ae00828083c1a34103608e3046c823d40f320731057c822040d4a08f30475822fc115e089903cb8225c0fea072f03fb81bac0dbe03cf0055802a40142010701a2829a4062e0313052482b5c09d601b281a2c2204103609a30479823ac11b2015d045f8059c04b2079703cc81cc40e5e0c53062c822bc112e07f503fb8267414a60ac1009e805cc0286013904b383184161603190636800bc18320345060f4259e02ce096704ac8008417b20b12818cc2fc40021014380a18087c02960209010682f34162601a700ef80c62068b081b044c8225c068a097301d1830fc186a0c270614824041206032500d3831ec00810325862783114189609bb04df8311c04530a9d0628404f602ba016700c88336c0342022100d3804fc041a09e501924041e015606f301e781a84014200a9035381b640cf209a30345805740d9206c500b381bbc04b206f7060181ae40cde069d033f81abc039a01c300e48073c0d2a023504ce82b04064a0b8100c8806240302002105f8832240022010700a5804f4024e04b30236818b40aa20aa28083c2c2c005e0bcd0589803ac02120107011482b9c138601a500f5831f2064b019300ce82f34162600e9018cc03ac04510235837181ab41b4a06cd036181b540d6606f1053483704062e0313027382a2c1afe06dd034381afc1abd022984c88256416160ae7001780694008101bf81f98059c064a031901918029c1a42099d0560804640322017d00c0806ce17a6062c808cc066c033a00cb04ca82c4a01df088104d1822bc099e08f304758236402ba0167012c823340f2e089703fa81cbc051a028904fe827fc1bb6085100cb8085c01aa011900a3826bc039a097305c080644031200cb0104808340272013b00be805fc0302002101e7833dc034e01a502d4827940c5a042d018b8155408120a6900898267401d600ef063b8269c15cd00c38475822fc02ce0943044082334037e042300618206c147a0237012e4030e11e608eb00ad8220404b2017500b3806440442019b00cb823d40f320731057c8250c0f2e089703fa81cbc13460ddb012e8293412ee0a410428826bc039a00cb00648368c19b60069010680f3c134a0235000f8008410d201a700d28279c1b8a0a2304b282c4419260ae70061808a4138a097b04ed806cc01d60c7e80dfc23cc11d6015b045f8059c110202590466806fc046e02c506ac80e2417cb08690428807341b4502378479823ac02b6025900ba80644032e089903cc81cc40fee028906ed82144039a0da3066d821a419ee0be480dfc23cc11d6015b044080964119a0175045f8059c0322022100cf80674032e094303cb8225c0fea072f040d8268c1bb60d5906df8300410d20a4100f68368c04ba020b00e18072407ea01a505e6803ac15e60c9b0072800bc021e0dad011b81554037d0ddb814680a2410a20dd984d7807341bb1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x69d034181b540d6606f1033a819fc0d5e06df03528220404b206f706e5829ac1baa09f904a182844050e0267013582be40ce20dd703618236402ce06cd0061805740d8a08e303648133c020e0a3d0077819e4059602c506ac8097405560389034d821a4083203f3021280fd40cf60697042881ab40db206a704d7807340dc20119034480c2c05d6) (ReplayFast.packedGroup 1 0x30e117e08af06cc81d8408a208cd060181adc08b606b90479823ac11ea089903cc81e5c112e07f5039781cc40fee06eb066f834fc0cde))))
def a0 : List (Nat × Nat) := [(56,0x2f013407c02d010007903a016007e03c01c00dc06a024), (65,0xa082d807c03801b80c804c016), (97,0x3fc1f00f007003301800bc05002700f807002400e0030010), (158,0xf807403801b00d4066032418c0a804402000f207403601840bc055028013c09a048022010807403801b80c005202200f0048014004), (161,0x5b82c015e0a90520264110028), (217,0x3fc1f40ee07503901bc0d706102f814407e), (276,0x741078039c0e4070), (282,0x1fe0f807803a81c80e006c035018c0c4054822010007403801700ac0500278120070014), (283,0x1f00f007003241600a904c825411008503801700ae055028013c082038), (370,0x16107c02d010007903a016007e03c01c00dc06a024), (396,0x2500b403a01a007803801800a8048014004), (402,0xe060f007503900e0064), (779,0x2a80db06b83501a607402e01600aa044), (1235,0x5041bc0db06c035c1a80c603c81dc0e805c02c0154088037), (1245,0xf806f036c1b00d706a031818008003c81d00b805802a811008203e01e00e006e030), (1522,0x7c03c01c00b605a02000f207003081700b005702a814009e038), (1772,0x13405a01e40aa04101c00d4052014), (1773,0x4d01e009904a82140f207002a8104070029)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x410021801f4010201a700d28332c00b6005904a582d3409ca096901f1826bc0c120b5982c180192169b0191007a8080c162f09970032425a602d6016504b48062c0406006504cb8260401f6005700758000c15cd096984b48009616b200248582c23dc11e60d3f04578134c1622086900f2825140ec20a7300be8094c11320799039881fdc106e01b9058280a1c12b60a5f005e808e404a20b1701c782efc058e08e305038355419ee030e858bc23dc106e01b900be821a4017a025300f2808e404960247012180904117e0797044b81fd40e5e081b04b98267c00520d3b0026801040086008104c2825ec12f2000300d3806941996005b05c682b9c1296016b007a42c4606fe0bde8582c20dc11ee0a01013280b1c06fe038f04348206c15fb01e5005e8267c1a89013d847581d8408a208cd047b805f411e60253022d822fc11ea089903cc81cc40fee08810326804f411b2015d00b380644032e0221015d829ac15a209f906d980984052e0b3f06da8336411c601cf057e42b4611e6028904fe8376c10a2081b00e68050c153b020d054bc079410d102bb8475805f4117e016700c8806740336088103cb8225c0fea072f041b802c413420cd50000836da027b08eb0479823dc04a6064d044081d8408a208cd047a822640f32073103fb8134c0516028f04fc8030c106e0a6b013082ee4167e0cdd015d821a40156013d05a980a6c0e030a7b01ea404f6057602c701d080b9c027902bb815080bc4027b032b05ba806ec15760ba48061c2204051e085104d781fdc0e620799044c80a2c13f204d304758233411ee017d0129823d40ec200b100dc8268401960249011c8349c03c601e704348238c0542040702618130408fa045f023b813f40c12025f059f40056115e0d9903b081144119a045b0479823ac117e08f5044c81e640e6207f7066f834fc0cea00c30539818fc002a00ef046c8057402ce013d059f80a1c19b20a1100e7827e41b5e08e301da80ebc10d20da3012c82dcc07ca096705f680e3c10d208af03fb820dc0e02041d015d826fe16ea0035801a80bf2075f037f01d780faa12cf0a97054e8161a0e0308af06d78238c11e602cb0162835641412038501c7821a4085a0851040d833dc12e60cee81dac2aa415e9013d8475822fc11b201670479805740d8608f5031f829cc115e045104668300c08b606b3037881abc027a0427021181074099e06d9035481ab40d8e08e3038082fb4076a025901f580e1406fe0be48380c049411d608cd00ba81b4411e60db90366805740d920679031f81be414e606b7035c81e640e6206eb033781a740d0606d5033f81b7c0d1e0837027b8363c0cfa02cd033880e1406fe038f034b821440d36086903458206c039a059d06c981b841b460259012981a8c07ce06f3051780eec15f2069f0348c1bbc0cd10125835f804940d79059d8349801740d21013d813e823ac117e08d900b3823cc02ba08f5031f822bc08a208cd022d822640f320797044b81fd40e5e073103fb80b2c058a0d590500828ac070a038f0434827e41af60af904288206c039a04f705f680ed404d6025906d1804f419b2060d027382a2c1512051102c382a740b3a0b9d031c8132403ca017d00dd81c04041a021d810e8043a0a23094305548291404b9013d84a18267414c20ac505608097417a60419021280fd4027a017d0582404f6134609af012c825cc039a016700ae80644032e019b0172801a4019e0059000f804f209ef0a01046681cc407530b7b041b403be09a602cb007782cfc050e0cdd050882c5c15f100ef813e82804145609f9057c8250c07de0cdd053080972002b08f50061818fc0ec20a7304578366408a208cd022d823cc11d608bf03cc81cc419be0d3f000a82fb4076a025901f580e14058202b301bf80e3c10a20869040d825cc134600ef046c836cc02ba016700e6828441bb60da301438065c042e08e3013380644041a0af900be80604032b05a90319403be103608eb047a81d84115e089903cc81cc40fee0d3f0145827e404c20bb9059f833740bc20af904b080b4c09f204f503128238c0652033100ad800a4141602f500778041e1b9a0dc0800ac23d40186063f03b0829cc115e0d9902288233408b608f30475822fc11320799039881fdc19be0d3f00838236402ba0167000a82cfc050e0cd905088073c13f20db301c282dcc07d60db5012c80ebc00df08e306d1821a2002b08eb046c8059c11e6015d041b823d40c7e0a7302288233408b6079903cb8225c0fea072f03988363c00de0427026780b0411c603e501f5805d404b209a1051780314075e03a900c882be404ea08690511806540332022104f68280c03da0da304b28082c1b6601c300e48073c0522061106dd82984061e081b00148069400aa007d04bd825e4002a0ae68037c23cc11d608d900ae820dc119a089903cc81cc40fee01eb04fc82dec04ea0289016380ee41462085101bf80f9c039a0869012c8368c071e09a100538238c10360ddb00148065c042e006f00c880834009a017d02d482c3c0c5d01eb84f6828041ba50107841b823d40c7e07610539822bc08a208cd022d823cc11d6089903cc81cc40fee0d3f026980a2c051e09f904288041c167e0287066e8297c0bc205df057c825840772029b016980f9c07d604f9027a809641342037f01c78238c1036015b04b9807ac0832041f0255c102c1b9a046d855180d161382050080f5c20dc10d2081b0014823d4115e07f705ba803bc05fa0dc105598077e091e042c8083c0a3c10a207f7039881e641132028b04fc822bc09a608f5031f829cc04be0a05050082be4058e037f01c7821a41036097300df8041c02330dc904714041e103608f5031f81e640e620af9066e82b0411e608eb0457822640fee015b008c8096407ce03a905118138c020d01bf823e811dc17310119840d800a4133e08f30475823d4115e089903fb8056c02ea00ef0083c2e640b06048f06e6833bc0a22042c8077c206c11d608af02728122c0322042d00c9833dc0081) (ReplayFast.packedGroup 3 0x3b811c833dc12ca02470126810b400fa007f00a980fc40926047b001d8016c02520c71064142f7e037200bd05d2c00a404720247003e42e1e0ec20cdf069f83664115e0015009e829cc0fee073103cc82264051609f904758116c08a208cd014782144160a0b1d04ad80984167e0bb9026982c4410d209450149823dc11e608bf047a81e5c112e07f5039780b1c071e081b01f18156407ba03b301d383374144604e302f6818241b9a0b4d817a82a6608160b7482acc23dc119a08f5045780cbc06520a0b017a806ec0ab20a99055d814c4085a048f04b4c122c0c1505318479833dc0a6103e384b98079402fa025300dc802f4133e0029011c8093c0482024301228091c0496))
def a1 : List (Nat × Nat) := [(10,0x1fe0f807803801980bc05002700f807002400e0030010), (18,0x2800b404001d008403c01c00c004802000a), (26,0x7302d815c0a8053828806e02f), (29,0xfe078036c1b00d606a832418c0b604a822010808003f81e40ec07003701a40bc05802b812008403e01c00dc06a029012008802c0140090030014006), (55,0x3e01e00e006b02d810007903a01c00c205c02c014009e038), (97,0x4001fc0f0070035419c0c906002f014009904a82200f807903800e005e010), (119,0x10007f83f41aa0d106483081780b0051028013809904a024812208a04401f0030010), (131,0x3fc1fa0ec07503981b80d506102f014407c), (140,0x7f83c01b00d206302580e0056), (146,0x74c0ae055), (158,0x3f81f00f007003441980c906002f014009c04c825411007c03800e0030010), (202,0x8003fc1f40de06b82f80fc077), (223,0x4001fa0fa06a834c12a07c), (239,0xf507403601aa0c90630254110048), (245,0x7803601a80a004e026412a08f044021c0e0018), (270,0xbc83380dc05e028013c08c00e), (349,0xf007003301800ae04001fc0e005802a814009e038), (418,0x1e80ec07403941880a4), (468,0xf006702b812e08f04502180e004f), (471,0x8003fc1820bc05b82c0140099), (474,0x7a83501980c506102100aa04d), (497,0x7f03f41d80e006a83301820bc05c82d81680a805002200fe07c03c81840a004f026812008403801b80d405e02901100600280120080030014006), (566,0x1e80f207603a81d00e606203081480a2), (597,0xfd07903b01d40e806a832418e0c40610290144087), (635,0x1e00ce057025c11e070), (648,0x1ea0e504a0230110085), (664,0x7c03c01d20e60720324150070), (684,0xfe07c03c01d80d806a833817c0bc05802bc1540a804a823811008703e01c009002e), (718,0x6cc06e035), (840,0x8003fc1fc0fc07d83e81f00f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383100fa), (896,0x3f81f60c005f82d813c03e), (1203,0x1f00f50738350168074), (1204,0xfd07d03d01d80d506282f012a07c), (1247,0x73031816c0ae054028812c08e044021c06e02f), (1355,0x1e00b603f81e40ee070), (1356,0x39c1920a604b0238110087), (1358,0x5e01f00f005b02000fe07903a01c00b0038), (1384,0x17809a03e01e00b0057826412a08804282000fe07002c0154082038), (1406,0x3f815c08003f81e40dc05e01b80bc05200e), (1410,0x3f81f00f006a83301820ae050026410e070030814009e04801c00d4030010), (1416,0x6c030416e0a004c822010e018), (1419,0x9a02d00e806d01c00d4048014), (1446,0x39c1920af04b0238110087), (1452,0x2680fd07a835416803c01c00d4048014), (1475,0x7c03c01c00d506602f014009c04b02540f807002400e0030010), (1490,0xfe05b02000fe076037017807c03801b80bc052016), (1519,0x7f02d810007f03b017809e03801b80bc052016)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0503a38268c0e9609730150826bc0ebe075903b3805f40ec6025903a981d4418620765038381d0c0e7a07450272805ac18c602b503a480bc41b1e00cb006a801940b06060b06b581d7417e6040705b08351c04de0d4a86c7c0bc4078e00b5005282c8c065a026f052382d1e18de0c4104f1c3084183502b584d1825cc135e017d012c806e4016200cb00cd8092401aa023b011c8019400d609e304d5807840b0601cb00ff8182c0316001f05e0407a6002a0d99022b81d8c0ebe074f012c81d941586044f03ac81d5c0e12075303a28116408660a13066f834fc0c7a01e903a680ad40eb6015d00b383364039e0da303ae8133c168e09f904fd80a2413fa074b04d78347c1afe09990538829b41a3a0749006a83616014e00ca86bfc18f41586056b05d4829a40a6a0bb2868fc28840bca0bf9827381832168f09ed04cec0a8c074f0b93025540ad60c7a0ac305098134c0516028f0669833741aae09f902f08177c085a029b009e8102c058e0aa3051f80e8203d3001506cc8115c0eca063d03b181d7c0e9e025905618113c0eb20757038481d4c0e8a045902198284c19be0d3f01d381d6c02ba0167066c8073c133a04cf016080ad40eba017506d180644032e01a101108083403de01e900ee82c0c13f2028d014481d2c135e006504b981d1c14e20b9a8581c1d6c0e0e075103a181cf40ea6074504a2827b40956029102b9815fc068e013901bb8036c01b202f905a382bca0957075b0509812aa133b045703b181d6c039e044f03ac81c240ea60745022c810cc14260d3f04ce827e413f6028904fe827fc12ce042d058180e040ab20d1e8581c1d3c0e9609af03b181d7c02ba063d012c82b0c0e12074503a38347413460197010b803540322020d0065805f4030205ab01e5818bc0c660561029a8151415cb05e505fc426760eb60a1304f680a84172604ab857281d2a074f0765031e82b0c0e12075303a28284c1a7e04d3014580a3c19a60cdd05b1827e40e9603c9014e817840bbe0c0503a3825cc1aae013d052a829340075013d8255810b20077056b05348189405c60b9501f6828140859001586cc8337c1a7e07f7039881e64113208af03b0822fc11d608f3022d81144119a0015047b8094c02fa003b009e829cc133a086900f280e9c058a04db02678134c11c608d900b3806441b46024f00e68073c1b2a0be5042882cf413f20b1d041b40e9e002a08f704798337c1a7e08af045f81d841b32045b047581144119a017d001d804f4133a086900f28094c070a085101d38236402ba016701eec07341b4103a7866f804f4071e081b01c282144002a08f70479834fc115e08bf03b08366408b608eb02288233402fa003b04ce821a403ca0a730129823d411320799039881fdc09a602cb058182c1417be03dd04fc8250c142203ef05de82dc4050e026706bd80e9c19270c9300ae83516093a0c9b825181262074f08af03cc81cc408be04b10511810b4074e0c7e8649c320c032202210106807340b0604988641c139402ce049c863fc14c418fb0ab3063dc2ab4065903dd826980b2c0ec20a73047b805f411e60253047a81e640e620daf01308281c053608e305dc82cfc065e015b01db80f74074e025105118083409c60c7182c181822160b001d01558238a16070d3f04578134c059608cd03b0822640f32073103fb820dc160a0dbc84cec23ac11e60253044c81e640e6207f701bf83564059a0559026d8134c054208e3046c827e403c6016706ca83682027b003b0475822bc1b320761022882334002a08f700be823cc04a6045b045f822640f32073103fb8337c1a7e064d009e821a4133a02c5026d8133c09a608e3046c8059c05760da3053580734039e0d95042882cf41759099d800a823dc11020cdf069f822bc0ec20d99022d823ac08a208cd00be800ec11e602530326804f410d200ab00f2822fc11ea089903cc8225c0fea073103fb80cec14d6005705818236402ba016700c88066c033a022101278083404160d2700e180724039e0cf704e6806c419b20c9904ce8298414ce01ab058e8268c13f200cb04a180974132a0419021182c4a16070a6b02698375c059609f905008281c05360bb9059f80cbc0e020cdc802bc23dc110208690055805f4117e0797044b81fd40e5e073100dc826840472024101218092404960b8500658007c0042099704c782604132a09ad04d782e3410a20389040d82f7c00520043002b825341b6e0b0b046c8250c076704d305bf80b2a067708f70440802ac106e01b904d0808e4049200cb04c0826bc1a760851001480e241035013d8475823cc04a608bf047a8356409b604cf02698238c11b201e300b3806440442020d00e68073c10a20cd901be8017e14c2034e801dc23ac115e0d9903b081144119a0015047b805f411e60253022d822fc11ea089903cc8225c0fea073103fb8337c1a7e013d0539800ec11b2015d00b380644033202210127831c410d201e501068082c039a01c300e48073c19ee085101c280a2417ca09f9041b80984163a0bb9059f8297c06a603b701638108c083a050105ba80b9c05ea02f7040d8069416060239011e80204037601b1019c80cec00be0329064f82a8c076605f1051182594044d03b78130829cc140e0b53019580edc18ef01bb011c431c614e608f702288233411e6089903cc81cc40fee037f02ac8238c03c6020d06ca827e41622041d05f28312e106e0c4981308311e05e20ba685f2c06e4170f00c1011c41566099e0129815380b1a018300c1005880fa200770761066f834fc1b3208af000a804f414e608eb02288233411ee017d04798094c08b6089903cc81cc40fee04d3014580a3c052609f9042882c4410d201e5058280984163a0bb9059f8256c14be0b8701598281c1412029b015280a8c11c6015b001d80c34061e0bdf067b82d4c065603b700dd82c32007708e3047b823cc10d201e503fb81cc40f32089904fc82514119a08af03cb8225c0fea072f040d825cc17be0559019580edc074e01bb0586800ec1445) (ReplayFast.packedGroup 3 0x9ff0743039e8116408660d3f0150830140e8e0da7066e8355c085a0bf305028282c0816075d06b5802c40172074905ab829b40a72032f06e6829340c12013d027182a6c09fe0d6886d3c115c0e9e074503848284c0ea6028b04fc834fc09a60c0503a38268c0542028f03a5826bc0526075f022781d640ece017d039e81c1c18a60c5d03b1809640eca0ac303a8830c40e8604590219815940abe0da706d681d2405e20dbf00c88056c0eba0bf3020382d84091e048b06a3809bc1b970d4b0305436fe03360dbb00658363c18c50dad84d1825cc135e017d012c806e401620ccf00658092401aa023906d4c07fc00c90da783a7834fc09a6))
def a2 : List (Nat × Nat) := [(10,0xf807803801980bc05002700f807002400e0030010), (29,0x2000ff07d83c41d80e806c03541920be05e02d01600aa054028814009f04b023011008704201c0090024), (43,0x7f03c01980c906002e416c0a004c825011008003b01c00c205002780e005e018), (47,0x3d01da0bc05c02d4128034), (96,0x6082f01700b005001fc07e02f), (148,0x6c035c1700b70500264110018), (158,0x3f41e40ec07503a01b00d506483101840a4051022010e048), (244,0x7f83e01c00cc06483001780a004e02540f807002400e0030010), (346,0x1fc0fd07603801b80d506002f016807f03e01e40c2050027810808203801a80bc05202200e005002400a), (413,0xfe07803001720ae04c82000ec07002f013c070037), (467,0x6c035014009c04c825812a0900440210030010), (473,0x3541920a004c825011408804200dc030017), (475,0x2fc0fe06082bc154097048821c10007f03b017809e02e), (494,0xf807002000f207603081780b805802a8140070035), (597,0x35016809c04a8240108010), (639,0x7f03f41f00f107603801b00d506883381920c206002f016e0b4051028013809904a824812008704001fc0f8079030817809a048021010407003500c005002000a), (684,0x6b83241700b70500264110018), (1230,0xd806b835014009c04c82541200880438210030010), (1265,0xc705d5), (1394,0x7f83f41f60ec07502f01600ae052028811808a), (1409,0x15407e83d81ea0d405c02dc13809904b025412008703a01c80cc05c02c013406c010), (1410,0x1e009904b81c006e017), (1443,0x33116a41740a204f00e804401e), (1475,0x17e07f03041780b8058028010007f03b01b80bc02f), (1522,0x17e07f03041780b8058028010007f03b017809e02f), (1532,0x8003f41f40ec07003681a80cc05e02700f805c), (1571,0x31816e0af04c8238110087), (1572,0x31816e0af04c8244110087), (1573,0xf006302dc132091044021c0e002e), (1592,0x8003f41d80dc06a82f00f8075), (1595,0x17e07f03bc10007f03b017809e03e), (1597,0x74839c17c0b005782a814c02e), (1598,0x3a41ce0be05802bc15402e), (1599,0x7c03c01d20e406482f81600af05502a00e002e), (1601,0xfd06c03541a40c404a01840ba04d), (1609,0xfd07c03801b00d5069031012808003c81d80c205e0280134070035), (1613,0x7e83741b00d50690310128054), (1679,0x8003fc1fa0ec07003501980bc05d82700f805c), (1698,0x3f41b00d50690310128054), (1727,0x7f83f41e20e805e02e81600a40510230114070), (1730,0x140060020008203c01c00dc06002f), (1735,0x6622d483b816e0b0057828810e07f02080fc05c022), (1748,0x2680b403c81dc0b203c01c00d4048014), (1750,0x7f03801800b403f81e40c205c028013c08203801a80bc052014), (1765,0x7f03f41e80ec070037c1b80ce05e02780f805e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76505618113c0eb20757038481cfc0ea60745022c810cc03d20cdf069f818f40786075b00ae8059c1a3e0cd900e7804b40e9a0da303ae8133c1b5e02cb04fc80a7c12860af90511813ac1bf60a6d02b081d241a4a00a706fec0f5c0c610dfb84a181d340c7a0ac303a781c240e8a0ba902b581d241a4a0535005382ecc07ae0d210319831e60972042c8096c115c0ebe075703ad8059c0ec6015d03b2818f40e9e025905618113c0eb20709039f81d4c0e8a0459021983564084604cf03ae805d403220c79052c8295414da0749009680df4059a02a106fcc27e41bef0943012e431e60eca063d056181d7c0eae075b00b3833640ea6074505d4815ac0e92012d02b98179e0afe0b188096c1d3c1342019b00cb81d7c02ea076303ad81d940eae0167066c8073c1a3e015d039e81cfc0e12070706298317404b2075303a8830c40e86074503a5826bc019600c90051802bc00420c4106318308418d20c1b060c831bc183e0a1d014e830fc09ce02cd061a8183407020c2702f381d1c1852097306c3830b400ca012d02b2c03a418f103c383b2818f415860759038481cfc0ea60745069f8134c19a602cb014d80a7c13f2075d04a180fbc085a00e70208814f40ad60a5906bb407a6002a0d99066f834fc142601e903f08222c0e3e078103ef822240e4207550452822b411620875022a829dc08ba0259045381594116a017d01e1822a402ba016700c88066c033a024f06f880a24052e09f904a2837cc10560b1d01308294414be0df5042e802ac1a4e0db700dd8268c065602e70407437d610560945043a82294111207df03c081c7c05e2032f06f080f1c13460db686f9c268401620db686f8c22c4115a0875012c805f41152015d00c880884032e0a13042280034135e01cd014a8333c00ca020d04fe820ac12e601e50407837be0286085c81e1c22b40eaa04550453822d402fa08b1043a8096414ee0721044581f8414260d3f014580a3c0526029904fc82114135e03c3042e802ac1536082b058e8098414a20a5f06f58152c0aba0d27012482da413460ded85f48203a1bd70d5b019580b1c1bd302e701d040f0e108a08b503aa81154114e08b305618117414ee0875045681c84111207df03c081c7c111607e1069f83014101e0de7041583794163a026101788157c0a720541052880cbc1b9a03c301de82c240c110de786d68139402d602b486f2c1d5410560b1d013080bc4198b0a5101954159603d2001506cc81d5408aa08a70458822b410ea0259045982b0c08ba0a77045281c84111207df03c081c7c111607e105098337c1a7e063d02b2822a402ba0167066c8073c1bae0289014880a5c069a057302bf827e4128a0b1902b58379410ba0cc5040780c340a5202e70104820ac0432021b04d08029c1b6d0cc580b38057404b209a300d48082419b60221010c8086c043e017300bf806241b6e013900108028419890de584a2822c4115a08a900ae821d4114a088903ef81e040e3e02a106f080b1c1bba0de382d38137a1633053d058c437760aba0ddc86f0c203c1bbf02ed01864377602ce015d012c8268c03520209066d808640436017d00c0836dc0796062e86ebc22c4115208b3031e82b0c115a08a500b383364039e0d1f03aa829dc0e4207e1050982114001a02950508827f4050e0d7f053481574154a0587054f8177c158e0bb3030680c5409ce0a89031c415961166063d056181d5414ee087503908222c0fc20a13069f80a2c051e0293014c8334c19ba0d5704fc8097c053605e102ef80a1c058e0a5f02b280e841baa0dcd0551827040a2e0b9686eac14241723053d02b541596108a09af045982b0c0c7a0cdd0453822c4115a0259044582e44180a04f9027a81894101e08ab02b5825cc1346015b00d48360c0b06060902728064403260041017d82e9c01ce0ab1020a413fe042e020880f4c284c002a0d99066f834fc08660459022b8113c0e8a0753039e81d0c0ea20709038381d5c0ebe076303a781d6404b201e903b3805f409fe075b00ae8059c0322019b00ce80884049e056503a68079401560d2701068082c036201b500e68070c03920c9903a5806ac051209a304fc825141b6d0565822b81d8c0ebe074f012c8113c0eb2076700be811640eb6015d03ab8059c0322024f01108067403360197039e8284c0e1207070629831740eca0ac303a981d441862074303a2810cc17820289014880a5c13f20dbb02ac8251418c6075d00f180834039e0cd902b28157c1a2e074906c7836dc13460b9b03a34345e03720d1685e0c1d7c0eae075b00b3805740e9e025903a5812ac001a09af00e68250c13fa00650692825cc14da014303a3413fe002a0d99022b81d7c089e075900f481d9c02fa076303a7809640eca0ac303ab81c240ea60745022c810cc14260cdf069f80a2c051e0b6304fc81d2c135e04ff03a682a6c0e920bc105368355c0ad60bf3029c815040a96075d06e68349c02b6060906e9c093c1b4f04e500c842f0608ae076303a78113c0eb2075f012c81d9c02fa028f03a5826bc09fe074d054d81d24015601e503a281c24142607530145827e4052604d303b282b0c0e0e075103a181cf408b20433069f815940abe0d5b016380e8405ce0da704f482fa4149a032b01968281404de042d01ea8123c09160dbe84f4c1d3c0e9609af03af81d9c02fa025903b281c1c0ea20743039e825cc134600cb00cd8092401aa019100c6808e4047a006500358056c003e002100da827a41356058300e581d741782096905f94369e05ce017d012c8284c09ca016b00b28369c17d20a4d019580cb4140a026f021680f54091e0dbf853d8182a1b4f09af0182825cc13460a6900658291c049200d5011c808f400ca006b00d8806d413d209ab00e58327c15ce022704b0835a60be60a2286adc0a6c14020a070193c0c9c06560a7901ea42a6e015601b904d08356a09ff0457014781d2c0e8a0709050981d4c051609f901498134c0ebe044f03ac81d9c02fa076303a7809640eca0ac3038381d4409fd) (ReplayFast.packedGroup 2 0x24b04cb82654136209ad000b8006c1a450561822b81d3409a6076505618113c0eb20709039f81d4c0e8a0433069f827e416fe029b0504810b407da0dfb03a481584164e055f02a0833741acf0d4f06b3437ee0ece074d00f281d3c17be0a9b03a3826bc0712074a82b0c1d9c0e9e074d00558356c0e91012d800a8366408ae076303af81d3c04b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x76303af81d3c04b20759039f81d4c0e960c010649812c40eba0d6f007380cac05d20410800bc1d9c0e9a01e500be81d3c04b20757038381d440e86073d068b82a6c1bf6) (ReplayFast.packedGroup 0 0xd6f83ae835bc02b60dab06ffc00cc065502e982728059c092d001b83a4835640596))))
def a3 : List (Nat × Nat) := [(11,0x7f03301800b905b026412e09003c81840a004f01c00bc020004), (13,0x3f41f00ee07003601aa0ce06383101800b405802a814009904a024011008603b01780a004d01c00b8030010), (150,0x3fc1f00e006603241800bc05002700f807002400e0030010), (244,0x1f00e006603001780a004e02540f807002400e0030010), (372,0xfd07a03601aa0c404a01840ba04d), (403,0x3f81dc0c005b02c015e0a604f023807c02e), (481,0xff07883a01aa0ce06482f014009c04c825012007c0380120030010), (639,0x9a83e010007903a01a00b0038), (688,0xfe07883541a20c906002f01720b6058027013209704202000f807902f0120070010), (690,0x16106d01e80bc05c02d814809e04d), (755,0xff07e83d41e40f1077830816a0a2), (1268,0xfe07603a01c00d506483001780b404a824011008703e01e40ec05c028013c09003e01c00a4028010), (1357,0x7f030010007f03c817809e04101e00e006e02f), (1420,0x3fc1e40f107783901840a2), (1480,0x8003fc1e20ec074039c160070), (1504,0x2680f107003501980c005b82d013809904a824011007f03c813c070010), (1596,0xf707403601ae0c9062025c110048), (1634,0x3b81600af053023811a02e), (1675,0x17e07f02000fe07602f013c08202f), (1709,0x3f81dc0c005b02c015e09904b821c07c02e), (1715,0x3f41f60f307303901840a204f027012408a), (1716,0x7e83ec17409e04e024811407b), (1719,0x3b81c00d605b02c015e0aa04b824812008604001e40c205c028013c07c03801b80b8052010), (1747,0x2c00fd07003741aa08003081780b0050), (1759,0x7e83d01d80dc05f82f017607c), (1769,0x2fe0fd07003741aa08003081780b0050), (1770,0x8003fc1e20ec07382c0152070), (1771,0x1fe0f807883801a80d106603201780b4050027012a08803e01c0090010), (1774,0x2000ff07c03d81e20e907003441980c005b81e40e806102a814009e04d02101040700290110048014006), (1775,0x5c02dc1600a9052022010e028), (1776,0xc805c02dc1600a4044021c090028), (1777,0xff07c03dc1c00d906a032016e058), (1778,0x1dc0c805b82c0140099043812005c010), (1779,0xfe07e83b01c00d506002f016807f03e01e40c2050027813408404101c00d405e029011005002400a), (1780,0xf806002e416c0b4057829c10e038), (1781,0x3f81f00ee06c030016c0b405802bc1540a004c823811008701f00e005c018), (1782,0x74032015e0a4044021c090028), (1783,0x1900b005782a4148099044012006c028), (1784,0xf807003501900c005a02c013809904a82200fe05c028013c090038), (1785,0x5302800cc06002000fe06102a814009e04d021010407002f0110048014006), (1786,0x14c0a003301900c005c02dc1600aa052023811008704001840aa050027812007002e), (1787,0x1880a404a0230110085), (1788,0x1880c205202881280920460228110086), (1789,0x1fc0c005c82d813209004001e40bc04f01c00bc02c010), (1790,0x8003fc1f40ee06f03001740b605702780fc03e), (1791,0xee05802bc15408e01b80b8052027)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82b0241827e412860a1105b880a1c04ce026b05f880b3405520c87020980d5c0322019f00d18088402a2015301058083401ca00e304ef8272415e601b10679c03ac0221035784a1822cc1586078303908222c0fc204e500078160414820609030580d5c0abe056301b580da41a9a0cbf84e18140a082700e702094321e0eaa078303908222c0fc20d3f040783156175e014285f8c1f840e4207830445827e4128608ad0453822d402fa0889061b8309418420c1b03c081c7c18a60c590458821d404b207df01be80e04108a080f04d78268c001e019100cd8067c16d200c9005a8008418de0c61063182e5418b600e9062a803940229000f843a8268c108a09af045a822c403c6078103c181c840e3e0c53062c822b404b208b3044481f7c09ca016b00b38059418c20b9505e382da40336024900c5808f4003e000f05f7c160c0c15000f812c835ac001e022505f842e5611160889061b81f7c0fc200b50052831b418320c1f0611830fc18720b678510832fa0907082b04558229c0eaa0a770445834fc04c20de5017881504174e0415807381052069308b5045883564099a08ab00f1822b402c2017d043a8096411660781038f826841a2e00b100dc8093c0492024d012882c3403220b8100c582da4041a09c900b58059c003e09ad04d78160c191e084500ea80df413be02cd0191c0aa402a50049800b800541b320755022a8229c116208ad043a8096411660ac3022e829dc114a078303908222c0fc201e9066f834fc0c7a0049042e8120c1152015d00b38347c19b201cf06d1822ac064602af016680d2410560ba9055282d9c13f20943050880fec04ba0a41051e80e8216cf082b045881d54163a026105288373c05ce02f5067940d26116208a90459818f4158608ad04528059c19b201cf068f8057410ba0875012c829dc0f060721044581f84134200a705b3821140742034904d7827e416d20a11051e808641afe0529010442d9e10ea00a704d0818f4158608b1044581f840ae6057f01c482c64101e056b0014806a413cf0d7d010440d2610ea085d005382684116208a90459818f4158608ad04528059c19b201cf068f8057404b20a7703c181c84108a03a104d783634199e0b6900f88066c043201910104806040a5205a505d4815ac07ae0627050e82fe2064708b104548073c115a08a500b3805740c7a08a7043a8096415860755053b81e0c0e42088b03f0834fc059602c5014f80a8c15f20a2304fc813ac12860a11028880a1c0646082b02a28279c0692025d01fdc037407f509e78288830040b0e0a3d0563829a40dff0315031c40c8e0c7a0b7b05d4815140646063100be81bfc19b5048380248005c11660015031e836640eaa0455045382b0c08ba0a7703c181c84111607e100f48337c1a7e0cd3066e8286c0bc205df0241827e412860a11014382dc414560267055180b3417660dd50534829040741048384b081d5414ee0d3f014d8097c059a02cb01438256c14a20483041581514079b03cd01944120e1162085d0266822ac03da08ad00ba805841166063d043a80964158608a503c081c7c134200a704f381604071206090407813940906002906d1806440332019b00ce8088401020b6901058018c13c2099704d8826b4139201d505c68323a13cf0875042e8029c134208b30561818f419ba05e10458822b404b2088b03f082114074209af06ea82da41b9a019b06d381822009300170459800540c7a0d9903aa81154114e08b10456821d404b20ac3022e829dc114a078303908222c0fc201e9066f834fc1ab201610024822a409be016702d380a9c19b202cd00e780df40702084504b38203c135e04a104fc828440a22028702c38177c0c1a04e705448287413ce082b057682ea213cf0ccf0002818dc0a8a02748250c21d4101e09a30422825cc135e08ad0452822a402ce063d03aa81154114e08b1012c82b0c08ba0a7703c181c84111207df03c081c7c128a0ddd05d4815ac1056054706678006c034a04a100ba806040b4a03cb01b182da4178e00d500348019413ce000b0643807f20b4b0633057c8158604be0b948250c21d4101e09a30422825cc135e08ad04548059c114e088903ef81e040e3e019100c98065c0336019f00d0801a400ca0b690672826940016000900578010c1616004701a8c03a4022100498456822c41a7e0d5900b0822cc0c7a0875012c82b0c0eaa0a7703c181c84111607e1066983374099a03c9014e817840bbe08ab016680df4070208450407826bc009209f904a18284416e20287055182c6404ce0a3102d2815ac1056062f00d4835720093087504078268c108a097304d7822b4114e0175014e80f2412c208b30561818f419ba08b1012c81d5414ee088903ef81e040e3e0d3f012f80b4c0c4a0de502b5806a4003605830304813940322019300cd8067c00820b69017d8011c00920ba70096c039c021d001b84b98360c1b12094905b34005e03d2001506cc8337c1a7e0433022c8115c089e073d03a181d440e0e075703af81d8c0e9e0759012c804b40ece017d000b81d6c02ba016700c88066c033a022101278006c0e9a01e500558349c0416020d05c2806c4036a09c900e18007c00420c9900d58268c0196007f84cb82654135a0b8d05734006e0ec60709039f81d4c0e8a0d59026781d7403c6020d00e68073c0e96037d016682d2417dd0017822b81d7c089e075903b3805f40ec6074f012c834fc09a60d5903a6807940156001704cc829c414da074703a4800a403720a9b04c0834ea002f045703b381d3c1a7e04d306ac81d340156076300f280b140596075f022781d6402fa025903ab81d940ea60745022c810cc0ac2094301f782ef4085a001703a48006c0a72054102a5837341a4e02e901278064402ba015b024c812c40eb9001b84f6835640e9a02c5016581d8c0ebe074f012c81d640e12073f000d80e240b020a4103a380ba41ade029f0155812c40942049906498138c02ba035105118064406720199003f435be0e92074d03af81cfc1add) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb8505c682114003e058106458323c06920161058680644041a09c902728059c03aa060904de827840ac601ab01abc00a401010349842e822d4059602c501c48203c17be02a9800e82df202a708ad03aa81154114e08b500be822c410ea0259045982b0c08ba0a7703c181c84111207df03c081c7c111607e1069f8356402c204cd04558078c0692) (ReplayFast.packedGroup 1 0x1a4c37340c110247845a821d410ba00ab045880794115a017d012c822cc158608a503c081c7c1a2e01b9054d8093c048e0249012580944132e099504d8826b4135e))))
def a4 : List (Nat × Nat) := [(7,0x7f03e01d80e006a83201800bc05a027813809403e01780ba05802b814009a04801c00a4030004), (11,0x1f00e006603241800bc05002700f807002400e0030010), (13,0x1f00b4054022010007903a01a00b004802100f007003501800bc05202200c004802000a), (36,0x1fe0f807003301800bc05002700f807002400e0030010), (63,0x2980cc03901a80cc064030814009e04d021010407a02200f007002400a), (150,0x14e067031c0dc05e02b814009e00e), (169,0x7f03e01e20e006a83441900c005e02dc14009c04c82500f804d02400e0030010), (291,0x3f81f00f107003541a20cc06403001780b6050026412808803e01c00a004f02400e005e018), (340,0x19009702400dc030017), (401,0x2ac0d605b826412e07602f01600ae052), (420,0x4001fa0ec07503981b80d506102f014407c), (424,0x14e06701b80bc05b028013c09a00e), (427,0x13605b01d807c03801b80c805e029), (486,0x7f83b81600af055027c11c02e), (509,0x7203501980c806283080aa04d), (521,0x6b03381900c706102180ae04f), (522,0x73035819c0c806383080ae04f), (592,0x3fc1fa0f807b03c41c00d406883301900c005c82dc1680a8050027012c08804381d00e005802400e0030010), (688,0x37817c0a004f8258122087), (722,0x2000ff07e83d81bc0be050027012c092048822810e07e), (895,0x10007f83e81ec0ee06f02bc15608f), (1267,0x1f00c005402000f2074034016008203e01c00c0052026), (1459,0x1a2c17605a), (1482,0x2d3832013c07f02d012008203f), (1527,0x7e83e81d80dc06a82f00f8075), (1578,0x1840b705802bc1520a205002641240910450220050010), (1603,0xc805b82c015e0a004c8120050010), (1631,0x1ec0ee074039c18c0a6), (1657,0x14e06701b80d605e028013c09a00e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x191025ac0884041501878422826bc11620259045982b0c19ba05df02f081c840f060cd3050d828740f02071f062983164111207df044581f8409ca016b00b28370418c20c2d02c1815f41b9a0c67061482c64182e0c2702b5830741872050b061e8028400b20069010b803540412018700674005e002a000f053a8366419be0d3f02198116408ae044f03b281d5c0ebe076303ac82b0c0c92056b000b81d9c04a6017d025a81d6c02ba016700c883364044201cf01068078c03ca075d03a6812ee06fe0558825ac115c089e075903b3806ec0ebe017d03b18094c0eca0649056181c240e7e075303a28116408660d3f0269833741576007f016580b141ab2038501c781d340e96074700f280d3415d60483011c81394049e019100ad81d741b5e09f901f7810b409620c9281a6c1d340eb2076700dd81c240e92055705ef82ad416fe01e981f7810b200ff045703b282b0c0c920cdd055d8134c089e075903b3806ec0ebe017d012981c240e7e075303a28116408660d3f01458355c13f20bf3021682c440eba040b03a68056c03da055705758120c1ba60238800bc00541b3204330007829d408ae07650561819240ad60757022781d64180606b703b181d7c0e12073f03a981d140db20459066f834fc0d6606f1035781b7c075e0ba9029a8151c0d36074d034781d240db60017036181d6c02ba0167068f83364176601cf0024801fc13f20d1b0690819cc0d5201e9025d8133c053e02c5057c80e3c0e8e0d9301c2834fc099e042d025881afc058a038f0345812e4096a069703a581674069904bb83a681d8c0ebe075d01ef8368c0772041d812c80f9a03d3076303af80574075e074d034d81be4059a02cb01c280e3c099e069703a581a2c0e8e075d02ce8364c02ea0db900928368c0da2025900f480f9c0c4e06ee81a6c133c0556067b0354819e40dc206cd036481d8c0ebe06b9036c81bac1a7e066f034e81a0c0daa0675033f81abc058a042d01a68094c081204bb035581b14048d03df83a681cfc15c2075c81a6c1b840d9a06c903b181d7c0d7206eb034e81b540cea0da3036281d7405560409033d81aac048e031380be807941b410247836981b9c0dde06f90379818cc0cba03df0351407a60cf206e1036681b240ec6075f035c81bac0cde069d034181b540cea067f033e80b2c083a04cf035681b1c0eba0da300eac096404a606a300d1c1bcc0cb9007f853a81924075e074d03b181d7c0e12074504f6836bc16c6075d06bf8368c12ee0aab012c82dcc07ca038f0171401260e1207450024827ec13fa0d7e8024c1c240e8a0b63025580d341afd0017853a81d941586064902b5814d417520709039f81d4c0e8a0d3f02698334c07860cdd050d80ee40516028f05d980fac16c609f9053480acc071e0977001d4003e002a0d99066f807a4002e071f03c081f7c11120755045982294115a08b1043a8115414ee045d056180964114e0049045a805f4001e08a900ae8059c0322019b00ce80884049e0153042e8079401560d27010580834170a01b100da82724039e01c3000f8008419320cd902b1806ac1346007f05b44054e116208ad043a80964114e017d04548057402ce019101108067c0336078103c181c840e3e0c53062c81d54111607e1069f8356409be02af016680df4070208450407826bc039a09a3066780324041a0b690415800840172022f06308018c13f20a1101438099c04d6035105ca4018e163a0261001ec0bc41655000f800b822b4002a0d9903aa81154114e0049045a805f411620875012c8117414ee08a503c181c84111207df03c081c7c111607e100f48337c1a7e0153042e80794015602470415800f402c204cd04558018c13f2041304a182844050e09bd01668003c03220da300d180884049e0d550693808f4139201b100da8277415e60151807280066003201508007c1d5414ee0d3f050880a1c04ce094305b881334116a08b100a98217403ca08b3056181e0c0e42088b03f0813940906000f02c0829040c12060b05348158c148e031305118353c0bd2019984e1816c40a05000f8459813940eaa0a77069f82844050e026704a181334115608ad04588058402a604550453822d402fa0ac3022e81e0c0e42088b03f080e84001e0baf012e829a4090a031303048158c061500638452800f4099a08ab0456822c402c2082b045a821d402a6085d0055807940eaa04550453805f404b2045d053b822cc111207df03c081c7c1a7e0945058e8098414a20d4d0647806441b4602cd00cc8066c033a022101278160c1aaa0d27011e82724037601b100da8277406560c9d017380bdc101e03a100408268c00c60db700ea43536105608b5043a82174015608b100f281e040f060721038f8314c18b20259045982b0c111207df044581f8409ca016b00b28120c18c20d5b019480cac18ce02cd01738305c101e03a1060e8268c0b02060b053d80f54143a0c2d06148309c18720c3d04d68089416d20bb18124808f2007b082b045a821d402a6085d0055822c403ca08ad03aa81154114e017d012c822cc1586045d053b81e0c0e42088b03f0834fc05960bb10647827e4142202870133826f4007a05810520829a4148e0a2302718117c0c16049b02f98057407bb0bb5011e400f60eaa0a77069f80a1c04ce08b10456821d404b20ac303c181c84111607e1042283004175e0a6905238288c09c6003d00ae80f72191f082b045a821d410ba00ab00f2822b404b202a306ad822ac0a96015b05f8c08e4176b024f00c842ec61a7e02cb0415822d410ea085d0055822c403ca0259045982b0c0eaa0a7703c181c84111607e102728059c09060d5b04fc82844050e026704de800f40b020a41024d829a408be0b1a801ec34fc059602ab03aa829dc050e0267042e82b0c10ea08b103c181c84111607e1042283004135e0baf05348291c1492031305118117c0936058306e6814241762020f01858268c007a0b6904efc035c00f909bd842e81e0c176a08aa8241c2b0c0abe0349829c815040691) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7e1069f8334c19ba03b902f08177c07d603e701c280e3c04b208450407825cc13460187027a813e40ac209f904a182844050e0b710133828ac16320aa3041580b2c0ad6050b001481334155e00410455818bc13bb021306aa4158612c2025f0169c0a6c05a504f9814580acc0ac209f8827ac22c4115a04f9027a818941156056b00ad807b40352) (ReplayFast.packedGroup 1 0x52f810f831bc0312013900108036c19f504f98458822b4101e01a9066d814bc02fa04f58557818da030f0a75045981924075e085d0561822c4115a075503c181c841116))))
def a5 : List (Nat × Nat) := [(7,0xf807003301800bc05002700f807002400e0030010), (11,0xf807003301920bc05002700f807002400e0030010), (12,0x15606b01d80bc05802b811806e007), (30,0x5f02dc1600af047023410e02e), (36,0x3fc1fa0f507883a01a80cc05e02e816009c04a82400e0010), (49,0x17c0b705802bc140099048821c05c010), (63,0xfe07883bc1c00d506883241820bc050026412a07c03c8120030010), (168,0x15606b01d80bc05802b813c06e007), (169,0x3e01c00d406703201800b7058028013809904a01fc0a004d02400e0030010), (195,0x3fc1f00f107003541900c105e028013809903e01c00a004d02400e0030010), (204,0x3f81f00f207703a01ce0d606302d814c076), (209,0x8003f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006e036c1b40d906b83501a60d0066032c1940c8063831007e), (234,0x10007f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881b80db06d03641ae0d406983401980cb065032018e0c402040f2061), (244,0x7403601aa0c9063022010a048), (291,0x1fc0fc07d03e01ee0f407803b81d80eb07503a41d00e707303941c80e307103701b60da06c835c1a80d306803301960ca064031c18808003fc1f40f606f030417207e), (361,0x6f02f814009f04c823810e01e), (393,0xf807002000fe07903a01840b8058028013c070037), (420,0x8003f41e20ef07603701aa0c205e02bc14407c), (422,0x7f03bc1d40e806c035419c0c905b02b812e09004402000ec05e02400e0052010), (494,0x7f038010007f03d01d80c205e02e01600a003e), (495,0x35816c09e04b824010c010), (526,0x10006082f81780b005002040f2061), (577,0x3f41e20ef06e03541a20c205e02bc14407c), (602,0xb083e010007903b01a00b0038), (605,0x6b83241820b70500264110018), (634,0x8003fc1f40ee074839c1bc07e), (636,0x4001fe0fa07c03b81d20e407003781900a804001d00b8058028013c090038), (663,0x5d40bc85801c00d40510278138092045021010007403081700b0055028013408202200f005002400a), (688,0x37817c0a004f8264122087), (1246,0x3581900b604b823c10c048), (1262,0x12907c02000fe07903401840ae038), (1263,0xa082d80ec03e01c00dc04c016), (1496,0xa083f810007f03d01d80bc03e), (1498,0xbf838010006102f01700b0050), (1528,0x7f038010007f03b01b80c205e02e01600a003e), (1607,0x7f03c41c00c806002d816009904b821c0f205e02e014009002e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb99059f8003e04be0af88001c337c1a7e0d99000a8003c14ea001703f08222c0f0207df044481c840f060755045982294115a08b10675811741586064904538061c116a025300be8000c1152015d00b38064419b201a101108093c039e0313066d8083410ba01e300f38076c03c2037f027c822ac07d602a701d280eac075a03b10511820ac12ca01b9011d817cc0c1a0a8b0544812fc019e080f00b2c14a4173500cf80e7806a4034e056b066382ad40aae09c5054f8325c0b0e0127005fc0a4402750003800b822b419be000f000a833ac114e0187045a805f41162025304598192415860d9903aa811740f060721053a834fc19ba000300b2813e410ba01e5006780e3c058a02cd01f580584145a00bf053d806441446024f02f9808f2019f001700c3822d411620cdf00078005414ea0ceb04598192402ca04f9042e80794000608ad0453805f404a60d9903aa811740f060721044581f841a7e080f01208091c019e084501c281604167a0b4505d64033e116a08b3032482bac15860cdd022e822c4115a07830390822240fbe0781038f8222c0fc20a7501288138c048603e700678135c02b602cb045580a8c053e09f905118250c142205ef02f582dc415460b2702b580f8e15660ad68067c268c135e01e500be8094c0322031300cd80884049e01c500e58033c0416023d011c80084003e01a504ea82bba04a308b504588079411660ac3066e822b402fa025303c181c84111607e103048120c0b06056b0189806a409ae015b056980b2c11560251014f8092e16ba023c8123c22d410ba01e50456805f404a60bdf01dd8093c032204d700ad82df405950241840782174116a08a5044481f7c0f02071f041582f7c0372099f0014802f407760d3b01208092c130a097f04c18010c01ea094f066b4059600060015000b822cc1586000f032483374030e0cdf06758229c1b320755022e822c40f060721053a834fc05320247027180594071e03eb0163828b4048b0a7b0511405961a7e029903f081c840f06088b0145827e41622085d04a280a3c108a0293045983374116a08ad045281d54111207df03c081c7c101e0165058e8098412b60a51012180f9c048a03e301f540916134609af04b9805f404a603290197806ec05ee0d27012780904048a01910020809f6040600648121c29ec15c501658407822d41a7e029903f081c840f06088b0145827e41622085d00f282514051e08450149822b402fa02530452822cc111207df03c081c7c10560bdf00dc809f200070015000b822cc1586000f032483374115a0cdf06758229c030e08b500be822c404a6078103c181c840e3e0c53062c822940fbe07e1053a836641a7e04e500b5805940c120c6102c18319c182e0c1d01238088c09f2085d00f28000c071e02c501f580584017e020d002dc094404790003845a822c403ca08b3032482b0c0c12058302c08222c0fc20a7504078000c15d60483011e815ac04a201a901074000e108a080f04b9822d403ca088903ef81e040e3e082b00dc8267c005200bd01dd834ec0482024301228260412f2097b00208013400d201a700d28000c00b60ae6827cc229c0eaa078303908222c0fc20d3f01bf80b3407d602a101d5827e410560a110254c2dec050d022384448222c044605f50112c17cc178a022506148129e187a040f8613830e2077701b901dcc02f404710247800b822cc001e0015032482b0c0c12057d02b883374030e08b5045881e0c0e42088b03f0829d41b320cdf069f80a2c053209f905888217403ca024701c780fac177e02c70516802fc14f605b1050382824144603d106a78120c1386050902814091e116a08b1069f80a640fc2072103c18222c051609f905888217403ca09450149822cc0c920ac3030481604108a08ad06758229c02fa025303aa81174114a088903ef81e040e3e0a7504078091c0ad604830685820ac17be027d84cf800a4017a0b7f069d80b1c130603e28123c22cc0b0208450407825cc1a7e029903f081c840f06088b0145827e41622085d04a280a4c0b0608ad0458822d404a608a503aa822240fbe0781038f806a415c20ad3055882acc042e006504ca82db4056603e305ba8098410550187800b8229419be000f000a833ac114e0c030459819240df20d9903aa811740d7206b70561822c4115a078303908222c0fc20a750375834fc0cde069d034181b540d6606f1033a819fc0d5e06df01d781a6c10ba01870361822a402ba0167036481b341a3e0cd900e781b8409f2067901238096404a606a305b980f9417da03e7037981a5c108a096701c781a3c105603bb01dc816740d16080f00148364c0d3e0af90511825cc15c202fd0377818340db2056b054582a240a8e062b025381afc0da606db0373827b4076a0aab0354835fc04fa0673025480a8c0cfa0b7503328103c0d5504a9833c81b240d8606eb033781a0c0daa067f03638137c0cc202cb05bf819ea048f0cdf06cc80054001e0017045281d5408ba0187027c819e4116208a9045981924158608ad00b383364039e06e1068f81b3402ba06c9053a80ebc10ba069b06758229c180606b703c181c84111607e10375834fc0d3a06d50378819d40cfe06af06d181b141156052f01c280e3c108a096704078167412e60ae102b582ea41056002906c982ddc062604a701518091c059504a7866c827e41422028702888001419c602750252c287409cd0247833e8192414ea0ac302b58151c0db60ba9034781b640d1606970361811740d72066f034181acc0dbe09ed01da82aac0d520d7f013e819cc16ea04a50253812a4081e06bf02d281aac0c4e02468555c2aac05c50ae1855282bb20a5f02c5015780b3209f308b10454822cc0c920ac304568229402ce0cd900e78347c02ba0a7501d78217411160889061b8309418420c1b06758229c0eaa045d03c181c840fbe0781038f81f841a7e0dd701c280a240522057302bf82dcc07d60b19012c80ee40ad60da3057c8288c115604eb027c814a419b6020900bf808840a5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53d029a8187c0bbe05e302f281d140ea6070905b182a8c176605dd0511827e4027a02b3051f8159c08ae074b03a2815ac0c4e074704b9800ea002f028b02bb818ec1a7e04d9068981fdc0e62089903b0827e4002a048b000b82cfc050e0cdd052f817840bbe0187857c804f4053600cf82e780b1a002f04d9050082814058e05cf0216400561b82) (ReplayFast.packedGroup 1 0x1dc177c0bc204d9068981fdc0e62089900c3827e2002f028f0145815dc0c760d3f026c8344c002e051f05618159c0ad60ba9066e8355c08ae))))
def a6 : List (Nat × Nat) := [(1,0x7c03801980bc05002700f807002400e0030010), (7,0xff07e83ec138092048823c114087), (10,0x4001fe0fd07a03701780a004e024812208a044021c0f8010), (11,0x1fe0fd07c83541980c905e02c014009c04c82540f80790380120030010), (29,0x3fc1fa0fb07c83c01d80d506483101480a004e026411008403c81c0090018), (45,0xbc83f810007f03d01d80bc03e), (95,0x2a80d405a826412a07402e01600aa052), (103,0xf9074836014009904b02200f2018), (178,0x7883081700b705802a414409204502200d2028), (273,0x18d41fa0fb06401fc0f6048), (274,0x18d41fa0fb064030817407f03d81c8090042), (288,0xfe066032016c0ae054022010007602f01700a004f02400e0030010), (289,0x7d83681820bf057827012408a), (290,0x3ec1b40bf04f027012408a), (293,0x17e07f03f41f609e04e024811408003f81d80bc03e), (318,0x2680b403c81a40b203c01c00d4048014), (476,0x17e07f02000fe076037017806e02f), (477,0x17e07f02000fe07602f013c06e02f), (497,0x3b81d20e706d02f81600af04f027012402e), (519,0xd6465f0640308090042), (594,0x3801ba0d4066027c13805c), (595,0x35918d41900c205d012008403a), (596,0xce05802b81400970488230114088043013c05e010), (636,0x10006703201820bc05b82c014009904a0120030010), (663,0x35c1700a004c8250110018), (1365,0x3d41680a80528288108024), (1392,0x7c03d41d20e606402a00f2029)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e100fa82c7404c20a5102f58124c08320b75017b80104139201d700ec806b4139e09cd011c417ae11ee042d05f98282c11c601f701dd81796047205c980dd80caa03eb0881040d8268c11ee00ab044b81fd4106e033b00dc800a403ea00530020825ec139205c7864c806b20b7f08f70440813640fee0731068982264051609f905f0821a40156028f0428826bc04ae076102e5814ac058e0bbf040d82804140e08e304d182c84177201f700bb8033408a20249046680eec0472083700dd80cfe14d6032a8061c15dc110208eb047b8095c0ec20899039881fdc1a7e04d906898296c14c20a67059f82b041aea02790466805f40b7a028b019f827e417c20a01058e8281410d202c7041b80cec018601fb00fb8176c11c604c3014882b3c037d05bd868980b2c140205bb84fc8165612860bba819fc23dc0ec20899039881fdc1a7e04d9068980a2c13f20be1050082c74140a0869016380cec0b9605bd00fb810b411c60251823d8130a002b0cdf069f8000c09b20d130128818ec002a033f028f82b0c095a074503a981cf40e860751038481c1c0eae075f03a781d6c02ce0d1f066c815e40ade057503a582c64135e0b39022c816540ad60d5901658266414b20a550536829c40e9a050303a481d1c005200a704a1825cc019a025d00688034c020a03f500218332c129a005502dcc26140b630983007a416560e9e057903a5826bc0e8a075302b7815d41632057b0384818ec1a26004902558266414da0a71014681d240e8e0973003280354019a00b10053802cc0e9a038302ca80b1c0c6a0557814e82be2095b0457053b8159a067f0cdf0001834fc04a20015031d81a9409b20d13034e819fc0d5e07f7039881cbc0fea089703cb822640ec208bf04758220411b20167019f83564059602c5043480e5407160b0503458206c0d2e0851033d8268c12e609af02ce812b41a3e0cd902b7815d40b8a05b902818250c13da0a1102ab8295414d6025d041b80fd4005200a700668034401a6010500218332c129a005504c28260c01ea045b0215836041641055783b08284413da0899039881fdc050e0283013c813dc14560d7b057c8288c0c1a04eb054680c5c1a42042d020282a8c138a054f029940c5e062a0317031c4140e076a09f9025bc2824085904ad843481a6c0cf208eb045f8236402ce06cd03b0822640e6207f70361809440c7606f90365819bc0d0606d5035981bc40cea06df05308299c167e0ac50560835d404f20a01027b828ac070a045b035b8233413f20d7b013582be40dce06b906018250c1b4a06710377809740832042501fa81ab40db206a7022e815ec0b920b33037081ba413860551036e8140c0636031f001981a840c72068d0342812b4096e06bf0362819b208bb063b05cc8176c09ce0a8b0544813240e06037f831b80c840c65033f8475822fc19be0003069f80944002a08d900b3822040ec2063b026c80cfc19b2057902bd836cc10a2094304f682844051a09fd04ff826bc06fe03e70216810a4082e045d04cc829ac14de0837040d825cc00ca00d500668029c10d204d781c182f5a019b00cb00138033208bb063b0475822fc11b20167066c8347c0ec2073103fb8344c050e0a69026b811740b72059302ca835ec058d04d782f082be404ce0bb2822ec23340c7608eb045f8236402ce0cd9068f822640e6207f703068139c15120a1d022e82924097f0b79041b411760c760b3305d982ad40dfd03e78428826bc0f2e089703fa81cbc0a5a052b040d80f0e13460973003280ec600da0d3081bfc22040af2085104d7827fc11d60761026c834fc04b2015d02e4816ec0b8e02c70216810a4082e045b046680dfc13320a6b0537820dc10360ddb00cb80354032200cb00ba8029c075b08e301d2c0a9c10d1037f8466827f40ec20a110143829a4074a0a49027b40cfe11d608bf066f8000c1a7e0251000a8236402ce088103b0822640e6207f7031d813641a260a5b053082cfc158a0ac106ba809e403d6045b0466827e4051a028904ff82144135e038501bf80cfc085a05db02e9815ec1666039502028206c11c6097300ab805d400ca019700c88009c1695033f8428823ac117e08d900b3822640fee063b026c8143405220b3304e38177c173205d7027382a2c07060a2102b6821a400bb005d019f40dfe0fee089901c2827fc11d608bf046c8059c110207610398818ec09b20d3f012c80574035e042d01d280dfc0bbe0af905518099c145e0a31055a80aec0c5d03a584758057404b2089903fb813640bba0b33020282ae411c6030f01c7c05d41036019100cb8376a070b058b059640dfe11b208eb00ae8220404b202890428826bc117e0167031d80e0c072a05c102e4821a410360b9904d18376c09ce0a8900cb80354032200cb00be802b40c6501af81448214411b201cd03cb8225c0fea072f069f806bc0a56081b04d1825cc1bb6006d00a38010419ce003e8128c23d40eca051f0320803be08ae003b853b8005e1aea0566800ac34fc09b20d13031d815dc002e00150165800ec0a3e0ac300778176c19ba0187830f82ce2002b0577031d834fc09b20d130145800540a3e0ac302ed833741aae058b030f817840852042d02b58115c150e0a5503a28061a002b0293014780a2c0aee063b069f813641a2607f70398822640ec2088104fc8005408ee048b0128833740bc205df057c80a440bb606210311815820523051b028682a8a04a304d9069f82f8410d2085104d781d84113207f7052d8299c167e0ac50560817f4163a0a010502820dc058e042d04d080e540b7e052d02868206c1546097300148271c0ada0041002e8091e00da006a800bc18ec1a7e04d906898005c059602c502e7800ec158600ef06b18159c14ee07448077c115c089e03c2801dc1fdc0e62089903b0800ec19ba0af9014d828ac13f20b2104a18284407de0d770077400ee14b600ef06ba4005e0c760d3f026c8344c05160017052d8295419ba0d5702f08177c0076051f053b81d140ea601878384804f413f1) (ReplayFast.packedGroup 3 0xebc225c0fea072f039881fdc1a7e04d9068980a2c051e029304fc8214417c209af0434802ac0b7e02a502288116c03ae08cd04cc829ac14de017d0066820dc103600d101248034c01aa0de704b980eec00ca01fb00f9807d40ba902a5821580766140a0b2080ebc34fc0b7e08f70440813640fee0731068982264051609f905f0821a401560577012b81d8408a208cd00be8075c058e0bbf050082824054a029b05038238c177202870216807dc14be048b01878182c10360bdf041b81c0416a501d7847b81d8408a208cd00be822040156028f0428826bc05260257026c834fc0b9a02b301ca8206c13460973006680344049200d3006a8019400d6))
def a7 : List (Nat × Nat) := [(10,0x1fe0e006603241800bc05002700f807002400e0030010), (11,0x2000f107403401600a004882200e0010), (29,0x10007883a01a00a004882200e0010), (46,0x5d02d81680b3051024806e035), (97,0x1fc0fd07c83c01da0e006a83241800bc05002640f807002400e0030010), (102,0xa003000c204101f00f0070030), (119,0x10007883a01920a004882200e0010), (195,0x8003fc1f60f707883a01a0070), (215,0xf907803a41a80c904c825410a07903801700b004802080e0030010), (235,0x10107f03f41f20f407803b01c00d506483081800bc050026412a09104001fc0f8070030813409004101c0060024010), (236,0x34018e0a0048822010e010), (250,0x12e09403f81e00e806002e415c0a804c82000f007503901c00bc04f02400e006e024), (291,0x9482d007803801a80c8048014), (296,0xf606c035c1aa0c6062825812a056), (328,0x3e41e40ea07483241840a2), (338,0x1d00d80680324140091044021c090010), (395,0x8003fc1f40f606f02bc15608f), (415,0x3b815e0aa053024411c02e), (447,0x8003fc1f40f606f02bc11e07e), (450,0x3fc1f20f707503901840a2), (455,0x1e00e0054026412a08504001e40e006102e01600ae055028013c082038), (466,0x1e00d704c825c0e0036), (470,0x1e009904b81c00ac036), (472,0x9a82a0110068024010807003001480900440180090040014004), (481,0x2d015008803a01a009004202080f007003501480880300140090040014004), (499,0x3e41e00e906482d0110074038012008203800c0050020004), (558,0x1fe0fd07d03e41ec0f407403801b00d706a033018c0af04e023c0f805c), (598,0x4001e20ec0740324122070), (603,0x7403601920c404b822010e048), (607,0xf006702b813c08f04502180e004f), (619,0x8003fc1f20e806c02dc132078), (641,0x7a83a01b00d406603241840a204b8248114088042015409a048), (683,0xff07e83ec16e09c04c825c12408a), (714,0x3541920a404a0230110085), (728,0xa603300d805c028013408802b), (732,0x53019805c028013408802b), (733,0x3541920c205202881280920460228110086), (734,0x1b00d506483081480a2050026412808f0460228110018), (739,0x3a00f007203801a80d20660320120084022), (740,0xb005782a814c08e03f81bc09e02e), (754,0x2fc0fe05802bc1540a604702000fe07602f013c07c02e), (757,0x17e07f03c01d00d806a83241880b005782a811c08804382000e005e027812007c037)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x429020b811640eb2017d00c88081c0bb601fb025c82adc0255058f83b381c241b5e029b03ae8288c02ee01f70229c17d40479022b832282b0c0aee06090272833740ece074f038481d4c0e8a051f069f813641a26028b014780a4c1aae09f905f9810b408520be103ae8105c1412040b022c81d3403ee07590163802ac072a074704f48176c02570acb02d74030e002a06f503528337c1a7e0003026c8344c0d9606f1033f81abc0fee0731039781fd4112e0797044c81d84117e08eb0440823dc04ae00c303618236402ce058f033c83564059602c502df821a4160a039501c581b640156081b04288268c12e609af00668066c01a200d7006980354020a011b0336827e412860a110698808ac050e0283013c835ec08b608cd00be806340322001380108007c040e06a303748004c0dc2012b03728166c0dcd022b83b0828441286081b0434822fc0f2e089703fa81cbc1a7e0a55053580974106e00dd00148010c00fa0ccb00fb8253411c6004d002a806e4130a09830466803d408a60d348095c21a410a2059d04d78206c12e609a3005581a7c0d2e068b033d81a6c11d608bf00b381b3404ae06f703b081e5c112e07f50397819bc0d3a0683036a81acc0cea06df014380a0c04f204f7022d81adc119a026b035c8300c02fa067103688063403220021000f8055c0d8a06a30009804cc02560069035382f340d7a0059007482c2c005e06850021801f412a606ab0087806e40456068d0376819a20d47097300358019413c2005900e9804c4179a00e9007582c2c15ce002f04e7801f20cdb08eb03b0834fc1b5e02a504718116c0c47017705a74163e19be0003000a8030c11ee0761044c81cc40fee0d3f026c8344c03ae09f904a180a34051209fd008f8163c0c460661840d80e540c830a6f01844188e11d60015047b81fdc0e620cdf069f8000c09b20d13044c8030c03ae09f904ff8250c051a0289008f8163c0852042d020b8233402fa0761022d8220410a209af045f8236402ce025704d1825cc0b32086900558033401aa062306ed80194072a063982bd817420b3307f70398813641a26089904fc80a2410a2097304d780a3411d6038302cc815640af608e300328055c0c57019700c84188e0512085104b98268c0ec209ff069f813640852045b0216826bc13fa028d04a1823ac117e08d900b3822640f2e089703fa81cbc0fee019b00688035403220d3106ed8019402ae09c902bd8238c172e0cd902ed81014158205cd82c682a8a0b1f08810428826bc11d608bf046c8059c11320797044b81fd40e5e07f7026c834fc0a5a052b01f38206c0af601cd04d1825cc19b20d31056080344052200cd0055821a40b13038300d6c163c0bad011f844081fdc0e620d3f026c8344c113208f700eb827e40512085104d7827fc051a09430475822fc11b20167012b81d840f2e089703fa81cbc0b12011f0216810a4082e045b0466805f40b9a09990535829bc106e02bb040d802c403720dad00ab825cc019a08e300688092401aa011b0204834c41a2e0065008782724139e00010642806b20b9b07f70398834fc09b20d13044c827e413fa0761050880a1c0b9a0621840d81756072a030882e6c1d841a7e04d903fb81cc41a26089904fc827fc0852045b02168105c0512028d04a1823ac117e0167047b81754072a05cc82eac2204134608eb0466805f40fee0731026c8344c113209f9014482144135e025701638166410d20d7b0055812e4019a05d5006a8376a0b3308cd03fb81cc409b20d13044c827e411d6055904718055c01ce019102088065c0b320ddb02ea4173610a2097304408268c11d608f70466805f4135e08bf00b38095c0ec20797044b81fd40e5e0d3f02e680e0c10d200ab00668066c01a200d3006a804140236018d00c8834c400d6006500108007c02ae013104e48278400b208e305e6807d4081200e90075809ac021e05fd80da82b9a03af0881026c827b41b660b9300eb817ae133209a302e5c2fac1035011f8475822fc11b2016704408095c0ec2089903cb8225c0fea072f039881fdc1a7e04d906898172c0a5a052b01638206c134601d704fc8250c142202890428826bc12e60d3100c980344019a00b10055821a4054e083704718304c14d6017700ab823340506011f00c84075e11d608bf046c8059c1102025703b081e5c112e07f5039781364128a01eb05f080a8c1642086904718114408b600ab00bb8055c119a019100cd806741b6d00c38440823ac11ee025703b0822640e6207f7069f813641a26057700618075c0bd60d590162821a4072a038b00558206c10a209a304b9826bc019a019b0124803540b7e013502288015c119a0a6b00be820dc06760a9b02f7c07ec0bb505bf8440813641a7e02c501c582144135e08f706ac821a401560395040d8268c019a00d104b9822640f2e089703fa81cbc0e6207f70689814b40082003f00178332c1286094902df827e20bd70881047b8095c0ec20899039881fdc1a7e04d9068980a2c051e029306ab827e410a20be104d7821a4015605bf009a810b417e6045105048281411c608cd016382ee403ee017701ca80cec10360a6b04d1817ac0bcb02490066416fe11ee0881005582144135e025703b0814b40a56081b04d1825cc019a00d10124803540082006b0014801d4006608370609829ac163a026104668294402fa05e480ebc15dc110208eb047b8095c117e0761044c81cc40fee0d3f026c8344c03ae0d59016580b1410d205cb01ca80e2c0156081b04288268c12e609af00668066c049200d5009a8114400ae08cd0535805f4106e033b06de807dc1b5e08e2809ac10a4054a0bfa802bc220410a209af069f80b1405960d590475823dc04ae08bf03b0822640e6207f706898114408b608cd00be8015c13f20a1101f780a1c05d2042d06bd8064409620499009a804de026e0064802bc23dc02fa08810434802ac04ae0daf0471807dc0676005700f9c08e403760d5a80ebc030c0aee08810475823dc04ae0761044c81e5c03ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x74f03a5826bc0ebe025704d1825cc00ca0197006a80644019a0157005581d740e9a038302ac404ae0e9e075f03b38095c0e0e070903a881d0c0e7a075303a2819141586051f069f813641a260577066e8182409ca04e3011583564059602c503a680e54071600ab03a381d2c1346097304d780334033600d101248163c13f2094301f7834c4085a) (ReplayFast.packedGroup 1 0x7ee0e96075b03af8147c09b20d3f02558003413fa09ff0216810a4082e045903ac805f403f6074705388175203f7))))
def a8 : List (Nat × Nat) := [(9,0x3fc1fc0f407603a81c80e006603281600a7053026c13409403e41e00e006b83301920b605a02c01500a004b823011007f03801a40c205c02c81540a004f026810808203e01e00e006e03501480880420160090040014004), (43,0x2fc16009a03f81fa0f407803a01c00d806a83441980c906002d01600a004c82500e004801c0090030010), (97,0x3f41e00e006603241800bc05002700f807002400e0030010), (143,0x4041fc0fd07c83c01c00d406603241800a004e026412a07002400e0030010), (149,0x1fc0fd07c83c41c00d506483001780a004e026412007c02400e0030010), (154,0x1d00d806a83401920c205102801240910450220090010), (155,0x2680d505a01d00b205501e00e006a024), (214,0x8003e41e80f306c02e016e078), (235,0x1f20f007003501980c9060028013809904a822010e07f03800e0030010), (249,0xbf03f81800b605802bc13209704382000fe07602f013c07c02e), (253,0x3e41e20e006a03241800b4050027013209504801fc0e805c02400e0030010), (553,0x2fc0fe07e83ec17608003f81d80bc03e), (708,0x8003e41e80f306c02dc132078), (716,0x7e83e41e00e807003381920c705b8280132095044021810007002f01700aa05002080e0052018), (735,0x3f81f20f007483241800a004c82500e006102400e0030010), (741,0x7c83c01920b505802200e0028), (742,0x7c83dc1d40e6072035c1840a2), (746,0x7c83a01600a90520264110028), (754,0xbf83000c204101f00f0070030), (757,0x7c83c01920b504401c0082031), (759,0x10007c83d01d00d803f81e00ee037), (766,0xfe07203781a80c805a027810807402200f007002400a), (784,0xf907803a01600a404c82200e0028), (785,0x16007002000fe06102e015c0aa050), (789,0x9a838010006102f01700b0050), (796,0x8003f41f20e806c02e00f0075), (800,0x3a01700a90520244110028), (816,0xf907803a014809904882200e0028), (822,0x2c00f007403801b00c9050026412808704001fc0e005c02a8120030010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f011a814cc0a9e0837001b8014202bf08f304758000411ea0a8104408096414ae07610531822640f32073103fb82d0c05060287013c823340d6e045b053f81f0c14ba099b0378819d40d5e04d302de80a2c13f20a01058e8280c04ca025f0502820dc0d0e067105118268409c6015f01c5810b4091e0b99057c817cc11ee017d022ac02c4037203d1806580e460492023a81c5c000c11ea0731053f81e64144604e3036782a041102083704d081a3c0f860293033b81fdc1132028b04fc8134c117e0c03035c823cc11d602590541821440d2e099b036a81acc0de20cf7021281aa407220583024a811f40bf606c1037780e2c02fa00b106ae8032c11c604c301248372403ce0d1681c5c1b840dae088104d0823cc04b206f7035281bac0d3a06f3047b80e2c10d200a70065808640412015b008c40e4611ea04e304758220404b20799039882e6415f20a95047b8127c02ba02ba80afc2334000604e304b282a041102083704d0819c40d0e068f03e180a4c0cee07f7039881e641132028b04fc8134c11e608eb012c81adc15060851034b822fc14ba0a5704cd81b540d6606af0301817e40c9a06e303778057c085a03f10249811ec0d8203910379805f4016201b9030e8032c09c2011b007680442072306bf035381b640dde00030367825941102083704d081ab40ce20687034781f0c058e067d0365823cc04b206f7045f8300c0d720851034b81a940cde06eb034e81a0c0d66067f036f80e2c0d36086901d081674014e030b034f8032c005200d3008280154009a098504c1803ec01da0109027081b440c2a04eb037381b1c0ca5038b835f81ab40f8602c7033e80e2c0b4e04eb026540e2e0f8606df03638238c02ea0db903688031202bf06ad03e18134c058e067d0149819dc0fee073103cc82264051609f90479823ac11020259037b8300c0d7206a5037581a740daa0cf7021281b5c0716049f00af8117c0de60d5d047140e2e11e608eb00b3811fc02ba01cd066d805d40231015f835481b8c0d9e06cb033781f0c0d06067f036f81b04093e045f023282a3c0d8e08e3035e81b4c1b7200c5034d821a40b3a00a7034f8194a018b06cb033781a0c0cfe0c050345800540d32036302ce81a840cb10015832e8195c0d26035903504000e0db60b0f036e4000619be0d3f000180054115e07e1044581c840f060755045982294115a0ac30322829dc00020391067582f2c170600c500af822a402ce0cd902b7815d4062202c50166813e40b860a2d02b582c9c163203d10510829ec17f1015f826a80b140b3602c68000c0054115e0755053b822cc000606450561822b4114a088b03f08337c1a7e087501c5822a402ce0cd902bc815bc0af605750422826bc0622000100af8170c0ace056b022a80484164e0b190453820ac116a05c5812b8333a000308750422826bc115a08a500b3822bc14ee088903ef81e040e3e088b03f083564058a085d01ca81714101e056702b58268c12e60455009082c9c163208a704158342c116a00b100148095c02fa0b6900cd8092401a600d50082806340476005300268019400d20021000f826ac130a098300008002c1a45031182bc821140aea056f0454822bc0eaa0a77032282b0c0f060d3f000680a5413da0a1104fe80a0c050e0a69022a80c440ad605c302fa40c46114e097d03908222c0fc20b27055e820ac0622062780028286c04e905f5845381c84111607e1028281714166602c705248163616f6082a81c5c21d4115e0755053b822cc0c8a0ac30456834fc09aa0577066e816341ab202cb016282174072a038b040782114134609af02fa8159c0ad6045500908229c0c4e08b5012b802ac02fa01bb0065818a6049205ae8313c22bc116606450561815ac10ba057703048139419ba04d5045681e0c0e420ba906698187c1056029f02ed8029c005208ab012c8189602b60daa82fac21d4135e080f04b98268c0f060721044481f7c0f02071f044581f841a7e050502918144c0756007f04fc822d4128602570055834141a61058d8459822bc0c8a0ac3066e815dc09aa087503aa829dc0f060721044581f841a7e028b0147827e4108a0be104d7821740756056702b581154114e058d045a8095c0156017d00dd816bc049200cd02f0c268c1342080f04158175e072a0ba282d7c02ac1a4e05ef011c4163615860cdd06698187c0c520627031280a6c0b4903ab843a826bc0eaa0a77044581f841a7e052102828148c0a26080f04d1825cc00fe08b5012b802ac019600d10020800a40066082b058e8098414a20b21018ac15740655007f82f08177c1545001580018337c1a7e04d906898030c002a064701c880b14058e0315028f82b0c14ea0b9f0256815ac1706074503a981c240eae075f003f81d6c02ce0cd902b7815d40a060b2704fd827f414d20a7901b8c2af41765007f869f81364072202c7053a82e0c145a051f01628191c1a2605770669801fc0ba10315866f834fc000604d9006180054072202c701628191c1a2607f70398822640ec20a7305b782e0c0b3605af04fc8250c1422028d0144827f413fe028301438114409ee037101d580c54085a0d7b0534812e4080a0ac105998177206e308510475822fc11b20167044c81fdc07ce057b00e6833640bae0ac101b880a440b1a0d7a82d7c23ac117e08d900b381d8413da01eb06d982cfc0af20cd882cdc28b40aee028b04fc82804167e012b866e8182414f60b088061c1ce411ea0765028f8115c17ce02a50508833a2002b0015066f834fc000604d906898030c0a3e0ac30322812b40e8a0753039e81c240e0e075703af81d3c0ece0c53062e804ac0eb60167066c815e40af6074b04d7807ec1ab202cb016281d34072a00ab03a38268c12e600cd00cd80354020a006500348002400b20c63009981d64089e0b39029fc14fc0b1f05370599404ce0ebe075700b38095c0ea60751061881d0c0e8a011d00be806340322001f00ab804cc0eba0bcd014f803a418de0c1b0610808ae184a0c410103c2d9c1869) (ReplayFast.packedGroup 2 0x13b00ba800840b56010b84f28324403f900378428823cc11b201cd047580574117e016704408096411320797044b81fd40e5e07f7067b8107c04120d83066d80884042a0217010c8086c043e098704c9825fc1322097304ba805f402e6017f00ba8062400ce00cd009d803e4103608f700108269413d600ed0075804240216050f028e82b9c1616))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4e80fec268411b208510006823cc039a08eb00ae8059c04b207c303cb8225c0fea072f00518029c10d20381040d8006c1bb601a500cb8085c028e0b8100c880624041a) (ReplayFast.packedGroup 0 0x7170991007c804260212))))
def a9 : List (Nat × Nat) := [(0,0x3801980bc05002700f807002400e0030010), (1,0xf783c015c04f), (10,0x10007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006e036c1b40d706a034c1a00cc06583281900c706201720b7), (27,0x7e83e01e00ec07483801b00d406883301920c406002d0154088038014009e04801e00e0028004), (63,0x3fc1fa0fb07303901840a2), (97,0x1f80f906c032414008803e01c0090010), (98,0x2000ff07f03f41f80fb07d03e01ee0f407803bc1dc0eb07503a41d00e707303941c80e307103801b80da06b834c1960ca064031c0d805c82dc140099044021c06a018), (132,0x25c0ae02f813c09603e01800bc05400e), (133,0xf603f01dc0cc05a02b014c07403600f007002400a), (149,0x8003f41e80ec06a82fc17809e04e024811407c), (153,0x16a42c014c070033013209704801fc0aa04f02080e802a010), (175,0x1f00f007003541980c905002700f807002400e0030010), (254,0x7f83e01e00e006a02e416809504402140fc070028013c09a04802080fc0780380178078030010), (259,0x66106102ec0b4042), (277,0xcc4639061016808403a), (392,0x1fa0f907a83501900bc05002701320950380120030010), (394,0xf107483441600af055029811c02e), (440,0x1de0ba05702ac14408a), (453,0xa604b81980ae036017c0b8050027813407c03001780a804a00e), (456,0xa083f810007f03d01b80bc03e), (469,0x7e83ec1f20f107483201800a004c821c0c204801c00dc06a010), (488,0x7f030010007f03d01b80bc04101f00f0070030), (554,0x7f030010007f03d017809e04101e00e006002f), (671,0x7e83e41ea0f1077833c1840a2), (710,0xce06402b812e08f045021809e048), (711,0xfd07c83d41e20ef073033c1840a2), (727,0x17e08003f81f20f4074036010007f0370178082037), (738,0x7003000fe06102e01600a004f02080f007002f), (747,0x3e41d00c205782a41440990490228110028), (752,0x7c83a01900c2051026412408a0440120082031), (786,0x1c00b604b82000f206102e015c0a004f01f00e006e026), (787,0x6702ec15c08f045021809e02f), (788,0x14108003f81f20f4074036010007f0370178082037)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68f03a4837340db605c305f9804f40996075d02ef81bcc02b60b990272817120b870535029e8373407da048b02cdc0ccc173104cb837181d3c134206d9035c81d040526067703a281c24142607530145827e40ebe0259037b81a940d3a06d50378819d40d5e06a9021682fcc027a0a0902068282c0d8e075d02ef819f4058e06ab03438056c02ea0db9037782e64037e06d10272812340d7e06cd00c881b04018a019b06c281d3206c7044f03ac810cc0e8a0709050981d4c0e82028b04fc81d3c0ec6055f031e81d9c06c60419023d812cc0e9204c9819480cac017202f106f5412ce0ece017d03a780964153602bb03a68078c03ce02a1023fc130c0eb9036383b381d3c04b2042d05f98282c0eba01e3015d80d6606560748815dc02c40575031f821981b6408b206b902278298c17ce07410149819dc0e8a0709050981d4c051609f9053f82a0414ae099b053281bc40d5e06df050082814085a03ed01f88124c091e047b024581a9c0d8206e3036780c7c0ad60b9901998057c04de0b2702f48288a066705df058c40c7e0d7e0a0503568280c0d0e0741050080b1c0cfa0759035b82a040e9e0259037b82a0c0e9606970352829fc14ae0a4f04cd81a740cea05f902af818f40dde06dd037a81d9c02fa06d100af809bc04e60671013b80c740d8a075d02618079c0dca02bb034680cb4018a03d4818ec1a7c02fa06d1037a81b740d0e06cb012c81bdc0cde06a5034e81a0c0cfe0db900f180aec0d1a032d01ea8301406b20363034581a4c0d320664815dc05f4134205e5068b409de14ae0a4f0058802e40659015f83ac81d9c02fa074f012c81c240e82074904d080014016202770066828c404920d1700f18351c0eb9003780008298c14ba0a5704cd81fdc0e620799044c81f0c0ec208f5045f823ac11e60b43014382a0415060283013c8220410a2045b04668096402be08d900b380574039a003702118133c11c60da304348040c1bf20761014180a1c04f207c3050082c74059a083701c0836c2020708eb012c8236402ba04cf0471805d403220197042880734001a0db306ed83674103500378000823d41506085104798057c11b201cd047580574117e0167052b81d8414c6089903cc81cc40fee0b43014180a1c04f208cd060182a0411020259035b8116c0d2e0a7f03e1829740d0606d5035981bc40cea067f001b819e4058a0d5901658300410d20a01027b828ac1af6031305828368c13f2026b0511823dc0d8a0943012e819c40bc604eb021280fcc07ea04190081815440a9e0333015d80bae17a60b9c8081c1ab40d4e0a0106bd823dc09d6067b0434816740d3608f3046c807340dc206c9036681b0c0dee06b9044081a940cde06eb052b8293c1336069d035781b7c063a046904c58263413460b13018f8040c063602eb003e811ae0b52062c8234c0734019609a706c640c760dba06ef06d281bcc079e00a7035081a34065a062d018080bac096601f1034481a140d7e06e5033340aee09d6055102a78184c15460469026440ace02720c0d00d5c051c024f09930032400de000208f505418214411e6015f046c8073414ae07610531822640f32073103fb82d0c05060287013c8233408b60a7f0540822fc0f860a4f04cd829940de2000d00f5836cc128609ff001b810b402fe08f701c58099c14460af904b28049c035604eb05448238c173200e704b381042035708f70479823ac1102025904cd806ac092a031f018d80c740c6101ab847b8214411e601cd0475805741102025904cd80f3c0c660631018e80c7c13460ddb00d58085c02ea020d00fec16a411c50127852b81f0c11320799039881d840fee0b4305408298c0506045b0143809e4119a08d90541836cc02fe08f704cd807ac07160267057c82994149e085100068250c13fe0037053f8180c024d017f8479823ac02ba08bf00b38220404b2017d015d80644032e022105684049e11e608eb0440809640c9a0db303e1822640f32073103b081fdc16860a63052b80a1c03d608d90141809e4119a045b045f82974133606b301c58099c144601fd01598049c092a0309040d4049e0566096506d98236410a2000d04798073411d6015d00b38220404b20797044b81cbc171e09a306ed806ac032e021700a3805fc02ea01890106804ec11c6002104f2811ac024e02a706448028410d101fd83b08298c14ae089903cc81cc40fee0b430143809ac0ce206f30377823cc11d60881012c819341b6609ff021681b640d5208d90428800340cee01cd0370805740d920167036681b0c0dee0283013c823341806045b035c81adc0d2e06a5033781f0c0dd60a5d04cd81a740d0606d5033a819fc0d5e06df033e80b1c03fa068d023f81a7c092a0689040d80c7c046e0381017580c6c063a06c5047181a6c10d20685036e83694081204eb02ce81aac0c5a066302d481b92092b088104d18365c1bb5047f8346819f412ca08f304758220404b2064d04ff810b40db206a90428800340cee01cd0370805740d92016703668300c0d72066f04cd81b540d5e03cf023f80c74092a019100d58065c095f09870032412560dba06a1037981bbc11e60881012c81bdc10a20697035281bac0d3a06df00ba806040d8a08e30369818b4081205a702d4812bc0d56069b043480e840dca06bf02ce80c040d12065080d5c2144001a08f300e6823ac02ba01670440809640f2e072f066d80644032e019b0110836ec1bb60065003380324041a09cb04d2825ac139e0c8b00d5411fe13fe08510006823cc039a08eb00ae80964113207f7052e8295c149e099b053280cb40c32055102a78184c063e097306ed8360c032e01a700c88140402ea0aa30471811a40989031f852e8295c08fd01fd846c823cc11d60881012c81f0c1342031f00fe8032c01aa0ddb023fc0c2c103501fd8057807f2071708d904288003411e601cd047580574117e0167044080964119a07c30398820dc09ee09a1000280b1c04ea096100fe8032c033600d3006a804140322006504c9825fc0715) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3ed02478106408f6048b025982e640e92054106a78288c053602c706e882dd202ab076700dd81d7c02fa074f012c81d4c0e8a042d05f98102c081a0a0b03ae8056c03c602bb03a480cbc0a7200b9009e837340472024f01268064402aa04e500b38119c093d04cb82b581d140e120a1303a981d04051609f903a781d7c0dbe0ba9029e814d40a8e) (ReplayFast.packedGroup 1 0x2ab028b04fc82a0c0e96076303af81a5c14fe0a8103758297414ae0a4f04cd829940daa04590227810cc0d6e0759060180c7c0ce6036302b58132c02aa))))
def a10 : List (Nat × Nat) := [(27,0xf807803801980c905002700f807002400e0030010), (129,0xf007003641a80d106482d01600a404e026412a08803c81c00b80500278104078038), (147,0x9a02d00e806d01e00e006a014), (170,0x7301fa0f807883801b00d506883241840bd051028013809904a824812008a04401f00e004d02400e0030010), (175,0x3f81b00d5067031818a0c0057028012c09004782200f206101e00e0030010), (191,0x7c03c01c00cc06002c013209504402140fe07002a814009e038), (213,0xaa82d00e806d01e00e006a014), (254,0x1fe0f707801dc0e0056), (315,0x3b817a0af05301fc08203f), (345,0x1a80cc05a01d00b805802a814009a04401e00e006a014), (349,0x3f818008003f81d80c204f02080f007002f), (373,0x8003fc1d40e607203781ae0c205f02bc14409e04e024811407e), (398,0x7f03f41f80fa07c03d01e00ee07503a41d00e707303941c80e307103681960ca064031c0fe07703601800ba05c82c015e0aa053028013c099044021c0fe079030815c09e04101f00f0070018), (409,0x7f83f41f60f107783901840a2), (428,0x7702c01540a6048023805c010), (453,0xff07c03c01c00d806a03381980c005a02b8140095047822010c08503f01c00a004801e00e0030010), (564,0xf806f036c1b00d706a031818008003c81700b0055022010407c03c01c00dc06a030), (565,0x7f83e81dc0de06b82f80fc077), (575,0x7b03601a40c604b02400ac010), (586,0xf0060026412a08504001e40e005501f00f0070029), (599,0x9a02d00e803c01c00d4062014), (601,0x3f81b00d2063030013209004381e40c204f01e00e005e010), (612,0x3f81f00ee06c03001680b005782a8140099047022010e07f02080e005c018), (717,0x4001fe0fd07a03c41de0e406e030814407c), (737,0x8003fc1fa0f107783541920c5061028812a07c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc53062c809e4119a07c3026c8116c10a20881047582264112e07f503fb80a740a36052d029581434083e03e7040d815ec03a601c704d1825cc1a62019300368034400d600cd04d2808141206090106148309c186a0c3f060f83064093e08f7012b802c401920837013380b02093f08eb045f8236402ce079703cc81cc40e5e0c53062c822640fea07f7031d801fc173204e7054582a24143a02c105a582cc411c502c180108007c053f0c6d063040816064a0c4500dbc2a7c18a100c5814e82f9c05060287013c823340f8604d904288220411320799044b81fd40e6207f7014580a4c13f20be1058e8280404ca0869041b80b1c134200a701ca80334103600d100698035412e600290032801ac009a005500208272413c209d900db814b4040a05c6801bc0a7400020a63001b82f9c018a0764814ec34fc0e1a076b016040316018a0001053f82a0c1502003705318297414ae099b053282f9c0e82075703af81d8c0e9e074b012c80a7c09b604cf026981d740eb6016700e68124c053a0567031e81d9c03c601770106808840322011d03ac834e41a6d029d85f381d2c0ec601cd03af81d5c02ce073d039f81c240e0e0c53062e81d3c04b2075303a8830c40e86074503a081164089e075906d1805d40e9a019100cd80884041a01e303b382ea40e9209a1006680324014600af00108310418c60c21060d831ac18de0c65014e8317c059a0d9b01c08315c0e8e00db06c34124e0e96076300e681c1c0ea20743039e814940a4e01bd03a380824001609a304b9811a604260d30814fc000414c6003705f381d8c0ebe0a8103a7809641506074b03ab81c240e7e075303a281d04018a0a7f052b8266c14ca0d590165830040e9a052501848124c0eb6016700ae8073401ba029f02b3818f40ece00ab00f283634041a098b04c682684043600f503a48047417560758814fc1d8c0eb601cd03af805740e9e0259038481cfc08b2044f020c81d641b46031303ae81d9c053e0ba9051181d2409d609a10053811a209270a6305f381d140ea6073f038481d04059605250184835640e9a02c5054081d3c04b20a7f052e8295c149e05bd01f680fbc13f20b7f06d78282405360a0703ae810ac1446044f027181d6402ea048d03b3837ec01560bdd03a44123614ae0a65031e8375400fe056b05cc810460ae20b188184c298c14ba042d0504837e2018b0a130062834fc0e1a02c183d481ed4168607408062c000415060a81001b8298c14ba0a5704cd8299417ce074103ab81d7c0ec6074f03a580964018a0299026d8133c0582075b03ae8059c039a000d0208806f40ace063d03b38078c041a02170184406f60e9601bd03b1410460e96075f022c8113c0866075900ba80644032e03098032825cc04e3030903a34031600020a63001b82f9c0ec6075f054081d3c04b20a8303a581d5c14ae099b053281acc018a075b025580574039a000d04ff8032c085201bd82928149c0e8e015584b98360a019704ab04ff827b41286074b03ad800340ec601cd03af805740eae016703a7809640e8204590227810cc0eb2042d006581d9c02fa031300c881d34032e0bc08065c1d640ec6075f03ad805740eae016703a7809640e96074105d4818f40e920d2502b5806f4156a00e703ae8019c0e9a05a7003d8156200cf09a100e68057404b200a706c68033401a600d500328019c12fe0053803a8014a00f7074f04d081d2c0ec6075b00e681d7c02ba0167012c81c1c0ea20743039e81d0407020747068e8006c034a0197010b80354028e018905c0808340196013b04b58008400f6010b80518042a01cf075903a581d8c039a075f00ae81d3c04b2075303a0805d401ce0da300c8810440e9a019702ac80e041a3900c5853182f9c0ec6075f054081d3c04b2070903a981d140e820a13053f82a0c14ae0a4f04cd829940daa028b04fc80554018a04010215810c40a4a0507028a8149c0e8e09a30138815a40a86054903b3835940e920d5d0233409c60ec6074f012c81d4c0e82063d02ad81d9c1aca046706ae81d2404e204c88233c1c240e82075d06a380c7e09e2024d82748288a018b0a6305f381d140e120a1303a981d04051609f903b182a040e9e025905418295c149e099b053281bc40dbe06b703ac8300c049a0bdb02b4814940a0e0515029381d1c1346015f0339803140ece0d6500dd80b1c07420363021882dd408f602f1018f81d2206c7076703b181d3c04b20407050581d7402b60d5d068681d2404df00b90197403160dae0747035d81d040526067703a281c24142607530145827e40ec6074f012c81bdc0e960697035281bac0d3a06f1033a81abc0a6a054702a28170c06660dcd036d81a3c0e9206a9021881bbc173201bf03718364c14120407020681394091a06bf033e80b1c0d8e075d035581b340d8203a100ba836e41aba06d103798031202bf074503848284c0ea607410145827e414020a0502188123c091605c300af82e6404de0d6c8126c298c17ce0759035b81aec0e820293033b81d140e120a1303a980a2c13f206cb03b182a040e9e0259037b82a0c0e96066f034b81a940dd60a5705278266c0d3a0683033a819fc0d5e06030303817e40c7a06e3036781bbc0dea076700be81b44049a0673013980fc40926047b035381b040d7e031f034681d240992055b00dd81b64085606db05048101c081a0a0b033e80b1c0d8e075d035581a1c065e0db9005c803140d3e069b03a6816740ca5031f83b381d3c04b202bb02598078c063b040703ae409ce0ec6074f012c810a40862052702ad8101c1416075d06ae80d62049b0a6305f3818f40ece05f903778181c0d9e0603037181d640d6e06bb03a080a4c0cee074503848284c0ea6028b04fc82a040e9e0763054181a5c14fe06eb052b8293c1336067503578350414020a03050281b040cfa02c70356810ac0862052502938156c07e2047b00af80e840dae06a7035f812cc04de0273013b80cb40ce20361018e811fa02ab0a6305f381d140e120a1303a9805540e81) (ReplayFast.packedGroup 2 0x4e702bd827241732050102ed8146e0b22007e8278c2334110208eb03e18096402ba0ddb02788065c182a08f68286c297414ae06208278c18ec11d6015d044080964119a07c303cc81cc41bb6049500cb8064402fa017500c08238c0b26049f013380f3c09970af903194127e0f860837027b8029c058e038304344071e11b2079703cc81cc40e5e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa7f042880034128601c70286813c412e6088104d1827fc03d608cd044c81e5c112e07f5039781cc40fee0a5d0532820dc093e00050066809d401a200d5050e834c400ca) (ReplayFast.packedGroup 0 0xa5b08d906d9822fc02ce))))
def a11 : List (Nat × Nat) := [(27,0x7c03801980c905002700f807002400e0030010), (41,0x25c0ae03b81b807c03701980c005e02a), (51,0x3e01800b405701e40dc06102a810407803801b80d405e014), (61,0x7c03d81c00d806a03001720b705a028012008803f01580a004f02681200780380178060028010), (98,0xf906a83241800b4058028012a09104601c00c204801e00e0030010), (101,0x7e83e01e20ec07003601a80d106603241800b4058028013809504802200e004801e00e0030010), (115,0x7c03981c00d8067032418e0c005a028012008804301700ae05502800e0030010), (133,0x3d80fc07703301680ac05302080fc06c02f00f007002400a), (170,0x7c02d010007903a01a00b003c01c00d4052014), (175,0x10007e83c41de0e906c03541a00ce064830014009c04a824011e08803e01e40c204801e00e0030010), (219,0x74107803ac0e4070), (222,0xf807883a41920b404802000e805801e00e0028010), (227,0x7e83e41e00e907003501a20cc06483001740b404e024411e07c038012007803800c0050020004), (258,0xe060f007201c80e0064), (294,0x6f835c19e0ba04f027012408a), (311,0xb005782a814c08e03f810407e02e), (312,0x7402e01600a40480220050010), (313,0x8083e01e20d806803241880c005802a812008e044021c0fe06102400f0070010), (334,0xc90448120030010), (335,0x2e915f414409e04e008803c01c), (352,0x5d22be828813c09c0308104044021), (388,0xe806c03241880c205e828812e0940490228110048), (398,0x1920c7048021c0ac010), (399,0x37c1ae0cf05d027012408a), (433,0x7f03e01920c706002c0154090047021c0dc06803080f0070010), (520,0xff07e83d41e20ef07203541840a2), (563,0x3601aa0cf06303141740a004e02581240900440158030010), (564,0xbc82a0110068024010807003001480900440180090040014004), (582,0xff07e83c41d00e406e03541840bd05482880f8070), (585,0x7c03c41d20c905a024011008002c015409004101e00e0030010), (591,0x7c83c01b00ce057028011e088038010407e018), (613,0x4001fe0fd07b037817c09e04e024811407e), (632,0x3f41f20f0070036019c0c0050027012a091047822010a07903801700aa05001e00e0052018), (646,0x7c83c01d00bd04c82200e0028), (653,0x7f83f41f60f907b83901840a2), (662,0x10007f83f41f20f007003601a80d106703301920c005e82d015c0a80500270132095048823c11007c03801840a004801e00e0030010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82b00338001410ba027501e48169c1462063302fd814040665002780098000411660a81043a822b411620259052b8222c0f0607e103aa81edc0e420b15053180a0c050e0279045382a0c108a08a50090829fc115e0a5d04cd829940d060675033f8009c058a0d5901658300410ba0a0104fc8250c04ba010b045480fec03e20517045a8051e1752058c8085c2804137a02ab033d81f840e4207830445827e4162a0a63052e8250c04ba08b3053f828ac1446085d033c81b2c150208750456822c404b20279045382a0c108a08a50090819bc115e0a5705278266c14ca06d5022f8138c16e2010b045a805f401560a9b01ea820ac028e01f1024d815c40c0602178593815aa03e3016700e6805740625014782ae804ee05fe032c8085c1f840e42078304458280413f203f70353822cc14fe0a2b05118138c0d9e09bd022f81afc12ca0a830422821740b3a0a81043a822c404b206f703758229404f208a70601804840d7206b7034b822bc1336069d035981bc40d5e06df031e82be409d6048d05cc813840aba0529018380bfc0b060491007681b5c0d120687037081b04021600ab05808086404360b6904c58263401f5010b836e81bbc1b4a0a2b034d81a940de60631031b802b403e204b9025e81a7c07ae06e5035681b1404d60671032a4009e10ea08ad0458809641116078303f081d540f6e0721058a80a0c050e0279045382114024208b3044481f7c0f02071f04578009c1152016700068073402ba0df1014a822d4128609ed031e80a6c0ad60ba90685820ac00ce09a1000282dec10ba0275016380e0412c2080f06c4825cc034a006500cb8085c01aa014700c8806241702020d05b4804ec02ea002102d58042a053708b5031e822c4115a015d04228073410ea025903aa809e4114e078303908157404620267051182be4053603c501e7821741b4608ab027580dfc03e2020d06c680d36042e04ae814dc22d4116208ad031a818c409d6018104558064403de0d9e8118c22d40c7a08b104538222c0f0607e103aa81edc0e420b15044481f7c0f02071f041582684000a02750517828c40c5e06310557801fc0a2e051906c48203a004f08750458809641116078303f081d540f6e0721058a80a0c050e0279045380a2c052609f904a282c7414020265012f82814058e0027045a805f41ae10027845981c840f060a230271821d4105609a104228222c0fc208af031e82be41732057102c1815f41632056b0013802c4037200cd00fbc034c01aa011f80278030e12fe00648013c21d4105609a1045880964004e085d01d08029c0a5200cd01eb808640c6a003780f88083a004f08b1042281edc180a080f04b982b8400ca0bb7006a80f2c16d10013814e800dc0026001f83e38136401850013801b80a7400020a5704cd8299415020a83053f8004c0ec2074103a281d4c0e7a073f038481c1c0eae075f03a781d2c0a3e0645026c8314c17b6056b062e81164089e0759000f80b141ab202cb01ca81d340612074704d1825cc03ee075b00b38009c0ece025700be806ec015600cd00cd8092401aa010500c6816bc0042057b06318019400d2005900994009e0ebe075703ad8059c0e9e0741026c80b14072a074704d1835640e9a0761028f81c240e7e075303a282ea40a7a0749008f8029c13f200cd06d78066c0eba0b4b00ba8055c004e019080fbc1d0409b2029d016280e540e8e0d5903a680b2c0eb20645028f81c240e7e075303a2815dc07da03ef04fc836bc0536075d0511805d409c60b99019982aec1a9e076702a08095c03ee034c800fc004c0ec20037028f800040c8a0bdb022781d6408b20a570532815ac0e8204d9054181d2c1502074f03af81d5c14fe029d052e8266c003e075b02558059c13fe042d055a8047c0ece025700be807ec0376057b00e6817440706039503a681d1c03a700ab02d78268c0bc9011f83af81d5c0eb60167026c819140a3e074b039f81d4c0e8a05350599800bc1632033301c28271c173205dd027382a2c0706056d002e81d32005f09c105e74007e0ec2051f0322815ac0e8204d903a781d7c0e12073f03a981d14053a05770145827e417c2074d000f81d9c04ae017d0055806ec0b5e024900668268c1342074705f481d22003f057703b08147c0c8a056b03a781d7c0ea6074505d4814d40b86074905f9804f4134200a703ae8162c0bbe00cd00ba8176c1732019b012c8056c1b4d0013800082a040d4a0a7f0541800dc053a0a63052e8295c133606f1033f81abc17ce0287014181fdc0e62072f03fa8225c0f2e0799044c81f0c117e08eb04408214404f2045b026c823340d96011f033c80b141ab202cb02de80e5410d204f7051582804160a06c3046c8206c04d60a2304fc835ec02ce09a304b98250c04ba0425020c81b64003e06f5047b8095c02fa00ab00668066c01a200d7006a804140236019100c68004c1a61001f84b2825cc13460a010515818ec15f20b6b0275811740af6037f00be802ac019a019b00688035c01aa011b0032801a400b2002f012b806340012001f0585400be005e0043003e8254c038f023100874047e00020a63014e82f9c14ae02830143809e4119a003703e18136408b60a83042882a04110208eb045f81e5c112e07f50397829fc133600c5046c836cc03d6016700068250c13fe01c7021681434134609730278823dc023e025700be8166410d200ab00668066c049200d5008280644031a006b0032804c40042001f04f0801640af601d305e6816bc01d200eb02fe413c60002099b014e800dc15020a6305f38295c050e0283013c8116c0f8604d90541823ac018a08d906d9822fc02ce0a7f042880034128601c70286813c412e6088104d1827fc085a01eb044c81fdc0c76054302ed8174c0af605fb01c180e5400ca0869029680354019a03cf00558159e0c6a055182a88153e0a9e0b3282a1c23341132059302c882c7c11c5052d801b818ec0002099b014e82a0414c60be7052b80a1c05060279022d81f0c09b20a830475803140a59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1a982ce81972021708b104228222c0f0607e103aa81edc0e420b15044481f7c0f02071f0407806a4003500678456822c402c20755013c8229c150608450540821d4114a0121053f8222c0f0607e103db81c84162a08af052e8295c13360a65014c822a409be01670006807341be202950159822d4128609ed04ff803640c7a029b02b582ea41a16) (ReplayFast.packedGroup 1 0x437058302448121408e606e1036081aa40d7e010b01c0814a4060e069b042e81b5c0d12))))
def a12 : List (Nat × Nat) := [(9,0x3801980c905002700f807002400e0030010), (15,0x1f80f9064828011007c0380120030010), (19,0x7c03801b00cc05002700f807002400e0030010), (23,0x1fa0f40788394192085), (27,0x17807c03dc10007903a01a0070037), (51,0x7e83e01c00d906883301900bd04e025411e07002400e0030010), (97,0x9a02d00e803c01c00d4056014), (133,0x3e01d20c805a02a010007402c012007803801800bc030010), (143,0x26812e05a02b80e806e01f00f007003501800bc02800e), (157,0xee07482f81720b005782a815202e), (163,0x1fe0fd07883a019c0c8058025c11e08a04301c009e048), (212,0x10007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006e036c1b40d706a034c1a00cc06583281900c7062006e035), (227,0x29c0ff06701fc0ee05e028013c08c00e), (233,0x10007f03e41e80e806c030010007f03701840bc04101e00e006e029), (248,0xf807002000fe07903081540a004f02680e006e035), (251,0x14105a02b80e806e01f00f007003501800bc02800e), (267,0x4001e40f107603a01c80c205802bc144070), (269,0x10007f83f81fa0fc07d83e01ee0f007783b81d80eb074039c1cc0e5072038c1c00dc06d035c1a60d0066032c1940c806383100fd07c03d41e20e906c83541900b905a026410005802400f007003501800bc030010), (280,0xfd07c03c41dc0e9067032015c08f04302000fc07402c012008203801a8060020004), (422,0xbc82d00e803c01c00d4062014), (673,0x7f83e41ee0f0067031c10c070), (679,0xff07e83e41ea0ef073030815e0a2), (680,0x7f83f41f20f5077830815e0a2), (691,0x8003fc1fa0fa07c83d81ea0c205f02bc14407e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb15044481f7c0a420523010d8203c1346097306988064c01a2010100c880634019a01310010802c4179a0c610415803a404ce0b9481e1c22b4114e017d043a8095c02ce084503c081e0c0e42071f0629831640eaa08af00e6805740436019102e2815ac032e019b06dd820ac0376006506308099c04d6017304c382e540199014780098000414ca099b052b8298c115a08b30540829fc114a088b03c181f840eaa07b7039082c5405060121054182114004e01b50454822bc0c8a0287013c82974028e03c306ac80b2c140209f904de8250c04ba059301fd82aa40a2605da81e1c22b4114a08a900b3822cc115e064503aa809e4114e084503c181c84111607e1000680a5413da006d05d4815ac1056053d029a800141666027502ed828740c3e04e705cc401b60f060845045480034052a094304568229402ce08b30322821d402420781039081c7c18a60c59044581f840eaa07b7058a82224186e07df0290814140a46051302ae8086c101e007f02bd8268c12e60b9906988139c15120193003680344143a006b006682694187e0c1f060c80b04169600c904558095c17ed014784538222c0f0607e103aa81edc0e420b15045780f0c058a02cb02e782804028d03c3845282114115208ad00ae8059c039a000b045781914114e0875044581e0c0fc2075503db81c84162a000d014a80acc13da09ff006c8086c1752056b0415814f40a6a000505bd8171416660275016381404145e0a3102e080eae06660632810dc21141116078303f081d540f6e0721058a822240fbe0781038f814840a4603c30407406d6116608af03228222c0f0607e103aa81edc0e420b150143813540aee0161051180f2409c60b99054a817a40bda01b5010d827e41286028b05b88356405960aa304de81414055f059702ed4086e10ea08b5012b819141116078303f081d540f6e0721058a80a0c050e0279045382f84163a085d041580eac0bde02ba80dac222c0f0607e103aa81edc0e420b15014180a1c04f208a7045a805f409aa0161043a822bc04b201b504fc8250c05160b7101628126c0b9e06fb02b582c9c04e901b5844581e0c0fc2075503db81c84162a02830143809e4128a0b1d050080994140a0d7280b0c2c5404be0a2b04fc80376051602ca8013c004c00020a57044581e0c0fc2075503db81c84162a0a63014180a1c04f208a7045982a0c108a0a81043a82294115a0121053f8297413360a65045880964004e01610033806d4115204df015780374116a015300f88217201bb08a504568222c0f0607e103aa81edc0e420b15014180484108a08a900b3822c4039a000b0297821d404b20287013c8229c0f02071f062983164111207df0457818f4043609f9012e80fec01ba0aa7015982ea40ad6000904158342c18c209a100028319c04ea0c17050e8307402e60c2d06148309c18720c3d04bc8028c07ef004f00698033202e70173007482e040637019f00884086e115e063d0422822c4115201cd04568229402ce0875012c8222c0f0607e103aa81edc0e420b15014180a1c04f208a7009082c7414060265012f820ac19aa0a23057c8268409d6021b02b58342c06360381018582174014e002901ebc0334079f00d3002640c6e108a08b10454807341116078303f081d540f6e0721058a822bc074205a702504002e01b6000b01594086e10ea082b04d081edc0aba010b031880e04016603d680dac0004002608b305318295c1116078303f081d540f6e0721058a80a1c050600270033819e4115a08b100b082a0410ea02590452809e4114e0c030090829fc150608af052e8266c14ca06d5035981bc40dbe04cd0455805d4043608b500f180aec10560b1d0133827e4144604fb04a18138c04ba0b710243811c4090a03f7036081b8c079e01b505cc815ac0bd20b2680dac1b640d4e06bf036781c8414fe078303aa8298c14ae088b03f081edc162a028704cd82a0410ea08b1012c80a0c04f208a7045a822ac03c602bb04158099c14460965058e8104c0d5a09f904a1809ac0d1a06f500ba81b441b7206c7036481bdc0dd608a50601804840d7206b70541821140d2e06a50337829740d3a06830359819d40cfe06af02fc8157c0dde04e1036e81174036a09a303448321c0616069b042e826f406360c0902ce819f40d4206850327406d60e42088b04538229401da043704e2822c4116a01e300ba821d404b2078103c181c7c18a60c59044481f7c089e0c6105ca80334178e0249008d808e4022a01b500728116208bb072104458229c114a00ed021b82714116201e300ba821d404b2078103c181c7c18a60c5903f081d540f6e0b15044481f7c101e09a304b98113c18c20b9500668034402360d31008a8069401ca0bc7022cc072c15fd044f84ac8008402d60bd9007e40f3e11660a81043a822c404b2088b03f08266c0ac6055d05cc8353c0a12050b05598203c1aaa027704d1808640199021b844581e0c0fc2075503db81c84162a02870459822bc0dbe063d010d815ac0a7a053506e680f2404be09f904a18097416e2048102cd40f26144603c5857c80a6e09c60b98810dc22cc0c7a08ad044581e0c0fc2075503db81c84162a02830143809e4114e04cd0455805d40da208b100b0821d404b206b9035281b540436029b04fc8250c04ba0b7102408121417320af9003f8099c0a160d5d041540a6e116201e3043a822b404b2088b03c181f840eaa0721058a80a0c050e02790453822cc163a0265012f820ac19aa0af904d0802c41aba04e505cc81c14178d021b844581e0c0fc2075503db81c84162a028302ae822cc0c7a028703798086c13f20943012e82dc40902048505cc82be400fe0a2f051880a66155e062e810dc222c0f0607e103aa81edc0e420b150141815740dba08b3031e822c4099a08ab06dc81b1c0cf206c9037b81bac050e0279035b821140d2e066f034e81a0c0de20675033f81abc163a0a0105018099404be0a050347820ac0cfa02cd0343819c414460af903568268409c606ef05cc81b3c0435) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x721058a82294001a029504a1827b4078600e902b5806ec03a6056f02ba82c9c105609a1000282dec016202c7006680e0c072a00d3042e8203c009b002900264074e10ea08b5012b8176c0ba2037b01ca8217403a6080e8098c229c0e420b790415403a6115a017d043a8095c114a0167042281e040f060721038f8314c18b2088b03f081d540f6e) (ReplayFast.packedGroup 1 0x1d380ae8074c0376056a81bdc22b4114e08b500be822a4115e06450422821d41116078303f081d540f6e))))
def a13 : List (Nat × Nat) := [(5,0xd406602d00e805c02c01540a004d01e00e006a005), (19,0x3e01c00cc05002700f807002400e0030010), (38,0x12e05701b807c03701800bc05200e), (54,0xff07c83c41d20e006a03441980c806002e816809c04a81f009e04801e00e0030010), (110,0x6c035414009904b022010a018), (116,0xf907883a41c00cc064030016809c04781fc0aa050027812007803800c0050020004), (152,0x3381900ae04f023c10c048), (163,0x7f83801b00cc05002700f807002400e0030010), (176,0x6c03541840a2050027c132092048823c114018), (185,0x38019c08003701840b6058028013c09a00e), (218,0x7c83b01aa0c806002e81600a004e02300f8070030814009003c01c00d4030010), (233,0x2000fe07c83d01e20ec07403601900c005802640fe07003081780b20550278120078038), (269,0x1f20f10748320168074024010407803800c0050020004), (332,0x8003fc1dc0e9073837817c07e), (333,0x4001fa0fa07a036c1aa07c), (343,0x8003e41e80e807383601ae078), (397,0xb083380dc05e028013c09400e), (445,0x7f03f41f20ec07003601a80ce06603201800b4058028013809504781c00a004801e00e0030010), (469,0x8003fc1fa0f607883bc1c80de06102f814407e), (481,0x8003e41d80e006703201800b4058027011e07f03c81c00aa050026812007803800c0050020004), (482,0x4001fe0fd07a036c1aa09e04e024811407c), (484,0x4001fe0fd07a035417409e04e024811407c), (487,0xa082b80dc03e01800bc04c00e), (491,0x6002b80dc06102080f807803801800bc04c00e), (507,0x6002b80dc06102080f807803801800bc05400e), (556,0x1e40ea06a033010806a022009002800c004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23e800ec025c012a030d040f4004e053a0001002280074058e0a8103248044419760013004e80f92022307c503b181cd40f3a07fb044e80e4c055900138088832ec17ce001301f240b1e0002029d002280074004202cd004e81f140ec6073503ce81fec113a02c68166c21cc0e3a07b103ed81dfc0e9e02c781c680ab6059a0be7022b82c84013f0a1105ea4027615060ac3014e800040122009f004580264013a0bc9006382f9c08ae0b2105088283414be0b3d01c182cbc0b02025f04fc80c2c0f760a05013081ee40f5607ad066481ef2018f0753039f81c240e9a07470046c149417350021801080234028e076303ce8009a011b002103bf81d3c004f0a110013400760fee073103cc822640f860761045f823ac11e6025f04668031c150203930162814bc059a04db02698238c11b2017500b38021c10a202c705b980fa404b6063f0516823dc03c6023f041b8330c10d2008d000e8206c036a02e7015640b1e10a2008b004c821a4103601b5051d801b2010f0393044c81e640e6207f700438025401220869040d80fa40542036d0133c27e404230a3d01864031e11e607c3044080034013a0091004580264150602cd04348206c1476030d0036c0da406a90045814e800041426006d05338298c141a0a51052f827ec16c6004500e480e1c04220649022b812b40ad203e501f582c840a4a0507028a80c84018e03950517820e411da07c5046081fec113a081d0168835b4051e09f905a08338c011208fb03088236c1b6a0a01050182814119e016f043580d1c1af208e500ba80ddc09b601f9011f40846070e0a1303fb822640f8608bf0475823cc13f2028f06da8236411c6016700ae8084416e6025b031f823dc03c60177012f82334023a023f00c8820dc049e0cc3013080edc10d20b21016380234084e0be9040d4097e08a20b40811fc0474176a0be48108c022c01320869040d80bb4036901c984fd8283414c60a67007181924095a0525008881f1410a6081d01c98023c07c901118531832ec028e03e48071c284c0fee089903e1823cc10a20db304fc8021c012a04d304348301410350045800080a7400da0a0d04fd82d8c14be0a6305338284c004e0267022b82c84008a08ed03e2823040ff6089d044180a3c052e09f905a08236c1b6a0a0105018097c04c20a0504678059c1af208e50168820e4023a04db00ba823ec19920257005882074032200890127821ac1a2e01f9005dc0ddc1a0203748022c0004053a006d0506827ec16c60a5f05098009c04ce045705908298c14ce0395043981ec40fb60877014780a5c13f20b41043d836d404ca025f01308281410f2087d0413833241016009500468011410b202d1069e821fc10f20175008e8057402ce0191012780884033e087103ec8221c037201e300b980444021e0211011c808fc01d600e300e780724038600bb064f80d4c044e033506b440e56141a09fb05b18115c14be0a6305338027c0132009d01c180e5401d207aa81cac284c051e0adb0185827e207070a850543820340a4a042e8185c2b6c08ae09f706da828041406025f01308098c058e030d04028136c10260815040882064102e011d00b3805d40322024f014180b4619a2063d02b9815fc050f0b1902b440a0e104201e3068b4099e142607f7044c81f0c11e6088104fc80a5c0116009904348377c10350027852f82834001a002705908099c0ff6089d04418214c13f2008f00498280c04f3030d040e4099e14be0a0d00a3821cc0fb6084104fc8025c012a0a0301868202a028f0091004c80274100e00e9829282ff200db0a1300748051c00da0be7032481d040e8a0753038481d8c16e6028900458026413f2074d05fa81d1a00db00e901c382a0400da0a1303fb81cc4113207c303b0822fc11d608f3046c80a24050e0283013c8116c02ce015d04fc8280c04c208cd06da820dc11c6017500da8026416e6025b031f8064411ee024f00f182f92036b0b8b040d4051e01d20a8100368051c17ce064903a081d8c0e960393004880f92028f073103e181d8411e6085106d980e4c050e0283013c8021c012a009104f6827f4119a0869040d80fa402860a2f025f403a614260021007482f9c0e82074503a981c240ec6074f01448022c013209f903a681d1c0a4a0a3b017680c2a01d30a1303fb81cc4113207c303b0823cc11020289014b80a1c013209f9040d8280c01cb0a3b018640086001a0be70010401b600da0a81007482f9c0c92074103b180e4c01ca03e48074c284c0fee0731044c81f0c0ec20393026980a2c050e0bd50163401b600da028303a081d8c0e9e00e581478004a00db0027014781f0c08ae07408013c003408ae002183b181d3c0027009103a54003611e608810048821420003000105328266c14ae0a5d05318004c115e07e1044581c7c0f0207df044481c840f0607b703aa822cc114a08ad058a80a1c05060a810541829fc04f20121043a82114114e00270322806d41152016700a38134405a204dd0455805d4001a02cd0500828ac13f209bd0511804c41286025d06438259404d603fb04d18144c1752056b045a806ec04ae019100cd8067c019a00c90087802d4014a0021007282c2a001b08ad03aa809e4114e01750452822a402ce08b3045781914108a0875009081e040f060721038f8314c18b2088b03f080034052a09430036822d404ae05c501e1803a40322082b02b58093c1b7602670135806ec0a8205390630805cc16660b9502ec80b2e03f202388036c1e0c108a08a9000680a5413fe09ed04568229402ce08b30457819140eaa027904538222c0fc2006d05d4815ac0262053d029a82874166604e705cc80ccc03a709c105cb4051e002608ad04528000414ca099b052b8298c11660a81053f8222c0f0607e103aa81edc0e420b15014180484150608450013806d411520167045781914050e02790453821d414ba0147045a8095c02fa037b01628356405960395042e82804101e00ab04fc8268c019a0943012e8066c07f6019105548144c03a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f814e8007a0137074503a580214011e00c68049c026c072e0093040340c2e0f8608f501cc80c2c16de08808185c1f0c09b20399044c81e640e6207f701568214416be09f905f080b1e10d2008902e540ab611320799039881fdc010a008f04348206c04b7052b05cd402760122009902e58214200270001000980074012a0a77053881d8c0e9e009903a340256003a0761047982204008b0a6f004c8206a003b0a75053981d820027029d00008004c0e7207a103ff822840f8e08ef047a823e411860765012f82f9c08ae0b2105088234414ce0a63052f833a414020a030502809841076001d042a80e3417260db5026d8134c11ce08dd0664805d402ce081f004c8221416e60643012d823f403c6) (ReplayFast.packedGroup 1 0xcd60a3e0ac30322812b40e82075703af80e6409b202c501908026c0af20a8301478336402ce075a8190c2dbc0e9d))))
def a14 : List (Nat × Nat) := [(0,0x1c00cc05002700f807002400e0030010), (6,0x1f00f006002d00e0039), (9,0x3e01c00cc064828013807c0380120030010), (14,0x6082c40e0010), (15,0xfc07c832414007c0380120030010), (16,0x3e01e20c906002d01600a004401c0072010), (19,0xf806483001680b0050024812208d04401c0072010), (34,0x3c016209103c81c0082039), (54,0xbc05c02dc16a0a7052025c128034), (67,0x7803041780b0050026412e08803c81c0072035), (70,0x7883241840b805b82c01520a20490228110028), (73,0xf905c82d0082039), (74,0x1f00f005881c0072010), (77,0x1e20c905c02d01600900440104072010), (78,0xf9078032416008803c81c0082039), (79,0x61028812e092048823c11a08a), (93,0x7f03d81800b805b82d415c0a604f025807c036), (99,0x1e20c905c02c014409004400d8050010), (113,0xf807803241680a004e025411408804201c0072018), (114,0x2e016a0b00548298110028), (116,0x3c41920b80548234110028), (136,0x3e01e20c9060828012808803c00e4030010), (163,0x78832416808d04401e4082039), (218,0x3c01820b505302200e0028), (228,0x3f41f00c906082d01600a004e025412208d04401c0072018), (233,0x1fa0f407403941880a4), (264,0x2e01600a9053022010a028), (287,0xfe07003041780b8058028010007f03b01840bc05c02c013c09a02f), (301,0x7c83241840b805b82c01520a20490228110028), (303,0x33c1920c205802881400920488228110010), (307,0x3081700b00548298144092045022010c028), (316,0x7c02e01600a605202200f0028), (321,0x5f81fc0a804001e40bc057027810405e028), (323,0x4001fe0f207883b01c80d006102c0144070), (342,0x1f20f006482e01600880380104072035), (355,0x1f20f006482d816a0b004401c0082039), (357,0x17e07f03dc10007f03701780ae03e), (358,0x3c41920c005a828012808802000e4030010), (360,0x7f83f41e20ec06803081780b5058028813c09c04902280f8070), (389,0x1f20f006482c014008803e01c0072018), (400,0x7e83e41700b00500240080010), (410,0x3f41f20f107003301920b0050027011007c03800e4030010), (449,0x3c41a00c90618220090028)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x395020580b9c141602ef046c820dc080a0305821680fb411c608f5044c81e640e6207f7057c83724086e0475018240bfe13da0381043480af4058602b70479823ac0ec202d904408096405b602d5045f823d40f32073102878147405fe027f02408066c06d2030705028098c14fe03c304668288c023a04e301ca8102c11c60489822f837240986049b047b8079c158e05b28240c22040ec200c905c28268401560837047b811ce04c20dcf020fc29440509030784f6823ac11020259045f80da4140a0263013082334106e03c301838101611ee017d054d40c1e11ea0799039882be4060d03c3845f822641af208d881b4c23ac16ea0b61020080da411c503078475823d4113207f705028098c171208cd008e8102c11c60dc9023a811e4060b046102438182a04ff027f0180c107c16e9001383e180af405860761016c8220410a209af0479823ac04b202db044c81e640e6207f7014e8268c0192019b000980c1c06020305017c827e412860a1102328097205f308eb016c8220404b202db022b82334023a040b04718101c16c2027f02154004e0f860761016c8220410a209af0479823ac04b202db04d18032401a20973015e80b0c05aa08f5044c81e640f2e089703fa81cbc0e6207f7014e80e84002602f9052e8298c14fe0a23024081f0c0ec202d9044082144135e08eb012c80b6c134600c9006a80344033602bd016180adc053a03c3022b80e34119a027f00908102c072a08e3046c8101c16c2045f01b28130a0787085104b981e5c112e07f5039780a7419ee0d31001f8252400ca01d100e6811cc09c608d8817cc1f0c0ec202d9044082144135e08f304758096405b609a300648034403360973015e80b0c05aa08f5044c81e640f2e089703fa81cbc0e6207f7014e80be413f209430508834c419ee0465012e810b408520a6105228105c024208cd01ca8102c11b208e3066e810141aa102f983e181d8405b203a1044082144135e08f304758096405b609a300648066c058602b7016a823d4113207f7014e80f0c19ee04570466804740816039504718236417e6040701f6810ac06da02f901b28130c08ea0479023081824090f0ac1055140f0e1102085104d7823cc11d6025904d18032401aa021900688066c12e608f503b081f0c0f320797044b81fd40e5e0731014e834c4007e004104a480bec00ca006b00e88073411b203c3047b8355411c60b61013180984119a0837008e8121602fa02bb00ff8062a078703c9057c8371414a60cdc8009c1f0c0ec202d901d08220410a209af0479823ac04b202db04d18032401aa00d100cd825cc057a02c3015b80b5411ea089903cc81e5c112e07f5039781cc40fee029d03268004c14ba0a63053f8180c0c0e0a2301e18120613f20943012e834c419ee046481e1c23ac0ec2029d023980f0c08ae0167007f8233411b2049b02058117c11c504738428825cc11d6076103cb8225c0fea072f014e833dc1a62003f04a480194039a08d9024b8126c084a045f01428238c04c6036984668080e023a040a8009c23d40f860761016a81e640e6208f3047580b6411020259032682be40742085104d780b6c134600c9006a8034403360973015e80b0c056e06810352822640f2e089703fa81cbc0fee029d036a8004c06d209f904a1828441a620465012e810b408520a6105268105c024208cd01ca8102c11b208e301018160c09460069024e8371408e3045f05114080e15f20dc101748138c03120a2301018371400d1046580a480864033608f3047580fbc07ea08d900b380574039a039500c7804fc041a045b008e8053c0856046384668117607fa08e281b4c1f0c0ec202d9044082144135e08eb012c80b6c134600c900cd80b0c056e08f5014e80da4078600ff022b8059c02da08cd046c8370408160436822bc1144089f04010215410de11c60bf302038106608f20dc88205c056c07d7017500c540f0e11d603c302158101c080203e984718233402b603e580ba80646023a019081e1c23ac0242045100c480634119a015b00c08238c0733040701cbc169c0981036983e181d8405aa0799039882be405b208810428826bc11d60259016d8268c019200d500688066c0586089903cb8225c0fea072f03fb80a7414a60a67056282b040bfe060501c680484072a0369046c40e5602ce039380ae8062206d302bd016180b54053a049b024b80da406d9038d814280e1e140a042a81b6c09fc08320ba681b4c251412e602f9017d82a8c008604630665825241446033d86e2801aa002708f503cc81cc415f200d5010c8034410a20973034b823cc0ec2089903cb8225c0fea072f03fb80a740de20675033f81abc19ee0d31001f801041286095704a58252413f206a70032801ac05f601d100e68072c038a0077046c81a6400260dc102718288c12c60dc5019e825f4148e0061063a820dc13b6002d056e4004e11b206c1037181a1c11e60cf7036b81e640e620af9037781a2c0cf206cb033e81bdc0d3a06eb033781b7c14a60ac50302837140a6206cf024d8125c14460aad020582abc08be0465054782a4c084a06dd035682dd40dce06c7047181af40da606b1035d8099404c6026106aa819c40d6e068f037980052000300010009822bc0fc2088b039081e0c0f6e0755045982294115a0ac3058a829dc012208b1032280e64011e00850422815e41506060900b68336409aa02c5814780b12011f0b6f043a402160f060721044581f84010a008f042e8203c0a420b9a8048c29dc012208450045821d40133064905b94022e108a038d0541829dc1116078303f081c84162a08a500458026410ba080f051d82e6c1bc2051704fc8250c1422028905e180974012f03fb045440246012e0091043a80d4e15020335832480f9200270001014e8004c003e0335000e8022414ee0a71028f819140e82074f03a380e6409b200990047817440af2074a8044c00740fee073103cc822640f860761044080e6409b20a6f040d8023c0112085105af821a417c209f8819ac0cd40615) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x761016c8220410a209af0479823ac04b202db045f822640f32073103fb80a740d6602c3015e8004c10360381043480bbc13f209430508828f404ba03ef046c80574039a0489023280324170a098704d080b94106e0395024bc116c023a048d85d082332091308f30475805741102025903b0833dc084a02090142808840432039500648047413420307846680bfe04d208368177c206c07020869015e80b0c056e08f3047581d8405b20881012c80b6c05aa08bf047a81e640e6202ff022b82334023a048100cd80be4072a040b01838282c05de08d90471829fc144604e302444120610360881006482e1413420437841b8098405ce0c068183c23ac08ae08cd008e80b6411020259016d80b5405f2) (ReplayFast.packedGroup 0 0x3ac0a8c10d208e3003a80bbe02b6020a8009c1f0c0002))))
def a15 : List (Nat × Nat) := [(0,0xe0066028013807c0380120030010), (9,0x3e01e00e006603241720b405802700f807002400e0030010), (58,0x5e01f00f005b026412e08704001e40e006803080e0066027), (66,0x1f20f106402e01600880240104072035), (68,0x3f41f20f006482c414008803800e4030010), (69,0x3f41e20cc06402641220790240104072034), (71,0x7e83e41900b80580280090040), (72,0x1fa0f1066032014009904881e4090039), (75,0x7203501980c8062830809a048), (76,0x7e83c41820b50580280132040), (200,0x16007002000c205e02e016009e04d), (257,0x16007002000f206102b813c09a020), (319,0xe9068832414c0a104b0244110087), (354,0x6c03541700b50500264110018), (375,0x17807c02000f207603401840ae038), (380,0xb003c01d00e006c032414c0a104c824411008703c81c009a048), (383,0x1e00cf048823c0e002e), (384,0x7483441920a604b0238110087), (386,0x1fe0f007403981b00d5064831817809e04e025811008703e01c00ac048), (387,0x1e009104781c009c02e), (410,0x7e83c41820bc05c02c0140040), (414,0x13407f83e81780bb05b82d015403c01c00d4048014), (425,0x3f41e20c105c02c0140040), (436,0x5801e00e00648298132096047022010e08003c81c009a020), (438,0x1a20c906282dc14c0a104c8244110087), (451,0x7403601a00c9047822010e048), (454,0x3a01b00d006482c012208c044021c090010), (457,0x16007002000f206102e01540a0020), (458,0x16007002000f206102a814009a020), (459,0x7f83781b00d706302dc12c056), (460,0xff06f03601ae0c905b825810e056), (481,0x3c01b00d406803301920c604402100e0048), (498,0x16007002000c205c02c015c09e04d), (500,0x5801e00e006b033810007903801840b804d), (501,0x16007002000c205802b814009e020), (514,0xfe0780300100079038018409e04101e00e006e02f), (517,0x16007002000f206102b814009e020), (524,0xff07a83601ae0d5063031412c056), (527,0x3401600ab0488238110010), (539,0x7803a0152091044021c0e004101f80dc05c028), (551,0x7403601a00cf064822010e048), (555,0x74036019e0c9048822010e048), (558,0x1e00cf064831c0e0056), (561,0x1e00c906381c00ac04e), (562,0x2820f807803a01c00d8064831412208804282000e004d02400e006a020), (568,0x6b83541a60ba04f027012408a), (569,0x1fe0d005802bc14c091044021c05c010), (576,0x2800f0074030012208804382000e003c01c00dc050020), (578,0xb003f81c00c004001fc0f2075030814009e04101e00e005e020), (579,0x3f41e40ed07303901840a2), (580,0x1f00f007483801920c506002c011808803a01c00aa04d01e00e0040010), (582,0xf006802bc12208c04401c009c010), (587,0x3c01920af0488230110070030814409a010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73103fb80b2409ba028f046c8057401b600d901048315c03860c5b01028318c12060c6904808306418520c1f06138308c186a0c330612830fc17c60c210510823fc18360c2f027dc257c18dd042784f682a0c11e608eb03e180b6411020259016d822fc113207f7027080afc09b604cf02698109c0842034f04718236419f2057300b3823341546018f0131805ec02ee044702a6823da09e30a83016c82204113207f7015080ac410d2034f0053802b40ae6083705a980f2e14920aa28186c268c134203030186401e611e60cf70541823ac0f860761016c8220404b202db045f822640f320797044b81fd40e5e073103fb80a74103609a3003c827e412860a1101448290404ba03ef046c805741b2a020902448084c03df098f0698401e60f860761016c82204103609a30479833dc11d60259016d81e5c112e07f5039780a7409de00c905c28265c131e099504d7813ec09e2019300ce808841a62003f00208252c09ba04db02678082c11c6007906aa807bc10d208f701e580bec06e904dd84f6822fc0f8602c901478236402ce04dd007a413c611e608eb03e181d8405b20881012c80b6c117e029d027080afc09a60427046c80e54023a08cd013180da4050a0ab3027882cf209f70a83016c8220405420a01050380ac410d200a70056820dc16a60b23052682ab4069e04f182bf814c209df08f3067b823ac0f860761016c8220404b202db045f80a7403360219007981384057e04db02698109c041208d900e681614072a0b3d008e80a1409d7026304664138613da08eb045f81f0c0592028f046c80e5409bb045b008e80f0c084b0401046640a0611e60cf7047581f0c0ec202d904408096405b6089903cc81e5c112e07f5039781cc40fee029d015b80b0c052e037d01c4821a4103609a30140827e412860a1105208097407de03f302128106c11b20531014282abc09ba00c905c28263c014e0d31041b8064c04d20395026fc0474119904dd8479823ac02ba019b010c80e5401e2020b008e8238c03ca08cd0260813bc11ed028183e181d8405b2088101c48206c1346037d043480adc11e60cf704758096405b6029d026a80324170a098f0053802ac106e08f7013080a04032602210020803c400660b61047140a0604c202d9044080e24103609a301be821a4058602b70479833dc11ea0a8304758096405b602d503cc81cc40946036900208282c156602130298803c4158a0aa5052182a9c11c60dc102188372405020a8b026cc2c6c14d104d584a28206c0ec207c303cb8225c0fea072f014e8066c01a20d2f0251c00cc00520369003ac0984106d00138479823ac0f86000103b080b6411020259016d822fc11ea089903cc81cc40fee029d0428826bc00260009003a811f40336021900a48128c13f209430508828f4024202bf026d8133c09a6025d04718236407ea016700e681346027e018f00a780832094708510479823ac0f8602d904408096405b604a3026d8133c09a608e3046c80734072a020d008e807b4119a0869013181336080202ed817682e9a08fb0881006482e1413460b8e803ac00240f860761016c8220410a209af016d823cc11d6089903cc81cc40fee029d067b801d413f209430508828f4051a025d01f782364039a04888146c220410a209af0479809640516028d046c80574039a020906c18086417a100758479833dc001207c303b080b641102085104d7823ac04b202db014e8077400ea02b9026d8134c084208d900e680e540412011d010c823340192026304d08101616ea03038173820da03bb08f3067b81d8405b20881012c80b6c033602210064803cc134609a1041b8098405ce030d013f82cea00eb09ed0479833dc001207c303b080b641102085104d780b6c11d6029d00ee80c0c0592007506d940c0e11e60881012c80a84140e00f3043480c3404320a4d006482e14134200ad05a9820da00eb051d0287823cc19ee07c303b080b64110209af04758096405b602d5047a822640f32073103fb80a7405920075050180b9c141602ed041b821a4134200c9010c803c411c60303047b81934080a0b0104668074408a20d2b01428122c08ef0a6705318182206070dc90181810a608be0417853f8288a080b0881012c8101206070dc9023e811dc08c2048706e04077613da08f3067b81f0c05b208810428826bc11d60259016d8268c060600c9010c803cc0592007506d9403ce11e602a10151821a411c600f180f680bba00eb08eb03e180b6411020259016d80b2404fe036905028098c04c20b890466820dc08f6011d02058238c1b9204c30034c23dc03ce02ba8004c1f0c0ec202d9044082144135e08f304758096405b608f5044c81e640f2e089703fa81cbc0e6207f7014e8206c1346097300648066c01a20219006a8052400ea04bf04fc8250c14220d3100d380694024204db02678134c11c608d900b380734072a018f0032801a4041a045b008e805e402e2000900ee8053c050a08cd009f809a401e600f1041b831d413520dc68090c066c11e608eb03e181194085a0429020b80484119a039502058236411c6028b0164812c41a8904bf803a81f0c0ec202d9044082144135e08f304758096405b6081b04d1803240292021900688066c12e60797044b81fd40e5e029d04a28128c09b604cf02698238c11b2016700e680e54041a0ce5008e807b4008608cd04348098c080202fb05d34128e13da08f3047581f0c05b20881012c80b6c05aa08f5017c8115c140e0a0b046680b24085a011d06d98123c08f6048b02058238c1b9204c70326806041a960b98803ac1f0c0ec202d9044082144135e08f304758096405b6081b04d18032401aa021900688066c12e6089903cc81e5c112e07f5039781cc40fee029d067b800fc00820d3104a48250c00ca006b04fc8073411b204d3003a80b24094604bd817d812e6006608688251c134c11e608eb016c8220404b202db013f80da4140a026302188233408f603ed008e814c408160aaf01c0c130c11c50075847980a8400e9) (ReplayFast.packedGroup 2 0xd9501048122404420219010f826c4135e09ad00c782e14027e013904b7826e4063100d9803c814740a1e0a3b0479833dc150608eb03e181d8405b20881012c80b6c05aa029d027782e14061a00c904cb82654136209af04d6813c4084e019d011080364057e04db01a78070e0b0a0208806cc27b411e608bf03e1822640f320797044b81fd40e5e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8f3047581f0c00020761016c8220404b202db045f822640f320797039781cc40fee029d067b80a0400f20a3b006c827e412860a1101448097407de03f5046c8059c02ba) (ReplayFast.packedGroup 0 0x213c117c16b5028185058029c01560837047b80bd406090079847a8004c1506))))
def a16 : List (Nat × Nat) := [(4,0xf807803801920b805a02c01500a104e01f00e004d02400e0030010), (9,0x1f00f007003301920b405802700f807002400e0030010), (52,0xfe07b83c018008003c81c00c204f02080f007002f), (58,0x1e0091047821c0e002e), (60,0x1f00f007483801980c905802700f807002400e0030010), (108,0x1fa0f807803a41c00cc06482e016a0b0050827010e07002400e0030010), (120,0x17807c02000f2068030815c070037), (121,0x5e01f00f004c825c10e08003801a00c2038), (144,0xa083f41f00f007403801b00c905c024411008504001c009a04801c00d4040018), (225,0x2f00fd07c03d416a08003c81a00b0038), (238,0x16107c03c01d20c905c02c01520a104c822010e07003080f0070010), (247,0x9402a0110068024010807a03801800a40440180090040014004), (320,0x3c01d00d806a83241780a704f027012c08804381f00e0056024010407e037), (326,0x7c03c01800b404c825410a0700340184070020), (374,0x31816e0a904c8238110087), (385,0x1e00a9053821c0e002e), (390,0x1e00b805802a414808804381c0082031), (448,0x7b03c01b00d206302580e0056), (485,0x3c81cc0e406102bc1560a2), (514,0xf006302a412c08e044021c0e002e), (523,0x3f41b40bd04f027012408a), (530,0x1e00c9063821c0e004e), (531,0x1fa0fb06b83541a609e04e024811407b), (532,0xfd06b83541a60bd04f027012408a), (571,0x2000fd07a037011a07c), (574,0xa003c01d00c005c02c011008003800f0070020), (593,0x160078038019209904b024411008704001e40e004d01b80a404e020), (604,0x1e00b605381c0052027), (606,0x1e00a704381c0052027), (607,0xf807803801920b805a02a014209c04381f00e004d02400e0030010), (614,0x67832416e0a904c8238110087), (616,0x1780b005501f00e006a02000f207403081700b005702a8110070020), (618,0x5041e00e006482a012c08704001e40e006802681200700370180080030010), (620,0x3b01b40bc05802bc14809e04e024811808a), (622,0x2980f006c03301920b805a825812208804381c00d8061024011003000c), (623,0x1e00ce03801840a204d), (624,0x2c00f007003601980c905c02d412c091044021c1000790380120040018), (629,0x1e0091047821c0e004e), (637,0xba85a905102780b6022)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a3039d82004104208e905b2825cc1996094900328160c0c16016d023a80634030204c6809fc04741052071303b981f34100a083d0608825cc02fa0ccb00c68252402da0bef0032403de13da0433069681acc01ee087b06bc80e5408020139808e821e201ef09f30219834b413ea09f10442835b4158600f7043c8098c0802028505ba8298c14a2035f01ad833740ab60449022382a4402470af70511403de13e604330696827d413e2088506b681bbc0d0206f7033c81a940d96067d029381b5c0a4a068b035d819bc0daa0675035781b7c1806011d01ca8102c0d8206c5043e8101c0d5a043101f881a9c01ee0a63053f80a1414460a0301328098c04c204e3022f81a1c0ce206b703478209c0d9e06bf024d83724098604c702c181bd4110e01e701b080d7406ce01810370806e40dca06a1034981a640da206db0335403de0866011d0205821f4080e0431035681b14072a06c1060181bbc110a0ac304fa81a040dee06a50365819f40a4e06d7029281a2c0d76066f036a81bc40d5e06df06b1833740dea088702ad805f40dba06d100c6805b40d9e060b02c1811e40dc206bf02618079c06c2036501ae80d9c0dca06a1034382dd40d26069901328098c04c20671035b81a3c0cbd00af84f6810cc1a5a052505c2800ac0192099b04d7821540146084b06bc80e540802011d04244028e13e209f304fa810cc1a5a0ac306b68358c19ba085702ad802c401720823003cc098400a302f10591400ae134609a104028004e04c202f101e380046083e032e8003c0a74000207f7039881cbc0f2e0799044c81f0c0ec208f5045f823ac11e602d9016a80b6c11020259000982a0c00f2000700d2827e412860a1101448290404ba03ef01fa8236402ce015d06ca80044099e0423047180a140056019b00ce80684170a047d009c804fc132e099504d8826bc135a0123007a80c64023a00af0183400ae11e608eb046c80574117e0167044080964072a018f008e805e402e201770466809b404d202bf0440820dc134208f704668236411e608bf03cb8225c0fea072f05c2811f4171e00a304cb82604132a09b104d78323406320b0b009c800ac043e014500a580144041a00f702a982744034f09d700e040046150607c3047981fdc0e620799044c827e405120943014e81d8414220a41012e80fbc11b20d95047580574117e016701fa80fcc1102025903cb8225c0fea02c901008066c033a01a1011082e1408fa0139009f80824041a0b8f04cb82654136209af00088273c13ca01a7007a82d24192a045b008e815cc138a042b046680b9e07fe0aa28100c23cc11d607f7039881e64113209f904a181d8414220a41012e80fbc11b2015d00b380fd415060881012c80e54031e045b008e810ac050a08cd021f8110407fa02690471835ec106e0177047b82be4040202bf810c80524052f020d00a7c053c027d0201847b82204170a047d0059826bc0c5a01ed81b580d52034b0007003c8004c11e608eb03e1800040ec202d904408096405b608bf047a822640f2e089703fa81cbc053a094501008064c0336019d00cf80884170a047d05c782624132e098f04ca826c4135e09ad00f6802dc057e04d3046c8059c008608cd008e800e4171a00f5051d8036c061e0b0b0173802a6015e08368021c27b408a20263020080a14085e03b5059e400e6117e016704a281e5c112e07f5039780474171a00f5006d8332c19020b0b06988010c015200af00d2821a405f6003880f6c2a0c11e602d9044080964054202a30158821a411c601ed0053802b402b6020d041b82d4c0b0a0281852680d3a016f08bf022b82334023a0b8d04a281f0c0f2e089703fa81cbc059204dd01478236402ce0b13006d8281414160b0b005a802bc12da00b70140823da040309ed047a82a0c11d607c3000081d8405b20881012c80b6c117e0899014e8020409b604cf02698238c11b2016701ca8063c08b6011d00bb805ec119a08f7013181004050a042f02258299c076a00eb86e080286151a04e68040c23ac0f8602d904408096405b608bf02708281c05f10007803c8004c11e608eb03e1800040ec202d904408096405b602d5045f823d411320799039881fdc053a06b30378819fc056e02c3014b80df40712067d033c81a6c10d2068b040d8268c000e09f904a1828441482025d01f780fd40d8608d903538059c0102019b00ce82e14019200a704cb82654106e0497007a4020611d601670366823cc02ba088104d181b2c0db20259037b81a040d4a076103cc81cc40d3a06eb033781b540cea06af036f80e54031e045b008e81aec08560285035a823340876043f02018110404da03fd013481ac40da606ab036e819c40d8e08e30347820dc1b7201ed00bb804941b260029005381bcc11ee069f06c68362c15f2069502c281bbc0dc606568003c1f0c00020761016c822040712081b04d180df410d202c3015b823d4150608f30475809640f2e0799039881cbc18a60c59016d80b54117e0c4f044c8225c0fea07f7014e8251408ae08cd008e80204170a00c90053802ac015a00a900508265c131e099504d8820dc11ee0c610130831b418320c1f0611830cc17c608ff0615808040326019d00cf82e3416160b37000380a0414160033017a810b4008201a700d2803ac01c208d9007dc059c01e900eb808e82a0c0b0203ed01f88310c01ea00fb00b6803ac1b820ac1062640a06106e0b7505b082c8c11c6055505a84080611d6045704668047405b20881012c80b6c05aa02f901ca8102c050208d88040c23ac053a076103e180b0c08ae08cd008e80b6411020389040d8268c06fa0869014b80adc11ea0a8304798096405b602d503cc81cc403360249006b8135405f2039502518102c141608d90471810b40b020281024482be4060a0dc902d1811d408be04c103078370414460181030d8294c12c6018b01d180804067200808244c23ac11e60881012c80474081608e301ca8236411ea07990398823dc0c9a017d00f280634047a016d024d8109c0c1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xccb00c0c0ba412920b5880a2c2514053a043100a2805e4100a09a3009f8208a02f3026100b8c0bc416e90145808e8102c028a084d042b805f40576018d00f3805b4098604790305405161342011d02058051402fa02bb00c68062c03ce016b00b6807fc0c160bff065e811e409860817044981ca416ca02b500a5c252419950145808e8102c1146) (ReplayFast.packedGroup 1 0x69605f6017905ba8208c04ca0c0e80a2c047408160945014e80514080e041b04268205c1126072903f781e4419fe09a305b2825cc031a))))
def a17 : List (Nat × Nat) := [(3,0xf807803801980c905802700f807002400e0030010), (8,0x1a00be05802bc14c091047022005c010), (9,0x1a00b705802bc12208804380fc05c010), (21,0x34016e0b0054024411008702080fc062010), (28,0x14c09403c01980a8044021c0f207003601840aa04f024010407e03a01c00c005202400e006002000c), (33,0x1d00d406783301920c205c02d4160094048822010e0550268120068010), (40,0x3b817c0b7057823810e02e), (60,0x3b817c0b7057824410e02e), (64,0x16007803a01c00d806603241700b5050824411008703c81c0090018), (80,0x3801ba0d4066032c13805c), (81,0x7e83c41d20d806a83241780b705a0278138091044021c0f8070024010407e034), (84,0x1e00ae038010407e01f), (87,0xb005001e20e907003601980c906002dc1680b004f027012208804382000f8079038018409a04802080e0040010), (91,0x5382980f007403601980c905c02d412c091044021c0e006c030812008203f01d007003000c), (117,0x7f83f41e80ec07003501980cb05e02700f805c), (123,0xfc06e03681980b003c41d20e006c03301920c005c82dc16009e04e0258128091044021c10007c03c81c00c204d0240100040010), (125,0x14c06601b00c2055028013408800c), (145,0x1f40da05f02f01640aa04f027012408a), (156,0x19c0c0030814409a040), (159,0x58026812807f03f41f40ec07003541780b405702a011008003e01e40d0061027813409003c01c00d406002e0100060020006), (162,0xb004d02500fe07e83e81d80e907003601aa0d006483001780b705a02a012c094048821c10007c03c81a00c204f026812008203c01c0080030010), (165,0x220090042011006002a0120080028012006), (167,0x2a80d403b81d00be05c02c015c0aa044), (184,0x31816e0af04b0238110087), (188,0x31816e0af04b0244110087), (192,0x9a03f41b00d506202d012806102e813407803801a8090012005), (210,0x4b818c0b705a025812208804381fc09e03e01a00c0054027), (211,0xb703b80fc070037819809c04b), (246,0xf705e02e016e0b5052025c128034), (320,0x3d01780b805a82ac128034), (331,0x2f015407c035010007903a017c0b805802b8154088038), (351,0x14107c035010007903a017c0b805802b8154088038), (371,0x7903a81c80cf064831c1840a2)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c7016d81a0405aa02cf029280e840d2e06f7015e819e40d4a0d2d036580adc0cfa0527036b81a2c0d76069d0375819bc0de20675033f81abc0dbe0389037a833c41aaa06c50688801840ede0a17050c81e2c0d2606bf02618131c06c205ad01b28168406ce0183035081b940416020f0343835840d3206d100ae8160c0a6e06c1037182b540dba056900b6817dc0d9a06ef01f98294404f606730198810ee0d1e0c0a81f9c1aec0cde0675014282e8404da043d0347819c40d62065a8030c0a74086603c7021880fbc1a5a0d11056180354043200d1016a8149c0a4a09f90519828d4146e0a3904a381c3c0eda07dd056d829a416ca097304ad809ec1a62004104a48019400d601cd00e58071400ee020105118258c00c203f3021cc00b415ba09db0217c25ec18e903a3839b81e7c0ffa089f06748207c128609a3012ec25cc1a61004b814e81ddc0fa60843038a81dd40fa2080704fc8268c12860a1101f7834c412ee025c8002c000405b6011d020580e54043200d1014e8001c086603c7016a834b40746041b00258297414c60a7f01428110c000a027502178288c08060df70688409d61586063d00c0c15140ad10005813a833b4000a0a230201820ca0097041b04d78047401aa00d1000080b6c05aa05270292810cc053a038900258251c0e1e076d03ee82b6c100609a305b2825cc02fa0d3100c0806320097041b0217826bc1586011d02058046c053a043301e3834b40a0e052504fc835b400960a1105de83374134609a101428156c102e082104028110c0812017d013580634021e01150174806c401da053306e6410be023a0a1903d28320c085b017d00c64012e08360ac3008e8102c072a00d1014e810cc078e0d2d02938141c0a4a09f906b68250c14220bbd012e83374050a097702ad8110c07fe040902018288c009608210215c05f4031a02e906e682714084705330179c03b40871004b808e8035401a20b6500208012c12a2013f017980ef6077a032c8201c138c0227045f024e4012e01a2004104b88046c000a027500258043c0226017d04aa826d40f460d3081ffc205c1126072903f781e441a6103a3816d8047408160395014e810cc078e02d506968149c086203ef06888080407fe0a7f051181dbc14320dc901d140ffe0a4e02db008e80e540816029d021980f1c1a5a043101f78344404020ac3016a8149407120cf101d1805f414660a35051b8251c0e1e076d03b781f7415b6018d05348288c13460b6504b9834c402d6016d013d82524056a03f383e780fb6077a032e81e3c283c141a028481d1c04740816039504fc8344419e20a1900be8130c031a05ad00b68083c0b06049a81c4c2b0c0c7a0d63057d8337201ef029d0219834b40a4a0b85007b805240192099b04d781c5c10aa077703e98212419a609f901aec215c142200b101adc2e841045014984d1826840f96077103888204c100a09f9008bc2844174100f785c2814940742029d0219834b40a4e011d0205803dc0192099b04c7826bc0e2e085503bb81f4c1086071503ba81f44100e084d0669827e410ae0943050880fbc02fa00b1069880a1408620d2b00c68208c022e021301358102405d2010f02c180516045e020e807bc047408660d2d02928268c134207cb040f81dc40e220817040282b0c1ada09f901e38250c14220bbd01f78097414ba0d63066e820840ab6017d01968063406b60c83057b811c2015f0001016d80b54059e0007029280e840d2e029d021980b0c1a5a02bd015b8149c0a2a069d0375819fc13da00f7005780344043200d3006a80524028a035d01b5c0dac1092084b0200835e206d709ed04a280a7406be04070200823241026072503c48223c0fce08c700ad8268c16ca016700e68339206bf029d0696835e40862089103c681c9c0fd6081501fc8268c16ca00e1066540d7613da0945014e834b4023a03950205822440f1a072703f582054109608d504d182d94080e0ccb02188252c07f1014584a280b6c05aa02cf029280e84053a04330161834b4056e052700a281cdc0f3e07fd044f82154103e09af04d182d9412e60ccb00208252405f600650035801dc06730339046880d5604c6034f820082dd20673011d02058239c080e0179041d80a24090a08fc8144c101c13e209f304fa8145408660dc902d38118409820d61058c8370c02f70abf02b440516128a09f104f980b6c05aa02cf029280e84053a04330161834b4057a02b7029381454028a017b04cd8298c14fe0285051180704140a026304248204c0e4a0789044781f9c11a609a305b2825cc1aaa0ccb014482524040202f580e68019202f709f3021980b0c1a5a09f504f880b541ada0ac3016781494074202b702938358c19ba055b00c4805ec1092026302248111c050a0b7505488294406be035b009140626080e04010469835541191017b816d80b54059e052501d0810cc05860d2d015e80adc0a4e043100bc805ec105e080501318268c12e60b75017d8010202f709f304fa827c41ada0ac3066e8156c0a4e0525021982684031200ff00bd80a2405ea030f8271808040922060a80bdc056c1aaa018f0469805ec060b026302234062613e609f504f8835b4158605270292810cc072a018900ad80a24040202f585118258c05ea028505ba8294406be035b01d140bd613da09f50293814540a4a027b05018098c10260973002080b8c00520a690525829f414f20d61016cc168406e50289840b8232412e60041013180bec16e9018980c480824041b016d05f74051613e209f3014e810cc1a5a0527028a81494023a039502058051413360a63053f80a1414460a050130807040402083300ff82132040304e3022f8126c0986058302d68083a03ff09a102058205c1126072903f781e4419fe08e905b2825cc1a62018b015d825241b5101c18561827c413e609f5031e80f24034b041102b440516023a040b04f980a7408660d2d04fa827c41ada0ac30293814941ac6014504c48263c130209af04038028c109a085700208101c0349) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d5016781494074202c3069680af4056e0527036a81acc01ee00d1010c8012c135e03a300028052400c2041b021e8110412860a1106fb825dc088603fd01ff83554114607a3039d820041a6208208221c204c0e4a0789044781f9c1a61044181b0833c407fa0d550688410f61a5a038901b28297414c60df701b04018615860219012480a74086603c7016a80b3c0a4a03a10161834b4056e0527021880fbc00c20a4f0531829fc050a036105d080d9419e20d55068880fcc1446076f050c834a4098604c702d6816840306043d0222808f41ac205f1021fc27140a6503f3827480d9e08be04c681b2c2b0c1a65036183f481e2c13f10061816180a740866043101f881a9c07de06ad035a82b0c0432) (ReplayFast.packedGroup 1 0x88b097304d78250c087b0d310030c034401910005805780a74000e043301e38000405b6))))
def a18 : List (Nat × Nat) := [(2,0xb003e01d20e006a83301920b905a02c013809904882000f8079038018409a04802080e0030010), (37,0x12806a83241840b4054025012208a04301a009004101c00d0030010), (48,0x94830010004101e00e0060020), (87,0x5801f00e907003301920b905a02c0138099048821c10007c03c81c00c204d02400e0030010), (123,0x5802800f807883a41c00d806a83241800b905a02c013c09c04c825012208604001f00f2070030813409004101c0080030010), (137,0x6e036c1b00d706a8310128054), (139,0x34019e0af048822010a010), (162,0x2f00f804001fc0f207403781a007e038), (164,0x1a00c205402441100860270104062010), (189,0x4001e20ee0758340160070), (192,0x8003fc1e20ec06802c015e070), (196,0xbc03f81f00c9063821c100079034018409c038), (210,0x10007f83f41ea0f107603901aa0d006102c0144070), (224,0x1fe0fd07883901aa0d006102e816009e04e021c0f8070), (255,0x16009a04a01fc0e006b03001680a804402000f2068030814009e04802080f00700350178080030010), (256,0x17807e83e01b60d806b835418c0b704b025010007903401580a8038), (262,0x1fa0fa076035417807c03a81840ba04d), (302,0x9402a0110068024010807003501800a40440180090040014004), (314,0x3fc1fa0f106802c015e070), (324,0x3fc1e20e906c035c1aa0c906102dc1600a604f027012c087038015806c033), (364,0x79835c17c0b7059029812c036), (377,0x6d03381980cb061022809e04d), (378,0x13405a01e40aa03c01c00d4048014), (386,0x7703781a00cf063024410e04e), (391,0x17807e83e81f00ec06d83601ae0d506303141780b704b025010007c03c81a00ac038), (412,0xb003f01e20e907003601aa0c9061030016e0b00530278138096048822010e08003e01e40ea070030813408203c01c00d8066020), (423,0x33c1920a604b0238110087), (426,0x33c1920a604b0244110087), (429,0xd006782d012208c04400d005c010), (430,0x3f81a00cf05a024411008502080fc068010), (431,0x4a01c80d806a03401980c906302a0108079034013409004101a8060020006), (432,0x19c0c2045021810804e), (434,0x3fc1fa0f1068033c160070), (435,0x6f036c1b00d706a831812c056), (437,0x5502500e406c03501a00cc06483081680a8044021c108079034018409c04d0240104030010), (452,0x1fe0fd07883601aa0d006482f013c09c04401f00e0048), (465,0x2500fc054022811008603e01a009004101c00d4030010), (478,0x7702ec16e0b005782a814c02e), (483,0x1a00b0048822c110010), (502,0x5d82dc1600af055029811c02e), (505,0x6d83601ae0d5067831812c056), (511,0x12806b02a011006802b01200700300120060020004), (513,0x7e836c1b00d706a8310128054), (529,0xfa07703b01d60da06703301840aa04501a809e04d), (533,0x16007e83e81dc0ec07303801b40d806a83381980c406102a814409404502000fe061028013c09a020), (534,0x16007002000fe06102e014009e020), (535,0xa081b00d603c01800bc04800c), (540,0x282133039019009a04201e00c005e029013809004400c), (541,0x4001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e6072038c1c40e006f83701b60da06c83501a60d0066032c1940c806383100ae), (542,0x6002a0110080034012008404101e00e006002901200880400180090040014004), (543,0x1f40ee07603ac1940aa), (544,0x5e01fc0f8064831c18408a0430210100079034018409c038), (545,0x12806702a011006802701200700300120060020004), (546,0x30015008804282000d0048021010407003501800a404402000c004802000a)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab005680a1405fa08fd05288117e0a8a0328822dc10cc0382044b04f9827d4078e0d2d02838149415860d6d02c0802bc19ba060b02ad8138c1446045b0055802c401720825052382c9208b709f50469821bc04c603550053802b4050a02fd052882c920897045b022880e2411a2044b04364116e015600b104308209405ee03548228c234c10de044b801980d52089308c3042f802bc044f00ab0462403e6132a098f04cb8266c13ea029d0003810cc078e0001016d80b541a5a0515028381494023a00f900c980404081602270224821b411ce00a70055802b4080e083b047e8372408c20b288224c0474132a099704cd827cc13ea0433069682b0c1ada058100578182c02da018d007a833fc081303f101b5c101c086100f9808e80a74000e0001016a807041346043301e380b6c0a4e05250020800fc12e2022700ce8088401f2086d0053800cc01e2083b047380b8e04c20b60807cc251413e609f5014e810cc1a5a0ac306b681604015e060b00b6803d401f209b304a58255419960779005581e8a044f011d00e08102c044e08e704368101c014e003305ba808ee04c2083a8113c0474038209f304fa810cc1a5a0ac306b681604015e0cdd03058156c02da04e300c6805f410de00a70056800cc15ae083c80e0c1494103e08090057800b6015608208002c0a74000e0433000080b0c1a5a02bd016780adc0a4e0515029280e84000a08ef03f981cac0f2607f1044a81cb40f2a075f043f823b41032084f056180b5405b609a304b9826bc1ada00c900688092401a600d505b2834c40082094304a4827e405c60065003580bec039a01cb00e28074406aa08d70465802bc11e2002d02038281411c2028500f18061414c60a51068b83374106a004f82ad80caa005b08f1046b80bec134607950396822540fe208ef00bc82dd4106a027b0132806e40162002d0027825f41352097b05348327c14fe0a2304b28138c044e049b011d8117c033f0185047040016000202cf0003814940742029d021980b0c1a5a02bd015b8149c000a0745039e81cfc0e860751038481c1c0eca075703b181d3c0e8e074b00118268c12e609af016f80324144e019b00688035416ca0d3100208250c129209f9003280bec039a01d105ba82d840eb6041b020081d7405d207590097c056c02ea018e8002c0004059e0007029280e84053a04330161834b4057a02b7029380b5405b603c700028226c0f3a08c103fd81ccc0f3607f9040e8220c10a609a304b9826bc0192019b0068803541a620041001f8250c129209f9003280bec06aa08cf008e804bc11b6016706bc82d2c032f04070472404be06aa08cf044181494103a09a300648046c033608f90561810cc1a5a079d03fd835b4015e0583047d8220c11f2079d008e805f40316018d0097805b405d2049b03058106c14fe017905ba8288c1072026501318117c037202bb0472803b6029a010e8002c0a74000e043301e38000405b602d5016781494074202c3069680af4056e0527028a8001410ee0787039182234118607e503c281f8c1022084704d1825cc135e00c900688086401aa0b650698801041286094904fc80b8c00ca02fb00e6822e4015e08c506aa822ec080e0b6102188080404f602630511822dc14fe017d00e040016053a0007021980f1c000202db016a80b3c0a4a03a10161834b4057a02b70293800140326019b00cf80884032e00ed00d0c06840891023380ae808220343044700ae80824039a077703e98210c0e2a077503e88201c13f2011584d18250c03de00c88076c0a74086603c706968149c0a0e052500d081c6c0efa07d903ed821c40efe088504208202c13f20d6d0561825cc12860a1105de80fbc1a6202850218837dc133e0a5d04138337419a60ba101358156c110e087900be83554023a087d02048043c022a01b10076814cc1b9a0d6103058168408c204e30117c13f4098901a1814e810cc078e0d2d029381494170a004b04d780e8c01920ac304d182684029207cb03b882014023a09f906b6809d414220bbd01f782084050a0ba10218837dc02fa0d55013582974102e0cdd02048156c021e01150117806c401da0c930299811841ac1019780d08066c03260001016d80b54053a00070219834b40a4e05150292827b4032e0233005180daa046708410405821e412e60263020082dd402f202fb04138267c0081019781108067403360193000080b6c000e05270292810cc053a011d00cb808cc089308410215c21ec061f015d0583408ce170a002b00648265c131e099504d78210c0e2a077503e88201c10960d31001f8059c045b094b007a4065e0442019b016d80b540a4e0525014e8028c110a080b00578221c02fa0d55043e8101c02f2082704cf80a740866087d0203810c40a4a051504fa827b41082080b04b980b8c110a087103ec81df40e3609f301108065c032603c7016a834b40a4e0cc1069880104129202fb05b0809ec04c601c104cd829fc00ca0a2300e6808020383040704f9827d41ada0ac30293829a4061e0a23027e8292c098204c7056683582015f043306968145403820a7f01c44028e0a4a043305c2800ac0192099b04d78028c10a90005814e8001c086603c7000080b6c05aa02c3069680af4059e05270292802bc000a071b03be81f640fb6087103bf822141082080b04fc835b412e609430508808b410f2036505d08221c104e099f06988084c1aaa087d069580fbc10f6015d06c8408b6110a0ac303ed810cc1a5a0507008e80e540816087b043e82ef407de0d2b0201837dc14ba0d63066e8221c0ab6042a8002c02bc053a0007021980f1c000202db0161834b4059e0527029280014088e016700ae80e54031e011d00a480d7401a20219006980824041601cd042a81ddc0fa60843038a81dd40fa208070424827e406ca094305088215c1a62028505d0808cc045a097f01368013c1045035d81e382e14019209af042a81ddc0fa6084904fc80d9406b90447844881e3c0fda078d039381fac102a084b04fc8268c0889) (ReplayFast.packedGroup 2 0x90f06514070612160907065240436194209130656403f6110e01e5043b805b4023a017d00c6806740442024f007880eec10fa0827020380984148e0431014280ca407e2047504ad80f0401fa04c7011c8043409f900f984fa8000405b602d500038141c0a4a0433014e82e14038209a300648266c089200f902258116c11a2086d013180d54014e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9270495832a412420cb48086c07041232092500868241c122e091f0655832cc1252093f06584043603820925048c832841952010d04978248c12520cb480e0c07041942) (ReplayFast.packedGroup 0 0x24f86578329c1266093f0490824e4196d01c1808682434125a09110651832b41236))))
def a19 : List (Nat × Nat) := [(2,0xf807483801980c905c82d016009c04c82000f807002400e0030010), (22,0x1fc0a802080fc06e028), (39,0x10107883a41600af055029811c02e), (81,0x5001e20e906c03541920c005b82d016009e04e024411008704001f00e004802080e0040010), (87,0x3fc1fa0f107483601aa0c9058027813808804381f00e0048), (118,0x29c0ce03b81b80bc05902b814009e00e), (124,0x5001f00e907003601aa0cc064830016c0b50580270132096048821c10007c03c81c00c204802080e0030010), (126,0x1fc0f807703801ba0da06c03541a00cc06483001760b004f025812208804382000f2068030813c09004001c00dc040010), (134,0x14e0a6c08083f41e20e906e83541920c5), (138,0x5002500c0054022010a080034012008404101c00a404402000c004802000a), (151,0x16007002000f206102e015c09e020), (203,0x1f00c9063821c0f0056), (207,0x1c00d603f81800be04f), (208,0x1780a004a01f00d406103001680a8045022010c08003c81a00c204801c0080030010), (224,0x16d8a6c08083f41e20e906e83541920c5), (275,0x1fc0cc026010407e037), (278,0x14c06601b00b80500268030012005), (279,0x7f03d81c00da06c035c1a40ce04f02580bc056), (281,0x17807c02000f207403401840aa038), (285,0x1f8091047821c0f802e), (295,0x5c82e116f8a9854829f02020fd07883a41ba0d5), (369,0x6b832415e0a604c8244110087), (391,0x17807c02000f20680308154070035), (430,0x5001e20d006103001680b0048822010c08003e01c009c04101c00c0040010), (437,0x6c035c1a00c9062022010e048), (516,0xd806b83541a00c9044021c090045), (533,0x5e01f00d406002000f20680308100070035), (547,0xd406103001680a8045022010c080034015009004101c0080030010), (552,0x3f81920b604b024411008703f0138052027), (559,0x7f83c417c0b005782a811c02e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20e8052c0004053a0007021980f1c03c602db029381494014a08f904618221419d208dd04368250c1422048900ae8059c050a041b0082823f4014e019b010c80e54031e00f101058047411ce05a904688130609e604c08053c2214103e09a3044f81ff40f3e073705c280324014e098f041d834c404d20193046881406023a03948052c0004053a0007021980f1c03c602db016a8149c0a4a0a83005281dbc0fda07fb056d81f6c0fae015d04d18041410060275066881f3c15e2002900538279a014b0a83000382b0c0002029d021980f1c03c602db06968149c0a2a050700528287c0efe078f03c381e740ef6015d00b38139c020a07a50270c01fc07eb063d03064041603ca00ab02424034e04320b848052c2a0c000e0ac3000080a74086603c700f180b6c05aa0d2d02938141c0a4a09f90168835b412860a11052081224050a0a6901fa8106c12fa04e100528066c01a2021900698041409e2089b046081ccc0f3607f9040e821ac11b608fb04d18059c01560d3104c98264401ea011d0467809a404da0839027ec00a400a904f182788218c10be086f00ae8059c1aaa018f010582194030601e70260413c6150604f1030581614041e020900f28057411bd04f18078805a409ce0a890545833f4098e015d0574823a2014b0d6d054182b0c0a4e0525014e82e14014a060b02b983584149204e3805a821bc01620824805ac02ac014e083c8052c2e1402d204e705108138c1012077903ea8216c0e32086f04d1830c418a600b500528032418820c5904d8813be18760c610274c306418d904e385c2802ac014e08c5040082084114607a3039d820f41346026900648234c132e098f04ca804741a6201018080803d209c308770441821ec10b2088700f28057402ce020b01108063c03060177026ec21f4098b04c102638128e159a05b280f1c0b5408660d2d024b833a41506038900f18126e0fe6079504fc4125e14220a4102ca4078e0b020a83016d810cc1a5a052700f18106c09120d0f06788061405d2049704fc828cc0ff60adb06a98268c135e00c900cd8086401fa0440824bc28640f3a077b024c8124603ca00ab00ae8121209130a11017bc29041bed01e3856180b6c08660d2d02938141c0a4a043101f7833c4030a01e304fc828cc146a0a37055081fec15b60d5303eb829a403ca09a304d7825cc04f605b3006480344049202190020803c400520d11026081f3c0306032b02a58349a03c703ef00c2833c4158605270283828640f3a077b00f2802ac170a021900788082c1a2204c300ae816cc09360acb008683372030b07db03bf827e201f3029d0003810cc078e0001016d80b54000a037d0161834b4059e02b70293827d413e609ed007c8061405ee08ef045e823b410ce08d7056182a0c1af202d10203823c411c200ab00f180564090b0b85023cc0864041502f7814e8001c000202c301678001406fa02d5016d810cc078e02b7007c8061413da09f304fa834b405ee08c1047c821ac11b60ac30541835e402ce02d102038100411f608e50467802ac02fa0157023ac2e1408c3019b00c740bde000202b7016180b3c000a037d007c827b405b6029d0003810cc1a5a0527017b8230c11ba086d06bc8059c080e040104738234401e2034380ba80884089902f7814e8001c000202c301678001406fa02d5016d810cc078e02b7007c8061413e609f5034081bdc057a06790352834b40d96067d029381a740cde0675033f81abc0dbe0ac30541835b405a202f7020382814081a0a0b020d810040ce606ab034381aa40d6e0343022582e140336021900c4833fc089a01690305816140412015d022dc056c11a9044d80c68063c023a034b80ae822e2068706c7037a81bbc15060ac3036181a6c0a4e06d7029281a2c086606bb028a8141c0dd606d5035981bc40ab60ce30308805a40b0a057301a180d2c0d9a04e70370835840b6e0b27034981a54151a0a890545814ec0dce068f035881b4c0d7e0ce08225c282c140a00ad0437802c401720b570412402b6015600ad005382c8c107902f7814e810cc078e0d2d04f9827d41ada0a830561827b40a4e0515021880fe4136602f701e081124015601e505c28066c0432020f01058161402ba060b045c8231c02d200fd80be803f20893086301e9c2bd410bd03c18696823141af208de817bc0a74086603c704f9827d41ada0a830561825140a4e0525013180d54050a0a5100b6816140ae6034306b0827140a6e0533021a8288c15ee00b301e982e1405ee00d1010c8082402ba078d039381fac102a09a30697402ce016603c100568209202db0ac303088182c0ab60169027382a341512044c80b4c05b402d208b880c2c27b413e609f50219834b40a4e08770442821fc1106087b042c82b0c1506016706bc80b44080e04010443821f410f200f100bb804740442018c807cc27cc13ea029d0003810cc078e0001016d80b541a5a00f90477821fc11da0867056182a0c1ada05810057833740c1608f102ad80434015601e5021882e14080e0a05050581004049208e101428232c030a0a5101dd80bf606560834807cc27cc13ea029d0003810cc078e0001016d80b541a5a00f90460823e41106086b056182a0c1ada05810057833740c1608fb0272804340156043105c28101c0802019b04728233c02ee00fd808e8063201f30945014e8001c086603c7000080b6c05aa05270292803f401f2019b00688086405fa073703cf81ff4113e081f04368268c01e20d2f047380ca6005200330171820ea05fb09f304fa810cc1a5a0527056182a0c1ada05810057833740c1604e50086810c4080e0189067f80634031e011d0127c056c117500fd84f9827d4086603c706968149c110a0859056182a0c1ada05810057833740c16055b02718288c01fa08790200807060862010d808682424120a0915048e80704194a0cab048d8249c126a0cb3049b832e20383091304978243c195e0ca70498824f41246093b065b40436021a09110496824340382090b048b8247c049d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa503a281cfc0e12076503ab81d7c0ec6074f03a682b0c15060023016f8287403c609f901fe81d6c02ba016700828139c09c2076681fec1d941506074f03b181d7c0e8a05270219816041ac603ef03b3810c405d200ab008282e1402b6019b03ae80ff401fa075880f1c00040ebe074f001180b7c144e076303b281d14000e05270292810cc053a00f903b380d941ac60d18807cc25140e9e074704d181d8c0e0e075103a181cf4053a00ab008282e1402b600d103ae834bc00660b608052c001406fa029d0003810cc000202c3069680af4059e02b7029380b5405b603c7007c8078c014a08ef03f981e5410fe08ed04338235c15860a830168823c409e701e5005580414170a014180a08106e0432) (ReplayFast.packedGroup 0 0x2c0b3c0a4e051502838001406fa))))
def a20 : List (Nat × Nat) := [(2,0x1f00f107483801b00cc06483081720b0050827013209404402000f807002400e0030010), (83,0x2800fc0700300150091047822010007c03c81a00c205502681200700370100060020004), (86,0x3f81dc0a6047010407e037), (89,0xbf05d82d808203f), (90,0xfe057010407e037), (105,0x5e418008002080f8070020), (124,0x1f00c906002a0132090047021c10007f034018409003801b8080030010), (126,0x16007002000fe06102e013c09a020), (128,0x9483300d805c028013408800c), (130,0x3e018008003f81e40d005802080e006e020), (134,0x8083f41e20e906e83541920c5), (160,0x14107c02000f207603401640aa038), (180,0xdd06a03300c205d), (182,0x7e83e81e80f107483801a80d0067833018c0bc04e02380f8061), (194,0x1840c00450218108040), (224,0x8083f41e20e906e83601aa0d00648318110048), (295,0x1ac0cc03c81840b204c), (379,0x1880b504a0230110085), (382,0x7703801600aa05302380c002e), (404,0x3f01ae0c904c824411008703e00dc052027), (417,0x5e41c00d406602000f206102e015c09e020), (421,0x1a80cc03c81840b204c), (480,0x3f81b00d406803301920c604402100fc048), (489,0xe406a033018a0c205b02100aa036), (506,0x7f83f41f40f1076037017807c), (525,0xa083e010007903b01d00d0038), (548,0x7203501980c506102d8108036), (549,0x3f81dc0c705b021c08203f), (550,0x5801c00d406602000f206102f017009e020), (557,0x1ac0d403c81840b2054), (560,0xa0838010006102f01700b0020), (570,0x38018008003081780b805802080f8070020), (572,0xa083e010007903b01a00b0038), (578,0x3e018008003c81d80d005802080f8070020), (580,0x1880b504a0244110085), (584,0x7c030010007f03c81a00c205502080e006e020), (587,0x3541920b504a0244110085), (589,0x1c00c20450218108060), (593,0x3f81f00f7073034c16c076), (608,0x7b03601ae0cf06302580be056), (610,0x3f81f00e606f03601ae0c605b02580ec056), (622,0x7f03e01cc0de06c03181800b604b01d80ac040), (624,0x3fc1fa0f107603981c80dc06102f014407c), (625,0xfe05b02b808203f), (628,0xc1c5a7051027804401e), (631,0xc7057d05b028813c09c01b008803c01c), (632,0x1780b003f81fa0fa07c03b01c00d806a03301920c605b02d413809904b02000f80790340184070020), (633,0x3e018008003f81e40d005502080e006e020), (638,0x12e05700f806e03001780a805200e), (640,0x16007002000f206102a813c09a020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2fb016480d5411a6011d020580d0411d1010d8078800a4006608e90171820f20147029d000380014086603c7000080b5413e609f506b68134c004602db012c82b0c0a4e0525036f8043403a202a1005180b24033600d1010c8035405260d5501a082134117608170464826bc12e60065008e805f40b0601ff00c6820cc09ca0261030580f6614c6028481a0c27cc13ea0d6d0561810cc080e043101a0811ec0916048f0527829fc098e04c305cc8288c152205a102ad80e7a03a3010d035b80a7409a6002305618149c0a4a0433036a81acc07b2050900e8413b601fe018a80e8c213410ca08bb046481414135e01d100f2802ac023a017d015d82e141066019b013080634050a04e501f8c298c0c1503d9834d80a7409a60023034b81bbc13e606f50340810cc078e06a5037b8149c0dae0525034581aec0d3a06eb033781bc40cea067f035780a8c080e02c9021880a4c199a047b02458123c07e20341033b81b040d9e0b99037181a9c13360a63053f8156c050a0a23036e8280c04ca02610343819c40d1e03d90350813b402b60d5d00828209209db06bf0356819f40d9606c502638130c09da0a9100f381b440d620d5e8086c0a7409a6002305618149c0a4a0433013181004050a0431053180d0419ba02c9008680a840546060b02c1814140a13015b06aa805dc0416010501108062c01fe085e8282c213410ca081704d782b4c09cf09a3026dc086401910259814e810cc078e0527029281f6c10ee077f04418221c07c2025904fc82844050a0373043d8057402ce020b043e809b410f2011d00be8113419b6019300cd80884039e01cd00d0812c615060b488136c28441286080b0441821c40fb2077d038d80a741742026d0413802f410b202a706958085613fe02c88105c355402ee03da805ec267c03ca0029005e8082c0426021506988015612fe005481b9c2844128603e104058220c053a028b024b80fbc059208410218825cc08d20879008e805f406e6087d0153812c410b201e50649411a610160883043881f640efa071b014e82e841a560827043e8267c08d20d5481f0c220c09b604cf0269821f410f60d5500bb8059c07b7022100c7409660a4e0877044380e74053a043301e381dfc0fb60d6d044182b0c03820259042c80a8405920431023d8122c091e034105cc8293c14c60a7f02ad80a1414460263043c8047406e6087d02638130c152205a101cfc10fc1ac1039d84418101c0802087d043c8047406e5025984438149410160883021980a7403ca0259053180a1404ca02630130821e4104e017d04cf806e4005200bd01cdc350c0775025984418149c0866029d012c821e4023a0373043e80a8c080e02c901a0810c206e70d5501a1c088408150341856183374021a02d782478182a04b30ac3066e8156c0a4a080b014e8008c1082097304418149c08660263020080a1408620a5100868182c0b06048f01648281c0546087d00ad833bc04a7032b04134070613da0883043b821ec02ce0d7902038100410fa087901a18355200470a830561810cc051e0581066e80b240c160a0900e040016000e051502838149408660001000281c340ed607a903da81f040e8207c703e282b0c0046064b012c8094c0ad207b103e482a0407b602d7003f80b4419a60b19067180e7c0b3e01690170c18cc05bb0a8902734008e000e000503e382b0c0a4a07ab03e281ee40e8207c103d981e9c0f6a07a903b481c2c0ed6070d0293814540a0e0433014e80004004603e1054080b7405ae056906b68338c19ba0611010fc05a40f7a01cf00ae8082404420213010f80e54023a07bb02a4814dc0f5a0d6104cf809540f5e0b6506c48250419c9002383e382b0c0f8207b503d4814540a0e0525021980e6c0f62039d001180d0405c20a2905128289c059e0331831e80cbe00fe05690178c0954163102cf83d481c340ed607b503a0810cc053a02850508827e4128a0a51029281eac0f6209a303e281f040f6607a703b481c2c0a4e07c9016181eec023a017d016781eb4016201b905c28066c01a202490205834bc04720d2703df80bec0b5a03728167c1f240f8a02f100bc80cc40a96032f0203802c41a9207be8161c25140f5607b104d181d040f6607a703b481c2c053a040101aa805e405f607ad0697802c402b300d105c240016000e0433014e80004058602cf069680014014a0257013a80d9405be02d500ac80f1c02c603a10206809640f2a0835015e8232a081b03c703ce820e4119e02bd815e827e2074303c700c28209c10f202bd850880ade16f20284812ac2a0c0ae6061080b7c10cc078e0ac302b4814d406ca027506968141c07120dcd0531829fc07920d1501424058e0ff607f3012c81f6a02b3000101678001405be02db034080b54000e0433005282b0c0c960569012b8151c0db60365035b809d40d1e06f9015e819e40d4a029d0161834b40d9602b7033e8149c0dae0525034581aec0a2a0507034e81bac0cde06d5035981bc40cea067f035781b7c13ea09ed003f82c640dde00af036180ff40d2e03a102cf81b9c02c6087f045e823b41032084f046b820d41196025504b9807341af20af506c98300c0de606e1020382814081a06a90363823840ce6028503558049402b20cef053181a6419c6016f027381b34151206d3000a4058e13da0945034080b7c04ae06f9014e834b40daa06f1033a819fc02c60259044d823040e66079b03fc8207410a608db04678268c02ce0d79008e8101c140a08e501428055c16960a63067a82cd202c703a1034b81b0c13da06b7034781a941a5a06cb036b81a2c0d76069d0375819bc0d6606af043b8220c1082080b043d8209c10f201630129825cc039a016706bc82bd41b260c03037981b840d9a04070502810340d5206c7043e819cc0d5601750092833bc0da20699000a40ff613e209f304fa80df615860a83016840b7e0ebe0763012c81d3a04af0d3d04768220c03c70257047d4029611f20885012c823ba000b029d0003810cc000202c3069680af40009) (ReplayFast.packedGroup 3 0x51c11240156010505c280574033600d1010c822e406be04f10425400fe000e029d021980f1c000202d504f9827d41ada0945000280b6c04b20ac302938149409a6002300518226c1182073303cd81fe4103a0853047d8268c135e097300648066c01a200d5008d834c41a5e003f04a4801940b0601d1043580a8405f602c901aa8233c023a017d00c58063409ca060b053180a1404ca0261041c80aec0372010f00a680d0411c901d18561800a4006608390086c0984050a0a6305288013c19b900a3814e8001c000a043301e38000405aa09f304fa835b409a6002304a280b6c04b2052702928028c118a080104108215c114607a3039d8268c135e00c900cd8034404320d2f0086821bc0542))
def a21 : List (Nat × Nat) := [(2,0x1f00e907003301920b905802700f807002400e0030010), (17,0x3f41f40f107483601aa0c905c02d413208804381f0090018), (31,0x3f81fa0f807483801aa0cc06483081800b004e026412208704001f00e006102400e0030010), (42,0x9702b807c030017809804a00e), (81,0x3f81fa0fa07c03b01c80e006c03501a00cc064831818a0c206002d815009c04c825810808003f81f00f206803081200820380100060020006), (82,0x1f80f8070030010207c), (94,0x1f00ae054022010007f03c81a00b004802100e006e02f01480880300120080038014004), (134,0x7e83e81e20ec07483541a00b0057829812208804381f005c010), (172,0x4a418008002080f8070020), (177,0xf80700300146081), (183,0x4001fe0fd07883a41b00d506482c014409e04e024411008603e01c0090010), (224,0x3e01c00d806a03401980c9061030011008704001fc0d00610240100070020), (241,0x1fc0f804081e00c2041), (261,0x7c038010007f03c81a00c205c02c015c070020), (266,0x6c031417009904b022010a018), (271,0x4001fa0fa07c03d41e20ef07603a41c00dd06a03301920c2054028813008804001f00f2068030813409004201c00a404402000c004802000a), (297,0x7703001600aa053023808002e), (298,0x4001fa0fa07983b016a07c), (299,0xfe07c0380180081), (300,0xfe07e83e01e20e907003301920c206002e016009e04e026412208003e018409004001c0080030010), (310,0x1f00d806b834019e0c906002e0150099048823c10a08003f81a00b004802000e0030010), (347,0xd006702c015c09e0488230114088043013c05e010), (350,0x34019c0c205802b814409e0490244114088043013c05e010), (353,0x6783241800b7054026012c08704001fc0d004801c0080030010), (359,0xfe07c03c41d20e0064830017c0b705902c0130096047020009a04801c0080030010), (363,0xfd07d03b01b80d506282f012a07c), (366,0x3801be0dd06a033013805c), (367,0x1f00e00600240102010), (368,0x8003fc1f40f607003741a80cc05f02700fc05c), (376,0x8003fc1fa0fa07883bc1d80e406102d414407c), (407,0x2000ff07e83c41d80e607203401840b505802880f8070), (408,0xff07e83c41d80e607203401840b505802880f8070), (416,0x3f41e20e906c035c1aa0c906102dc13c09c04b025411408804381f00ac048), (417,0x17907002000f206102b814009e020), (441,0x3f41f00e006a83401920c005c02a013209104282000fe068030813409004001c0080030010), (446,0x1fe0fd07883401840b5058028813c09c04902280f8070), (461,0x1fc0ae04001fc0ec06e02f013c07c03701800bc04c00e), (462,0x1f00e0064831c18008704001fc0d00610268100070020), (463,0x3e81e40f107703b01d20ca06483081540a2), (464,0x6803381840c005802b813c0910440218080010), (492,0x34017a0b00488238110010), (493,0xbc838010006102f01700b0020), (496,0x1f00e006c832418009904001fc0d00610268100070020), (504,0x3f41f40f4076037011a07c), (510,0x7f83f41e20d006102d416009e04e021c0f8070), (518,0xf806803381840b0057028813c09104402180f0010), (564,0xf8068033c1920c406002a013209104602000fe06803081200800380120060020004), (600,0x3f41e80b805a826410a034), (621,0xbc830010004101e00e0060020), (627,0xbc830010004101e00e0052020), (630,0x16007002000c205e02e816009a020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x31826980b241426028f014580a4c13f20a35051b8251c1542070f03b681f7415b607d303eb8268c135e097300f2802ac019205b300cd8034404920219006a8010415a6006b0014800c4039601c50039801640f9e004702208047402fa0d27011e80634037601b104db805ac06560ae70135831ca008f02510218400fe000e0005000080b5405b6025902938141c0a4a0433014e82514007e0047044d823040e66079b03fc8207411b608fb00b38268c0066086b0150805d411ca017700ab8063c0326019b069782e14019202fb005c826bc06ea03790429807e40317033702da405d613da04cf00b6c101c1af10033840e8268c0ff2079b03998226c128a029d005582e14033600d10697800a400660839013082d8411ca00b180bb8028e02ae018e8023c0a74086603c7016a827cc13ea0d6d04f68251405b602590293814540a4a00a3046282004104208df045181e8c0e760af504d1802c4054200df00bc820f402da08d3008e80e540326019b069782e14019202fb0023826541a05016d80ae825140a4e0525021980a7404c60355014280bec14c60d2f00b680536042600f580e78082201bf082104d18231402ce073b03d18228c1002029d050281004050a08d304ad80474072a019300cd806740192099704c7803d401b700db0698402c602ba0167039d81e8c1146082104008251405b6029d0437802c4086202b90267823a401e20221010980e541a5e011d0228402c6080e040104748234c01e2017501ed4028e053a043301e3827cc13ea0d6d04a28096415860527028a81494014602a1007f8037c099e0421046a8224c1176081703f781ca40f22017904d1820cc01620b8500cd80344072a0d2f008e80bec06aa08c8806fc0a74086605250293809640a2a0ac301e3827cc13ea0d6d0051803fc054202c9006f8053201ff094500ad8355402ee020b01108084c0432018b05c2803fc005600b1005c81c8c111a078503f1820441a5e082d017d809840021014d84f68251415860527021982354112608bb03f781ca40f22015d06bc8059c140a0a0b020080a1411920a6305288047402fa044d066d8066c033a01cf06f983364009e0832806fc0a840a4e040700bc8037c02b60d5500bb8082c0442021900c582e1401fe00b104164037e13da051502198101c086203f90150805e4078e09f304fa835b40a4e014d01318037c050a02950531805b40dfa05870563806e6159204c280a6c046c02ba0d790416822dc037200b100be82c3403ce0d06808dc20c4118e01b90058805f4170a0d090070c0924047100df8541827b40a2a03f904d98101c086603c704f9827d41ada094505618149c04c603550142805b414a2058502b980d1c1ac209c5029b814cc086a0a23057b80dbc077e04c305c2811bc0432095d01078082403b601e100ae822e40e4e07eb00708037c15e500a3808d8043c099e00a2808dc056c020a020b04318059c10bd010f846a8124410c900a384f682514053a02a302038028c0861) (ReplayFast.packedGroup 3 0x4ec8055c0a741a22086504498205c0fde072903c88250c0516049700558268c109a00c905c24047601a20d30806bc0a740e46088d03c281f8c1022085f06878268c0156094301458125c170a08470064c034404b90031826980b6c05aa0527028381494086600290164800c41426028b00ad827e4020a07d68014c134c158602db016a8149c08660a15015880aac005209ef05088125c07de0d6d06fb810c41a560a5d05aa833741906007d00ae80414107e086100e68047402fa0cda803ec12640c02049c8014c2b0c05b602d504fc828cc146a0a37056d81f5c03ca00ab05c28092401ae007d001481f3c00e6036100be8349c0376032d019580f5404f600b9853f829a200e70269002cc15240655))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2a701648284c051e028b0149827e4146a0a3904a381db40fba0adb056c81f4c13460b8504d7825cc01a20249010c8035400820d550032801ac038a01cb003b80ddc0b5a00ab00be8060c088204c7023d810c20157023d011c826ac13a609d5056f400c605aa02db012c80a74086603c702938149401ae003100558055e02b60d5500bb8082c0442) (ReplayFast.packedGroup 0 0x1de1346084d0035c26bc00cb0973021e4010609a6))))
def a22 : List (Nat × Nat) := [(20,0x1fc0fd07c03c41d20e006b83541920c206002d81600a104e026412e091045022010c08003f81f00f20610268120082038), (24,0x7f03f41f00f107483801aa0cc06483081800b805b02c014209c04c824410c08003f81f00f206102400e0030010), (25,0x1f00e00648300150099048821c10007f03c01a00c205c02a812008203801b8080030010), (31,0x1fc0fd07c03a41c00cc06483081800b004e026412208704001f00e006102400e0030010), (32,0x3f81f00f106b83541a00c906103001700b705802a013208a044021810007f03c81a00c204802080e0040018), (35,0x7b03601ae0d5068032418c09604a82200ac048), (44,0x78833c1600af055029811c02e), (50,0x6002a0110080034012008404101e00e006a03001480880400180090040014004), (53,0x30015008804001a009004202080e006a03001480880400180090040014004), (57,0x78833c1600af055029812202e), (59,0x6b03001680a804402000d0056024010808203801480880400180090040014004), (62,0x8083f41b00d50690310128054), (81,0x16007002000c205e02e015c0aa020), (88,0x16007002000fe06102e015c0aa020), (92,0x3f41d80bb05802a814808c), (100,0xa082a0110068024010807003501800a40440180090040014004), (109,0x2500a804401a00aa04d024011408403801800a404802200c004802000a), (111,0x3f81c00d0066032418e0c005802a012208704001f80f2068030815409004101c0080030010), (112,0xa083f810007f03b01b80bc03e), (122,0x17807c03d410007903401600aa038), (127,0x3e01c00d0066030016e0b0054024411008704001fc0f2068030815c09004101c0080030010), (135,0x1f00d606a030016c08003f81e40d006102b0104070020), (141,0x3f81c00d4067032418c0c0057027813209604001fc0f206102a0104070020), (142,0xa082a0110068024010807003001480900440180090040014004), (166,0x12907c03d410007903401600aa038), (171,0x3e01c008003f81e40d006102b8134070020), (182,0xd806b83501a00cc0648308110087042015409a048), (186,0x6b83501a00cc0648308132088043815409a048), (197,0xfe07c03dc1cc0d605b82d4166076), (220,0x7b03d41e60d806b831812c056)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1792 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1792 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1792 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1792 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1792 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1792 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1792 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1792 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1792 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1792 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1792 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1792 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1792 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1792 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1792 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1792 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1792 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1792 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1792 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1792 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1792 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1792 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1792 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1792 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1792 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1792 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1792 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1792 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1792 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1792 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1792 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1792 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1792 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1792 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1792 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1792 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1792 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1792 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1792 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1792 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1792 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1792 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1792 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1792 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1792 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1792 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1792 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1792 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1792 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1792 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1792 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1792 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1792 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1792 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1792 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1792 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1792 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1792 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1792 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1792 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1792 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1792 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1792 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1792 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1792 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1792 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1792 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1792 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1792 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1792 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1792 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1792 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1792 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1792 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1792 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1792 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1792 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1792 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1792 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1792 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1792 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1792 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1792 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1792 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1792 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1792 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1792 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1792 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1792 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1792 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1792 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1792 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1792 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1792 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1792 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1792 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1792 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1792 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1792 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1792 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1792 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1792 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1792 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1792 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1792 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1792 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1792 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1792 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1792 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1792 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1792 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1792 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1792 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1792 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1792 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1792 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1792 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1792 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1792 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1792 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1792 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1792 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1792 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1792 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1792 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1792 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1792 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1792 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1792 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1792 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1792 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1792 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1792 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1792 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1792 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1792 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1792 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1792 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1792 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1792 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1792 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1792 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1792 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1792 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1792 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1792 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1792 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1792 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1792 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1792 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 6, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1792 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9606) : outRef i%2≠0 → outRef i/2<1792 ∧ newAt (outRef i/2)=i := by
  by_cases he0_75 : i<4800
  · by_cases he0_37 : i<2368
    · by_cases he0_18 : i<1152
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
        · by_cases he9_13 : i<832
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
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
          · by_cases he13_15 : i<960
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
      · by_cases he18_27 : i<1728
        · by_cases he18_22 : i<1408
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
        · by_cases he27_32 : i<2048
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
              · by_cases he30_31 : i<1984
                · have h := routePg30 ⟨i-1920,by omega⟩
                  rw [show 1920+(i-1920)=i by omega] at h
                  exact h
                · have h := routePg31 ⟨i-1984,by omega⟩
                  rw [show 1984+(i-1984)=i by omega] at h
                  exact h
          · by_cases he32_34 : i<2176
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
    · by_cases he37_56 : i<3584
      · by_cases he37_46 : i<2944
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
              · by_cases he44_45 : i<2880
                · have h := routePg44 ⟨i-2816,by omega⟩
                  rw [show 2816+(i-2816)=i by omega] at h
                  exact h
                · have h := routePg45 ⟨i-2880,by omega⟩
                  rw [show 2880+(i-2880)=i by omega] at h
                  exact h
        · by_cases he46_51 : i<3264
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
              · by_cases he54_55 : i<3520
                · have h := routePg54 ⟨i-3456,by omega⟩
                  rw [show 3456+(i-3456)=i by omega] at h
                  exact h
                · have h := routePg55 ⟨i-3520,by omega⟩
                  rw [show 3520+(i-3520)=i by omega] at h
                  exact h
      · by_cases he56_65 : i<4160
        · by_cases he56_60 : i<3840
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
        · by_cases he65_70 : i<4480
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
  · by_cases he75_113 : i<7232
    · by_cases he75_94 : i<6016
      · by_cases he75_84 : i<5376
        · by_cases he75_79 : i<5056
          · by_cases he75_77 : i<4928
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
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
          · by_cases he79_81 : i<5184
            · by_cases he79_80 : i<5120
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · by_cases he82_83 : i<5312
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
        · by_cases he84_89 : i<5696
          · by_cases he84_86 : i<5504
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · by_cases he87_88 : i<5632
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
          · by_cases he89_91 : i<5824
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · by_cases he92_93 : i<5952
                · have h := routePg92 ⟨i-5888,by omega⟩
                  rw [show 5888+(i-5888)=i by omega] at h
                  exact h
                · have h := routePg93 ⟨i-5952,by omega⟩
                  rw [show 5952+(i-5952)=i by omega] at h
                  exact h
      · by_cases he94_103 : i<6592
        · by_cases he94_98 : i<6272
          · by_cases he94_96 : i<6144
            · by_cases he94_95 : i<6080
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
          · by_cases he98_100 : i<6400
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · by_cases he101_102 : i<6528
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
                · have h := routePg102 ⟨i-6528,by omega⟩
                  rw [show 6528+(i-6528)=i by omega] at h
                  exact h
        · by_cases he103_108 : i<6912
          · by_cases he103_105 : i<6720
            · by_cases he103_104 : i<6656
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · by_cases he106_107 : i<6848
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
          · by_cases he108_110 : i<7040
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
    · by_cases he113_132 : i<8448
      · by_cases he113_122 : i<7808
        · by_cases he113_117 : i<7488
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
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
          · by_cases he117_119 : i<7616
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · by_cases he120_121 : i<7744
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
        · by_cases he122_127 : i<8128
          · by_cases he122_124 : i<7936
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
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
          · by_cases he127_129 : i<8256
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
            · by_cases he129_130 : i<8320
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
              · by_cases he130_131 : i<8384
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
      · by_cases he132_141 : i<9024
        · by_cases he132_136 : i<8704
          · by_cases he132_134 : i<8576
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9606 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9606 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9606 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9606 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9606 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9606 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9606 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9606 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9606 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9606 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9606 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9606 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9606 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9606 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9606 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9606 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9606 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9606 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9606 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9606 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9606 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9606 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9606 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9606 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9606 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9606 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9606 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9606 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1792) : newAt i<9606 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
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
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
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
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
        · have h := newPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
