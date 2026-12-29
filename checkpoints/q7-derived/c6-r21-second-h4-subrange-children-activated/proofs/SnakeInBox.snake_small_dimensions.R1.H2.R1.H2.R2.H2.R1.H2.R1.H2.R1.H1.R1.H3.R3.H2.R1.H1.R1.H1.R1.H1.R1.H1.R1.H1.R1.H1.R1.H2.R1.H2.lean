import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x7589eb08a42280891905657d89505ad90403308d104b412c1f041211fa195c624827515842e70b6d902066591b63b58e7624588f004c3ff63018a802b80af02c819202dc0b404080f303c81ef06c588e016405b07d41f107c007c01ec01100c812f041410400b002401d406d01a8020 else (if page < 2 then 0x3cd8f2966c590b63280da378c0db03700e2037c14837ecdee659589a395c064019406702ace5c02a4e5939600a639180a53914e400290e3f38f8e09013ce0837e804c37e4df4012cdf337c996362606ef2fbc70327749dc1bf8be02f7c9da23048bf170c8be2270bd82f5c5212a09906 else 0x1354e5f69fd90e62d90af379443910f843c42d44a93854e14384506c419d07a41b906a41a50680f010440efc3870e18ec80e903a33e08eac0ed83b53fb83840e84f7a3de590d07701dd07841e00964243090824c393c23e699590c0670de406a81a2659989b3cd4f3205b416f05c0f37)) else (if page < 4 then 0x1dd877e1df477744f077a6ac996b62806f3401cffa45a4fff4410ff746b5004400d108441cff8459d1663ff91034600fa442fc6e63e3d1811ba4fa21b84fa11b950bb3e390b94588f9e42e0f1f65a58f962785793b950b33b490ff3b74ed142a9a8a69a190f63390fb13484dd13504da else (if page < 5 then 0x6a15a6e67ad9da66ed97e64558d062f0a4a2950a4d294ca50293d245491128a28490174040a0f28b9015284128c4050a2528a5011260d24e2444960243c90d256c90e2575ace1f65acd1ee9a38671d96c6285aab6a89a8c6a09a6a675d9b765f5911633c73140bc7341cf473b1cdc735 else 0x47ed20b4b451fd48212ce6be1aef6b51919468cce133a0cdd33cccdf3398cf43381aee6b4daaf677191832491753264c983258c9332553003289185329918b49e52fe6b318a631d916a4db917049b92eb69e996f2bd8af843490c74339aad6458a6c6b95adf6b71ad06af1aac6a95a8e))) else (if page < 9 then (if page < 7 then 0x167059016545925151500514953553f14fa54e553113884e15099533509151312fd3fc12ed5024fe13f753f543b0a482950a5c3fd53483f752583f952b54be52c01e4079c27352cc26d09b1421507c26f52b94ab507141b50693ea4fa13e70565414504941101a401e65c98a734591ff else (if page < 8 then 0x5014e2c50116e45b8cd2634c55a756b15a656acd0333f0c7a2c18b122c2150c544950f542965529b8a70594ca55529c9b527049b926dd5f22914a3b28fd43e25dc97f25f49741f807dd50b473f1d087901e1c78b1e2878553354cc55f94ce55555545329590534155755594cb1bdc58e else 0x40b902b53114c65d517535d84f6e3dc4f6f3dc0fcb52896f13f3cfce3f256eb5d4174b3c88f613d7d7513d7574d5d3173a50fce9f3a4ce943a54e973a5946b51a16e15c60e3838e4e7839f943839dd43750d971639ed4355c497115b88de737a0de938a540838bd4075bc0e2e5018e2d)) else (if page < 11 then (if page < 10 then 0x45755705ce556d559d7365ec5151457156f55a173855ad7ae54bd0f843c50f543c90f455311295c9954f55250a742790a3427d0a243814ec4189063419179c5e6d4e453794dd5cc905353854e05d8d4db5cb572c538d4e25de54dc5cbd72e537d7605d7d72b5e04fe83f70fdd3f80fdf else 0x585d73f497d6145cf173b604173e5cf581948715a247b51e747891e148355af483d5b3484121956d91a4469d1c656711c956791c35df577f5f3977b47315a0471559b5e0159d5df17e45df917645e917945dd19c561d1995d991a2562d19b5da57b55d957685d91767457d153453d56a) else (if page < 12 then 0x4bd12f04c0966a59b566f4c1530959b166e5edd30f59c981759ad67159c17b9613d2e159052c34b052bd4b012bf4af92da4b5d6474b752db4b817944b7179060f92874a712a04a9163b58e163d5e0d63958fd7854a7d63a4aa56405e1963c58f983a498d82448f523949756125845262 else 0x601d8494f496ce4f6d6d0602184a5b458624ec53b04ebd3ae4eb53bd4f017fd4f0d80061196b04e3d38e4e3538b4e3139b4e893644dd93794ded37d5aad7e65abd7ea60f58534d253484d153474d197dd5f6d7df60997dc609d7de6095855617d3104c457d25f517d15f5581f5f4d851)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x46ad7eb45f57d644e17c843e97ac5e650665e1d0395dd8fea5d78f785d28f255ca8ea15c3ce3c5b78dec34d16bb5a3967b2c5ca7358b49c7580c7e2569074516804e453e444553254a907a544003b9afc6bf9b076c2db0c6c35b116c5db1c4f2d3c84f413d45b253d75b318045b356cf else (if page < 15 then 0x3db41843a6c18234781802c1017d26d017c1668176109429a05d11fe47f11fa41e500b3eb0f7c3ac8eab39b0e52387096b2564948246490824143e90f543ba0eb439b0e4038e0e0c3770c2c25361ed3cd61e93b561b186a4db134e4c5d8544bd98484b158434a25820490180347bd7fb else 0x16745624ea44244e0c4234ce84224ac0421476042043c109c107441b3dc841a3a7041910a0d20105cb0510509be104859b103428f0a3828d0a3028b0a282890a202870a1429f0a0027f09f427c0a7827a09dc29d09d13a806353810631339062d2ae06291d406250ef426c1863f6c185)) else (if page < 17 then 0x2bf4afb2be8af52bd0af22c50af12bc09b026bc9ae26b49a8269c9a626949a226849c5268099f26693ab1eb93861eb53401eb12b11ea91e81e990f642947a43f947a33dcc7a23a747a11ec8d2e1e7cb0f1e749bf1e6c5861614584160c582160458015f857d15f059e15dc57615c456e else (if page < 18 then 0x439909a426509842590943f68fd93f60fd73f54fd43f48f6c3dacf6a3da4f673d94f633a40e8e3a34e8c3a28e893a20e843a093b23779390377534a37712c237691e937590f74298dd43f98dd23dd0dd13a78dcf3474d1c3464d173450d103438d0c3420d0734c8d042c0cb012c00aff else 0x5c52737191c5f6f29c5a46a9bc77155c5445f1bbe7141bbd713d1376ecdbb27129c494195bad6eb103870fdc3e6e69c3938edc3370b5b84326dc227071c177049b541f85b4f1ef1c036ffdb36138dbf86ca41e86ca01af4dfd3384cc52ad4ab12ab474d1d247411cf43ad0ea43a50e8))) else (if page < 22 then (if page < 20 then 0x6f01b706d003105cc08501dcde210980ad015000d4b89cd36f652646f49cce733522b6f3dccb4875cc86f0d1607305cbd72e5cb572c5b913731ca86df9ca331edc9f7279c9a6dbcb157255c937241c8e722dc896d2db491e59b4272046f86cf5b3c1b55b3971e459f6cb840a71c9b26 else (if page < 21 then 0x4f793e44b98fb84898fb749d92682650f544bb927148e12291e552344878f4945a0f4741f91643d186df3210c7d22302f721c927f32b0a6706681cc32941c11f4c1be1f3c99506fc9901f1499626247d41f0c0461c202101be86da1b5c1bb116917432407141bac1691ba041c102c1cd else 0x5819630536162f581149152996b6527d5e8527164c5279644577d62b527562757796225895621587d5e350013ff576d5d2573d53d56454b254e949b55fd57d54194775aa948c567d597560557c53d54f253b94ed52693f4525d3f0523948650cd42b50a5422508141d50594134ff53ee)) else (if page < 24 then (if page < 23 then 0x3a68d2f429165d59817ab597d8525ea5850613976d5da976c60fd8135dad83758a975c60ed83657f96015ca560060755ff60698185be96f8604580f572983c607981b605980e5d697575d657a75f8d7585e997e15b656d75b5966956016b25609668599d6a559714da59194d9581d4d7 else 0x2660d232b980213a18aee2bb0aef29313425108c830039337571c1a0343d0ee158c5970749016059caed3fd858d4f8458c162929829a0a712f98ae82bacbeb1cd800805a0b1151f4f9700307922944165038c8c0089dbe86f69bdf03c00ef003ca524adc1d00ab00b613602de4aec1ce) else (if page < 25 then 0x15b059905b086e21bce922b9c19613155ce1ca072f2fb072751cc715066019704a47201c942791cc84d62ba4aea2f948bc15cc8ba15ace3222180561b905643428313502cb022c4d3e02bf0b0d2c2944138cc4c4130c588342ca6a29a4a6b4cf93334e9805506953a551f133d266499e else 0x78801d113188751300d09346872434344ce22ec0b54aa95c91f7c4d913700d815b49b8065419b265c1a84e913a74cc95cc021c037130457557204db0a611d747704c2221cd1b4cd44d003e4c9734147da15d0d060ba456906981e222f4291347c73a0590009058856a2c30b0b)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x15095eb2fc431956840d756880252d100ef7e7947e08f5481150402c00002284b4c7da4c215e103b5311184093b003cb1617e8bee286088624e434e00ac0d51ef130751e853f5d24ccb41ad4d029c8b2a2d34f8e29dc7a95d1c0c31f30a51264d47c25c43171500be925bc9721578973 else (if page < 2 then 0x214f27e7959e41885ee54e9f9e7e79f9e7e783511e987c23e350e7089c1dc1f907ca7e780be438d73d296cb423f753962488b1917d85f07e781fc1ee94fe3f55f9e29c156a02f411908985e64d3019e29e536b387c7ab7e782071ea9f9e7e79f9e7e79f9e7e79f9e7e79f9e7e795e2 else 0x52094892f604b900a46042f39538220897053f4a5437d01147e7906a17b01e247402230b95f9e00990f77e795407e780ee038c7b97e791ee7e79f9e43d947017cca7c044493c7e785fb37d5f9e0b7115603c87c122294f94fd8e015ce802d5d101ed4e540d948492ff44fc5437e78a17)) else (if page < 4 then 0x156df9e2fb4887485d2a418201a63de456544100427e781a264710da2f45f9e7e79f9e7e79f9e56b00680c9139403685ef4e9c0c17e785515d1561a00a0787186df9e03781ac568d56d1f6d01a07740ce35e07b618797527e7925f7e78bf7220df9e7e795377e7823a0331f9e041df9e else (if page < 5 then 0xbe9f9e7e79f9e7e79f9e7e79f9e7e79f9e06a1f9e7e78d647e794b67e79f9e4814d7d7e79f9e7e7953f7e780e27e7822f7e79f9e4e65f9e0901f9e7e79f9e5779f9e7e79f9e7e782dd4b20a9453edf9e7e79f9e7e7930b1f01f9e02fdf9e7e79f9e7e79f9e7e79f9e1825f9e7e79f9e else 0x7e79f9e4ff5f9e7e78f447e79f9e7e791b77e79f9e7e79f9e7e79f9e7e78f430039f9e7e79f9e078df9e7e79f9e7e79f9e7e79f9e7e781d67e79f9e03280bb7e7929b1e01f9e2c71f9e2f09f9e2f41f9e019c37254d85447e79f9e7e79f9e4fc9f9e436df9e7e79f9e4c25f9e7e79f9e))) else (if page < 9 then (if page < 7 then 0x7e79f9e7e79f9e4a61f9e0341f9e7e79f9e7e79f9e7e79f9e7e79f9e7e784bb7e78be17e79f9e7e79f9e7e79f9e7e79f9e7e79f9e2f9173e0c087e82a14d607e79f9e5d09f9e7e781e00a1df9e7e78f847e79f9e7e79f9e7e79f9e021d5aa0665f9e56ad3977e79f9e069df9e7e78e1e else (if page < 8 then 0x5cf1f9e7e79f9e7e79f9e7e79f9e7e79f9e3609f9e0041f9e7e79f9e7e79f9e7e79f9e2f81f9e1ecdf9e7e79f9e7e79f9e7e79f9e52e9f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e787b77e79f9e7e79f9e7e79f9e7e79f9e1ed5f9e7e79f9e7e787b87e79f9e7e79f9e0055f9e else 0x578cbe25d0cbd47e783507e79f9e7e79f9e7e793fe7e79f9e2d05f9e7e79f9e7e79f9e7e787a87e79f9e20edf9e7e79f9e567cf957e79f9e7e79f9e7e79f9e29e9f9e0905f9e7e78f7b1f0df9e7e79f9e7e791417e79f9e43a434f41c553c7e78d7c0045f9e7e79f9e7e782017e78200)) else (if page < 11 then (if page < 10 then 0x7e79f9e7e79f9e7e79f9e7e781de0a5df9e7e79f9e7e79f9e55b921903edf9e7e79f9e07fc0df4bf5f9e7e79f9e7e79f9e0ae9f9e24e9f9e7e7942b45d1f9e486035e387548007d9f9e7e79f9e7e79f9e7e79f9e035006635ec7c42c901ef7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e else 0x7e79f9e53b9f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e0381f9e7e79f9e7e79f9e4b29f9e7e79f9e7e79f9e7e790680675f9e7e79f9e3e3df9e7e788890dd5f9e034df9e7e7854f0949f9e7e79f9e7e7802451ec1a97e7961d7e79f9e46e5f9e7e79f9e7e79f9e) else (if page < 12 then 0x7e794ef7e79f9e7e79f9e7e790727e79f9e5d29f9e7e79f9e7e79f9e7e7834d1f8140d7e78b157e79f9e7e783037e79f9e7e79f9e7e7888b7e782887e79f9e29a912b7e79f9e7e79f9e7e79f9e7e79f9e7e780c07e79f9e7e79f9e7e790825d01f9e7e79f9e7e79f9e7e79f9e7e79f9e else 0x7e78a737e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e7973b41cdf9e0669f9e7e79f9e7e793f07e79f9e7e795447e79f9e22201fd7e7819f57b15ee7e79f9e7e79f9e7e79f9e7e79f9e7e780127e79f9e7e79f9e7e79f9e7e78b257e79f9e7e79f9e7e791037e79f9e06a9f9e)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x7e795077e79f9e1f45f9e7e79f9e7e79f9e7e79f9e7e79f9e3dc5f9e7e79f9e7e79f9e7e792081f2df9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e0325f9e7e79f9e7e79f9e7e79f9e7e79f9e1f483257e79f9e1f4d8cd7e79f9e7e797487e780d67e781ad7e78a757e782327e79f9e else (if page < 15 then 0x7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e782f87e79f9e2c69f9e03c40dd7e78b1f7e790f553240c244f8e087e79f9e5795f9e7e79f9e7e79f9e4185f9e41bdf9e29a1f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e06adf9e7e79f9e7e79f9e7e79f9e7e79f9e else 0x7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e788814825f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e005920e7e79f9e7e79751)) else (if page < 18 then (if page < 17 then 0x7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e else 0x7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e784b17e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e) else (if page < 19 then 0x7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e5221f9e7e79f9e7e79f9e7e79f9e else 0x7e79f9e7e79f9e7e79f9e7e781a37e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e))) else (if page < 23 then (if page < 21 then 0x7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e2c51f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e78a6b7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e else (if page < 22 then 0x7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e184df9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e3e8df9e7e79f9e7e79f9e else 0x455f9e2d29f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e2fe5f9e2a09f9e7e79f9e5d3df9e7e79f9e7e79f9e7e79f9e7e78bdf7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e)) else (if page < 25 then (if page < 24 then 0x7e79f9e7e783187e781f47e792d57e79f9e7e79f9e7e79f9e12b5f9e7e79f9e7e7838a2fd9f9e7e79f9e7e79f9e7e79f9e7e79f9e2a3df9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e046df9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e17c4bdc7e79f9e else 0x7e79f9e7e792107e784b67e78dfd7e79f9e7e79f9e7e781df7e786117e79f9e7e79f9e7e790897e79f9e7e79f9e4859f9e7e782027e79f9e17b5f9e7e7855d7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e79f9e2c8df9e7e79f9e7e79f9e7e79f9e2cb1f9e7e79f9e7e79f9e7e79f9e) else (if page < 26 then 0x521810e5d41f9e5f14be52239f9e7e794fc7e780cf07641f27e79f9e7e795397e791b17e79f9e7e78a697e79f9e7e79f9e7e79f9e7e79f9e7e79f9e7e780d27e79f9e7e79f9e7e79f9e7e78b457e79f9e7e79f9e7e79f9e7e79f9e07adf9e5409f9e7e79f9e7e79f9e7e79f9e7e79f9e else 0x7e781e97e78b1329d8d797e781ec06cdf9e12b84ac51b9f9e7e78f8953e861a15142895401f9e2f4df9e7e79f9e0429f9e12c81062f694f036d4bcd2248dfb7e7862752345eb5cfc11c0475f9e7e787ec7e782900344b1b7e79f9e37e087b03c14ff)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x4b815c06e01800bc0540260075781bc07e02faf01f80bc01fbc07e02f007fe02f015803e5a11195846e561039502a80d403a01700ac04400a948446500a803400c00520260120022a40d2039014d480e4052009d20390148027480e4052025e4052025004f2037014809e4211b90840e400a0020008403c01c00c0042400a0030010004201e00e0062840c2021008e101080740231d088c7013805c01e008003a01400646c22b1b087c6c21b1b081c542071404a00d003801800a80480091404a015006801c00c005402511083c4420b1002800c004001100700300111004800c0040011007003001110048014006001100700300111004801400600200088038019100480140060020008803801110048014006002000880300112202100880268804401a0098402200d004c8808402200f8402200f006c3c2070e04700b803c010007802800d0e047013805c01e007802800d1e04f008803e3c05e011007cf017804401f3c02200f003de011007801e1808c026007002000d0050013a011006801624092029004c480a4022009920290088026480a4012005a4022009002c9014802400f4804401200783021808c02600b003801000782021008802400a0030010005,0xe1b0db70d880d590d2b0cfe0ce80cd20cbc0c580c420bde0baf0b800b520b240af70aca0ab40a9e0a3a09d609a70979096308ff08e908d308bd08a70891082d07c907b3079d073906d50671060d05a90545051604e804bb048c045f044903e503810352032302f502c7029a0236020a01db01ac017e0150012300f500c800640000) else (if page < 2 then (0xd605b027812f2c09e04d025d2425349088d2420f4803401600a004902301100114806401a00b005002481180894806401600a004902301100114806401a00a004902301100114806401a00b005002481180114806401a00b0050024811001192059024802748164092045b204902381168e11ba3840ef815c09e047a303180ac04e024011c084006a303180cc04e024011c084006a303180cc056027011c084006ce057023801f1c0ce04f023e7027811c00f8e057027811f3815c09e047ce049023801f1c0ae049023d7024811c00f9c0ae049023e3813c0920479e049023801f3813c092047ae04f024811f140aa04d022d5026811400b940aa04d022e28154092045aa049022801728154092045c5026812408b34092045002e5026812408b5409a049022cfc2373f081cf817c07e02000fc07402e00f5f81fc07e037fe03f01b807efc07e037017ff01f80dc05ff80dc05e01fbf01f80ec06ffc07e03b01bfe03b01b80bee4072037014f901c80dc053c80dc0520198203901b80a7901b80d40536e03f01c80dfb80fc072037fc07203700bfe03901b80ce5e111,0xce40cb60c870c710c5b0c450be10b7d0b190ab50a5109ed09be09900962094c0936090808a4084007dc07ae077f0751072206f406c606970669063b060c05de05b005820553052504f704c8049a046c043d040f03e103b3039d0387032302f402c602970269023c020d01df01b201830155012800fa00cd009e0070004300160000) else (0x5581ac07602f015c0a404600b5f02b814c08f550a6d5422355082e102e81640ab5406a01d00b805802a81480895406a01700b005502901100295406a01d00b805802a81480295406a01d00b805802a8110029aa07502c8157a81640aa015d502c815408bd40b2055022f502a814c08bd40b2055029d902b81540a7a607302b814f4c0b6055029e9815c0aa053e605702a814ed815c0aa053d10308144023a20710308147881840a2011e2051024804708144092011e206102881278814409a011c20510268047881840a204dc205102681278814409e011c20510278047881840a204fa204f02480468813c09a011e205102781370814409e04da784469c0ce02f014009e04a023003a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b7817c09e00fcf027811c01fbc09e047007ef027812c01f9e04f025811e7812c08e00fa685269a111a601b00b8050026812808800ca603300d805c0280134094044a603300d805c028013409400ca603300d805c028013408800ca5846e96103be05b027812f3419604d025d280d405a027013009604200552819406a02d013009604200552819406a02d013809604200565816c09e04b,0xe2b0dc70d990d830d6d0d570d290cc50c610bfd0b990b6a0b3c0b0d0adf0ab10a830a550a2609f709c8099a096c093d090e08e008b208840856082807fa07cc079e07700742071406e606b8068a065c064605e2057e051a04b604880459042b03fd03ce03a0038a0374031002ac024801e401ce01b8018a015b00f70093002f0000))) else (if page < 4 then (0xc205d02c8087840c205f010c081840be021c205f02c8086040c205f02ce102f81740435f0acd7c2375f081d781bc07e02f81680ac04e00f6f81fc0be04fdf02f815c09fbe07f02f816ff817c0b604ffe05f02d815ef816c0ae04fdf03f81840bfbe06102f813ff81840be04fdf030817c0affc0c205f02be102f815c09fbe06102f816ff81840be05bc205f02d813f0817c0b60578103e81840bbba07d02e8137740fa05d02afd02e815403bf40ba055026ee81f40c205dfa06102e8077740c205d026e102e813403bf40c205d026e102e815403bf40c205d02ae102e815409bf40ba05b02afd03081740b7840ba05b026e102e816c0ab5a06d01e80bc05c02d81480955908dd6421f59081d601b007802c81580a804800c6c81840b2049d903081640ab840b2055024ec81840b2057c205902b8126c815c0aa049c205902b8156ae14fab8526ae111ab841f0817c0b2057ab01d80bc05802b814808c016ab03580ec05e02c015c0a4016ab03580ec05802b814808c016ab03580ec05e02c015c08c016,0xc1c0bee0bbf0b900b620b330b050aef0ad90ac30a5f0a300a0109d209a409760948091908ea08bc088d085f0831080207d407a607780749071a06eb06bd068f06600632060305d505a70579054b051d04ef04c104930465040103eb03d503bf035b032c02fd02cf02a0027202440216020001ea01d401be0190012c00c800640000) else (if page < 5 then (0x5c429b710a4dc425f71096dc42537108edc422371083dc420b7004001c40dc06c03401400617007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061e207103781a6040e206f034c081fc0e206fef037813c05fde07f037813ff81bc0ce04fde06b02780bfbc0e206f017f781c40de04fe206f02780bfbc0fe071037ff03881bc09fc40de067017f103781ac05fc40de06b027da81d407a03701b00d604a0157883a40e2069e90348124053d207103480a7881a4092029d206502480a7881a40ca029d206702480a7881a40ce029b38586cc0e603b01b80d0067023009aca161b203900e806c0340194088024b184fec612bb1846ec6103b0855ec2155b0853ec214db08526c212db084a6c211db08446c2107b002000c205e02e01600a0020b0038010006102f01700b0050b003800c205e02e01600a0020b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020,0xc930c7d0c670c510c3b0c250c0f0bf90be30bcd0b690b050aa10a3d09d909750946091708e808b9088a085c082e07ff07d007a207730745071706e906bb0657062805f905ca059c056e0540051204e404ce046a045403f003da03c403ae03980382036c03560340032a031402fe02e802d202bc025801f40190012c00c800640000) else (0x10207d03881860208103f81860208103f81c6040fe071030c081fc0fa0618103f81f40e37f0bedfc2e37f0b0dfc2237e07f02000fe07a03b01b80bdfe07f02f80fffc0fe06f01fff037817c07ffe07f03d80fff81ec0be03ffe07b03780fffc10207f01fc081fc0be03fbe85c6fa161be855efa12dbe8446f808003e81e80e806c02e00f2f80fc04001f40f40740360172f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f3f410207d03afd03d817407bf40f606d02efd03d81d407bf40f607502efd03d81d40db0207d03d81d6f615fbd840ef40fa03f01ec0e406a02d00ebe81ec0d605bfb03f81f40f7fc0fa07b02dff03e81ec0d7fc0fa07b039dd42977508ddd01e807803a81c80c805401a5d01e807c03c01d40c805401a7a81f40ea055fa0750328157e81d40e6055b9855ee6111b903c80f407603a01cc0a4032b885aee2167b88596e2161b8856ee2157b88556e214f,0xbf10bc20b920b620b330b040ad50abf0aa90a930a7d0a1909ea09bb098d095e0930090208d308a4088e08780862084c083607d2076e070a06a6064205de057a054b051d04ef04c10493046504360420040a03a603780349031b02ed02bf02a90293022f01cb019c016e0140012a011400b0009a0084006e00580042002c00160000)))) else (if page < 9 then (if page < 7 then (0x3601700a004c8258128018d805c026412c0940440063601700a004c8258110018d805c0280132094044006364132095044ec8284132095a104c8254113b20a104c825f6413209704ad0826412e095d906b826412f4209f04c825f5816c09e04c025c124016d605b027812e092043005b5c132097043eb827c1320979f04c825c10fea0d505a82575416a09500aea82d412a085b504c825402baa0b504c825754132095042da826412a085b504e826412ba00b0050024411c08c04458028012208e0460220021a00b004882381180880086802c01400910460220021a20a10488047441620a1048d0824411a011d1050824411b42091047804744142091047f7833c15e08fd1067824411f9c09e048023c1140860076702b813c090047822801d9e0af047803f3c15e09f047e7823c10e00faf047821c01f9e0af047821f3c13e08f043d7824411e00fcf057824411f9e09f048823f3c12208f043d7824411e0879f048823c10f52099044821724122089042d4824411208599044821c01352099044821f24122089043d48244112087c6053025811c088043801b10148094046022010a004c0846f02103c0040010207e03e01e00e00408082040e2061,0xde60d900d3a0ce40c8e0c5f0c300c010bd20ba30b740b450b160ac00a6a0a3b0a0c09dd09ae097f0950092108f208c308940865080f07b90763070d06de06af06800651062205f305c40595053f04e904ba048b045c042d03fe03cf03a003710342031302e402b502860257022801f901ca019b016c011600c000aa009400300000) else (if page < 8 then (0x3541920c5042e6832418a045cd064831410bca0cd06483175419a0c9062e082f81780b805802800810006082f81780b80580102020c10588286020c105e82870417e0b1050e082fc17a0a1ff06082fc07f820bf05780ffe817c0bc05d82c815403abc05c02d41640a404a00d3d01780b805a82c8148034f405e02e016a0a404a00d3d416a0a504afa82f416a095f505a82cc12b6a0b30528257d41e60b5059f902d81680b30510248065e40ba05b02cc1440920197982ec16a0b3f006002c415c0a804800c3b817c0b005782a814c08ebe05802bc1540a604700bbb817c0b005782a814c02eee05f02c015e0aa04700bbb817c0b0057829811c02eef05782ac14fde0b105780bec415e08f017d882bc14e02fe805c02c01520a60520223a4152089014f482c4152029e9054829c053520a704480a79816c0ae054029c144026e605b02a014e0a2043009abc1520a7043f0028413c09c04c0240041c00c00508278138090010708304142021c10508244043c20a104c808704142099010d08264122021e10508264123820a104c8247841820a104ee0828413a091e10508274133820a104e82668413a099048f0830414209fc1050827c123c20a104f82670414209f04cd0827c132091de05f028013e096047007ae014009904b0250110018,0xef60ec70e980e690e3a0e0b0db50d5e0d2e0cfe0ccf0ca00c710c420bec0b960b400aea0abb0a8c0a5d0a2e09ff09a90953092408ce0878082207cc0776072006f106c206930664060e05df05b00581055204fc04a60477042103cb039c036d033e030f02e002b102820253022401f501c6019701680139010a00db00ac00560000) else (0x77837c19e04fef067832c09fbe0cf065823f7c1a20cf047f7834419e0cbdf068833c197c20dd0688337b01a00cd065031011804cec06e034019a0ca0460133b01b80cd065031011804cec06e034019a0c404601337419a0c5026ee833418a08ded06e833418bba0d106681377419a0cb026e6832c18a04ddd066832c18bba0db066832f4419e0cd065f503681980cb0610228095d60cf065812fac19a0cb025f5836c19a0cbcf066832c097d60cf066832f6c19e0cd065fc83a41b20c9e806c03401920c60620223a01b00d00648318188048d8068032418c0c40440123a01a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e806c03401920c40440123a41920c5044e4831c18a089e9064831c18bd20e7064831f981ac0c8063830810c046e606b033818e0c2043011b3c18e087023eb833c18e047d7067831c10f920c7043811f9c1920c7043eb832418e087e706b832418f9e0c9063811f3c1920c7043f3833c1920c7d7067832418fa20cd0648317901980c80628308108044e406a032018a0c20420113901a80cc0628308108044cd062821408bca0cd06282175419a0c5022ea833418a085e506a833418bca0c90628117941920c5042ea832418a045,0xe570e280df90dca0d9b0d6c0d3d0d0e0cb80c620c0c0bb60b870b580b290afa0acb0a9c0a6d0a3e0a0f09b9098a095b092c08fd08ce089f0870081a07c4076e071806c2066c061605e705b80589055a050404ae047f0450042103f203c3039403650336030702d802a9027a022401ce01780149011a00eb00bc008d005e002f0000))) else (if page < 11 then (if page < 10 then (0xf907083640b3f20e106c8267e41c20d9064fc83641aa099d906a8324133f20d906a8327e41c20d906aec835c132059f906c835c0b3f20d906b8267641ae0c904cfc83641ae0c9d906b8354133f20d906b8357d81bc0d806b834818c096f606f03601ae0d2063015b781b00d7069031812c056f606f03601ae0d204b015bd81b00d7069031812c056f606f03601ae0c604b015bdc1ae0c704bef835c18e057f706f835c18fee0d7069825f5c1a60c704bfa03701b00d506903100a9b80d806a834818809402a7a03701b00d506902500a9e80d806a834818809402a7a03701b00d506202500a9ea0d50628157c81b40d606a034c184092f206b03501a60c2049014bc81b40d40698308124052f206d03581a60c2049014bcc1ae0d5069ed835c1aa0d3f10708344123e20d10648247841a20c9048f883841a20c9d106682440a3e20d10668247841a20cd048f883841a20cdd10668324123e20d10668327841a20cd064f8834419e091e1068833c123e20e1068833f4419e0c9048f8834419e0c9e1068833c193a20cf0668247c41a20cf066f0834419e0cdd10678334193fe0ef06f833fb81bc0d0067832818c04ede068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04e,0xecc0e9d0e6e0e3f0e100de10db20d830d540d250cf60cc70c980c690c3a0be40b8e0b380ae20a8c0a360a0709d809a9097a094b08f5089f084907f3079d076e071806c2066c061605e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702c80299026a023b020c01dd01ae0158010200ac00560000) else (0xf907883a4153f20f10748327e41d20e5034fc83a41ca0a9f90748394193e20e90728327e41e20e9072fc83a41ce0c9f1074839c193f20f1074839fd01d80e807283101480648003841bc0dc06c03401410007083781b80d80680182000e106f03701b00a00304001c20de06c03401400608003841b80d806802800c1c20d10508187841b20d1050f08374142061e106e8364143c20df0508187841be0dd030f0837c1ba0a1e006f83681ac0ce04f017bf81c00df06d033813c05eff06f833c0bffe0df067827ffc1be0d702fff837c1ae09fdf06b833c0bffe0df06b833ffc1be0db067ff837c1b60d7df06d835c19ffe0e106f817ffc1c20df04ff0837c19e05fe106f833c13ffe0e106f833f841be0d704ff0837c1ae0cfff070837c1b7c20df06d833f801ba0da06a033013805cfc07003741b40d404e0173f01c00dd06d033013805cfc06e83681a80cc04e0173f41ba0cd02efe837419a09ddd06a83340bbfa0dd06a8337f41c20dd02efe83841ba09de106e83340bbfa0e106e8337f41c20dd06af083741aa0cdfd06e836c19bba0db06a8337841ba0db066fd03781b80db06903280b5f20d904c81676419209902cfc8364192099,0xdc00d910d620d330d040cd50ca60c770c480c190bea0b940b3d0ae60a8f0a3809e109b209830954092508f608c70898084207ec07bd078e075f0730070106d206a306740645061605e705b80589055a052b04fc04cd049e044803f2039c0346031702e802b9028a025b022c01fd01ce019f01700141011200e3008d005e002f0000)) else (if page < 12 then (0x3f01f00f507903901a8074fc07a83c81c80d405a01d3d41aa0b503afa83941aa0b5fd07a835416bfa0f507282d7e41ea0b503afc83d41aa075f907a835416bf20f507282d7e41ea0e506afe83e41ea075fd07c83d416bfa0f907a8397d41e60d505afe83d41e60b5f907a83cc16bf20f50798357f41f20f5079fd03d81e80f306902c80e50007883b81d80e806802c2000f107703b01d00d00384001e20ee07603a0160070f107703b01d00d005801c2000f107703b01a00b00384001e20ee07403401600708003c41d80e806802c00e10107883440e3e20e906881c7c41d20d1058c041e20e9038f883b41d20718083c41de0718083c41de0d1f107783a40e3e20ef0748346020f107783b7f81e00ef075039819c06eef06782bc0dffe0ef05781bffc1de0cf037ff83bc19e0afef073833c15ffe0ef07382bffc1de0e7067f783ac19e0afff07783ac15ffe0ef075833fc41de0af037f883bc19e0afff07883bc0dffe0f107782bffc1e20ef067f883bc1ce0aff107783ac15ffe0f107783afe81dc0ec075832815406a8083e41e20e9f807803a41cc0e405401a3c01d20e60720320150068f907483240d3f20e906482a7c41d20c9054fc83c41d2069,0xdee0d980d420d130ce40cb50c860c570c280bf90bca0b9b0b6c0b3d0b0e0adf0ab00a810a520a2309cd0976091f08c80872081b07c4076d073d070e06df06af06800650062005f105c20592053c050d04de04af04800451042203f303c4039503660337030802d902aa027b024c021d01ee01980168011200bc008d005e002f0000) else (0x8083f41f20e18083f41f20f18083fc1820818083fc1e20c18083fc1f20818083fc1f20c18083fc1f20e18083fc1f20f18083fc1fa0c18083fc1fa0f98003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fbfc1ee0df03fff83dc1de07fff07b83bc1bffe0fb07b81fffc1f60f706fc041fe0f7077c001fa0fa07a03b01b80bc8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e7e83e81e80ec06e02f00f90007e83d01d80dc05e01f3f41ea0dd03ec041fa0f503efe03ec1e40ea06d02e80f5fe0fb05d81effc1f60db03dff83ec1d607bff07d83cc0f7fa0fb07582eff41f60eb06dff83f41f60bbff07e83ec1b7fe0fd07d83affc1fa0fb079c001f20f607a03a01700788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f10107c83a41b3f20f50748366020f907a8366020f907a83a7e41ee0e906cc041f20f7074fc83dc1ea0d9f907b83d41d30107c83dc1eb0107f83e41eff00f707903981ac0b603b7f03dc1e40e606b02d80edfe0f7073835ffc1ee0f306bfc83dc1ce0d7ff07c83dc1affe0f907b839fe41ee0f306bff83e41ee0f3,0xec40e940e640e340e040dd40da40d740d440d140ce40c8d0c360bdf0b880b320b030ad40aa50a760a470a1709c00969091208bb0865080e07df07af0759072a06fb06cc069d066e063f061005e105b20583052c04d5047f042803d103a103720342031202e302b302840255022501f5019f0149011a00eb00bc008d005e002f0000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0xef817bba0dcee8173b20d8ec8163ae0d6eb815baa0d4e9834ba6052e88343a2050e7833b9e04ee683339a04ce5832b9604ae4832392048e3831b8e046e283138a044e081037e0bedc82e36e0b6da80d366032d782bb5e02ed482a34e026d0828342020cc80632e016ca82532a014c882431e08ec7803b12088c48022000ff07f03f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1900c70622020fe07e03e01e00e00404041fc0fc07803801800808083e41820818083e41c20818083e41c20c18083e41e20818083e41e20c18083e41e20e18083f41e20c18083f41f20c1,0x17c417ae17981782176c17561740172a171416fe16e816d216bc16a61690167a1664164e16381622160c15f615e015ca15b4159e15881572155c15461530151a150414ee14d814c214ac14961480146a1454143e1428141213fc13e611ee0ff60dfe0c060a0e0816061e0426022e01d701800150012000f000c00090006000300000) else (if page < 15 then (0xcc04581333009800bc804581232009000bc004581030008000bb404580d2d006800bae04580bab805c00b9804580626003000b8b009c8022c02120010005ff83c41c207f0388187f41e20e103e81c40c3f60f107081ec0e2061f106b834c0e2057029f8838419e071030813fc41c20cd038818409bc20cf066818409e04de106683240c204d024e7833419204f0268127c41c20c7038818408fe20cd06381c409a047f106b83140e2057022ff83c415207f03880a7f41c20a903e8184053e20d705481c40ae029ff06482a40fe049014ea832415205502480a7341920a90268124053fa0f104881f40e2011f106f82440e205f008f8833c1220710278047c419a0910388134023c20cb0488184096011f106482440e2049008f083241220610248047341920910268124023c20c5048818408a011f105482440e2029008f8833411e071026803e01080402080ff83fbfe07efe83f3f60fafd81ebf2078fb81dbea0f4fa81d3e20f0f881c3de0eef781bbd20e8f481a3c20e0f08183be0de,0xbf00bce0bac0b8a0b680b460b240b020ae00abe0a9c0a7a0a580a430a2109ff09b6096d092408db08920849080007b7076e072506dc0693064a060105b8056f052604dd0494044b040203b90370032702de0295024c020301ba01a3018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x14609800c4c008c031fc09303f7f01f8027f809303e7e01f0027f009303c7c01e0027e00930387801c0027c0093030700180027ac09302b6a024c0a9a8054009e70138027980930266601300279009302464012002786013c0049810300080013b404980d2d0068013ae04980bab805c01398049806260030013fe04801f8021f809003e0043e01200780087802400e0010e00480180021ac09002b00435012005400867024009c010cc04801300219009002400430c120010900218043001200400085a0240068010ae04800b80214609000848008c0213009000c00424c120010900098043f811607efe03f002ff011607cfc03e002fe0116078f803c002fc0116070f0038002f80116060e0030002f58116056d40458153500a800bce045813b3809c00b,0x929090708e508c308a1087f085d083b081907f707d507b30791076f074d072b070906e706c506a30681066c064a0628060605e405c205a0057e055c052d04fe04cf04a004710442041303e403b5038603640342031302e402b5029302710242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000))) else (if page < 17 then (0x7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034c805a0120069860b401a5a010c069800b402000d3f815c07e0177e02b80f802ef805701e005de00ae03800bb8015c0600176b02b80ac02ed4057015005d9c0ae02700bb3015c04c0176402b809002ec305700bab808602ec0057010005d680ae01a00bbf814607efe03f008ff014607cfc03e008fe0146078f803c008fc0146070f0038008f80146060e0030008f58146056d40518153500a8023ce051813b3809c023cc051813330098023c8051812320090023c3011e0028c08180040011da028c06968034011d7028c05d5c02e011ff02600fc018fc04c01f0031f009803c0063c013007000c7002600c0018d604c0158031a809802a00633813004e00c660260098018c804c01200318609800c4c010c031800980200062d013003400c57026005c018,0xa1309e409b509860957092808f908d708b508860857082807f907ca079b076c073d070e06df06b0068e066c063d060e05ec05ca05a8058605640542052004fe04dc04ba0498047604540432041003ee03cc03aa038803730351032f030d02eb02c902a702780249021a01eb01bc018d015e012f010000d100af008d005e002f0000) else (if page < 18 then (0x7003580c0056fe06a01f80a9f80d403e0153e01a807802a7803500e0054e006a01800a9fc0ce03f013bf019c07c0277c03380f004ef006701c009dc00ce030013b5819c0560276a03380a804efe06601f8099f80cc03e0133e01980780267803300e004ce00660180099a80cc02a01333819804e0267f03200fc048fc06401f0091f00c803c0123c01900700247003200c0048d60640158091a80c802a01233819004e024660320098048fe06181fbf80fc043fc06181f3f00f8043f806181e3e00f0043f006181c3c00e0043e00618183800c0043d6061815b50186054d402a010f3818604ece027010f3018604ccc026010f20186048c8024010ff818007e0207e03000f8040f806001e0081e00c00380103801800600206b03000ac040d406001500819c0c002701033018004c020640300090040c3060010300086040fe05a01f8069f80b403e00d3e016807801a7802d00e0034,0xaaf0a800a510a2209f309c4099509660937090808d908aa087b084c081d07ee07bf079007610732070306d406a506760647061805e905ba058b055c053a051804f604d404b20490046e044c042a040803e603c403a20380035e033c031a02f802d602a702780249021a01eb01bc018d015e012f010000de00bc008d005e002f0000) else (0x41408a0054d80ec03649a243c86239c7222e897e39117e5e06f017a2f11244bb1788971708932e03700b912886a25989443789043312cc4821acb00d802c436210894e1a107c4a70d08430c883f2903480a508081625183c409128ca00d002840a1fbc081fafec3e1123fe83e191818c046f8079be60ee7b81d188f63c05e00f3a21c7f1c37bde86cfb30d4f5219e889e26053009b3c193889624052009326189e242ffbf85d221785812c016ba05ab6a0afc41f07023801d5f08360c0460033f81f807e03e7f03e00fc078fc07c01f00f1fc0f003f01c3f01e007c0387c03c00f0070fe07001f80c1f80e003e0183e01c00780307803800e0060fe06b01f80adf80d603e015be01ac07802b7803580e0056,0x88f086b0847082f081707f207da07b6079107790761073d0718070006db06c3069f067a0655063d0625060105dc05b70593057b0563053f0528050404ed04d604b2048e0477046004490432040e03ea03c603a2038b03740350032c031502f102cd02b6029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 22 then (if page < 20 then (0x9a01d006cd0088037a011006c401a005f005c7007801e3802400f8604393009c3801e1400b02021008802400a00300127207901cbab1d0fa11cb44d73503a80d5cb8e32267e5c71be587199981cc066e34705132f18382cc80e4032704378ef036d896e5a06d016b6d1b1f631acf591a7f4f1a2f4519df3b1984487210308085980c9b930c6e23bc986398e817403ac70625c6c623c48611c4460d11ac680b401a6102fee0c2fcdfc2f4df82f2de82eade42e8dd42df888ee816ec4471102880456f8b5221fb745a787813c01eb5059310eda62c888761c04e0072c915f4433640afb0c02600315f0ace213848124012acc553aa420b,0x7b0078f076e074f0730071f06fe06dd06c806b3069e06890632060e05f605d105ad0588057005580534050f04f704d304bb04960472045a0442042a041203fa03d503b103990374035c03380320030802f002cb02a7028f0277025f0247022f021701f201cd01a90184016c0148012300fe00da00b5009d00790054003000180000) else (if page < 21 then (0x30814409204502181090e085f6075039fd0368137e81b40cbc40da04dfa071036fd03681afd81ac057ec0d604bf3039f581af9c0cfca065b101c80d40660320108045cc0cf9c0cbec0b604bf605f02ddf02d812ef816c0a7ec0ba05bba05b025fd01e8077d80fc077f80f4077c4062029c4052011c405e029ed036de80f6c40632c03600f006002a012003368037680f7d006ed012ca00df404bb405758037d015d6025ab015eb01780ae9404b94052025a404a005be03f00ffe01f007fe02100fdd0108077d0108076100e8036100e80576c0b77603b9f00fce80763405a01d00780380120055b00ed3009d40271a00d,0x78207390724070306e206c106a0067f065e063d061c060705f205dd05c80571055d05490528050704e604c504a40483046204410421040003e003c003ab03960381032a0316030202ef02db02c802b502a1028e027b026802530232021d01fc01dc01bb019b017b015a013a011a00fa00e500d000bb00a6004f003b002700150000) else (0x3041620a9f105882bec415e091c105882bec415e0a9ec05e02c01540a4046768237b417b7a08ded052d28237b41636208dbd058d88297b41575608dbd055d58296c4157d60bb055f582bc157760af055f282d414b6a0a5042d4829410b6a0a9052d9828e94147be09f04bef828413f4209f047d0827c12fba09d046ee828413b7a0a104ed0827412bb40ba04f027012408adb05ddd822f6c13f7609fbb04ecf82774c1276609397049ca824f3413a08dcd04682173412208d9104682172c1171e08bc7053821f1c12e087a704b821f1c11e087a7047821e5c11e087a7044821e5c112087c504a821714112085,0x7620740071e06fc06da06b8066f065a06450630061b060605f105dc05c705b2059d05880573055e05490527050504e304c1049f047d045b04460431040f03ed03cb03a9038703650343032102d802c302ae02990284026f025a02450230021b020601e401c201a0017e016901540132011000ee00cc00aa00880066004400220000))) else (if page < 24 then (if page < 23 then (0x1ca0d8068032418c0c5061028812e0920450122000c105f02d4152040f406c03541a40c405a82640a9e60d3059fd83cc167f60f3069fb83cc167f60f7079fa83cc1a7f60f5079fb83d41e7fa0ed066f6839419be20ed066fe83c41dbe20ed072f683ac19be20ed075fd83ac157de0eb065fd83bc1d7de0ed075f3831c14fee0e7053fb839c18fde0e7053fb83bc1cfd20e7053fb83a41cfde0e9073fa839418bd20e5062fa83a41cbda0e9072f903a81cc0e4061028bcc1d7e60e7eb073f983979c1cbf60db065ed834c197be0db065ef836c1a7f60dd06dee836c197ba0db069ef83741b7a60c3c7061e2830ff417a0b5bd05a8277f41820bdc105e82770417a0b5bd05d82d70417a0bbfb05d82cfc4162091f106082c704162091f105882a6c4152091,0x91d0886083c07d907b7079507730751072f070d06eb06c906a7068506630641061f05fd05db05b90597057505530531050f04ed04cb04a9048704650443042103ff03dd03bb0372035d03480333031e030902e702c502a30281025f023d021b01f901e401cf01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x3e01820be05c02640f006002000d005d820be05e02e015e0a00207f030417009903f01e00c004001f80dc06904042015409a02400a0030010005f007403801b00ce06483181200880280123fc1bc0d706082f817009903f01e00c004001a7f83e41b00d706082f817009903f01e00dc05f02b013c080034ff07c030417c0b804c81e00c004001a4441e007103701b00d00500184001fa0f907403601700b503c64830814409904902281137c07e02000fa06c02e00fc0771b021008802400a0030012000ff07c83d81bc0d806102f81700b505101f80f1f20f507903a81cc0c205a828a980c906282140d805c028013408800cf606f03601800b5050826412a06102c8158081ec0de06c035c19e0c205a828814209904a8248114056be03f01bc0c005f02e016c0b004a024411c08003f01e00d805c02b010006803201700a404c018d806b83081700b5051028013209204882280311006c035c1800b805a82400c2050026810006002900c003bf81820b103f01bc09f7c07e02d010007e03a01700780380120057f83e41bc0c105f02e00fc06f02b013c080034ff07c83781820be05881f80de056027ec035c1840b805a82881400990490228110018d706102881320970490228109b00d705c029c1400990438063601ae0b8050026411e08700c7f83e41ec0f106f02f80fc06ff606f030017c0bc05c02d8144099048823c0fc071037813c0800340197d83c816c0b30510248065fe0c005f810007e037c105c026412207e03c010007e03701a7c83041700b005001f808003f01b80d3f817e0ae03f00fc06f2907002000c205e02c01400416808403a011007803801200500180090302d00e803c01c009002bf41f20c105180d3fc1fa0fb04f027012408ae406a033018a0c2042015409bc80d4066032010804401200500180090303901a80cc064021008ae00f004001fc0e206b02800c3901a80cc06402d010807402200f007002400aa403200d005802a814009a0490047e82f014603901b80a7f81e00be05802bc14602e007f57139f2f135c9b136c6c084029011004802200a004c08084029011004802200a004c08084029011004802200a0048012220f004001c40dc06c02800c2000f107603a019a0c905801c35819c07603701780b0057028013c08c0160076b02400ec06102f015c09e04901780a4040016008eb02400ec05e02c015c0a0046018008002c0110070022220d603b01780b0057023005a20090027813405e020008c001e20e807083341600708802400da050018008002200e,0x1cfa1c7d1c271b9d1b2c1aa21a0b194018c3185f17fb17a5174116ea164515e2156414cd141c12e812511192114910bf10280fab0f140eb10e4e0deb0d880ca30c4d0c040b870b0a0ac10a5d09e1098a094e08f80895081907c2075e06c80657060e05ab0593057b056304ff049b042a03c6036202cb02270176011200bb00640000)) else (if page < 25 then (0x3601700b5057028013206102c815405c018d806b83241840b805a828814009904902280312a03500e805c02b011002a020e006082f81780b804c82400fc07803081780a004d02000e405c0298083e41c00c105f02f017009904801f80c205e028013408003901700a76019e0cd06483181880880244041820b804c81f80f006002000fc06e034ff07002f81600af05502400fa07103601840bc05c028013c07202e014808002200c8003d41d80db06c02f81700b4058027813809003f01e00ec07003081780b204f01a00bc05202000b7f83c81e20ef07303901840a2b003800fa07103081780a004d0105801c006102f01700ae05502800830417e07e01f80dec010007f83e41ea0f007703801b00be05c02d413c09c03f01e00e006102f014009a020ff07d83c81cc0e4061028813c09c049022be41ea0f007002d415c09003881840bc05002680e406002e0148082c20f004802000e206c02800e406002901000440197008803c012008003881b00a003901800a40400110065c01e008003881b00a003901800a4013e00e004001c40dc06c03081780b80500180082c00e003081780ae05502801340416007c83d41c00b504801c40c205e02801340400108883800c205e02e01600a0020ab03580ec05e02c815c0aa04600b70830417009903c010007e03701a4001820b805001e008003f01b80d2000c105e02e014004001f80de6009e04d01f80e406e029c105f826007e03700c5f027813407e03901b80a6000c105f02f017009802000b8031d00e606c03581a00ce06483101840480234402040e10600284132050026810006002981010805202200900440140090035f01f808003e81e809a01df207703981c80d806b830817c0b805b02c015e0a8051028013202e0130062f80f907a83741800b504001e80d804d02077033817c0b005782a813c090045013c05c011c205a8288132095049022810d0007f83ec1e80f207303781b40c205f02e016a0af051027813809204501f8069e80e505e02e016a0b201a61028813e09904b8248114084fc07a03741b40cc05c02d416409c04c8170069e80d505c02d416409901a7a02e016a0b204a00d3081440990490244114089a403200d005702a814009a0490236c03581700b605a828013a099049006002db00d605c02d814009e04c825012401800b6c02e014009f04c822010e018f907a83741b40cc06002d413804d0207902e016c0b5058828813a09904900d0065e40bc05d02e016c0b5052028812809201a00cbec1e80f205e02e016c0b505202881240340194001f20f207503981b00c906102e016a0a203c4001fe0f907883781b00c205f02e016a0a204f027012408a03f01e2000ff07883ac1bc0be04f027012408a03f410204084022010804802200a004801800a004001a980e806c032418c08803601700aa05002681200190007f83ac1bc0be057827813809204501fbfc1f60eb04f027012408a8003fc1f20f207883bc1cc0d806102e016a0b105101e2000c105f02e013206002000d005d0006082f81780b804c818008002e,0x22ee226421cd217620901faa1f471ebc1db01c6f1c0c1b9b1b2a1aee19d4194a187217cd171b169d1606159514f0148c141b13ab133a12d61280123711e2117110e7105c0feb0f940ea20e170d800d1d0c1d0bc70b640acd0a770a2e09d8096708dd085307f0077306e9065205bb0523044a03bf031a027501ea019400e200710000) else (0x14e0a604401e209003881b80d806102f014009e04d02100fc06e02f014808803c012008803801800ab803fc1e20e006c03001700b5050026412007803881b80bc04f0268100072030014806001dfe0f107003601800b805a82400f0076038817809e04d02000bc05202000b7801f80e204f02680fc07203701780a6000ff07803801800b805b02d413209103c01d80e206e02f013c09a04001800a4030016b004001fe0e006c03001700b5050826412207803881780a004d0204001f40f4075830016a07c0205801f20f5070030016a07102f014009a0400106002d413209502a0103c01ac07603881b80d806802f01600ae05002300c002dc207e027813407e03901b80a6200ee07302f816c0af0540288120089028013c06002e01300440180088003fc1f20f107703a01b00c205c02d41600a203c01c3fc1f20f707a83c41da0c205a828b9816c0a80538288112026a483580ec05e02c015c08c016ab035818e07602f01600ae04f00b5202000ff07703601900c005f02e016c09c04c81e00d0057028013408c04001a00c805c008ee06c030817c0b805a82bc1440a004c82481140880170063b817c0af053023805d10048014007e03000f80440194c08003a01b00c606002e016a08803c01b00aa050026812008000c8003fc1f20ee06c03541840be05c02d816a0af051027813809904902280f003401900ba980c503e81b00aa05002681280190007f83e41ea0ee07483241840be05a828813c09c04902280fd0007f83d81dc0eb05f027813809204501fa000ff07c83981c80de06c030817c0b805a82bc14409e04e024811407e03c7f83e41ee0ea07303901840a283015c09e02901300580220079402a00d00300148098022005ab03a01c20c005f02e016a0af05082640fc07803b017809e04001d006002dd00e606c03581a00ce06002e01320940278120080018ff07c83dc1ea0ea06102d41457106b01d80bc05802b811802da00a004882381100108003fc1c20d806782801220608003fc1c20d8068033c140060ab03fc1d00e106b03001700b504c82440f0076030017809e04000c005ae010007803601800b805a81e00e206e03601840a004001800a7e41ea0c005a81f0081fe0f907083601ae0c205f02e016a0a203f01e2ac0ff07883a01c20c005c02d413207803b017809e04000b7c83c41c20c005c02d414009902000a4030011004df02000ff07c83d41dc0e907303901840be05a82880fc07d0360170079f20f10708300132057027811c0816607301d80dc068033815c09e026ff07c83d41d20e1064830817c0bc05c02d41540a2050027813209504902280fc07801d0063e41e20e106303001320480204a01f20f107483000d004001800a404c024008c001c20c005c02d414009903c01c40d20600268100052018a603a01b00c906302200fa06c02a814009a0480065381de0c703701780ae050027803b0409e04d01f80e406e029b00578280132091046021c021820be05e02e01320910204441c008003081780b80500105c41fc0e004802000fe07603701840bc0500268108074029011008003c012008802bd817408403a011007803801200500180092c09504680fe07d03d81b0074030017009004401e00900300156007e03e41c00c105f02e016a0a004c82000c205e02801340800340170063e41aa0bc05c02d414809901a7a03541780b805a8290132034,0x267d253c2415232322a6218c20b3204f1fb71f6e1ebd1e5a1d741cc21c521bfc1b981b271a00194218f9189517bc16a21631156514da13e71384132012bc11c9111810b5105110080fa40f400e5a0d8e0d450cae0bef0b4b0a6509f50984085e07fb076306a405ff058e053804d5047f041b030e028501b900c600630000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1662 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7712 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x5000000000000001000000020000000000000000000000010000000250024001a0048080820440065400
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7713 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7713 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7713 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7713 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7713 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7713 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7713 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7713 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7713 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7713 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7713 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7713 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7713 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7713 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7713 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7713 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7713 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7713 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7713 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7713 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7713 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7713 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7713 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7713 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7713 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 62, refAt (1600+i.val)<7713 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1662) : refAt i<7713 ∧ rawSeed i=rootMask (refAt i) := by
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

theorem seedOk (f : Nat → Bool) (h : ∀ j<7713, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1662) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7713, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1662
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd100c0813540842042305e180eb407850b8581c780e14073a0855052581f541052088b03bb83094112e0133044d821bc19e60cf102d88086c04420289016b8333c11260b85068782f240c5a088d03038066c112a0c39805f80602170b01b300998226c047a062903038225403260b8485e4c29d4112e089b0445820a41a1e02630313818b405fe057702b881804113a0b3b05e3c18cc19dd0b85853a8226c0476023d012f8189c0c5205f302f38181c113a018101618034414720cd083a2c0234010a008706228312419260091044d8339c112e013306848227c177e07770045821bc1116082903ea8020c0112005f00498023c0f5a0a4904fe82e1410aa0745044c819c415fa05990671815f40afe056d044680034178e0031001b80154003e0cd7066f80f0a178f089b02be82234001a057302b681604113e06710524804cc111608290036803e4031a02d1064d8340414660a37044a8181c0c5a05ef02f38224c19f6089c83a2c21540f5a09fd044d8225c02660d09044f821bc1116082905e3819c415fa059905eb801540e8a08950303818a40c5a057f02b6815cc0bbe0c3883a2c20a40eee07d50445821540b320cd705f5822340f5a000f044d819c41a420afd05248349c017e00ed007c8063c006e0181000f8181c0e8a03c3031482f241a570b4901d642f5e10aa0afd044d819c40f5a09fd05248225c02660d09068582f5c0afa088d0006800c4031a0211007c833b4030e0d298316831c60c0e089485ebc29d410aa07ad04fe8225c0266089b0445820a40c4e062902ef817b40bde05e703028224c113a0b3b00d982b5418e10bc7853a81eb41492089b044b804cc1a12089f041381f4c0eea07770444821bc1116082903ea8344c178e067703368184c1a32089d050d806e4195a02630139809dc051202d901058349c112a0bcd05eb8003c17d6001904468066c112605ef031580edc1982006b04f4828cc014e02c70527802921a4f07770445820a40faa019300cb8224c111a03550692c2fac06f10cad842a8226c0eee088b041481f540476023d0446818ac17d605df02f68335c0b520d1e85e3c21540f5a089f044d81ddc1116082903ea83484195a0895030382f3417ca0629031682fac076e054702a1817b40b120b4505a483354003e0bc7019a432b61a420a7503d682924112e0133044d83494111a000d005f8065c01da018f013e8060404c60607017f832b40c590d25853a821540f5a0a49044b804cc113607770445820a40faa0beb05e680de406f60cd701aa80d440b6205a902d68168c11260a7f0657806cc03260a91014280a240302020b005f80bfc17ee089d02bb8179c16760d238300818b21a430855044d81ddc1116082903ea808ec047a088d0313818a417d605df02f68181419ae0d1f82d182cea1a2707ad05248226c112e01330684821bc00aa0d1906858343c0c5a0607044a821bc112e0133044d834240f5a0055068c8342c13fa0a4903bb8222c105207d506898003c17d6003104468347601f20d1b805f8065c01d90d19853a81eb413fa0a49044b819dc0cda089d062f831aa1a27089703d6801541492089b00998342410de082903ea8342c1a1e062d03008345c0c0e035506898224a1a2f0c2701be80f4406d20d15855580e9a1a270a7504fe804cc03260c570108808840512003500c083446024602688687c29d4112e05e706768227405120d0d817f8098a1a1707ad04fe829241136023d00328189c00620211067642e1619ce008d06498227c177e008b043783124188a00870042802240122005f00498023c170e0b848684c13b40a0204f9028282254111a0893005f8342a19eb07d504148222c0eee0c25044c8225c0266089f044d8342417b20cf501bc82254111a0355005f8065c11260d0b80c0802ac031e00f10032803ca1a13089b044f822640ce207770445820a40faa039d01c280e3c18220cf90684822540c0e06290316815b40ae605df059d8164419910d0984468226c113e089903388225c026607d303ba802fc032e0d05010c808841a02018100328181c1846062d0683c17bc11250d0581048080c039601bb00d680c0c060f0307050442e16112e0133044d81eb4170a04ed0280813e40a0a089504468224c017e000d00558340e03020cfd80c7803c2170b07ad000d827f41136089f044c819c4148e0897009981ddc1116082903ea82e1400aa0cf5044680034006e006d007c8063405a20cfd0680c19c4017e01970076806040b020cff8303818a219eb067105f5815f4179a037901bd8189c0c520c2101a88177c0bda0605053f82cec06be0a6905ae81644180e0c1102ea8338c092e0ad902a882cac0b1d0b8583d68226c113e067105238225c1116082905c2801b405a20cf5067ec22540c0e06290316816040ada0573064d8177c0bde05e7059d828cc146e0893044e8164419f701b30652433d60f5a0b8501088226c0ce2089700998315c112605ef0313818b40afa060705c582232170f0a4706498023419ce089700998227c177e0091044d8022c10de0c4906228021c010a008900498023c049e0cf505c381d6c09da0501027c81414112a088d067d8224a0eb707d504148222c0eee0c25044d8227c0ce20897009981d6c17b20c2101bc80dec112a035501a88224c14fe019301af8304419f2088d067dc08ec017e0b7b866e8308a0eb7089b044f819c414ea089703bb8222c105207d501c280e3c19e20c110144833e4111a023b013680bfc113a0b1902f382d8c0e970baf03294061e111a0133005f8065c01e60c2300c3806040e96089303ad817bc16f50cf98584819c40966057d0313818a40bbe05ed03028197416760cf785ae8175a170f0cf505238324c011a0ce7044b804cc113e0091044d8209c0fa6077504448022c10de0c4906228021c010a0093004781eb413fa001b067d833dc09da0501028282254111a000d005f82e1c006d0cf783d68006c049e0a47044b833dc00aa0cf8867dc006c13fa024f053a8026c02660273013f80a0419f5) (ReplayFast.packedGroup 3 0x26180448017c0126008f053a8292c170e0855013082f6419ae0379044a816c40b3203550693833cc1126067700d981d6e04ce042181448082a04c3085505258226c112e013306848227c0eee086f0445820a40faa038501c7810840ce2059903ad8304419e20261067c8086404420187044a8181c0c52062d0335815b40ae604d582ef8318a0843039d042a82bec14960a7503ea820a41116077706128226c112e013306848227c10de0b85033b819b40c26089d00dc831ac04360221014480b5c04ce026302d8808ec047a00690446818ac0bbe05ed02f7817cc112602c3051c8290c181604d5044a8108408460b3b01d682f0e15aa03c6826ac2154113e05b1057d820a40326))
def a0 : List (Nat × Nat) := [(195,0x5582900f907883601900c005a82640ec07103401840bc0570278134080016), (304,0x3fc1f20e006c03081800be05a8288132092048822811007e03c01d80e206102f014009e04d02000fc07203701a00c8052016), (387,0x6040b403a00f007002400a), (528,0xb8838010006102f01700b0050), (618,0xff07d83e41ea0e6072030816a0a204f027012408a), (930,0x4801f809e04d01f80e406e029), (933,0x4001fe0fd07a03b017809e04e024811407c), (941,0x78038010007103701b00c205e02e01600a0030), (1469,0xd606401d80d005e02c015c0aa050026812408c016), (1505,0x3b81d60be05802bc14c02e), (1507,0x10007f83f41e80eb06002d40f8040), (1508,0x5c02000ff07803801b00c906002e016a07803881a00bc0500268100060020), (1515,0xff07883801800be05c02d413209003c01d80e205e027813408003901700a4040016), (1564,0x15606b01d80bc05802b813c092016), (1592,0x1fe0f907b83000ac040), (1622,0x7f83d81b00c005f02e016a0a004c81e00e206902000b8052018), (1658,0x3801b00c005f02e016c0b504c82440fc07803b01c00bc04f02681000740390148078030016), (1659,0x4001e20ee07583a01a00b0), (1660,0x7f83e41e20df06c03241840b805a8288122078), (1662,0xab83200b00500248118088008), (1663,0x8003fc1f20e806c035c170078), (1665,0x6b03200ec05e02c015c0a0049023011002c008), (1666,0x16008003800fc07803801840bc058028013408003a010007802400a), (1667,0x1f20f506002d40a8040), (1668,0xf906c830013207602f014009e04d02000e4052016), (1669,0x10007003601800b805a82400f007103481780a004d02000e4052020), (1670,0x17007801f40e206c03401840a0030), (1672,0x2e00f003881b00d0050027811c06000f), (1673,0x1fe0f007003001700b6050826412007803b01c40bc04f026810007203401900a4030016), (1674,0x3801800bb0508278120020), (1675,0x3d01e40e006c03001700b605a828814209904a024812008801a00c8040018), (1676,0x4041fe0f9078038018009003881780a004d02000e4052020), (1677,0x14806401a00c2057028013c092008), (1678,0x11106401a00c2057028013c092008), (1679,0x7f83c81de0e6072030815e0a2), (1680,0x8003fc1b00c005f02e016a0a004c81e00e206902000b8052018), (1681,0x8003fc1f20f40798360170078), (1682,0x3601920c205c028814009904a0248114018), (1683,0x3601800b805a828013206102c815c080018), (1684,0x2000ff07c83d01b00c005c01e00ac040), (1685,0x3a416c0a8053828810c026)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ad009b81ddc0faa05950346822341432062702c0815fc0ada057302e08180c16e6089506138328c06aa089300ca82dea14330afd02ef817b40c2e059302e981d8615c20b5d01e38198616a20b3a82cac226c1132068503d6804dc13fa0a49042a81ddc10de088b041480e84071205950313816040afa057f02b6815cc111a000d0018803e40b82060305b982254184e0ca301aa8318a0b830afd059d8164c15aa011e82cac2bf40d0a05df02f68185c0b2605cd02e98126c15c20c3482c9c164c0b2a0b3a8298c2bf40b320ce302bf815b40ae6011f056a8145e167605df06914047e078a03c7054580eb201fb089b03d6804dc1a120a490437803f40d0a011f0653819840a2e06290316808f40afa0756828bc21bc113607ad065381a1404960a75009b827f41492085503bb8222c105207d50346822340476075703138171c0afe05c102b6816ec0ae60cd7028b809b404e60ce4828bc1ddc10de088b041481f5405f202f502b181584113a0517059082c64170a0653030782cec0a62063a83abc223404960a7503d6804dc13fa05ef02f38224c113a02f50136809cc04fa027f050c800da0d1b0beb02be82e1c16d606268330c226c0d0a024b053a80b8c05ba07610690809b4050a02d90654813540b8e062d0269c19840ac5011f844d81a14049607ad009b834241492086f01d081a3409a6088d02be8047c0c5104d38342829d40f5a09fd0524808ec001a0031008c809cc04da02f5044e82c640bce0b630325814440a2605190449812be01560110808fc0e8411360685053a81eb41492057d03138177c0bde05e704498227405ea01c30257809b404e6027901788047a095f057d0257820a40eee07d5044582fac0d0a0a7503d6827f41492023b0032832740876003105a7802f40232060f00888134c0eae046902b341a3607120393044d81a1404960a75042a81ddc10de088b041481f5405c602dd02cc8333c1126068d0314818b4047a04d503a8c0b6404d9068d83b08092c14ea089b030381984112a0ca303468223404760195065c809b20d1b089b0342812bc0afa05670313832a405aa0c36807ec092c14ea089b03d6804dc1a1209fd05248209c0fa607750444821bc01fa0673033f81a34113a02670138809cc04ee0279013e809fc051a02f1017580a94054e011f002e81d440c56023d067382234001a0037000c828641126035501bc80edc1982006b04f48288c04460a630533833ce0182022e8673c08f404960a49041381f4c0eea077704448222c105207d505f5816140ae20bcd06608225419860ca104f48011c00e20223032d8288c14c50751853a81eb4026e0a4903468099c04fe027d0139819fc113a067304fe81ddc10de088b041481f540c3607510446808ec001a0037050c8224c06aa037901bf8309c150a0b73061fc0f4414fe0b0f059cc2b3c07bd0a1980e1802ac17f10751842a81ddc1116082903ea82fac19ae037901bd82e1c1696035501a882ccc16720893053f816d403860a91024a8302c088e0751005581042023f0a7503d6827f41492082703e981dd407420c3f00188011c00e20061032d403f604960a75044d81eb4026e0d0904fe829240eee086f0445820a40faa00fd0143801740c4e062d011e82d1c04d20273013b809f404fe0285008f8223414320bcd01bc8225406aa00bf0631c308c11250a1983d6804dc149209fd044680034006e0019001882d1c047a0a75041381f4c0eea088901db833040b1209e9059982d0400b6060f066f802ac18c60a1905fc4337e1126035501bf8336609a204c685fcc04dc13fa011703aac047401dd011f842a81ddc1116082903ea82fac19ae0bcd01bc82e1c112a0355059c8224c0b6a0495023f8158c1a4e01b303aa80604023e0112802ec092c14ea07ad009b827f41492082703e981dd40eee08890445820a40faa05ef02f98179c1126089d017a8070c04ce026f0138809cc04fa02d9026a80b0c05520a33052882824008e005d063182f3406f2089501ab80d44198609e9000482fe218c707ad04fe829240eee088b041481f54001e0beb00188223400ae023b05d1c066c17450b87866b82f341696060e8143c29d40f5a09fd05248226c104e07d303ba81ddc10de088b041481f540742039301c480a1c0c4e062d011e82d1c04d20273013c80bc4187e00310023801c4001a00610446815dc0cb6089d05c282cec19de0639831c818ee0c760ab485c2c2c6416e20b73032982d5e15da03e083a2c2d5c19dd065b817a8321c05d5028781d0829d40f5a09fd05248209c0fa6077502f38227405ea02670139809e405b20c3f001881354008e007100308321a01fb024b053a81eb4026e0a49042a8226c0eee086f0445820a40faa02e3016e8099c04e60279013e809fc050e02d9026a8189c0c5a0607032f82254047a00fd066b83084001e0beb066c802fc111900fd844d8181c112a07ad009b827f4149203a101c980e24187e0031001a8011c00e2006700068003c00c2001f007e413560bde05f302f38224c113a01c30166403f6111a0855044d8209c0fa6077503bb821bc1116082903ea818040c0a065b032f8333c19aa089301d682a4c19a20577030b82cec14d20ad5067780f1400de01c3057182b9415d20a3f01f08163c14a203d1007e82824156601a980aa806a204c3009100468324c113607770045821bc1116082903ea83124188a008700428020c0112009300478227c177e0ce7044b804cc1a12074506128098411320671058482e1410aa05990671816040ada0573066b8227c10aa0599044d819c4112e013303bb821bc1116082903ea80e74070a038f0608833e4111a0ccf0449806cc033600ab01048086401e600bf044a8181c0c5a04d5033542e1604c20745004680214010e0c4506248324c0122089b06738225c02660d09044f82efc0116086f00448024c011e009b004a833d204c30c4900468324c0faa0829044581ddc0e8a0c2500428021c188a0091044d8339c112e013306848227c177e008b04378020c04c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd0905248209c0fa60775044482f5c1a160c8b013640176112e02f90125829d4113607ad009b834241492077704378222c105207d5013380a2400ba0531034682fac111a0a8b044980d54193b037f061382a1414fe0acf0631c2a0407be0c37826382dee161e0b2185bc80f42151701b300cd8082a0d1b089703bb8222c105207d505e680de4112a035506938224c0b2b01b30105414c614ea024b044b80be40f5a013705248099c104e07d303ba8222400aa0d1306454017614ea024b044b80be40f5a013705248099c05120ced002a8017201fb089b03d6804dc1a12085504378222c105200fd044c81a140a6206290316815fc0ada057302ef817020a6308290445821bc11360855044c81a140a62) (ReplayFast.packedGroup 0 0x298c1eb4026e))))
def a1 : List (Nat × Nat) := [(46,0x7803801800b805b026412007f03c01d80e205e027813408003a01c80d00640290130078030016), (126,0xe106002f81700b604c82400fe07803b017809e04d02000fc07403901a00c805c0290130078030016), (143,0x3b81cc0be05b02c015e0aa054028805c026), (212,0x15a06d01e80bc05c02d815c0aa04a), (304,0x1f809e04d01f80e406e029), (323,0x10007f03c01c20d806002e014209904801fc0f007603881b80bc050026810007403901a00b805201e), (599,0x14c06601b00b8055028013409200c), (617,0x10007f83dc1c20d806802800fe060), (618,0x2f80f907a830016a08003d01b009a040), (651,0x8003fc1f20ea07303901b00c205c02d4144078), (664,0x10007c83c41c00c005f02e016a09904802000fe07803b01c40dc06c030817809e04d02000e807202e014808003c016), (713,0x3c81e20ef072030815e0a2), (714,0x16007002000c205e02c01540a004d), (736,0x7903c41cc0e406102f816c0af054028805c026), (796,0x3f41f60eb04f027012408a), (797,0x7e83ec1d60da04f027012408a), (813,0x17e09604a82340fe03f81f40ec07103701b00bc03a01800b804802200f004801800a), (816,0x3dc1e40ea072030814e0a2), (838,0x5801c00d806002e016a0a004c822010005e0280134080018), (930,0x8003d01de0eb06002d40f8040), (936,0xbe82000e206e03601a00a0030), (938,0x2900c8034014009e04b024811001e008), (939,0x1f20f5064030016a09003f81c40d004f0268100060008), (944,0x7b83c81e20ee07683901840be05802bc14402e), (1292,0x8003e41ee0f5078830817c0b505782880e002e), (1349,0x16007002000c205e02a814009a049), (1424,0x34c1740b60598288124032), (1436,0x3d01780b805a825010a034), (1451,0x3d01da0bc05c02d4164034), (1469,0x6982f416c0b50598288124032), (1474,0x10007e83dc1e80f305c02d40f8034), (1475,0x3f81ee0f206c030817c0b805b02d415e0a2050026412408a04401d805c018), (1489,0x14806401a00c20550280134092008), (1532,0x14c0a403200d806802e013c09a049022004401e008), (1563,0xf406c03541880bd05b02d41660a204a02480a8032), (1567,0x1e80f206102e016c0b505982881280920450218068032), (1585,0x7a03601aa0b805b02d41660a405102501240890428150068032), (1614,0x1e80d806a83081700b605a828814009904a024811408902a00d0064018), (1644,0xf707a03601ae0d5062025c128054), (1647,0xf707a03601ae0c406002e016a0a004c8150080018), (1651,0x2fc16609604a020c0fe07c83a41b00c906002e016a0a004c81fc0fa07603901c40d806a02f013c08003a01700a404c01e00c005802200c), (1657,0x16607301d80dc068033813c092026)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3a867ac179c0bde05ed02ef8292c14ea09fd013082d8411e2091b03cc823ec03660c49059d8169c0c0a0be503148150c19960905046a8315c19db000d0674c084400610c9382f3817bc0bda05df00468024c013e0b1101f98022c01220c4d01c380e44073e0c4f0525829d400ba0bfb03c681ef411d608f50486827f403860b61062482cec0b4e060505f2818a40a86023d0665823fc189708cf0006802ac032a01868624c2ba415b20a690603816840b1e0c45822a8113402250b6185258046404fe0031001a801940b7b00790134412ce013e005d00418022401220093004780234011607ff040181f24101e081d03d182c440cea0c4b01f982b8c15d20227040a8015404c2081b02f38194c081b03e10201c18dc0c6203d08130c051c13fa0a4b053a831ac05fe0c5e8113c1e8c028e09fd040e819d410060b1103e481dac14960a75029980e94072e038d007e8047409e604ff027d820441016021d8055808ec001a01878018804ce01f200ea808ec1e8c103a07c90401820240ffe0a4b05f2818040c0a0b3b02f68189c07c2023d02bb80f4410160b0b00068199c0062025305f7403f6180e00b982d08199a00bb008700428020c01120091002f8024c011e008d00458311418920c9303ea820a41116086f03bb8226c04c200a3005080274012e0855002e8309415f600fd009b8225c02660d0900c3802e419ae037901bd80d4414fe031d054780f2415be034d0648816f417f100b9844b804cc0faa0829044581ddc184a0855044d821bc073a02270338816340d12067d044e806e4040a0211010c8086c043a0221016b80bbc0172062b008e8180c16e60895061380d541126019300c0802fc01a2088d0192c12cc0879011d80dc829e402660855057d8209c0fa6077503bb8222410de088b041481f54023a04030446832a419a20a65056882d840ad60325019d81742064b00b10532829e415f6025902ce816f405d602a5015480a9c081a01110500827fc06920a09019280894025200c105314103615f60a9b020680d2419bb031d053f4334615f6059302db80cee067603c48654c2b6c15ba0ad30645c0f4407c10403857d812cc0b6e0a65056882d840ad604030202829fc14020761818e80d220b6f059303b081742023b0133042a8222c10520a4904fe8322c0b6e0593053282b440ad604050446800340162003b00888045c080e011d04498066c01e10405820280fe4022100b9844e829e415f6082703e981dd41112088b04148177c0bda05ef02f9813540b260893016180a94055202a7051c8294414120225005c81744096604ab02578223201730b5d05b282cec02220a67005c8298a19170afb05ecc0d14067a072b82e882b8407890227844b804cc10aa089b04378222c105205310313818b40afa057f02b6815cc111a05c1030182dcc112a0c2700cb802fc06aa018104498088418ad0187844d81f541052088b03bb82154026e0897009983424184a018701ce8335c0b3205bf02dd8189c0c5205df05c34061e112e02f901258292c14ea0133044d8209c0fa6077504448061c0ce2067d044e831ac042e02890177809b405d602370031808cc054a02a901538298c044a02270504827fc0cb501878525829d41136089700998342410aa088b041481cac0c4e062d011e815f40afe056d02b9809b40b82027d01428180c030e08948395c292c14ea0897042a8226c1116082902ef817b40bde05f302f3833b41126089d010d80a2405ae01b3013680b0c0b02023b0034828e40c520cd105a781702096b0afb019e81cac096a06270316815b40b760573065480f12096b05df02f68164c0b820cd502b6812c616a20628809bc2bec184a04fd01cd812d406f2037b01a8829fc063a0a8f01a6804d615be03c8807ec1f541052088b03bb8309410de0899053a804d41496024b0684803f4112e02f9013380a240d1a039d0102833b418d601bd00d98227411260b1901aa80f7c184e04c90090c2bb416f20bc10326403f611320a4b042a82bec0faa0829044581ddc184a039b05ec80de406f6089501aa80d4411260a7f018e82a3c07920adf01a6812c4111a023b005f8065419d1005d842a8226c0eee086f0445820a40faa07ad0524827f4026e0d09007e8225c00ba089905fc819c40b1a0689033e8227414f201b90645818ac02420055067a82234001a0cdd044980d54187f0c2705b98309c06fe0b870542830fa19bb013704fe8337219eb089703bb8222c105207d505f582f3406f2037b03468225406aa0351010d808841a4e0893053f8060415220ce5805f8302a0243089700dc829e410aa0899057e81eb4026e09fd05248209c0fa6077504448081404220217010d80bbc0062003500068018400120005000f8223413d2004700388321c05d60259009080f1402260ae10251817421917089703d6804dc13fa0a49042a81ddc1116082903ea8177c0bda05ef02c98224c19160055066b8003c17d6088d066ec2a2c033600ab010880864043600f1008b832e6023a00368645c20a41116085502c98225c0f5a013704fe82924040a0211010d800c4006a006700068003c003e05c104468302c16a70b53066a42fe611320855044d8222c105205310313818b40b02057d02bf815b40ae6088d02e0800340c060895005f8065c0eaf0cdd0076414c60bbe05ed050c818a40afe056d02e040176112e089b03d6804dc1a1209fd052482154104e07d303ba81ddc1112086f0445820a40faa0a75012580be400ba05310338816fc0b1a067d044e806e41916005503ab8335c0c56000f05f5822340476026d0139809f404fe02850144800dc030e0bf905458225401620cde8645c0be414ea09fd0524808141916021101368019400610531842a82bf4112e089b03d6804dc1a12086f0445820a40a62005503ab8189c0c5a057f02b6816ec0ae6011f0654c170415b60add05ebc2dcc07c1075783d68292410aa07770445820a40faa05df02f68164c19ae000f05f582234047607568298c225c05f2024b053a814c41135) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41d059d80c2c14d205a102c7811ec01f90c4b83de827f418950c5580458024c1622008d004f80fcc15c60cf5025980244189a039f06278179c1a1e0c55045a8230404c207b08687c179c0bbe008b004982c44011a009f01f982b8c19ea04b3004883134073e0c4f0525829d400ba008300448140406ea061901f180f4416160d090685831ac05fe026101448098c047607b28685c23c41a02091a8684c313c17f608eb0680c19a40916066a867ac2a84154a03e2862ac179c0be605ef02f68177c011a0093004f82c4407e604b3004580244189a038701c880e7c189e0a4b053a8017419260cf503b281f1418aa07b703dc81f0c04360289016b806cc05fe02630161808f4147206290624833ee0c0a) (ReplayFast.packedGroup 0 0x23dc0e7c189e005d05fd823ac11ea0607047f8312c0aee))))
def a2 : List (Nat × Nat) := [(46,0x9e04d01f80e406e029), (92,0x8003fc1f40eb06f033c17c07e), (126,0x4001fe0eb06f033c17c09e04e024811407e), (142,0x10007c83c01d40de06c02f81780b805b029013009003f01e00e206c02800d006402f014808003000c), (144,0x7e83d01b80d305e02d81660a505102480f8032), (153,0x8883200d00580280124088008), (154,0x2f81600af053023811a02e), (155,0x3e41e20e106102f81700b50578288132092048822805c018), (195,0x6402400d005802801240880300100044018008), (270,0xc804801c40b00550280134092030014808002200c), (275,0xf9078038419e0c105f02e016c0a4050826012007e03c01c409a03401900bc052018), (304,0x78038012007d03881840bc04d01c80a4040011), (402,0x7883a01b00c90630244110048), (413,0xee06882f81600af055028412202e), (513,0x7f83f41f60b60598288124032), (514,0x14c072832418a06c02e014009a00c), (518,0xff07e83ec1e80bc05c02d816a0a40510248068032), (573,0x8003e81f20f707903b01d20e606a03081820be05c02a814c0a2050827813809904b024812008a044021c0fc07803401800a004d02000fc07203701a00c0052006), (600,0x8003e41d00e706c02e014e078), (601,0x1f20f0060826012007e038817809a03f01c80dc05e029), (602,0x8003e41e20d806102f81700b605a82bc1440a104881e00e203401700a404c011), (664,0x8003e41ea0f106c030817c0b805b02d415e0a203c01c005c026), (731,0xf707903c41d00e4068030817c0b005782880e002e), (734,0x2e00f003881b00d005001f80c005e00f), (917,0x1e20ee074034017c0b005782380e002e), (939,0x6b03200ec06802f01600ae050024811802c008), (944,0x6802c015e091046022010e010), (1449,0x3b81ce0c705f02bc11c02e), (1456,0x14d07802400e206c02800fc07202f014808002200c), (1515,0x7b83d01e60bc05c02d4148034), (1516,0x3c41dc0e805f02c015e0a104881c005c011), (1532,0x8003601800be05c02d816a07803b01c00c205e028013c08002e014809802c011), (1567,0xfe07b83d01b00c205f02e016c0b5057828814009904a024811407601a00c805c018), (1570,0x14c075833c19606c02e014009a00c), (1572,0x2980ff075833c16209e04e024811406c02e014009a00c), (1573,0x700320120068030015c0aa05002680c0052020), (1578,0x2000f907a83c01820b505102400fc07102f014009a03f01c80dc05e029), (1605,0x7a03c81780ba05c02d816a0a40510248068032), (1609,0x2000f907a83c01b00c206082d414409904902400fc071030014009a03f01c80dc05e029), (1620,0x3d01e40b805b02d415e0ab0510248068032), (1628,0x220090028013c0960470180044018008), (1640,0x1ee0f207883a01c80c205f02bc1540a205082440e002e), (1646,0x6102bc144092048823c114084), (1650,0x5301d00d8064831811006c02e015c0aa050027813408e00c), (1652,0xb082400a00300100044018008), (1654,0x1610480140092030014808002200c), (1658,0x1780b805a8290126034), (1661,0x7f83e41ee0f207503901840a2), (1664,0x4001fe0fa07b033c17c07e), (1668,0x4001f40f606082f817009903f01e00c004e02000fc06e034), (1669,0x8003f01f40f605f01f80f804e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5503e2827f416c208f3046281e741186084f03fc81e6c10a20a4b050f817bc0be605e7047e8246c036602ff0689808040a0a018900cd8241c11ae0545020c82fac1816023d0131809cc04ee02d9001883304059a000504f48296c03de01ec8278c2b8c19ea0c550525829d417ea03e101ef82b2406ae035501ba8189c0c5a023d05a38181c0c0203d1055882c2c09e207b103db81ee40f76054d00d98062401fa0667059d8094c0aee026903d9809f405060d398055834de184608b180be805c209e3060105a3808f415d20c550525829d413fa04f103298230411e2054d007e8199c1676025302bb809a411aa0273063b413c614ea0c5504fe82d840c020607011e8292c05fe01b901318344c04e60201001880624001a08b10278815dc11990bf58571833d40bbe05ed05fa81e9c0f62076503db815341a6300fd059d833b60b4e0c9383028199217eb05e702f782b8c18aa0a7504fe82fd41592084d041b820ec07c602ff00dc8153406ea036d0689808040312019b041e820bc0c0e0c79820c8136217eb09fd02f38177c15c60cf5062a829d417ea050501ba8186407c603d105858342c05fe01b906898080217eb09fd02f3817bc18aa0a7505fa82c74163e08ab0457823040a9a01b3017f8344c04020189062bc22c418970607027042fd60bce05ed02ef82fd40f3208f102a6803f419f60be485fac29d418aa09fd05b0817b40bbe02ff00dc8344c04020189027882f940a92054d0474413c60c0a0607059d823a40f120c48823dc022c01260b1100468027c07e60ae3067a80244033a0c4f062a83134070e039101cf8292c0132005d05fd821040f1a08b504758153417ea00fd047f811ec07be035501ba823d417ca0627030281804047a0b3b02bb8312a08f7009f0045802340126009100ce8313c0f1a0b1101f982b8c19ea005d047583134070e0bfb01c8802640a9a00fd045a8210418aa05df02f68324c167606190113c169c0cc9019d80468024c16220d2f004580244189a0099002e8020c0112008f03ff81f24101e0c47040e81e8c1002054d01f982b8c044e0815002a8067407c203df055b80ea4155a03d1030082ddc0cd1019d840a81e8c028e09fd040e820240ffe0a7502f78179c1022081b00d980bfc1a26020100c480674102603e7830382f920133009300468022c09e20099023d80f9c01360c56804cc13c40126008d00458025401320c57848a8220410ce06750588834ba01330095004c813c40122009300478023401160d310345819d418aa081d04878221c16220c788278c024400be0093004780234011609190441820640f82091101f482fc416220c4f04fe8051c14ea0c570180819bc18f20d13048b806e404c2020b01cf80fd415c60aff00cc833b41a6e0c81047c4066609e201990481434de12220147048b806e404160a750524822f40fe60795040c8212419da08f901ae817ec06f2000f05f58234c04760263013b80b641a6b006b0682c28cc05850ced845e81fcc0f2a0819042482a2c032608d3063e8240a18af00910488829d40f82014704fe829240116008d00498023c10320c4f044182c44123203e905f88017411de08bd03f981e5410920c4d01f9834bc073e039101c382ba410d2026105b08245c175e06530327817dc0bc205f500de823e418920b3b02d3819ac0cce0b4f03068150412060529062b8118408c60211024283196003a0034823dc0174010e008500448024400be0093004780234011603e703f781efc108a08ed040b8245411020791045c8292413fa0c4f01f4819d41622090905be80fcc189a0d2f00a282b8c073e039101c38219c19da047b01ef8189c0c5a035501a880db406e60b470303823dc14fe03af0480827b418ae0193010880884006a0181000e810b40615047b83df82424028a09fd048a8177c0bda05ef02f38319411ee0913053c811ea19db07bf04848051413fa0a4903f681e3c0a0205050468833b41a090c6583df82424028a09fd0524822e40f220915042281fbc17ca062902458332c18ca0ced0468431de001a0030823dc2424036608b903c8821140fde0605030382cec12020c49010d8315a07cf00930047802340116047b069881a2c0cea0c55040e8243c110e086d058880f9c18ed0d3180488024c011e008d0045831341a62080303d58214c189e039f0621809841a5e0d33858a822121a63008b00468024c01220c4d05258023c16220bb1062780e7c07220387062a8310c1a5e086d03e681ea40ede0c6101f48098407e6086b057481d2a1a5f03e702594310e180603e905fd42ec6188e0c428259c2be407e5047b853a802440126008f00468022c013e04b306278315408f60675034081a3c18e6088703e28246c162209fd00dc80984073e03f505718344c0416050505d8834b6190608fc8689c292c0422028901318099c00ca0d0f803c800da176308c503fd81e7410a20a8b01058235c03260beb05e68241a08f7008b00468024c012204b3062783154013e0a75002e8020c01120c4d01cf80e44070e0bb1023d821cc0ee607d1043f821e4110e07ab04fe8098416c20885058a82ebc07e60ad905748194c0c9e05db02f2806f407a60c4901f282cec156a05a70302815040cc90bb183d382ec4109a02610420431560286014703de411ee01160093058880234013e03f30571833d415d204b3004883134073e0c4f00418022418aa03e101ef80dd40c5a0b7301e882c2c08f608b503d8809840ca608c0823dc022c0126008d004f82c4407e60ae3062a80f8401060cf5004480244189a04b301ef80dd40c5a0b7301e882c2c15620627011e80dcc06da035101aa82ba4070e039101cf8313c14960a75002e829fc08f60d0f03e281ee40c0e07bb062b80a2404c602ff032981f0a1a1f0b4705748292c14ea09fd013082d840ca608f1048d823ec0c0e01b304828312418ae0b3b0108815dc0062000d046a411ee13da008d05be8022401260b1101f982be400be0b4701d78022c15c60cf5057482b6401220c4d01c380e4408f5) (ReplayFast.packedGroup 3 0x19d8041802240122009300468022c189a0d2f00ce8313c073e039101c38315406e6085f04368208410b207cd03d481dbc0a9a03e904fe803f407e60ae30676811ec07c203df01ba8189c0c5a023d030082cec07a2057705858216c0cce000d02d782fbc0061047b82ef82f8a06e7008b00468024c0122019d062783154189a038701c880e7c16220d2f0525829d40132005d00438020c0112005f004f82df407e60ae30574833d408f604f1042881e74118a07c50479827f417ea03e101ef80d4406ea036d01b9829fc0c4e062d04f6808f416e60b4701e880ebc0c1e0b0b021480c2c003a003501398098c05fe0653048d42fd614ea))
def a3 : List (Nat × Nat) := [(76,0x1e00c104801f80bc04d01f80e406e029), (204,0x1f00d904c81e00c2059), (206,0x2000f907803041780b504801f80e206c02f813809a03f01c80dc060029), (275,0x8003fc1ec0e706f033c17c07e), (499,0x10007f83e41bc0d806b830817c0b805a82880fc078), (573,0x3e41ea0ea073030816a0a2), (601,0x4001820be05e02e015e040), (1112,0x2a80d402f81700b005702a811c088014), (1496,0x2000c105e02e013004001f80dc05c018), (1530,0x1fc0f907a83c01c00b5054026412409003f01c40c205f027013407e03901780a404c020), (1569,0x80030417009903f01e00c004001f80dc06802e), (1573,0x7f83e41bc0d806b834818c056), (1578,0xe004801c40a204d), (1579,0x7f83e41bc0d80690318186056), (1586,0x110048023c0a0030017808002200c), (1595,0x1100480140092030014808002200c), (1596,0x7b03781b00d7067832412c056), (1609,0x8003fc1f20ee073837817c07e), (1654,0x8003fc1f20e706f033c17c07e), (1666,0xbe03f010007d03a01b00b8025), (1671,0x220090037814007e0300178044018008), (1673,0x1610780240100071036014007e03901780a402200c), (1686,0x1fc0f905e02e016a0a404c81f80a8034), (1687,0x4001820bc05c02bc08003f), (1688,0x4001fe0f907903901bc0cf06102f814409e04e024811407e), (1689,0xc105e82d00f8034), (1690,0x2f812807e02a010007d03a01b00d005c01800a404c008), (1691,0x5502900d406401a00be05c02c015c0aa0500268124088014), (1692,0x2a814806a03200d005f02e01600ae0550280134092014)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x909062680fcc19da014501cf80e44070e0ae3007e811ec07be035501ba823dc0c4e062d03038180412020b3b00c4815dc0af608d10006802ac030d009f804c8287c00ba009100498023c011a008b053a8292c013e0849048c8220c1032079303f88211c1176079503f9822f40f8208ef01f482fc416220c4f00a3815341aaa030103378245c037200bb01b580e7c03f2005301fa82b8c15f203df043480d5c06aa0351004a823e414fe0d4b04f6827a4008e0a0905088295c039a090301b1810a409a204eb0469808ec1ab700ab06acc098c18eb028300b8413461ab204d881b5c245c037209190477815340f82014704fe822f40fe60795045d8211c0fe20793040c8220c10920a75030782d8418ea04f101008234c0312019904818106402ce08f901aa80f7c06fa0acf05e54059e14ea09fd00a3813c414960c0b011e8098c04e602d9001880024000a09e900f7807b414b60a59016680594022d00bb80458023401260091004f8023c1032091901f482fc41aaa066f048b806e4060207c100a3827f4189e088305888292c14ea0099050f80174010e008500418022400be016701fa82b8c15fe0af90434802541a2604d100fc8014c1aba0d5b005d813ac09ce036b0469823e40702023b005580a6c06ae0be3813180d760506016c805dc245c1106081900dc835741ab60919047781534028e07f3045d8211c0fe2079304248292c14ea090300e682824008e010f005d80d7409ee05e301c080f8c11a603d1011d82ab404c60365013b827b416630cc104f4402ee122e014704fe822f40fe60795045d8211c0fe20793040c8220c123208490525829d411f2029b05f180e0407c603d501e8817fc155a0b0b059880d940c2209ed0331827a404a600bb0133809fc05b20117008880b3414da0d5f80848040a1ab708bd03f981e5410320883042482f341ab50d5d848b8051c117a07f303ca8212414960a75000782fac11a6023b0131809dc04fa02d90035803ac146600ab0161817ec11f10d5b80dc822f40fe60795045d8211c0fe20793040c8220c1092090300e682824008e0d5301aa823e405360be286a9c0f8c07aa037901bf80f8c16df0a850292c0f44155a03648268c22f40fe60795040c8212418ea020100c48066403e70bcd04814059e122e01b9048c823bc0a9a07c100a3827f411060b11045e81fcc0f2a08190424829d4073e0391030782d840402018900cc8240c1aa60c7502788234c09a2041902708136416de036300b3829fc11f201a101ff807cc088601ed02468135e14b201128268c234c1106081906a980664122e01b9045e81fcc0f2a084905b58059c11f2035d01be80d8c09ae04d1053f82b3c07c603d1055980ffc0996044302318149209e30a4b011d8003409e10c7583e0822f40fe6079504248292c001e0beb00188234c04e604c3811d8098a02cf0199048b806e4117a07f303ca821240536019b02ff8234c02ce04c305f58106418ea011086aac02640122009f048c8017411de054d03e08051c13fa008b00468024c011e081906278220c162203e905f8822f40fe60795045d8211c0fe207930424829d4143e0c4d01f9834bc073e039101c382b8c15d2086906aa80f7c06ae035501a880dd406da08f9053f806cc13da0d57017f8183c1a96020104f48062403de090300f682f7408520a11052b835660c1604bd026f4355e0fe6079503a58245a1aab079503f9824640a9a00fd03e08051c13fa08bd0424829d418be0917017f806e40c1e020100c48240c1a9e0d53059d82dac16da066886a9c0664117a07f303ca82124168605f9059f823e4033608d305f5835460832043e86a7c169c1a8f060d03324317e175e05e102fa819a40cce0b4b85a582cea013f0a75004c80174012200930047802340116009f03b981f4410060879044381eac189e054d01f4819d413fa0147043f833b4189a039f01c880e1c01fa0c5f069f80bfc0372060f01008141403120d4583168350e0c0e087c869fc1f440ee60885058a82ebc0ca60ae901f94317e10fe07ab00a3827f4110e08250439829d4033a0885017f806e40c1e020100c4821f40c0e066905b682cec0a0a090f859f818a2033b05db02f282cea013f0a75004c8017400be009300478023401160b1100ce81a2c0cea0681034783154103a0851048781e740ff608c503e2823cc123609fd00dc8027c10da0af905dd80e7c0c1e020100c48241c0a8a0b610282835140a0a061f02f78350c11f90b6185258046404fe0c5c8307c292c18bd009f80ce81a2c0cea090f03408246c037207c504fe8017411e608c503fd81e741186084f03fc81e6c10a2008f040e831540d1e0b11053a80264143e008500448017c0126008d00458027c012a0d13030782d8407ea0ae301ef80d5c06aa0351047e829fc13da0d470100834fc00a60d4b04f48011c141201cd04838353609da0bcc86a5c27f414960a7505108002401760001001e809bc006e0d49803c8099a1a8f08c503fd81e7410a2081d02828062403360907063e8235a16c30a75033a81f1413fa068b062a81a3c1a26090f03408246c037208c503fd81e7410a2081d058880e7c16c20201028280624120e054506a2c351406aa0bdd047e8186c1a850d4583e2823140ff6079d042882074149603df051282b2c159e0a7f01b180df4001e0beb00188235c00da023b00354350e118a07fb03ce82144033608d705f582fd608320c0a8307c1a2c0cea090f03408246c037207c5046281fec0f3a0851040e831540d1e0a1f0310817bc0be608fd030780e7c03f20053069f82f3406f2037b05fa8350606a20c2c869fc23140ff6079d04288292c14ea000f05f58235c04760d3d8055834ee01d60c1f813e8098a17eb08fd046281fec0f3a08c3042781fe40f360851040e8241c039a0a0900238307c17c709fd01ab80d4414fe09ed04f482884001200bb00bbc000402ee016c8307c1f1413fa07fb04878315414960a7505fa801a400ce04f1813180dce04e6003080cec2c4414960a75004c801740339) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9fd03078098418c202050435806f40c95009980488024c011e008d0045802ec01320b0701f582464110603e9033c80c0207d7008b00468023c01260091005d80264160e005d034382eec06d60c4f01cf80e44070e04d1052182bc416220b1501f582c3410e6077303e88209410f2088703d5821fc110a0ab502cb8292413fa0145053c806e40a82066503338303c19da0601032082cec0ae605d302eb80bfc092e02c7043a80b4418ed04d181f9834bc07d20bb881b5c200c188e0301858880fca01770bbd05828206410060c47040e82c44013f067501f94026600ba009100498023c011a008b004c8027c0fde07bf04228244411da0817048a822040f2208b90524827f40a9a0c4f01f4819d41622) (ReplayFast.packedGroup 0 0x7d7))))
def a4 : List (Nat × Nat) := [(76,0x3040fc04d01f80e406e029), (79,0x7f83e41820be05e02e0160040), (93,0x1820b804881f80f004001f80dc068018), (179,0xa603f01e00de06c032418c09004402000fc07d038817c0b805902b015409c04d02100a404402000f004802200a), (187,0x6a02100e805c02c015408802400a0030010005), (206,0x3f41f20f507503981840a2), (249,0x1f00d806102e016a0a2050026412408a04401e00ac018), (384,0x4001820be05c02d4160040), (430,0xb883500e805c02c0154088014), (437,0x2000c105c02c013004001f80dc068018), (441,0xb882400a00300100044018008), (501,0x2000f907803b01c00bc05a82b812008003881b00c205e028013407203001700a4040011), (609,0x17007802000e206c0280124060029), (616,0x10006082f01700b003f010007e037), (619,0x14c06601b00be05c02d814009a00c), (632,0x3c012008003881b00a0049014808002200c), (658,0x1e40d605b02cc1440970490218064016), (775,0xb083c012008003881b00a0039014808002200c), (1159,0x8003e41ec0f50728360170078), (1432,0x12808102a00d004201800a404c0220090044014006), (1445,0x3dc1e40ef07503901840a2), (1456,0xa683c012008003881b00a0039014808002200c), (1463,0x1e40d605b02cc1440970490224064016), (1521,0x1e00d404001d00e206c03401700b00550280110060014), (1530,0x2980e806c035c19e0c904401b00b8055028013409000c), (1551,0xa483c010007103601a00a0030), (1583,0x4001fe0fd07a83a81bc0c205f02d414409e04e024811407e), (1594,0xb883500b805802a8148088014), (1693,0x78032010007103601a00b00500248110060008), (1694,0xf006402000e206c03401600aa0500268124060008), (1695,0x8003fc1e80c105f02e016809e04e01f0080034), (1696,0xc205a828813e09904b825412408a), (1697,0x1fe0f907b82d00ac034), (1698,0x2000ff07c83d01b00b805a01e00ac034), (1699,0x8003fc1dc0e706f035c17c07e), (1700,0x2e00f004001c40d805001f80c005e00f), (1702,0x7c835c1840b805a82881400990490228110018), (1703,0x8003fc1ce0de06b833c17c07e), (1704,0x7403601ae0cf0648310110048), (1705,0xf506c03581780b805b02d41480a2050026412809201a00c8030016), (1707,0x2000ff07c03d01d80bc04f02700f8078), (1708,0x1e00d404001c40d806802e01600aa0520280110060014), (1709,0x3c01a808003881b00d005c02c01540a40500268124060014), (1711,0x14a06681a80b404e026812c08400a)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7fd040381dac0f92080f040b82004102a081b053a8292c0286032300dc83214040a0201017280b8403a201d700ef8099c1026026f013b809fc05b204ef0163830ec059a0a330504817cc008e01a7051c835bc0476019b040880d6e06b6000b0003827a206b7006b056580f7c06b60359053f827b413d200af0000400460022006b018ac0c34062a0a7e86b7c204c101e080b00d0812640832016506b6c121c1ac30111064bc0424022d0c85852580a2405ae0d6905d38098c04ce0a51011b808cc049a02df01e280b3415a605f3055a832a414220a6b05d2405ae0132009d00508028c00ba009100498023c011a008b00b582c1c0d0e036b01f983134189e0c03052182c44162a039f043881dc40f9e0823043c81eac10a6088504fe8051414f202f700dc80c4c042202d101028068e05c202c680b5c0264012e009d00508028c00ba0087038b8020c0d8a008500448024400be0093004780234011601a3034581a040d1e016b043881dcc0fa2080303b881f3c10460879044081eac10a6087f0442829d414960c5504fe82be403720b9101cf8014c07ea0a43056e82c4c161a0c0d05048284405520ab5016380cbc05b203c50607c093404cd0c0d85258011c00e602250606809cc04f2028d016c80b1c05be02a50153801bc147e006100318288c144200370531827a414ce09f501174303614960ba701318099c00de0063016f80b4e147e02d3016342e4613fa0c550525829d404c2031300d2c0b941721016b834781c940d02071f033a81c8c0d160705035781b040d9a06bd036781b1c16220c0f064b806940f7e08ed03c78210c116e07ed04338244c13fa0145057c829e4037203f501cf80e1c0d720313001e801b402320211016880814040202e501708074403ae01df038581c6c058e0c3b016682824146605f3002380134034e0aa10282805aa15430a49045c81fb4116e084303c781e44108a07ef00068066c11ee035501ef8010415960acf0035829fc01ce09ed0606405ae0df205f3038a81c040de606fb0374822e40f2208ed042281fbc0e2206e5035a81b240e3206cb035b81b6411a201a105f58352c02ca016b00b0805a40d5206d7060581b440222011706b681bc40dda06b102c28161c154103138524800c4006a000906b0406960d160681034782c44181e0c970367829d414960c5500d280fd415f2085f03d480c4c09da0501027c8218c10b6086100eb808ec0c2a0a8a8189c2c4407ea0af90435806e413fa076f042c8208415c60cf5057f8292c14ea0313064280b9405c201d701338218c04ee02d905e680b1c001e0beb0519801ac0476085a8189c1dbc10b208210525829d4043602890131808ec047a085b05f580de406aa03510430829fc083a0c0a80d2c1a2c18aa0a4b053a82c440cea0723034781a040d8206cd01f880e7c070e01a503e1806e415460313051c835a417720c6a86b4c0a2405ae026706b2c0b7c058d0aa38525814040a0a07b30100808ec0c2b0289013140c4e0f8601b903db81d8c0eca07a103cf81ec40f4e06b9062a8292c14ea0725038f81c140e2206bd03638185418d60201017280b8403a201d700ef81c2c04ce071b03dd809dc04fe02d9016680b1c187605f3051982824034e0aa3011d8066c0f72035501ef82b2c159e006b053f80c4c154f036301be42a8e0be60715038081bcc0df206fb03db81d940f4207b103d381ba414ea06af037281ad40d920719036581adc0db207b300d082fac1a96016100b48059402d606a9036b8302c0dda06b1036880444022e0d6d0378808f40b0a0aa1808481aac0e0e06bf034ec1b7c0d39061583b281e840f6207a70525829d4043602890131808ec047a07b305f58352c087a043f0605812340f720401820080442034b0c55053a827f409e2060f05b08069415420aa3055282a9c0fee07db0613809840a02061505f8c075c03be07e7826e81f9a034b0a75062a827f409e201a500dc806cc10d6079904268230411e208d5047d8140417d605ef01aa80f7c06fa0adb0567835a414fd082b854780f22034b0a75062a827f409e20a4b01028080405ca02e100e88075c03be05050133809cc05b20031001a8003c0012000504fb835941aba0c3b05f8820ac0ece01a505cf820820ecf09f7054a81d9c17c109f1802582822105704f104f882c6c163a07d70415821641ac6043e86aec27dc10d607f50425822fc1ab901a584fb80b3418760bf106b680594034201a500d3800841412033103e5435b6022201170084835aa17e309f7042d81f6417e10d6b86a5812340886048701fd80cb414fd0d65847881f84106a08a9061d82ed2192f0b11034781a040d160865042081e2c0fd2083f045981e340fd608b5048481ef411d6090d057c829d418aa09fd01fa80e7c070e04f105b08233c0a020beb06a58325c1ac6043d021f812341aca01c3047a80d5407fe03df01be829fc15b60d6985478359e065203c886b2c233c087e0c0b00888100411e90d638525808f40b0a02630139809dc00620035066083586000a0d5d81988355613d2002500104325e119e061f02f78325c11e90d4b85f581064083a0a7f063bc0d9418c3035101be4303e0ed207c704078205c0f460801040a8206c14ea0a4b062a827f415f203f5002a8098405ca02e100e88099c04e602d90018800d41876000505f8c0cc417c30a0900258008203470099004e8028c0122009300478023401160c4d00d18200c110207ab04298313c1806039f053a8292c18aa0d2f017c8290c162a088500dc80984177302e501708295e04ce03eb816c80b1a0347008b00468024c01220c4d004c8025c013a00a1005180174011e0b1101f9834bc17620c01052082b8c15ce0ae9042f8208410ae085903e681ea40eda07cb040f81dbc10ce0c4f01cf80be4028a09fd053a8183c16c204f1042d8140417d603eb01728074403ae02670139800c4006a00090002827a4004a004700d1800841412032d00dd829fc040203510184806840c8300bd05f040fae10ce0a7503d48051407d5) (ReplayFast.packedGroup 3 0x40e046602e5016f80814040601bb00de806cc035a01990504823e4034e02250150817dc06aa04c900d08298c053a0c2705bc80574052100ad80488024c011e008d0045805ac160a00ad0343831340732036a8056c05ac160a0099004b80274014200a3002e8020c01120091002f8024c011e008d0045813bc10e2087303b981f44104a080303b8821e41102085306128313c07320a75052580c8c10fe0c4d01fa8050c05f20681052182b7415de088501e280d34069601b90126811dc0932049304fe8099c10ea027f016c8044c022202c70161802ac015a02a5015480a9c10f6010302f880a8c053d04ef858282c4407e603f5034581a040d1e039901d180e2c072a076903e381ffc1012))
def a5 : List (Nat × Nat) := [(8,0x128061028812409104502240d004901800a404c024), (86,0x3e418204d01f80e406e029), (129,0x2e416007e83e01c00b805a826410007f03e01e00ec07103781a80d2064030814009a04802100fc07403401900a404402000f006002400a), (209,0x2f80fc04001fc0fa06c02f817007e03c), (210,0x2220f004001fc0e206c02f814007e030), (361,0x3f010007d03d01b00b803c01800a804800c), (393,0x88033c15e090028013808402e014808804001e009004401800a), (394,0x3081520a20490244114089), (429,0x12808204081e80d506102f01700b50510248114068026812408403401800a404c024011004801800a), (501,0xb883f010007d03d01b00b803c), (512,0x2980d5066032418a06c02e014009a00c), (778,0xb083c010007103601a00a0030), (800,0x2980c906282140d805c02a814009a00c), (846,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383100ca), (947,0x8b02d013807402e00f007001e006), (1011,0x3d81bc0d80690258126056), (1045,0x5f02c015e0aa04b823810e02e), (1272,0x43c0b403a00f007002400a), (1323,0x7e03c010007d03d01c40dc06c02e0140078030), (1360,0x25011408204081e80f005e02e016a09903801840b204901a00a404c02400e006002200c), (1361,0x3e41e00e006c826412008003881b00c205c02800a4040010), (1363,0x6c035c17009904a022010e018), (1480,0x3c01c00cf057824010007f03e81c40c204e026810807e03901700a404402000f004802200a), (1500,0xfc07802000fe07d03881b00be05c02800fc078030), (1520,0x2380b404e01d00b803c01c009003c014006), (1528,0x7b03601a409604981fc0c205f), (1542,0x2360fc07802a812008003f81f40ec07103601700a004201f80f007403901700a404c022009004401800a), (1543,0x17007803bc10007f03881b00a0030), (1584,0x6c02e016a09904b022010a018), (1595,0xd806b02e016c0b504f02641240880430214030016), (1602,0x2c20fc07c83c017c0b805b02d41600af0510278138092047022810007f03e81c40d805c028010807e03a01a00c805c029011007802400a), (1611,0x14c066832c0d805c028013408800c), (1701,0x36019e0c906383081700b605a828813c0990490228030016), (1706,0x23809c042017008803c012007802800c004), (1710,0xfc06781f009c02e00f003c00c004), (1712,0xa6032c0d805c028013408800c), (1713,0x3e41e00e9067832415e09004001c40d8050027010805c029013008804001e009004401800a), (1714,0x2f80fc04001fc0fa06f036017007e03c), (1715,0x6782f81600af055029810e02e), (1716,0x16107e03c010007f03e81c40d805c02800fc078030), (1717,0xde06c033c19a0ca06483081700b605a828813c099049022811004e024006002c00f), (1718,0x14c06f034019e0c604701b00b8050027013408800c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88b041481f54113a02f50131809cc04fa027f016c80bc402ce000d001b80cc40392025d014f8224c054705ef01aa830fc0c59029f844b802ac038600eb008880654091e08950143c14bc0ac5025d842a8226c0eee088b0414820140faa02e302d68135419aa0cd7031382a1c07620d2a80e4c0bd409fa0beb024a80de419ae056301a7809340b5a05ab02d2814dc0a6a052b0175811ec156a02ab031682c3c15a603e505b982e1a02cf089d044b822440eee088b0414820140faa088d00b382fac092a052f029a814ac06f2056106108352c06aa01c90221811a40a4501fb842a81eb411320147053a827f411360891041381f4c0eea088904378201403f60897017c8015409e2021d05c882234113a0d6305f6407ee10aa07ad044c8051c14ea09fd044d82244104e07d303ba8222410de0805027e80e240742031301398057404ba02dd016d80a1a02bb089903d6829240eee088b0414820140faa04f1013182234047a0beb024a8352c08790103804c802340f5a089900a3829d414920091044d801741122008f04028021c010a008300448017c0126008b044f82efc0546010300ae819cc0cee066d0309803d403f30501027c822341126023b00068307c174500f5844e806e40f5a089900a3829d413fa0a49044d81ddc10de088b0414820140faa01fb011d8003409e20263013b809f405060289007a82fac1746089302f780d540c56037f061380edc150a006b053f8289418c500f583bb8222c1052080503ea80de4179a068d01ab80d54112a01f90449802ac116200f480fdc2274037207ad044c8051c14ea09fd05248226c104e07d303ba81ddc1112088b0414820140faa088d05f580de4179a035501a88225411260a7f0693827b4083a01fb0315808f40b0a02630139809dc051202d90669833040402020b04f48014c039a004705f48282203f7061f02f6810f4087e048d05d640576112202a3044f81eb411320147053a827f41492089b04378201402ba0b1902f380a7c09da0501027c81414043a089504468224c0476000d00d9802ac01d600f9008d8063c04fa003700888045c04c6026905b48042405fe01fb02d7801e40c960181042a8118c019604c7819881212053f086f044d805740bce089101518040c113e07ad044c8051c149207770445820a4100a07d50313818b40c0a0607044a830841a4e047700dc80bfc098e053300b382ffc001a029e823bc21bc113605e70445820a40faa0476814fc2264047a086f058c829d405fe074701318162404fa0ad1007580a7c07bd015d844880a8c020607ad044c8051c14ea0a49044d821bc100a089d00dc80bfc02ba04c70280813e40a0a088d0449808ec001a0d3c85bfc09f401d504c7844f81eb411320147053a827f4100a0b7f0263815340a86020b069382252098f089f044c8051c14ea0a49044d81ddc11160829040281f5417ca060703008225418420d27010582ffc111a023b00068098c04fa02d90076803ac0af6017d0055802c4112603550262812ee098e0b23025d42ffe17d60b3d05e3c0dec1a82037885bfc22640f5a0a49040280a241a260b6186908098a167b0ced05f2803f40c020c1283a9c15dc0c4d015d844c8227405fe089f00a3829d413fa0a49044d8224410de088b0414820140faa04fd0299832ac17ca08950610818041a4e0167011d8003404c6027d016c815ec0ea600eb0055802c41126035502628143c02b90753844f814cc09fa049503a9805740ad1057b844f833b411160829023d813540b420261831f8199a02cf089103bb8222c1052080503ea8223417d6049501bd80de40ad2035501a88224c14fe041d05448121c0886046105bf82eb20207089f03d682264028e0a7504fe8226c1122082703e981dd40eee088904378222c1052080503ea801540206021d0130834640cee066d03098287c0a9a04f1030782d84113a088d00dc82fac04020189044a82f7c0832016702708224c097205ef068b409861136089903d680154043a0103044f821bc1116082903ea80984113a05e7023bc11dc0a31021d83d68051c13fa0a490280813e40a0a088d010e8224a0a3305e7058c8189c0c5a0605030082cec09df0ad1059e80f8417820652823bc2f1c11390261844f81eb411320147053a827f41136088b0414806e405fe026102788183c0a9a088d0100814040312045f863882f920547089f03d682264028e0a7504fe829241136086f0445820a4100a07d5044b813f40ce60533065582f94112a06010081832640ac6056506108125408e6088d0006805740a2205190449802ac032a02a1808880596023600ea80aec227c19da0899053a821bc1116082903ea822740392015d03338168408f60b3b0568816bc02ca02690587809fc07a20111061380a7e01560cea80b2c0f8407be03d101aa82acc0a45015d844e8072410de082903ea82f04164e0c1b06154040e113e089b0437820a4111604fd0339814cc17ca060106558225419da07ad044c8051c14ea09fd052481ddc0faa03a101c980e2401fa047b059d8189c0af60577044680034006200f90139809a40b5e066705e08309c06aa08930056c02ac032a00ea804cc0174010e00850041802240122005f00498023c011a008b004c8028c0142009d004b802b410920883040c81e4c0fe20847045d81e540fe608bd0477821a417fe0b11062782be407e603f5017e80e64073e038703e08292413fa01450189800f400da01190108809cc05a2010302ce81a0c122e0a7900dc80814040202e501708074403ae01df00cc80b1c187602cd051982824008e01a700ae80594033608f901aa817ec06b603df011f8039c15da029d808880a4e092205d080b2c23bc117a07f303ca82064109208d300d082fac092e0d4b00b28110c0912016b822f8044202bb08bd03f981e541032084901368170c047608d300d082fac1a960c0a8081c1f0411de07930423822ec0fe2086900a2827f4062602930139808441492081904418244414ea04f105c882e9c04c60267048b808dc0205) (ReplayFast.packedGroup 3 0x29f8126816ac0b4a0893053f8075c1a4e0caf023d827b404e6027701428189c06260185011e8161400a60155066082ed202cf085503d682264028e09fd05248226c1122077704378222c1052080503ea8225c193204fd00b382c640bce0627031682d1c05b6088d000680b74187e0355044980a7c170a0b8701db813bc0b11029f84468226414ea02f50131809f404fe029e816ec2234112e0899053a80b740a66047701318159404fa027f028880a7c112502db85f58125406f20cd702b180d3c0b5a0535029582e1c156a0b7305b882b4c07c90167844d82014112e04fd0437822641932085503d68051c14ea09fd0524822440eee))
def a6 : List (Nat × Nat) := [(76,0x18204d01f80e406e029), (86,0x14806401a00ae0550280134092008), (122,0x4041f80f607803801b00cf06002e016c0a004802000f0061026810007e03401900a404c018), (129,0x7802400fc04d01f80e406e029), (174,0xb803c01c20d806783001700b605a82781200800360140080029010006002c00c), (178,0xa683200d00580280124088008), (179,0x8003c01800be05c02d814009003f81e00ec060027013408003f01d00d006402e0148098030016), (181,0x14c06583140d805c028013408800c), (228,0x2fc10007c838419e0c906102f81700b605a82bc1440a004c824811407f03e81e00ec07103000e805c018), (252,0x3e41e00d9060026410007103601840a004d02000c0052011), (253,0x4001e00c005c02d814209003f81e00ec04e026810007e03a01c80d005c0290130078030016), (270,0x1f20d906002641200710268100052020), (302,0x5f02000ff06c033c1800be05c02d816a0a004702000fe078036013408003f01700a404c018), (304,0x8003fc1dc0eb06f02f80fc07b), (323,0x8003841b00d7068033c140060), (329,0x7883b81d80e80678334160070), (334,0x2980f107703b01d00cf05801c00d805c028013408800c), (335,0x10007c83c01de0d806b035019e0c906103001700b50578288140099049024011408403f81e00ec07103601840ae050027010808003a01800b80520260110078030016009004401800a), (336,0x6603200d806802e01600a004d0248110018008), (337,0x2000fe07c83601aa0c205f02e016c0b5057828814009904902280f007601a00c805c018), (559,0x4001fe0f906f03601840c005f02e016a0a203f01e00ac040), (571,0x8003fc1fa0d806002e016c07c03c0100068032), (605,0x7a03c81ba0d806b03541880c204a02480a8052), (611,0x77034019e0ca06302bc09c00f), (652,0x8003fc1fa0f907503601840b805b02d414409203e01e0068032), (701,0x2f810007c83d41bc0cf06002f816a08003f01b009a040), (937,0x8003e41e80e506c0324170078), (1438,0x2000ff07c83781b00cf064830817c0b805a828813c09c04902280fc078), (1456,0x17008003fc1e00d806002f81700b5050026410007803881b00a004001800b8052018), (1471,0xb883200d00580280124088008), (1507,0x6c03081700b5051028013e0990490228110018), (1535,0x8003fc1f20de06c033c1920c205f02e016a0a2050027013209204501f80f0018)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbf03388165c03f204fd02768140409f20505044b82254111a089300a280034015601b302158059c174600f9007d8046c031e003700bd8187419360665051b815340222011700c082d940922010900658173c090a0afd0291c007410a9017b82348124402220a370522801ac160605d280b3c226c09fa0897027c8224c036605010446802ac0f5a000d00a28059c0d76089f02cb819c413fa0a4904378160400d204690248805ec02220a45053c8174c113a0ae305728179c08f303df01bbc192c0ca6034f015ac2c9c0a51017b844f8165c113606710234812440dc606bf038781a9c0a02088d0276822540a0a07ad035781ddc10de088b041481f540d7a0119008d805ec04360037007880324019604ef015a82c640bce0b6303178174c0c0a0ae3057e80f7c10aa03af01a880ddc06de001d0185829fa056b089b0276822540a02088d006581b5c0e1206fb036881ba40a0a06f7027c8224c0de206db037a813f4112e0705038681c9c0d9a089f039081ddc10de088b041481f540d8a06c9038c81b2c0d9e06c7038f822740a460715031781804056a06b3061380f4417820ab3038e8199c0982054d023c81bbc0dfe06ad034d40ad60df606d1037481bdc0de2070501ab80d440d62016d00b8829fc02fa0159019681bfc041606ef035680ad40e36069a8291c1bec0da20505037b813e40de20501036d813b40dea04fd038281c340e4e06cd0390817cc0c32071300b9805b40cca017d00ac80d5c08ea0479037f81bbc0d6606df0288c1ab40d4904ef8360801ec0d85046982ea82ba40b99042b83d682234001a0a49011d811a203f3080504488059c113e0597044d819c40f5a09fd0524821bc1116082903ea81034028a04770449806cc0856025d044680034033600ab00fc816040afe0ba3007c803ec0236018f001b801ac146e0111008b82d940922010902e782bf410aa001d0241812140a9a0543044a8032c030101f983ea820141052086f044d819c408ee0893044580974111a00ab02068066c0366059703148338c0c4e01f9030382b8c15ca05f302f38354c0922089d01ab829e402da049580bd8044203f3067100fc410ae0f5a0891044f8226c0ce2040d00a2827f41492042b0446808ec001a0468823bc17bc06aa062d01bc80dfc184e0607030082dba08d3088d053a81eb4028a089102cb827f40366019b005582e8c01f2011b00c7800dc022201170248804240e5204830242815340a86074d00c08225208570a75044f8226c0ce2040d02cb81ddc11160829040281f5417d6057d024b80de4179a0629031380d3c06aa089503028179c08f60bff04498349c113a0b5d0299815340a9601b3017f8175c0416021b062441036112e021d824d832ca02cf089f02cb8226c0ce207ad04fe829240eee086f0445820a40faa0103044b8051400aa01670280813e40a0a021d04468224c001a01b30018803e40232021105d1810ac041205810522829e40a9a05d3044e8199c15c60ae502f38103202cf07ad03ea820a41116086f03bb8226c113e0103044b80154028a067104fe8292402ce025d0446800340062006d007c80464038608930215829e408c70477044e4070e1492089b0437820a40faa05ef01aa8189c0c5a0c2702c08070a085705970338806cc174600ab02c08044405f70b6502488175204bb05970338815f4092e01f9867182ba40ba9016783d681f541052088b043781ddc1136089f00818225c00aa01450338827f4149201670446808ec001a00310036803e41746089302f780d540c4e062d06138070e19360b7301e882894161e03de80b3c29d40f5a07d504148222c10de0777044d8227c02060897002a805140b2e067102be8125c0c52062705b58181c0c0a05ef02f3811ec112a0893044e82d7403660193017f8175c04020c19016b80e9c1586057a8081c19c409fa039301c4814cc182100f5804c802340f5a0a4900488226c011e0805002e8021c010a008300448017c0126008b044c829d4028e0103005180284013a009700b380bec04ba01c3044b807e4112e0899017d821540f5a0147053a827f41492089b04488209c0fa6077503bb8222410de088b0414820140faa029f000782fac111a023b0131809cc04fa003705d180cc4015e08930693817bc06aa089501bf82a1414fe0acf054080f7c19be0b19007a40a7e112e0855044c829d40eee088b0414820140faa0bcd066b82254049a01d7013380a240d1901c3844c80bec10aa07ad00a3829d413fa0a4904488209c0fa6077503bb8222410de088b0414820140faa04fd0339819fc113a029f0446808ec001a02630139809f404fe00370198802bc0386089302f780d54193a037880e1c2234112201c300558065402220117007782254091e0109017ac14bc05bb042b024340a7e100a04fd042a81eb411320147053a827f414920891041381f4c0eea077704448222c105207d505f580de419ae035501a88093406720893053f8099c038609ed020e809cc04ee0279013f80bc4053e023b0006802ac006e0111001081cfc05470025059840a7e0386049500a3829d413fa0a4906058110c047a057702c2802f4199a041106608042413d2048700128011c00e2053700108196c00c20036812ec21540f5a089900a3829d413fa0a4904488209c0fa6077503bb8222410de088b0414820140faa015d044b80154043a031305c8813c40c1e0273044e8223404ce05e705f580b94040a01bd00d98224c06aa04c9068b807ee16f20c2680aec21540f5a0891041381f4c0eea08890402813f4071203a10189809cc02b9016783d682264028e0a7505248226c100a01fb00b380be403f2089900b380be410aa07ad00a3829d413fa0a49044d822440eee086f0445820a4100a07d5014f822340476000d0131809cc04fa02d9001b82e8c06620893012e80a8a015f00eb0076802bc13ea0d54816dc009413d1029f842a822640f5a0a49044d82244104e07d303ba81ddc1112088b0414820140faa0beb01bc82f3419ae035501a880a7c1129) (ReplayFast.packedGroup 2 0x8970446806cc033600ab029880a86001a014784fe829d4028e023b0150407e615fa057f02b6815cc023e05c1056d82b740bbe017b81f082dcc0c590167857e818a40c4e05d7057082d74078e011785a8811ea021300f5004c802340f5a09fd0524802441136005d04488023c100a06e5004381c5c010a06b50041802240d6e005f00498022c113e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5d302488291415c2052f808880f140232052b8198800da093702f9011d82a2c04320ba28215c21540b3a089b04378222c105201f903138059c0bde049b024b812441126) (ReplayFast.packedGroup 0 0xb9b011b0570801ac0b9e0a370248804420a6f059d057e827f408d2))))
def a7 : List (Nat × Nat) := [(87,0x14806402380d0058028013809a04902100b804401e009003c014008), (122,0x3c012004d01f80e406e029), (129,0x7f83e41e20e1067830817c0b805a828814209904902280fc078), (132,0x2400fc04d01f80e406e029), (139,0x7c83dc1ea0ea06102d414e0a2), (163,0x33019007102e016009a04902200a4022008), (174,0x7c83c01c20c005c02d816a0a104802000d8050027010005c02900f006002c00c), (179,0x4001f20f107703a01b00d006102f81700b505782880f002e), (189,0x4001f20f407983601780b805a82900f0034), (225,0x9404001e20d806a83001700b604c81e008003401900a404c011), (252,0x10007c83c41dc0e906c030817c0b805b02d415e0a203c00d005c026), (253,0x3d01e60d305c02d4128034), (270,0x8003fc1e20e106c033c140060), (302,0x7f83e41e20d806783241840b805a82880f0070), (335,0xf007003601800be05c02d414008804001fc0a004d02000c005c018), (336,0x1980c803881700b004d0248110052011), (337,0x12808782a00d004201800a404c0220090044014006), (346,0x3ec1c00dd06a033013805c), (365,0x43c084022009002800c004), (366,0x6f035c1a00cf065023809c047), (378,0x70835c1a00cf065023809c047), (381,0x4001e20ee074033c19a070), (443,0x10007e83d01d80e006a03301780b504c82540f805c), (518,0x10007f83c41b00cf06002800c0040), (533,0x8003c41b00cf06002f81700b603c013408003401700a404c011), (561,0x4001fe0d806002e016c07c03c0100068032), (564,0x2000f107703a01a0070), (571,0x10007f83e41b00d505c02d816a0a2050026412407801a00c8030016), (572,0x4001fa0f407603801a80cc05e02e016a0a404c81f00b8034), (586,0xaa83300d805c028013408800c), (589,0x7003200fe07103081780aa0500268124052008), (631,0x6bc07e00f), (648,0x8003fc1fc0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031008e), (657,0x1800ae047810002200f), (661,0x2200cf057824011e0500180044018008), (663,0x1dc0cf06602f81600af05502400d805c02801340880300170044018008), (667,0x8003c41d00cf05f02bc12007002e014009a04401800b8022008), (742,0xa484a02000f1077033c1600ab05401c00d005c02801340880300148098018008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x673033b819b40c26002901a080cdc09260897044c8050c14ea0a4b0446808ec04c602d90144809fc113a01b9040281f541052088b03bb8309410de039d019f80d0c0402020500cd8065c143e054d04498225417be0bdb02f78309c06fa009501b1829fc13d60acf018480f7c01620a43058780454058e02c301e88296414f6063d053680ace03da02b3015740d0610de0899053a8225c0286089d00dc8223404760a4b0131809f404fe0289019e80b64113e080503ea820a4111607770612822440fa60775010d808b4073a020101028066c032e0a1f02a68224c112a0bdf01be80d8c14fe09eb056782a640612040901ef802c4022a0a43008882964058e09ff00f68293c03e301f1050440cf6111a0897040281f541052088b03bb8309413fa000d05d18224c06aa037d01bc80e740682020100cb8225406c60a7f04f582b3c0612040900588044204370897044c8050c14ea0a4b0446808ec04c6028903bb8222c1052080503ea817bc0436089300068066c045a039d0100400a61136089f03398225c0cda089d00dc819c4113201430525829d40c260677044881ddc10de088b0414820140faa049902088187c047a057102bb8161404c60277013d809fc05120029011680e74070a020101028352c0a9a0189044a82f7c09c20c2705bc82cec1782016b82d08198a00530891024c8225c0eee088b0414820140faa002901ce80e14067a016b0100808141a96089302a68062409020895027081684005f04b9059d400a611220499044b820140faa0829044581ddc184a0bcd01bc81a34112a035102a68062414fe0201018f810740052002f0240801ac0b5e05ad051581a1600fe085480b5c27f409320c2501ce80e14067a020101028352c0336054d0221802f6090e00bd00b54104609320897044c8050c14ea080503ea820a41116077706128226c0c5605ed02f78224c0ad2037901a8829fc063e041d0223810f4016204110397832da0ad30499052583094073a038506a5810f408ab023b00cd8051604c60059814480802000f089f044d822440eee086f0445820a4100a07d5008c8051400b20b09024f8165c08c2056d02b98001c0b9e0b5d028b4001e113608290445821bc113e0b09024f8165c08c2056d022a8118c100a011903ea81ddc184a0569011680e14071e00070608815ec1126054302a080d54156a037d058780d9407be031f02e6c2bac0691022d861280de4196e03510079c0c7c14fd000784148222c1136089f022a822340156011900cd808ec05fe0b09024f8165c08c2057302b68050414f201b9041381f4c0eea0777044481f54073a038501c780804182202190110808b40a9a054305d1803cc112a006100058001c018e018504f48055c0446057b03168180416760a69053180a640455057b830b8332408f50569844680504113e046300dc8226c0eee086f0445820a4100a07d5039b814bc112601c3023b80854070a038f067881cec1821052f80cd802ac0541046183148189c19c205d6822ac165c093e0b0902be833e40c4e05d706768044e16ba047a802cc20141122089f008c8118c037207d504148222c10de0777044d80514104e07d303ba8222411320a7505258050c0226088d011d80bfc04c6027d014180a2405b2045500068002c000e09e9002d811840c5a0607044a8065c0402020b050d80e7400b2047705098126e1a7208928230c227c0bde057b04498153415150455844c8050c14ea0463017f8098c0512027d0446806e41136086f0414820140faa021b05d1818b411260607023b82254073a042b80cb808020437088d044c8050c14ea05ef02f38224c113a0ba3017f8307a02270899052581f54100a08290445821bc0eee0891044d8227c0232014506128126404360113022a808f408c20bcd021541156100a082903ea8222c0eee089b044f8086c1a960499044c8292c184a0629021e8181c047604610215c0dec196e031f01b24044e10de0805041481f541116089103bb8226c113e021b06a5812641132011900a18292c14ea01450612827f40856023d02b8815dc08ae0461023b82f3406f60c21044980d9417fe0ccb00d980c7c0c5a048503008196416760cef022a8113405fe0113024bc09fc04c50461844c8227c02320143044d81ddc1116082903ea80e74071e0b3d02a6833c405120bc8822bc168409160b3b030082f92085706290313810f4088e060702f6817bc0e5e00b10208829f418ed029d81b280df204370aa901c28152c17fd0145861280e6c093a0cab029980de406f60c2102b480d4414fe031f054880d7c090e0cb7007e81cd408c20b25022b40466112e010981cd832d201eb00910046802641136005d04488023c100a008700428020c0112005f00498022c0f5a0a4904fe803d4021200a3005080274012e0855057e816740856068502c681a240cfa0897044e8051414f201b9008c813b40a0204f9044a82234112601d70006802ac1516049b02978086c05390119844d81a14112e067d044e806e414f207ad00a281a240b1a06710448821540b3a0afd04fe82924104e07d303ba81ddc1112086f0445820a4100a07d503528224c0b9a0497044680034033600ab02978174409220111008c8046c04360031001b803c4041600530198827d403a20be08297c167415fa09fd057082d940a5d06bb808c800da092f014502ce82bf413fa0beb024b8335c0ba20055057082d94062603c5008c80cbc02220d4b0055810f20b9b07ad044b805141122085502ce827f4149205c902e682234001a049a8352c17bc06aa062b0613830fc16e603d1002a819fe15560aad01d34126e04760ba3024d809f40bab02e5013641736112e085503d6829241122082703e981dd40eee08890445820a4100a07d505f58335c00aa03130108809cc040a02e500eb809b4112a023b029bc10640879042b842a8167415fa07ad04fe82924113608290215813f409da0501027c8225c112a088d04498051403ae000d00d9802ac0936053702c0815fc0ada0ba3008f803ec0b99) (ReplayFast.packedGroup 3 0x343826a822540902062d030180d060b4a0b3a819fc0c8c15f60c2501cd8127406f2037b01a680d4415be01158415829fa00530855019182bec100a07d504148222c0eee0c25044b80e6c093a056305e680dec069a053501b282b7c1055000780468023c0132080503ea820a411160777007a830940122089b0045821bc00ba008700428020c0112005f00498227c177e00070338819cc0cee066d044c8225c113a0a7505258050c037200290446808ec04c6027d014180a24022a0bcd01bc81a34112a035701aa8349c09350115802e8023401320891007a8022c011e009300488226c113e005f00448020c010a008705df8001c0ce2))
def a8 : List (Nat × Nat) := [(3,0x3600fc04d01f80e406e029), (20,0x2000d8067830017c0b805b02d412206002000b8030016), (23,0x7503981c80d706a834c1840a2), (44,0xb8838010006102e01600a0020), (94,0x2980de068033c18c0c504701b00b8055028013809a00c), (121,0x678308144092048823c114084), (122,0x12004d01f80e406e029), (132,0x8003fc1c20d80678264122060), (137,0x7c83d41e20ed073030816a0a2), (138,0x6102f81600af055028812e092047022810802e), (140,0x10007f836019e0c004c82440c0040), (162,0x78038010007103601a00c205c02c0140060020), (181,0x7f83e81ec0eb06f033c17c07e), (248,0x57c0b403a00f007002400a), (269,0x1f20f507803801b00d006783201800b805a824410005c0268100052018), (278,0x1b00d006783081700b505102801320920488228030010), (334,0x6c03581700b604f02641280920440218030016), (345,0x7d03780fc07b03901a80be05a02b013807401e), (414,0xb005302900e006c03201800b805a824410006c03401700a004d02000a4030011), (415,0x3841b00cf06102f81700b50578288132092048822805c018), (416,0x7903bc1cc0e4067830815e0a2), (417,0x17c08003e41cc0e406f03601a00cf06303081800b805a82bc14408e04001e80f006c02b013809a040), (533,0x16007002000c205c02b8140092020), (554,0xf007002000e206c03081700aa05002480c0052020), (555,0x4001fe0f907783981c80d8067830817c0b805a82880fc078), (560,0x2000ff07c83c41dc0e806c03401840b805a82c0144078), (587,0xa683c010007103601a00a0030), (663,0x1980c803881840b80550268124052011), (667,0x7403601ae0d00678324110048), (692,0x1e00e8070036019e0c906102e016c0b50510284132092048822810007103601840b805502800a4030016), (701,0x8003fc1f20f507703a41cc0c205f02d414409e04e024811407e), (742,0x3401600a50488238110010), (746,0x2e008003f81c40d806802f814007e030), (831,0x1c00c005d8284120020), (834,0x12e06002b80dc04001800a804c00e), (850,0x1fc0f907403801b00d5061030017c0b805b02d415e0a204c824812008a03c01d80c203401900b8030011), (861,0xa682400a00300088038018008)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b03148189c08a60cba806fc09cc04f600ab801a80266145e007e802ec179c0e3e05f3038981aa40db2070b0355804fc0dce04a1037581ae40dea0727052481abc0df20717035a81c640d96023d003281c240c52043d021d800cc0c0a00d101fe804c4031a047b036a804a4025a018303688301c0a76045300ac81c740e0206df037781a520087013f04a88093c00360a490007800cc00da0081003f828ac145a0a2f0518801ac125e093f048e825f4047a091f05cc818a40c4e092304bd818140c0205ef0492825e4075e092904ba824cc1256096f04968259c12620935049b824e41276093d04a08250c128a094904a68254c00ba096100af812fc12ae095f04ae8255412c6094f04b6825c41296097704b58154c0085005d84a48253412a6095904ba825bc12d2096504ad825b412e2095504bb825ac129e055304a58010e12e600df0620810dc128d000780488023c011a008b002e802640faa080504148222c0eee0891044d803d4184a0007027e813b40a0204f902828225c112a088d0449806cc0156004300518027410aa0afb019180454093e059d01e282b7c15c2034901508046e0b9e062502e8404561126088d044b8209c0fa607750444821bc100a0899017c80cf20087009900468023c100a0091044d8001c09f2089302808223409da0895027e8225c0a0a082703e981dd41112008b04378227c00860671033b80cf411310043804680264113e0bbf0047820140122089b000381404111a04f90449802ac09fa089700d9805040a0a07d504148222c0eee00f50612801741122008300448024c0116011505848127c0b2e0043013f827f4001a02a102348173c0b020a4505b282e8c0223011b008840a860e6e02a0813fc32dc068e031f0058c2a6414fd0043802e8023401320891044f8022c011e009300448020c0122089b007a8001c177e011502cb8127c1612086f040280e74070a038f01ba802c40086046902e78188c008b0aed057880f7a00870a79007a80174011a009904488127c1612089f0047820140122089b000381404111a04f90449802ac09fa089700d98050409da0895028281f541052088b03bb83094104e07d303ba822240116086f00418022401260a4b011d80bfc04360219010f80a2405ae0c2305d1809b413e6000d0005827a4008a02b100218309c06860349019180c7c10aa0a7f004a8091c159e03df052182c3c163202c7016182ad407a20a7b031e82844055d004382f98179c0586016d05288010a022b0805027e8225c09f2089300d981404111a04ed044a814140faa0829044581ddc184a082703e981dd41112086f044c8292c04760115019e80bfc113a027f058c8179c09260337029780cfc0ca6064b031a818c40a520abd060c80d2a067f0ae9057980d2a067b023b0525829d4015601b300a08098c04fa028301448308c1746021b0545827cc02fa000b00b8827a41426035700228010a04ff0899052581404111a023b008a813e4112600ab027e8225c0366050503ea820a4111607770612821bc113a0b1902f3809fc07be0343057182b3c053f00f301a6409fe16320c2501a780d4406de0a7f018f832dc05420b69032982ebc037b0a0d00dcc152c07050115844c829d409fa0897028082234028204f9044980e74070a038f01ba802c405fe026301448086a01630777043781f54113a0b1902f382ebc07be002985768194a000f008d004780264100a07d504148222c0eee00f50612802441136005d04488022c10de008500418022400be009300038028c0142009d004b8215415f60323019f800a4112e00b1024f816740b1a067d066b80f14113a0385056d82b7415be0ae100dc80d240ba20737008a822340a5e014386418224a022b049f06128352c0e66043c8058c00a40faa080504148222c10de0777044882154067e0897017e8309411360899053a8292c0286029f01ce80454093204930446808ec04c60289010d8224c0bde035501be809fc18d60205044e806f4163204c501ef802c4159e0ad1020a409fe112e02fd03bb821bc1116082903ea80ba403ae0691044a82c640377036301ef806b6159e0a7e808ac201410de0899052581f541052088b03bb8309411220855019f8225c05fa0143014f80e7414ea0323057d8226c104e07d303ba82224022a088d011d8098c04de0277013e809fc0512021b0449817bc06aa034301a4827f4067a01b900dd806b4113a0a09058c8011c07be0a2501ad40d0e15d60aef01ef4086e0366012180cd80802022b0805043782264149607d504148222c0eee0c25044882154067e0897017e8050c053e038501ce829d406460afb044d8352c0436089302f780d54184e037d008a8186c047a057102bb8098c05120167063580814113a01bd058c81324024203de80b3c22441116082900eb8077c112a04e100b381202022b05ef03158111c16e603ff0654804520437086f0402820a40faa088b044880e140eee0d4b01ce8225c113201430525829d405fa032300d9815a40c36061f011e815c40aee0263014480814040201d700ef8225417be04e102408309c02cf0b7901a0400a610aa089b0448821bc1116082900148127c0b3a01f900b3400a6100a086f0448800a4082207d504148222c0eee0855019f80c8c15f60c25044d8226414ea0a4b017c8050c053e039d010d81264111a023b013180a2405b20205010080b8403ae019b026a82254112606270316818240c060355065480df40792036301d980eb20437080501ce82264028602f90525829d411220323057d81f541052088b03bb830941136086f01a1822340436023b0131809f404fe0289019e808040692019b057582bbc190208928208c226c10de082903ea806e4037a01b3044e8224c163205e7032880d540c5a0b7105e08309a06870805041481f541116089101c281ddc1a96039d044c8050c05f20a7501918226c0686062702b48341a0687089900a180be414960a75044d8224411160829011e815c40aee0263014480b64040a02e100eb8077c0685) (ReplayFast.packedGroup 2 0x727052481abc0f92076b040481ffc0df20717035a81c640d9606b702f7817cc0bce06f1038981c7c10360a730134808f400ca005d0384818a4087a043b00198057c0c0a00d101fe804c40dda047b036a804a4025a06d10603814ec08a6071d038081b7c0d290043809f8093c003604a105248003c00860033028a804c40ace046b0237807a40872))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6fc808ac205c0f92080303ff8189c0c5a03e1011e818041782026905398194c103500f5835481b640e1606ab040b81e8c101e013f0373812840dd606b9040981bd40e22) (ReplayFast.packedGroup 0 0x506038e))))
def a9 : List (Nat × Nat) := [(3,0x4d01f80e406e029), (20,0x4001fa0fa07a02f014a07c), (33,0x85c41e10007f83e41d80e106c035819c0cd06483081780b805b02d415c0a80520288142092048023011207803881800ae055027813009002f0148098040011), (34,0x1e80ed05c02d4128034), (46,0x7f83e01e00ee07503981c00df06d83681b20d706a034c19808003fc1f20f507083601ac0ce06683241840b805a828813c09c049024011408803c01d80e206e03481600ae0550278120072029010005802200e), (76,0x9702b80dc030017809801c00d), (85,0x97044015c090037014006002f013008002200e), (88,0x3081440920488234114086), (111,0x5c415c090037014006002f013008002200e), (122,0x3fc1e00ee07303801be0db06d03641ae0d406982e010007f83e41ea0f007083601ac0ce06683241700b504f027013009004401e00ec06e02a8120072029010006002c00e), (136,0xa483300d805c028013408800c), (138,0x17008003fc1f20f407803b01b00bc05c02d814809803c01b80a003401900c0052018), (141,0x7c83c41dc0ec06c8340160070), (144,0x16007002000c205c02a8140092020), (160,0xee81f40ba055), (161,0x1f20c005e02e016a0a404c8150080034), (179,0x3d81cc0e406c034018c0c005982bc11c07f030817c09c040), (214,0x30816a0a50510248114086), (220,0x7f833c17c0a004f825811c01e), (221,0xf406b83081780b805a828813209704a0248114034), (222,0x3fc19e0be050027c12c08e), (269,0x16007002000c20550280134092020), (319,0x34019e0c205802881400920488228110010), (335,0x68033c1840b005102801240910460228110084), (336,0x3c419009103881700b004d0248110052011), (415,0x1da0a00488238110010), (417,0x1e80b805a825011a034)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2428011c2374116a07eb03c68210400460b3d019c8179c021d03398313818b40672057102bb81804038f0a69059d4043e0fd60841045a81e34167a048b046e812340bde0ccb00f0823d40c5201c7008740ce6091606270316815c40aee0601032c80c361676024382268163a03c30b3d02a08122c091a05ef06658149c0c52010f823781814066500c1800d8093c027e00df01344010e0476023d021e4008e1082078d03f5822d417d60909053981ef4149208dd045981fa40f1608eb000d8093c027e00df0134808ec047a006505fb818a40c4e003305a78181c0bde00510040804c408f608ff047a801fc14d200d10516828bc025a012902178114c03c20a91008280df4021e0357050480714009d001180038021c0106008900488017c0126008f00468022c0ed207c703ff820240ffa080703b58200c0f920c47040682c44008600a1004e8025c10020bb1057c81a2c0cea0681034781a1c07ea0815040d8205c14e60a4b019c82a6c0746038b01ca8090c10160149011d8098c04e60277014480b640046049301918030401ca081102f780d6414fe09ed024e80d24061a0a87000880f0c07920a2502d5832a407c20b3305b9816240c55049d800681274035e01bf05048011c009609e90010800ee13f2003a824ec081405c201d10163828e414a20be1001d40396036a01208060c205c102a014905258206c14e6023b013180bc405b20279013b820040f92080303b58201c0ffa080903ff81f1c0ed2024b00ed80ea405d601b500d7806fc054e02bf040882824093a0047003980d6418f60a7f04f68127c051e09e88011c205c102a014905258206c14e6023b013180bc405b2028b014480a0404f2080103e48200c0ed6080703fe820240ffe07c703b48203c049601db01d48080c05d601b500d7806fc054a02a7015c80afc10220a09024e8011c009600730112831ec090e0359053f827b4063a09e9001182884025200e500608298c14ca022a81acc2b3c06b203de824fc27b4063a09e901a4828840021048780ed80a3c070609e9018bc030c0251028f8510827e4147d024384ca820341536081705258206c14e608150400826240f9207c704c281da40ed6097f04c08260c130e098d04048201c137e07ff03fe8266c100604a5024f813540752080f019180c3c0692014f029a80b9405c201d100eb8077c04ce0813014780b64083202c702408121c145a0a5102d581694089e044b04c78090c139a099304f0826641736099f04ee8268c134e09ab04d8826d4137209bd04e08270c138a09c704e48272c139e09d104ea8275c13b609df04f18276413ca0a5f053082e7413a60b3304f340c3e061e0317053f414d614e6051586428081209ab080d025282a6c100207c9040181dac101207ff00da80704102203f702668131408d60359057082bb416be0b67053f80f84063a0b7901e280f24169a0b3a824fc1294102e0a73040a820040f92076b040481ffc0bde081100da80ea4101e032301ff80f1415a60ad5055a811ec0896041b820d812120753013b01258076c18b10339840b8292c10360a73040a81f24100607ff03d180154029e0339040580034047604f10131828d414720277014480b6400d60acb024e80f8407be035b055b80ea4155a0ac3055f80f4416f20499026e8204a093b081b02f7817cc1022049b80da80b0a070701db000c8081406cf09e900d782eca06730817040a81e8c029e005505258206c14e6080103e48200c0ed6080703fe820240ffe07c703b480d9c101e048d01c1810e40c56035b056d82b3c15a20437053f809340b5605a5019c8107404ce0b3b01e480a240c060a870409810f4093301d700cb8080a06b703e101ef82dcc06b5043980a78292c14e6023d02c28358c04c60a35051c827e413f60277016c801ac000a09e90023828240552041180d780b1a070705df01ff810dc0562038301d482b8408210437856d82b3c078a04158194829fa070703ff02ef80ac4070603a9056f81046158203c481ffc16ac0b4a047a81c1c177c15ea02b1056a80ea408f60ac10561816ac0836048081b3c205c102a07a300a78292c14e607c903b58201c0ffa080903ff81f1c0ed2024b00ed8099c04e602890102806d4035e01bf00e082044141205ef01fb8011c098a0359053f827b413d201e980048045613f200308021c022c011e080305888001c101a0c4703e481dac101207ff00438021401060089004681b3c0122005f0049802ec103a07a3033a82924189a036b05be82ec41a5e0ae3057382ba4160e0817002180154029e01150407807a41016023b01c180d9c0bde05e704088206c072f019b01c6c29cc05fe01b500a240e0e0cea055f01c68156c0aae0397023582f9401fa0ced0300811ec16760b410313407a60f460055040e819d410060b11040681f240ed6080903ff807a4091a036702f780cdc10210367831680f8407be060101adc0f44156e033d855680ea2066f07a3002a82074101a07c90401820240ffe05df02f78179c103601b5015880ea4155e054b0293833b408de03338226811ea05630aab055b8305a022b081703d18053c14920803000d8093c01be011502f38206c14e602af817f8099a03d3067502af80e340ab6055701cb811ac08de0be501fc818140c020b3b06038047616b206668021c205c0f460a49040e819d410060b11040681f240ed6080903ff82054071a039701d28010c1016014d0006808ec0366080f02998123c19da0be502b3803f40c020513023d8206c07c20a7305e0804740cce0a3502d7801ac04ee011480d9c29240036024f00198037c00da026900c1c28dc00d5004383ff820241006081d040a832ac102e07a3052481c840d9a07c903b5803d4101e0043000d8093c027e0811006f817bc022900f5829982cf2008707c901b38249c1026081503818205c0d8606bf03d182924101a080303b5820240ffe06e1036281b240d7a06c704078006c049e013f01998248401be011502f38206c14e601410134808ec008600f480a0c05040df5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7bd0524821fc16220bfb01f4831cc07e60b070484808ec16fa014d000683134073e0c4305398156c04d200790019801b41982003f03c681fac000e08dd01c880e1c15b20ae906978030411d605af01238043c012a009b045a822cc107e07e903c582104010a05ef047a810bc036201c5023d8282419da004702a1827a411fe09ed00648000a0ab70a490139809dc09ab0031024fc28d400d5042f804580234012600910627821fc0be6005f03de8292416220c7306978310c189a039f05fd80fa407e60b070484829cc018208eb057482b64070e039105be8001c11ba08b503f581e34108205af0123801e40066006d0168801ac146602c50087811ec0c0a0ced06848150407870643055a4043e180e) (ReplayFast.packedGroup 0 0x217c017c0116008d004980244189e))))
def a10 : List (Nat × Nat) := [(8,0x7c836018209801f80e406e029), (17,0x4001fe0f907803b01c00d806482f81700b505702a813c09c04c824011807e03e81e00c004c01d00e405e029013008003c018), (29,0x8801400600200088038010005), (33,0x6c03401920c604401c40d2029), (96,0x7802b812007103601a009e0300178098040011), (114,0x16007002000fa06102a8140092020), (122,0x2000ff07c83841b00cf064830817c0b805a828813c09c04902280fc078), (135,0x7f83b81d80eb067833415409e04e024811406a), (138,0x8802400a00300100044010005), (142,0x8003fc1f40eb06f032c17c07e), (160,0x7740fa055), (193,0x9402a00da06801800a404c008), (217,0x1e00ae05402400e2068028013c05e0290130080022008), (227,0x1e40e6072030814406b), (240,0x10007f83f01f20f507603801b00cf06683241840be05c02d414409e04e024811808a03f01e00b804c), (244,0x8802400a00300148080022005), (289,0x7d03b81d80eb067833415406a), (327,0x9601b007803001500a4022005), (343,0x17007801f40e206e03601840a0030), (344,0x7902f01700b605a82901440a104e8248068032), (390,0x7d03c81dc0ec073039019e0cd06102a814406a), (391,0x3241840a20490244114089), (395,0x14e06701b80bc050027812401c007), (409,0xf907a839819e0cd065830816a0a2), (411,0x4001f20f507603801a00cf05f02f01700b6052028413009004601f80c205502600d0064018), (412,0x4001fe0f907a03b01be0d806783341920c205c02a8144078), (414,0x3801760a104e0260120020), (428,0x3d01aa0bc05c02d410a034), (429,0x7b83d01c00bc05c02d816a0a4051028413009204800d0064020), (435,0x3e81840ba04201d008803c01c009002800c004), (449,0x5801c008003f81f40c205002781080740220100078038012008803c014004), (454,0x3c01c007d03881a00c205802a8140060020), (459,0x3c01c007d03881a00c20550280124060020), (468,0x3c01c008003f81c40d806102e013c060020), (481,0x7f83ec1b409e04e024811407b), (511,0x7c83d41de0cf06102d415e0a2), (520,0x17c07e02000fa07a03601840b603c), (522,0x67830815e0a2049023c114084), (525,0x77039c1a00cf065032411c04e), (535,0x1f80f907a830413209003f01f40c004901f80e406e029), (539,0x77033c1840be05a82c015e0a5051024811402e), (540,0xfc07c83c01d20cf06482bc12008003f81f40e2061027010807402e014809804402000f004802200a), (579,0xb00538258102070033810007f03e81b80d8061028013c09204201e00e806002a014808804001e00e004802200a), (588,0x16007002000fe06102b8140092020), (589,0x17c07e02000fa07403601840aa03c), (590,0x5f02c011007e038011c08003f81f40d8061028013809204201f80e806002e014808804001e0090044014006), (591,0x9402a00d0030014809801a008), (618,0x94044015009003401400600290130080022008), (650,0xfc07c83c01c00be05c02d816a0b0057828813c09c049023811408003f81f40e206c03081780b805002100fc07403401900b8052022010007802400a), (666,0x7e03e41e00e005f02e016c0b505802bc14409e04e024811c08a04001fc0fa07103081780b805002100fc07403401900b8052022010007802400a), (685,0x2e20a804801a00a00290130080022008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f01048073414110709867a80f8c07be03d505e0811ec0dfb0605033541b6e148e06d3017f8099c04c6024f011d823220da70a47047882354047600c0823ac291c0da606db017f8099c04c6024f01298091c00f2023b011e80194006602110371811d410a2079d047282fac1a96048d0021411d6047a062702f7818a405fe0607023a820ec0d4e083c837bc064c04010475811e818a40c0a023b03718189c08f60475054a82a5c0efe058f024681964090506e3858d82c74114e044582468111208eb023d0314818140c4e0beb06a5811ec167a00430603811d40b1d06db852381e64109a091b04608238c167a0beb06a5812340916033900218332c04d20629012381b560c0a010f023d41b4e148e0695017f8099c04c6024f003c808f400ca08f303148189c0066060702f78084411d208e70353c064c0d3f01b5010041a56148e079904268246c118208f105f58006c0182023b011e801940c52062705fb800cc0c0e05ef00c68241411f601d500c98336a0047008b00468024c012200110627821fc1622002305de82c140732002d805180fd20047008b00468024c012200110627821fc16220007046e822d40fd6078d0459820fc0fd2078b04208020c0d8a00870042802240e3206cf002f8023c0f7a0a4900118028c0142009d004b8300410ca0675034081a3c0d0e0af904868242407ea0a7301cf80e44070e002d046780534047604f100068098c140209f90139809f405b202f102ad800cc038a08eb0312c0cc41aaa040f8565827b413ea0a7f007780d440632040f01844079e058602c702f980aa407be0a0901a88078e008e0a7f04f6827a2038b0a73012580ae40b19002d84848243414e60723043281ef4149208dd043f822d40fd6078d0459820fc0fd2078b042081c5c0d6a0beb03128352c091a0043022380714027e014d021e8110c0c36057101fb80fec11ea0a7f04f680ca40c86024d0135809cc04ee0279016c80bc4198209e900128011c00e2002100d881a44005a006106438196c0c7a02c701e482944151e0a0901be8079c03c60bdd047f41a4614920039824f800e20c87011f024282b4c08ff044b055a407161082078d03f5822d410fe08dd043282fac091a044704848010c0e0e05d90486829cc0e2207bd05248098c0ab6047f00e2417660e16024d03864111e1596058501dc8111c075604e381fd829fa08ff08b3041f81fa40f16000d000480014088609e901fb8011c036208f480e2c0b6404e6090d043281ef410fe08b503f581e341166083f03f481e2c108201c50189828e413f209fb016180b1c0be602a905048011c13d209ed023ec29fc07af0acf01a880f7a038b06fb016c809e404e608dd024681bac1082078d03f5822d417d606a9035c81c94121a071f043281b040d9a07bd052481abc10fe08b3041f81fa40f160705037081b240d7a06cb035b81b1c038a058d038a8019c001a00610004800140d7e06d9021e8110c13d2061b02b8815dc07ee03fd01fd8011c00e206f1047a81b4414fe063d030180a5c0652011f035680f2408fe047d02d282a3c0dbe0b3b01be80d5c0d6204e301f082bac15da03d68271c1c040dae06f905bc82ddc0dde04e3038e81bd40d3d03d7857a811bc07ae0527059182c9c0bb1062584848243414e607bd0524821fc1166083f03f481e2c11d6024b009f8099c04e602d90178807140c4a02b900048001413d2004700d8823d406aa03f7028e8131205730033001881684003209f904fd80ae413d202eb00f2c011c03ca0a088312c21fc1212090d0539823ac0f7a013f05248092c04ce01c5017880b64051a0279013982194116a07eb03c6822cc107e07e903c5821040b1a006500338003400c200090002827a4008e007101118180c0c7a06430312828040cb60c8700f281a36058e0a5105044190e17d60aed05af80f7c0c8603510328829fa0c4b090903de823ac027e024b042081e340fd608b505f58219415ea0acf053f819440c860625047a80d5406fa06898547819f6151203c88312c0a64052e06248328c15c4084a0bf68321c16d4023d063d851482b4c156a0a110504827ec14a20a3e8312c24240f7a08eb009f8092c1082078d03f5822d417d608b3041f829a4166a0ad5053182bd4045e0ca105678035411fe0a7f05fb80d8c0c13061b00f5c136c09b201eb02a7c2ca40a9d058d8019800c400320a3904fc827ec13d2058d01634071605b20273048681ef4149208b3041f81fa40f1605ef02f9823d40b42006100048001413d2004700388180c036301b100e2828220c0702d9013c80b0c059a0a3906434168600660031000c828e413f209fb04f480b2c0b1b004702afc0aa4141100238045802340126009100088313c10fe0b11045a81fac10820083004482fec18e603e901f982ba40046090d02f3814640c6606528011c022c011a0093004880044189e087f058882fec07d20c7301f982c1c12120c43004a8026c15d20ae7057182b64189a038701c880e7c1a5e0b7d03de82924116a07eb03c6822cc107e07e903c582104000e008700428017c011e0a7300118233c029a023b00068030411d6055b0134816bc04920247003c800cc00da018d0035833041446055f02f382ebc0c5a03df03338181c06aa035102a6823fc11ea0a7f00ca827b4030a09e900ab82ea20abf008b00468024c01220011062781ef410fe0b1105fd80fa418e603f3058382424011e005f0003834bc18860c4d01cf80e44070e0ad9057382ba40136009500118233c029a0a490006808ec14e60b7d02ad809a400f20033007c81aac0f1a07eb046e8030411d605af01238043c0e1a06e5035381c1c0dd206db038881ae40d860ae3035f81b340e4e07210357822d410820705037c81b84010e0717004281ad4010606c5004481b240e3206bd036581adc0d9e06c7038f810bc0e2a0627031680f8407be0b47030381804178203d101ab80d54167606f5047f81c740cce0ab3035881bc411ea0b4100ca81534098201410369803b40dfe06ef006581b5c0d35) (ReplayFast.packedGroup 3 0xef02d90144809e404ee0273052381a5405fe024900608156c1982078103f0820d4115200610002827a4008e01d30504827ec14a20035003b828fa03a708ab0479820dc035e020500e68074c07ce08e88124c0bfc148e023d00328189c0066003102f7817cc00360a39024d8239a01b30cf50523811d40db600d9017f8099c04c602530123808ec047a08d704178228c0ef608c7031481b540c4d00d9836d833d4148e079904268246c1182079703fa8212c117e08e3046a808ec001a00c101348094c04920247003c8043c006600510036803e404220cc10035828cc146a070901ab80d5406a208fb053f8066c13da00ed04f4810b4008e00e1006c81c3c0e2701ab00db828220e1f))
def a11 : List (Nat × Nat) := [(17,0x7c836018206001f80e406e029), (22,0xc105e02e01600a003f810007e037), (28,0x94044015009003400c0052026010004401c008), (59,0x2e210007e03e41e00e006c03381920be05c02d415c0a804c824812007e03c01d80e206c030814007e03a01c80bc052026010007802c011), (108,0x2e010007e03e41e00ec070036017c0bc05c02d816a0ae05502a014809e04e026412007e03c01d80e206c030814009803f01d00e406803201780a404c02000f006002c011), (216,0x8d01f40ba05501d007802400a), (226,0x5f82f811007f03f012008003f81f40ec071028013c08403a018008804001e0090044014008), (241,0x46c1840a204902281080420110048014004), (242,0x10303f817c09e03a00f007002400a), (243,0x5f01f80f906102f01700b5052028813209204502000fe07d036017008403c01d00d004401e00e0048014004), (245,0x7f03d81c00d806b833818c09e04b01fc0ac04f), (292,0x2f811008003f01f20d806702e016a09003e81e00e206c03481840a003901780a4040011), (348,0x17e0be04401fc0fc04802000fe07d03b01b80d805d028013c08403a018008804001e0090044014008), (491,0x3d01780b805a826410a034), (519,0x2900cd064030816a0a9051026412408c04501a00a0049007802000e004), (546,0x74036019e0cd0648318188048), (547,0x7c83601a00cd06483181840b805a82c015e0a90510248114088), (574,0x3d01840bc05c02d4144099049022810c034), (575,0x6783341960ba04f027012408a), (625,0x66832418a0c20510248114086), (679,0x3f81c00df069833813c05e), (687,0x11a03f81f40f603a00f007002400a), (710,0x17c08803f012008003f81f40d805c028013c08403a018008804001e0090044014008), (720,0x17c08803f012008003f81f40e806c028013c08403a018008804001e0090044014008), (748,0x7bc0fe071), (769,0x2e212a08d03f010007f03e81d00d805c01d00c005c024011007802400a), (772,0x2020fe07c83a41c00d806b833818c09e04b01fc0ac04f), (786,0x2900cf06683201840b505782a414409904902301140680280138092042017008803c0120078028010004), (798,0x12c08d02bc15609e04e024811407d03600e806002400f004802200a), (801,0x7703981a00cf066831817c0b605802bc1500a204f027012408e045013805c026), (808,0x7c83c01ce0e006c0338192090044021c0a0048), (830,0x5f02c015e0aa053025c10e02e), (836,0x2f81600af055025c10e02e), (838,0x17c08d03f010007d03d01b00b805a01d007802400a), (840,0x4a02200a804801a0052026010004401c008), (847,0x16007002000fa06102c01540a0020), (851,0x16007002000fa06102b81540a0020), (873,0x1f80f0067032015c09003e01c40d802f0148098040011), (881,0x3a01b00cf064830c098048), (891,0x16007002000c205c02b81540a0020), (894,0x8003fc1f40f9077039c17c07e), (905,0x8d01840ba05501d007802400a)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85103478291c0a8a08d705f58179411e603d301c382f1a0bcb0a7300a78291c0036024f0133809cc05120033001a80024000a09fb04f48011c141201cf02edc06bc04090545848a829cc0f8a014f0443808ec0bba0263056580a24190600e5047e40f4e122a0a7303e28053c110e08c503fd81e7410a20beb02468352c00860263014480f4c083200e50565834b207a7048d0428823140ff6079d05f5810f40886061b01fb80fec11fa0a7f00da80804040a019304838151404b70363026c401de012a00230045802340126009100088313c000e008300448017c189a03f3069780e7c07220387056c82ba4160e007703b981f44104a08870440821dc04b60a730442834fc175e05db01e940ce607ca0ab4812dc0fcc160e088103d58053c10ee0887041281f440ee60873057f82ba415ce0ad905238096c0e6a0baf019c821d40476041902ee809a405fe02530123834fc021e066b02ed8179419f5033985d781234067205db032480f4e07a6064f01f281cfe0a1a0ab48324c176c0c9203d3023780f9408fd0735844081eac029e0885017f8177408670875043b8221c104a07d103b9821cc17d60433019cc189c0c5a033902b8815dc0c0205fd807e82cea0bbb023b020c8098a0867087702468209410e605fd02ee80fdc0bd60443021d811c408660695822682cea0bfb048d04408221405fe0887043d80a6c036a0695011e815dc0c2e026302fe80a2416da020502a6819a20d2b0629021d81804097b03f902fe411d60036024f006f8099a04b7088103d58053c104a07d103b9821cc148e0879000d8093c0182023b011e8019410ea0629001982fac0c0e013105fb821f4047f00d100c4c07540251007780468024c07e60b07057482b8c15b20011004580244189a038701c88008c000e0cf500f6801dc047e076503e281efc14e60188811fc024c012200070011800440116008d062680e44070e03f3056c82ba4160e0ae3067a807b400ee0a3d051b828c419060aff01cf834bc148e0c4f002f811d4108a08df048a81e441172025b00b781ca411a2000d011f814a204b70b0703c88245411be0ad90574807b411da001b001a802040422007f012d812f40bce0baf0316819540cce06070286807740aa104bd8583823dc11720791048a8237c108a0ae905738244c036a00d9048082f3c0da6054904688066c04110475851e828dc1462008b0049833d4148e00070041802240122005f0539811d4097a069505d081c260bce062d01f08194c170a0bc0834ac1e64109a091b04608238c0e52023d00b782354001a052980188137e00da006a825ec1e0c11e2017d0479411d60036024f0160c00d404930081003f407b603da07a703d881d940f8a07bf03da80524027607b300b781eda03db014f009e8052c108a08df048a81e44117208ed0468805be08ea0728803bc022c01260011004680fcc15c60c83067a82c1c15d20ad9004883134070e039101cf8008c189e0007003b81d940f8a07b503dc805bc031307c300bec179c0e95016f83df81f140eca07b103d38291c05fe01b500b781edc0e52023d013180a2401ca0201010281ecc031206da80b7c06d40f7e02ff03e28093c04ce0289006c8081417e607ba803bc022c01260011004680fcc15c60c83067a82c1c15fe0ae9056c80244189a038701c880e7c1a5e0095004d8291c00460c4f00038021c010a008300448017c011e007705d08179c0c4e062d01f080f7c16e6035701a880db4178203d1032a8194c15620ab300e0814a403da091503c78210c116e07ed045c823dc0c0e0a7f0480827b4049208ed034a82344001a023f039b8064c01ca020901608073402de003104fc827ec1769016f807c805e401da017d00b740926160e090100c982bfc148e024903848003411a101ed8523808f405fe00c10131809dc0512041902ad83304040202050002806240e6a01ed00f7c10b411ad01ed836d81e6c0ff2084f04618231411fa090704f48352c0a8a01ef026f807b402b7015b025e41cd611e601e18303823a200ef03f305718320c19ea0b07057f82ba415ce0ad901c380e44073e0d2f0523801dc108a08df048a81e4411720913047b806d403c208d100068066c0e1208ed0394808fc0e6a054d010481cde04220215026a41cd619ea0ced007e82f940b12047b030082d0407c203d1055981cce0a4e072f82358116408d9072983148189c0c0a05ed023d8115c0e1f0a69008741c26160e0915000d800cc042200d901048240417e601dd05e740786122608f700da822e40f220915046f821140da602490476807840d2b0339059e409261202019300da81fb4116e084303c782454148e001b012481a540012000504f48011c03aa00d9010880884006a018504fd80554141106d3830382f940c52062d029f815c408f6057b029382d64082f046f020b811b20d2b001b00da822e4122a08450523800cc00da0081010880b4400d60a2b0519801fc04b600d904808181c0c52062d02b8815dc1949024982c3801940c520033030380844120200d980ea831a200ef0c83006c80a2400ee0249020c8235c11aa082f04518232c05fe01b50102808040a9a018905f2810b60c0e08cc820cc08ec001a055a8124c0b6404e60a470369809240182055b00068232200ef02d90144809dc04e60c83067a8291c00ee042d00608156c1982000d0007800140d2a02ff01f38081404020189038482b2410a2083d01f1815340832060701b6813620e1302d9013981b6c120e079b03fc8213c1186079d0462823940832054504f48123403de0443021e807b407f60571052d829fc075e02c701b1828e40616032d8196800d20db7054d036d82c74163e0c56836dc2f94167a06d5830381e2207cf01b500d7806fc0f0a03e6834ac1e64109a091b04608238c03a60475859e815c40916057b019c410b6148e023b011e801940c4e00330018817bc0be609f7000b828e413f209fb00e980bfc058601b500d780f9e115a07e3041c82ed203a706e303cc8213411c60beb06a5812340879) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x681034781a1c10a2079b03fc8213c1186079d03fd82314110e07c5048a8239412360a73032480e7c00a603f5057182bfc190608fd00da81e0411e6078d046b82fac178e078883c6c06d414e6014f0523808ec001a019b0131809cc04ee0289016c8330400d6020b0519828d4058e0037052d81e2e002e0bb483c4c2454029e08c503fd81e741186084f03fc81e6c10a20beb02468352c179a037b00218241c06ca026300c9827b404ee02890105833040f0701cd05da41e0615f2091503e28053c118a07fb03ce82144148e001b05ea8099c04e6027b0144801fc145e0037000782f34120e074d80ea81d1e0326020a8324c19d40d02091b0343824540f8a0887046281fec0f3a08c3042781fe40f36) (ReplayFast.packedGroup 1 0x64985f581b4c10c601d5006c8064c0442028900c08098c01a2023d05fb401de0046008b00468024c0122001106278001c010a0089002f8023c148e009b004a801dc0cea))))
def a12 : List (Nat × Nat) := [(59,0x7c83601820be05e02400fc03f01c80dc05e029), (108,0x16007001840b805702a814009e020), (173,0x7903681a80d306102480b6055), (183,0x8003fc1f20ec06c033c19a0c906102f81700b5055028813c09c04902280fc078), (190,0x8003fc1fa0f907602f016a09e04e024811407c), (196,0x14e06701b80c2057028013c08c00e), (233,0x7e03a01b00cf06482e016c0b504f026412407c0260120030016), (240,0x1fe0f907b83380ac04e), (246,0x2000f907803b01b00be05c02d415409e04e024812007e03c01840a204c), (247,0x1f20f706401f80ac048), (287,0x14e067031c0dc06102b814009e00e), (292,0x8882b80dc03001780a804c00e), (301,0x7b03781b00d7063026410e056), (352,0x5702400dc05001800bc054026010004401c00c), (406,0x2200cf048023c10e050018008002200c), (412,0x3e81b40be05e02c815409e04e024811403a), (489,0x2020fe07c83c01c00d806783341920bc05c02d813c09904802000fc07d03080d00600290130080030016), (499,0x6a01f40c205d01d007800c004), (523,0x3b01b80cd065032411804c), (524,0x2e20a804801c40a00490148098040011), (534,0x1fe0f907b83200ac048), (537,0x4001f80f907803b01c00d806782f81700b4055027813809904601f80f006c030814009804801a00c0052020), (570,0xf00570240100071036014009e0300178098040011), (606,0xfc07a83c81a80cd0648314168074), (623,0x8882a00d00300148098048008), (660,0x5402400d005001800a404c0240100044018008), (674,0x1fc0f907803801780b804c824010007e03e818409203401800a404c020), (749,0x16007002000fa06102f016c0a0020), (750,0xf0054024010007103601400920300148098040011), (754,0x1e00e004802000fa071030813c08403a01780a404402000f004802200a), (766,0x4001fe0f207303901bc0cf06102f814409e04e024811407e), (804,0x4001fe0fc07c83c01d80e006c035019c0cd064830817c0b805a82b814409e04e0264124090046022810007e03c01d80e206c03081700aa050027813009003001700a4040016), (842,0x7903981c80cf066832c1840a2), (874,0xff07c83dc116056), (877,0x10007f83e41b00cf06482f81700b5051027813809203f01e00be056), (900,0x8003f41f20ec06c02f01700b605a829014409203e01e0068032), (903,0x3fc1dc0ec075833c19a0aa04f027012408a), (916,0x8003fc1f20ec074036019e0cd06102f81700b5055028813c09c04902280fc078), (919,0x3b01b80cf066831011804c), (921,0x7e03b01c00da06a033c19a0c404e02300b804c), (922,0x8003f01f20f007603801b00cf05f02e01680aa054027813809904802300fc078036018409803401800a404c020), (923,0x58415009003401400600290130080022008), (927,0x7e837419a0ba04f027012408a), (931,0x16007002000c205e02e015c0aa050), (934,0x16007002000c205c02b81540a004f), (961,0x30817c0ae04201d008803c01c009002800c004), (965,0x2d010807402f0110078038012008803c014004), (966,0x1f80f007002a012008003e81c40c2055024810807402f014809804401e00e004802200a)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f7015ec177410b502b983d48053c0ede081f03e581db40f9a0859042b8208414e60a4b01e9828e414a2060f02788081410b602e500e882fac091a0d4b013382824087a00430139809dc008e0585066082e4c006101cb85398292c075201af01714031616220687034781a0414820ae301f882be4190607a90433821ac10c2014f0539831fc036a020101e9828e40c1d006f803b8025c013a00a100518008c0116008d00498024400220c4f00038021c010a008300448017c011e0c4d01cf80e44070e00c5043881dcc0fa2082503b881f3c104607ab043b8214c14920af906978290c15ba0aef057882c54161a0885055a80bdc142201cb03f4821e403b6013d02858194410ea000d039a809640b32006f051e800c4042202ed010280af405d5006f8006804f405ee0a4903a4806fc141200470039801bc042202d7017780ae200df000d009e80bdc1492006f0243c00cc006209f901c1401be027a01db017b8292400ea013101768121c05d60a6f003741d26027a01db017b81d24040907eb809e80bdc036a00e503a4c084405ae058c839ac0f1c0e9205d28285c209410ee085303f4821e40a16073483f4c12440b3a03c702eb81d260766056d008f41cd6110a0a7303d58053c05ee0a49043b8208c0f9e077104388092c03b6053f0102806d40382087b032f821d40476000d0384c09b404e602d90178807120cbf04a302f8c0fdc08d5053f8125829cc14920211014480b5c05de01c50032809b20a17059903a48047c0ada017c80e5c2844110a02f703d58292410ee082303e781dc4104a07d103b9821cc10e2088100a7829cc039602e3043c8112c07a601b500df8070410f60a090237811b4008e048d0204821d4099b0a7f02788101e13da03ef84fc827a207a70a73017b835a4177202048171c29cc029e02f705248092c0752026700df809cc05b202f1050482e5c038901cb84428220414e602f704298209405d202e301dc80a2405b202050165806d410f605f10313818b4168e065f00b7c0f1c0766011e8062c2c4416fa03f306978290415c60ae7057482c1c104207cd042e8320c10c200c50384821aa018b07a904338053c05f2076f040f81f2c0eda07cd042c8215c10420a7300da817740752085b042f82fac091a0d4b03248010c14fe026304f6809d404ee0289066080804040a09e900c980744008e0863050480d8c13f60a51002780d5c06f9007786338008c0116008d00498024400220c4f00038021c010a0077056e82b9415de0af1058882c4c162a0b0d05dd81dcc0fa2088703d5821dc110a039f01c380fbc156a016f02a0821e4018a085302cc830d2018b0887043b8150410f200c505398142a018b07ab0443821dc0a820879000d804f41492082504398194410ea000d0019803e4042201cb01e9821ec099a040b020381e740b0200eb00778065c018a087d0270c181c096f053f00fbc12dc09c101cb83d58221c10ee0541043c804f41492001b0328821d4001a00330108803e4104a087300e581cd410f604cd02058101c0f3a05810075807dc032e0c6f06a241e760c5205d303c0c18140c020c6c839ac221c01b2019b043e808240c0e054905e282fca0ca3057d05c7415060a82044b02488165c0cce0b2702374142e05fe07ab00a78292410ee08870412821cc0036024f0285809b404e60289001980f4c001a087b043a80fdc0999050b83d58053c1492082503e881dcc10e60581011d801940c52087500198181c17d604a30098821f4008605d70219c07541929016f8045801dc1622077303e882c4c161a001100468024c15ca0bbb01c382ad4142207ab052480fbc073e0b1504428221c104a0af1057782b740046009106278001c0112005f04408053c14e602ff00b78214c0772027301448142c01ca03d30219821e20a170853044081eac149208770443820940fa207730439821ec099a03f70204821d414fe000d02ee80eac0066032b819580f22099b050b02368114416560b2f0596819a4099a06050300817ae0bd60b3a81e9c06d407a503b98131801a4077103d384438081401b201dd043e82f4417e503b981338098c0b62023d008f805f60c0a062880b7c022c110a0881017f829cc0f56014f05248208c0f9e077104388001c0122005f00498026c012a05e5043c81cd4086600690033813c404c609f904fd809cc1412003300238005c13d1007780118022c011a0093004880044189e000700428020c0112005f0047801dc02de0675034081a3c0d0e085103ce81fec118a088703e2821b411ca091b052482be41776039f01c38151411ae0beb01e9805f411fa05ef01aa8320c06b2037d00f6c2b6c0d120a7e80bec2144118a07fb03ce81f1414920545046b82fac122a0a7300a78221c036a01ed00be82b2c0b0a064905fb80ee404a30a93053f405f611e60851046281fec0f3a08d705f5824540f8a014f0524821b4110e0781056d82b3c14fe0651008f8094404ce028900be41e260c3604d883c0c23cc10a208c503fd81e7411ae0beb048a81f14029e0a4904368221c0c920a7f032881e04023e0af502dac094416aa05b483c0c2454110e08c503fd8214415aa047b01f080f7c1952036d05b982de40c56023d013180a24040a00d900ee81374120d064984f580d440a3303fb0184407b611e60851046281fec0f3a08d705f5824540f8a014f050082a740c1e0a7f00bec081401b201dd048380d8c084604d9030d82fda02df007700118022c011a0093004880044189e000700438021401060089002f8313407e60d2f01cf80e44070e0a41056c82b8c15ce0ae9057f82c1c10a6086d03e681dbc10ce0c8300b7829cc02fa086a80b7c1f3410a601ed042e8219c0ede07a9042c8208410da064900b781ca410b6023d02ee8106404d202ff02d7821ac0e1e05188324c218410ce076f03e6821b410be064902f382ebc0c4e062d0329808f40c0e02ff00da8098c10c606d38144803620c93085f04308217410ce076f03d481f3410b208210436821ac05fe01b502ee8192410b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1c1046d80afe0bde035506418309c09920ad1021b82de40b56034080d2c053c14e60a4b01e9828e40c1e031300d280812009302e501334005614e60a4b00ed80ea40496013b00da806bc037e01c10133809dc04f202f1017580a9c057e02e303cf81e940ec607b503dc828240bde035506418142c0092007301a182894159607b3063d808ec147e006b00058005205c70a73052580ea4038201b5009d80b8c0e6a0c83028582b2c0bba077903ec820b4114201ca839ac29cc149603a900da822b40fc6083903c28072a0a1705ef01aa80bb607ee04c48171c1df40fba083104528072a05730a7305258215c0f52076d03e58207c10ba014f00e58217c057201b500e0821840bde03550641813141596) (ReplayFast.packedGroup 1 0x12e13ee0a0900238012c00420331041a822a413d102e384198229c0fbe08d903be81f74106208a503bf80694036a))))
def a13 : List (Nat × Nat) := [(10,0x1fc0fc07c83c01c00d805e02e016a09904802000fe07d03b01c40c204f02600e806802e014809804001e), (36,0x2e00f004001fc0e206c02f814007e030), (37,0x2bc0b404e01d00b803c01c009003c00c004), (55,0x10007c836018209001f80e406e029), (59,0xf906c030412007e01f80e406e029), (98,0x4041f20e006c03041700b5058826412007f03080fc07203401700a4040018), (183,0x7703a41cc0be05b02c015e0aa05100b8052026), (190,0x8003fc1f20e80738360170078), (210,0x7e03c01c00cf057824010007f03e81c40c205c027010807e03901700a404402000f004802200a), (229,0xfe07e03c01c009004001fc0fa076038818409e04201d00a404402000f004802200a), (246,0x30817c0b00578294144097049022810802e), (251,0x7b03781b60d806b835418c056), (296,0x31c1840a70510248114084), (348,0x7f03f01f20f007003601780b805b02d415c09e04c824010007f03e81d80e206102600fc07403901a00b80520260100078030016), (350,0x3c01900ae0540240100071036014006002e0148098040011), (351,0x3e41b80d806a833c1840be05e02e016a0b00578288132092045015006802e), (369,0xfc07c83c01c00d806602f81780b805a82c015e09904802000fe07d038818409c04c01f80e406802e014808003c011), (374,0x7a03701b00d50668324128054), (405,0x5f02c015e0aa053021c05c00f), (476,0x5c02000ff07c83c01b00be05c02d81600af055028810007803881b00a003901800b8052026), (489,0xfc07803800fe07d03881840b805001f80f0060020), (503,0x8101080440120088034014006), (515,0x81021c084022009004401a00a), (537,0x14e077831c0dc06102b814009e00e), (579,0x160088038012008003f81f40c20500278108074030011008003c01c0090044014008), (603,0x7f83d81b60d806b835418c056), (614,0x8103c01840a2049024011408404001c40d80500248108052022010004802200a), (624,0x7f83e41b60d806b835418c056), (645,0xf906e03601aa0cd06482d4132054), (652,0x668324148094046022010a004), (671,0x16107f03f012008003f81f40ec071028013c08403a01c80a404402000f004802200a), (672,0x4001fe0f1076036c19e0cd05f02300fc04c), (730,0x7f03c01de0ed07303380e204f), (757,0x7c83d41e40ea07303541840a2), (760,0x7603701aa0d0066832411804c), (804,0x66832416a0a404c8230110085), (808,0x8003e41e20ec0668324160070), (815,0x7883b01b80d5066832411804c), (873,0x17107001840b805702a814009e020), (900,0x3f81f809004001fc0fa07603881b80d8068028013c08403a018008804001e0090044014008), (922,0x1fc0fc07803801a809004001fc0fa076038818409e03a014808003c011), (932,0x3f01c009003f81f40d806102e013c08403a018008804001e0090044014008), (960,0x7f83e41ee0f107783901840a2), (964,0x10107c83a41bc0d806b831812c056), (974,0x2000ff07c83c41d80e807203601840b805802880f0070), (1012,0x4001f20f1076033c19a0be05b02c015e0aa05100b8052026), (1013,0x7e038012007f03e81b00c2055027812408403a018008804001e0090044014008)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16100a58054c0db208d1037582fac1a9606a9036b8111c087a0443035f8186c0c3e058702b8815dc07f603f701fe81c540e0e0a7f0378823dc0da209ed019481ab40c8605b302d281c2c167601df00eb8064c0dfe020701088084c042a0217010f80bbc198202eb04f480aac055202a700128011c00e2010d038e80084141201070348827ec14a2004f036e80184190e02b701ab805cc0d66015900f1c1bbc0d4101df8194827b4117207ef03c88211411a20d4b05f58240403c60363029e80c2c09b60ab501e082de416ea03e480b0c23b412260867045c81fb4116e084303c781e44108a07bf03f78058414760a3d01898084405a2020501708075c03be02c90480817cc03c600e5047b80d5419060359061382b44086e0a7f02d58169408520363059d82dcc09b101e38480822e40f22084503f78234417d6048d06a58110c0662043c80b0c1efc149209130433822e40fda08b7042181e3c0f22084503f781b1c02c2000d0132828e413f209fb015d8081401ca01d1047b828240bde035900f140aee042202d7001980b1c03ce02a905678012c057309ed053f4099611da0913043381fb4116e084303c781efc0626003d00368084405a2020501008039405c201d1047b80b1c0bde0a33052882824008e004d05504058611da06e504898219c117207ed045b8210c0f1e0791042281efc0fde0711039181b040d9a06af037c81c5c0d6a06c9036581adc0db208d105f5812341a9606a9022181b5c088e043d01fd80fdc07fa061f02c3815c414fe06f1047b81b440e2a09ed019481ab40c8605b303858058406260a3904fc827ec13d20047050480aa403a202598163808ae05e602ea80b0c1c1c0d7e06e9052481af400da0211016883304040a016104f48074414a20bb28092c1efc14920913045c81fb4116e084303c781e44108a07ef009e80494036a01af00df8070411ee0a0902f780d541906035902858011c009a004102628289414fe08d10205827b4001a09e904fc806ee0002003d0018404960f7e013d00ed829241226086703f6822dc1086078f03c8821140fde020501088084c046202d701778074c14760a3d0538829dc00620035003280034001e000900028007c13d200470111808ac05d601bb01528049414c60a670117408ae05be0259012b80b24078a0a6302f9829ac195101bb8468822e40fda08b7042181e3c0f22084503f780bac054a02a905318282414ce022f06508013c01aa090101ab82fdc06fa061f00dd4074e05ae02170108829240b1a006100048001413d200470038818f403a60a3904fd8157c058d01d381778085c0422003506438007c05d6025901e2400561496001503e181fdc10d607990426823040f2e07f50425822fc11c6014f0115823c403a602b9015d828f406260211013980994049a02e5021b8080c19060175047d40aee11e207c300a7822fc109607f503cb82304109a0799043581fdc149602630139809f406260a01051a827e413f6069b046a80034057605dc834dc1f0c029e0a4b0131809dc117e084b03fa81e5c1182084d03cc81fdc17d6048d06a58111c0bba006b02218001407ee09e9047d8011c03560a08815cc23c403a607c300a7822fc109607f503cb821ac149602b9051e80c4c04220273028ec081405c702e501324074e0fee023b011e8074c11a902b9847881f0c029e08e30460821340f3207f7052580ae411aa023b00068177409e202630500827e404e6027d015dc00cc081e0d5c815cc23c40f86014f0471822fc109607f503cb82304109a0799043581fdc14960beb02468352c088e004302ee8098c0ab601d3014480024000a0d63010280a2e13d209fb0135c07441765022b83e18053c149601db0125803a404560a3d006e8080c02ea08fb0641814740a160acb046a808ec08320264806ec292c01b9022b83e18053c1496026701448080c02ea08fb0641814741596050b02ee8235201d3024b00ed8053c149603a90102828f401bb02110144800c400ca0264800ac1b8405720015017181e9c0f6207a103b281ed40f6e00dd00da80704057e07b8806ec1edc0ec6076503d781e940f42079f03d881e9c0dca0a7302ec8292c0e220723036081b340d5e06f9038b81ad40d9206bd036581adc0d8e00e900a8805240dd606d903d98352c17d606d702238010c087a0443035481afc0e0e061b030f815c40aee03fb01fb80ff40e2a0a7f037881ee40da209ed019481ab40c86024d02d2809ac16760289014580a3405b202f105358058401ba01d700ef8096c0f7500dd8528828cc05d60207015480a9c057601930504808ac01c60225006e8113e045e0a6280b0c1bec0d720725038f81c14058e02c3017080aac0dfe0207038e8064c02c20169037981bb40d62069a8074c1d8c0eca07af03d281e840f3e07b103d3829cc149603d305198294401d207b3011d8098c04ee028901028039403a207b90504817bc19060359002382b2c14fe006b04f68002c13d100e983b281e840f6207a70525812341a960beb02238010c04c602770144801ac040a020100748075c03be043d022181eec0663061b01fd82f2c09b102e3853981b840d7a06c700a780b8c066201b500e08113c0e02050b03c2820e40fc606a28380c0704036a014f05398292c0e02023b00068177409e2026305658280413f20273013e8320c19ea0033045781e1c1076040f01f341c060fb608cb041781dec114602be8351c053c14e60a4b02468142c0fca08af03c3822b410760d4b05f5810e4088e05dd021e4113e149608e706418142c159605dd046440cc6029e06e90372829cc0bb20a4b035c81c440e4a071f039181b040d9a06af038281be40d6a06c9036581adc0df603d3051c829440c1e04f1010281b6405ca02e100e88075c03be0267038d81bcc0e020273016c800c4006a02cd00328019c001e0009000282e7c0be60707035f81aa40ece07150025827bc14060a0503eb81f640fc206b10376812341a960d6b019881b5c0886044f035680fdc07fa06dd037881b440d45) (ReplayFast.packedGroup 2 0x43a800ac1a1c0d1e0681033a81b140d9e0b11006280fd407220387000a81fbc108a08df03c8822e410ce09130092823b4004201b500e080afc11ed0021800a823b40dca07bf05248244c10ce08b903f6822dc1086078f03c88237c108a07ef035c81c440e4a071f039181b040d9a06af038281be40dc20717035a81b240d7a06cb035b81b1c0df6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4f10500827e413d209ed053f82b3406a603190038c102406110025843c82204110a085303d58208c0f9e0771041281f440ee608730438821d417d6048d021c8008607ee) (ReplayFast.packedGroup 0 0x18b))))
def a14 : List (Nat × Nat) := [(10,0x1f808083e41c00d806082f81700b605a826412007f03b018409804001f80e807203401900b80520260100078030016), (16,0x7403601aa0d00668324110048), (18,0xfc07c83c01b00d506682d013209004001fc0c204e02400e806802e014809804001e), (56,0x6a8334148094046022010a004), (98,0x4081e00d506683081520a204c824812008a04001c40d80500248108052022010004802200a), (110,0xb083c012008003881b80a0039014808002200c), (116,0xf0070024010007f03881840b804f01c80a4040011), (221,0x4802100a004401800900400140088030010005), (233,0x5841fc0fc05f02c015e09e04e024812008a04001fc0fa07603601780b8050027810807403901700a404402000f004802200a), (241,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d40e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383100d2), (277,0xbe83f810007f03d01d80dc05e), (300,0x7f03f010007f03e81e80ec06e03601780b803c), (309,0x10303f81840be03a00f007002400a), (325,0x7f030817c08403a0110078024011006802800c004), (348,0x1840a20490228108007), (349,0x5841f80f906102f01700b50578288132092048022810007f03e81b00b8050027010807803a01a00c005c02201000780380120088028010004), (369,0x2e00f004001fc0e206802f814007e030), (551,0x1660b103980ec07203701a80d0064023010804c022), (654,0x2e0160078038010007f03881a00c205c02800fc060020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14902ee82a8c036a07b880d2c1ecc10b608cb045081de40fb2082d039a806d4034a08c8810bc2c44119e086504868242415f20a73052580fd40732039f01ba81ef407be014d00e5c2b2c0bb9019f80088034c0a020b11000a8027401460091002f8024c011a008b06268300c16fa03f3069780e64073e0375052082b8c160e086703d48216c07be02f900a7817740bce0a7304354034e16220015004b80274014200a300088001c010e008300448024c011e008d00458203410020bb1057c81a2c0cea0681034781a1c0c4203f5040a8206c102e0a4b05398034c0746038b01ca8072c1016019f00a4808ec04c6028900728080c102201d70103c1394102501cb854d8206c102e0a73052582054100207c903b58201c0ffa080903ff81f1c0ed204a50187813d409d208110409806d403ae03a9040780c8c0a6a012580a780d2201a7081b040b829cc102a080103e481dac100e07fd040481ffc0f8e076903d180154029e01cb040780694036a01af00df82044141204f501ac8011c099a080a800ac0044000e008700428024400be0093004780234011600bb000a8313c09da0501027c8141401a6077303e88221c0f560877043f821f410ea087b01f4819d41492014b062680e7c0722038700928134415de0af1058a82c34110a0ab500da807d40a82087900ea802fc01b201ff81108060203eb087f04408079e0476039680efc185401c9012583d58052c1492087d057f82be4160e085304408035c10f20125053980bfc0bb901258443819d40fa207730442834fc175e061906804034e0126008d05888034c160e068702684034e01a60b110008800540a0204ed004580234011e00930048802ec010e0085004180224024a07ef03df82114122a0901046880fa40cea0c4d0268834bc073e037505718219c01ae03df01f1823b40bbe061905e083402024b00d3058880044002a05010045802340126009106278023c0176005f052580494177604d101cf819d40d02068f046b815141235012585258034c16220011000a813e40a02008b00468024c01220c4f0047802ec00be0aff057c804940cea0681034781e6c0ff2084f046181f1410da08d7047e8246c0136009502a28014c0f19012580458024c16220ae3067a82be415fe0a4b006980044002a04f90280813b4011a009106278023c0176008700428020c0112005f062680e7c06ea03ed01ef80f8c0bbe05e7030c82b2417820125053980bfc03ce013b00ef80af40f5101e7817f829cc149601e700a4815140bba066903358122c0f6d01e7846b83404119101df817f829cc049e013b0133811d4051207b3007281ee2024b07c304358241411aa0d0b006bc0754171500d3858880044002a05010045802340126009106278023c01760c7304678313409a20375057180f7c0bce042f0486400560116008d00478024c012200bb00088001c01060089002f81ffc100607c9062382034103a07a30588819d414920d2f062680dac17620b7d057182b9c15d20b07040b80054102a005500a78034c14e602ff023a81774101e080b02248123409ea0811019b80d6c0c5d00d383e48200c0ffe081b02f3803360ca6006f81f08008e16ee0bc0800ac1e8c1492080d01d28156409e604ff027d815741022080b0235805340476000d005b803ac01f200fb026a40046000e009100498023c011a008b00088313c0046001505de82c14073200a3004e80fd4189a0add057782bc416220b13058a82c340d1e0687043981dcc0fa20825043b8214c110a08810612829cc1496037901bd8009c14fe03530541821ec036a006f003b821e4027600c4803bc124c00e7032301a6401be10ee07d103b98066c03260875043e8129406c2002b8238811ac08b60ab48013c0c741055001580118022c011a0093004880044189e000700438021401060089038c8017c011e0077005180284013a00970037819d40d02068f034380054073e002704408219c16220bfc8013c0e7c1496012503b881f3c0f560877042982214029e0053057c829cc07ea0a43056e82bbc15e20b1305868009c03ea01ff00da806bc0382087b05048011c00e6002b043c8034c08b2046b01fb8033201a708770525811bc08da048d0066c102c10ea023b0006834ea00570a73041181f3c0ee2082503e881dcc10e6087105258092c04ce0271013c80bc405d602a7063d80a3c13d209ed00028006400060a7f006180d4c1a4a08748013c21c410e609bf04db826b41046082504cd81f3c0fa2098503b881dcc12fe098104c18261c131607ab00298263c1322099704ce82684134a09a904d7826cc137609bd04e08270c138a09c704e48272c110a0a7300a78214c149600d3043c80334156a032f01e280f24049a05ab02d28099c04e202d9016380aa4054e0a0904e682784008e0c0d04e782e6c13f2002b00138274413d209d504f68000c13be0a7f01d682764063200d701bd80d8410f900cd8442829cc10ee07ab041181f3c0ee2082503e881dcc10e6087105258284408960a09002380894181a0a3504fc800ac004e09e904f6829fc02c20875011d8098c04e20277016c8000c00d602c7016180334063202a501538298c06f2029900b9c0d4c10f5016181fd8123408e100d385398014c029e0a4b01258031404ce0271016c80b1c058602a5015480a9c1412004700d380894181a09f900158009c13d209ed06618000c018600d300d080a6414c5012581cf82c4407ea0ae3057382bfc15f20c83067a8208410ae085903d481db40f96081f03b78217410d6086100a78014c14e60c7f00da8056410b60beb009280dec0c920c2c80acc29cc19ea0a4b011d8003404c60277016c8330400d60a3300f340496149600c5042f81dbc10b2082105f5812341a960bcd00218218c04c6010780eb81082018b01db012581d6a004b02890133400560d0e068f0340819d4002a0871043981dcc0fa2082503b881f3c104607ab043b8214c110a088100e582924029e0a73043c80694036a01af00df821ec141200470012803140bb9) (ReplayFast.packedGroup 2 0x21f8282813e40a0204ed058880e7c06ea03df061382894158e0acb05528087c0f7e079103c78210c116e07ed045c8240411a208f704898219c1492014b00068075c036a00e501088088400620181051c828f413f209fb005f80aea043f05050280813b4149601a503e18241411aa014f00068075c04760bb7003540696149604f90280829cc034a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x675034081a3c0d0e0621064781404042e04f905888087c07ea0ae3057f82be410ce0821042b821640f52076d03e58207c0ede085b0430821ac029e01b500d28014c02b1) (ReplayFast.packedGroup 0 0x34e0122005f00498023401160b1100698313c033e))))
def a15 : List (Nat × Nat) := [(8,0x3e41b00c101f80e406e029), (10,0x3e418207e01f80e406e029), (17,0x1f60b60598288124032), (18,0xb083c010007103701b00a0030), (19,0x5f02c015e0aa04b824410e02e), (21,0x3b01a00cd06202e813c09c049023011404c), (55,0x3ec1e80bc05c02d816a0a40510248068032), (57,0x68033c1600af0500244118088), (59,0x6783341600af0500244118088), (98,0x78038010007f03881b00c205c02c014009e030), (102,0x2000fd07a03b01780b805b02d41480a204901f0068032), (105,0x3e41b20c105f02d40fe07601f80e807203701700a403c016), (107,0x6b02400ec06102b813c09202f014808002c011), (131,0x17107002000fe06102e01600ae050), (146,0xd0058024411c08c04401c40c2051), (176,0x76033c19a0ca064823010a04c), (185,0x16809904a82140a8034), (229,0x1e00b5052824010007103601400920300148098040011), (239,0xf007002000fa07103601a00c20550280124060020), (243,0x3c01c007d03881840aa05002480c0052020), (250,0x3c01c00b403e81540a004901a00c0052020), (255,0xb083580ec05e02c015c08c016), (259,0x1f20d906a82600ac018)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35504858066405fa06930488829cc0f82014f0524822ec108e07f103c98234c002a01a101fb8330c098a09e902fd800240b4100138008802440116008d00498023c10320c4f04858220c162200070470822f40fe60795045d8211c0fe2079304248021c010a0089002f802ec123207c101f4829240026066f033c819ec122e091105398053c033e03f5057182b9c15fe0af904348026c012a021700298005c11a602b705f581924033204eb027b829fc120608f904f6806d4045208ef000e8082c0442028906898061404c6026704fc8055c046e0233012382eaa003b041d0246806d413da04f700a7829240a9a01cd05048011c044a09e905108002413f2001d01ef80d5c057a026f013b80004198203fd011e81102057b0a7305248098c04ce0237011e808cc048e007902208298c006e03fd014b805e602f2016c800ec107413da04f7053980a6c01c605ff059b80f5416d60b6d01d780f8c0cc6036f02d780c2c04ce001d015dc09cc006d001783e08242c1222014f048b829cc149208bb042381fc40f2608830006808ec0f1a0263047c809cc04ee02d901aa8330400d603df0519828d40bf60037016580b0c002e0c88815bc244414e6090b045e81fcc0f2a081904248234c17d6064905e680de406f60a7f048180d5415220a89047c806d40326022904778123408860043021e80fe404c6058b01448169c0416028f82a6812020453024f00ea81d6a042f086903e08242c1222014f053982924117a07f303ca82064109205dd023a8038411a60beb0324829fc042e08190424822f40fe60795046982fac183a001480cfc00440122008b00468023c012600bb03e082064189e090b048c8004c0cf2091100a7819bc122e0a73033d80fa411060b11000382384117a07f303ca822ec108e07f103c982124010a008300448017c073e039101c380fc4033e086901478234c0452019901ba813dc11f201b500288080411de02d70307816b4147204370155c0b0c054f029b01ef40a3e0f82090b04888053c122e0a73052481fcc0fe20793044182124001a023b02ee813c404c60acb051c827ec04e60289016c800cc01ca0a1d047c80d5407be03e302f1817ec07a202cb01618283c14aa0bd28114c21a40f82090b04888053c122e0a73052482464117a07f303ca822ec108e07f103c9820641106084904698005417d60051047c80d5407ee037d00b4817e40bf6021f00d7806fc038204cb00f6810fc0886023d02468098c04e602d901148287417a60a4d0132c293c059502298524800cc00ce058b02d482d2419aa0a89019a407b6152204cf01b2405a606b201ed01ef40146029e0a730524806d4043e0297014c8014404220289016b8183c04c60267051c80194046602450163800cc14c60a4f050e808a40149005180da8087c029e0a73052480804040a0169050f8073c00a20bd305268293c04ca02c68028c29cc149209fb05288013c00a20275062e4087e029e0a73010f8081405ae015903074087e029e021f053982924143e01cf05e98293405860265816880b6404c60267003280936024e0032810fc29cc149209fb052880b0c05a202d9062e4067e011e0091000882064070e039f004580234012600bb03e08313c121609190009819e41222014f03378245c14e6067b05248220c162200070470822ec108e07f103c9802140112005f004d802540bca00e100cf8234c002a021780cc813dc040201f580da823e2033f07c1048582444029e09170539829241176084703f881e4c1106000d011d803940bba04f10131823e415960a3904fc827ec04e602d901aa80f7c006605fb000b80d9c058500e18524808440512026301338019400f20032800ac23bc11a6048d040c82124117a07f303ca82fac12220a7304858352c0086043d02218098c168203f701fd80a2411f20a7f00da80804040a019302a68240c06c604d9032b8182c0c1a069502444004e00220091004580234011e0093005d81f041492091901f482064189e090b044182c44000e08e1045e81fcc0f2a08bb042381fc40f2608490043802140112005f062682df409a20d2f01cf80e44070e0ad9057182b9c15d20b070434824440136009500a78005405fe0a7302f28177411de08d305f58192414fe041d00708066406ea03710275813dc07be08f9014d806d4040202d706898004c02b30a3901614038e167e0b4302204038611a6048d0488829cc121602ff048c8010c087a0443013182d040b1603f701448169c168e08f90332806d401b7054d0102400560f82090b04888053c10d20a49048c822f40fe60795040c82124122e0d5702fb82ebc0bea08f90327814340a420ab501f280f64033e08d300ac82fac0a0604eb01b88192412060a7f000a8004e13da09030469817dc11f205e103ca81fcc12320baf03e08242c117a08bb042381fc40f26084904778107403ea054d0245808240cd6021101108184403020185053382d4402aa00db01858038401c6001d04f4828240026003480fac03f418bd019f83e08242c1222014f0434829241232000d011d81064033601b304778067c04d20a37051e814a2034b006d00184067e029e0253003c8199c0066054d0629405660f82090b04888053c10d20a49045e81fcc0f2a081904248234c17d6064901be829fc1522036305448240c02b20015806c8006c002a021105c04056611a609110477812340086043d02218162c01a7045d02d381212002b014f0524803640182001b0108801940065001180488024c011e008d004580044002a00d304018313c09da0501027c8141410fe087d043a821ec03ae0159034081a3c0d0e08850440806d414960149011d829cc0c2a020a80acc034c0116008d004980244011e08030627821fc002a00110276821f403ae04f9043d8140410ea009d042982be40a0a0007043b820940146008700428022400be0c4d01f980e64073e0add057882c540f56088505248052c05ee01f5007281fa404420c39043c4034e002a0097004e802840146001100438021401a5) (ReplayFast.packedGroup 2 0xbeb02468352c00860443013180fec04e60289053f80c4c040a09ed04fc80a2a002b0911053981f041216014f052480bf4117a07f303ca822ec108e07f103c98206410920693017480b9c04ce02710139809f4051202d901028080c036a01af00df807041412004700d380054001a023b02ee813c4006607430500827e4081e09e8800ac206411f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8ef000e8005c03320375010080f7c05120c0f021b4007614e6023b00ef4005e11de07c1048582444029e0a490434822f40fe60795045d8211c0fe20793040c8212411a6) (ReplayFast.packedGroup 0 0x17708830424806d401d2))))
def a16 : List (Nat × Nat) := [(8,0x1f20c101f80e406e029), (9,0x18207e01f80e406e029), (10,0x2020fc07c03c01c00cd05c02d816a09e04801fc0fa07801f80e80520260100078030016), (11,0x7c03c01c00d806682e016c0b504f024010007f03c01b00b804e02400e805c0290100078030016), (14,0x78038010007d03881840aa05002480c0052020), (40,0x7e03c01c00be04e024010007e03e81c40c2055027810808003f01c80b8052022010004802200a), (93,0x1f00f4078038019a0c205f02f01700b605802bc14209e04c824812008a04001fc0fa07803881b00c205502800e807203401800b805202000f006002c011), (105,0x1fe0e706e834019e0cd063031411c04e), (109,0x2c00ff070037c19e08003081700a0020), (112,0x1610780240100071036014007e03901780a4040011), (113,0x3d41ca0d00648318110048), (172,0xbe03f010007d03a01b00b800d), (180,0x7a03541840be05e02e016a0b0057828812e094049022806802e), (188,0x8883500e805c02c0154088014), (210,0x9482400a00300100044018008), (246,0x34c18e0b604f025c124016), (250,0x1f00d403e81e00c205d), (271,0x1f80f007002f812008003f01f40e8071030817009e04001f80e405c029010004802200a), (276,0xf007002000e206c03081700b0057028013c06002f), (294,0x220090037817c0a004f0180080022008), (306,0x17c07e02000fa07403600fc07803b), (327,0x7f83b81a00cf06302380be04e), (339,0xbc05c02d414809403e81d40aa034), (341,0x2f80fc05e02e016a0a404a02000fa06c02e0154078034), (349,0xb882400a00300088038018008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86f044c81eb4113604fd01c980e24008203a1057182b9415ce0005003e801ec077e03bd01dd82bdc00290041844f8226c0eee088b041481f54027e014d0448803d41119001581d080e240726089b027e81eb41132089f03bb821bc1116082903ea800f4111a0015007a82242007b0a4b011d8106404d1001581d080e240726089b027e81eb41132089f041381f4c0eea07770444821bc1116082903ea8223417d604a10324829fc13da0013021e80c2c1996036d01ef4004e13da00f5052581094084e00130019800d400ca000904fd809a413d202810023804b40252010b05044004e149601310139804a404d2053b011e830240023047b03134001615d20ad903d6822641496089f044d81ddc1116082903ea80f34076a00690394803041121000180038021c010a008300448024400be00930047802340116001104248220c1032079503f9822f411c20b1106278242c002600a3005080274012e0869057c834bc07ea02fd01cc80e7c0722038703e0800540cf20683048b805d4000a08f901aa8074411de013d04858076c11f2081900008066409ee04e701018234c120600038110830e20003090b00ed823e40f820a49043481fcc0f2a08bb042381fc40f2600cf000680004042202ef0018800cc13f209fb000f8006404660bb48000c1f04001a090b00ed82064110608f901aa82924117a07f303ca822ec108e07f103c982124040a0203006a806bc037e0197001e800fc00da0a0904818011c009a01b700208000c13da0a7d0188827a4144209f906608039c0001000380ed80814037e01af05048011c14fe09eb01c1827a40186000280e8c2d940b3a022480dbc0d5406fa0363053f827ac159e0153854e801c201ab01db0102806fc090d00cf840c8220c06aa0869045e81fcc0f2a084904698128c17d601b701be815bc0aea058300b48178c0b810005848b82d940f8208690485822f40fe60795040c8220c1092000501ba8033c027a014b00a9823bc11a6059d021b8089401a900cf848580664122e01b503e08292410d208bd03f981e541176084703f881e4c1106084901008084405ae00cf04698003400620a39051e80b0c0e92029b047780f7c0b3a04368067c08840332091700da82d940f820869045e81fcc0f2a08bb042381fc40f26088304248128c09ee04eb04818075c0302018500ab8033c11de059d021b803560ba203df01f1815d403a100cf81088083c14920cc300e98033c147a0a71053b8298c00620223061e4001616ca07c104348242c117a07f303ca82064110608490002804f40296015304778234c0b3a0beb006a40016122e090b00da81f0414920869045e81fcc0f2a08bb042381fc40f260819044182124000a000d00728084405ae00310019828e4147a09f904fd80b1c05860749015480a6c11de004b02ce810dc13da0c3301ef4001616ca0869045e81fcc0f2a081904248234c09460beb0002823bc0b3a00d586a5817440886056f02c180fec082a06428002c2064109208bd03f981e5411a60beb02518245c121601b503e08292410d208bb042381fc40f2601db01028084404260231016b80bbc03a60a3b051e829c414ee0031001a8019400120005000f827a4008e0223011982824009e035701be8035405be0257016480a5c14c500d58424822f40fe60795046982fac11760847017580a9414c60a6701178328401aa09030123c110c046f03630271408ce142202a9055a80bac15a6059f01e2405d6122e0b6503e082924121602fd0434822f40fe60795045d8211c0fe20793040c8220c109205c902e18053c0b7e0175047c80d54044a08ef00ed814fc0406019900db80034047602168112c10dc07be03e302f180f4415a60af501e282a740829021785398092c0e1101b7845e81fcc0f2a0849046982fac0041017583e08242c029e09170434822f40fe60795045d8211c0fe20793040c8220c109201b500db8234c02ea0beb00cc80dd409d604f701008240c0442053f00eb8060411de041f021b8110403bf03df01f180fe403a3029b01ea817fa036f09170485806d414e607c100a78292410d208bb042381fc40f26000d011d81fac01ca08ef010880a2405ae03130136828e41ac90175848b8242c036a07c100a7822f40fe60795045d8211c0fe20793040c8212411a60beb021d810f407f60d4b053f823bc0846053f000bc036412050015848580bf411c207f3040c8220c10920015048b82da4002e08f902fb80d540a36064d00118309a002f07c1048582444029e08690470822ec108e07f103c982064002e0a3d00d38234c02ea0199027580374120608ef01898075c0357021101014069e029e0a490006808ec033600310108809cc0355017583e08242c1222014f0524821a4117a07f303ca822ec108e07f103c98206410920beb00d3805d401ba08ef0189812341a96021101398010c035702e3010140376029e01db012580374040501a7840c82124117a07f303ca82fac0f82090b04888053c14920869045d8211c0fe207930074823bc0626048d06a58084404e60043028e4005e0f82090b04888053c149208e1045d8211c0fe20793040c8069c11a6001700cc813ac120601d70101808840512060f00c282e9c04c609fb00ab80554046e023305d24069e0f82090b04888053c149208690470822f40fe6079503f882124001a023b02ee813c40336026305658280413f209fb00d0809cc04fa0289057a823bc00660203056980744156a004b0225827b4081e0161053f4005e0f82090b04888053c14920869045e81fcc0f2a08bb042381fc40f26081904248234c17d6001700d5806dc02ea0a0900238068411de048d06a58010c0886026301fd809cc14fe040701894068603b6024b005dc009404050017848881f04121600e9000b400560f82090b04888053c149202fd0434822f40fe60795040c8220c10920a73000a8191c017608f901aa80f7c02d20acb02ee8234c17d6019f827b80df201770911053981f041216014f0524821a4117a07f303ca802ec1031) (ReplayFast.packedGroup 2 0xa7304148222c113e0cab044a8292c0e2206cd039081ddc0faa06bd035b81b3c0036024f0060808ec047a00650034822340c520627001981afc01ea0beb0250818140c0205ef023d8020402620043021d832f40de20893060382d7c00fe00d101ed80f7407b20141002e828a4025a012901f28057c15ea010b0229814ec156a04bf02338141a000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x82903ea803d40a66048f04468159c17ca0ced007e814240c02047b055a82cec0c4e0b0f0568815e407c2003d05858094c0ccd00158361822640f5a089b0402813f40082) (ReplayFast.packedGroup 0 0x5d816281bb40dbe05f3038a81a5a009b086f044c81eb40082089f044d81ddc1116))))
def a17 : List (Nat × Nat) := [(0,0xc101f80e406e029), (1,0x16106b01d80bc05802b813c092016), (2,0x4001e00e1066830017c0b8058828413209003f01e00d804001f80e807203401780a404c01e), (8,0x4001f20ea07403981b00c205c02d4144078), (9,0x2000ff07c83c01c20d8064831c1840be05c02d415e0a204f0270124090045021c0fc07803881b80d80500278108074039014808804001e009004401c00a), (10,0xf0073036c1b40d904001e00e1066830017c0b805a82c015c09e04e02400fc07d03c01d809e04001d00e405e0290130080030016), (11,0x5801f00e006b01e00c205c02a814009e020), (30,0x7802a012007103701b00a00490148098040011), (32,0x4001c20d806002f81700b504f02700fc0780388144080011), (38,0x2000f0070836019e0cd06002f817009e04e02400fc078036018008003401780a404c020), (46,0x8003fc1fc0fd07e03ec1f00f707a03c01de0ee07603ac1d40e807383981c80e307103801be0dc06d83681b20d406983401980cb065032018e0c405f01f80f906502d40fa07a03601700a403c), (93,0x78038010007103701b00c205e02c0140060020), (106,0xb004401c009004001fc0fa061028013c08403a018008804001e0090044014008), (110,0x1e00e004802000fe071030816009e039014808002200c), (169,0x35419a0a404a022010a004), (207,0x6a832417009904b0250110018), (208,0x78038010007f03881b00c2058028013c060020), (211,0x1e00e004802000fe071030815409203f014808002200c), (213,0x88838010006102f01600a0020), (219,0xd806b835419a0c205c02d41440990490228110018), (239,0x1f80f806a03341920c505e02e016a0a404a01f40aa034), (267,0xfe07e024010007f03e81d80e2068028013c08403a018008804001e0090044014008), (283,0x1ae0cd06483141840a204c825c12408a), (291,0x1b00d706803341920c606102881320970490228110048)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ad044c8227c177e0091044d81ddc0116086f0047820140faa000700438021401060089002f8024c09fa039301c480e8408c60a73002080024000a08550018814cc0a5a0891055a8283c0029003183d6822641496089f044d81ddc1116082903ea82f94181206050663811ec0c4e057702bc8177411190015842a821bc113207ad044d8201409fa039301c480104113e0463053980e841496088f041381f4c0eea07770444820a40faa06c503648005400c60a1d050f800c4001a023b003ac00cc04e602628031c29cc149600a50053802a4172a0019003a809cc077202630031818f2002b08550360821bc113207ad044d8201409fa039301c4801040dd20a7301d081abc14960711044f8223c0eee088b041481f540e2e06b5035e81adc15c60ae5057382ba415ee0c83035f81774112606d9044680504002a0beb02508029c0c9200a5053f82874143e06ab037f802740b6200a3021e8010c0aee057103838331c014205570381400160012008d0049802440002008b04378227c177e089903d68226c011e0805027e80e4c0712004100448020c08c60a7304148222c1956089501d08292c0eee07d500438021400be000502ab82f940c0a007b04488035c08ea088d06048331c08f60752803dc227c11360829044582f940c020605044c81eb400820a4b03bb81f5401ea00fd0446811ec167605dd0032c15e40c4d000980468024c012200010045821bc113e0bbf044c81eb41136008f0402813f40726038900208022401060463053980e84000e088f03bb8222c105207d503708021c010a005f017f8001410aa00e700328224400120a0f055a814b40a120be506048159c0c0a0601023d81284198e0ca90313822340af2003d02d88047a00cb05330247816b417ca0ced007e8159c0cce0601023d8142418610009842a821bc113207ad044d8201409fa039301c480104113e04630539820a411160cab044a80e841496077703ea81c5c0d8a06c7000482874143e00310006802fc00ba003302d880634199e017f00c08057c11250031842a821bc113207ad044d8201409fa039301c480104113e04630539820a411160cab044a81ddc0faa088d007a82fac0942003102d88091400ca06290313810f4197e0605023d8034403220c07056a82d7c0b1e00678229804ba00cb057102c28332c023e062d0300832a200630855044c81eb411360805027e80e4c0712004101d08292c113e07770445820a40faa009700198019400ce02690142832fc0ae205770663814b4156a0ad3003d8047a00130855044c80bfc0e0607ad044d8201409fa00410539820a41116089f0655822541496082703e981dd40eee088903ea80294014e00a905ca8006404e600310004800fe047602688018c29cc1496025f02d8800fa0033003300188006407dd003f801f801b400ea0cc304f4827ac14420cc1053f818f4003f03ab01e340026111a04a10402820a4111607d503bb82fac113604fd044f803d410aa0081044c81eb400820a7305258209c0fa6077504448004c003e001904f4827ac1442000904fc829fc006200750139818f404d203c90080c2a4c008500e7842a8227c11360805027e8118c113202ff0381829cc07120393044781ddc10de088b041481f540d8a06c9057182b941906089300a080404112200e7050782ad40a5a0be50604818140c02047b06454040615d20ad902998123c0b5a072902b382f9419da066702bd814240c020c308073c226c100a0ae5043782b8c19060893042a822640f5a04fd01c980e240082082904458227c1956089501d08292c111e06bd000a8029c014a0a1d050f8039c01ef000d005f80654171100e7837f81aac10aa0af7035f82ba415ce0ae5057181b0410de089903d68226c100a04fd01c980e24008206e9035781c44113e088f03bb8222c105207d5038b81ad40d6e06d9044682fac09420649053f8027404be05b1038380284019f043d0051c2a3415260cd48050c1c3417d606a9027e80e4c071200f5037381284190606f1004081c7c074206b9065581bd40df20727036681c840dc20719036581b1c0ae2057706658331c0e2a062d01ef8154c0a5a0601032c80d5c08d6046f059d813040e3a06b101fe810d408a606ef036881b5c0dba0698804ec223c0942089b0402813f41052088b03bb81f54113e039301c4803d415d20ae7044c81eb4008203a105258025c00660065013480a04050a012b065f815c40aee0cc702a9811bc08a60516804bc22641496080500c6809cc197e004d811e809a2002b0af703d68226c100a04fd01c980e240082082904458227c1956089505258209c0fa60775044480054111a000d011d802fc032a00ed007b803ec19860b30800ac2bdc15ce0ae303d68226c100a04fd01c980e24008203a105258227c104e07d303ba81ddc1112088b041481f5417d604a10324829fc13da09e905108002413f2003100368063400d6023d00218189c197e042502f6814ec198d0005838180234000207d50045821bc0eee0091044d8001c111e089f0047820140726038900408024c177e089903d6813f40082008900418118c14e603a103708021c0e2e06c50364802140d8e005f004d80254009a000504488006c049e0015002e8004a01030b1902f382da40a26007d85d78195200bb0a4b0006808ec17de00328009c2244113207ad044d8201409fa00410539820a41116089f065582254104e07d303ba81ddc111207d5035a81b240d6e06cf044682fac0942001301be80d5400ba08928009c32ac06ca0a8f05448004c087a057102bb8331c0a5a0ab5056980f2c00f705a3032e801a608f6062c802ec1c7c02820beb0354812840db2070b035581b9c0dd20a73035c813f4195606f5037c81c9c0d5e0a4b038881b340e420719035e81b2c06ae035501a881ac40de20a7f04f68004c0dae0447021e8110c008606bf02b8815dc07fa070701348331c0da20273013b80a0405b2053b001a833040dfe012b051c827ec13d2004700d88282414ba0155008081c6c00b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x89501e881a9c1126007b82f7830a200c70897044c80bfc14e607ad002a8053c1496089b043782014074e0ab9055b8018c0bba00e505658050a00c70891044b8227c113607770445820a4100a07d5044682fac091a0d4b01be810f40886057702b880fdc07f604570449829fc036a0a89014780812002b0ae3060c800260bbe03de8002c0004011a) (ReplayFast.packedGroup 1 0x12f014f044f8226c104e07d303ba8222410de088b0414820140faa0463053980bfc0bca00e104488018c155a054b05f28181c0c02))))
def a18 : List (Nat × Nat) := [(2,0x2000f0070828412007e01f80e406e029), (4,0x7c83cc1780b805a8290128034), (9,0xfb07803981b40d904001f80f0070833819a0c005f02e016c0b505802bc13c09c04801f80fa078037012008003a01c80a404c02000f006002c00e), (10,0xf905e02e016c0b5058828813a09904a0248068032), (12,0x11008102400a004f02100c00440200090044014008), (15,0x7702f81600af05502a410e02e), (24,0x10007803781b00c005f02e016a0af04f027012008003f01e00d805002000a404c020), (31,0x17007801c40dc06c0280124060029), (38,0x17007803a40e206e0360140060029), (46,0x3c012007103701b00a0049014808002200e), (49,0x5802000f0070036019a0c005f02e016c0a104f02400fc07d03c01380800340148098030016), (50,0x8003e41e80e506c02e0152078), (51,0x29c0eb067033419605e028013c08c00e), (52,0x4001f20f607503981b00c205c02d4144078), (58,0x78024010007103601a00a0030010004401c008), (61,0x3e41aa0b805a82c8132034), (62,0x4001fe0fd07a03b01b80bc04f027012408a), (64,0x4001fe0fd07c838419a0b504f027012408a), (75,0x10007803801b00cd06002f81700b605082400fc078038818408003f01d00e406803201780a404c02000f006002c011), (81,0x1dc0c705f02bc10e02e), (103,0x3b81d00d8068032417c0af044021c09002e), (123,0x35812007602f015c0aa0500278124060029010005802200e), (128,0xd8068032414e08804381c40d2029)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf90448814cc17fe088d0006808ec04c6027d0142803b401d601850064802d401ff015505da403e6113207ad00a7822541496082703e981dd41112001b0127832bc04e2027301428330c030a015505048011c172a09e90030c27e4006d0031844a8226c0ce60805027e81eb41132088f03bb8222c105207d5001a82244027e0031042a834840182088d0006802fc032a00ed00c78060400b7053b002bc158c08e605648018c22640f5a088f0402813f40ce600350448804fc112a0a4b000d8093c0062000d011d802fc032a026905c6809f40a7600ed02508158a0063088f0402813f40ce60035044882264049e07ad000d804fc1496082703e981dd40eee08890445820a40faa088d05f58128406f2037b02b18158406a2053b053f827b41522043d02218010c0b0a045d0134809cc04ee0279014083304025609e9002d8043400ae0a07050a8285c020a0037051380184147d00138000802340116008f00498024401120083004281f54100a082904378226c113e06730002813f408ee0893044c8118c14e6088b05df832ac1842089503d68292c0eee005f00098053c05fe0d2700da803e410aa0d21013180a24041a053b00ea800c41122032f05ff816b4111a0cd7066a80ec40bb900f98045802340126009100448020c0002089b044f819cc011e0805027e8118c010a07d50414821bc000a047704498004c036a088b05df832ac112a0d27044c80bfc0f5a014f0539830841496000704478209c0fa6077503bb8222400be009b004a80384041a053b00ea8073411220bff044680034047605dd02788098c140209f904fd809cc04fa0a0900198103c17cd00138000802340116008f00498024401120083004281f54100a082904378226c113e06730002813f408ee0893044c8118c14e6088b05df832ac112a07ad05258001c111e07770043800d41122013f0009821541a4200c1044680034017e01950076803e4031e027d001980604024e02688060c19cc09fa0beb00608335c0c5a05a90068c168c08f500c185f58128419ae0051832e8158a002700010046822640f5a000704478227c000a0091044d8023c100a04fd0339800d41122013f00458024c01120083023182efc10de06e1004381c5c0d8a008503638017c013600950009400d60a66048f02b14004e0e0608990539820140faa089b027e820a41116089f0655830840ce607ad05258209c0fa6077503bb822240036024f002e8223417d604a101bc80dec0ac6056101a8814cc158a053b02968144c14fe0ab5054882c3c087a04430021815dc0ae2058502328117401820269000982b4c04e6028102ad80efc193e0035009582e540c5a09fb0023818040cb20a09059d803fc0b1d00058000802340f5a0899044f802441136008f0402800140ce6066d044b82274029e005500288140409f2088d004e8224a00a30001004681eb40122089b044f800140ce60897002a819b4113a0613033b82264177e0007044781f4c0eea008b0437820a4011e080503ea8020c0112005f00498034401520051050782934149e014300da80704112605ef01aa801ec164204c880a1c29cc029e0a4b010f80b1c0be602d90315804c6047a02628054c215411320a7303d68225c00aa014f05258226c0eee086f0445820a4100a07d50448816b4002a03a7056080da415860cd500ba82234013a05dd044980ecc0bde062a800ac2ae4156e0015021b800240561005183d68225c00aa089900a7822741496082703e981dd41112086f041481f54015203a7002882834155a036905618224c0286007b044a80f44021704b9026e402a611320a7303d68225c00aa014f05258209c0fa6077504448282c15720abb00548039c036a010a8068c0004011a0899053981eb4112e005500a78001c111e0091044d8209c0fa6077503bb822240116086f0445820a4011e080503ea8021401060089002f8024c0136009500708179411220063055680da4158600970449817bc06aa007b031580df407a2023d05f580edc166600a1859b81622012f0897044c802740d4e088d063c8225200c70899053981eb4112e005500a781ddc10de088b0414820140faa03a7055c82aec156e00e7004e81a9c111a089505f5812341a96024701be400160002008d03d682264113e0bbf00038223c0122089b03bb8022c10de088b04148023c100a07d500438021401060089002f8024c000a089700a78015401420463004b8215402620a0f05268293c00c60ac101b482b0c17ca0607030080f4400f60893004e80344111a089102d6805d201a30897044a80754113202ff053981eb4029e0a4b00c981a9c0442028900688060402460cae8031c2154112e0899044f82014113607ad00a78015401420463017f829cc10de088b041481f54074e0ab9055d82adc002a00e700da8072c040a06a7044a8181c00c601dd05f24072e14e60a4b014480b5c077202cf016382b6c0bd203de8098c2154112e0899017f829cc0f5a005500a78292c113e089b041381f4c0eea07770444821bc11160829040281f5402620a0d056080da415860be50303822540286089102d68335402ea088d004e81774112603b300bfc17bc0c4d017585f58123406fa048100afc0d44029b041d053f4050e014a00a705ca802a4003201d500df8323202630897044c80bfc14e607ad002a8053c1496089b041381f4c0eea07770444821bc11160829040281f54074e0a0b055c82aec01ce009d00da8223417d6010b00548224400c6048d06a5804b60512004301314042e029e0a1d050f80344040900e783d6822641496086f04498142c190601cb0446403461496021101448316c006500a9805282f4c014e01cf00d782e54191a0018804bc022c011a009300448020c0002008f0402802441136000704478227c000a089903d68225c029e0055005082efc010a005f004d80254012d00a1844b8226410de082903ea8140409f2037504468224c013a089d058c8179c16d2065302018309a013b0a4b00f34025e0f5a0897002a8025c1131) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbd305268293c058e0b1902f382da40a26062d032a818140c02063305e0830bc167500f9800980004011a07ad00478024c00be009100428021c000e008b04378227c177e000504148222c11360805027e832ac113200890041819cc08c60a7303ea811dc11260a1b00188014c03fa0895069380bfc029e0c2105258209c0fa6077503bb82224012a) (ReplayFast.packedGroup 1 0x27008300448017c012604fd0339832ac08c60477044a829cc11260013050d800c4029e02ff0693806d403fa0053007c8348404c60285016c8061402aa))))
def a19 : List (Nat × Nat) := [(2,0x78028412007e01f80e406e029), (9,0x3fc1f20f007083341840c005f02d41440a004c824812007e03c01d80e204c02000fc07203701a00c005201800b004802200a), (10,0x1f20ee067830817c0b805b02d415e0a2050827413209204500d006402e), (24,0x7f83c01c20d606002f81700b505002400f007603601800aa04c02000e40520260108078030016), (26,0x8003fc1c20d80678334140060), (40,0x10007f83dc1de0e106c0340140060), (43,0x4001c20de06c0334140060), (45,0x8003fc1c20d806682800c005f), (48,0x8802400a00300088038010005), (49,0x16007c83c01c00d806783341800b805b028413c09004001f40800340148098030016), (75,0xb003d81e00e006f036019e0c004b02000fa0550280100052020), (78,0x1e00e003e81c40c20550280124052020), (80,0x3cc1e00e90720320150068), (84,0x3fc1ec0f0070036019a0c005f02e016c0a104802000fa078027010006803201700a404c018), (96,0x3fc1f20e106683241840be05c02d415e0a2050026412408a03c018005c018), (104,0xff07c83d41de0e606102d415e0a2), (115,0x3e41e00dc06c03341800bc05c026412008003601500a004001a00a404c020), (127,0x2b81540a604201d008803c01c009002800c004), (133,0x7b03cc1bc0d806b835412c056), (150,0x16107803601a00c906302201000710360140060029), (152,0x17007803a41000710360140060029), (166,0x67832418e0c20510248114084), (175,0x19e0c9063830816a0a204c825412408a), (186,0xee06f036019e0cd06483081700b5051026412c092047022809c018), (191,0x8003e41d00d806a82e016a078)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60101b280f4415120b0f064182b8c15960ad101a4812940b1100b3844b82264113e0463017f829cc100a07d504148222c0eee0c2505258226c104e07d303ba8222410de014f005982f34018608950610804b4036a022904488049c014a088c8059c2264112e014f044f8118c05fe0a73040281f541052088b03bb830941496089b043780e14068a004f0449817bc06aa007b00db8189c0c5a037d011e818140c020365013180f441522027705878320c144a0acb0568801ac0b12000d01fb8110a009f080501c780e14073a0897044c80bfc14e60a4b044f8226c105207d500da80074111a004f011e801fe04c60289035380814028606db04484013e112e089905258226c0eee088b0414820140faa062902b48181c1122089500c9808a200830007004680004111e0005054d8023c100a07d504148222c0eee0c25044c8292c113e0bbf00488226c104e07d303ba822240116086f00438021401060089002f8024c09fa039b0339832ac095200c301bd80de408c60477044a8308406ae03510539829fc13da0a89054880d7c069a0cb700208020415f60b01042a8026c012a00130070804b405fe01b50131809d404ee027b013e80a0c050a028d016c8330413d200470111801fc0e62000d0075801ac01da00b30519828d4018e02c70161829ec02c60a6300c280ab403fa004f0504401fe036a085504148222c1136089f0655822540ce6082703bb822240faa088d021e815c4088600f503968224402e2016d000d8093c19420157014c801fc144e0a628070c12a4100a07d504148222c0eee0c2501cd82a6c113604fd01bd80de406a20a7f054480d3415f60855057482b9415b20cb701af82a44113e0cab044a819cc1132003502b1815841122053b000d8093c04d2027b014080a1400fe012906588289c017e088d02bb815c408860c9f022e818b40c02065d032c803260b1e0b3a8009c08ec0086088c8002c0004011a089905258227c177e00070447802441136082703e981dd41112008b04378222c1052008f04028020c0112005f004981eb40026089700a78001409da0501027c81414112a088d0449800340476000f053980bfc013a01b501318286c04fa0289016c8029401da00eb010582934012a0a4f005f80324018e00b7005a802cc03b202c7016782154112209e902f3819b416d2029702d68088c19da0a630332829a40c3a0601059d8029e15a2056a8007c227c1136089d03368003a014b023b00068053c14960a73017f80274036a02630029804aa001f088d044f8226c0eee086f0445820a40faa089d058c8179c16d206530325818dc0c6a063103198147c156a0bc101f08289415960ad1003582cec01f606050076818bc017e0b4504488152c0cc90005800080234113207ad00098225c029e000505258227c177e00070447802441136008b04378023c100a008300448017c012600f9033b8184c0cda089d05398030c036a012d0007832b404c60277014480b640402020b050d8014c17d2089d044d8209c0fa6077503bb8222411160829040281f54014a0bd300538073414b60b95044a80b1c059a0bcd0519817cc00d603b703154003e0116008d00478024c011200830000802441136000704478030c10de005f004d80254001d00c383bb821bc11160829040281f54112605ef01aa801ec06fe03790542829fc06b20409061b4003e1132089d053981eb4112e014f044d8209c0fa6077503bb8222411160829040281f54036a012d00618014c01c2020b000782254179a0beb044681e3403a70311018c829fa001f0897009682274036a089905398292c0f5a014f00078224402be02630141809f404ee089b041381f4c0eea077704448222c1052080503ea807341412004705ca8073c0f1a01d30075803b4016a00c904f44074e17d6074102c280de40c56035701a8817cc14fe016d04f680746016a09e880e7c209c0fa6077503bb8222411160829040281f54111a0beb024680de406f60351053f827b4152209e9021e816141981015f83bb8222c1052080503ea808ec047a088d05f58123406f2015f021e4038614e60a4b014480b5c1a260263051c808f4058605f303154030e029e00e101004003e11320a7303d68225c029e0a4b044d820140036024f0133809cc04ee00c30449817bc06aa062b01bc808f4076e000f00e5c01ac021b0a35001b4030e11320a7303d68225c029e0a4b01278099c0512027d013981dd40fa6082704448179400a6001b03bb8222c1052080503ea806d4025a0105010582254039e0bcd05048003c17d60047001b8223413f2023b00768030c13d100f9800080234113207ad00098225c029e000505258227c177e0091044d81f4c0eea07770045821bc111608290047820140faa008500418022400be00930231811dc14e602ff0449806d401f20a1b00298043410aa0d21013180a2405b2012d01058050c112205ad02a68335c0cce0be506768181c0c02089505e08073417a60a4d052780b1c163205e70313832a407c203b705718047a0287089f044d8222c105201d500ee8117a025b07770445820a4100a07d506938066c112a0c7d0446404360002008d00098225c0f5a008f0049802440116086f044f82efc000a008900418118c010a07d50402820a4113604770449803e400a60a1b00da8226405fe0a7300a78292c000e088f041381f4c0eea077704448222c00be009500868225418420d27008282244024e088d0006808ec04c6012b813e80a2401d600ed0105802d4019207828093c292c17d6048d05ff8152c03b20d4b00968082a021b0897044c80bfc0f5a089b041381f4c0eea077704448222c1052080503ea82f340c0e0beb0314818b4111a03b702f381e32020b0897044c820141a4e0228807cc225c113202ff053981eb4029e0a4b03bb8222c1052080503ea80074111a0beb05e6822540d4e0289007082d82002700050000802340f5a089905258227c177e0007044780244113607d303ba8022c10de088b04148023c100a07d50043802140025) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37b044a80d44025a01b5053f82a24196e04ad0249808a41121004f844f8118c112e080503ea820a4111607770612822641136086f01c280e3c018e08930027805440292013b044682244167a0d4b0245810f408860ccb02bb815c407f6062d053f81804063e0b3b0070c1134090900c7854d830940bde0355003d806dc0c4e062d01be808f40c0a) (ReplayFast.packedGroup 1 0x9f0c25052582efc000e088f044d821bc010a005f004d802540166004f05e680de40186))))
def a20 : List (Nat × Nat) := [(2,0x3c012007e01f80e406e029), (7,0x6683201800be05c02d80fc07c03c01a00b0057028010006803201800a404c008), (9,0xd8068031818008803881a4080029), (32,0x3c01c207e01f80e406e029), (39,0x2000ff07803801b00c206002e016c0a204c824812208a04001f80fa07803881b00c204001f80e406e03401900bc052018), (63,0x10007f83e41e00e006c03241800be05c02d414409e04e024810007e03e81e00e206c03401840b80550280100060020), (82,0x1e00e006401f40e206102c015c0aa04902100e805202200f004802200a), (83,0x3d01d80e8072831016a064), (97,0x7c836019a0c005c02d814005402000d0064018), (100,0x3e81e40ee07603981c80ca06102a814406a), (112,0x7703ac1a00cf066831811c04e), (130,0xf007003601800b805a828010006c02e015c0a004f02000c005e018), (134,0x8802400a0030012804401c008), (150,0x1b00c005c02d414006102c8154080018), (161,0x8003601800be05c02d40fc078030817c09e040), (175,0x6c033c19a0c005c02d41400710348100052018), (229,0x9404401500900340140060029013004401c008), (231,0x25010207c836019e0cd06002e016a0a003401200800300148098030011), (232,0x10202a812408a0420110048014006), (233,0x3081520a204c8248114089)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67102318225c036a07ad002a82d9410de088b041481f540afa04a303148189c0c0a06070300817cc0bce047b044a816440d4e05d7016b83064059a03a7031f82b0c0ccd00ef83d68226c113e0671044781ddc10de088b0414820140faa04fd0253803bc0206014904468052c027200f68081c226c09fa089f033881ddc1116082903ea8053c027e00f784488040c006900ef844f8226c100a04fd04478129c008207ad0524819c40eee086f0445820a40faa000b00a48223401de000d04498030c0386010301d0801b41122001b0019403be113608290445821bc111e089f0402813f40252056d025380524111a0cab03d6819c40eee07d5007b811dc194e0c2100778065417ca062d029c815ec037f0591023d406560ae6056d0253819c416ca0601030b82cec0b2205cf057182b9415ce03e101ef82f0406a2066702aa811ac016f00b70209404a6094e0671009482e0a0293067105b2815f40ca201298314803ee08d2060503008301201df0895044d813f40ce2040d02b1822440a760ca30077816040afa088d00ca81d5a01df06710077403de1052088b044d813f4113e0cab044a81eb41492067103bb81f540206039301c480e8411220c11000d814ec01ee088d02be803be0c52065d02344002e113e089b0402813f4094e004103388118c10de000b0077401061136067104378222c10520855057e8166403f204608005c129c1052088b044d8201409fa089f0655819c40eee07d500208002c025a0c2103af803ec112205970299819940cce0c110676818040eba0aad055781914089a0483024480c9c0e9e0bff0218403ee1052088b044d813f4113e0cab044a819c419460759000d8093c02860b8c8077c20a41116086f044d8201409fa089f0655822540ce2077703ea8224c018605ef01aa8070c0a1e050b00818189c098a00fb0446822440482040b00068328c01dd000b84148222c113604fd044f832ac112a06710020810340ac6000b0448401061052088b044d813f4113e0cab044a819c40eee07d5008180e4c0712089106088002e1946001b0127814ec02520b8d00c883142000b008d00008227c177e00070447802441136008f04028020c0112005f00498022c11320a4b000280104112e000b02768140409f20505044a8223411260149011d805b4113a066d00c9405b60002008d044c822340476089700a482254000e088f054d8023c100a07d504148222c0eee0c250525829cc05fe009d00da8098c073a02890105807541122016d042a806be15f6007680b6c0004011a0899044b822340292009d050d8001c111e008b0437802140112009300478025402d90193844682a6c0faa0829044581ddc184a089f044d821bc113a000f058c8179c16d206530325800340c6a0631031b8147c17820ab501f080e1415c60acf01a5805c606360a7e80b6c2264112e088d00a482254100a07d504148222c0eee0c2505258209c0fa607750444829cc05fe009d00da802940452039d04488124c196e031f0190829fc020b03650027c0d440701000b8000802340082089700038223c000a0a9b0047820140faa0829044581ddc184a089905258227c177e0091044d8022c10de008500418022400be00930027819dc0c26066d044e829cc00fe000b042a82bec020a0bcd0061804b4195a0077044a806d404c6089100a8c0a24027701d501054041610aa0afb040281f541052088b03bb830941136086f01c280414112605ef01aa806dc06fa036500b482b74004d0105840280e7410aa0afb044c8227414e60897054d81f541052088b03bb830941496089f044d821bc036a001d044681294020a0263014480b640d4e02010102822540a920bdf05ed803e6063a00f88082c08f40086062b021d80fec14fe042500688028a00170007004680004111e00850041802240122005f00498023c0116009b004a8002a00ff0a9b040281f541052088b03bb8309410de014f00a8805240276088d0448808b4070a0d4b0221810f407f6061f02b88161414fe09ed018f80d2415c60ae5057d80f7c075e036d01854002e11320a73044b82a6c100a07d504148222c0eee0c2505258226c104e07d303ba8222410de000b05e680de40186037b00968225406a201b50082829fc112209ed05448124c02be0cb701a68098c160202770144833040d4e020b04f48014c039a0bb28005c226414e60897040281f541052088b03bb830941496089b041381f4c0eea088901ce80e1400fe089302f780d54036e062b01be82254047a03650131827b41522027d0144805b4111a01970100806bc037e01c1050481314008e040b04f48002c01d5016d82528142c07ee01c102158110a00ff080501ce8226414e60897054d81f541052088b03bb83094149601b5000e8223400fe0263014481a9c04020205044a8152417be037d01b1803e614fe0acf0324401fe112e0899052582014073a001d044681294036a0a7303ea820a4111607770612808f400860569021d8224407f6024f053f8099c08460289035382252009f0001004680104112e00070447800141536008f040281f541052088b03bb830941132089f05df802441136008b04378020c0112009302318013c10aa0afb007a8224c01f20127003f8054402af013b01a4804ae064608908093c2bec184a03790648830ca00ff0897044c80bfc0faa0829044581ddc184a0a4b01ce80e14071e001d003f81294111900f9844b806d410aa0afb044c80bfc14e60a9b040281f541052088b03bb830941496089f00a7803e41a42007700968098c1122028900a18082a01f30899044b8053c0faa0829044581ddc184a039d01c280e3c068a007e807ac17bc06aa007b031680df40c020169058780f4200ff0855044b8226405fe0a7305258227c113607770445820a40faa01b5000e8223400fe00c7811e8010c0c520627021d8181408f603fb02d1802ce01460a7e8027c0004011a0041044b82264011600930048802240106089f023180bfc14e6008f040281f541052088b03bb8013c0009) (ReplayFast.packedGroup 3 0x40e0c4e05d703028179c08f60ae702268150401ef05270237403b6112e024f00a18108404d90079844b8226c113e067105b281ddc11160829040281f540afa04a305f5818a40c4e037901bd82f340c0a047b01a780d44112a0a6902c8829fc0bae035f056c830440e520c0702c78076408a205508036c225c1136089f03388118c05fe0a7303d68292410de005500768224c0bde01c30313801b404ee05c70120815f404da00410446801e4001a00328076c1eb4112e0055044d8227c0ce20463017f829cc149200f70446808ec001a00e500cd80844043202890019803b404da007900918010409220890807bc226c113e))
def a21 : List (Nat × Nat) := [(2,0x1e007e01f80e406e029), (5,0x78838419a0c005f02e016c07e03c01d80e205002000d0064029013006002c011), (32,0xff07883601a00c005f02e016c07802000d005c026), (39,0x5c02d414009904b022010a018), (54,0xf1070036019a0c005f02e016c0a104c82400fc078038814008003f01a00c8052026), (60,0x1e20e006c03341920c005f02e016a0a003f01e0080018), (63,0x8083e41b00cd06002e016c09103881840a204001a0098030016), (89,0x1dc0c706102f815e0a2049022810802e), (91,0x7203501900c506102100aa049), (99,0x2000ff07c83601a00cd064830817c0b805a82bc14409204502200f0071034812005c029), (118,0x8003801b00c005f02e016a08003f01e00e206c03401700b0050027810006002f), (119,0x1e20e106002f81700b604801f80f007602601000680320148098030016), (122,0x2000ff07c83601aa0c205f02e016c0b505802bc144099049022811007801a00c805c018), (123,0x7e03b01c00da06a034019a0ca04e02300b804c), (124,0xcd064830816a0af05102641240910478230114088), (125,0x4001fe0f907b83c41d00d806803081700b505882880f0070), (129,0x8003fc1f20f707883b81d80e807003601a80d006783341840be05c02d414409c03f01e00b804c), (130,0xd605c02d816a0a004f02641240880430214030016), (147,0x1b00c205c02d415e0a205002641240910460228030010), (149,0x1800af048823c09c040), (157,0x16007002000c205c02c015c0a004f), (164,0xff07c83c41b00d006683241840b805a82880f0070), (168,0x17107002000c205c02c015c0a004f), (171,0x6803001600af04882301100710308144080010), (182,0x7803801ac0c804881f40b005501f80e406e029), (184,0x61028813e092048823c114084), (201,0x2000cd064030017c0b805b026412207e03e01e00d005802b814008003401900c0052026), (215,0x33c19a0af0500244118088), (223,0xff07c83d41e20ef073030816a0a2)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd002a81244112201d5005f801b403020581011a808e40316018f00c880884052a0cc30078802d413d20047011180c1401f605d3057e8215401360095006b8006c00a60b8d00978282404aa0a5300aa8297414c6020b053580a44052e0302807dc2244112a059902cd8215400f3001b05c640156111a089f0338821bc105207d5002a816040c46061d0036822440b2e05cf033582b8c15ca006e8036c225403aa0148802ac22540b960469057e8165c0b360855044880754003600788019c03bc112e07ad044d8227c0ce2088f0437820a4100a07d500198224c018605ef003d801540c5a0601001bc19fc07a1003383d6820a41116086f044d8223c113e006d0446800340ce2046300778225c14920b6503bb820140faa01b500cd803ec0922089100a182fe400360033002a800dc0b02056d02e2816e403ae0bcd030382f940c5a066b02a3811ec16b6057b058b80d3c153e0af501bf82b3c031b0a85053f400de1122082904458226c00da088d03d6819c416ca06290313818140c0e05ed02f98179c08f6089503ce829a40b2200bf056c80604031a0191016a800dc025e0a39051e8114c058a01cd831f8163a01f700ef044b820a41116086f044d8223c113e006d04468066c0ce2046300da81eb4001a0b6503bb820140faa00fb02c0815fc0ada057300e68225403ae089102cb8173c15b20ae3057282b9c0a8201dd00ec8152c03b600550610815ec156a03e101e781c3c167501db80ed8082203bb0be50333818040c2e0c1480edc29240e6d01d780a180522039b00fb02b6819c40c0e0be503168151c0bbe047b02c88173c1832057a80a4c2234112a0123805f81d5a01f706710314803ec0b9500338104808440065006d825180522001f00ef044b81eb41492088f05b28226c100a006d02768140409f20505044a822341126023b00068003c14e602ff00da8048c0922089100ea802fc038301ff01054048e113e067104378222c10520123042a82bf40b3205d702bf815b40ae60623030e8047c0b82066b056d82b74032b0b7701f04048e0f5a000d011d82254112e089f0338821bc105207d500818165c032a05d702bf818740246066502a68082a032b0671057182b94160601230105807640cce0665030c8180418290103844a822440036024f00ea801e6017e0b8c8036c225c1136089f03388223c0eee086f0445820a4100a07d50231829cc05fe006d0061811dc025a01b5003c8215400820afd02cc8171c19ae06290313818140c0205ed023d8170415aa03b101e3401e6111e00790446808ec0f5a0a49044d8227c0ce2088b0414803b41122013f02488040a027f0607009cc150c17c90103844f8226c0ce207ad05248223c00f2088d011d803b41122059700068225c0eee088b0414820140faa089506108040c0afe056d02b98048c041601d90608804a417ca044d0662404a60906048901938032e019604308091c2924042202150144801ac04da0a3506874040e0b2e067105b28040c0c51) (ReplayFast.packedGroup 3 0x617001182cec184e0a69022682d6c069e012900874014e036a020b010a80864044202d70035803ac030a0a3300b180b0a008f0897017f829cc0eee088b0414820140faa08910081803b4036e01b50449400ce0ce2062903138175c0037060500df4002e09560b09054d820140faa0829044581ddc184a039b000580d1a001f0005004680004113e0bbf00488226c0116086f0445820a4011e080500038021c010a008300448017c012607ad00778225c001e014f009e8052c1122088d028080972001f000100468022c011e0093002f802440112008300428021c000e089f05df8001401de089703d68226c0ce2088f05b28209c0fa60775044482014001e003302768140409f20505044a822341126))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x54100878015615ae0ab48023c1ddc11160829040281f54033601970449806dc1129000d844d820a41116086f044f82d94161204ab0019815f4111a000d03388118c0e7a05bb01208002c112e02ff0539815cc0ada057f00208291c100a07d503bb83094008e0739009f8225400aa073b00298224c018601c301ce82eda00ab013f05f28199c0c02) (ReplayFast.packedGroup 0 0x5f81c7815ec1822062d030381804112a0b3b00ec829a40406022100c0802fc1122))))
def a22 : List (Nat × Nat) := [(5,0x78838419a0c005f02e016c09103f01e00ec07102801000680320148098030016), (6,0x1e20d8066830017c0b805b02440fc07803b01c40b005002000d0064029013006002c011), (7,0x12007e01f80e406e029), (13,0xff07c83dc1ea0f1077830816a0a2), (25,0xff07c83c41d80e806c03401840b805a82c0144078), (27,0x3c81c00c005b02cc1440a10490240064020), (35,0x36019a0c005c02d411006102c8124080018), (41,0x1f80e006b032015008003e81d80d806803081780b005702a8140092030014809802c008), (42,0x3ac1b40ab04f027012408a), (47,0x10007f83e41e20ee07603a41cc0e4070036019a0c206002f81700b5051028413c099049024411808a04001f80f007603081600a004c0248100040016), (54,0x6b032018007603401840b0050027810002c008), (60,0xd606701d80dc05e02c015c0a004f02300bc02c011), (101,0x7303581900c706102180ae049), (145,0x6b03200ec06802f01600ae050027812402c008), (156,0x2000ff07c83d81b00d7067830817c0b805a82880fc078), (164,0x6b032018007603401780b0050027810002c008), (198,0x3081440970490228112084), (202,0x7d83d01e60bc05c02d4148034), (224,0x70035810007603081780b805802b814008c016), (230,0x7f83b81d80eb06502a80f606a)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1720 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1720 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1720 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1720 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1720 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1720 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1720 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1720 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1720 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1720 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1720 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1720 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1720 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1720 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1720 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1720 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1720 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1720 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1720 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1720 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1720 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1720 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1720 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1720 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1720 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1720 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1720 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1720 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1720 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1720 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1720 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1720 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1720 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1720 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1720 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1720 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1720 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1720 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1720 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1720 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1720 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1720 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1720 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1720 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1720 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1720 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1720 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1720 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1720 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1720 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1720 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1720 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1720 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1720 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1720 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1720 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1720 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1720 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1720 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1720 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1720 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1720 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1720 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1720 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1720 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1720 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1720 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1720 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1720 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1720 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1720 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1720 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1720 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1720 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1720 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1720 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1720 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1720 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1720 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1720 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1720 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1720 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1720 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1720 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1720 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1720 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1720 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1720 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1720 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1720 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1720 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1720 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1720 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1720 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1720 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1720 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1720 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1720 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1720 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1720 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1720 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1720 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1720 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1720 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1720 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1720 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1720 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1720 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1720 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1720 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1720 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1720 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1720 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1720 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1720 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1720 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1720 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1720 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1720 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1720 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1720 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1720 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1720 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1720 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1720 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1720 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 30, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1720 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8094) : outRef i%2≠0 → outRef i/2<1720 ∧ newAt (outRef i/2)=i := by
  by_cases he0_63 : i<4032
  · by_cases he0_31 : i<1984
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
  · by_cases he63_95 : i<6080
    · by_cases he63_79 : i<5056
      · by_cases he63_71 : i<4544
        · by_cases he63_67 : i<4288
          · by_cases he63_65 : i<4160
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
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
          · by_cases he67_69 : i<4416
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
        · by_cases he71_75 : i<4800
          · by_cases he71_73 : i<4672
            · by_cases he71_72 : i<4608
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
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
      · by_cases he79_87 : i<5568
        · by_cases he79_83 : i<5312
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
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
          · by_cases he83_85 : i<5440
            · by_cases he83_84 : i<5376
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
        · by_cases he87_91 : i<5824
          · by_cases he87_89 : i<5696
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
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
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
    · by_cases he95_111 : i<7104
      · by_cases he95_103 : i<6592
        · by_cases he95_99 : i<6336
          · by_cases he95_97 : i<6208
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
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
          · by_cases he99_101 : i<6464
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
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
        · by_cases he103_107 : i<6848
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
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
          · by_cases he107_109 : i<6976
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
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
      · by_cases he111_119 : i<7616
        · by_cases he111_115 : i<7360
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
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
          · by_cases he115_117 : i<7488
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
        · by_cases he119_123 : i<7872
          · by_cases he119_121 : i<7744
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
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
          · by_cases he123_125 : i<8000
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8094 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8094 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8094 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8094 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8094 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8094 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8094 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8094 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8094 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8094 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8094 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8094 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8094 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8094 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8094 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8094 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8094 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8094 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8094 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8094 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8094 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8094 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8094 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8094 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8094 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8094 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 56, newAt (1664+i.val)<8094 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1720) : newAt i<8094 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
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
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := newPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
