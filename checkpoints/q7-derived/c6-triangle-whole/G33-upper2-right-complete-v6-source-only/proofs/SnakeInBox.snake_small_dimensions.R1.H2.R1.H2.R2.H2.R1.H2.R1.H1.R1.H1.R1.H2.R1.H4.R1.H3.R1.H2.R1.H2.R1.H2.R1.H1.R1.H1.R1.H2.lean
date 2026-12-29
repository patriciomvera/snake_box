import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x182060503940e4280ca0027e49d027fc9f827c49ed273c58927dc9f027749ce16209ef27ac9dc27349ea276c9cc05344fd05304fc05284fb272c4cf03800df13300de132c4c227589c9062814305089c8044c34c034c0d20cf422104f818404cc12f0450112044411002f40ba02e40b8 else 0x1e40a142844a0c2824a0627f89e127546c227f49f517385d117485ad16bc5b02838a0827f09f427b89e0274c55e156855b157056719c852313b862d13b44f118aca0a281ca0127ec9d219a06af19989c60f383cd0de4628189c2d60b302cb19842c627e89d1182460108c015118d00e7) else (if page < 3 then 0x14084f3134c4c40f403a30e083520cfc2d908cc190047c0ea254095426b093f268c942269093a247c9bc23c88f122d089e21e887919e8617185861a1f0c7c225b08d7215c93523548f71ee08de1edc8dd1ed88d42190863221c88621887d91f608651eb07ab218085f1ea08531e50791 else (if page < 4 then 0xc483110c4030e0c3430a0c243040bf02fb0be82f90be02f70bd02f00bbc2e709f827a09e427809dc27509d027309c826b09a826909a02550928244090023e08f023a021c0861cc872e1c947241c787111bf06f81bd86f01bbc6db1b0c6ba1ad06aa1a9c68317d85e2174c58515a0526 else 0x50408828ac6c91b1868d19345c1170058c14fc53b14e853814d853514d0529143450c14104b112c04af12a44a212844a0127c49e12584931020405101040210043fc0fec3f90fe03f70fd83f50fb43e50f803df0f703db0f683d90eac3aa0ea43a60d8835f0d6c3590cac32a0ca4314))) else (if page < 8 then (if page < 6 then 0x219c96d26847ba1eb87ad1e887981e587931c5c71513fc50118e46131344611130c6e112dc4b512d04b3183460c0cf86911a2c32f0c9c3261a94325047811d18a411a17fc5fd17ec68f022c62a129449512484910c582ea0b982e5053814604dc135038c0d6032c0c002f80bb0224302 else (if page < 7 then 0x2880a1f1ccca1e2874a1c286ca1a2864a18285c7221b546d61ab065c163c512007000507d4167179085c05f4858200c69919a4266132062515f87bf01e4232230423122cc4c611c060e0c608fc23ec8fa26e88df238497225c48e025c09b626d49b7222c88a22249a721a486625bc96e else 0x144c2b314585140dd44eb0ac84e6139072c171c70e0ae02c2231c94924bc15707cc6600f5c2de017c007015c07001b406b004000f002400818bc5f1161c4f813dc6c01adc4be13284c911d04751be46fa0cf021e0ed43b60da0369103c72f1cac69d1aaca2a1880a241524a22137ca21)) else (if page < 9 then 0xf185e1239487123a493d20dc58421008e8240483a245091316985f416045b8177489324c0905241889621bc870208882e23188c81c3c6d71c348a722988c924c495817245ab1b6063716503c4164c3761640377168c378153c550154c54d2248828224091522a08a320d891622ac517 else (if page < 10 then 0xf3c5ed06c0360006867603348b20bc4468204448f0b800f519f43f2172c67c13e84f40cd0636201885a197c62305c0a250cd810f086c1881a8c7e920281ab0e0ca2c1b3437c07a40e811c846902707a11c142db052471824787ed155804d058857407d81fc067473402287ff0efc3c5 else 0x1204482229065a018873518f085224607bd234c10617d4067173083002600eb15840f11f181e803c017805b48b82048804081005500b880211b43d21a6c43e28986030fac5991b98684012c5060b68548163849013785111350689166852716845c528a43d61a1c6850fc01ff1374216)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0xc742d507bc07e046c1ea14b45aa19a87101ca826509382260978442091820b08244e301204441b4c36c26408ce1a087190cc482c19b8824206c1b118008561a185590edc4b9228481e15146dc20702e41b786dd08d881f264899122f48481d800fd0c9030111f87ce1f884801214011 else 0x205881322f084f236885b25587ef1fc08d0233c9471f80948217888321388501fa07e61fac7cc1f4c7cf1f3478e21fc88123d480707c40ec2584962205492e230c820243c73e1cf08f622107ee26047c51dd886c1dd480124008e2238c97c088822308b498f214485523489c10f305d0) else (if page < 14 then 0x24d89381c683320cd4459115845511504531148451114044f113444c112c5f925945f719645a21718a2325d497312f01a6080c0ee03fc168041c4f90e3438c0d0c16c17ac3910e3c33b0ce417604101050d1c34404045ec03f857a15f44c507c01fa05600ef03e046c11b819801f095d else (if page < 15 then 0xb042ce07ec29603105ac086010808947fc0df475a0c1c7a61ecc4c114841ed254837a0c0c20221f095e1fc495b1f4092b21ec2d10d8c3b014244d9173c09a048481922c06791e9495f23e4827093040909f050e1b384b221087e520386be0ffc939216478b253893c20948341ca4934 else 0x458028084c0cf057c154065819a110007d06c813d1cc045b04f056a11701a906a017c03e8031059406604ec200065080906cc5f306484f007f45ea086456305bc3c70b4021a2294461042838415600fb2254119178c5cd22e4562155415a119c57703c856f053c1f2043010b04b00b4))) else (if page < 19 then (if page < 17 then 0x54c9801fe8978226497f25f87681d9874a225c7f71ec47b21eec76a1da476c21147f925ec97a25f41ad0b5082f042475b06b014008402cf08d461f00901fe15b41a100e020f0d000b307e45a808741e5069c3c3139c06805ac44600d41af059804504382060a1c19e0118102066c1e7 else (if page < 18 then 0x1e180261ed03a421b82c022b83f1289c01f1fa871c068c2811d049631c1c1871d1c76f1d407801f289071e7c7741d0075e24907431d48029249477f22ec7f81d2c7fb25e4908260c7441d607591ef07881e2878925dc0011dac7561df07571d3090a1de47781d187f61dec9091cfc7f2 else 0x26588b526d099d03dc54c03d8928048c664226c0c31ddc1031b684e20aac59b13540210d1873b0d142bf14c866b1d4c65d1dcc7720ce816a1f4859120ac8381df806418882b00da8831157c04905c4034266851f00ac02a005c32219b089a11fc058194072d14608851fb00331f8c810)) else (if page < 20 then 0xa108cc232c87d1c3040d242c2970a4c84a12e856b15003d5239c90324a481a19d455d1c9c570151c2c320848321aec57b15f0912102c05b1b105600a482910a4028f19cc9271b4854420346e70cc06f11ba07121c807261a5c6ff1bf87132288411202c3f420508b1264c994265491a else (if page < 21 then 0x172881801fc24f1b4056e07e0373067009e20fc83b0abc0301f004bb21dc2d2150475c187872816945a924448be0d9c46622a88ea169c24108a048e0e944e9136044311683f3072480f07287041cc412b13948ac28b47a41000805023825a0f508a01c183d8203083523108ca18502d8 else 0xa2e10ec04f196043a1220771105c695152c00302b80ad1f840a121189170ab87850ae830c120c78725680ab19dc0920ab06b00af02ad0af40ac15288b6064470b081484123bc93e20f83921b647a00b2894f01382a624704ce065c4c7246c48a244043c186c67420f46d423142b7)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x25c49711e2875e008c97125c49710a3c97125c46da061042325c43eb1b7097125c43b025c422e25c41f11b7497125c418225c419d25c462825c47510ec827a0a94971048827b00c497125c49711c60193219c29320bc7811d589711110266114c268000428a0a540fd0ed00af0000033 else 0x25c497125c443c25c497125c497125c497125c497125c412a25c49710a3897125c419225c429025c43b1099c9711e1c97125c488a25c46fb25c497125c43ea1d549710a3097125c417325c42c11888971049026b25c41e0223023125c49710f5497125c49710ae497125c4971061818a) else (if page < 3 then 0x25c497125c497125c497115f897125c497109c497125c497125c461225c497125c497125c42e00f5897125c452725c497125c49710a8c97125c47c825c49710a8878825c497120d497125c497125c428b25c497125c497125c497114d846012cc53025c497125c471325c497125c4632 else (if page < 4 then 0x25c497125c4177210c971095097125c497125c497125c497125c497105d497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c41870fd097125c497125c497125c43d725c497125c497125c497125c497125c497125c497125c497125c497125c4971 else 0x25c497125c497125c497125c49710aec9710cb897125c49710ed497125c405b25c497125c497125c42ba074497125c40c525c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c4971189497125c497125c497125c497125c497125c4971))) else (if page < 8 then (if page < 6 then 0x25c429f25c497125c497125c497125c497125c49710ee097125c497125c49710e1897125c497125c49710c2c97125c497125c497125c497125c497125c497125c49711f5c97125c497125c497125c497125c497125c497125c497125c497125c497125c497107b01a225c497125c4971 else (if page < 7 then 0x25c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c452f else 0x25c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c4971)) else (if page < 9 then 0x25c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c4971 else (if page < 10 then 0x25c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c4971 else 0x25c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c4971)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x25c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c4971 else 0x25c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c4971) else (if page < 14 then 0x25c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c4971 else (if page < 15 then 0x25c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c4971 else 0x25c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c4971))) else (if page < 19 then (if page < 17 then 0x25c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c4971 else (if page < 18 then 0x25c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c4971 else 0x25c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c4971)) else (if page < 20 then 0x25c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c4971 else (if page < 21 then 0x25c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c4971 else 0x1e3097125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c497125c4971)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x31c0ce04f023e3815c09e047c7024811c00f3c092047003cec26f3b09acec25f3b088cdc26b37097cdc25b37094cdc223dc072037019cd425f35096cd423b35088f603701a80ce5e12d9784a65e11d9784465a1299684765a111d602f015802f580ec05e02bec05e02b005eb01780b4057780b405600bec05e02d015ca42239c06e02f013ee02f013801f7014809c00f9c05e029013de029013801f701780a404fa80b40520258e84663a111ba01d00d8036d807403600bec03a01b005c6422364032017004d701b806402f5c032017003ee01900b801f500e806402b3c05e011007de011007802ed00e804401b6807401a00be804401a00b9202900c8026480a4022009920190088026900c804401324032009003c9008802400f48044012007c8044012007,0x92e08ff08d008a10873085d08470831081b080507ef07d907c307ad077f07690753073d072706fa06e406ce06b806a2068c067606600632060405d705a9057c054f0539050b04de04b104830456042903fc03e603d003a2037403470331030302d502a7027a024d021f01f201c50198016c013e011000e200b500870059002c0000) else (0x132091044821efe171bf8586fe14fbf84eefe137bf84befe11dbf8446040fe07b02fdf425f7d096ff03d816c077fc0f606b01dff03e81ec077fc0ee05701bff03b819c06ffc0f207701bdc42c37109ddc425f71096dc42537108edc4223fc0de04f017ef033813c05fbc0d604f017f1037813c05ffc0e206f017ff03881bc09fc40da06b016f10348124053e40e2069024e90338124053c40d2067014f1034819c093610a7d842776109ad8425f61088ff030817c09ffc0c205f02de102f816c09f5d086fd030817403b840ba05b00ee102c8124033e40c2059024e102c815c093c40c2051008f1028813c023840a204f008f1030814409f4409e049008d3c25f4f088e781bc09e047be04f025811f3c0a204f007db027812c017ac0b604f025e3813c08e007,0x92d08fe08e808d208bc08a60890087a0864084e081f080907f307c507970769073b070d06df06c906b3069d06870671065b0645061705e905bb058d055f0531050304d504a70479044b041d040703f103db03c503af038103530325030f02e102b302850257022901fb01cd019f01710143012d011700e800ba008b005d002f0000)) else (if page < 3 then (0xab015d480a69c04f4a0259d00ecd806e640332e0179500ac880463c01f1a00d89004c3801ff41f60db05dfe83ec1d60bbff07e83ec1b7ee0e706b82dffc1ee0e706bfc83dc1ce0b7ff07c83dc1affa0f907a82d7c41de0eb057ff83c41de0ebf907883a4153f20e907382a7fc1be0db04ffe83741b609df90708364133f20d906b82674419e0c7027f3831c10e047d7063821c08fce0d7063811f9c19e0c7043eb833c18e087e706b833c18fea0b50598296d41660a504add82dc16a0b3ed05682ac14bd60af05682af9c1520a7043f382dc1520a7b7054829c10fce0af054829ebc1520a7043da82b41520a5bf04f826c12f4209f04d825f6c17609f04ded827c13a09bd905c826412fb209904b82266412e095044eb82dc13e097d704f825c10f6e09f04b821f5c13e09904bdb827c1320979f04c825c10f6a09d04c8256a4132089043d48244112087,0xa540a3f0a2a0a150a0009eb09d609c109ac09970982096d09580943092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 4 then (0x3c015c070017004eb80ca02e009f002b80c002e009dd02b807402e009db02b806c02e009f802b00e002c009f002b00c002c009db02a006c028009ff02780fc01e009fe02780f801e009fc02780f001e009f802780e001e009cf019403c013e004f018003c013b404f00d003c013f004e01c00380139c03280700273809800e0060027fc09003f01cc021e009003981c0021fc09003f0194021fc0e004801f80c0010fc07002400f80600087002400e60600087803801200700300043801200650300043f812007e02a8043f817409003f00e8021e00ba04801c0074010fe05b02400fc0360087802d812007001b00433812004e0118043c01380900380070021e009804801c0030010fe04801f8026010f004801c0026010e004801800260109e0480078026010fe04f01f803c005e004f018003c005ff03ffe81f7ec0f7f2079f703bf881c7bc0dfda06deb035f481a79c0cfc2061df02fee81776c0b7b2059d702be88146fc07f7a03dbb01dd880c6bc05f5a02d,0xba60b6a0b3b0aff0ac30a870a4b0a0f09d30997095b091f08e308b40878083c080007d107950759071d06e10698064f061305ca058e0552050904c00477042e03f203a90360032402e802ac0270023401f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x2600b8c00bc08ddffc0e003f01cc0c1fc0e003f01940c1f80e003e01800abc00ce030015409de00e005d01c00c003ae005d01940c003af007002d00e006001a7f03f015c07e03e00bbf815c07e03280bbc015c07003280bbf81c00ae03f018005dc00ae039818005de00e005701c00c002ee005701940c002ef005b02b80e00360177f02b00fc0650167f038015807e03000b3c015c0ac03800b8059e007002a808f800c0055011ff03380fc04e011e702e809c03a011fc02b80f002e011f002b80c002e011e702b809c02e011dd02b807402e011db02b806c02e011d702b005c02c011d702a005c028011ff03f013c07e03e007bf813c07e039807bf01e009e03e01c003de009e03981c003dfc09e03f019403dfc0e004f01f80c001efc07002780f806000f7002780e606000f78038013c070030007b8013c065030007bf813c07e02a807bf013c07c02a807bf816809e03f00d003dfc0a804f01f805001ef804f01e004601ef004f01c004601ece04f013804601eb604f00d804601eac04f00b004601ea804f00a004601ece04e013804601cae04e00b804601cfe04f02700fc01e00e4f027004601e00e7f02e813007e01d0063c015c09803800b8031fc09e04c01f803c0189e04c008c03c018fe07001f80c0013fc07001f00c0013f007001c00c0013fe05701f805c013,0xf660f540f410f290eed0eb10e750e390df00db40d6b0d220ce60caa0c610c250bdc0ba00b570b1b0ad20a890a5a0a2b09ef09b30977093b08ff08c30887084b080f07c6078a0741070506c90680063705fb05b20576053a04fe04b5046c043003f403b8037c0340030402c8028c0243020701be0175012c00f000b40078003c0000)))) else (if page < 8 then (if page < 6 then (0x1b20d704bec835c18fb60d7c7053821f1c12e087a704b821f1c11e087c7044821e9c11208797044821fd81cfb81cf5812c057ec0d602bda06b025f7033811f4819c04fa40ce047ca025da065e6023d6023ce023ca023be057023d902b811ea8057a8156e81579804ed804eb804f9815ea804f4812401364092009d2059024c902380274812408f64092047a2049023e502ac9002e5024e6023ac0473808e5011e6013d804ee013a804e580ac0175806c0172c01a00bac01a00b8e027003ce017003c7007801e3802400f3802400f7004801e5002c6013,0x6b1068f066d06580636061405f205d005ae058c056a055605420521050004df04be049d047c046804540440042c0418040403e303c203ae039a03860372035e034a03360322030102e002bf029e027d025c023b0227021301ff01ec01d901c601b301a0018e017c016a01490129010800e800c700a7008600650045002600130000) else (if page < 7 then (0xba05a9b4c57f9ae1000404ac242ca8240c46205c42203f4437bd28647910beefa169f6b07c01e3811bb41c0060dde0e00306ec06d016b581a6c19c04ec400b401a5f805600b2aa021800c004c8054026012004401200500180092e03700f806002f013003a3803c010007402600cbf02000fe07302780fbd817c0b805b829812d2c03280f006002d0066f02f814009f04d025b7817c0a004f825811dbb8d8a05a02b6f02f813ed01200340084d80e603e01c00dc04dc40a2049b802000e206e03280c39c19e0be05802bc10fe005de04f007c001c20de06c03401417c09e00fdf06b827e6c07601f00e006e03201358010006102f01700a0020ce057023cd80ec03e01c00dc027f60eb055f783ac157da0eb055f783b41d7ce0c7053fb839c14fee0e7063f7839c18fd20e7053f4839c18fee0e9073f783a41cfd60e7fb06d826f7c1b609bdd06d826f7c1ba0dbf706b825f5c18e097f706b831f7c1ae0c7,0xaf40adc0ac40a9f0a870a6f0a570a3f0a280a1109fa09e309be098c09670942091008eb08c60894082507ce0784073a06f106a7065e061505e305c205930549052804de049504840463041903f803d6037f0328030702bd029b027902570235021301f101cf01ad018b016901470125011000ee00cc00aa00880066004400220000) else (0x3101780b710168047d01d80b7880c405bc80a4033c80dc053880a4023880bc053880b40530207f03efd01e80ee040fa071c405e011e2031008dc8286fc173720b188014005e02000880380192e01d80bc05a0260075f028813ee8027804401ee406a03301900b405602a0088025c80d406603201500980480110013901a80cc06401100480140060027203201680ac0540260120024004b681900a804c02400128e06402a01300900048681900a804c0240012d2022009002800c004ac808802400a00300121a022009002800c00484808802400a0030012050f8419404af807460be01f74437905900cb7a1a782c01540300156f034d05802a806002a90044306f017a42111c1b805cd386460a60520098049a70c9414c026d306460a60136482fb05000832205000825484001f40f607702000f40760374d625683b80dd7d025002969023801d6a0afe09c00e5a604e0072d415fc130018b4c09800c5d02d3827803ddac1fc07eed60fc03e6ee36283580adbb8d8a0da02d6ec362e9a06401234d19cf1002b805d880bf37e0150028bf05d1,0xc960c760c560c360c150bf50bd50bb50b950b750b530b320b100af00acf0aba0aa50a900a3909ef09ce099c092d08be084f07e00796074c070206b8066e062405da05a80577054604fb04b0047e044c040103d0039f036e034a02d702a50281025d022b020601d401af017d01580133010100cf00b70092007a0055003d00180000))) else (if page < 9 then (0x3e80f403b0203db105682a6e4152099b905b82a7e41720b7b1054824604063e20b1048f882c4153620af056d882bc1237e0b7057f882c415ff80ec06f0203ffc063f80e7f01ede82d413b7a0b1bd05a82b6f41760adfd05e82768413a099a104f826684132091a104f8246c41437a0a18103f81c6040e20618103c81c6fc16e09fbf057827efc1437e0b1bf05eff01f80eff80fc06f0207f030e7832c09e04bfa03d01afa03500efa03b01af203500cf203701af203700cf901c80dfc80e4033f80dc05ff80ec05ffc07e02fe2031017de82b413b4209d048d0827c13b7e0bb057df82ec13fc20a104ff08284123fe0bf057ff82fc13ff407a02d,0x7d207b1079c077a07580736071406f206dd06bb0699067706550633061105f105dc05c905b605a30581056c054a0528050604e404c204a0047e046904540432041003ee03cc03aa03950380036b034a0329030702d802b70297027702570237021701f601d501b50195017401530131010f00ed00cb00a900870065004300210000) else (if page < 10 then (0x1dac2f80fc03d01b00c201ded617e07f02000f406e02f00fa9e08003081780a0049018004401d74015c0980170062aa02000e206c028013c07602f0030013981ac0cf064031c10c04f8c00e006a01d00c80580220078003fc1ec0ee067827e3805c01e008003a013b001c40c205e02e013c041d60be05802bc14c08eba05a70115d009701fc0dc03001780980255c09003f818409e03e01800bc04c02000880380116004001840bc0550284f019407601ebf02000fe06e02d813c077bb8ce60ce027ce80e603e01e00ec0552c03280f006002d0156ee34d804f7813c097fe0ee06d827c12c08eff06d827c13a096dd804ec2051024f802b010007103701ac0a003001780b403a00cd88673ddc6c5009d380dc05e027812809200e004d380dc06902f013c0940490075f82bf82b0138011006e102f815f701760a004e8268119ae0c705f028013e08e9700f805e023008803a7403e01d808c03a01ae80703d8a0fe07001f80c16004001840ae0500278067d81c40dc06102f016c08c02000757023801ec008003081780aa020b001840bc0550280083281680ac012005001abc11e087fe07801f80e174013c01e0094b80dc03e01800bc04c00bf007002040fe0738003c41dc0e806802bef01600ad0550290119dac2fc0fe03b01b80c204f017d7e048004000910028013c05e0200088032e007f038819409e0309701fc0dc030017809801d2e03f81b806002f015003a20050016807402200eed60fe07c02066803b01b80d400bdc0be057829812208ef405a01df407601d,0x11c111681102109110520fd20f7c0f180ece0e840e2d0de40dbf0d590cb50c6b0c3c0be50bb30b690b1f0afa0ad90a900a540a3c0a1b0984096c094708e3087f0833081207c90780073606ec06d40695063e05cf05ae0564051a04d204b00481044f03f803bc0372032902c30291023a01f00199014200f800c60089004000200000) else (0x67032015802c011788338058022eb06d82f01760aa04fe73067032009dbb819c06a0270130044004ed60fe07e020777035819c04e0265a026012bfe0f1067032015fdc0c705f02c015e087b405402965003501680a404c008c420ba05b00feaa04b80fe06e035813c05e02d0025f80fe07a038817809e03bd706382bc13e091ae002c4005e0200088038018008ed617e07f01cc0e204f017d7e088024009e0300100048018008d004f8244118088b8838010006e030816c0a004f023008001d2008003881b80d006100880300117e02580ac01d80c00540240064700aa02000e806801900070835c1a00c70507702f81600af053023b6c16209f04b023afc84b815c06e01d80b401d74022009c048014009e0300168088024004afc090037014007c02f015008001c00c0026d82f814009f04b023ac007103081780b00500105d006f028013a096047021804401ef0073036c19c070033015a000ec03e01e00e006e0320180098041bb0d37b100b204c023d7027805c01ebf04f80e806db100cbac40b405602a50827404401e0080012e883b817608e01700b2aa827804401e0095f905700bafc82d00696a4045744150028ba20ac0165602a0058028d8869b02a5d02d8074036b405700d005d88416c036c420ba01d6ee358da704f008803dac41b405a02a6b106b01580a97409e01d007a000e206e03581780a004f02300c005600ebf00e805c02c014c0880145f909702e815c07103701ac07c00e,0x10e310a71078102f0ffd0fa40f720f330f110ed50e8c0e6a0e200dee0d7b0d240ce80cd30c7c0c230bb00b740ae90a790a1309c9097f093608fa08a108140787073e06e70674061e05a105890557052804f904e104af0466041a03db03b6039103790354032f030002db02ac027d02580233021b01e901b70185015600cc00730000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x9d01fc0fa03b009d8010006102f01600a0011bf00ac03600ec05e026012003a200500088016aa021808e009bf838010006e03081780b6050027812404000eba20ee04701f407a02ee806ee33985f810007f02f013c07c037ddc6c503f817c09ff80bf04081c78183f00f9bb41fc090037813c05e010b4e09e0480078021d60cf02780bc044012007dd106782fc1640a004882380dc03e01b80bc054010e847032e8833c15e07f03881980c806101f00c005a020b4c0a100c0042aa03f815c08003f81b80d206702f014009e03e01800bc01d9ccaa817107f038015c0a103f81c40c205e028013c07c030017803b3983f810007f03981c40dc05e02800c005a029aa812e07f02b810007f03381780a004f01f00c005e00e0026ee36284bc1fc0e003f81840bc05002780f805e020aa80df06782840c1bb82c00e004e02000c205e028008804001d00cef834419fee0d2c143be0cf0508147771a6c0e742013cf0580274123d08e0607f037819009f9e0b004c82467c12208fe847030a701c40c805e027812808c011007742381831c0d4049023d0827c12bac40fe07703901a80c805a02a74238181bc0c804f017dd004e0072bf008e000ff06b833c14009fcf04f823f1003b819e0be05802a805dd08e0606a03301933c12208fafc55500974238183a80d4064e8470307301980c95f81200120086782bc11fe20d1067f0834419ffe0e106e033c141a20cf048eb02d81300970435a608c02600b0020009802339833809e013ba00ce04e02400fa06102f00f0040013d706702b4154086016008b601700a004c825811100078035c19c0ca05e82b412008cce04880b0045bb8d36555064016809e0470116a0330190098048011002800c004,0x13c41387133012ca129a126811d01184110410c51096107110180fd90f830edc0e280df60d350c5a0bc00aff0a580a19097f095d0939090a08e508d008a10855082608040777072b070906a306570632061a05d005ae0555051604f404cf04900451041f03fd03db03b9037d035b031f02c60294021401be0175010400d5006f0000) else (0x39c18e0be05802bc11ddc0e705f02bc15208e8003841bc0dc0678283d01780b805a8290129ec0be05c02dc1640a6be05c02dc1640a604b4001fa0fa0760370179d80bc05802b414808cec05e02c015a0aa0467602f01600ad0550293a01700b005482981490007c83d81e80d805c6802c01400910470232000f907b03d01d00b8f606f03601ae0c604b7d03781b80db065026af01700b50590290129e80bc05c02d4164094dc05e028013a0940465e028013a09a04a0233701780a004e8268119700a004c8258128088e805c02c01520a60445c02c01520a60520223601700a004c82501118c0a604b0238110087be05e02ec1640aa04d7d02f81780bb055026be81dc0ec0758328155bc0be050027c13408e9701b805e02a013003a2005000880380180088003fc1ec0ee06f02fa000ff07d03b81bc0beee05f02c015e0aa0474001e20ee07403401610007083781b80d80507803801a20ce0640243f81e00ef073033815d900a804c022410d90098048022410dd40ba05702b0157b40ba04f0270137d80ad0550290119f00f00748398191a00910470230111cc0b6057029c10df00d906b0320131cc0b6054029c10dbc09f04d025811df80f007683a8159e00e90730320151f00e90730320151f00e006c835819155005e011007d54027804401f55009e02f007ff83ec1ee0cb9c04c0256d0138095ac0540297f01f00f5b001fc0c205c028013c03bdac2fc0fc03f81b80bc03b,0x10aa106110180fce0f850f3c0ef30ea90e600e170dce0d850d3b0cf20ca80c5f0c160bcd0b840b3b0af20aa90a600a1709ce0985093c08f308aa0861081807ce0784073a06f006a7065d061305ca05810545050904cd04910455041903dd03a10365032902ed02b10275023901fd01cb019901670138011600f400d200b000590000)) else (if page < 14 then (0x1740b6059fe03d4169ac40e7550027ac40277f04000f80780380180082e208001f00f007003001058410003e01e00e00600209d820007c03c01c00c00413704000f807803801800826a08001f00f00700300104bc10003e01e00e006002096820007c03c01c00c00412904000f807803801800823a08001f00f007003001046410003e01e00e006002088820007c03c01c00c00419c046ce0634e02363013b3902d806d9c817403ace4621eb067832c191b60cf06583225006801b80c0052026012440092047018008002200e9701b80d603e01780b401d1002780c004001100600223005801c008003201400447007802000e806802800c9401a007003001480980113a03d00f807803b01900aa7407a01f00ec06402a00d4e807c03c01d80c805401a9b00f8070037019009802d1c02e00f004001d00d0032fc08003f81d80dc05e01f4e80f403e01e00ec06401a9d01e807c03c01d80a80353403a00f007003501200526803c01c00d406402400a4b007803001680a804800c9400e006002901300900112803400c005202601200226c07601f00e006e02600b4d80ec03e01b80c804c0168c016007002000c80580117e04001fc0f406e02f00fa30038010006402c0140045c010007103701a00a0030b802000e206e03601400612e03700f806002f015009a5c03e01800bc0540260074b80dc03e01800bc05400e88014006002000880380191002800c0040011006002220050018008002200e00458010006102e01600a0020b002000c205e02c01400411002800a40320110074401e00a8010004400bfe0fd075837819e0be,0x1275125312311219120111e91192113b10e4108d10360fdf0f880f310eda0e830e2c0dd50dc00dab0d970d820d5d0d380d200cf10cc20c6b0c140bbd0b660b0f0ab80a610a0a09b3095c090508ae0857080007a9075206fb06a4064d05f6059f054804f1049a044303ec0395033e02e70290023901e2018b013400dd009300490000) else (if page < 15 then (0x5c00fe071034013c060011b002000c205e02e013c0232e03f813c06002f015003ac007d030817809e01d008c400a0029010004401c007bf02000fe06e02b813c06f4e03701780a004a023003a5006501800a404c0089e02780bc044012007ef02ec13e096048823ac0071030815c09e019de04f827412c0910434e807c03c01d80a8027a00c70580280122087de06382f814009f043cd00aa03c01c00d40497003e81c40dc050016cb80dc030017808c01d0007e83b01d60dc05dd8010006102f01240333601f00e006e026009cb80dc03b01780b401dae0c705f028013e09a8003fc1ec0de06782fbb01d60bb05802b41190007f83a81ae0cf05f7382e01600a90520222000f107703b019e0b0de06782bc14009f04d5c00fe071036013c0235803c01640ac04800c5700f805d02d01300396c03e01b40d404c0165a00f006903301200517c03f81f40e805c01dc2009002800c002400d0c02600b003800d0057703781a00ca063023a000e106e033c13f0187ba0ca063013f401520a0048821e000ff07d033c17dfe0f607583781579e0b00500274123c20a10110078021d041f809e03e007ba083c012007000874107802b00e002ce820fe07001f80c1d08dda0e0030008fb81bc0ca06302473c1600a00488233ac15e0a6050823afc07f03981b80bd69c1c009e030007bf41f20ec06e02d78419e09f04d025b981ac0ce064021bf81f80fb07502ebf81ee0e606b02dbc419e099048e782b4140091fc06701f2e81680b3,0x112f10d81081102a0fd30f7c0f250ece0e840e3b0df20da80d5f0d150ccc0c830c390bef0ba50b5b0b110ac70a7d0a3409ea09a10957090e08c4087b083107e7079d0753070906bf0675062b05e205a50566052a04ed04b10475043903fa03bb037c033d02fe02c20286024a020d01ce01920156011a00de00a20073004400220000) else (0xe206e03081780a0049018008001355025c06702780f806002f0050012b810007b03881ac0a003e017803a5c11003f814009e02f010004400f00071037012406002901000440190003e01e00a4040019008803801955022005001800b4040019008803aaa04400a0030014808003a0110074001b807803701800bc0540290107002000c205e02e0140060011002f103701840b604f024804401d4e03881ac0bc0500230038017dacdde0f1075836c17808103ff103701840bc04902380c00412e05701b807603001780380170007d03881940b805001e00c22207103701840bc0490180083881b80c205e024808002200efe071030813c092020008803a580ac03881ac07802f01680322009003881840600110070022aa04400e204f0100044018004aa8110028013c0600200088032aa04b80dc04f01d80bc05a0049701fc09e03001780b401c00b9701fc09e03b01800bc05a00eaa811002800c003a019008803bb81bc0be05802bc14009f0477103701840bc049008803afc83b819e0b004f01fc07f3805001680740260110075c010007903881b80a00299701c40dc03e01780a801d7e03f81d80e206e02f00fa9c07b037016c0a00460075f80fe07a03881840b602f9601b006002d01500740196004001840b604f0248076e008003881b80d804f008d380f606b02f014008c00eff07d03b819e0be057827ec0080030815c0a00490104a015006801a80b40520088003081540a003c00e806afc08003f81e80c204f017c001c40ca06100880380110007f83f41d80db05e0276e0080038812406002f004df80fe07a038817809e03ebf02000fe06e02f016c0770007083781b60d00638282fc07f03d01d80e204f017df810007f03d017809e02f8801c40a002000880380196003881840b805b0278082e007903881b80ce0500187802900e806402600c0045c00fe07103381400920309701fc09e03001780b4017e807603201780b404c00eb081a00b005002481180111103401600a004902300222204a015006801c00c005c4408c02600b0038010007,0x17a4173516c2165215e115711501148e141b13ab133b12d91275120f11ad114910e6108210200fbe0f5a0ef60e900e2a0dc40d600cfc0c960c330bde0b850b2f0ad80a810a2a09d3097c092508ce0877082007ca0773071c06c6066f061905c2056b051404bd0466040f03b80361030a02b3025f020801b1015c010500ae00570000)))) else (if page < 19 then (if page < 17 then (0x43002fb41ba0c8dd0640237741960c8fd06e832013bfa0e106e8323f41ba0db0646d82741360869f04e826c10d9009d046821b741b60c804ee402b413a08dda05d0270136087da05d0278136087ea05d02b0156087db04f826c10d7609f04d821b6c17609b043788344190091d10640237b41a20c8dd0688323841ba0db0644b80fe04f01780a802200eb001fc0c205e02c01400239e0ad04f8246e884a01680ac01480980119e0c804f82601220869701fc0dc02f013004401d2e03700f805e026008802f10955025c0ff05f81b806002f00758010007f030817009e011b505550480048021ac0ce60c802458419408003901c40dc05e02d01500a0046018008801c00a0025382740ba037016c09e04b02300f807803b015003ba11c0c2fc17003f81c40c805e028013c07c030b4c11006c02e014009602800c0052020008803a5c0ae03901b80c803b01b80c005e0120070013a11c0c25c07f03d81dc0dc06401800bc01d0007103701600a004901800a404001900b4301d80dc068033811804c016007002000f5c08003881b80d805001f00c005e02a0076ee36285f81fc08003f81b809e03b01beee36285380fe07b03b819c0a004f00757020007c03c01b80bc054029010003afe06e02f013c094049018008002200e8003f81f40e206e03581700a003000efc01e40ec07103701600a003801800a7a11c0caa812e032013c0760300178012700fa07102d80b405402000e80680190007f03c81b80bc03e01e00dc060020aa8110048014005a029010004401c004e004001840bc050024811c0600110077002000c205e028012408e0300088032aa04b815c06e01f00bc05a02900700134d058010006102f013c02200d004d5409702b80dc03b01b80c005e00eb4c09804001840bc050024804c023550220090027812406001d008803aaa04b815c06e01b80bc05a00e0024c02000c205e02480dc0320160046e02800ec06002f016807402200e8003700ec07003001780b404000e,0x16bf16aa168816661644161515e615b715881559152a14fb14cc14901454141813e913ba138b135c133a131812f612c71270121911ea1191114810f1109a10270fd00f910f5f0e930dee0d540cba0c220b950b0b0a8109f7097708f7087a07fc077f07020682060505880508048b040e038e031b02a8023501c2014f00df00700000) else (if page < 18 then (0x75836c19e0c805d821b1c0d4066032013c09804701100280099c0be050027c10f9e0be01700b004401e00e7f833c13e09a04cdc00e206e032813c0600118003841b60cf064027fa085f819e09f04e81c80dc05b02780ec03dda8e8269baa812e03700f806002f0070034012004e106402f014009d04d0233a001ceaa02b010e06c02800f006002d015008002200ec805f824411c0880086e02ec14009d046021bc41ce0c806382ff81839c1900c705081c2aa021c05a011006ef027c12c08d0436f02bc13e09d0436d832015409a048823810dd60c805f82b410d9e0c804e82441110007e83e81b80c8056ef036814009f04e025811c087eb06782bc142086eb06502ec13a08e046021b781760a004f825810d0007883ac19e0c80586d833c15409f046021bb817c0af056823810d55010e00a0024001e20ee0740320161d60c805e02c015a0868003841bc0db0680320141960c8046d5823410dda0c8046f6832c191da0eb06402b7f41da0eb06447823410d5608f04365823c10dd40ba05702ac10f9e0cb064021bac1960c80436d832c190086eb06d832c1919004dab04d821a6c11e086eb05d82ac10d5e09f047821b2015a08d0437e83b41900adbb05682ac10d5e0ad055821b2012208d0436402b412208deb05782ac10de20ed06402b72815409a047023010dd80dc068032819008c,0xf930f4a0ecd0e910e3b0dff0da80d5e0cd10cac0c2c0bd60bbe0b240adb0a920a560a0a09cb098f095308fd08c10885083b07d8079c074606fd06b3066a062105ef05a5055c050504e304c1049f047d044e041f03fd03db03b9037d034e031f02f002c102ac028a02680239020a01db01ac017d014e011f00f000c1009200490000) else (0xff077833f841be09fea0736d035a2006102780c004001100700238019e0bf048018006202f8803c01c006002780c00400110070022000f106e836419e0b0bf05c029c12e070033c0fe07103701980c005e02300f806002f01100380159cc1fc0f003f014409f00070833c13bb80a003e01780a4040011007001e000f106782a410d7441680ac04000f80600290130080011fc0f00408187819ac0ce617007801fc0e404f01800b40537402380ce04e01680ac04e02400b40440118003fc19e0be01d00db3c17c0af01600a38199cc2e01600a703c019e06102f012008c030010004401c00d00500133904d81740b601f00d404c016b805b028013c09904a022010d3601f00ec06e035013005b6285c01fc0f007001bc0c004f0180047c01c00ae037818009e02ed8a0f007001bc0c8060027c001e20cf05f02bc11c086cf0277f835819e09f04370835819e09f0434d00e803501900900299406a02000e806803200cbf05a82b41520a60444d00ca03b01b80d73c15e09d048e782bc15a091eb067832015e0ad0435f806782bc14009f02780880099c04f024ca009203801800a404c024008dd02d402600319e0af04f8247f81e006f02780befc155025c0cf057028012206e01f00bc01c0048e03f41d80eb05d82b414203c00e80336285c01fc0a103f01f00c806102f013c05a01d0088038009e20e1068fd03d01c40dc05c02800b6bf02400dc05001f00bc04001b007002c0099c8bf05a62bf03c01d80e606d83381940bf05702b414c09004401c40dc05001f00bc040011007002c0099c08602b013804401200300133810e04e009e730730338190066032013f7419c09dbf00d706702a810c02c0116702180ce04e0090013a1036819c06602d013b6283f81c008103ef03339169818e0a004f823007a02dce04f8274137b80db05d828013a08cd6067032015809c048013801a004cf04f826812208cee05782a814c08e,0x160415e215c015ab1596153214dc145e1414132112d512a5123611f91179114a10bd10300fe60faa0ec20e5c0df90da20d220ccc0c730c1c0c070bcb0b8f0b450af00aa70a6a0a3b0a0c09c3095d093b08d708a50876083a07a007220661063f05ea055d040d03aa037b0322030002a7025e021201d30160013100e80078003c0000))) else (if page < 20 then (0x4001e20ee06782c01400910087f83f419e0a1ff078833c1439e0b104f826b8183c00e19e0be04f827403d00078833c15b7e01fc0b1057813c03a011fe058813c05a01d008c001c20dc067824781808f6285841fc0f004001c40c805e02d01580a004f01f00c310033c17c0ad047021805d74019e0be050026811c02200f6782f815e0a9cf05f02bc15b0007883a019e0b0f106f032818c08ee8007f037813ff81f807c037813c05ffc0fc03f01f36285c01fc0f003601900b4056028013c0617e419e0be05680bae8833c17c0b001880473c17c09f04b02473c17c0b004f82478185f81fc0f803f81e80e406a032017ba085c01e008003901b80d005001876a0b803c010007203701a00a0030e706f034019e0be05802bf3c17c0a004f826803d7e02000fe056028012004f018008803a004dda0d106781c80e0064030740037813c05f0007f028009e02d00e8046000fe05001fc09e02d00e8046000fe03f81c809e02d00e80460007f039019009e02d00e8047a001c40de04f8003f41e20d006782c2000fd07083781a00a003078833c15e0a004f80bbc41ac0ce06402bc13e08ee8006a03369b07f01f8027d001d406ae800e603376a3a081cbf81f007e03c7f03f00fc07cd8a0fe03f01900b4056ed40f003901c3a083c00e4070e860728003841b80d0050027f3c1760a004f807b841ba0d906782f814009f0474001c20dc06782800e0060027807bb817c0af054823b7c19e09fe106f833ffc1be0cff1077833fbc19e0af,0x113b10d710a81079104a10250fe90fb90f600f170eda0ec20e0e0db50d4f0d200cf10cb40c780c460bfd0bce0b410b020ab60a7a0a3e09be094b08d80882083907ac0753072106ca06660602059e056c052204cb0482042c040703d503b0038b03660337030802bc028a0258024001f601ba015700e600aa00880066004400220000) else (if page < 21 then (0x6ed36285f81e00e003f81b80c005602780efb81c20cf065031811d5f822009002780c0040012002dd00480088021c08dda0fd068033c140060e847030bf05c01e007f030817809e03e01870307f03c010007f03201780a004f01f00c005e02a0075f905e02ec16e0aa04d02000fe06e02f00f807803001000660007f03701900bc05002780b403a01100751819e08003301840bc05602380c002200e0034001c20cf05802473c16e0af048df808003f815809c027808c023c0caa80f003f817809e03e018008002200c0024001e20cf05f02bc10fda804700070833c1337e02000fe056028013804f008c001e20cf05f82bc13a09a04300bb3817609d048821b6819c06602d0138091f80bf05781f3a005f81fc08003f817809e03e01d80df3985f81fc0fc05f81fc0f803b01be782ec1600af8003e41c20cf0507032e803b01bc0cf06402fc15207e03e01e0031b142c00f006e832013a070028013c041e20cf05f827fc419e0bf054f0237699cc2fc0bf04f81fc0dc06402780ec06f9e0bf050027c120013008621067828013e04f01800bc05a02200d003ed3833c17c0a004f826404574019e0be011007803974419e0be01880a6e8833c17c02e01476b36281fc0fa07103301900c204f01f00b40419cc1fc0e004001cc0e206d03481900c205e02b014009e03e0180082aa03f81dc0e0068033c1940c6050827811c07f03081780a004f00f6732aa05c01fc0e005702840fe07103081780a004f01f00c005e02900f003bc41dc0cf057828411dbb8aa80fe070033c15c0a104f01fc0e006102f014009e03e00f003bf819e0a905081f80e1f80f804081fefc96a0aaa0fe07803801ac0ce06402e815c09c028013c015c0c2e00f004001c80dc06402800b4053e20ca063027fb51c0f6819e09f04e024410fc20d006782c414009f030007b8417c09f04b023b81835819c06a02700173c17c0a004880b8050010ba00db06782f8140086011007b3c16e0a004fc001e20ee064031c1600910385d006782ec14002200f7f831c14009f0476782f815e0a0048f8833c1520a1f9078833c1900a1ed6100076037018e0bb03e011fa085c00e407103701a00c2011,0x18d3184617fd17971765170c167f15cb150a147f13e713aa137b1315127b1231121911e91183111210d6108d105e0fde0f6b0f3c0eff0e650de50db60d870ced0c970c0a0bb10b650b260ae70a4d0972089707a20759067e06350606054504c50496047e043503d20396034a02f4028e025f01fb01af01730137010800cc00660000) else (0x2000d6067032012008603f817809c0220104001c20c8048021809c02201057e04301fc0dc056028013805e02201000480220048003841ae0c8050024009d0006402bc1200860270088041c00860300138045c20c7057827c10d00010007f4d83800d406603001680ad7003881940c204f01800be000dc06603081780aa04c02400f805e02d011008001c00a0030013b5033819004f011001b4d83981c00ce043018009e02200370832016009104702333812004f011004000d0007083781b00c8048c001fe0de06382be000fe067032015e08602780b4046011e706382f415e086b801c40ca04f01780467403e01d80bc05a013ce612c07303381900bf02780ec06002f0114001fe0ce06402f810d0007f839c19c0bece05700b8044006ce60ce043813f8199cc19c04f002e732bf84001fc09c03f815809e0480168088023c0c19c066032016f8184440fe071032017809e03e0180047818338062022008f030bf05c00fe071032017809e03e018004777033809c02200362007d83dc1dc0cf05f02c005d0007f838419e0be0504b81e00cf05b0280076036017804c02000ee8269b07801c3a004b809e03e01d80dc06002f0074001fe0cf05f0246000f1077033c1940a98003fc19e0b78003fc19e0af048f4238185c02740ff07d83c017408003881900a004f01f00ec06401aff07d83dc1e0081030c001fe0d006782f811c087f007001800a204f008c001fe0cf05dd7e08003c41dc0cf0500040009550220087028013c06002d0100046000ff078833c15fda8e8017007802000e4071037014006002b013c4009e04901800800320110074d80fe07901f00dc0640268003e41e20cf057eb004801840a204f0116782dc1600afba016007f027013008003f01840bc05001100837702e80fe07b02b0150098048f003f81c80de04f8003c419e0af048c001c20cf05781838419e0be0578286000f106780c405c011,0x15e6155b14f7145013f913951359131d12fa12a1124a1172112610b3106a10210fd70f9a0f1c0ee00e960e4c0dbf0d750d380cfc0cca0c8b0bf10bb20b320af30a660a2709c1097708ec08ba0847080a07c0079007530678062f05d8058f055f04f90486044903af034b02f402b7026b023c01a2013c010000c30086004a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1407 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<2606 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank) i else 0x10000000000404100000000000001004080000000400040000000000500000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<2607 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<2607 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<2607 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<2607 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<2607 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<2607 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<2607 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<2607 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<2607 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<2607 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<2607 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<2607 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<2607 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<2607 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<2607 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<2607 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<2607 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<2607 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<2607 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<2607 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<2607 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 63, refAt (1344+i.val)<2607 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1407) : refAt i<2607 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<2607, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1407) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<2607, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1407
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa17000bc2304002f0a1f000bc29e4002f0ac1000bc005c013300c5004cc0e5401330403004cc282c013304d1004cc134c01330a19004cc1114013305b3004cc068c01330327004cc054401330365004cc00440133057b004cc27dc013300990139c1e5404e706d30139c014c0fc500c584a4803160af200c5836880316070a00c581c08031614f200c582748031606fa00c5803d80316123200c582d2803160db200c5836b80316027e00c580a08031612f600c580cf8031602ca00c5855e8031604f600c5850b80316118200c585778031607ae00c5817c8031605e600c5817b8031612f200c582a480316051600c581c380316002e00c5817880316082e00c5815a8031613ee00c58062809ce04e602db822280b6e081202db820780b6e06ca02db82d980b6e013202db800880b6e0a8602db80bf80b6e008e02db82bd81b4a04e709490139c15e404e706d10139c0e1404e703810139c2bbc04e703d70139c1b5c04e7007b0139c0be404e702f30139c1b6404e701410139c25ec04e702f70139c04fc04e709790139c152404e7028b0139c0e1c04e701650139c2af404e7027b0139c0bc404e704e90139c0df404e709190139c169404e7019f0139c285c04e708c10139c0ad404e709f70139c031404e704430139c105c04e700170139c2b0404e704b50139c064c04e708fb0139c102c04e706d30139c1f8c04e700530139c035c04e700f30139c1b2404e7033f0139c0e2c04e703610139c1bec04e709950139c168404e702e10139c0cb404e702dd0139c1ef404e7052d0139c280404e706990139c065c04e70273016dc0634117502b5836880ad60a9202b5814580ad6070e02b5820b80ad6002e02b5813d80ad6158202b5850f80ad6070a02b581c080ad606fe02b582be80ad611ba02b5802180ad6056a02db82a080b6e07c602db822280b6e089a02db820780b6e0fce02db849780b6e0b6602db824180b6e0fea02db81c180b6e0a0602db80a780b6e0ca202db81b480b6e02f202db820e80b6e0dce06a8815ac1b44056b0387015ac105c056b027b015ac287c056b0385015ac0f84056b0435015ac102c056b043d015ac1f9c056b06d3015ac1b54056b03fb015ac2094056b0383015ac140c056b014f015ac1944056b0369015ac05e4056b041f015ac1b9c0d51028b821d813aa00f70949003dc15e400f706d1003dc0e1400f70381003dc2bbc00f703d7003dc1b6400f706d7003dc227400f700e9003dc01ec051705850145c16fc051704490145c05840517055f0145c0e1c051703ff0145c0b6c051702fb0145c063c0517013d0145c0c04051703050145c12ec0517097b0145c1db4051707690145c062c0517019f0145c1b4c051705b30145c15dc051700410145c12040517027b0145c0b3c051702b50145c0a2c123502db84a480b6e0af202db836880b6e070a02db81c080b6e15de02db81eb80b6e01d202db803d80b6e0b0a02db80b080b6e070e02db81ff80b6e0abe02db80c080b6e089202db82df80b6e09d202db81be80b6e0db202db836b80b6e113a02db84bc80b6e0ae602db838680b6e032602db843080b6e04f602db818880b6e063602db846b80b6e143e02db80bf80b6e0c5a02db81ca80b6e081602db820b80b6e0c8a02db80cb80b6e12fa02db857980b6e085e02db815980b6e13ee02db806280b6e0fca02db81c580b6e06c202db837b80b6e0b4a02db81ad80b6e095a02db814780b6e051602db829680b6e0d2602db8057812aa056701a50159c11bc141d016182df8058612920161836b8058608d20161821d805860ac20161833f81c3201d304030568401ee15f6007b8579801ee1292007b82bc801ee0da2007b857a801ee070e007b82af801ee070a007b81c0801ee14f2007b8274801ee06fa007b8577801ee07ae007b836c801ee0dae007b844e801ee0566007b817d801ee031e007b809e801ee0602007b8182801ee12f6007b80cf801ee0aee007b813d801ee143e007b81ca801ee085e007b8167801ee0b4a007b8488801ee1236007b8309801ee0bee007b803d803a6051e00e9852b803a6158a00e98074805860f4a016182be827da01d302db0074c0b6401d303e70074c1b4401d303850074c0e0401d301810074c17ec01d306d30074c102c01d3085f0074c232401d308970074c111401d3040f0074c192401d305b30074c06ac01d301610074c005401d304830074c13fc01d300e901a740b3e129202cf836c80b3e0dae02cf816280b3e0dee02cf84ca80b3e06c202cf82dd80e2a056b0949015ac1b64056b06d7015ac2444056b091b015ac01ec056b028f015ac295c056b0693015ac2b14056b0059026c40ace15f602b3857980ace129202b382bc80ace0da202b381c280ace070202b3853c80ace15ea02b381c380ace07ce02b382af80ace09d202b381be80ace15de02b381eb80ace0db202b3844e80ace12f202b382b980ace10c202b3845080ace04f602b3825a80ace143e02b381ca80ace085e02b3820b80ace15fa02b380cb80ace059e02b3845f80ace13ee02b3804c80ace018a02b3857c80ace053a02b3816280ace053e02b3837b80ace0b8e02b381b080ace071602b3815a80ace056202b381598154e1402055382a98237e019e08df806c8237e01b608df80b48237e0fae08df83448237e02d608df80ca8237e0c8a08df84418237e0cc208df82058237e02fe08df80d58237e0d7606d2845fc1b5c117f0949045fc1c34117f0317045fc0c6c117f089d045fc15cc117f027b045fc15e4117f06d1045fc0e14117f0381045fc2bbc117f03d7045fc25e4117f0861045fc064c117f0a79045fc2bd4117f0387045fc0f9c117f055f045fc13a4117f06d9045fc0694117f057d045fc2384117f08bf046fc237c120b01810482c1914120b034d0482c115c120b046d0482c05ac120b08ad0482c0e0c120b090b0482c2bfc120b090504afc1fd412bf039904afc042412bf06d504afc0fd412bf06e304afc1b7c12bf06c904af42bfe122a0656857ec252415f9) (ReplayFast.packedGroup 3 0x61c803dc0b5c00f70995003dc252400f706d7003dc133c00f70895003dc2bc400f708d9003dc187400f7071d003dc085c00f70175003dc217c00f7042f003dc02a400f7024f003dc17f400f70433003dc02cc096d001784a48005e0af2001783688005e070a001781c08005e0dae001785778005e07ae0017803d8005e05e2001781798005e002e009980b680266089200998472823ea002f0949000bc15e4002f06d1000bc0e14002f0381000bc2bbc002f03d7000bc1b5c002f007b000bc0be4002f02f3000bc1b64002f0141000bc25ec002f02f7000bc04fc002f0979000bc1524002f028b000bc0e1c002f04e9000bc0df4002f0919000bc1694002f019f000bc0594002f0abd000bc09ec002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99816b80266132a009981698026605f600998487802660a1e009981b08026607160099815880266055e009980748026604a20099803d802660492009981f380266082e0099815380266054a009982678026611920099857b80266049e0099838e8026601ce00998217802660152009982fe80266102a009980598026602d60099835d8026602ea) (ReplayFast.packedGroup 1 0x2661292009980e0802660dae0099844e8026613d60099813d802660ae60099818080266060a0099836c80266027e))))
def a0 : List (Nat × Nat) := [(11,0x1000640138044020), (61,0x6f02bc13e09604301fc0b60580280138046011), (76,0x4001900a004f824009c023), (116,0x2000ff067032013e086), (176,0x1900af04f824410c04e), (345,0x2000f1077032018e091), (359,0x70306401a809c013), (1407,0x19c0bc050027413408c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b832d805ae14aa016b81f9805ae07ea016b8082805ae121a016b82f9805ae0dca016b81cc805ae001206a68041c005c010703810041c0e14010706d10041c132401070aef0041c14cc0107059d0041c2604010708a50041c02cc01070a7d0041c085c0107037d0041c0264010701430041c04dc010709790041c063c010703890041c14dc010703fd0041c26ec0107039d0041c21b40107016b0041c09ec010703670041c143c010704d70041c1724010703490041c02540107042f0041c20f4010705a50041c2a24010706110041c1f74010705f50041c13ec010708150041c2ad40107079d0041c1dcc010705070041c020c049308cb04d24085e0bde0217805580d9202d709f700b5c110c02d700c300b5c0df402d7009900b5c025c02d7086d00b5c0ff402d7053300b5c0e0402d7038500b5c1b4402d7016b010bc085c049302a90124c1ffc049307db0124c1844049305a50124c0b140493080b0124c26540493021f0124c062c049304670124c1784049305130124c1e34049300df0124c03f40d65021f837b8087e058a021f84fb8087e0a66021f81c08087e070a021f83688087e146e021f84f18087e12c2021f805f8087e01a6021f806d8087e0f56021f82768087e03c6021f80ca8087e08b2021f80828196a042f09f7010bc110c042f00c3010bc0264042f0097010bc0ff4042f0533010bc0e04042f0385010bc1b44042f087f010bc20f4042f06f7010bc1bec042f05a5010bc2654042f0611010bc0704042f0a37010bc062c042f0467010bc1034042f0513010bc141c042f04e1010bc2b0c042f05e1010bc17e4042f07d5010bc1f5c042f00df010bc0d6c042f0289010bc1acc042f00f9010bc03ec042f00fd04ac407060c2201c184fb80706088601c1806180706012e01c181fe80706036a01c180678070609220a2280dac17e4102d016b84fb805ae0186016b804b805ae0992016b8116805ae06ca016b80f2805ae0362016b8118805ae0a1e016b81a4805ae0b4a016b81ad805ae132a016b841e805ae0c22016b8002805ae00f2016b84b9805ae011a016b8067805ae0ee6016b83c6805ae010605a880a1c26040287059d00a1c166c028709f300a1c2a4c0287094b00a1c259c0287049b00a1c14740287061700a1c0c64028709bb00a1c24040287039d00a1c226c14b5013782ce804de114a0137809b8050e0286016b828e805ae1376016b81ce805ae10d6016b8436805ae10e2016b8483805ae0cae016b8441805ae08a2016b8443805ae0c36016b8385805ae1102016b82e7819820287098100a1c1674028708a500a1c11ac028709e100a1c22340287089300a1c10d40287088300a1c19bc0287030d00a1c215c0e69013782ce804de13e6013784ee804de12960137828e804de061a0137852d804de1376039c8059c2bbc016705330059c16740167037d0059c0264016703810059c0e14016706d10059c1324016703890059c2294016700170059c050c016700a90059c063c016701370059c15340167097b0059c24dc0167051d0059c26ec0167039d0059c21b4016708cb0059c141c016704e10059c0314016700b300b5c0e5402d709a700b5c266c02d704b300b5c128c02d70a1f00b5c23bc02d705a500b5c029c02d709b300b5c09ec02d7061100b5c143c02d707dd041e402ce15de00b38299802ce002e00b381be802ce013200b38054802ce026e00b384bd802ce018a00b38452802ce0b3a00b3849b802ce0a3a00b384dd802ce073a00b38436802ce119600b38283802ce09c200b381fe802ce033e00b380a1802ce0a9a00b38182802ce05fa00b380c7802ce070200b381c2802ce0da200b38264802ce071200b38059805ae012a016b8217805ae0156016b80b5806d604f601b58287806d609ae01b582e4806d6069201b5841e806d60b4a01b58544806d60f3a01b58308817d202d700ab00b5c10bc02d7009500b5c10cc02d703fd00b5c25ec02d7038100b5c0e1402d706d100b5c132402d7037d00b5c287c02d709f700b5c030c02d70ac300b5c05ac036b061100dac1694036b02c300dac0b14036b06f700dac27a4036b099500dac20f4036b04ed00dac1684036b019500dac1e34036b088100dac03f4036b08af0300405ae0bf2016b81fe805ae0702016b81c2805ae0da2016b81be805ae0fae016b83ee805ae02ce016b841e805ae0dee016b82d2805ae0fe6016b840b805ae0732016b851b805ae07c205888062c1194118d00b38577802ce09c200b381c4802ce0a6e00b38264802ce002e00b381b3802ce06ca00b380f2802ce036200b38118802ce0a1e00b381a4802ce0bde00b382d2802ce132a00b3841e802ce01ce00b38308802ce06b600b382e1802ce000a00b38048802ce0d1600b38077802ce139600b38549829fa015309810054c1674015309790054c13d4015303210054c2b64015309010054c2234015308b70054c226c0153051d0054c01ec015309bb01ce40266036a059e803dc21ac0cad0017844e8005e15de001782678005e0dae0017836c8005e12920017800b801ee05a6007b816b801ee13d6007b810f801ee132a007b813d801ee0a1e007b82b9801ee06c2007b817d801ee05fa007b8180801ee060a007b809f801ee0716007b8487801ee01d2007b8158801ee055e007b8128801ee00f6009982df8026608920099856f802660eda009983b4802660c3a009981a5802660e3a0099812780266042e009980ba802660316009982178026601520099825b8026601660686803dc252400f706d9003dc1b5c00f7089d003dc27ac00f7027b003dc15cc00f7013f003dc03a400f70251003dc143c00f70361003dc0e2c00f702af003dc0ac400f7013d003dc25ec00f702d7003dc265400f702d3003dc0bec00f7090f003dc0c1400f70301003dc16c400f70579003dc1b4400f70385003dc133c00f701c1003dc01ec01330249004cc0f9c013300990062c1114018b04470062c1024018b040f0062c22f4018b071d0062c1304018b042f0062c02a41025) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8a50041c005c010700b30041c29f4010701370041c25e40107018f0041c050c010700830092c0e54024b09a70092c08dc024b04b30092c128c024b0a1f0092c23bc024b05a50092c266c024b09b30092c09ec024b06110092c029c024b050f0092c1f7410790083800b8020e15de008381be8020e0132008382998020e01660083809b8020e0b3a008384c08020e114a0083853e8020e0702008381c28020e0da2008382648020e01060125828e804960a52012582358049613c20125849b80496111a0125844980496151e012583e280496086a012584bd80496120201258441804960a2601258337804960932012580bd80496024a016b8315805ae10fa016b8448805ae02f2016b82b5805ae0a3e) (ReplayFast.packedGroup 2 0x92c1844024b03890092c14dc024b04c90092c085c024b00b30092c0d9c024b00950092c10bc024b06df00da402ce13ee00b380e0802ce012e00b38061802ce088605d88041c2bbc010705330041c26040107059d0041c0df4010700990041c0e04010703850041c1b44010704c90041c0e240107))))
def a1 : List (Nat × Nat) := [(11,0x80032009c020), (61,0x36c1900bc050027413408c), (65,0x2e896982000fe067832014009e048021805c020), (76,0x57e04f024003c010), (84,0x5d12d304001fc0d6067832018e0af050021809e011), (89,0xe066732aa03f81e009003f817809e03001680a4040011), (98,0x2000f1075833c1900af), (146,0x33995501fc0f007002400fe04f01f00f007003001680a4040011), (155,0xba25a608003f81b60cf064031815e0a0043013c05c011), (161,0x5d12d304001fc0f1067832015e0a0043013c05c011), (218,0x55408802400a002d014808002200e), (224,0x1c0caa80f004801fc0e404f01680a4040011), (267,0x6c507001fc0be04f), (271,0xe065d1078033c17c0a004f027413208c03f81840bc04f02480c005c02d0100078026008)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24f80368093e0d16024f82458093e036a024f83f98093e02ce024f81428093e073a024f828f8093e0732024f84a98093e089e024f823c8093e12aa024f80828148a036703e700d9c27cc0367096700d9c14740367051f00d9c01040367003300d9c0fd40367069300d9c014c0367006d00d9c06d40367075702d24022e012a008b80488022e06ca008b8287820f2003b0985000ec060c003b055f000ec0f9c003b0017000ec0064003b037d000ec2bbc003b0599000ec25ac003b0a5f000ec0e74003b0399000ec09cc003b05a5000ec0d6c003b003b000ec0074011700010045c0694011702510045c1f2c011700530045c1e040117008b01ab406960b3201a580cc80696130a01a580d2806ce13f601b384c6806ce157201b3819b806ce086e0970805dc005c01770aef005dc14340177037d005dc0264017703d7005dc020c01770019005dc0e0401770385005dc1b44017704c9005dc02ec0367092b00d9c06cc049f024f0144c0e54051304a30144c12cc05130a1f0144c09ec0513050f0144c20f4051307eb0144c1f1c051304bf01a44093e07ae024f81c08093e070a024f83688093e04a2024f80c18093e0abe024f81f38093e0032024f82648093e0712024f82868093e06fa024f843f8093e113a024f810b8093e082e024f812780a260b4a028981ad80a26044a0289802980a26011a0289805680a26019e0289807780a2610a20289842380a260ffa0289838a80a26051e028983b980a2605ce028984d480a26156a0289822180a260922028984b780a2609c6028983ee80f4a049f06f70127c0794049f01e90127c1f7410790225826480896042e02258128808960306022582af8089607ce0225800c808960d16022581ee808960ff2022580028089605120225804780896015e0225806b80896107a022582878089604f6022584ac80d920367001700d9c0e040367038500d9c1b4403670aef00d9c0df40367009900d9c02ec0367025100d9c020c0367092b00d9c060c0367055f00d9c0f9c0367001900d9c261c0367059900d9c25ac03670a5f00d9c0e740367039900d9c18bc036701b30112c1474044b02730112c1694044b035b0112c1f2c044b024f0112c0004044b00250112c00fc044b00530112c033c044b03950112c08f4044b04a30112c287c044b027b0112c143c044b083d0112c01e4044b028b0112c0f8c044b04450112c111c044b08bd0112c25ec044b02af0112c0894056b074b015ac0484056b0523015ac006c056b0249015ac1094056b06c3015ac0a34056b02b7015ac0d5c056b046104e340abe07ee02af801a80abe017e06be8145c1664051709870145c0cdc05170a4d0145c06440517099f0145c02f40f09027381cc809ce002e0273837b809ce0b8e0273841e809ce066e0273854b809ce0016027380c8809ce004a05908127c060c049f055f0127c093c06b50251804880946012e0251841e8094613ee0251813d8143a049f04170127c0f9c049f03810127c0e14049f07cb0127c25a4049f00250127c014c049f051f0127c211c049f047b0127c05ec049f003b0127c0a34049f05130127c11dc049f06510127c0484049f05230124c109409e501b3800b806ce125601b380c1806ce0abe01b38577806ce013201b381f3806ce071201b380c0806ce137601b3800a806ce090601b382e3806ce0b4a01b381ad806ce000201b382ac806ce009a01b38029806ce019e01b38077806ce0fa201b38283806ce02d601b381ca806ce094601b384b6806ce11de01b383ec806ce0ebe01b384d2806ce047e01b38457806ce10ea075a80b5c26dc02d702eb00b5c0ba402d70799011c402ee010600bb80c1802ee0abe00bb8577802ee06fa00bb804c802ee07ce00bb800b802ee003200bb81c0802ee070a00bb8368802ee130600bb82cd802ee13e600bb84b3802ee0a3a00bb828f802ee0176016b84b5805ae14be016b81ce805ae0732016b84f7805ae002a016b8241805ae0012016b81fb805ae0f1e016b831c805ae0aba016b82d2805ae033a016b801f805ae06b6016b801a81afa01770183005dc157c01770099005dc0f9c01770019005dc132401770389005dc05ac01770395005dc269c017704b3005dc287c017708ef005dc169401770095005dc09ec017709bd005dc0d6c01770817005dc143c01770969005dc00d401770003005dc00fc01770053005dc20f40177045d005dc190c017706bf005dc0114017700bb04d4405ae0306016b82af805ae0132016b81f3805ae0032016b81c4805ae019a016b820b805ae02d601b3804a806ce12d201b381ad806ce0b4a01b38162806ce0dee01b380f3806ce09ae01b384ca806ce107a01b3813d806ce001a01b38272806ce12ee01b3801b806ce00a601b38363816a202d7041700b5c033402d7018300b5c157c02d7001900b5c0d9402d701e500b5c143c02d705a500b5c20f402d7035b00b5c024412d1008385778020e06fa0083804c8020e0702008381c28020e0da2008384528020e002e008382998020e0b3a008384c08020e0106016b84c2805ae1542016b8556805ae1536016b8202805ae15ba016b839a805ae0c7e016b831e805ae0a0e016b82b3805ae0a26016b851b805ae13a6016b853e805ae031a016b80d3805ae1472016b828e805ae07f6016b8092805ae154e016b801c808ba024b03f50092c1b7c024b06ed0092c17e4024b032b0092c1694024b0611040b400e607ea003981b2800e603ca003980d8800e60a1e003982d2800e606b60039841e800e60c2200398001800e60eee0039801c80496017e0125801f81afa01070aef0041c14cc010709810041c16740107037d0041c0264010703810041c0e14010706d10041c1324010700170041c020c024b04390092c111c024b05c70092c28b4024b0a370092c274c024b0a830092c2744024b0a4f0092c2a3c024b05a50092c1474024b05070092c159c024b05130092c1844024b03fb0092c0fd4024b012500b5c06cc02d704b300b5c25b402d7081700b5c258c0dbd) (ReplayFast.packedGroup 3 0xd70157c1e840d15028b80c180a2e06ae028b828080a2e007a05a88144c060c05130ad50144c01cc0a8d024f81c08093e070a024f83688093e0116024f82898093e0306024f82af8093e07ce024f800c8093e0712024f81ad8093e0076024f812780a260a3a0289844980a260512028b802980a2e00da028b806b80a2e0d16028b83bb80a2e000a028b814280a2e0a3e028b841e80a2e12a6028b823d80a2e0a1e028b837d80a2e0a46028b813d80a2e06ca028b84ca80a2e0242028b822a80a2e13ee028b822080a2e0b6a028b833880a2e034206968144c0d5c05130ab30144c031c1569024f81c08093e070a024f82898093e0306024f82af8093e06b6024f801d8093e07ce024f81ed8093e00a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37d000ec0e14003b06d1000ec0e24003b0099000ec020c003b0019000ec0f9c003b00bb000ec2a84003b0aad000ec141c003b0567000ec144c003b04e1000ec00740367008b00d9c06cc049f024f0157c1694055f02c50157c1bdc055f01e50157c07a4055f04d70157c2654055f083d0157c1104055f00c70157c09ec055f028b0157c014c055f) (ReplayFast.packedGroup 0 0xec005c003b0aef000ec0f5c003b050d000ec0e04003b))))
def a2 : List (Nat × Nat) := [(14,0x80033c19009e0480218044020), (28,0x33995f81c00c804f02180e2060028013c06e030014808003c011), (69,0xce60e0064014409e011), (146,0xafc09004001d80a004f01f00f006e03001680a4040011), (181,0xbf04001fc0f004f01fc09e02f016807803a011), (210,0x4001fe0f1070833c09e01e), (274,0x67308803c01c00cf06401fc09e02f0100044014007), (292,0x46006a01d00c8058022007), (296,0xce60f0064014409e011), (313,0x6732d304001c20de0680320130030010004c02200e), (324,0x2fc81b807c03b01780b402600e), (325,0x74238197e425c0ba03881b80c803e01b80c005e00e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4470033c113400cf05b90033c293c00cf0a8f0033c152c00cf063b0033c24bc00cf05110033c159c00cf06ff0033c144c00cf017b0033c226c00cf07cb0033c197c00cf061d0033c019c04cb05230132c05c412a5025f85778097e0876025f851d8097e1312025f846c8097e1302025f81c28097e0b5a025f82908097e141a025f85088097e0696025f83e48097e05ce025f84dd8097e0dfe025f82898097e02e2025f81ef8097e08ae025f83058097e125e025f84ad8097e0842025f832f8097e0f96025f80048097e0a46025f80128097e0036069a8001c005c000701b30001c0e24000705370001c2bbc000700830001c022c000704c90001c148400070003012fc117c04bf0185012fc11c404bf03fd012fc0f9404bf035d012fc128c04bf09f7012fc2ad404bf0217012fc09ec04bf0367012fc276c04bf050f012fc20f404bf02ab012fc0d6c04bf0079012fc093c04bf069d012fc17c404bf025d012fc10e404bf0445012fc113404bf040f012fc28ec04bf08bd012fc24bc04bf05d1012fc269404bf00b503d8409761422025d849a80972049f00fb0127c17d4049f07ad01a44000e002e000385778000e0106000380d98000e0116000382d68000e1312000381278000e04be000382fc8000e0d16000383478000e06b6000380b38000e000a000381438000e0006026581428099602d20265800080996107a026581c18099607320265828780996089a0265823c8099605ce026581b280996141a0265850880996126a026580c580996086a0265821b8099612c602658288809960a2602658131809960b660265852e8099609020265846a8099612f6026583a58099602420265828a8099612a60265821181bb204c7044d0131c21bc04c7053d0131c01ec04c7010b04bc4097e002e025f85778097e0106025f80d98097e0116025f82648097e0a42025f80468097e015a025f80678097e056a025f81ae8097e04d6025f821c8097e088a025f82238097e089a025f82078097e1476025f84f08097e117a025f84978097e05d2025f812f8098e12c6026382588098e0142026381348098e151a026380538266a0143008b0050c12c4014304c90050c085c014308410050c12a4014307590050c028404c7052d041e4097e0712025f829b8097e0116025f82648097e06ca025f812f8098e04ca0263813180c3606ce030d813080c360a1e030d82f780c36132a030d82d180c360886030d83d980c360d32030d841e80c3605c604c28174c148405d3092f0174c0d1c05d309510174c258c05d305d10174c2a3405d3027b0174c030c13ed026b8056809ae0116026b8264809ae141a026b8508809ae0a22026b82b3809ae0a26026b813580ba605d2030d821d80c3605fa030d84b180c360602030d81ca80c3604d2030d825180c36143e030d813d80c360a1e030d841e80c360fd6030d83d68266a060309630180c03bc060300cf0180c085c060303530180c20a4060309950180c29d404f502fd81c480bf60a6e02fd826480bf606ca02fd812f80bf604ca02fd81b380bf604c202fd82f782b0a05d300ef0174c0e2405d305370174c132405d305210174c28ec05d309e10174c284c05d302e70174c120405d309790174c24bc05d3018f0174c108405d306df0174c258c05d30a7f0132409ae1126026b8077809ae019e026b8056809ae0992026b81a3809ae12a2026b84b1809ae0efa026b80ca809ae05b6026b8240809ae0ef2026b836f809ae07ea026b8210809ae0846026b81c1809ae0732026b823d809ae05ce026b821a809ae0876026b828a809ae0242026b8338809ae1122026b8528809aa05cf05ad0173c262405cf0a130173c0d2c05cf010b04bc40b6e147602db82d980b6e086a02db84378195a056b00ad015ac0134056b0017015ac2bbc056b0083015ac06cc056b008b015ac1324056b0521015ac0604056b02b5016dc0b6c05cf04390173c113405cf040f0173c28ec05cf092f0173c120c05cf00150173c0d3c05cf02e10173c12cc05cf09630173c12c405cf0a8d0173c029c133502e1810b829ba05b70aef016dc005c05b70083016dc060405b702b5016dc03bc05b700cf016dc02b405b70389016dc14dc05b7008b016dc132405b70989016dc283405b70a11016dc297405b702af016dc144405b70513016dc27d405b708d9016dc292405b70877016dc23d405b7075f016dc09ac05b705eb052140ad6019e02b5805680ad6002e02b5804580ad6099202b581c480ad615de02b581a380ad612a202b584b180ad6065e02b580ca80ad6055e02b5822680ad6081e02b5854680ad613b602b5806182ad2055f0a5d0157c27d4055f086f0157c21b4055f0435032b4093e0b5a024f84c48093e15de024f81c38093e1302024f821d8093e11b2024f84c58093e1476024f84f08093e0c0e024f81c18093e13e2024f852e8093e06ba024f83f88093e149e024f85478093e0b56024f81f18093e088a024f82dc8093e0906024f800a8093e009a024f837f8093e02fe024f83548093e0cbe024f801880d7a036705ad00d9c26240367052100d9c2bbc036706d100d9c0e140367038700d9c26040367043b00d9c23640367098b00d9c28ec036709e100d9c181c0367038300d9c27c403670a5d00d9c0fcc03670a4f00d9c2a3c036705ab00d9c152c036703e300d9c11140367044d00d9c16e4036706d300d9c1bfc036706d500d9c226c0367017b00d9c187c0367092f00d9c197c0367046300d9c1874036709c500d9c00240367035f00d9c05c40367018d00d9c1a2c0367006704ab402ee0b5a00bb8452802ee130600bb82cd802ee148e00bb8510802ee13e600bb8540802ee12ce00bb851d802ee129600bb82af802ee0a4a00bb84e0802ee088e00bb8502802ee0c7200bb818b8185a010705ad0041c2624010701990041c1664010704090041c1ccc010709450041c25ac01070a850041c286c010703370041c21f40107087b0041c0bfc010705250041c263c0107070f0041c2974010704350041c226c0cdd) (ReplayFast.packedGroup 3 0x1b38405806ce04f601b38362806ce109e01b38420806ce05ce01b3825a806ce02d201b3815b806ce032a01b3821a806ce086e01b38500806ce055e01b3816d806ce117a01b3807e806ce01b201b38240806ce0b4601b3834e806ce05ca07668001c2bbc000700170001c020c0007037d0001c06cc000703890001c000c04bf05a5012fc1bdc04bf04d7012fc269c04bf083d012fc09ec04bf0365012fc1f6c13ed0003800b8000e15de000380418000e0366000380458000e0006025f82928097e0876025f84e98097e13c6025f83038097e00ce025f81fe8097e07e6095a8033c2bbc00cf043b0033c28ec00cf09810033c0e1400cf05ad0033c262400cf05210033c097c00cf03e30033c111400cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b382e3806ce142201b38577806ce141a01b38162806ce132a01b3837b806ce058201b38161806ce010e01b3819c806ce066a01b3819d806ce010601b3849a806ce070e01b380fe806ce03f601b380ff806ce040201b380fc806ce03ee01b38368806ce0ace01b384b1806ce071201b38264806ce107a01b3826b806ce060201b384f4806ce0ffe) (ReplayFast.packedGroup 0 0x6ce06fa01b3800b806ce000601b38308806ce0b4a))))
def a3 : List (Nat × Nat) := [(1,0xba05a608003f81e00cf064027c10c02e011008002200e), (51,0x5f92e815502000fe06782bc14809f043014009e030011008002200e), (65,0x4001fc0e1067832013e08602780b803c011), (80,0x33985801c00c804001fc0c204f0100074032011), (93,0xba010007f03c419e0c804f824010c04f017008803c011), (217,0x17e0ba05a608003f81e00cf064027c10c0300170088040011), (295,0x6ee36285fc1c008003701840bc050027812404000e), (302,0x17e01e00cf050027c0e004f01b00b8044004), (305,0x2e803781900bc04f827413208e046021804401e), (343,0x5f808003f81b80cf06402b014009f043013c03c011), (365,0xba00dc067828013e08c043008803c01c), (368,0x36284001c007f03701900a004f016807402200e), (371,0x5d006782f814009f04c821804401e), (382,0x33984441fc0f007002b80c004f01f00c005c011), (384,0x6c508883f81e00e003f81b80c204f01f00ec06e030)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26b82d2809ae053a026b8160809aa04b30177012cc148404b3092f012cc224c04b30017012cc2bbc04b301b3012cc24ac04b30183012cc157c04b303e7012cc006404b305ad012cc229404b30025012cc014c04b30259015fc1a44057f030d015fc05fc057f035b015fc220c057f05a5015fc05d4057f02c1013540ad60a4202b5849780ad6112602b581f380ad60b5a02b5845280ad60b6602b5816d80ad610de02b5832c80ad610fa02b5844180ad60ae202b5833880ad602fe02b5809080ad60d2202b581c180ad600a606848157c16b4055f09890157c2294055f0a5d0157c0abc056b086f015ac21b4056b053d015ac098c056b0855015ac220c056b0593015ac0c14056b062d015ac0c9c0e69025b821c8096e086e025b821a8096e1312025b83998096e128a025b84b58096e03ee025b843e8096e10f6025b852e8096e05fe025b83378096e1136070e800fc005c003f0aef000fc0074003f01b3000fc24ac003f03e7000fc0064003f05ad000fc2624003f08a5000fc1484003f0a3b000fc27d4003f02b5000fc0f8c003f0445000fc111c003f05c7000fc1134003f0409000fc16e4003f05a5000fc24bc003f062f000fc09bc003f07cb000fc0134003f00ad000fc0afc003f0385000fc1b44003f04c9000fc0cac003f001f012dc224c04b70259012dc217c04b7088f0441409660da2025980298096604de025984958096607ce0259800c8096604ca0259828880966031e0259820c8096612f2025983488096602fe08c4800fc0e14003f06d1000fc1324003f0019000fc0f9c003f026f000fc1484003f092f000fc1f2c003f00ad000fc014c003f0025000fc060c003f055f000fc0d6c003f092b000fc21fc003f001f012cc217c04b3061d012cc05c404b30249012cc148c04b302e9012cc128c04b30259012dc096c065b09630196c2a34065b076b0196c029c133502e981f380ba6003202e9827380ba610a202e9801d80ba602fe02e9828980ba60262064a800fc1b44003f0389000fc0064003f03e7000fc09bc003f0521000fc24bc003f07cb000fc033c003f0053000fc0004003f092b000fc060c003f055f000fc0994003f0511000fc12b4003f001f0174c106405d307810174c25a405d306910174c1ff405d3017b0174c146c05d300490174c194c05d309a90174c067405d307210174c23bc05d3077f01ca40afe002e02bf800c80afe07ce02bf857780afe036602bf813780afe147602bf829080afe125e02bf83e580afe015a02bf802680afe030602bf82af80afe06b602bf84fa80afe125602bf82d680afe131202bf845280afe05d202bf826480afe065602bf81ae80afe112602bf815f80cb604ca032d842f80cb6111e0882815fc033c057f0053015fc0004057f092b015fc0f9c057f0019015fc063c057f02bf0196c12b4065b001f0196c25e4065b07810196c2314065b017b0196c00d4065b017f0196c140c065b08510196c1a44065b019d0196c0e54065b046104e340cae04de032b829080cae125e032b800a80cae0906032b81a780cae05c2032b825980cae12c6032b825880cae151a032b80538266a05d300190174c0f9c05d307cb0174c014c05d3004d0174c009405d301830174c157c05d3035b0174c1b4405d302e90195c0d74065708930195c22f40657097b0195c0c34065704190195c1b4c0657085f0195c223c1105030d81f380c3612d2030d81ab80c360706030d814680c360e96030d812480c360242035e8174c1b4405d301830174c157c05d3035b0174c0f9c05d300190174c005405d304830174c1f4405d308070174c1b4c05d306d50174c217c05d3061d0174c05c405d302490174c0d7c05d301310174c192c05d3065f0174c05fc05d30179035440ad615de02b5800e80ad613ea02b5851d80ad6002e02b580d980ad6125602b580c180ad60abe02b581f380ad6003202b582d680ad6131202b5829080ad6141a02b5850880ad6142602b584f280ad6069602b5817380ad612f202b580ba80ad6125e02b580c780ad605fe02b580fb80ad604de02b5813580ad6138202b581c280ad60da202b5828880ad60a2602b5813280ad603f202b5854b80ad60b4a02b5837b820f204df00950551409ae0a42026b8497809ae07ce026b800b809ae0032026b8100809ae04ca026b854b809ae0f96026b841e809ae0dee05a48132c132404cb05210132c24bc04cb00ad0132c033c04cb025f0132c258c04cb00a10132c128c04cb0a8d0132c2b5c04cb00a704cd4097e01de025f80678097e0712025f829b8097e0992025f84958097e07ce025f82598097e06ce025f810b8097e082e025f853f8097e13ee025f813782afa040300170100c24ac040303e70100c0064040306d30100c1b54040304190100c1204040304210100c07e4040305a50100c0a7c04030201012fc258c04bf06df012fc1b8c04bf06ef012fc1ba404bf0a97012fc13bc04bf06b1012fc2acc04bf038b012fc065404bf00a3012fc06ac04bf08ef012fc23440725020181b28080604060201826b80806040e020182218080607160201836f82a5a03f303e700fcc060c03f307cb00fcc014c101901f782cc80cda036708a500d9c260c0367059b00d9c291c03670a2100d9c259c036701b300fbc111c03ef0a0500fbc18e403ef0317030b406ce0b5a01b38509806ce09760978805dc27cc0177059b005dc260c0177035d005dc2974017709ef005dc281401770639005dc0c5c0c2d000381be8000e003a0003800b8000e15de0003805d8000e000601b38308806ce0b4a01b380d9807de07fa01f781f9807de07ca01f780ff807de0876095a80d9c0df40367001700d9c000c0367061100d9c1694036705c700d9c1bdc0367029b00d9c021c0367033900d9c2bbc0367008300d9c1484036701b300fbc0e1403ef052500fbc1b4403ef043b00fbc0e2403ef083d00fbc28ec03ef09d300fbc278c03ef02e700fbc135c03ef09a700fbc26ec03ef051b00fbc24bc03ef036500fbc10bc03ef01f500fbc027c105d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3dd0097c16cc025f01730097c2354025f097b0097c224c025f043d0097c102c025f04390097c10dc025f018b0097c0f84025f01830097c157c025f05ad0097c2624025f08a50097c21fc025f035b0097c1fc4025f08090097c23b4025f02870097c0a14025f03830097c01b4025f074b0097c0484025f06090097c1954025f064f0097c047c025f010b0097c1854025f08830097c06a4025f014d0097c04bc035b065300d6c0c7c035b066500d6c1bf4035b01ad015ac09ac056b083d015ac0894056b050f015ac292c04f5026b8368809ae12ae035e802ec224c00bb092b002ec060c00bb055f002ec0f9c00bb0019002ec014c00bb005d0135c033c04d706910135c0d5c04d7017f0135c19bc04d704990135c231404d701a10135c05e404d709790135c063c04d7026b015ac00ec056b0033015ac0d6c056b0383015ac1694056b0121015ac0b0c056b0299015ac0a7c056b06f7015ac0ad4057f04c9015fc20f4057f02a904ea40ad60da202b5836980ad606be02b5824080ad6084606aa8135c033c04d7092b0135c1b5404d705170135c0e2404d7025f0135c012404d709630135c26a404d707b3055a40966003e0259857780966002e0259800e8096603060259821a8096608720259820580966087a025981578096611aa025984bd8096604b60259821b809660316025981f0809660366025984958096607ce0259800c809660a4202598497809660c5e0259815a8096602ee0259812c809ae0f96) (ReplayFast.packedGroup 0 0x97c005c025f00190097c0f9c025f068b0097c059c025f))))
def a4 : List (Nat × Nat) := [(1,0x2e816982000fe06783201200860170088040011), (15,0x5d02bf04001fc0cf06402f81200860178088040011), (46,0xbf057e08883f81e00e006783201780ba05b02c015a09f04301980a004f01f00bc03a011), (93,0x2fc04001fc0f1067832018e0a804e013c03a011), (151,0x5f82e81550220100078038019e0c805f82b413e09c04c824010c06e02800bc040011), (217,0x5d008003c419e0c804f821804401e), (251,0x2000e106f036019e0a0), (252,0xaa806e02800ec06e02f00e806402200e), (256,0x6722bf04001fc0f007003201740b6056814005e02000e8068032011), (300,0x17e0ba057e08003f819e0c804c024010c0500178088040011), (301,0x17e02000fe070833c1900bf04f821809e011), (303,0x19cc2220fe078038017406002b013c05e011), (306,0xce65d008883f81e00e006402e813809802b014009e02f011008003a011), (309,0x33904d81740b605a00f804c016), (311,0xf0070014409e011), (343,0xbf05d008003f819e0c805e02e816c0ae056028013e086027808803c011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaef00d4c27d4035304c900d4c0e240353051100d4c159c035303fb00d4c01740353008300d4c0cd40353061100d4c1694035302c300d4c0b14035302c100d4c1bdc035305c700d4c135c035309a700d4c26dc0353083d00d4c28f40353036500d4c077c035301e100d4c07740353096300d4c27a40eb1008382fc8020e0d160083840b8020e001a008382d28020e0dee083c802ec0e2400bb0537002ec132400bb00cf002ec1b7c00bb0963002ec0d9400bb0367002ec12cc00bb050f002ec172412c1001f85088007e088e0a8e8001c0074000709890001c21fc000700170001c0df400070003000fc0e04003f0385000fc1b44003f0389000fc007c00bb0183002ec006400bb03e7002ec157c00bb01a9002ec062c00bb0435002ec10dc00bb0a47002ec102c00bb043d002ec24ac00bb0251002ec144400bb0513002ec0174010708930041c05340107068b0041c020c0367000500d9c0d6c036705a500d9c1bdc036704d700d9c269c0367083d00d9c09ec0367036500d9c1f6c13ed008381f38020e002e0083800c8020e06fa008382cc8020e12d60083852f8020e073a008381cc8020e04e6008382d2807e200bb0017002ec0e0400bb0385002ec1b4400bb01a9002ec291c00bb0251002ec007c00bb037d002ec16b400bb0989002ec147400bb005d0041c25ac010501a9800f806a6030601a982af806a607ce01a9800b806a6003201a981c0806a6070a01a98368806a6071201a981be806a60b5a01a984c4806a6114a01a9843f806a615de01a984fa806a6073a01a9802a806a604a201a98041806a60a3a01a98449806a6025e01a980d6806a6035201b38345806ce000a01b381ad806ce0b4a01b3837b806ce09ae01b384d3806ce107a01b3813d806ce06ca01b383ed827da035b085f00d6c223c110501a98067806a600a601a98449806a6125601a981f3806a6003201a98368806a6071201a98288806a6083201a98240806a60d2201a980bf806a6009201a98462806a612f201a980c7806a604be01a984b1806a60dbe01a980b9806a6088a01a98223806a6117a01a98337806a6134a01a980d0806a60f660ab480b9c16b402e7098900b9c284402e7034b00b9c144c02e7010b00b9c10840731012f82d6804be1312012f8204804be0e66012f84c7807da0107092b0041c0e74010701830041c157c010703e70041c0064010706d10041c13240107037d0041c0054010709bb0041c120c010708030041c122c010707c30041c1134010704090041c14440107004d0041c014c010700ad0041c1694010703990041c217c0107034f0041c201c0107061d0041c0b84010705130041c0e54010704a30041c12cc010701110041c287c0107076b0041c09ec072100558452801561306005582cd801561442005584f98015612ce0055828e801561376005584f780156140a0055831c80156062e0616800fc0e04003f0385000fc1b44003f037d000fc16b4003f0989000fc005c003f0aef000fc020c003f0525000fc022c003f0981000fc10ec003f08d9000fc28dc003f09e1000fc278c003f039d000fc28e4003f051d000fc181c003f0015000fc26ec003f09ef000fc0f8c003f0445000fc171c003f044d000fc16e4003f0a4f000fc2a3c003f054b000fc1694003f0399000fc1bfc003f017b000fc1f4c003f0009000fc197c003f003f04254000e06fa0003800e8000e002e000385778000e0006001f80d98007e003e0055802a804be04a2012f8137804be0da2012f81c28096a00ab001d002ac0df400ab0003002ac007c00ab043d002ac102c00ab0437002ac10d400ab018b002ac005c00ab0aef002ac06cc00ab092b002ac060c00ab055f002ac0f9c00ab0019002ac262400ab087f002ac148400ab00550097c0e14025f06d10097c1444025f05130097c0e24025f04c90097c04bc02e7005d00b9c224c02e7014d00b9c1a2c02e7000500b9c0d6c02e705a500b9c1bdc02e704d700b9c269c02e7083d00b9c09ec02e7036500b9c085c02e707dd04fb405361256014d81f3805360032014d802980536019e014d8348805361566014d80bf8053611de014d855a805360cde014d81ca8053603420744802ec0e1400bb06d1002ec132400bb0389002ec102c00bb0511002ec062c00bb092b002ec060c00bb055f002ec0f9c00bb0019002ec21fc00bb005d00a6c1a2c029b000500a6c0d6c029b05a500a6c1bdc029b028900a6c269c029b01f300a6c20f4029b01f500a6c085c0fb90005800280536044a014d841e80536072a014d828780536143e027a8097c0f9c025f00170097c0064025f037d0097c1664025f096b0097c297c025f02730097c16cc025f092f0097c169403f1005d8368801760712005d829b80176087a005d8289801760816005d8288801760316005d84958017607ce005d800c8017600a6005d80678017601de005d83488017606ae005d83aa801761566005d802480176007a005d83908017611de005d856b80176072a005d82ad801761486005d84ca816a200ab001d002ac007c00ab043d002ac102c00ab0439002ac10dc00ab0435002ac062c00ab03e1002ac005c00ab0aef002ac06cc00ab092b002ac0f9c00ab0019002ac060c00ab05ad002ac262400ab08a5002ac096c00ab02af002ac224c00ab08d5002ac25ec00ab019b002ac096400ab0263002ac16cc00ab005d002ac1a2c00ab0167002ac04bc00ab05a5002ac1bdc00ab005500a6c0e24029b04c900a6c20f4029b04d700a6c269c029b021700a6c09ec029b036500a6c1ffc13ed0055814f80156058a0055814e8015603360055800b801561256005581f380156003200558369801560daa0055824080156029a0055802a805ce00e60173806b805ce09de017383b3805ce0d62017380ca805ce02fe01738024805ce035601738337805ce135201738468805ce0342017384d0805ce132e017382ba81eca029b069100a6c0d5c029b017f00a6c05ec029b003300a6c19bc029b050300a6c215c029b031700a6c0c4c0e69) (ReplayFast.packedGroup 3 0x4470065c2814019706390065c0c5c0c2d00c980c1803260abe00c9820c8032607f600c98020803260a8e00c981ed8032615aa00c9826d8032609b200c980648032e019601dd801a80f420353001d00d4c04bc03530aef00d4c27d40353000300d4c13a40353038100d4c0e14035306d100d4c16b40353052100d4c005c0353052500d4c28dc035309d300d4c252c03530a3900d4c14740353001f00d4c144c035303f500d4c06cc0353051100d4c159c035301a900eec0fec03bb039f00eec017403bb09bb00eec005403bb044d00eec1b1403bb000901cd406ce132201b382238293a035304e900d4c0e040353038500d4c144c035303f500d4c28e40353001700d4c1b440353012f00d4c022c0353))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3e7002ac005c00ab0019002ac000c00ab04e9002ac0e0400ab0385002ac1b4400ab001d002ac04bc00ab008b002ac2bbc00ab09f5002ac229400ab087f002ac148400ab0983002ac166c00ab0a21002ac27cc00ab0967002ac01540193051d0064c147c0193039f0064c020c0193004d0064c014c019300710064c0324019705110065c26440197) (ReplayFast.packedGroup 0 0x2ac06a400ab))))
def a5 : List (Nat × Nat) := [(1,0xb4c10007f033c1900900430088040011), (2,0xce611007f03c01c00cf064013c05e0200088028012007), (15,0x6782dc15e09f), (42,0x4001fc0f1067832017c0900430088040011), (46,0x67308883f81e00e002780f807803801800b4052020), (65,0x33995f82200c8048014006002d014808002200e), (151,0x100070833c17c09f), (166,0xd3611107f03c01780b0056823009e03e01d80dc05e011), (185,0x31096981ae0cf05f028013e039), (212,0x4001fc0cf06402f81200860170088040011), (214,0x3281760ad04f8238118086), (217,0xcf05d82bc13e01e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x558358801560d720055849e801560ec200558243801560576005581758015605ca03d28001c0074000705ad0001c2624000708a50001c005c00070aef0001c000c00ab097f002ac100c00ab04f1002ac251c00ab0aa1002ac2ab400ab09f5002ac1cb400ab012f002ac0c0c00ab015b002ac0c1c00ab0157002ac16bc00ab074d002ac1bfc00ab01ab002ac288400ab0627002ac187400ab03e3002ac111400ab0447002ac171c00ab044d002ac16e400ab09fd002ac233400ab08bd002ac09bc00ab0175002ac18bc00ab0605002ac157c00ab0623002ac197400ab0653002ac0154019300190064c0004019303810064c14740193051f0064c0e14019305230064c1444019305130064c016c0193003303c44000607ce000182908000609d20001851d80006125e000181be800060b4a000181ad800060f960001800080326007e00c980298032600e200c98064807ce070a01f38291807ce0a2201f38289807ce0ace01f38213807ce00b606b08064c140c0193035d0064c00d4019303db0064c15a40193051101af401560abe005580d5801560a4a0055855d801560a2a005581c0801560a06005581ae801560a2200558289801560ace005582138015600b6005581f9801560d6200558038815120007001d0001c21fc000705210001c005c0007089d0001c000c00ab04e9002ac0e0400ab0385002ac1b4400ab0389002ac132400ab00550064c0f840193018b0064c10d4019304370064c10e40193043b0064c291c0193040b0064c10f40193055f0064c14940193092b0064c0944019305110064c144c019306ff0064c0064019303e70064c032c019301df0064c032403e7051d00f9c224c03e7014d00f9c0f7403e7068b00f9c001403e703c100f9c0f0c03e703c500f9c1cdc03e701e100f9c0e5403e704a300f9c12cc03e70a1f00f9c23bc03e7096300f9c09ec03e70ab300f9c143c03e700d700f9c1e84107901e1824080786003201e181288078607ce01e1834580786125601e1826480786071201e1810b8078602ba01e180d48078612c601e1840c8078603c201f38057807ce01e601f38427807ce0eea01f3815c81d0a03c303e700f0c006403c3035700f0c2acc03c3003300f0c2ad403c307db039c406a6125601a981c4806a60a6e01a98264806a606ca01a981b3806a60a1e01a984fb806a6107a01a98221806a60f4201a9807e820a202bb0a9700aec108402bb083d00aec143c02bb036500aec258c02bb06f1005040326087600c9829280326003200c981c280326087a00c9828980326081600c98288803260da200c985238032604a200c9849580326087200c9821a80326099200c98064805760a8e015d84378057610da015d80578057601ae015d8079805760cae015d8524805760ebe015d843b8057614a209d68065c0e04019705250065c2624019701990065c1664019707330065c25140197096b0065c297c019709af0065c2934019701f70065c21f40197087b0065c182c019706050065c0bfc0197065d0065c1c3c019705230065c05d40197089b0065c109c0197005b0065c19bc0197051d0065c0104019705470065c01cc0d71005580018015609d2005581c080156070a0055836880156003a005582d680156114a0055843f801560a420055800b8015615de005584fa80156025e00558045801560352005580c1801560032005581f3801560abe0055802a8032e0196015d828e805761126015d80d6805760a22015d820c8057602ba01e183458078602ce01e180028078606b601e180ef807860b4a01e181cf80786090201e180f0807ce07c601f38222807ce088e01f38226807ce117a01f381cd807ce12f601f3854b807ce0d0a01f3841e807ce0a3e01f38287807ce0e9601f3813d807ce06ca01f38090807ce143e01f384b1807ce0a4601f381ca807ce084a01f383788028203c304e900f0c0e0403c3038500f0c1b4403c3052100f0c284403c30a3d00f0c144c03c3039b00f0c2a5c03c3042100f0c20f403c3050f00f0c09ec03c3036500f0c287c03c3096300f0c0e5403c306f100504077e071201df837b8077e09ae01df84d38077e107a01df813d8077e06ca01df83ed827da02bb08a500aec16b402bb089300aec06b402bb051100aec106402bb092b00aec0f9c02bb001900aec1b4402bb04c900aec0e2402bb005300aec1a4402bb035700aec05fc02bb017b00aec231402bb097900aec063c02bb025f00aec077402bb051300aec284402bb011100aec0f8c02bb044500aec111c02bb035100aec22f402bb015d04bd4077600a601dd820c80776125601dd855980776060201dd81ca823ba019700170065c24ac019701830065c157c019703e70065c0064019703810065c0e14019706d10065c022c019704c90065c2bbc019700c90065c1444019709910065c0f8c019704470065c171c0197044d0065c18bc019700cb00eec169403bb039f00eec0e6c03bb001500eec120c03bb048b00eec013403bb00ad00eec033c03bb034f00eec0b8403bb04a300eec12cc03bb075f00eec1dac03bb092500eec029c133500cb80c18032e0abe00cb81f38032e003200cb81c08032e070a00cb83688032e011600cb843f8032e06b600cb806580776000a068a8065c2624019705ad0065c217c0197061d0065c24ac019701830065c157c019703e70065c0064019703810065c0e14019706d10065c0e24019700530065c033c019708070065c144c019701110065c25e4019708ff0065c032c03bb046100eec105c03bb039500eec128c03bb08ef00eec1ecc03bb00c104d24032e030600cb82af8032e070200cb81c28032e0da200cb81c48032e0d8e00cb84088032e06ae00cb84d28032e0a3e00cb80bd8032e11de00cb855a8032e0ca600cb81ca8032e088600cb80ce81a620193092b0064c060c0193055f0064c0f9c019300190064c0e14019306d10064c022c0193087f0064c1064019308030064c151c019302890064c0e7c019300530064c16940193068b0064c001406b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x51d002ac28e400ab0607002ac1bfc00ab0513002ac159c00ab0511002ac0fd400ab03fb002ac015400d303e30034c111400d304470034c171c00d3044d0034c16e400d3054b0034c18ec00d3059f0034c197c00d3017b0034c226c00d3039f0034c0e6c00d303450034c187400d3001b0034c016c00d300310034c05c400d306ab0034c01bc0d6d005581fd8015614f2005581c080156070a005582898015607ea005581a5801560c8a005583e48015602e2005580ba8015610c20055844d8015607be0055822b8015612f200558480801560216005580bd801560c3e005583058015603360055832f80156068a0055802d801560062005584a98015600d20055803b8015600de005582b4801560d96) (ReplayFast.packedGroup 2 0x34c229400d309830034c166c00d30a210034c259c00d300690037c111c00df0a050037c18e400df0317030b401a60b5a006984c4801a61422006981a5801a6147a0069825d8164a00ab09f5002ac29e400ab0381002ac0e1400ab05ad002ac262400ab0521002ac149400ab09d3002ac28dc00ab0981002ac278c00ab001f002ac06cc00ab))))
def a6 : List (Nat × Nat) := [(0,0x2e803a019e0be05d02e016c0b405802b014c09804402180f4050017808803c01a009004401c004), (1,0x80033c1900900430088040011), (42,0x19e0be04f824010c04c017008803c010), (52,0x5a708003c419e0c805f027c10c022), (101,0xba2100070833c1900bc05c02c81600ae050027c10c06e01f00ec06e00e), (174,0x67308803f81e00e006401fc09e03e01e00dc06002000e806402200e), (212,0x67307f03c01c00c803f818009e03b01b80c005e009), (238,0x6c534d84441fc0f0070018409e03b01b80c005e00e), (239,0xce60fe078038019004f010004c02200e), (240,0xce615808804201fc0f007003200fe04f01f00ec06e02f0100074022006)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x781c28001e0da2000781c48001e0a6e000782f48001e10be0007808e8001e10fe0007844e8001e000e00c984b180326019201b78289806de084201b783748201a019309630064c14840193083f0064c183c01930a790064c0e04019303850064c1b44019303890064c14dc019305e90064c060c0193055f0064c1324019301110064c25e4019301930064c0114019301d70064c072c019301db0064c128c0193099b0064c12b40193076b0064c12fc1075004580c1801160abe004581c2801160da20045826480116042e004585388011602fe004582468011600b2004580578011601e60045826c801160eb2004582588011609520045838a80f3a000f01830003c157c000f035b0003c183c000f03850003c1b44000f03890003c14dc000f05e90003c1324000f03650003c0744000f01cd0003c0754000f03670003c073c000f050f0003c17bc000f09950003c110c000f083d0003c29cc000f00070022c01e4008b017f0022c011401930a710064c16a4019305130064c00f4019300df0064c17741059006f800e801be0006006f8577801be113a006f802a801be0306006f82af801be092a006f81be801be00d2006f8097801be13ea006f853c801be0702006f81c2801be0b5a006f8452801be002e006f8288801be00de00c9828e80326112600c980db80326088a00c9822380326117a00c98064808960e9a09468064c1484019301830064c157c019304950064c11340193039b0064c29e4019303810064c0e14019305110064c04740193039f0064c1b44019304c90064c0324044b04710112c1054044b01cf0112c1c8c044b04a30112c27dc044b09a50112c085c044b027b0112c0394044b05d10112c03ec0f4d011d853c804760702011d81c2804760da2011d80f9804761522011d8049804760a1e011d84fb809ea01930a790064c0e04019303850064c1b44019303890064c14dc019305e90064c25ec0193019b0064c060c0193055f0064c1484019305c70064c20fc0193035b0064c183c019304950064c11340193039b0064c18bc019305110064c1064019304c90064c2274019301f50064c144c019301bb0064c258c0193011d0064c0e54019301d70064c076c019304a30064c23bc019309a50064c1404019300af0064c035c019300f30064404760832011d81c080476070a011d8368804760992011d810b80476023a022580578089601e6022583ac808960962022582548089609be02258296820f2023b0447008ec0f8c023b048f008ec1a44023b017b008ec00d4023b017f008ec147c023b0883008ec194c023b011d0112c0c5406a101bb820c806ee06ca01bb80e8806ee039a01bb80ea806ee06ce01bb80e7806ee0bde01bb84ca806ee0b5201bb8221806ee00920a7280dbc2bbc036f089d00dbc0074036f000300dbc0154036f041900dbc060c036f055f00dbc1254036f037d00dbc01a4036f012f00dbc27d4036f0a7900dbc0e04036f038500dbc1b44036f038900dbc14dc036f04c900dbc16b4036f098900dbc1484036f001700dbc2844036f034b00dbc28f4036f051300dbc05c4036f059300dbc063c036f05af00dbc17a4036f01b700ddc11c40377041500ddc06e4037701cf00ddc1c8c037704a300ddc27dc0377083f00ddc085c0377027b00ddc183c03770a5300ddc143c0377034900ddc2a44037705f5041e406de0a4201b780c1806de0abe01b7824a806de073601b78210806de073e01b78240806de083201b7853c806de070201b781c2806de0da201b780db806ee07b201bb84b6806ee03e601bb84b1806ee012601bb837a806ee0e460a5280dbc29e4036f038100dbc0e14036f06d100dbc0e24036f053700dbc17a4036f052100dbc060c036f055f00dbc1254036f039b00dbc1324036f089d00dbc07d4036f06f700dbc06ec036f01b900dbc06dc044b083d0112c085c044b04430112c1ffc100901f5853c807d6070201f581c2807d60da201f581c4807d60a6e01f582f4807d6084201f58290807d6030601f582af807d6092a01f581cf807d6090201f5820c807d6107e01f58307807d606b601f58406807d6007601f58036807d6015e01f5806b807d601e601f58374807d6068601f584b1807d6039a00c88037c148400df0aef0037c007400df09f50037c000c00df089d0037c015400df01830037c157c00df04950037c0e7c00df04810037c106400df037d0037c01a400df012f0037c29e400df03810037c0e1400df05ad0037c262400df00170037c010400df006f00fac25fc03eb04f100fac251c03eb0aad00fac1cb403eb030700fac16bc03eb074d00fac144c03eb01ab00fac187403eb05c700fac179403eb017500fac20fc03eb06af00fac0d6c03eb007300fac00ec07b5006f8020801be07fe006f8290801be0306006f82af801be092a006f81cf801be0902006f820c801be14f2006f81c0801be070a006f8368801be0712006f829b801be113a006f82f4801be00de01f582e3807d6089a01f5841f807d6073601f583e8807d600b201f58039807d6015e01f5806b807d601e601f5826c807d609b601f584ca807d6019201f581ec807d612da01f580f9807d614ea01f58548807d604f6050e80f9c0d9403e701cf00f9c143c03e70341041e403260a4200c9824a80326073e00c9853c80326070200c981c2803260da200c981c4803260a6e00c9826480326019201f381ca807ce096601f3850f807ce12c601f38258807ce04f601f384cd807ce014e05d08064c2654019302170064c01dc019309630064c1d64019304b10064c12a4019304df01e7401de06ce0077841b8073a00df0a790037c0e0400df03850037c1b4400df03890037c14dc00df05e90037c010400df03ff0037c106400df01830037c157c00df04950037c0df400df04c90037c16b400df09890037c148400df0a110037c0d2c00df06450037c28f400df05130037c164c00df01750037c0e6c00df018f0037c28fc00df04210037c1a4400df08010037c03cc00df09630037c29fc03a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x781cf8001e00d2000780378001e13220007842f8001e1542000782228001e0b8e000782268001e0c3a000781cd8001e01920007828e8001e07fe00068064c224c03590007843f8001e023a000782908001e107e000783078001e0306000782af8001e06b6000780648001e090600068064c29e4019303810064c0e14019306d10064c0e24019305370064c17a4019301830064c157c019304c90064c1184019304170064c106c019303950064c072c019301db0064c12cc019304a30064c071401930a1f0064c04440193027b0064c25e4019303910064c064c019304ad0064c1dac019304bf041d4001e0306000782af8001e0a420007841f8001e06b6000783078001e02e20007853c8001e0702) (ReplayFast.packedGroup 2 0xd3086f0034c21b400d3007b0034c187400d306570034c220c00d309790034c215400d3062d0034c0c1400d30327039a4001e00060007853c8001e003a000782d68001e1312000784528001e0a420007800b8001e113a000785778001e13ea000780978001e00aa000780c18001e0abe0007824a8001e06fa))))
def a7 : List (Nat × Nat) := [(3,0x80033c1900be0480218044020), (34,0x17e41c00bc05d82dc13408003f81b80c205a028013c09803e01e00c005e02d010006402400e), (52,0x6f03281900bc05d02b81580a004f827411c086), (59,0x3a11bb42fc170078038012007f03201800bc05002780f8060010), (100,0x3281900bb056827c11c086), (142,0x780380190090028813c044010), (221,0x1bb4d8a0fe0780380120066030014009e03b01800bc02000e), (249,0x33983c01c00c804801800a2010), (250,0x1fc0f00700270120086028013c09803b01b80c005e0220100064024010)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8830034c024c00d301750034c217400d305db0034c1ea400d309790034c1a5c00d306990034c2bac00d3018f0034c28cc00d303d30034c0f5400d305f50034c12bc0f71003b8495800ee0712003b829b800ee0992003b8116800ee06ca003b8118800ee046a003b81b3800ee045e003b8287800ee132a003b820b800ee042e003b8221800ee107a003b81a0800ee00f2003b8539800ee0a0a003b82d4800ee0ffa003b806b81e32006b0017001ac000c006b0ab1001ac0074006b0aef001ac001c006b0533001ac24ac006b055f001ac0f5c006b0381001ac0e14006b06d1001ac169c006b088b001ac1654006b0625001ac059c006b0705001ac1c64006b051d001ac0614006b0473001ac18c4006b051f001ac297c006b0059001ac258c006b003b001ac1174006b0417001ac0e54006b01ef001ac25b4006b04a3001ac287c006b0527001ac09ec006b035b001ac143c006b00350034c20f400d300bf0034c1a6400d300d3035f400ee0006003b8558800ee003a003b8577800ee002e003b8003800ee07ae003b8382800ee0a3a003b8445800ee0e32003b80c2800ee08e6003b828f800ee0b4e003b82ca800ee0c4a003b8318800ee14be003b802c800ee12c6003b82af800ee0a66003b801d801a607be00698495801a60702006981c2801a60da200698264801a6071200698286801a602ce00698034801de058600778162801de05820077837b801de03de007780f4801de03ce0077826b801de107a0077810b801de01260077813d801de017e007784f4801de12c200778197801de0d0e0077807e801de01a6007780ca801de03220077804e801de0d66007783d5801de11c6007780f5801de034e007780f1801de073a00778334801de0146007780aa807b200d300590034c258c00d305330034c24ac00d3055f0034c0f5c00d303810034c0e1400d306d10034c227400d305270034c1dbc00d3035b0034c204400d300350034c015c00d300d70034c1dc400d300650034c0e5400d3023d0034c08ac00d3096d0034c128c00d309c70034c1a5c00d300b90034c02fc00d300c101e94019601e60065806b8019612560065826480196042e0065838a80196132a0065853a8019604f600658287801960baa00658266820f200b30533002cc24ac00b3055f002cc0f5c00b30381002cc0e1400b306d1002cc0e2400b30537002cc0d9400b301e5002cc08c400b30235002cc0d9c00b3050f002cc149c00b3076f002cc105c00b30961002cc035c1021003b81eb800ee0702003b81c2800ee0da2003b8264800ee0712003b8283800ee0832003b801d8016600b2006581628019603de0065826b8019615aa006584ca80196042e0065813d8019601ee0065806c829d200b30963002cc141c00b30041002cc0fec00b304e1002cc106400b3092b002cc0f5c00b30381002cc0e1400b306d1002cc149c00b3076f002cc0d6c00b307d1002cc01cc00b3008f002cc02bc00b300d7002cc03cc00b304db002cc016400cb03d90032c25b400cb04cd0032c12ac00cb07970032c1acc00cb04df0032c20f400cb00e502db4016607f60059826d801660992005985118016604f60059828780166107a0059803c801660f5a005981a480166014e0059841c81dca007703d7001dc0e0400770385001dc1b4400770389001dc14dc00770365001dc079400770231001dc08d400770367001dc143c0077076f001dc1f34007700d704b0400760b4e001d8445800760b2a001d8312800760e0e001d84b3818c2000f05a70003c222c000f05950003c1894000f04690003c278c000f05c103184000e114a000382908000e002e0003800e8000e1312000382d68000e00060007853c8001e0702000781c28001e0da2000781c48001e09920007829b8001e000e003b81f0800ee0316003b821a800ee086e003b821c800ee0876003b8201800ee148e003b8205800ee087a003b8520800ee0abe003b8292800ee0bd2003b8288800ee0dfe003b8289800ee107e003b8307800ee06b6003b8065800ee00760059808e8016600b2006581ff80196082a006584ba801960a3a00658391801960946006584fb8019611aa006584d280196042e0065813d801960092006582ea8190a00b3011d002cc29e400b30381002cc10ec00b30525002cc148400b3083f002cc183c00b3059f002cc0e1400b3043d002cc144c00b3040b002cc1bfc00b30511002cc1b4400b30389002cc14dc00b30403002cc17a400b30439002cc10dc00b30435002cc062c00b303e1002cc132400b3089d002cc203400b300af002cc035c00b300590032c224c00cb08d50032c25ec00cb019b0032c06ec00cb09630032c019400d3039f0034c07d400d304810034c0e6c00d306e90034c0fd400d304230034c147c00d303450034c048400d304990034c1d2c00d3065f0034c226c00d30113030e4019610de0065803d801960cae006584bc80196032a0065852480196031e006583c98019609da00658575801960156099a802cc148400b3083f002cc29e400b30381002cc10ec00b30525002cc183c00b30385002cc10f400b30513002cc102c00b30511002cc1b4400b30389002cc14dc00b30403002cc17a400b3080d002cc03cc00b300d7002cc02bc00b30073002cc016400cb011d0032c167c00cb04390032c10d400cb018b0032c132400cb089d0032c147400cb03fb0032c010400cb04db0032c136400cb09950032c01a400cb039f0032c07d400cb039b0032c019400ef061d003bc042c00ef0979003bc064c00ef007700d6c258c035b011100d6c0e54035b099b00d6c287c035b07ad00d6c09ec035b050f041e404460316011181c4804460a6e0111826480446042e0111853a8290a00ef0365003bc075400ef05ef003b401960082006581fd8019607120065829b801960bd2006582648019602ea00658430801960d72006584bc80196031e006580378019612c6006584008019600ca0111824b80446143e0111813d804460a1e011181c7804460f6a083c8037c29fc03a9) (ReplayFast.packedGroup 4 0x1a610fe006981eb801a60702006981c2801a60da2006982af801a60a66006982e3801a60a4e006983b7801a606b60069801d801a612c600698286801a6073a00698223801a6088a00698495801a60992006981c4801a600d20079828e801e6117a0079804e801e6072a0079811b801e612da00798251801e6143e00798477801e604f6007984d2801e60a1e0079841e801e600f200c18053803060ba200c1828280306015e07be8053c12fc014f00a704cd4027612c6009d849580276070a009d83688027600ca009d83bd80276091e009d80bf80276051a009d824c802760242009d8291802760852009d8212802760036009d837081a6a00d3087f0034c0f5c00d303810034c0e1400d306d10034c157c00d305330034c171c00d305270034c1dbc00d3035b0034c00ec00d309630034c24ac00d304c90034c0e2400d30069004ec0e54013b0237004ec25b4013b0a1f004ec23bc013b027b004ec143c013b083d004ec01dc013b00af004ec1eb4013b07b504cd401de0ffa00778363826a200d304830034c21fc00d303d70034c0e0400d303850034c1b4400d3055f0034c14cc00d305c70034c149c00d3076f0034c0d6c00d3003b0034c258c00d3092b0034c132400d303890034c227400d302170034c019400d307cd0034c1ff400d305650034c1dec00d3048f0034c141c00d309a90034c05fc00d3028f0034c2ad400d3))
def a8 : List (Nat × Nat) := [(1,0x40019e0c80480218044020), (3,0x19e0c805f02bc122086), (14,0x2000f10678320122086), (26,0x100067832017c0a004f0218044020), (29,0x33995501fc0f0070032013c06002780c005e01e007002800e004), (44,0x7f03c01c00ae04f018009e03001680a404401e), (50,0x67309783f81e00e006401fc0c204f01f00c005e020), (52,0xfe07803801940c805702a414209e04e023811808602780f80600220100078032008), (55,0x6ed36285f81fc0f007002400dc06002b013c076010), (59,0x3a0155025c06e02780f806002f0168038014004), (83,0x1b141fc07e03201840be04f), (136,0x3a119cc2fc170078038017e09f03f81b80c806102780ec06e030)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d81c58027600fe009d843f80276113a009d844a802760cfe009d84bd802760e1a009d84d18027615ca009d80cf802761146009d844380276117a009d819980276060a009d804a80276085e009d8055802760c76009d82bf8027611b6009d80d18027602a6009d81918027607fa009d831a80276156a009d844080276032a009d83f6802761082009d82c08027601b608f4803cc000c00f306db003cc005c00f306dd003cc020400f30ae1003cc2b9c00f30aef003cc001c00f300e9003cc0e5400f3007d003cc24cc00f30079004ec0274022b055f008ac2b34022b035b008ac0064022b03e7008ac24ac022b0417008ac0454022f04c9008bc1374022f058f008bc20f4022f0251008bc09ec022f05a5008bc27dc022f0443008bc058c022f057f008bc224c022f019b008bc18d4022f0365008bc085c022f011700d6c22ac035b058b00d6c25e4035b050900d6c064c035b02ad00d6c27a40951019b80018066e0afe019b84498066e06fa019b82748066e0702019b81c28066e002e019b836d8066e0dba019b80408066e15ce019b85778066e000e019b80748066e072a019b82218066e159a019b820b8066e0abe019b803f8066e00fa019b84998066e10fe019b82908066e113a019b84be8066e0182019b84548066e1156019b844c8066e0b16019b80658066e069a019b84bc8066e0e1a019b82848066e073e019b84298066e0f36019b83308066e063a019b818b8066e0642019b81638066e055a019b831b8066e10ae019b82c08066e0c52019b84108066e0216019b85018066e0212019b80a38066e0a22019b82808066e0a26019b81b48066e0902019b820f81ba202c7037d00b1c13a402c7038100b1c0e1402c7093300b1c20f402c706db00b1c1b7402c7008100b1c2b9c02c700e900b1c0e5402c7007d00b1c2b1c02c7090900b1c245402c7086d00b1c2bfc02c704bd00b1c1d4c02c7045100b1c144402c7050900b1c1c0c02c700e300b1c0b1c12410115800180456002e0115836d804560dba011580408045615ce0115857780456000e0115807480456072a0115804e80456159a0115820b8045615c20115803c804561256011581f3804560032011582af8045606b601158499804560716011583688045600d2011581c2804560afe011581c0804561126011582748045606fa011582d280456057a0115826b804560a320115813d8045613ee0115804b8045608860115808a8058e0c6a016381b28058e042e0163808b8058e1152016384558058e1132016384898058e12f20163809a8058e073a016380aa8058e0e06016384488058e10e6088080aac11fc0b190135820982bfa022f04bb008bc0304022f0979008bc0c24022f0861008bc2284022f0881008bc220c022f01a1008bc05fc1055011582bf8045611260115836880456070a0115807480456072a0115836d8045612fa01158060804561152011584558045611320115848980456069a011584bc804560e1a011583cd8045610a60115833080456063a0115818b8045606420115842b804560c6e0115831480456032201158085804560212011580a380456022e0115808a804d60daa013581b4804d601ba0135820f804d6103e011381c18044e08f605028085c25e4021705930085c1884021704750085c1994021706770085c04d4021706fd0085c058c0e0100cb8209823aa018304bb0060c19140183086104bc402760006009d836d80276002e009d836e802760102009d85708027600f2009d85738027615de009d80038027601d2009d81ca802761266009d829080276112a009d825d8027612f2009d83868027610c2009d818d802760642009d856c802760cfa009d8322802761186009d8480802760612009d82bf80276116e009d84dc802760cae009d852e802760b66009d81cf80276070a009d828f802760da2009d826e802760b1e009d841e8027604f6009d82d2802760df601c0803cc000c00f30017003cc1b6c00f306dd003cc020400f30ae7003cc2bbc00f30007003cc03a400f30395003cc01fc00f3007d003cc24cc00f3087f003cc148400f3089d003cc15f400f309b9003cc00d400f3055f003cc2b3400f3035b003cc006400f300cd003cc105c00f3003b003cc01a400f304c9003cc137400f3058f003cc20f400f30217003cc0d9400f305a5003cc10bc00f30ae9003cc0e7c00f30509003cc24240ea50069836d801a60dba00698040801a615ce00698074801a6072a0069820b801a6019a0069800c801a6030200698368801a6070a006981c0801a614ba00698274801a612120069848a801a610da006981be801a6097a006982d2801a60da60069856a801a600e60754801dc25f400770923001dc22ec0077054d04bc400d60db60035844a800d6097609aa8003c1b6c000f06dd0003c0204000f03d70003c0e04000f03850003c1b44000f04dd0003c163c000f027b0003c149c000f0ac901ad4000e0006000782d38001e0b2a000784458001e003a00078003800d6109200358481800d6139e00358430800d602160978800ec10dc003b043903334001e15de000781eb8001e0702000781c28001e0da2000782648001e0a1a000780018001e003a000782d38001e1116000782ca8001e0c4a000780b38001e02da000784528001e002e000785588001e000e00358299800d6006a003b82e3800ee0822003b8225800ee080e003b82ef800ee0a4e003b83b7800ee0c62003b801d801a608be0069820a801a6045e00698251801a613ee0069810b801a604f600698515801a60a1e00698266820f20077055f001dc171c00770527001dc0d6c0077050d001dc0e7400770533001dc1dbc0077092b001dc0f5c00770381001dc0e14007706d1001dc132400770389001dc21fc0077003b0034c258c00d30069003cc105c00f30395003cc08dc00f3096d003cc128c00f30a1f003cc23bc00f300a7003cc09ec00f305d1003cc143c00f300b5003cc036c00f3083d003cc1a5c00f30699003cc02dc00f304c3003cc0b8c1351) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x10984be804261266010981c5804260976010984bc8042603260109836e804260102010983868042606360109819080426090a010982af8042606b6010982c18042606ca010981598042604f6010984fb804260126010985738042601d2010981ca80426085e010982c280426159a010981ff80426082e01098066804260302010981888042610c20109846b804260c5a0109852c8042602fe010982a0804260612010984458042600fe0109836880426070a010981c08042609d2010982d98042606fa01098485804260b4a0109815e804260a32010980848045610ae0115850180456146a0115805181f82021306d10084c0e14021304490084c222c021305bf0084c1894021306670084c11cc021306310084c0e0c02130109008ac1fbc0da9009d84fb80276082e009d80668027614e6009d816c820aa00f30003003cc005c00f306db003cc1b7400f30081003cc2b9c00f30aef003cc001c00f300e9003cc0e5400f3007d003cc24cc00f30521003cc2b8400f30079004ec1114013b0447004ec171c013b044d004ec1024013b040f004ec0274022b055f008ac2b34022b035b008ac0f9c022b0417008ac1694022b037d008ac0e6c022b039f008ac13a4022b0381008ac0e14022b06d1008ac1324022b04dd008ac20f4022b0ac7008ac085c022b027b008ac0d94022b06fb008ac15f4022b042f008ac2654022b00a1008ac03ec022b00db053a402760db6009d836e802760102009d8570802761266) (ReplayFast.packedGroup 1 0x426002e0109857780426000601098003804260db60109803c804260892010982df804260182))))
def a9 : List (Nat × Nat) := [(1,0x2000cf0640218044020), (3,0x19c09e043013c04401e), (14,0xd005f824411c08c), (26,0x7883381900be057828013e086), (29,0x4001e20e1064031c14009f), (52,0x6722aa840019c0c8050027c10c04f01780b4044011), (60,0x4001900be0480218044020), (78,0x70307f03c015c08003f81780a004f01800bc05400e), (96,0x37818e0be050027c11c086), (101,0x3841900ad050027413408c), (132,0x19c82000c805f0218044020), (133,0x10007d83d81d00d906b032017c0a6052826012e086), (137,0x17e01d00b80568298110028), (154,0x19c0ad050027413408c), (170,0xba00ce04e02400fa06102f008003a013)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaef004dc0f5c01370381004dc0e14013706d1004dc2b2c01370389004dc14340137037d004dc026401370019004dc00dc01370985004dc25fc01370aa1004dc2ab40137072d004dc1d4401370ab9004dc141c01370567004dc144c0137060d004dc022c013704e1004dc01040137009b008bc149c022f02c5008bc135c022f0289008bc2654022f05b5013d4026e0032009b81ff8026e0702009b81c28026e0da2009b85658026e0712009b80408026e153a009b80638026e137a009b80298026e156a009b83498026e155e009b80198147a006f0037004dc005c01370aef004dc14340137037d004dc026401370019004dc060c0137055f004dc0ffc01370003004dc0f5c01370381004dc0e14013706d1004dc2b2c013704c9004dc0e2401370395004dc26ec01370237004dc07bc01370a1f004dc23bc01370213004dc149c0137027b004dc26f40137096b004dc2374013708c1004dc143c0137008b004dc08d4013703dd004dc20f401370081004dc029c0137008d004dc02b401370461004dc1eb401370815004dc0d240137008503b9400de002e00378577800de0a1a003781be800de01320037800c800de07fe00378001800de07ae003781c0800de070a00378368800de159600378264800de0712003780d7800de137200378066800de082e003781ce800de12d60037810b800de011600378040800de0a4e00378162800de0dee003780f2800de03ce0037826b800de132a0037841e800de085e0037813d800de09f60037840a800de0ee600378216800de006e009b80ef8026e0a3e009b84c182aba006f0417001bc0334006f0019001bc0ffc006f0183001bc020c006f000d001bc014c006f04e5001bc1b1c006f003702d4402060306008182af8020611ba008184608020600860542803cc2bbc00f303d7003cc0e0400f30385003cc1b4400f30389003cc14dc00f30003003cc005c00f30acb003cc143400f3037d003cc14cc00f30a37003cc167400f30a09003cc298c00f30a39003cc026400f30251003cc01e401030081004dc261401370aa1004dc2ab40137072d004dc1d4401370ab9004dc2a9401370507004dc159c01370513004dc069c013704e1004dc0fec01370125004dc2a9c01370231004dc0d9c013709bf004dc287c013703e9004dc10fc01370369004dc08cc01370157004dc057c12f1008181eb802060702008181c2802060da200818264802060712008181ca8020613760081811b8020603de0081825180206143e00818477802060426008182938020604f6008184d98020612d600818308802060a1e0081811a80206107a0081805381f1a00f30017003cc2bbc00f303d7003cc0e0400f30385003cc1b4400f3050d003cc0df400f30003003cc2b2c00f30533003cc282400f30099003cc298c00f30251003cc28dc00f30a39003cc132400f30389003cc06bc00f309b9003cc0e7400f3096b003cc085c00f30069003cc149c00f302c5003cc1bdc00f301e5003cc07a400f304d7003cc2a2400f3083d003cc10bc00f3027b003cc003400f307f7003cc202c00f30169010f401a609920069810b801a6035e00698128801a607120069829b801a6153a00698308801a6016600698046801a6015a0069813d801a606ce00698287801a60b9200698427801a6107a00698544801a6013600698155801a60562006981a4801a611820069804281dca000705210001c005c0007089d0001c2bbc0007087f0001c000c00d306db0034c1b7400d309330034c020400d3007d0034c01fc00d3038b0034c2b9c00d300070034c03a400d303950034c01e400d303e10034c062c00d304350034c10dc00d304390034c10ec00d3040b0034c10f400d3055f0034c2b3400d3035b0034c033400d301090034c01a4022f057d008bc1614022f057f008bc2b84022f0893008bc2354022f0019008bc0f9c022f097b008bc04f4022f0317008bc0c84022f0979008bc064c022f0583008bc09ec022f09f7008bc025c022f0443008bc0354022f058f008bc0f1c022f05a5008bc129c022f037d008bc0e7c022f0581008bc13a4022f07fb008bc0e04022f0385008bc1404022f0511008bc144c022f00d7008bc03cc022f0481008bc0124022f0699008bc1e64022f07ef008bc03740e7900d581f380356003200d58066803560da200d58369803560daa00d581c280356029a00d581c0803560d1600d582d98035602ce00d5824080356022600d580198035607ea00d583748211a00d304350034c10e400d301090034c1b6c00d306dd0034c020400d3043b0034c157c00d3035b0034c2b3400d3040b0034c10dc00d3018b0034c2b9c00d300e90034c0e5400d309330034c0e2c00d3007f0034c21fc00d305210034c0ffc00d30069006ac2b8401ab05bf006ac222c01ab0ae3006ac199c01ab018d006ac216c01ab0115006ac137401ab058f006ac09ec01ab0365006ac169401ab09f7006ac0df401ab04e9006ac0e0401ab0385006ac289401ab0511006ac04f401ab0ad3006ac245c01ab00d505754045607fe01158368804560da6011581c28045607f601158020804560702011582748045606fa011582d280456058a0115815e8045609ae011583b380456132a0115828c8045604f6011581b28045601ee0115806c80456042e0a748034c1b6c00d306dd0034c020400d30ae70034c03a400d303950034c01f400d309330034c01a4022b058f008ac2b1c0b49010984848042610da0afe803cc000c00f30017003cc1b6c00f306dd003cc020400f30ae7003cc2bbc00f30007003cc03a400f30395003cc24cc00f3038b003cc01f400f3087f003cc01e4021305850084c16fc021304490084c12ec021300c10084c25e40213070d0084c065c0213097d0084c064c0213031b0084c0c84021302b30084c12140213055f0084c2b340213035b0084c105c021303ff0084c160c0213027b0084c0d94021309f70084c10bc021300930084c0424022b04c9008ac163c022b083d008ac129c022b0509008ac27a40951) (ReplayFast.packedGroup 3 0xd1808b803460f1600d18460803460a4e00d18162803460dee00d1826b8034603d200d1841e8034604f600d182218034612c200d18068803fe01b600ff80a6803fe042e00ff802c803fe0eb200ff81cc803fe01fe015384698054e0c4a015381ce8054e02d20153824180d52029b096b00a6c27b4029b039d00a6c0654029b048302774045e082e011781ff8045e0306011780018045e002e011785778045e07ae011781c08045e070a011783688045e1596011782868045e022e014d803280162027b016d009ec260c027b046f04ff4045e0332011784c38045e12d60117852f8045e149a011784d78045e073a011781cc8045e144e011782418045e07ee06e8804dc01e401370003004dc005c0137))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa1f007fc09ec01ff0aef007fc066401ff0987007fc25ac01ff08bb007fc29dc01ff0213007fc0e3c01ff023f007fc004c01ff0029040d40346000600d1800b8034615de00d181eb80346070200d181c2803460da200d1856580346027a00d182ca803460e5e00d1828f803460b4e00d180c1803460abe00d181ff80346099200d181c4803460a1a) (ReplayFast.packedGroup 0 0x7fc0e5401ff))))
def a10 : List (Nat × Nat) := [(1,0x1000640218044020), (27,0x2000fe064028013c09001780b4044020), (52,0xce6554078038019009004381fc09e03001680a4040011), (60,0x10006402f814009e01700b4044020), (64,0x2bf1550120087037014007c02f016808002200e), (77,0x10006402f814009e04800b4044020), (104,0x4001fc0c8050027812207f01780b4044020), (106,0xd3667207f03c01d00bc05d02e016c0b0056829813808c04001fc0a004f01f00bc040011), (127,0x3769b142000fe070834019e0c805002780fc07101680a804000b), (132,0x3381900bc050027c13a086), (138,0x34d99c8aaa0f007002e80fe04f01f00bc05a022), (158,0x100078833c140091)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6181c28018608ce0061828980186081a0061837f801861302006182ce80186086e0061821a8018607c2006180b6801860b2a00618472801860e0a006183978018612760061838c801860b8200618177801860a3a00618303801860a3e006181ce8018602d200618305801860732006184808018607f6006181f78018607ea0061832f8018602fe006182918018600b60061800d801860062006183548018600c206aa8034c054c00d303810034c0e1400d306d10034c132400d302170034c0e2400d300990034c094400d306110034c01a4024704710091c0f94024709f70091c2ad40247022f0091c09ec02470a530091c143c0247024f041e401a6013200698308801a60702006981c2801a60da200698128801a60df2006980a9801a609920069810b801a609c200698565801a602ca0069844e801a600d201238091804b60a3a012d8217804b60602012d853d804b60d1e012d8460804b60526012d80af804b60fb6012d841e804b60a1e012d837d804b604f6012d84ca804b6025a016383cf8058e01f20163807d8058e01fa016383b98058e0a7e016382548058e0efe0163816e8058e059a016381e5829b2025b09810096c06ac025b00e50096c168c025b06cf0096c04b402c708b103234057e0712015f84fb8057e156a015f813d8057e14a6015f82878057e1046083c80a9c030c02a7023905444048e0c22012382648048e042e012382708048e07120123829b8048e06ca012380d88048e06ce012381178048e129a012382878048e1182012385328048e08860123841e8048e052601238411820a200d303810034c0e1400d306d10034c094400d304c90034c085c00d30acb0034c260400d3059d0034c0e2400d305370034c0fec00d308dd0034c2a7400d300690091c0134024700710091c147c0247012300a9c240402a7017f00a9c1aa402a704db00a9c0a0c02a70a8900a9c299402a7030101b34026e03320a84803cc260400f3059d003cc27cc00f300c5003cc277c00f3097b003cc218c00f303190480400a600060029800b800a615de002981eb800a60702002981c2800a60da200298565800a6071200298286800a606fa0029803c800a60a3a002984f9800a613a600298382800a613c20029804c800a60032002981f3800a604a20029804d800a6029a002980148054e0a4e0153814e8054e058a0153814f8054e03de015380f38054e09ae015380f48054e132a015384c28054e1542015385568054e0e5a015383a88054e15720153813d8054e06ca015382838054e0ace015382898054e0516015385538054e00e60153806b82aa2005300170014c1b44005303890014c053400530aef0014c0df4005300990014c0944005303e70014c00640053055f0014c2b2c005304c90014c23040053002900a9c03fc02a7098500a9c2a8402a70aad00a9c1cb402a7075100a9c141c02a7056700a9c144c02a701ab00a9c011c02a7011700a9c2a9c02a7080d00a9c247c02a7054300a9c014c02a7007300a9c02bc02a700d700a9c05a402a7001100a9c1a2c02a706af00a9c0e7402a7018900a9c0fac02a7015300afc1e8402bf083d00afc143c02bf027b00afc17ac02bf068100afc057c02c7074d04bc4054e14920153811d8054e0cae015380af82192029b00c700a6c2ad41379011780238045e09c20117804c8045e04a2011781f38045e0032011781c48045e0a6e011782648045e06ca011781188045e06ce011781178045e129a011782878045e132a0117840e8045e123e0117841e8045e00a6011780398045e01ae011783458045e0d5e0117823e81e8201ff0019007fc132401ff092b007fc0e5401ff0237007fc128c01ff0235007fc287c01ff00a7007fc09ec01ff07c7007fc143c107900298577800a60332002984c3800a60b32002984b5800a614be00298526800a60cf6002980fb800a61572002984d7800a6042600298105800a60c42002980ca800a6046e0029811f800a60022002983e5800a6031e0029823f800a6005a002984cd800a6005206b4804dc2bbc013703d7004dc0e0401370003004dc005c01370385004dc1b4401370acb004dc01e40137051d004dc274c0137050d004dc0df401370705004dc0264013703e7004dc0064013709f3004dc06bc0137009b007fc149c01ff01df007fc261c01ff0599007fc297c04e5009b85778026e07ae009b81c08026e0006009b800b8026e070a009b83688026e1596009b803c8026e0a3a009b84e98026e082e009b80668026e035e009b84f98026e0a1a009b81be8026e0e0a009b804c8026e04a2009b81f38026e0032009b84f08026e0abe009b81c48026e0a6e009b82648026e113a009b84608026e013600ff810b803fe01a200ff8217803fe00ca00ff8428803fe0bae00ff8148803fe009600ff84d4803fe07ba00ff8477803fe156a00ff8056803fe019e00ff8077803fe0fbe00ff82ad803fe15d600ff825480f4a01a304170068c06bc01a303e70068c006401a3055f0068c0d9c01a3022f0068c299401a304430068c0a440139009b85778026e06fa009b804c8026e0032009b820b8026e019a009b848f8026e07ce009b80cc8026e130e009b82cc8026e12d6009b852f8026e149a009b833d8026e135e009b81ce8026e0732009b85138026e032a009b80088026e0f96009b82a18026e005a009b80298026e019e009b80778026e0d6a009b84238026e06a6009b823f8026e0476009b81c98026e0e4a0a98803cc2bbc00f303d7003cc0e0400f30385003cc1b4400f30389003cc14dc00f30003003cc005c00f30acb003cc132400f30079004dc060c013703ff004dc157c0137009b0068c165401a3072f0068c2ac401a3051f0068c04f401a300d1007fc24ac01ff04a3007fc25b401ff0395007fc08dc01ff01ef007fc08f401ff0a1f007fc149c01ff076f007fc09ec01ff08c1007fc143c01ff0043007fc20f401ff00bf007fc03fc022f0235008bc029c022f0963008bc1f94022f09c7008bc036c022f0555008bc1eb41335) (ReplayFast.packedGroup 3 0x6182868018606fa006182028018608ce00618206801860a26006182838018609c20061803c80186013600618030801a60132006980348048e046a012381ca8048e03de012382518048e014e0123850f8048e11de012382938048e04f6012384d98048e0c22012382878048e0f8e083c8034c0f5c00d303810034c0e1400d306d10034c143400d3037d0034c026400d302510034c138400d304c90034c0e2400d302170034c054c00d300690091c149c024702c30091c0b14024702c10091c1bdc024704d70091c07a4024701e50091c26540247083d0091c09ec024703e50091c110c024709e90091c14fc024702b70091c1dfc024700fd0091c158c024707bd0091c0394024700df02d4401860702))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13d001bc1d24006f0a9f001bc1474006f051f001bc21f4006f0019001bc0f9c006f00370034c2a8400d30aad0034c165c00d305070034c144c00d3008b0034c010400d300330034c020c00d3005303494018600520061821b8018603160061800180186002e006185778018607ae006181c080186070a0061836880186159600618264801860712) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x55f001bc00a4006f0437001bc062c006f0003001bc005c006f03d7001bc0e04006f0385001bc1b44006f0acb001bc1434006f037d001bc260c006f09f3001bc2914006f) (ReplayFast.packedGroup 0 0x1bc2bbc006f0061001bc14cc006f))))))
def a11 : List (Nat × Nat) := [(20,0x4001900be0500278044020), (27,0x4001e20c80500278044020), (48,0x4001900af0500278044020), (60,0x8003c419e0c805d02c015e087), (77,0x80038419e0af), (104,0x37695501e00e005702780fe06002f014009e02f010007802200b), (127,0x19cc1fc0f0070032013c07e02780bc03c011), (139,0xce657e2aa03c01c00c804f02400f406002780f807602f0100078016004), (166,0x69b07801bc09e02f), (169,0x1e009e03f81bc09e01e), (175,0xce60fe078032010007f03801b80bc04f02500f8076037018008002200e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d8293801760006005d81eb801760a1a005d800980176009a005d81f380176002e005d83b7801760702005d81c2801760da2005d85658017614be005d81cc8017612d6005d81ce8017604a2005d83e580176005a005d80c1801760abe005d8460801760022005d81be80176088e005d8535801760712005d80a680176123e005d82a7801760102005d828e8017600a6005d8348801760096005d814b80176108a005d83f1801760a0e005d85508017601de005d806780176011a005d826480176113a005d802e8018608fa006181f68018608860061835a8018604760061855a80186032a00618448801860eb609a4802ec0f9c00bb0183002ec157c00bb014d002ec0d4c00bb0995002ec014400bb08f5002ec1dfc00bb02df002ec0f4c00bb05a9002ec130c00bb027b02f7401460306005182af8014613ee0051855a8014604f6005184d4801460bde05d68026c111c009b04450026c10e4009b03e30026c005c009b03810026c0e14009b06d10026c2b2c009b037d0026c2bbc009b05330026c274c009b0a370026c1674009b09810026c278c009b0a4f0026c2a3c009b033d0026c026c009b051d0026c28e4009b063b0026c15b4009b06070026c141c009b05670026c1bfc009b05130026c25ec009b03fb0026c0fd4009b06cf0026c0ca4009b072d0026c0174009b00370026c0264009b05df0026c1654009b093b0026c1704009b071b0026c0e74009b060b0026c065c009b05d30026c172c009b065f0026c28c4009b09630026c089c009b06eb0026c016c009b001b0026c00c40d550037812882a7200270aef0009c00a4002705c70009c149c002704470009c1114002704390009c0f8c002700030009c005c002703d70009c0e04002703850009c1b4400270acb0009c14340027037d0009c260c0027059b0009c27cc002709fb0009c298c00270a070009c2814002709df0009c26c4002707490009c14740027055f0009c14cc002706070009c147c0027019d0009c185c002706050009c0684002708b50009c22cc002703ff0009c23040027076f0009c04ec002700430009c00dc0027004d0009c169c002705c50009c1704002706250009c1c6c0027039d0009c182c002701670009c065c002705d30009c172c002700130028c1edc00a306790028c28c400a300510030c1eac044d004d81ff801360132004d8045801360106004d84738013600a6004d822d801360802004d84ec81a42006f0aef001bc1c9c006f096b001bc297c006f08dd001bc0e74006f0399001bc1edc006f0009001bc01340d8900298001800a6002e00298577800a607ae002981c0800a6070a00298368800a61596002981c4800a60a1a00298014800de03160037821b800de00c2003782af800de0a660037801b801a6029a00698034802e60172012380b68048e0b4e012382ca8048e11ca012383828048e0e5e0123838c8048e0e52012382e08048e0eca012380b38048e0a3a0123828f8048e02d20123845c8048e073a012381cc8048e07fe012382418048e07ee012383c78048e0a4e012383b78048e1022012383748048e0246012d84c2804b612fe071a8091c14cc024703ff0091c258c00b100b98034802e6002e00b98577802e607ae00b981c0802e6070a00b98368802e6071200b98030802e60a6600b9801b802e6029a00b98014802e6031600b98001802e6159600b98286802e606fa00b9804c802e6003200b981f3802e604a200b9805c8048e0a4e012381628048e0dee012380f38048e09ae012380ef8048e03d2012380f28048e132a0123841e8048e04f6012385508048e155a012382208048e0a26012381458048e00a60123806b8048e0f42068a805cc005c01730aef005cc0f5c01730381005cc0e14017306d1005cc00dc0173050d005cc0df401730099005cc094401730061005cc14cc017303e7005cc006401730069005cc0e240173014d005cc157c01730029005cc10dc01730435005cc062c01730003005cc2b2c01730165005cc230401730081005cc1474017300d1005cc03fc01730985005cc2a8401730aad005cc210c01730507005cc144c01730053005cc018c0173008f005cc02bc017300d7005cc138401730493005cc1a2c01730169005cc0a4c01730011005cc0e7401730123005cc04b401730441005cc13dc017307a1005cc1a64017301a1005cc20f40173066f005cc19c40173050f005cc1bec017308a7005cc1cac01730179005cc09ec01730995005cc0c4401730a1f005cc168401730791005cc02e4029302dd00a4c0da40293051f00a4c16f40293015700a4c0484029304bf00a4c25e40293050900a4c148c029307a300a4c0b2c029302c900a4c08a40293042300a4c10ac0d59012d8264804b613ee012d8524804b604f6012d832b804b60a1e012d8432804b6107a012d817d804b6098a012d825f80e4202470aef0091c0264024700170091c0944024700190091c0f9c0247068b0091c0e240247014d0091c062c024704c90091c0d940247022f0091c045c0247050f0091c06ac0247083d0091c1b24024707a10091c1eec024705ed0091c0e3c0247014904684034607ae00d181c080346070a00d183688034604a200d182998034607ce00d1800c80346071200d180a6803460abe00d1829b80346099200d1844e80346035e00d1810b8034601a2012382178048e00ca012384288048e0bae012381488048e0096012381ee8048e1352012380568048e019e012380778048e156a012382548048e0e2a012385758048e0f8e03d28034c005c00d30aef0034c0f5c00d303810034c0e1400d306d10034c0e2400d300610034c14cc00d300370034c053400d3055f0034c00a400d304370034c10d400d3018b0034c000c00d30acb0034c143400d3037d0034c261c00d305990034c25ac00d30a5f0034c29ac00d3067b0034c0e7400d300990034c21f400d3087b0034c006400d303e70034c094400d302730034c149c00d308c10034c020400d300110034c147400d305430034c05fc0cdd) (ReplayFast.packedGroup 4 0x5d8577801760052005d82e3801760a4e005d80018017607ae005d8286801760026005d8026801760306005d82af801761182005d800b801760702005d81c2801760da2005d81c480176029a005d83b7801760872005d81f1801761596005d83938017612d6005d852f8017607ce005d812880176073a005d81cc801760f96005d80128017600a6005d8067801760fc6005d8283801761542005d802e8018608ba0061823080186082e0061820d80186072a0061811e8018609460061828980186143e0061847780186138e0061813d801860a1e0061841e80186017e0061800580186016e0061805e80186056e0061828f801861346006184cf801860d3e006180938018602b2006180b880d4200bb0003002ec005c00bb0aef002ec0f5c00bb0381002ec0e1400bb06d1002ec2b2c00bb0029002ec171c00bb0527002ec143400bb0013002ec013400bb0183002ec157c00bb08c1002ec1c9c00bb03e7002ec0e2400bb014d002ec1dbc00bb0a5f002ec0e6400bb096b002ec0e7400bb0251002ec1f2c00bb0053002ec1f8c00bb0507002ec2a8400bb00cf002ec00b400bb0011002ec111c00bb0a6b002ec0df400bb0691002ec020400bb0845002ec012c00bb051d002ec017400c303950030c08f400c304a30030c23bc00c309a50030c2a6400c308b10030c11f400c303e90030c249c13ad005d8577801760052005d8393801760b8e))
def a12 : List (Nat × Nat) := [(9,0x2000f10640278044020), (20,0x2000c80500278044020), (27,0x19ccaa8110078032010e04f01800b4040011), (38,0x1744b4c55408003c01900a104f021c05c020), (40,0x3629a6caa812e07f03c010007f03801a80a004f01f00c005e00e), (46,0x2000e10640278044020), (104,0xaa80f0070032015c09e03f813c07c022010007802200b)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff81c4803fe142200ff84c8803fe0ace00ff8288803fe0a2600ff8034803fe01fe01018292804060702010182748040614760101827c8040606fa01018240804060842010180808045e022e012384d38048e0b4a0123830881f2a022f0525008bc0e04022f04f9008bc1084022f0101008bc0df4022f0251008bc1324022f0217008bc0574022f0611008bc1694022f06f7008bc07ec022f083d008bc258c10150101817e8040612c606de807fc2bbc01ff0013007fc27d401ff0003007fc262401ff05ad007fc0d2c01ff0107007fc182c01ff010f007fc0bd401ff0991007fc270c01ff0867007fc0c3c01ff030b007fc05d401ff0069007fc284401ff06ff007fc017401ff0017007fc260401ff09e1007fc278c01ff0901007fc1f2401ff0a5d007fc181c01ff017f007fc218c01ff0325007fc0f7c01ff0457007fc197c01ff0311007fc19cc01ff0523007fc1bf401ff0619007fc1c2401ff005b007fc108c01ff0427007fc199401ff06b9007fc1bbc01ff0963007fc289c096500d184c880346131200d181c280346070e00d181c080346087600d18496803460e8e00d184c08034613c200d1853c8034613ea00d1843380346061e00d183d78297200d305ad0034c262400d3096b0034c23cc00d309790034c043c119d005d8009801760006005d80b280176002e005d8577801760052005d802e801a60306006982af801a600d200d182e380346089200d1820780346016e00d1836d803460dba00d1849980346159600d18573803460afa00d185708034605ee00d181798034600fa00d1803f80346027e00d180a080346071600d183688034607fe00d1800c8034612f200d184bd80346070a00d180c980346033e00d181c08034615da00d18274803460b6600d1804a8034606fa00d18245803460b4a00d1802980346118200d183e780346072a00d180a88134a016f0447005bc260c016f0a07005bc2814016f09df005bc1d24016f0617005bc22cc016f013b0510401a602ca00698030801a60db60069836e801a6126600698565801a615ce006982be801a611f60069817c801a605e200698179801a6141600698470801a600fa0069803f801a6027e006981c5801a60da2006981ca801a607fe006981f0801a603160069821b801a608160069821e801a612f6006984bc801a6070a00698066801a60da60069836a801a6033e006980c9801a60082006981fd801a615da00698055801a6085e0069840c801a60fde006981b4801a60706006980a78140a00c309890030c16b400c30a470030c264400c307630030c191400c309f50030c288400c306cd04334017602ca005d801d801760872005d822380176009a005d8566801761306005d850380176140a005d84ef801760e92005d830b801761166005d809d82882009b04a50026c298c009b09ab0026c1b6c009b013f036e400ee02ca003b801d80136159a004d8292801360b5a004d82cd80136148e004d84f9801360702004d85528013613ea004d852e80136027a0a78801dc10ec007709ad047d400a6081200298491800a60076002984c9800a610f20a208009c000c002700170009c2bbc002703d70009c1434002703810009c0df4002703850009c1b4400270acb0009c00a4002704390009c171c002705270009c004c009b004d002ec060c00bb076f002ec017400c300930030c018400d3045f0034c0f9c00d303f10034c105400d300990034c147c00d309f70034c08bc00d30ab10034c28a400d3027b0034c02ac14550061857780186002e006181eb801860702006181c2801860da2006180098018600ba00618049801860052006182e3801860a4e00618001801860a1a00618026801860306006182af801861182006181c480186029a006183b780186088e0061822280186087200618565801860992006181be8018600c20069804c801a60bbe00698295801a61562006981ce801a600d200b78230802de082e00b781ca802de094600b7811b802de046a00b7850f802de11de00b78053802de04f600b78287802de0ba200b7841e802de016a00b7806d802de0fca00b783f4802de0d3200b7805b826a200d3050d0034c0e7400d303d70034c0e0400d303850034c1b4400d300930034c060c00d3055f0034c230400d303890034c053400d304c90034c01a401a303950068c08f401a304a30068c08dc01a302350068c287c01a308ef0068c029c01a309630068c09ec01a305d10068c02bc01a300db0068c1a4401a30a99024f401a60702006981c2801a60da200698049801a6017200688049c0344012703410049c024c01ff083d007fc0d940a1d00d184fb80346045e00d1813d80346099a00d18287820f201730963005cc110c045d006981c0801a6070a00698368801a609920069810b801a60712006980a6801a603060069829b801a600d200b98047802e601e600b98032802e60e2a00b9834e802e60d6600b98116802e606ca00b981b3802e6045e00b984ca802e60ff600b98413816a200d303810034c0e1400d306d10034c2b2c00d305950034c169c00d301830034c157c00d308c10034c0e2400d3014d0034c132400d3078b0034c1a4400d305d70034c147400d3017f0034c012c00d308890034c19bc00d309a90034c014400d306250034c068400d308910034c1c9400d301010034c1a5c00d3047f0034c147c00d303f703794018600ba00618577801860052006182e3801860a4e006180018018607ae0061828680186002600618026801860306006182af8018611820061800b801860702006181c2801860da2006181c480186029a006183b7801860872006185658018606fa006180b68018604a200618030801a601fe006984c2801a6154200698556801a60e5a006983a8801a613fa00698283801a60ace006980d5801a6008e006983f1801a6123e0069808b801a600a600698039801a601ae00698553801a60d1600698357801a607d60069811d801a60bd6006983d0801a604f600698287820f200c301830030c105c01a1) (ReplayFast.packedGroup 3 0x101822b804060cbe010181888040607ea010181fd804060ce6010181a2804060dfa0101830c804060e120101802d804060cca0101835c804060dde010184b180406144e04b2807fc000c01ff0013007fc262401ff05ad007fc0d2c01ff0107007fc2bbc01ff0017007fc034401ff06d1007fc132401ff0389007fc264401ff0511007fc284401ff0513007fc01a401ff005d007fc03fc020304710080c0ff4020303f30080c0f94020308f90080c256c020309f70080c2ad40203020d0080c128c020302610080c09ec020309db0080c0284020300fb0414403fe002e00ff8577803fe000600ff8009803fe01a200ff8368803fe00ba00ff8128803fe131200ff82d6803fe069600ff8083803fe0992))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x101817a804061322010184e18040610ce01018187804060616010180ba80406002e01018068804060da201018264804061422010182b3804060a22010182898040600d20101837f8040600ba01018496804061302010184f08040613c6010184808040614f2010183e4804060c0e010180bf8040610c60101819280406146e0101828e8040607be) (ReplayFast.packedGroup 1 0x40601fe01018577804060026010184fa804060006010184c4804060b5a010181a580406020e0101830580406021e))))
def a13 : List (Nat × Nat) := [(9,0x1000640278044020), (20,0x100078838419009f), (29,0x100078828013e08702780b804401e), (38,0x4001e20c805f02bc13e087), (46,0x1000788320044020), (48,0x3c419e0c8050027c10e01e), (52,0x4001c20cf064028013e087), (73,0x33983c01c00c804f014409e01e), (91,0x4001e20cf064028413e087), (92,0x3f81e00e004f02040fe01e), (104,0xc40100067828013e08702780b804401e), (127,0x2000fe067832017c0a00170088040011), (128,0x4001fc0cf06402f815e0a001800b8044020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f80ba800be1322002f8508800be0dfe002f80c1800be0abe002f80b2800be0a42002f81c2800be0702002f851d800be14f2002f8497800be0b2a002f8426800be139a002f8397800be0aae002f81ae800be0c0e002f81ef800be08ae002f81c1800be02d2002f8241800be0cbe002f81fb800be06be002f800d800be1282002f8018800be0d82002f80178013e009e005f802f803fe0d3600ff8354803fe0d5600ff83b0803fe001e00ff8021803fe053e03588072c262401cb05ad0072c0d2c01cb01710072c284401cb06ff0072c1b4401cb06d50072c1b4c01cb03850072c106c01cb03810072c29e401cb05950072c213401cb09cd0072c1cbc01cb035d0072c181c01cb03df0072c115c01cb01850072c0e0c01cb00410072c197c01cb00330072c09ac01cb006d034a400de002600378577800de1386003784c8800de0006003784fa800de10ce00378187800de0e5a003784c4800de0b5a003781a5800de020e00378185800de00d200378508800de00460037802e800de002e003780b6800de0032003781f3800de006e00e581c480396099200e58072803fe070200ff81c2803fe0a2600ff8288803fe0ace00ff807f8047e072a011f82518047e0966011f850f8047e11de011f84b18047e03ba011f813d8047e1566011f83eb8047e0a1e011f806b8047e0f42083c807fc005c01ff005d007fc006401ff01df007fc132401ff0389007fc0f9c01ff092b007fc060c01ff0521007fc085c01ff00f9007fc1f3401ff080d007fc2acc01ff051d007fc169401ff08ef007fc234401ff039f007fc0e6c01ff0575007fc180401ff0481007fc10840de900f98137803e607ce00f9800c803e600a600f98032803e60352068a8072c005c01cb005d0072c004c01cb0aef0072c270c01cb09910072c000c01cb09f50072c219c01cb030f0072c1cb401cb00230072c006401cb00690072c00dc01cb01df0072c0e2401cb026f0072c0f9c01cb016d0072c24ac01cb09890072c16b401cb034b0072c041c01cb030b0072c284401cb01830072c157c01cb05210072c13a401cb0a3b0072c24bc01cb037d0072c169401cb08c10072c1f2c01cb00110072c014c01cb00ef0072c099401cb07e30072c144401cb05170072c0e1401cb041b0072c297401cb05430072c0d5c01cb08d10072c012c01cb003d0072c26a401cb08ef0072c0e5401cb057503ba400de002e0037802e800de000600378009800de00d200378137800de15de003784e1800de1322003784fa800de10ce00378187800de0e5a003784c4800de0b5a003781a5800de020e003780ba800de142200378011800de0a4200378368800de070a003781c0800de14ba00378274800de147600378497800de06fa02008011c004c004700030011c059400470023001bc2b34006f043b047d4008e0026002385778008e004600378201800de0e5a003782d7800de138600378187825e2004700130011c284400470aef0011c2644004700170011c000c004700d10011c159c004705110011c144c004706d10011c01a4004706ff0011c16b4004709890011c0174004700ff0011c0f84004704350011c10dc0047043b0011c1494004703810011c13a400470023001bc29e4006f0595001bc2134006f08e5001bc1cbc006f0719001bc1ca4006f05c1001bc0d74006f0607001bc0bb4006f0383001bc05a4006f05b3001bc182c006f04f9001bc0fec006f065f001bc1874006f03f5001bc1454006f0175001bc016c006f001b001bc00c4006f06c1001bc017c0d55002381be8008e0876002381c48008e0a6e002382648008e04a20023806f8008e042e002380808008e006e002380118039607ca00e584fb8039603fe00e581338039604c200e5813d80396148600e582d2803960a1e00e5830880396049e083c806fc132401bf0389006fc269c01bf0395006fc128c01bf0269006fc12cc01bf05a5006fc287c01bf08ef006fc029c01bf0611006fc09ec01bf09b3006fc1f7401bf050f041e4008e04a2002381be8008e0876002382648008e07120023810b8008e02020023801b8008e004600df82d28037e058600df81628037e058200df837b8037e03fa00df80fd8037e03fe00df826b8037e132a00df841e8037e13d200df813d8037e0bfa00df850f8037e056e00df83bf8037e01fa00df827e8037e0d6600df80728037e01be05a8801bc258c006f044301304008e0c220023821d8008e0abe002384608008e0712002380808008e09920023810b8008e04a2002382928008e07020023821a8008e07c2002384c48008e01f2002381808008e006e002383e98008e0d16002381ae8008e02d2002380088008e0526002380b38008e0b66002380af8008e0fb60023841e8008e0a1e0023837d8008e04f6002384ca8008e096a0023808b8008e1082002382fe8008e0952002380ca8008e03220023832d8008e0cae0023808f8008e02320023841a8008e0b12002384bc8008e0a16002381c18008e0ae20023827c8008e0272002383318008e11e20023849f8008e0842002380118048e034e0123807a8048e02f606a2808bc03ec022f00db053a4040601860101855a8276a01f30611007cc132401f30217007cc094401f3055f007cc0e2401f30537007cc0d9401f3094f007cc0d9c01f302fd007cc143c01f30829007cc299401f3068b007cc20f401f300f90080c0a4c098900ff8577803fe002600ff84c8803fe002e00ff8001803fe01a200ff8288803fe142200ff8289803fe0b5a00ff84c4803fe01fe0101808b804061302010180808048e030a07c8808bc27d4022f0989008bc16b4022f034b008bc041c022f060b008bc0bb4022f09c3008bc05d4022f0991008bc2844022f06ff008bc1494022f0381008bc28ec022f04f9008bc29e4022f0481008bc1084022f0595008bc2134022f09cd008bc1cbc022f0557008bc2854022f035d008bc0f7c022f0457008bc181c022f0169008bc197c022f0515008bc016c022f0031008bc006c022f06ab008bc017c0d81) (ReplayFast.packedGroup 3 0x690027c1484009f0a3b0027c29e4009f092f0027c1204009f05950027c2134009f09cd0027c1cbc009f05570027c1084009f06070027c0f7c009f04570027c05a4009f08b50027c197c009f06730027c013c00bf04b3002fc267400bf0963002fc028c00bf06e3035a4013e1422004f82898013e0842004f82408013e0992004f84958013e042e004f80278017e0a46005f800d8017e0d82005f80788017e0dc6005f838a8017e0c02005f822182662009f0a110027c144c009f092b0027c0d74009f03830027c28fc009f00330027c1f34009f08010027c01b4009f00650027c110c009f09530136400be13ea002f84c4800be0b5a002f81a5800be020e002f8305800be05da002f80b8800be1386))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x130027c2844009f0aef0027c2644009f089d0027c000c009f00230027c00dc009f002f0027c159c009f05110027c144c009f09f50027c2624009f05ad0027c0d2c009f01070027c182c009f00170027c0174009f09c30027c219c009f030f0027c1cb4009f092b0027c0394009f04c90027c0bb4009f01710027c0c2c009f01750027c1bfc009f) (ReplayFast.packedGroup 0 0x9f))))
def a14 : List (Nat × Nat) := [(17,0x2000c805000b8044020), (23,0x62006782f814009f043813006002f011008003c010), (27,0x80033c1900be0500088040011), (39,0x5d0080033c1900be05000c0044020), (111,0x33995f81fc0f0070032015c07e02780b8040011), (114,0x339033c17c0ba050027c12808703700bc044010), (124,0xce612f07f03c01c00c803f813c07c03b01b80bc040011), (128,0x69b07801fc0de04f), (139,0xe847030b083c00fe06102f013c07c030)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f8090819c200e306d10038c0e1400e303810038c13a400e3037d0038c2bbc00e300130038c264400e306d30038c284400e306d50038c005c00e3005d0038c000c00e300690038c09bc00e300230038c0f9c00e300190038c05b400e3002f0038c100c00e3092b0038c062c00e301830038c157c00e300710047c11f4011f09630047c110c011f049d0047c27dc011f09970047c080c011f03670047c2acc011f05a50047c14dc011f00530047c01cc011f008f0052c2304014b038b0052c124c014b068b0052c011c014b091f0052c0a4c014b06af0052c03b4098900718368801c6070a007181c0801c609d2007181be801c615de00718009801c6132200718369801c614220071836a801c6002e0071802e801c6000600718034801c604de00718011801c607ce0071800c801c6005e00718201801c612560071821b801c6086a007180c5801c607c200718012801c6020e00718027801c600e200a5805580296014a00d982d280366058a00d9815e803660a3200d981c5803660fb600d984cb80366156600d980798294a014b03e70052c0064014b016d0052c060c014b055f0052c2304014b080d0052c011c014b00530052c02bc014b05430052c1a2c014b04a90052c1464101d00718009801c61312007182d6801c6000600718011801c6142200718577801c6132200718034801c6005e007180c5801c6086a0071821b801c6080600718012801c6020e0071830e801c60da2007181c2801c6070200718274801c606fa00718369801c60daa0071800b801c600ba00718137801c607ce0071800c801c61256007181f0801c60306007182af801c606ca00718037801c614ba007182d9801c6119e00718187801c6061600718468801c6014600718460801c60b4a00718101801c609ae00718102801c60716007182ff801c600e200a5806c802960f42068a8051c05b4014701830051c157c014700470051c00440a85006f84c4801be0b5a006f8083801be0c3a006f81c2801be07ce006f800c801be0232006f84bc801be0272006f80378028e06ae00a380bd8028e006600a383268028e020603828037c25e400df00530037c01b400df00f30037c1a2c00df04df0037c059c00df03630037c195400df05890037c193400df03670037c041400df01450037c05ec00df0a1f0037c0d7c00df03690037c016c1529004f81378013e07ce004f800c8013e1256004f810b8013e006e004f81808013e009e006f8345801be0b4a006f80b3801be058a006f8263801be0b12006f84ca801be04f6006f80c8801be022e084e8012c1b44004b03850012c0e04004b04e90012c0df4004b06d30012c1b54004b00170012c0174004b026f0012c0f9c004b00190012c24ac004b00030012c1484004b092f0012c1084004b08010012c0d74004b00250037c16cc00df01f90037c080400df029d02d240096070a0025800c8009607ce00258495800960842002584008009606ba002581be8009604de0025844e8009602ee002584348009600de0025829780096004a00a380558028e014600a582d280296057a00a58405802960a32038a8051c02ac014703e70051c00640147092b0051c060c0147055f0051c23040147080d0051c011c014700530051c02bc014700f30051c027401470a970051c12a4014704b10051c1e9c0147027b0545400960842002581f3800960032002581b2800960146002582d28009605320025814d8009609ae002581c580096152e0025800580096004a069a8051c0e14014700190051c0f9c014704210051c20040147035d0051c060c0147055f0051c2274014706f90051c2034014700530051c03cc014706e90051c1a1401470a970051c137c014707750051c0d4c014704270051c0fac014703830051c0f3c0147035f0051c09d4014701210051c22440ce1006f800c801be07ce006f8495801be0842006f8400801be04de006f80c1801be0abe006f844e801be042e006f801b801be0602006f8249801be152e006f81c5801be009e006f82d2801be04fe006f8161801be058a006f815e801be09ae006f839b801be132a006f813d801be014a006f81e4801be022e006f84fb801be065e006f847a801be0e82006f81f581bca009f02170027c09bc009f03e70027c0064009f092b0027c060c009f055f0027c2304009f080d0027c011c009f05d50027c027404f50037810b800de071a00378137800de07ce0037800c800de0306003782af800de06ca003781b3800de098e0037804e800de0b4a0037802382302005f00030017c004c005f00690017c2bbc005f09910017c2844005f05ad0017c2624005f00230017c0174005f00170017c27d4005f09c30017c0d2c005f08670017c041c005f030f0017c182c005f072d0017c24ac005f00370017c0394005f04c90017c00bc009f01850027c11c4009f04150027c2734009f09f70027c128c009f01bf0027c06f4009f01c70027c070c009f011d0027c073c009f027b0027c085c009f05d10027c03ec1051002f8001800be0026002f8011800be15de002f84c8800be13ea002f84c4800be0b5a002f81a5800be020e002f8305800be002e002f802e800be1386002f8433800be061e002f8396800be1256002f801b800be01ca002f81c4800be0a6e002f8264800be021e002f80b8800be00d2002f8508800be0a42002f844e800be005e004f82898013e0a22004f82b38013e009e006f802f801be12da006f84d3801be072a006f8251801be0966006f850f801be11de006f84b1801be04f6006f8287801be0722006f841e801be097e006f83ff801be0f5a006f8402801be015e006f81cd801be1566006f82d28183a00bf005f0037c258c00df04430037c27dc06cd005f84958017e0306005f82af8017e00be006f82ca801be109a006f8397801be0a3a006f828f801be0082006f81fd81fba00bf0217002fc125400bf039f002fc0e6c00bf0481002fc108400bf06f5002fc1bcc00bf0715002fc1dd400bf0829002fc265400bf006f002fc29d404f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x71800c801c602da00718017801c6080600718495801c6086e0071821a801c60316007181f0801c615de007184c8801c61422007180c1801c60abe00718368801c60daa00718369801c6070a007181c0801c609d2007181be801c600e2008f82518023e011e00d9823e8036612c600d982f680366040e00d9813b8036604f200d982d280366106600d9846080366010200d9803980366008e00d9848f80366014600d981ae803660d5e00d982d980366112200d980d58036610ee06728047c0e54011f037d0047c0f9c011f00190047c0594011f008f006cc0e6401b30107006cc029401b305a5006cc0b1401b309a7006cc268401b3038b006cc2acc01b30053006cc035c01b307a1034540296070a00a581c08029607ce00a5800c8029602da00a580c1802960abe00a580b280296118200a5804080296101a00a5827b80296008e00a580518029606ba00a580298029600c600a580d0802960a8600a582d9802960d1600a580b48029602ce00a58338802960caa00a580bc8029602de00a580828029606be00a5821180296084e00a5802d81aaa011f03950047c0f9c011f00190047c023c014b05a50052c0b14014b09a70052c2684014b038b0052c2acc014b0053054b4023e070a008f800c8023e07ce008f82108023e1002008f81ae8023e0702008f80c18023e0abe008f84068023e09ee008f80fc8023e00a6008f83748023e0342008f82d98023e0d0a008f82138023e10d2008f81c18023e06be) (ReplayFast.packedGroup 0 0x71800b801c600ba00718001801c6002600718034801c604de00718011801c607ce))))
def a15 : List (Nat × Nat) := [(18,0x67208003f81c00c805e02e816c0b004c02000fe03e0178088040011), (23,0x40019e0c805f0280044020), (27,0x6c52bf03f81e00e004382000fe06002780ec05e011), (39,0x1b14afc0fe07803801700a004c825810e08003f813c07c03b01b80bc040011), (47,0xdda6c52e896a01fc0f0070033c14009f04e026010e07f02780f807603701800bc040010), (55,0x620070033c1700a004f827413208704001fc0dc060028013c07c03b01b80bc040011), (56,0x339040019e0c80500088040011), (81,0x15f80dc05001f00ec05e02000e804401c00b), (82,0x6202bf15501780b8058028013209604382000e206e028013c07c03b01b80bc040011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2581f0800961266002581c58009605ee0025804b80096005e0025801280106014a00418027801060b4a0041815e81462005f00210017c000c005f06db0017c1b74005f013f0017c25e4005f005d0017c005c005f007d0017c01fc005f01410017c14ec005f00970017c008c005f00190017c05b4005f0acb0017c1b44005f03850017c0e04005f04e90017c0df4005f00130017c0bcc005f0a0b0017c0594005f0ae70017c0e54005f04430017c1054005f097b0017c067c005f089f0017c060c005f06330017c24ac005f08fb0017c062c005f02f70017c0bc4005f02f90017c157c005f089d0017c25f4005f08bb0017c1874005f08570017c2424005f030f0017c2974005f06470017c2474005f017f0017c23f4005f02d904154008600460021802e8008600260021800180086002e00218577800861422002184c88008600d20021837f80086005e0021821b800860806002184958008600e200218047800860992002180208008612da002181ca8008609460021825980086143e0021820a8008612c60021813d800860a1e0021841e80086055200218053800860ffe0021807c800860092002180e4800860a6200218394800860b820021850e80086041e002184028008605f60021801080e42009304c90024c100c009303950024c287c0093027b0024c143c0093083d0024c0aa4009300a70024c0e24009308ef0024c23a4009309a70024c062c009305ad0024c1484009300870024c183c009305e50024c03c40093083f0024c03fc009309a50024c01240bc5008780c18021e0abe008784198021a01f300af007cc035c01f30687007cc0adc0d31008782018021e086e008780c58021e1422008780c18021e0abe008782898021e038a008780788021e070a008783948021e0b82008784948021e07020087805782a32008304030020c24ac0083008f0020c0e24008305370020c10dc008304350020c062c008303e10020c2844008306ff0020c16b40083005f0020c0104010f05310043c1444010f03850043c0e04010f0a790043c1654010f084d0043c2394010f072f0043c1ca4010f05c10043c181c010f035d0043c059c010f03830043c16cc010f060b0043c197c010f03ff0043c0fd4010f00330043c120c010f035f0043c1b940ad1005f84b18017e0886005f84fb80d9a008304c90020c085c008304030020c24ac0083018b0020c2844008305210020c010400bf03f1002fc0ffc00bf0415002fc03e400bf09f7002fc076400bf0997002fc06e400bf01c3002fc047400bf01cf002fc09ec00bf05f1002fc20fc00bf050f002fc183c00bf024f041e4010609920041810b8010607120041829b8010608060041849580106086e004180c5801060b5a00418290801060082005f83078017e010e005f80788017e01fe005f802f8040e1482083e802fc1ca400bf05c1002f403fe086e00ff8290803fe09d200ff853c803fe06fa00ff8472803fe0b8200ff82d2803fe02ce00ff8497803fe053600ff837b803fe100a083c8078c10dc01e30a110078c16b401e305210078c144c01e303850078c0e0401e304e90078c29e401e3037d0078c165401e3084d0078c239401e3072f0078c1c6401e307290078c170401e305a50078c0d7401e301670078c07c401e301690078c16cc01e3092f0078c0fec0f1d008783078021e010e00f181c4803c60a6e00f18290803c606ca00f181b3803c60a1e00f182e4803c609ae00f184fb803c6107a00f184ca803c60b4a00f1841f803c60bca00f18154803c606fa00f18426803c60e3200f18394803c60b4600f18274803c602d200f181cf803c60996051c8020c100c0083092b0020c062c008301830020c157c008305210020c010401e300650078c1f3401e303570078c1f8c01e308c10078c03c401ff0033007fc03e401ff0a41041f403e60b2a00f98426803e60e5e051a8078c284401e305130078c2adc01e303850078c20fc01e3084d01ae4010609920041810b8010607120041829b801060306004182af801060a42004181b28010606ce004182878010609ae004184fb80106107a004181a080106013a0041802380106008200f18460803c60b4a00f1841f803c606fa00f18426803c60a3a04e88047c10dc011f04350047c062c011f03e10047c2844011f06ff0047c16b4011f06d10047c1b54011f06d30047c0e14011f03810047c29e4011f05950047c2134011f08e50047c1cbc011f07290047c1704011f06070047c0d74011f01670047c0e0c011f060b0047c197c011f03ff0047c0104011f00330047c0d7c011f06950047c015c0ad10071800b801c600ba00718011801c6002600718017801c6080600718495801c6031600718001801c600d200718577801c6132200718508801c60306007182af801c60032007180388023e03be008f806c8023e011e00f18288803c6070a00f181c0803c609d200f181be803c60b4a00f18460803c601da00f184b1803c6088602708076c132401db092b0076c006401db00d90076c085c01db03890076c14dc01db026f0076c0f9c01db00e50076c09ec01db03670076c143c01db05d50076c20f401db08510076c1f6c01db004b00284039607ce00e5800c80396030600e582af8039614ca00e581488027201b304c9006cc0e5401b304a3006cc12cc01b30a1f006cc09ec01b3050f006cc20f401b302a9006cc029c0fb9008f81c48023e0a6e008f80478036612c600d982218036613ee03668047c0064011f01df0047c1324011f026f0047c0f9c011f092b0047c060c011f055f0047c0594011f089d0047c023c01b3037d006cc13a401b30381006cc0e1401b30513006cc03e401b30547006cc1f8c01b303c1006cc0f0c01b303c5006cc036401cb03010072c124c01cb01e1039b40366099200d981378036607ce00d9800c80366125600d981b280366035200d984148036601de068a8047c0064011f01df0047c1324011f03e70047c24ac011f01830047c157c011f05a50047c00dc011f08c10047c01940fc5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15827480056147600158497800560dfe001582a5800560c0e001581ae800560706001581be8005602f60015832f8005607fa0015800a8008e0012002381af8008e0ab20023801f815a2004300130010c000c004301650010c005c004300210011c1b6c004708fb0011c0bc4004702f30011c008c004b08e505704008e00060023800b8008e0042002385658008e0da2002381c28008e0702002382748008e06fa002380098008e0db6002381798008e1416002380b28008e15ce002381ca8008e0dba0023809f8008e12f20023802e8008e00fa0023803f8008e02820023829d8008e08860023847d8008e087a0023836a8008e0816002383698008e00460025849580096086e0025821a800960316) (ReplayFast.packedGroup 2 0x2581c4800960a6e002582648009606ca002581b3800960722002582f58009601c20025807180e9a004701af0011c09bc004705250011c0e04004704e90011c28ec004704f90011c0df4004705a50011c1844004707cb0011c02b4004700a1017e400560a42001581c280056070e001581c080056149e00158547800561302001584f08005613c6))))
def a16 : List (Nat × Nat) := [(10,0x62006782f81780b80580260128090047013c05c0220100078024011), (16,0x1000640280044020), (17,0x19cc1e00e0067832017c0ae04c02000fe04f01f00c005c0220100078024011), (18,0x19cc95210007e03e81ec0ee070035810007f0370180076037), (47,0xdda0fe078038010207f), (108,0x19cc1fc0f007003200fc06e027808002200e), (114,0xe0655407f03c010007f02f014009e03e017808002200b), (118,0x6732aa03f81e00e0064020009e03e017808002200b), (124,0x25e08003881b80c205e0280124060020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5810b80296082e00a581c480296029a00a5829b8029607ce00a5800c8029600a600a5805680296019e00a5807780296014200a581a9802960d3a00a583598029606ce00a584ca80296106200a5847a827da00e304170038c06bc00e301830038c157c00e300ed0460400ce0306003382af800ce07ce0033800c800ce0b5a003384c4800ce0a4200338577800ce0da2003381c2800ce070200338274800ce147600338497800ce06fa003382d2800ce0f9600338460800ce005a0033801f800ce019e00338008800ce011a00338047800ce0da600338550800ce125600338251800ce0f66003380d0800ce00660071822d801c608ba0071820d801c60daa00718086801c60c3a007180ba801c60d820071800d801c606be00718043801c60262007180bd801c6024e0071832f801c60706007180bc801c6001206a68019c060c0067055f0019c2304006700110019c0f9c006707cb0019c014c006706d10019c0e140067049f0019c01c4006700810019c150c0067017b0019c0d7c0067035d0019c05fc006700870019c19b4006706d50019c04840067003301c14023e0022008f800c8023e0832008f80518023e008e008f80138023e09aa07828046c03bc011b00cf0046c014c011b06d10046c0e14011b03e70046c0064011b01830046c0334011b04170046c1f3c011b08510046c1f8c011b08470046c0d4c011b035d0046c012c011b06d30046c05ec011b00710046c0d7c011b00870046c1b54011b003d0046c00cc011b09a90046c0e0c011b09c90046c0484011b019d03354021e021a00878098819d200e304250038c10a40dbd002380098008e0b5a002380108008e0b72002382048008e0892002382268008e0b8e002382238008e088a0023821c8008e07c60023802e8008e002e002385778008e002a002383688008e0712002382648008e0a6e00238011801c6009e00718034801c612fe00718278801c60e5a007184fe801c6154e007181b3801c613ee007181f4817aa00d3096302594013e035e005e8011c2bbc004700170011c0084004703e30011c10e4004704450011c111c004705c70011c004c0047044d0011c1124004705b90011c16b4004700150011c1b44004704090011c0174004700230027c013c00d305110034c293c00d30aa10034c149400d300df0034c0e0400d304e901be4013e0046004f80098013e0b5a004f80108013e088e004f82228013e0872004f802e8013e0006004f80c38013e009e006981fe801a607e6006981f2801a612b600698251801a604ae00698396801a6154a0069842b801a610b200698337801a6065208a68027c061c009f0aef0027c005c009f00210027c0f8c009f04390027c1114009f04470027c171c009f00130027c1134009f04490027c16e4009f05ad0027c0054009f040f0027c1484009f004f0034c184400d305a50034c0df400d3039f0034c0e6c00d304e90034c120400d303810034c28dc00d305250034c274c00d3017d0034c0fdc00d300090034c2a3c00d309810034c152c00d306070034c1bfc00d305670034c05ec00d3065f0034c1b941095004f80c38013e0046004f85778013e002e004f80108013e07c6004f821c8013e088a004f82238013e0b8e004f80098013e089a004f82248013e0b72004f82d68013e002a004f83688013e00ba004f82048013e04de004f80018013e004a004f84bf8013e155a004f83968013e0a26004f82b38013e009e006981c0801a609d200698024801a606fa05a48027c1494009f09d30027c18ec009f03290431401260a420049851d80126125e00498240801260f960049821081b7a008304c90020c0d940083094d0020c143c008302a9041e400960712002581ca8009609460025806c8009611de09b28011c2bbc004700170011c0084004703e30011c10e4004704450011c111c004705c70011c004c0047044d0011c1124004705b90011c16b4004700150011c1b44004704c90011c0e24004709890011c0174004704090011c09bc004700030011c0404004702170011c0104004700250011c144400470a4f0011c157c004705250011c008c009303810024c10c4009304e90024c28ec009304f90024c144c0093037d0024c0434009305a50024c1874009306110024c23040093011b0024c1f2c0093008d0024c02b4009300cf0024c0284009303650024c09840093050f0024c0e3c0093077f0024c20f40093008502614010604de004181fe8010607e6004181f28010613a20041847c8010612b6004184fb8010604c2004181068010609d2004182af8010604f6004180508010606fa0041828780106015a004182d280106107a004183088010611820041800580106002206408012c10cc004b01870012c2bbc004b00170012c0084004b03e30012c10e4004b04450012c111c004b05c70012c004c004b044d0012c1124004b05b90012c16b4004b00150012c1b44004b04090012c0174004b05210012c008c004b0a8f0012c2604004b09e10012c278c004b06ff0012c152c004b06070012c05ec004b065f0012c0094008306110020c16940083037d0020c0e6c008304e90020c28dc0083000904b24009600060025801080096088e0025821c8009615de0025800b8009600ba002582e380096002600258226800960812002581f180096088a00258224800960b72002582d680096002a002583688009608660025801180096067a0025854780096035e002580c380096081e002584c4800961302002582a58009605ea0025830e8009610ce0025817d800960e12002584f0800960c760025843180096065200258192800960ada00258367800960e6a0025842a800960ce6002582898009613c60025826480096042e002581c480096020200258137800960a42002581d08009606d6002581b68009606de002582e6800960e62002581b980096076a002581bb80096004a00418180801060d060041834780106005e004182d280106073e004181cd801060902015c8017c2304005f0a9d0017c004411f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe1839680386154a00e1842b8038610b200e18052803860cde00cf806780386083200e1820d82572019f0aa10067c060c019f055f0067c0f9c019f00190067c1484019f0aef0067c02b4019f095d0067c1444019f03850067c0e04019f035d0067c28ec019f092f0067c1514019f04830067c10840dbd00ad81f3802b60a4200ad80568033e06fa00cf81cf8033e09d200cf840181472015b01830056c157c015b05a50056c2304015b00810056c028c015b051d051d40296065208a68038c132400e303e70038c006400e304170038c085c00e300710052c1694014b039f0052c0e6c014b00a50056c2a5c015b083d0056c143c015b06fb0056c09ec015b03650056c2654015b01170050402960992) (ReplayFast.packedGroup 2 0xce002e00338011800ce0032003380c1800ce0026003382d6800ce00ba00338010800ce081200338137800ce0b7200338207800ce089200338226800ce0b8e00338223800ce088a0033821c800ce07c600338001800ce0a4200338019801c60712007180a6801c600e200e18012803861542))))
def a17 : List (Nat × Nat) := [(17,0x40019e0c80170088040011), (18,0xce60fe078038019007e027808002200e), (23,0x15502200cf05f021c0a004f01800b804402000f004401a004), (25,0x40019e0c80400088040011), (32,0x19cc1e00e006401bc0c004f), (36,0x2e8155019e0be04c02000a003e01d80dc060022010007802200e), (39,0x6ed078038010207f), (52,0xd8a0fe078038010207e), (67,0x5f02ec1700b705a829813e087), (70,0xce411107802f81700b004f821c10007f028013c05e02000e806402200b), (71,0xafc111028013c07602f010007402200b), (82,0xfb05d02b8156087), (86,0xcf05f02b013809004381b80a003e01d80bc04402000f004802200e), (103,0x2000ff06782f815809c04c024010e080037014009e02f0110080024011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2785238009e0b5a002784c48009e0046002784528009e1442002780608009e088e002785028009e13be0027818b8185a004300190010c27ac0043027b0010c143c004305b10010c0df4004303970010c0864004303810010c0e14004306d10010c20f40043009100104008e1306002382368008e155e0023845981d22004303e70010c0a8c004302a10010c00340043068b0010c00fc004300530010c24c40043045d025c4004e00060013800b8004e15de001385408004e0026002185238008613ea002180108008e016e00608010c291c004305ad0010c2624004308a50010c259c0043094b0010c2884004305250010c0854004300c10010c27ec0175001384f98004e0b62001381be8004e14c2001381538004e0546001385778004e072e0013810d8004e0a66001381c08004e1536001382328004e1526001385278004e151e001381c28004e072a001381118004e0912001382838004e043a001382b38004e083e0013806e8004e07f605388001c005c000700030009c0594002700130010c0174004300210011c10e4004704490011c1024004700230013c2b84004f0a790013c0e04004f03850013c1b44004f03890013c1324004f05370013c009c005b004f0016c01a4005b097f0016c13c4005b072d0016c27f4005b0aa70016c073c005b03e900e94009e0042002782e38009e0a42002780098009e0892002780118009e107e002780018009e07c60027821c8009e088a002782238009e0b72002780b28009e002e002785708009e14f2002782078009e0b3e002781cf8009e089a002781cd8009e005a002780c18009e0abe002784608009e0c1e002781c08009e070a002783688009e07120027802e8009e029a002782648009e0b5a002784c48009e08120027808e8009e15de002780188009e007a002780138010e08320043820d8010e0a22004384ae8010e0a26004380ea8010e03ae004381ca8010e0946004380868010e014e0043850f8010e0c3a0043813d8010e0236004382878010e0ba2004381c78010e107a0043805a8010e01b6004380428010e09860698801ec060c007b03ff001ec1054007b051d001ec128c007b0aa1001ec1cb4007b0aa5001ec0294007b0857001ec21640cdd0027853c8009e0702002781c28009e0da2002781c48009e029a002780c18009e0066002785508009e0e5a002782888009e0356002780238009e090200278013800f60fc6003d803981aba00670a790019c0e04006703850019c1b44006703890019c0534006704c90019c0754006701d70019c076c006703950019c128c006700a70019c287c006708ef0019c09ec006705d10019c02bc006700db0019c127c00670a990348400c60b8e00318290800c608920031841f800c607c60031821c800c6088a00318223800c60b72003180b2800c615c20031853c800c6081e003182cf800c6073e00318226800c6073600318016800c60306003182af800c61182003181c0800c6070a00318368800c60712003180a6800c6099200318204800c6023a003180d7800c6082e0031810b800c60062003381f8800ce082a0033828f800ce13ee003380ec800ce1332003384cb800ce039e0033813d800ce0ba20033807d800ce092e003382f8800ce034e00338289800ce021a0033809380d42006303810018c0e14006306d10018c1324006302170018c105c006301af0018c183c006303890018c0534006301830018c111c006303e30018c00c40067051d0019c00cc007b0065001ec127c007b0691001ec05ec007b0291001ec012c007b0295001ec0144007b05db001ec1a64007b0a2f001ec0674007b051f001ec19ac007b0121001ec0d14007b0425001ec006c007b0429001ec1b8c0d8100338264800ce042e0033820b800ce035e003380c1800ce0abe00338307800ce07120033829b800ce06ca003380e7800ce03a2003380e6800ce06ce00338287800ce132a0033804e800ce107a00338025800ce0b52003382eb800ce01ae078c8018c1324006302170018c105c006301af0018c060c006303890018c14dc006300430018c1f3c0063009d0018c019406cd002d81c0800b6070a002d82d6800b61312002d851b800b60a4a002d84e9800b602fa002d81fb800b6149e002d8547800b61302002d831d800b60a3a002d8303800b60a22002d837f800b60a26002d82b3800b60a96002d80bf800b607f6002d832f800b605ea002d81a2800b60c3a002d800d800b600b6002d8018800b602ea002d835c800b600ea06aa8011c004c004700210011c103c004704090011c1134004705c70011c111c004704390011c0f8c0047005d0011c000c004701650011c1484004700170011c09bc004700230016c1b6c005b06dd0016c24cc005b0acb0016c2b9c005b02f90016c0bdc005b02f30016c01f4005b007f0016c04fc005b01410016c0e2c005b06d10016c25e4005b097b0016c14ec005b03850016c064c005b019f0016c13ac005b03e50016c0e04005b0aed0016c157c005b0acd0016c13a4005b092f0016c16cc005b04410016c0064005b037d0016c1694005b08c10016c1f2c005b008d0016c023c005b03950016c1b4c005b014b0016c046c0c39002380098008e0042002382048008e0892002382268008e0b8e0023821c8008e07c60023802e8008e00060023800b8008e0046002d8019800b60022002d81c4800b60992002d829b800b6009e002d8034800b612fe002d8278800b60e5a002d84fe800b6154e002d81b3800b613ee002d81f4817aa0023047d0008c1184002301830008c157c002303e70008c00640023026f0008c148400230aef0008c1b44002303850008c0e04002304e90008c28ec0023092f0008c0df4002305a50008c2304002307cb0008c0044005b002d001ec014c007b008f001ec1b4c007b0aa1001ec24ac007b0963001ec247c007b0543001ec127c007b06c1001ec012c007b017b001ec006c007b035f001ec021c007b06d5001ec00f400e309a90038c1c7c00e304430038c1274132d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d84f38299a004300170010c000c004302d30010c0b54004309a90010c0b5c004300130010c265c004300970010c0f94004309eb0010c09ec0043050f0010c16c40043037d0010c2984004302a30010c0a8400430aef0010c0e5c004305330010c0e040043009b0010c0e14004307130010c1b44004304410010c13240043083d0010c003400430a370010c1014004304670010c1034004303950010c0874004305070010c054c004300ab0010c20a4004300fb0010c03f40043084f0010c0adc0d31000d804b8003607ca000d805f80036001a0021835280086007e00218069800860d160021819c81a62002700030009c005c00270aef0009c004c004300230010c0084005b00270016c02dc00c1) (ReplayFast.packedGroup 2 0x6309f50018c16b4006309eb0018c09ec00630a610018c0a9c006302a50018c2844006309910018c270c006301750018c2184006309790018c16bc006303950018c110c006300c30018c00b4006306d10018c144c006305670018c1444006304c90018c0e3c006308290018c039c006300f7035d400b6070a))))
def a18 : List (Nat × Nat) := [(1,0x800320044020), (6,0x80038813c0920290130090040011), (8,0xce4100078038019e0be05c027c130090043820409e02f0110080024011), (9,0x2000f10678320040011), (16,0x40019e0c804f00b8040011), (17,0x100078833c1900a9), (19,0x2000f1067832013e086), (22,0x31004001fc0cf05f027011c08602780b8046011), (24,0x80033c17c0a004f82180e204f017008c03c011), (25,0x3f81e00e004e024010007e028013c07c030017808804001d00c804001c00b)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b83868006e1146001b82c3822f20027043b0009c27ac0027027b0009c1374002706d10009c0e140027056f0009c11940027004d0009c2b6c002700350009c0d74002704450009c224c002708850009c22340cdd000b80018002e13d6000b813d8002e0a1e000b81698002e05aa000b84d48002e14c2000b816b8002e054e000b81518002e002e000b85778002e0026000b84cb8002e07ca000b804b8002e0036000b800c8002e018e000b83ae8002e00a6000b80368002e015e000b806b8002e01e6000b82498002e0d16000b80108002e0016002b80c5800ae0872002b8201800ae0816002b821e800ae072a002b8221800ae0f42002b81c5800ae107a002b829b800ae0da6002b836a800ae1052002b854a800ae0a32002b81b4800ae058e002b8526800ae108203668005c0064001703e50005c031c0017075d0005c035c001709eb0005c09ec0017050f0005c22740017012f0005c0024001703890005c20f4001705370005c1e840017044101b34002613ea000980b38002602d20009800c8002607ca00098063800260eba0009806b8002614c2000982d8800260da2000981c2800260702000982608002606fe00098005800260da6000984c8800261542000982298002607c60009822380026089a000981ca80026125e000983bf800260e8a00098004800ae033a002b80d0800ae0706002b8281800ae0cde002b83a7800ae111e002b8095825ea001705b10005c27d4001704c10005c0604001703810005c16cc0017037f0005c04bc001700190005c0f94001700c70005c1d74001700d70005c02bc001700730005c025c00170a610005c0b54001702d10005c0a9c0017027d0005c0a94001704190005c1204001704b70005c1af4001701750005c00ac001701ab0005c270c0017072d0005c1134001703950005c24bc001707450005c038c001706030005c002c005b073f0016c094c07990021800b8008600360021800c800860006002181698008605aa002184d48008605ae0021800980086132e002181f280086012e00218063800860eba00218029800860d160021806b8008613d60021813d800860a1e002182d88008606fa002184ca8008615de002181cb800860702002181c2800860da2002181c480086107a0021829b800860f420021854b800860882002181048008614be071c800dc005c00370003000dc0b4c003702d5000dc26a4003702d7000dc004c00370997000dc025c003703e5000dc27ac0037027b000dc143c00370a61000dc0a9c003702a3000dc00840037001b0016c062c005b04390016c10ec005b04030016c102c005b043d0016c0e1c005b02470016c0914005b03950016c1b44005b04430016c030c005b04c90016c20f4005b08290016c17bc005b00f50016c03ec005b00fd0016c2a54005b06990016c0934005b02b70016c2934005b084f01254006e0042001b82d68006e1312001b80018006e05a6001b816a8006e1352001b816b8006e0026001b84cb8006e07ca001b84f58006e04f6001b82878006e14c2001b81538006e0546001b81508006e002e001b85778006e13ea001b80978006e005a001b80188006e0712001b841e8006e0a6e001b81b38006e0882001b80068006e146e001b81bf8006e0b66001b800d800fe072a003f84bf800fe09e2003f8550800fe155a003f8396800fe034e003f801e800fe13f2003f847b800fe0c3a003f855d800fe125e003f80b8800fe0a22003f8289800fe0ace003f8350800fe0902003f821081bb2007b030f04334006e15de001b80108006e13ea001b800b8006e0006001b81508006e0546001b81698006e05aa001b84d48006e05ae001b80098006e132e001b84f58006e04f6001b82878006e07ca001b80188006e107a001b80978006e0712001b829b8006e06ce001b82208006e001a001b851b8006e0b66001b81bf8006e0992001b80168006e012e001b81688006e054e001b80618006e0bde001b84da8006e0fbe001b83ff8006e12b6001b81218006e0d1a001b81c38006e0482001b80b48006e08f6001b801e8006e088a001b82268006e125e001b80508006e0162001b806d8006e0f66001b80d08006e0ce2001b80908006e0a2a001b82128006e0036003f821481aaa007b037f001ec16b4007b0989001ec2844007b034b001ec144c007b0171001ec041c007b08050497400c613ea003182d8800c6054e00318151800c6054200318152800c60da2003181c2800c6070e003184c0800c6003e003180d9800c613c2003184f1800c60daa00318369800c614ce00318260800c6070600318231800c609e2003182a8800c607ea003180d3800c600d603308016c0084005b012f0016c2bbc005b09f50016c000c005b02d30016c0b54005b09a90016c0b5c005b00130016c265c005b016d0016c27ac005b027b0016c143c005b02a30016c0a84005b00170016c00c4005b03e30016c111c005b044d0016c18bc005b002d001ec1b44007b0389001ec20f4007b0537001ec0d9c007b0441001ec0034007b003d001fc25fc007f04f1001fc251c007f0aad001fc1d34007f015b001fc055c007f08cd001fc188c007f0627001fc14940a05003d8001800f613d6003d813d800f60a1e003d800b800f60042003d8577800f613ea003d8169800f605aa003d84d4800f605ae003d8009800f6132e003d8018800f6088e003d8016800f60da2003d841e800f6025e003d81c4800f60a6e003d81b3800f60542003d8151800f60882003d8006800f6146e003d81bf800f6089a003d8497800f6013e003d8005800f60b66003d8264800f602da003d8317800f6088a003d81f1800f6114a003d82d6800f6012e003d81f2800f614c2003d8168800f6072a003d8061800f60bde003d84da800f60142003d83f2800f612b6003d807d800f60f0e003d8292800f60486003d8120800f6033a003d8064800f6117a003d8281800f60a22003d84bd800f61052003d809480912005b05ad0016c0e1c005b002d001ec2604007b04f1001ec2aec0e59) (ReplayFast.packedGroup 4 0x2a50015c2984005703950015c1dec005700530015c0b4c005702d50015c26a4005702d70015c24cc0057038b0015c0084005700290015c265c005700970015c1a2c005701670015c035c005707450015c06840057077f0015c0674005704430015c0dec005704090015c25f4005700f30015c018c005704170015c0334005706db0015c1b740057007d0015c0a9c005702a10015c0304005708a90015c22b4005708ab0015c22640057034d0015c1d4c005709790015c1c34005703910015c214c005703210015c0c740057031b0015c1464005706370015c1984005703a50015c0b2c005702c70015c0b24005701ab0015c0de4005709430015c1e7c005703b30015c0d7c005700890015c0dd4005703bf0015c0ef40057002b0016c0f7c005b04570016c0424005b0a5d0016c18a4005b01130016c042c005b07c10016c051c06d1002b81b8800ae0546002b81d4800ae075a002b8153800ae0542002b8152800ae076e002b81dc800ae0776002b81d7800ae0762002b8099800ae075603a28010c02bc004304170010c14dc0043027b0010c0d9c004300950010c02ac004305d50010c12a40a310013800d8004e01d20012800dc10ec003706dd000dc1b6c003704a5000dc0be400370141000dc23ec0037071704bd4004e0026001b821d8006e13d6001b813d8006e09ba001b83688006e070a001b836d8006e02da001b856d8006e112a001b81ae8006e1126001b84618006e08d6001b818d8006e12f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4a10015c004c005703870015c0f9c005700190015c24cc0057038b0015c1b6c00570a610015c0a94005703950015c1dec005700210015c25f4005704090015c1d8c005700170015c000c005709eb0015c09ec0057000b0015c1374005706d10015c2bbc005702810015c0e14005703810015c1284005700130015c0e1c005700190015c0f9c0057) (ReplayFast.packedGroup 1 0x15c005c005700030015c27ac0057027b0015c002c005704dd0015c1b4400570aef0015c0a04005703850015c0e040057))))
def a19 : List (Nat × Nat) := [(4,0xce410006782f813e071027813005e02300f004401a009), (5,0x1000678320040011), (9,0x8003381900af04f813c046011), (13,0x6702bc13e087), (16,0xe0469b09783f81c007f02780bc040011), (21,0x2000fe06402f8040011), (24,0x19c82000cf05f027c09e030017008c03c011), (30,0xfb05d0270136087)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9970009c0e5400270a4f0009c17040027021d0009c159c002702110009c086c0027042f0009c0fe4002701530009c141c002702090009c1204002708290009c10840de9000b80018002e13d6000b813d8002e05a6000b816a8002e1352000b85308002e05ae000b81688002e054e000b81518002e0542000b81408002e04fa000b81528002e002e000b844e8002e15de000b80058004e0db60013836e8004e12660013826e8004e00fa001381c58004e0da2001381c28004e0702001382508004e0026001981c3800660032002981f3800a60056002980c5800a6080600298205800a6087a00298349800a6072a00298369800a60daa00298031800a600da0029806b800a601d600298079800a6004200298066800a6152a00298014800b606d2002d84cb800b60886002d83a2800b609be002d80d0800b6079e002d8165800b6058e002d8164800b60e76002d84a1800b60e06002d81af800b610ea07108015c005c005700030015c27ac0057027b0015c002c005704dd0015c1b4400570aef0015c0a04005703850015c0e04005704a10015c004c005703870015c0f9c005700190015c24cc0057038b0015c14dc005706db0015c1b740057007d0015c22740057002b0016c2b44005b0acf0016c0bdc005b02f30016c04fc005b097b0016c2864005b09790016c0e44005b03670016c134c005b05190016c14d4005b00950016c068c005b01510016c0b1c005b02550016c1d74005b04410016c02bc0d11) (ReplayFast.packedGroup 3 0x2a10007c0a94001f06950007c015c001f00190007c0884001f09830007c008c001f07070007c11bc001f06390007c0864001f02090007c0674001f000f03524006601ae00198577800660b62001981be80066072e001981c080066070a001983688006607120019829b8006605ae001984ca800660886001981a0800660d320019807c80066017a0019838e8006604460019820382932002700170009c000c002709eb0009c09ec00270aef0009c16c40027037d0009c0e5c002703810009c0e14002706d10009c1374002704c90009c002c002705e70009c0b4c002702d50009c26a400270a610009c0b5c0027009b0009c2a1c00270aab0009c11a400270a690009c24ec002709390009c1c4c0027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4c90007c27ac001f027b0007c005c001f05ef0007c004c001f05330007c105c001f00cd0007c002c001f05e70007c1374001f05950007c143c001f083d0007c0a8c001f) (ReplayFast.packedGroup 0 0x1f05b10007c0df4001f03970007c0e04001f03850007c1b44001f))))
def a20 : List (Nat × Nat) := [(5,0x800320040011), (7,0x80032013c07f018008c04001e), (9,0x10006402bc13c020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s21 := by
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
  exact h21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1408 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1408 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1408 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1408 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1408 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1408 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1408 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1408 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1408 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1408 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1408 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1408 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1408 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1408 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1408 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1408 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1408 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1408 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1408 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1408 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1408 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1408 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1408 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1408 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1408 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1408 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1408 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1408 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1408 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1408 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1408 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1408 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1408 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1408 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1408 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1408 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1408 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 49, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1408 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<2417) : outRef i%2≠0 → outRef i/2<1408 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he19_28 : i<1792
    · by_cases he19_23 : i<1472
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
          · by_cases he26_27 : i<1728
            · have h := routePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := routePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
    · by_cases he28_33 : i<2112
      · by_cases he28_30 : i<1920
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
          · by_cases he36_37 : i<2368
            · have h := routePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := routePg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<2417 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<2417 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<2417 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<2417 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<2417 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<2417 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<2417 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<2417 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<2417 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<2417 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<2417 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<2417 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<2417 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<2417 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<2417 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<2417 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<2417 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<2417 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<2417 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<2417 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<2417 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<2417 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1408) : newAt i<2417 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
