import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xd4436f09c026f2eb026b2e98ba52d54b5446a860017f9182156053a28dd19d0cfc36a0adc26909a08fc23e48d321401ec05dc1bb21f007621745510c445330a6d144087025f185425b184461017641e0078417206ac56e06a41a715a4543076016f0d98255094c35e00ac02c000818d else 0x32a0aa72aa8ca732a8a6347691d347191bc46b91a4465d1874560c572850a112895148246095c25689632f5c9622584bd435d08a523648dd2e70b9b236cb9a35791d246d51ad461917945a4c4f1eb47a8463516e45086551a6c6a51a68bd01a84cc52f385e32e5cc9f2e50bc346b1185) else (if page < 3 then 0x172cf79399ce663dd0e643dccf72398cf6510c8e843b5cedf3b6ced93a94ea33a88ea10898e8e3a24e87395ce553950e5305ed1e347891e047751d547111be46c518a45b4ce22cdcb36477d1dc47511b04624b1e2c6ccdd2c24b0c332cb082c2ccca3334d7a47791db2ac4ab032ecaa8 else 0x3e350f23cacefe3118c452ef0ecd3b310b442bd0ae2e18e7639d509839d10914240afa2be4a9b2a64a55413c9b927049bc26e89483b84ee43b8cec4403cec33b0500c23288c83face7139c0ff139b8fed3fa872c1cbc72d19e4678182c60d3af8f9b3af0ebb3e64eba3e5cf9617385c9)) else (if page < 6 then (if page < 5 then 0x8681ca38f8e3838dce2938a0e273858e1441cd10741c910644251323828e0837d506043dd0f643e51294158dca36fcdc140d8d7f3600d8140910c8408902b431d0c635c0d6942b50ab40150aa448cd5a34a4d233494fc44360fb13edcfb0430cfb63ebd0c244050c13300f8c3e2d0a7 else 0xfa83e20f843d90f5c3d60f343b40ec83b10ec03ae0e903a30e8839e0e703950e503930e483910e3c38d3914e4138c4e183848df937c4dd8361cd7b35bcd6734cccde3338cbe32bcbd92e74b482c38ac528eca2d27ec96424088de22208651f0477f1a9861f15e454d123c3760b94273) else (if page < 7 then 0x2ed0d762214b6c358061e186cbb31870cc62ec4b6b15d8ca01450ca10b90bd22ea8ba90864b982d64254094424508ec19c0668186486121548449692410892224488a22246e91b606d71b546ce1b346c71b186c51930643190863d18f063718d8624188c622188459a165858515f057a else 0x1eb802400fcb142f190e9405501344b912c3fdd09e3fd8ff5427112444891253e88f9f3e851043e8110242d51003dfd09b3df50f34264f443ba0ee74310ee64300ee542cd0b23a58e9542a0e9442910a342510934280ebd3ab8ea73a90e7239a0e593958e5239708fe2404bb635e08ff))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x223c8cc253d20a25392094819205390d20447ace0e34b0c672e20a9d275c8cd00980330af10cd3f7d0cc3cb8fcf348453c14f41f90b382d00b3509f3d180563e4cf6e010033e3f541e5422086c3d040580fa4f393d089fc2a8885239ccf0f4211081405d04a271043d3f4cd1f15bc7a9 else 0x1e789c238d467731b4db60dc0db91ae0ca50c24cc12e1cd35346c6dd346801d006c014004801000388ee23bc8ed21c0609181c55f157855d0b202c707d41f4317cb4a2c3cab533a887935b458219fc67e1a005d117405d20de44a8376cd3834dce3f38bcc692ef9212484caff259920c) else (if page < 11 then 0x3efcfbe3f6504d41f0b032a9076034c4fdd413907e42391114449135444d1363f78a62177ca611780a9f17845da27849da3c74fa741610323f00d283e14fa93ef0f21416903344fd14041b51143f051371e44957254495423588d42c04d3037444663f310683f5d064419504b1d409f5 else 0x415404c28046de0d00f3139110272c9469038d0e3d0d14eec3bbcf231de4fd01cb87301a346952ae8ff940010573e2513e3c88f242884a203c98ffd40746831a287b81ee47ba1f00ffa4060f2540c50302a847bb2888abb2c88fac4130fae4080f823e0cf1a3c80fd63f60dd334b4dd0)) else (if page < 14 then (if page < 13 then 0x124c31d1e50d3e3ecc34638847cd2c189e42560c2d0d30e050c8843300a069c31990cf2814d3a09f805418089e638946a92c5cd022cd00851a80db51a20c55271503942182bf371d0e23714dc637dd0a1410068e1ac072630fce7b3f39082279ca1301809b728188e026f42be0ad8d39 else 0x355105b27a501a409508a36640523c5904419e8bbd083cef043b095f3cd81ee1e6032c0ca479b2e401e710b0eee1cd034441bcfa60d5030b43b4e9839f83254368d223b48fab2134b2d48683141798e8131a831e2c4c3500c8419b1e5c34a070c9493a64f633ba4d1d01fc06e3c70aa5) else (if page < 15 then 0x111c9cd3cf4f071d2d06e1c84ffb4200738267044810000530184dba10dc9681244f021f9c7e61ad86b71fa09b33c250dc40d0f3f43749b428c911521d0e4a41a8082020c9ea3a6c42f3bd03492d10abc1d94ed01dd4ec70798e4606745130d88e33322511d3ba87271a6043b10e8c68 else (if page < 16 then 0xc604881b647742610b8d2730a073f68a1a2cb03af1e84b423040c23306c7bd1ef0a021e8cc151c94ccf30e434e37acc2b0d347482aa50ee3e503533f1c7a23be90833c4cef21ce4ef13a08f1227250433bfcd7d4084f1111186b10e2c44b3c9cfbb11243a111283cb26bca263c50436 else 0x121e113048e1df44631c0c90335d50cb1c14b3b30390d505b44901eaced538f06f9326d0413f50cb032b0702329047f288c9c7)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470c8d8470cc531cd0af6470c9df470d1c3470d1c33764b420c6836319f05c1470d1c3470d1c31d347132d040011cd4ea61b1434831f86eb32647470db43e23204c9832683820f4ccb4325c476338865d3244c6f else 0x470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3145d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470cc5d00011c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3) else (if page < 3 then 0x470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3 else 0x470d1c32bad1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3)) else (if page < 6 then (if page < 5 then 0x470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c336391c3470d1c3470d1c3470d1c3470d1c3470d1c3 else 0x470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3) else (if page < 7 then 0x470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3 else 0x470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3 else 0x470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3) else (if page < 11 then 0x470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c31da51c3470d1c3470d1c3470d1c3470d1c3 else 0x470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c333851c3)) else (if page < 14 then (if page < 13 then 0x470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3 else 0x470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3) else (if page < 15 then 0x470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3 else (if page < 16 then 0x470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3 else 0x11c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3470d1c3)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0xa701b80bc050027812808c00ecf027811c01fac09e04b005db027812c017ac0b604f025cf026812c017ac09e04d025db02781340979c09e049023d7027812408f3b097ce817407a01f00f007603200d4e817407a01f00f007602a00d4dc23f3605b01d807c03801b809802d3405a01d007803801a80c8029d80dc06a0339784b65c0ae03700f806002f015003af015809c01f2c05601b007803001680a8019ac07602b005eb01780ac017ac07602f015eb01780b4057c40d2031014ca015006801c00c00520260124a015006801c00c005202600449814c06601b00b804e0220036701b809c00f9c05e029013c9014806401a00b004a0220026a02d01480963c09e02f00f804001f00d005a3c09e02f00f804001f00d003a3809c02e00f004001d00d00523809c02e00f004001d00d00323610d8d02680b401e00e006c02400ab603b00d802ed80ec03e01bb601d00d802ed807c03a01bec03e01d00de102c80840331804c016004001900b00500111804c016007002000c80500111604b015806c01800b804800d5c06e017003d701b807c02f5c03e017003d700c805c00f5c03e01900bea01d00c80562009002800c004001100700221c08e017007802000f005001a780bc03e00f9e02f007802e7807c01e00b9e01f008803e1808c026007002000d00500121808c02600b002000d0050012100880140060020009003001248064012007,0x102c0fc80f990f6b0f3d0f0f0ee10eb30e850e570e290e130daf0d4b0d350cd10c6d0c400c2a0bc60b990b350b070ad90aab0a7d0a4f09eb0987092308f508c70863083607d2076e070a06a60690062c05fe05d005a205740547051904b5045103ed03bf039103630335030702da0276021201e401b60188015a00f60092002e0000) else (0x3f81dc0ce057f207702b80dfc81dc0ce037f2077033815ff81e40ee057fa07903a80d6e2161b8853ee2141b884dee212fb884b6e2129b8847ee2111b803c010007103701b00d0050b803c010007103701b00a0030b803c010007103701a00a0030e206d03480c6da10db603b00f806d035019009802cfa06d02680b7881b409a02dfa07103680b7e81c40da04dfa06d03580b7881b40d602de206d0358137e81c40da06bb403a00f00690330190090028e206902480a7c81c40d2029f20710348127c81a40ce049e206903380a7881a40ce049f2071034819ec214fb084d6c212fb0847ec211db08466c00e004001840bc05c02c0142c00e004001840bc05c0280082c00e004001840bc0580280082ba127ae846eba109ae03700f805d02d015009801cfa05d0268077e81840ba01dc205d0268077e81840ba04dc205d02d8077e81840ba05bc205d02d813708164092019f206102c8127c81840b2057c205902b81270814409e04da784be9e11f,0xb6e0b400b120ae40ab60a880a5a0a440a2e0a180a0209ec09d609c009aa0994093008cc0868083a082407c0079207640736070806da06ac067e065005ec05be059005620534050604d804aa0494047e04680452043c042603c2035e02fa02e402ce02b80254022601f801ca019c016e0140011200e400b60088005a002c00160000)) else (if page < 3 then (0x6c02e014009904b0220031ae0b704f825f5c13e097043db827c12e087d705b826412f6e09904b821f5c13e09904bdb827c1320979f04c825c10f6a09d04c8257401600a00488238110010a104882341134209d04882373415a09d046e682b412208dcd04e824411b5a09d046822f3412208d045d6824411a08b9d0488234117940aa04d023811808b0056482a4132089c90548244113920990488226a4132089043e48244112087a9048822410f32091044821f1814c096047022010e006bf85f6fe179bf85c6fe161bf853efe13bbf84defe12fbf847efe119bf03f810007f03d01d80dc05ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe85c6fa161be853efa12fbe847ef80fc04001f40f407403600f2f80fc04001f40f406c02e00f3e81ec0ea05dfe07b02d80eff81ec0d603bfe07b035816fe81ec0b603bfa07b03580efe81ec0d605bfe07d03d816ff81f40f606bbc85c6f2161bc03e010007903b01a00b0038bc03e010007903a01a00b0038f20750348167f81dc0ae037,0xc1b0bc50b960b670b380b090ada0aab0a7c0a4d0a1e09c80999096a093b090c08dd08ae087f0850082107cb079c076d073e070f06e006b10682062c0616060005ea05d405be05a80592057c0566055004ec04880424040e03f803e203cc03b6035202ee02c0029202640236020801da01ac017e0150013a012400c0005c002e0000) else (0xe106c835c133f20e106c835f4419e0cd048f703781a00cf065031811dde0cf063813f7c19e0c7027f603701a00cd0650230099d60cf065822f6c19e0cb045f5836c19e0cbeb0678334197b60cf066832fa01b00d00648318110048e7067831c10fae0cf063821f9c1ae0cf063e7832418e087e7067832418fae0cf064831fe817c0bc05d82c813403afa05f02f01760aa04d00ebd817c0b805b82c814c036f605f02e016e0a604b00dbd01780b805a8290128034bb05b82d4167dc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177702f815e0aa053023805dd80bc05802b415408c0167682b414a08ded05882b411bda0ad0558237ac15e0ab045f582ec15e0abbb05782ac117760ad055822fac15e0ad055f402e01600a90530290051d00b805802a414c0880147482c41520a7e705b829c10fce0af053821f9c16e0af053f382a414e087e705b82a414fce0af054829f7814009f04d025811c01ede05f028013e096047007b7817c09f04d025811c01edc05e028013a09a0460073701780a004e825011801cba04f0270136092045006b6817409c04d824811401adb05d826c117b60bb04f826f6c13e09b045dd827c13608bdb05d8274137b609d04d822f6c13e09d04ddd827c13a09bd805c028013209604a00636017009904b0250110018,0xf680f390f0a0edb0e850e560e270dd10da20d730d440d150ce60c900c610c320c030bd40ba50b760b200aca0a740a1e09c80999094308ed0897084107eb07bc078d075e072f070006d106a20673061d05c705980569053a050b04dc04ad047e042803d2037c032602d0027a022401f501c6019701680139010a00db00ac00560000))) else (if page < 6 then (if page < 5 then (0x89004c3801e000ff07d03d81dc0de03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fd0007e83e81e80dc05e01f2000fd07d03b01b80bc03e4001fa0f4076037017807cfe07e03ec1e40ea05d01ebf01f60f2075036817407aff07d836c177fe0fb075836ff41f60db05dfe83ec1d60dbff07e83ec1b7fe0fd07d83ae000f907b03d01d00b803c4001f20f60740360170078fe07b83c81cc0d605b01dbfc1ee0e705bff83dc1ce0d7f907b839c1affe0f907b835ffc1f20f7073fe83e41ea0b58003c41dc0ec07403400e1e20ee07603a01a00b00384001e20ee0760340160070ef073833c15fe00ed07503901980ac0367e03b41d40e406602b00d9f80f007683901980ac0367e83b419a0adfd07883b419bda0eb06682b7f41da0eb056fe83b41d60cdf107683ac19bf40ee07603ac1940aa0357c03a41cc0e406402a00d1f20f10748327e41d20e7064f883a41ce0a9f1074839c193f20f1074839fd81dc0e8073831814c0668003841bc0dc06c03400c1c20de06e03601a00a00304001c20de06c0340140060df06d833c13ffe0df06d833ff41ba0cd04efe83841ba09de106e833413bfa0e106e8337f41ba0db04eee836c19a09dfd06e836c19bfa0e106e836f841ba0db066fd03781b80db06502680b5f20d90648267841b20c904cfc83841b20c9,0xf400f2b0f160ebf0e680e110dba0d630d0c0cb60c600c310c020bd30ba40b750b460aef0a980a420a1309e409b509860957092808d1087b082407f5079f074906f306c4069506660637060805d90583052d04fe04cf04a00471044203ec0395033f02e802b9028a025b022c01fd01ce019f01700141011200e3008d005e002f0000) else (0x1740b604800e806c010ba057024007402e0085b02b81200360170042e815809001d00b00216c0ac04800d8058010ae056024005c02c0085702a012002e0140042e813c09001d00780216c09e04800d803c010ae04f024005c01e00856027812002c00f0042a013c09001400780217409c04800e8038010b604e024006c01c00857027012002e00e0042a013809001400700213c09c0480078038010ba04c02400740180085b026012003600c0042b813009001700600215809804800b0030010a804c02400500180084f026012001e00c00427013009000e006002101040ff81fff40fbf607bf903cfb81dfd40ebe2071ed036f581afa40d3ce067e1030ee81776c0b7b2059d702be68137240937e03fbb01ddc80e6cc06762031af017d680b6ac05752029a7013d28096840433e01f9d00ecd806e5c02f2a01591008c7803e3401b1600b,0xa2109d8098f094608fd08b4086b082207d90790074706fe06b5066c062305da0591054804ff04b6046d042403db039203490333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 7 then (0x6d035812fd81b40d7a40ce027d2067023f7034819fd816c0376c09601bf605b025dd02d806fd81740b7740b604bee057023d902b805fb81640af6c0276c0afb409a00dda05d026ed026812ee8134097a4092009d2059024d9024811eb007802f600f005cb006802fc01a00b9c01e007b803c00fe009003f02377eb034ee7232fdd02d815c03a01b00bae815c0ac01d00b8059740ae05400e805c028b605702a006c02e0145d02b015003a01600a2b81580a801700b0051740b604f00e806c01eba057027807402e00f5b02b813c036017007ad015c09e01a00b803d740ac04f00e805801eae056027805c02c00f5b02a013c036014007ab815009e01700a003d580a804f00b005001eba05b027007403600e5d02b813803a0170072d815c09c01b00b8039740ac04e00e805801cae056027005c02c00e5702a013802e0140072b015009c01600a00397409e04e00e803c01cae04f027005c01e00e56027813802c00f0072a013c09c01400780395c0ac04c00b8058018ae054026005c02800c57027813002e00f0062a013809801400700313c09c04c0078038018,0xcd70cb60c950c740c530c320c110bf00bcf0bae0b8d0b6c0b4b0b2a0b090af50ae10ac00a9f0a7e0a5d0a3c0a1b09fa09da09bb099a097c095c093d091f090708ef08d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0xb002000c205e02e01400415500140060024b815c072037019007c03b01b80c005e02200900380097c07e02000fa07a038816c09a03cb803c010007d03881b80d004f026fe03e01ea0f20720353ec1d60abed07582afec1da0ebef07683afdc1ce0a7f7073831fbc1ce0a7e9073829fa41ce0c7f7074839fbc1d20e7eb073fd836c137b60cb04def836c137f60df06dee836c137f60dd06dee836c197be0dd06dfb835c12fee0d7063ec835c12fee0d906bec835c18fe40da06b0350125da0cd046ee833411bda0dd066e8833411bda0d1066e6832c11bda0cd065ee8334197d20c9044ec8324113d20d9064e88324113d20d1064ec8344193d20c9063ec832418f9a0c9ab04d822e6c11e08bab046822e6c11a08bc7053821e9c12e087a7044821e5c1120878f044821e2c10fac09602bf606b015fb035812fd81bc0d7b40d602b,0xa0809b1097f08cd085c07eb07a20780075e073c071a06f806d606b406920670064e062c061705f505d305b1058f056d054b0529050704e504c304a1047f045d042103ff03dd03bb0399037703550333031102ef02cd02ab0289026702450223020101ec01ca01a8018601640142012000fe00dc00ba00a500840063004200210000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x17441580a801600a2fd1744150028ba60ac0165fa2e9dfa2e882b00597e0ba36a0b03698aff35c2000809ac4afdc8697dac1f0078dde0e00306b106b03500ac054cbe0c802462305b00dafd82b805d74c150028aa80860030012aa02280140049601ec0d603c01800b4019e20e406a034419f580a8052f203841a80d1067f203501a20cf048c001c80e106f03701a80cf0504001c80e106f03701a80cf05001835013809804a8248029a80b404c0254124014c805402601120860046602b013808d04500333015809c0480234019980ac048023411400ce406a0330191f20f207203841ba0d906a024aaa013c03e00f00275836c17c0bc05d82a8135ec0be05c02dc14c096aa814e03701780ae050027807c0360170070013c015c08003881b80d805001f00c005e02a0074001e20e106e035c1411802b80e006a02000e80640110007f83e81dc0de05f7302000fe06e034019c0bc05701f009bc81c20df06a033c12555009e02f0078012d012003400879037c1a80cf04f824bfc1e40df06a033c125f008003c81d80e206e02c0124070030bf03f810007f037015c09e03e01bdf41f00a804001e40e806802480e006002901273833c17c0b0057821f7c19e08f8003fc1fa0eb06f033c17d0007f83ac1bc0db06782fbc01da0ea07203301590007883b81d00d00584001e20eb06802f81600af04700bb3c19a0b0050027412208e0084001c20de06c03401410007083781b60d006682800c1fc08003f81b80c205e02b814007c02000bd8010006102f01600a0020,0x11a9116a1138111310fb10c910b110991081105c1044102d10080fe30fa40f7f0f5a0f350f100ede0eac0e550e190df70dbb0d7f0d1b0caa0c610c180bcf0b860b3d0af40ac50a620a2309cd098408ea0853080907a5075b06de06950656062705de0595051804a7040f03c603a4034d02f602ad026301f2018f014500e100570000) else (0x2c007d03081700b60500278083b81760af056823805dfe0fa078837819e0be03f6e027413409404600735883cc0a90007883ac1c80d406783341600709e04b007c001e20ee07603901a80cf05801c2e8027804401eed674238183c41d20e403f81dc0c80578f017807c02000f805801dfa0de06e036c1940bb04f816bc41ce0d8068033c19208802474238183900d40660324001fa0f207203841bc0d005002480c1dc0de05f02c015e0a004f823805c01e8003f41e40e407083781a00cc05002480c1690110048014006002574044012005001800925011004801400600245c04401200500180090f011004801400600242404401200500180097107501e80dc06c03581280557d07501e80dc06c03581280556107501e80dc06c03581280557107301d80dc068033811804d7d06d01e80bc05c02d81280356106d01e80bc05c02d81280357106b01d80bc05802b811802d6106b01d80bc05802b811802d4f06b01d80bc05802b811802d7106601b00b805002681280196106601b00b805002681280197106401a00b005002481180116106401a00b005002481180111188120d00284081ee832818c04a0237b839d05f02f007c03ce706e60b801c48422383780bda5029804d2b890a0e80345aa2bf827013001c00c5aa2c082700396a0afe09c00e5a604e0072d51604130018b5057f04c0062d30260031600aaa09204800480215f8aaa09200974307901cba11c0c1d40e40350193a11c0c1cc0e40330193b583f80fddac1f807cd620da06a01680a997c19804cd3865fd34673c460ba01d5f905a02b806802ec445fb,0x125a11f611ad1157110e10e9107810570fe60fb40f340edd0e7a0e170dcb0d4d0cd00c450bfb0bb10b670b1d0ad30a890a2509c1095d08f90895083107cd0769070506a1063d05d90575054304f704ac047b0449042503f303a703750343031e02ec02ba02950249021701f201a6015a0135011000d100ac0094007c005700180000)) else (if page < 11 then (0x17e0b704fdf82bc13f7e0a1bf058df82f7f80fc077fc07e037fe03f00fc081fc0c301050c041630105ec0417f010788386020f9070c041f20f18083f41c30107e83c7d017e0b50590292f80fc04001f40f407903600d7901a8066f00f804001f40f207602c00d7901b8067c80e406fe4072019c202100cff01f80bf880c405f4209d048d0827c13b7e0bb05bdf82ec15f7e0bb04ff083781b00d0058818384142099e105082778414209fe10508247fc17e0b7ff05f82be020ff07cc041fe0fdff05f82ee020ff070ff82fc13f0107f83c68008001f00f00700300107d01e80b7101780b7880c405bc80dc053c4062029fa03d01dc081f40c30207d038c201f008c0017c0bc05c02c01410105cdc8286f41737e0b9b9058e1010807fb585f81fc07603701840bc02f,0x941091f08fd08e808d308be089d087c085b08390823080d07f707e107be079b07780755073206f606920672060e05ee05cd05ac058b056a05490527050504e304c1049f04560434041203f003ce03ac038a03670344032202ff02dd02ba026302420222020101e101c0019f017d015b013b00f100db00c600b1009c008700660000) else (0x4001fa0f9076037016b55025c07f03380c005e02d0070012e00f003f81c40ce05002480c3c41bc0cf057828013e08e017007a5c07f03700c005e02a0074001c20de06c033c123dac1fc0f8040fe83e81d60e106d82b6fc0fe03f81d80dc05e01ef802000fa07a03881b80d605c02800c003bfe0fa077039c1bc0b703f7f83e81ec0ee06f01fa5c0ae03701ac07c02f016803b4015a09d048823bb817c0af053024411ddc0cf05f02bc154091bf01fc0ec06e030817803ffe0e407083701a80cf05070833c13e09a04b023803dc20cf05f027c12c08e00f7a02d00efd01e8077d01cd882b4153f20b9054fc82e416ff20b904cc041fa0f9b10548246c415a091f4063c80c7c4162091f105882a7c41620ad8403e01dc202100ee2021e4043e808604043620af054d882bc15b620af048df82dc15fe20b1057fe03b01bfe021fc063f80e7f01ede82d413b7a0b1fd05e8277f417a0ada104e82668413e099a104c82468413e091b1050de8286040fe071810388186040f2071,0xbbf0b750b020a9e0a2e09d7098d095b091208bb083107db0792072e06f206a90660060905b3055d050704e704c604b30491046f044d042b040803e603c403b1039e037c035a0338031802f702e402d102be02a9028702650243022101ff01df01cc01b901a601930171015c013a011800f600d400b20090007b0066004400220000))) else (if page < 14 then (if page < 13 then (0x174013c01e0094780bc05b01d808003e00ee060fc07903c01c808003081780a004f02680c0041da8e060f20720192000f207203841b60d40678276000e206e035814009a03e01d80c005e00e8003f41e20eb06e036c13a07c9c02b01340457e07f02000fe06e02f016c077d08e065540b805381c8080038817809e04d02500bee007f038813c09a02de8470307201c40de064027f4238185c029c0e404001c40bc05002781340940300074001f20f60688324170078b083f810007f03701780b602000f803b4019e0b004f8244110010aa80f003f81c40d805e028013c09402f0038012c008003081780b805000eeb106a01680ac054ef068833f8185c01fc0f007202000e206c032014009e030e060f207803900e00648802400e2050010004401c00cb00092048013c03e0120078013f810007f03d01b80bc05c02d812807c01abf03f810007f03d017809e02f8003f41f40ec06e02ec0f969c17409e01d008803d7c07e01f40f4071036017007900070837019e09f0380182fc0fe04001fc0f206702f00faaa05f829c12e07f01fc0ce05e028013c09402f00276b0be03f00fe06c02e016c03b0007883b01a00cf05781c2c007f030813c09a02000edf82e00fe07802000fe07103701b00ce05e0284001fe0f207583781ac0d406782bc11c02e8003c41dc0e806802be000ff07883ac1bc0db05f4001c40dc06b02e013c09a0300064001f80f1075039c1c80d406783300e10007f83f41dc0e407083781b60d08003fc1e40f1075039c1c80d606a033c1980708003fc1e20ea07403901b60d406783300e10007f83ac1c20db06b035019e0768003fc1e20eb06f036c1ac0d40678326000f907883b81c80d40678324161dac1fc076037018409e04d0178076e803c81b60d406782f814008e045808803de40d406782f814009f04d024811c01ed0067832418e0b0050024409fa00bd048822c1110007203841ae0d406783241410007f83ac1b60cf05f76b0bf03f80ec06e030813c05fd042e00f207802000e406e03401400615f81200100027582bc14c0a104700bba11c0c2e00f007202000e206c032014009e03097033c09e04b01f00c005e02af107583401600af053023805de008003881b80d805c02801340940300067f038814009e04d01e00c005a02a0066ed08003f01e40d4068033c16008103f81c80e0064,0x1ac91a971a401999195a18f6186c180817d9177516ce1684162b1577152014a2144c13b2135b131c12fa1260121411b0114a10c0105c10050fb90f550efe0e9a0df30d8d0d360cdf0c470bbc0b720b1b0aab0a2d09bc09240899082807aa073906c6063905bc0559051d04b9046f040903890357030e0274021001ad012300a70000) else (0x197c0cb0007f83901ae0cf05bdf81fc08003f81e80c204f017c001e40f1072035019e0b0056c001e40f107683901a80cf056f203841b60cf06682ffa083c81d80d406782fc0e4070ed674237698881e40e406a033c1900bf049024410007f03881900b0057027812403c0120078012000f207083701a80cf0490247f41e20e406b833c16174013809200e7603901b80d4067833419409d0488133c00e206e03081780a00490180080013920c705f824411dbb0d360d4b803c010007d03881b80a002dd4050827c12a0929402a00d003501800b40520088f83f810007f03701840ae05001f0082e208003701840ae050027813404000ef003881b80d806102b814009e04d01800bc04000eb001f40c205e0280134041840a2049f006783200e206e03401840b004f02480c0040008d0067833013e09c04882381140880086803241520a0048823bc81ac0d406782ec14009f047007a5c0ae03700ec05e02d0077f83c41bc0db06782ee000ff07e03c41dc0e006f03741a80d004e5380dc06902f013c0940490074780ae03e010007c03200eddc6b106a66027012008d0456802fc12208e0447f01fc0e206102f015c0a004f01f007c01dde0df067c001c20db06c0340140060dc05d828013a09a0467203841bc0d4067833416209de060f2011df81fc07f03d01c40bc04f01f740381c7813c05e01d807c03a00eb002000c2057028013c033d00b805802a4148088d6209302a53823c06e02f016c0a004f02300f804001f0075f01f808003e81ac0b804b01e74238185381c8071032017809e04d025011801d6103701780ae050027812807c02000f803be00f003dc410007f03701840bc05702800f80415c08003d81c40dc06b02800f805e00eae047003f603ac1760b00568230059980ac0480234115b80bc0500274134094f206a033c17c09f04b024812208e8003901c20de06d83501a00c70500182aa05380dc06b02f015c0a004f01780ac00955013c07f03b01b80c205e027808003e0160026f033c17c09f04d0247b585f81fc06b030815c09e037,0x178d1775172b16c7166315ff15b61550141a13b6136d133b12be1241120511e0117c114010dc105e0fe00f3c0ee50ec40e200da30d5a0cea0c930c4a0bbf0b5b0b040adf0aa30a6709dd09bb0964091b08b80893082f081707c00769072006fb066305ff056504da04bb043d03c0039f0349030d02c4025401d6014900af00660000)) else (if page < 15 then (0x7903901a80cf05f02c013e0920488042000ee07583841bc0db068033c1920af04900ba000f207383901c20db06a033c18c0af04967827c12408fd706782ec14009f00f4001fe0e406b833c1770007083581a00cf064827c134092043007a000f207883901a80cf06482c01530007f83a81c80de06b833c17d01079035019e09f04d024803d0007e03c81e20e406a033c1980be05782380e002ee406a033c1920ad0500248122010f1070834019e0c9049024409e010e406b833c12004f01d00b004401f009003c0095f81c20d0067832415a0920080012000fd07903c41c80d406782c00e101078833c1240910460042fd83c81c80cf05f02c011c03a01b00bae9155413c02200f004b3c124091047dd22d4808ae8169c045748b4e09e011007ad4827804401eb56022f2077039017c0af054824811c02ecf057824811fe40f1077839019fe40ef072033c15fe40ba05a02cc125fe0f2077839019fdc0eb05f02bc15209204700bbc81740b60598248065e40ea07303939816c0a8053821804d2408a0437f03ec1e40ea06d02eba11c0caa812e072019009e03e01d80c005e004e847032aa03c01c808003881b00c805002780f807602f00274238183900de06402780bf781b40a004f827012c092047022b4012208e04602200217609f04e825811d6107f02000fe06e033817806002f0075c00e206e036014007f7003881b80d805001cd8010006102b814008e01fe106782c012208e0465800e206102f01700a001ffa06d82f81780bb057822f5884601ac0d404c016007001f00c802320150090044821af007801f5883500b4013b00092048013c05e012007ff83d81d60de05581fb2f81572f8397901a80cf058028013a092048823bc81bc0d406782f813e09d049023803d6004001840bc0500268077c41c80d4067828013a0920488238021c80d406782bc14009d049024411c010d620e406a01fc0ee07203501900b4054,0x160f159214fa146f144013f713ad132212b1124d11e9114410d410640fcd0f5a0ee90e920e120dc60d970d720d4d0d0e0cdc0cc40c540c250be90bad0b710b350ad20a890a5a0a1109ef09a6090c084b07f20782073906fd067f063505eb0594054b04f4049e041e03e203c20390033702ee02d602be024e01d1017a00fd00800000) else (if page < 16 then (0x197c23c0e105702840ae02e010007c01d97c0a204f008f0307903901c20cf057028410007f035819009e02e00f5f810007f03d01b809e01fcbe17107f03841b20ae05082000d604f01765f0b883f81ce0e106c828410007a02b813c093e40e707203781a00cf05f02c015e09201765f07f03f00e206b02e013c06197c1fe0e106c833c1900a1cbe10007083781ba0cd05081c406197c2000fe07081c40ce05e028013c09203ecbe0cf05f027812002e016007802197c1fc07903881a80c005e028013c04197c2000fe06f034019a07903881b80ce06002f014009203fcbe0fe06481e40e206a03001780a004fcbe10107f01a80bc04fcbe071028813ff81e008003f81e40e206e03381780a0021cbe10107f03ac19e0cd037019c0c205e02b814004397c2e00f003f819c0a004901865f0b002000fa06102f013c04197c0c2051027e5f080836c19e09f045807afc17c07f03f010007f03e81e80dc06c02f01732f81fc0de04fcbe11107802000bc050027812806000ecbe073e8465f0800324140071036818009fd08cbe1700a702000e206902f014009e04a018003bc819e0b104f826803d7807c02000fe079034016006fabf40be05e02ec15409aa701ec0dc05b028013c08c00e8003fc1ec0ee067827ec007103081780b804f0107f83e81dc0cf05f02bc13e08e8003fc1ec0f2072037819e0bef1072035019e0c904e82481230007f83c81c80db06a034019e0c905f024811de40db06a033c17c0a004f827412401ef2072033c17c0af054824811de40e406782f81600af049024411c08d044f2035019e0c90580274124091f2072033c17c0af056824805d0007903c41d00e406a033c161e40f107203781a80cf065031811d0007903c41c80de06d835019e0cc05802380d90007903c41c80d4067832415bc80d4067832415e09d0490247901a80cf06482b413a0920488042e9169c1b60cf05f028011c08b011007b5c19e0be050027012001e00e0060021c80d706782f815e0a00488042000ff072035c1a80cf06302f81230007f83901ae0cf050027e000f207883901a80cf064828012409100879039019e0be05802b4138092048023805c01c00872035c19e0b00500264122010f2072033c17c0ac049024011c02e01600a0021888bf20f2072033c17c0ad047022c05d888ba20f2072033c17c0b004902380e2031ee07203781a80cf0650318124091e406a033c1600a00490244118010,0x1bb91b391b071a5319fc196f18d5184b17e5178c1719168c1619159914d81458140c13da135012a9124311dd11ab115210ba108810080ff00f7d0ed60e8d0e290e210dd80d740d2a0cd30c700c0c0ba90b110a940a3109a7094408e1087d080d0775071106ae063e05be054104de046d0416038b02e7028401ed016d00e000700000) else (0xe84703377997c1e00e4067833010007103201780a004f02680c004402000f80700240110070034012004cbe11004e004802397c2020e104001fc02397c0be01fcbe01e008e5f0b884041c20d704b02000f2071035817803d7441dc0b604700e806c02e01665f08003fc1b607103681af2f833b2f85f81b80d6067832813408003f81b80c001ecbe17e07083781ac0ca04d02000fe06e01f65f02765f07f83e41c20d7067e5f002e5f07880472f84001fe0f1070035c19209d048016c0a0020cc056024011e08dcbe10007b03c41b40d706681fafc0fe05b02b813c08003f81e80dc05e027807b2f84001c20cf066015b2f84001e20e106b033c19a0b08003a41c80e106f036c1a00a0cbe10007f83c41c2057cbe10007f83a417c057cbe0f106502f814009f047015c03d97c2c210007f03e01e207d030815f2f80c402397c1fc079030815c0a0031f207883901bc0cf057828412402e,0xab40964092508d908b4088f07f5078f0736071e068405f705df0593057b055604bc0480041a0382033602d0026c022001d4016100ee00c900700000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1053 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4638 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x4000000000000000800008000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010010000090000000000000000001000200104001a0000001000590066210
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4639 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4639 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4639 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4639 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4639 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4639 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4639 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4639 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4639 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4639 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4639 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4639 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4639 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4639 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4639 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4639 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 29, refAt (1024+i.val)<4639 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1053) : refAt i<4639 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4639, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1053) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4639, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1053
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49300fdc139403f703db00fdc0e2403f7076d00fdc182403f7023b00fdc1fcc03f703b900fdc07ec0783019b016f408ee061e023b8176808ee02c2019a807ec1f0401fb070f007ec122401fb0341007ec196c01fb0463007ec123401fb0583007ec021c01fb06a3007ec20a401fb04f7007ec107c01fb070d007ec1d0c01fb043d007ec208c01fb07cb007ec125c01fb06ff007ec1afc01fb0343007ec19a401fb0217007ec19e401fb023b007ec0e2401fb0585007ec182401fb0469007ec107401fb02c5007ec03f4078307bb01e0c1ed40783053101e0c14cc0659023b83e0808ee0e1a023b821e808ee1046023b83e5808ee0e1e023b8244808ee0682023b827b808ee092e023b837f808ee0d7e023b81a1808ee0cd2023b8004808ee1052023b8351808ee092a023b81e0808ee0c2a023b81df808ee0476060d82bc818360a62060d8293818360a56060d83c08183605d6060d8176818360d9202f082c2c1f040b0b070f02c2c12240b0b034102c2c1a8c0b0b082902c2c13dc0b0b041f02c2c1c340b0b074302c2c0b340b0b01e902c2c208c0b0b02bd02c2c0e240b0b073d02c2c18240b0b025102c2c1eec0b0b027b02c2c1ed40b0b03db02c2c15dc0b0b053102c2c0d8c0b0b030f02c2c0efc0335058383e08160e0e1e058382448160e0682058383518160e10520583827b8160e083e058383868160e087a0583835f8160e08ce058382288160e0412058382948160e0bba058383f78088a0b0307c102c0c03cc0b03014102c0c118c0b03070d02c0c10f40b03082302c0c1f2c0b03070f02c0c12240b03034102c0c13dc0b03049702c0c1bfc0b0306bf02c0c0d0c0b03066902c0c1f7c0b03021702c0c12340b03065b02c0c19e40b03049102c0c14440b0305a102c0c144c0b03046702c0c0a1c0b0302bd02c0c0e140b03073d02c0c04c40b0300f702c0c11a40b03056302c0c08240b0307c102c0c20a40b03070f02c0c12240b03034102c0c13dc0b0306a302c0c1afc0b03046702c0c109c0b03070d02c0c11440b03082302c0c11340b0307f501114144e010e04008288c1f040a23070d0288c1bfc0a23070f0288c12240a2303410288c13dc0a2306bf0288c0d0c0a2306790288c12440a2308230288c1f2c0a2304970288c19a40a2302170288c04bc0a23012d0288c0e140e0103c183e080f060e1a03c183e580f060e1e03c1824480f06068203c1827b80f06092e03c1835f80f06068603c1837f80f06092a03c1841480f06087a03c180f480f0608c603c1841180f060cd203c1810b80f060cf203c1835180f06059a03c183a180f06083e03c1813480f06046603c182f480f06053603c1816280f060c1203c181b180f060c2a03c1829780f06083a046881b1c1f0406c702ad01b1c002406c7082901b1c1c3406c7053101b1c149c06c7030f01b1c1ba405d9028783e080a1e0e1a028783e580a1e0e1e0287824480a1e06820287827b80a1e092e0287835f80a1e06860287837f80a1e092a0287823180a1e087a0287824680a1e10520287810480a1e0dea0287814380d8e0a5206148143c1f04050f08290143c1c3c050f04890143c0d04050f04f70143c1a8c050f04270143c1afc050f03430143c1f2c050f04970143c1bfc050f070d0143c1394050f00b90143c1254050f03dd0143c208c050f065b0143c01b4050f06690143c1f7c050f00090143c19e4050f04910143c1f84050f07010143c1fac050f06ef0143c1134050f04cb0143c15c4050f054b0143c14dc050f02970143c0bb4050f074b03064004e0f82001384118004e0f96001383878004e0912001381a08004e09ee0013824b8004e0dfe001383868004e0d7e001381a18004e0cd2001383ef8004e042e001381608004e0012001384148004e0cf2001383558004e0d46001383058004e0c220013805f8004e0172001381aa8004e08d2001382728004e018e001381bf8004e06fa001380658004e091e0013803f8004e0b92001381068004e027a0013805a8004e1056001382488004e025e001382a58004e0ff2001381548004e0b42001382008004e08ce001382138004e0dde001382268004e0a6e07e88004c1224001303410004c038c0013000900094038e0f8200e381b181c52001307c10004c1bfc0013070f0004c1224001303410004c13dc001306bf0004c0d0c0013070d0004c2074001306550004c085c001308310004c20cc001308230004c002401c707cb0071c125c01c706690071c1ff401c708050071c1aac01c700e30143c1f34050f060b0143c1844050f035b0143c0dfc050f048b0143c1394050f039f0143c02e408c5021783e08085e1052021783868085e0dfe021783878085e0912021781a08085e09ee0217835f8085e06860217833c8085e0d46021781678085e0a26021782c08085e0b06021782c28085e091e021782348085e08ce021782488085e08a2021782138085e0e86021784108085e0c5a03c08009c1f04002706ff0009c1c3c002704890009c0d04002704f70009c1afc002703430009c1c340027081d0009c1954002708290009c19e4002708370009c004c042f0513010bc160c042f0585010bc123c042f0467010bc1244042f02170143c14e40bb9001383e08004e106e001381438004e1046001383fe8004e100a001384188004e0a22001380048004e0026065384198194e0dfe065383878194e0912065381a08194e09ee0653835f8194e0686065383868194e103a0653832a8194e0f960653824b8194e0cd2065384148194e0cf2065383518194e0ca6083581cf820d608c608358373820d608ce08358213820d60a720835810a820d60bba08358225820d6106a04908329c1f040ca708370329c0a3c0ca702870329c208c0ca707fd0329c20140ca708310329c14440ca700090329c004c0ca706ff0329c1c3c0ca704890329c0d040ca704f70329c1afc0ca703430329c1c340ca7081d0329c19540ca70653041cc20cc10730829041cc207c107306af041cc1f2c10730497041cc20e40915) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xfd83f4803f605d200fd80cc803f6018600fd80b6803f60c2200fd8211803f601ce00fd801f8012a002707c10009c208c0027070f0009c1224002703410009c196c002704630009c01b40027070d0009c10f4002707cb0009c13dc002704970009c1bfc002706bf0009c0d0c002706690009c1f7c002702170009c1234002700090009c20a4002706790009c1a8c00270013007ec03ac01fb00f1007ec03cc01fb007f007ec160401fb02cd007ec1d0c01fb041f007ec160c01fb02b7007ec021c01fb0513007ec02a401fb0293007ec168401fb05b3007ec16dc01fb0503007ec0ad401fb00fd00fdc159c03f7056900fdc15ac03f7052f00fdc11a403f7041d00fdc0b1403f700f900fdc17a403f7) (ReplayFast.packedGroup 2 0x3f60f8200fd82b6803f60ad600fd82b4803f60ace00fd8411803f60f9600fd8387803f6091200fd81a0803f609ee00fd824b803f60dfe00fd8386803f60d7e00fd81a1803f60cd200fd83ef803f6042e00fd8160803f6001200fd8414803f60d5600fd8351803f60f0200fd8169803f605be))))
def a0 : List (Nat × Nat) := [(4,0xcbe011), (9,0x197c19007102f016806000e), (113,0xd62013), (126,0x197c2020dc054027811807102480e006002e0130078038018), (267,0x197c102071), (285,0x37019a0bc057028013c09a0170078038010), (323,0x32f85c41c20c803881a80bc05a), (433,0xcbe0ff076037019a0ca05f80b803c01c), (648,0x32f85f81fc07102f016809603e), (649,0xb002000c205e02b8140092020), (705,0x65f07f836c190060)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14f818c8053e08ae014f81f38053e048e014f80a7805c6066a0171819b805c6062a01718191805c6060e0171819c805c602e2072a819ac171c066b05cf019ac052c0361014f816c8053e05e6014f817a8053e0b96014f80a780cd60ba201b0818cc1f0406330829018cc122406330341018cc1afc06330343018cc1c34063306ff018cc1f2c0633070f018cc13dc06330497018cc124c063301e5018cc0024063306a3018cc089406330783018cc069c063301ab0179409ee0312027b80c7809ee03260310813bc1f0404ef0829013bc1c3c04ef0489013bc0d0404ef04f7013bc1a8c04ef070d013bc0b3404ef0743013bc107c04ef025102f4408ee0f82023b8095808ee0282023b81ee808ee0e1a023b837f808ee0e1e023b8244808ee0682023b827b808ee0d7e023b81a1808ee0cf2023b8234808ee1046023b8279808ee087a023b8156808ee0f96023b824b808ee0cd2023b810b808ee091a023b8071808ee1052023b840f808ee0d5e023b8351808ee09a2023b81a8808ee03f6023b8166808ee0e86023b820f808ee047602778128809de04f60277813b80c6609b60319813180c660a0e0319804e80c6604be0319816180482047707c1011dc1c3c04770489011dc0d04047706a3011dc20a4047704f7011dc107c0477070d011dc1d0c047702cd011dc208c0477065b011dc118c0477006d011dc10f4047702af011dc123404770009011dc0d1c04770717011dc1314047702c5011dc17a4047707bb011dc1ed4047703db011dc15dc04770531011d407ee025e04908050c1f04014304890050c0d04014306bf0050c0d0c014307cb0050c1c3c014304f70050c125c014306ff0050c1c34014304630050c02e4014304e50050c030c0143065b0050c021c014302b70050c10f4014302ad0050c208c014307df0050c085c0143048d0050c038c0143081f0050c19e4014306af0050c0afc014300c70050c0df4014303810050c032c0143082b0050c1244014306ad0050c04ec0143013f0050c02a40143009d0050c028403f701fb018cc1c5c0633000d026d407ee0f8201fb8386807ee0dfe01fb8387807ee091201fb81a0807ee09ee01fb835f807ee068601fb833c807ee091e01fb8142807ee08c601fb821e807ee042e01fb8246807ee0cb601fb8004807ee01c601fb8414807ee104601fb840f807ee0f9601fb824b807ee0d4601fb819f807ee090e01fb8371807ee03f6031982bb80c6604e6031981ed80c6604ce0319818c80cd600ce0335824280cd60de20335817e80cd60afa02f0818cc0d3c006501fb83e0807ee091201fb81a0807ee0e1e01fb8246807ee105201fb80f4807ee0cb601fb8157807ee09ee01fb8351807ee03f60319818c80cd60d960335830e80cd6051a0066818ec1f04063b00fd018ec1c3c063b0489018ec0d04063b065b018ec118c063b0087018ec004c063b0285018ec208c063b07cb018ec13dc063b0497018ec1bfc063b070d018ec1afc063b0343018ec19a4063b07df018ec085c063b02c1018ec1234063b0829018ec19e4063b0513018ec1b9c063b013f018ec03cc063b06d1018ec182c063b00bf018ec02e4063b00c3018ec0afc063b0469018ec124c063b04e5018ec031c063b037d018ec032c063b082b018ec123c063b0491018ec1a04063b05ff018ec1ab4063b06fb018ec04c4063b02a9018ec15d4063b02c5018ec0c74066b0267032540c760e1e031d824480c760682031d827b80c760d46031d83a280c76063a0335819e80cd60672033582e680cd6034a01d4818ec20a4063b070f018ec1224063b0341018ec13dc063b06a3018ec1c34063b07a7018ec1eb40669031983e080c660912031981a080c660e1e0319824680c661052031980f480c6609ee0319835180c660e1a031980fd80c6608420319838480c6609d20319818e80c660f4e031880fdc1f0403f702ad00fdc002403f7082900fdc1c3c03f7048900fdc0d0403f704f700fdc1a8c03f7070d00fdc1fa403f706e900fdc0c2c03f707ad0187403f60f8200fd8387803f6091200fd81a0803f60cb600fd8231803f6010e00fd8411803f60f9600fd827b803f6092e00fd837f803f60e1a00fd835f803f6068600fd8334803f60fbe00fd810b803f6058200fd8414803f60cf200fd807e807ee0a2601fb8373807ee01e601fb8368807ee0c1601fb805f807ee017201fb8234807ee09ca01fb82e4807ee018e048e807ec1f0401fb056d007ec15ac01fb0013007ec0a1401fb0489007ec0d0401fb070f007ec123401fb00e3007ec20a401fb0823007ec207c01fb06bf007ec0d0c01fb04f7007ec1abc01fb06a3007ec1c3401fb05b7007ec140c01fb00fd00fdc109403f7049900fdc07ec0713075101c4c11cc071304a501c4c1c2c0e2501fb83e0807ee0ada01fb82b5807ee0ace01fb8004807ee091201fb81a0807ee01c601fb8414807ee0d7e01fb81a1807ee0e1e01fb827b807ee0d5e01fb83a7807ee0d4601fb8386807ee0f5e01fb83bf807ee094e049a807ec1f0401fb0503007ec16dc01fb056d007ec15ac01fb0567007ec004c01fb0285007ec122401fb0341007ec1c3c01fb048d007ec002401fb0829007ec13dc01fb06a3007ec1c3401fb00fd00fdc108403f707af00fdc1dfc03f702e300fdc1d1c09c100fd83e0803f60a0600fd82db803f60ada00fd82b5803f6002600fd8142803f6001200fd8414803f60e1e00fd8244803f6068200fd8351803f60e1a00fd807e807ee061e01fb838580bb201fb07c1007ec140c01fb054d007ec16dc01fb05b3007ec15ac01fb0567007ec004c01fb0285007ec122401fb0341007ec1c3c01fb048d007ec20a401fb070d007ec10f401fb01e9007ec118c01fb0823007ec1f2c01fb04f7007ec125c01fb06ff007ec1afc01fb0343007ec19a401fb07df007ec196c01fb06a3007ec1d1c01fb01cb007ec1eb401fb01c9007ec0a5c01fb00fd00fdc0ee403f7039900fdc1ce403f7041700fdc0e5403f7073d00fdc124c03f701f900fdc086c0fb5) (ReplayFast.packedGroup 4 0x50c1f040143031d0050c140c0143054d0050c16dc014305b10050c1684014302930050c03f40143070f0050c1224014303410050c196c014304630050c021c014302b70050c004c014302850050c1234014308290050c1c340143043d0050c07a4014302ad0050c208c014307cb0050c13dc014304970050c1bfc014306bf0050c0d0c014306690050c1f7c014302170050c0b04014300e30050c207c014306790050c1abc014306a30050c0aec014300bf0050c02e4014300c30050c11a4014304930050c1394014300a100a7c182c029f014100a7c03cc029f00e900a7c02a4029f023b00a7c0b24029f027700a7c1244029f068100a7c04b4029f010d00a7c0b14029f009d00a7c053c02e301f500b8c1adc02e3021d00b8c089402e3017100d3c1ce4034f028100d3c136c034f071700d3c069c04fb01a3013ec0694065901a783e08069e001201a784148069e0e1e01a782448069e068201a783518069e0e1a01a781748069e061601a7838180c8a02e301a700b8c06b40649014f83e08053e0912014f81a08053e0d7e014f81a18053e0f96014f83878053e09ee014f824b8053e0dfe014f83868053e09ca014f833c8053e0926014f81648053e04ee014f82488053e0232014f81428053e091a014f80048053e01c6014f84148053e1046014f840f8053e0d5e014f83518053e040e014f813d8053e0e72014f813e8053e09b6014f81a58053e001a))
def a1 : List (Nat × Nat) := [(80,0x65f06e03200e206903081780b4030), (126,0x65f080837019007103081780b4030), (253,0x3b585f81fc08003d01b80bc03e), (285,0xcbe17108003a01ce0dc06402800f407803881b00d605e02e81680b003e01e007803800f), (315,0x65f07f83e81f20e7), (317,0x1b609b04580e803c01c), (398,0x65f06e03200e206102f0168060020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd83ef800360582000d83e580036092e000d827280036050e05fa8001c1f04000704630001c1c340007043d0001c208c000707cb0001c1c3c000704890001c0d04000704f70001c125c000706ff0001c1afc000703430001c19a4000707df0001c085c000702c10001c12340007065b0001c19e4000706ab0001c0adc000700870001c000c001b02b50006c0834001b00a90006c123c001b00f30006c182c001b06110006c031c001b00b902724000e0f82000383878000e0912000381a08000e0cb6000382318000e010e0003815b8000e0026000381428000e1046000380368000e0e1a0003821e8000e055a000383e58000e09ee0003824b8000e0dfe0003835f8000e0686000383348000e0fbe0003810b8000e0582000382468000e0012000380718000e10520003840f8000e0cf2000383558000e0d5e000383518000e01fa0003818e8000e0526000382d08000e0b62000382d98000e0b6e000382a68000e0a06000380508000e0c220003825d8000e0282000380798000e01d20003813f8000e068a000380548000e013e00038001800360022000d80fa800360d6e000d810e800360436000d833f800360922000d820d8003603f6000d80a780036025a000d804e8003601fe000d83808003609b6000d8249800360232000d8140800360696000d8006801060e720041822b80106105a004180d680106028e004180ba80106060200418182801060e0602d28008c1f04002300130008c208c0023070f0008c1224002303410008c196c002304630008c01b4002307df0008c1f2c002304f70008c0b04002304970008c1bfc0023070d0008c1afc002303430008c19a4002306ab0008c085c002306110008c12ec002303450008c09fc002301410008c11bc0023046d0008c13cc002302850008c1234002308290008c10f4002301e90008c0ab4002300090008c038c0023081f0008c19e4002306af0008c1a8c002300110020c12440083041b0020c07ec0083014f0020c04b4008302c90020c0274008300ff0020c1c04008302070020c028c008304db0020c124c008301190020c09ec0083000d0020c1ce4008301e50020c0104008f03e70023c091c008f03df0023c1964008f0047002cc12ac00b304ad002cc12bc00b3046b002cc12dc00b304b5002cc012c00b3016b002cc1aec00b30505002cc165c00b304b302584012e05da004b81718012e030a02fc8020c1f040083070d0020c1bfc0083070f0020c1224008303410020c13dc008306bf0020c0d0c008306790020c123c008300090020c20a4008306a30020c07e4008307830020c0edc008302730020c192c008305950173400460f820011800980046104600118387800460912001181a0800460cb6001182318004600da001183ef800460f960011827b8004605820011824b800460dfe00118386800460d7e001181a1800460cd20011835580046042e00118308800460976001181a280046050a001182468004610520011821e8004603d2001181568004600120011807180046103e0011833c800460d5e0011835180046059a001183a18004600220041824780106013a004181318010609b60041813c80106040e0041814080106069e00418006801060af200418298801060a4e0041829580106032e0041838580bb2002307c10008c1c340023070f0008c1224002303410008c13dc002308290008c1d0c002302cd0008c004c002308230008c196c002304630008c01b4002307df0008c1f2c002302c10008c125c002306ff0008c1afc002303430008c19a4002306ab0008c085c002306110008c12ec002303450008c10f40023048d0008c0044008300410025c0f74009702690025c124c009705e90025c010c009702c50265401060f82004182448010606820041835f801060686004183878010609ee004183578010601c6004180098010610460041832d8010608c600418036801060fbe004183e58010605820041824b801060dfe00418386801060cd20041835580106042e00418308801060976004181a280106103e0041821e801060022004180068010609b200418165801061052004183a180106053200418095801060216004180738010609e6004182468010603d200418004801060cf200418351801060e7a0041824a80106023a004180638010609a2004180908010600b20041802880106009e0041802580106052a00418020805c601ea01718234805c6047601718128805c604ee017181f1805c60f7601718135805c60f0602f08008c1f040023010b0008c208c002304f30008c0a14002307cb0008c1c3c002304890008c0d04002304f70008c125c002306ff0008c1c34002306bf0008c0d0c002306690008c085c002300090008c038c0023081f0008c1abc002301710008c1cf4002304950008c031c0023011d0008c1344002303510008c13540021011d83e0804760e1a011d837f804760e1e011d8244804760682011d827b804760d7e011d81a1804760cf2011d816480476023a01a7813b8069e020a0468804fc1f04013f0141004fc208c013f04f3004fc0a14013f0489004fc0d04013f070f004fc1234013f0829004fc07a4013f02ad004fc1f2c013f04f7004fc125c013f06ff004fc1c34013f06bf004fc0d0c013f0669004fc038c013f081f004fc1abc013f06a3004fc027c034f04d300d3c0274034f028100d3c0034034f035100d3c1ce4034f014f00d3c0b34034f074300d3c107c034f017100d3c1cf4034f049500d3c0794034f00c700d3c07e4034f04d100d3c0edc034f02c900d3c0d8c04f1017183e0805c60e1e01718244805c6068201718351805c610520171827b805c6083e0171832d805c6055e01718246805c600120171830a805c60c6e017182bc805c60a4e01718176805c60812030e80a7c1f04029f082300a7c1f2c029f070f00a7c1224029f034100a7c13dc029f049700a7c1bfc029f070d00a7c1afc029f034300a7c19a4029f021700a7c19e4029f049100a7c07ec029f012d00a7c04340e01) (ReplayFast.packedGroup 3 0x6ef0020c0a4c008305870020c14dc0083053b0020c108c008302730020c0f6c008300110020c04cc008300410023c0b4c008f02df0023c155c0859004183e0801060912004181a08010601c60041841180106103e0041835f801060686004183878010609ee00418357801060e9e00418351801060ca200418250801060aae071a8008c1f04002308230008c1f2c0023070f0008c1224002303410008c13dc002304970008c1bfc0023070d0008c1afc002303430008c19a4002302170008c20a4002307f90413400360f82000d8386800360dfe000d8387800360912000d81a08003609ee000d835f800360686000d833c80036091a000d8001800360b06000d82488003608ce000d8231800361046))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2090020c20a4008306a30020c109c008304510020c07a4008304630020c208c008307cb0020c125c008306690020c1f7c008302170020c0b040083065b0020c0abc008300090020c1aac0083060b0020c1844008302bf0020c031c0083037d0020c02fc008303570020c0d540083048f0020c11a40083055f0020c138c008305ff0020c19dc0083) (ReplayFast.packedGroup 1 0x20c1f040083070d0020c1bfc0083070f0020c1224008303410020c13dc008306bf0020c0d0c008306790020c1234008305830020c12440083043d0020c119c0083))))
def a2 : List (Nat × Nat) := [(1,0x197c19007103081780b4030), (6,0x197c19007103501780b4030), (8,0xcbe17e06e035819409a03f81e80e2060), (32,0x65f0b803200e206b030016806000f), (37,0x57026c12003a0170078038010), (167,0x32f85f81fc07d03881780b403e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x381a08000e0cb6000381578000e091a000380048000e1052000383868000e0dfe0003827b8000e0d7e000381a18000e0cf2000383518000e087a000382318000e00da00038001800360b3e000d82da800360542000d82a480036001a001382338004e010e001382898004e027e001380098005e002e004181e680106041a004181de8010607a20041824780106029e00418166801060e860041813c801060bd2004182bd801060a6200418293801060a6600418162801060f02004181768010605f60041800e8130a002f07c1000bc004c002f070f000bc1224002f0341000bc196c002f0217000bc208c002f07df000bc118c002f0003000bc16d4002f06bf000bc0034002f0467000bc144c002f00b5000bc04fc002f051d000bc1524002f0519000bc0a84002f059f000bc01b4002f070d000bc10f4002f07cb000bc13dc002f0497000bc1bfc002f0343000bc19a4002f0009000bc038c002f0829000bc207c002f0679000bc1abc002f06a3000bc005c008304910020c04bc008305110020c053c0083041b0020c04b4008302c90020c01fc0083048f0020c1c04008302850020c046400830041004ec1d74013b0047004ec1e24013b0477004ec1dfc013b0755004ec13bc013b0471004ec12640871004782c98011e047e02728020c1f040083070d0020c1bfc0083070f0020c1224008303410020c13dc008306bf0020c0d0c008306790020c123c008300090020c20a4008306a30020c15dc0083057b0020c09cc008303bf0020c08fc008307810020c0be400830541017a4005e0f82001780098005e0e1e001782448005e06820017832d8005e042e001784118005e0fbe001782318005e0006001782da8005e0d7e001780068005e08ce001782898005e0252001780798005e0212001780438005e0b86001782e08005e0f960017827b8005e092e0017837f8005e0e1a001781a18005e0cd2001781608005e091a001784148005e0cf2001783518005e083e0017800b80106058e004180208011e057a004784158011e0e7a004780708011e04ee004781288011e0576004781648011e04c6004783da8011e091e004782838011e0242004781618097a008307c10020c1c3c008304890020c0d04008306a30020c20a4008304f70020c107c0083070d0020c1d0c008302cd0020c004c0083065b0020c085c008308230020c1f7c008304630020c000c008305b50020c1afc0083000d0020c119c008305130020c03cc008300870020c15240083006d0020c12340083043d0020c07a4008302ad0020c1f2c008304970020c1bfc008303430020c19a4008302c10020c0abc008300090020c1254008304e50020c1854008302690020c02e4008305310020c149c008305330020c14ac008302070020c17a4008300e10020c0a34008302c50020c0afc008304c30020c08cc0083039d0020c065c0083028f0020c1ba4008303630020c007405f5001783e08005e1046001783e58005e0e1e001782448005e06820017827b8005e092e0017837f8005e0e1a0017835f8005e0686001783348005e0fbe0017810b8005e0582001782468005e0cb60017833c8005e08d20017805f8005e020e001780708005e01f20017841581392002707c10009c1c3c002704890009c0d040027065b0009c085c002708230009c1f7c002704630009c000c002705b50009c1afc0027000d0009c119c002705130009c03cc002701090009c021c002705c10009c1f2c002704f70009c125c002706ff0009c1c34002703430009c19a4002702c10009c19e400270013000bc14bc002f052d000bc11a4002f048f000bc02fc002f0107000bc0384002f00f9000bc031c09c9001383e08004e0e1e001382448004e06820013832d8004e042e001384118004e0fbe001382318004e0006001382da8004e0d7e001380068004e08ce001382898004e027e001382cf8004e0e1a0013837f8004e09ee001381a18004e0cf2001384018004e029e001382348004e0b92048e8006c1f04001b00030006c1704001b04630006c1c34001b043d0006c208c001b07cb0006c1c3c001b04890006c0d04001b04f70006c125c001b06ff0006c1afc001b03430006c19a4001b02170006c1234001b065b0006c20a4001b06790006c1a8c001b02b70006c1144001b04270006c0824001b05830006c1244001b000d0009c15b4002705630009c1f84002700590009c0884002704690009c050c002702b10009c02fc002700f70083400360f82000d8244800360682000d838780036091a000d815b800360b06000d8414800360e1a000d821e800360dea000d81048003609ee000d835180036084e000d8228800360006000d828e800360a92000d8150800360b6a000d82cf800361046000d832d8003608c6000d8036800360f96000d824b800360dfe000d835f800360686000d8334800360fbe000d80048003601c6000d840f800360d5e000d83f5800360dde000d8226800360926000d829b800360a76000d83f9800360fd2000d822f8003605b2000d823c80036002e000d83ab8003608e6000d83288003609d6000d804080036026a000d8288801fa000707c10001c1c340007043d0001c208c000707cb0001c1c3c000704890001c0d04000704f70001c125c000706ff0001c1afc000703430001c19a4000702170001c12340007065b0001c20a4000706790001c1a8c000700130001c000c001b04670006c160c001b04510006c109c001b02090006c1bd4001b04910006c0034008302bd0020c1cf4008300410023c0504008f00590023c1bbc008f044d0023c088c008f0047004ec1624013b000f004ec1fcc0fed00598248801660ac6005982af8016608d2005982478016601ee00598086804c2008f07c10023c1c34008f070f0023c1224008f03410023c13dc008f02bd0023c1cf4008f08290023c1a8c008f04270023c1144008f00e30023c208c008f06bf0023c0d0c008f06af0023c1bfc008f05890023c14dc008f07510023c11cc008f07130023c1fcc0ff5) (ReplayFast.packedGroup 3 0x1383e08004e10460013840f8004e0912001381a08004e01c6001383878004e0d46001380048004e05da0013835f8004e06860013827b8004e0d5e0013822f8004e08f2001383ab8004e08e6001383288004e0fbe001384148004e0e1a001380728004e01e6001383548004e0e3e001381718004e0cee04668006c1f04001b070d0006c1bfc001b070f0006c1224001b03410006c13dc001b06bf0006c0d0c001b06790006c123c001b08230006c1f2c001b04970006c19a4001b02170006c0b04001b05b50006c1704001b04eb0006c0194001b00810006c0394001b01230006c018c001b069d0006c0fdc001b037b0006c1a7c09c9000383e08000e1046000383ef8000e042e000383878000e0912))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4970006c19a4001b07df0006c085c001b02c10006c1234001b065b0006c0024001b00e30006c207c001b06af0006c1a8c001b045f0006c0bb4001b02fb0006c0bf4001b04790006c0074001b05170006c1d5c001b04730006c1944001b00130006c182c001b03f70006c16d4001b000d000bc0de4002f04eb000bc1394002f0123000bc044c0c8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x30006c0e7c001b048b0006c1c34001b06ff0006c1c3c001b04890006c0d04001b04f70006c1afc001b03430006c19e4001b048f0006c033c001b08230006c1f2c001b) (ReplayFast.packedGroup 0 0x6c1f04001b))))))
def a3 : List (Nat × Nat) := [(1,0x65f06401c40bc05a), (6,0x197c2000fc05d02d815c09e04801d80e205e02e016807c02e), (35,0x4001fa0fa06e033415a07c), (44,0xed617e08083f81c208003701ac0bc057)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59f002ac123c00ab02c5002ac202c00ab0669002ac1f7c00ab0217002ac0b0400ab02af002ac002400ab00e3002ac207c00ab06af002ac0a6c00ab009d002ac117c00ab02fb002ac0bf400ab02f3002ac11e400ab00550050c1d5c014304730050c126c014304590050c0ff4014306930050c007c014300a10051c0fdc014700a30072c01fc01cb01270072c130401cb010300904028e0f8200a382448028e068200a3835f8028e068600a383878028e09ee00a383578028e0eae00a382398028e105200a383518028e083e00a383868028e0f6a00a382088028e0e7a00a381f58028e103e00a380048028e0c1e00a382388028e01c600a384118028e050a00a383288028e0f6200a383cc8028e075200a38285806c2014307c10050c208c014307cb0050c1c3c014304890050c0d04014304f70050c125c014306bf0050c0d0c0143070d0050c1bfc014300ed0050c03c4014300630050c0d240d39009f83e08027e0e1a009f83e58027e0e1e009f82448027e0682009f827b8027e092e009f835f8027e0686009f837f8027e092a009f80648027e1046009f80398027e0cf2009f82478027e0cd2009f83ef8027e042e009f81608027e0012009f84148027e0c16009f80778027e0256009f82688027e0536009f804e8027e05f6009f817e8027e0b46009f82a88027e0a2e009f82918027e023e009f81498027e012a009f82268119a013b0829004ec1c3c013b0489004ec0d04013b06a3004ec1d2c038d006583e0801960e1a006583e5801960e1e006582448019606820065827b80196092e0065835f8019606860065837f80196092a00658411801960cd2006583ef80196042e006581608019600120065807180196103e00658357801960d46006582a4801960c16006580788019609a200658028801960d0e00658242801960936006582408019608e60065823c81d5a005307c10014c00340053070f0014c1224005303410014c1a8c005308290014c13dc0053041f0014c000c0053039f0014c122c005308230014c1f2c005304970014c1bfc0053070d0014c1afc005303430014c19a4005307df0014c085c005302c10014c196c005300090014c038c0053081f0014c1abc005302a90014c15dc0053057b0014c14c4005305270014c14cc0053052b0014c1134005304670014c005c005305490014c0104005300290032c140c00cb07510032c0bbc00cb02f10032c11cc00cb03fb0032c126c00cb00830032c03ac00cb07330032c0d6c0ccd002983e0800a60a9200298006800a60006002981cf800a6091600298411800a60f9600298387800a60912002981a0800a609ee0029824b800a60dfe00298386800a60d7e002981a1800a60cd2002983ef800a6042e00298160800a6091a0029832d800a60dae0029833d800a6057e00298067800a604c60272800bc1f04002f0489000bc0d04002f06bf000bc119c002f0823000bc1f7c002f0217000bc0024002f00e3000bc207c002f0343000bc1c3c002f04f7000bc1abc002f07cb000bc125c002f06a3000bc1c34002f06ff000bc117c002f02ed000bc0bec002f0479000bc140c002f001d000bc1d5c002f0473000bc1944002f04eb000bc0204002f00af000bc029c002f0723000bc0d640d39000d83e0800360e1e000d8244800360682000d8351800361052000d827b80036083e000d8386800360e86000d8166800360006000d81cf800360916000d8411800360fbe000d8246800360cb6000d8004800360d7e000d815a8003607a2000d81e78003604f2000d8154800360af2000d82bd800360a62000d8293800360a66000d8295800360026000d80068005e0416001781088005e08ce0017800b800a6008200298176800a605f60029817e800a605c60029838f800a60a060029800e800a6005200658057800f2008307c10020c1224008303410020c038c008308230020c1afc008303430020c1c3c008304f70020c1abc008306a30020c003c008307130020c1d4408e5001784118005e0fbe001780048005e002e004181768010605fa00418171801060e3e0041805781aa2002f07c1000bc208c002f07cb000bc1c3c002f0489000bc0d04002f04f7000bc125c002f06ff000bc1c34002f06bf000bc0d0c002f0669000bc1f7c002f02c1000bc1524002f00170020c1c7c008305030020c1a6c0083035b036b4005e0f82001782a48005e1046001783e58005e0e1e001782448005e06820017827b8005e092e0017837f8005e0e1a0017835f8005e0686001783348005e0fbe0017810b8005e0012001780718005e103e001783578005e05de001781788005e05be001781fd8005e016207068009c1f040027070f0009c1224002703410009c1a8c002708290009c13dc0027041f0009c1c34002707430009c208c0027044f0009c186c0f05000d83e0800360006000d81cf800360916000d8386800360dfe000d8387800360912000d81a08003609ee000d835f800360686000d833c80036091e000d8067800361052000d83a1800360d46000d820f80036059a000d82468003607a2000d82f480036058a000d813c800360a56000d8299800360a4e000d8298800360552000d815a800361046000d83e580036092e000d8334800360fbe000d810b800360582000d80048003601c6000d840f800360d5e000d80068004e0a92001383058004e01d6001380098005e0ea2001781778005e05e2001782398005e0e2603fa8009c1f04002707cb0009c1c3c002704890009c0d04002704f70009c125c0027070d0009c085c002706ff0009c208c002707df0009c000c0027039f0009c122c002700cf0009c0b04002706bf0009c0d0c002705490009c182c002700f30009c20a4002707430009c1a8c0027041f0009c0b340027048d0009c0f44002705e90009c0b14002702790009c14ac002705310009c0aa4002702b50009c19a40027065b0009c0abc002700090009c003c0027071f0009c119c002706770009c189c002704950009c19d4002706950009c17b405cd) (ReplayFast.packedGroup 3 0x5581f58015604b200558039801560192005582348015600ca0055804f801560b6a005582e18015600aa009b82668026e099e009b83eb8026e023e009b82338026e013600a1833b802860ef602e2802ac1f0400ab0003002ac0e7c00ab048b002ac1c3400ab070f002ac122400ab0341002ac13dc00ab0829002ac1d0c00ab06a3002ac107c00ab000d002ac00a400ab048d002ac104400ab02cd002ac09e400ab02c9002ac09ac00ab0263002ac1ed400ab073d002ac0fac00ab0259002ac1bfc00ab06bf002ac0d0c00ab0679002ac094400ab0469002ac196c00ab0823002ac1f2c00ab0497002ac125400ab0073002ac032400ab0065002ac027c00ab0519002ac170c00ab05c1002ac0a8400ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29827b800a6083e00298386800a60e8600298166800a60006002981cf800a6091600298411800a60f960029824b800a60dfe0029835f800a6068600298334800a6042e00298246800a60cb600298004800a60cf2002980148015604f2005583da801560822005581648015604d600558131801560e7a0055824a80156091e005580ee8015604a2) (ReplayFast.packedGroup 0 0x360f82000d8006800a60e1e00298244800a6068200298351800a61052))))
def a4 : List (Nat × Nat) := [(6,0x197c2000ff04801c40bc05a), (9,0x197c1fe0ca06482c0140091), (11,0x32f838016c0ae04f02400e205e02b813407c02e), (32,0x65f04f024005e00f), (78,0x197c1dc0be05782a814c02e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70f0072c123401cb065b0072c20a401cb06bf0072c0d0c01cb04f70072c1abc01cb07990072c187c01cb049d0072c11dc01cb066b0072c03cc01cb06a70072c1ad408cd00a383e08028e013600a383878028e091200a381a08028e0d4600a384148028e0eb200a383868028e089e00a3837f8028e09ee00a3835f8028e068600a3833c8028e001a00a382488028e000600a381cf8028e091600a384118028e0f9600a3824b8028e0cd200a3810b8028e058200a3832d8028e001200a3805180396025e00e5828880396029e00e5809680396059200e58247803960e0200e5807b80396014200e5815e8039608d200e58282803960a1200e58285803960b9e00e583c0803960ed200e580b580396050600e58207803960f5600e580328039604e600e582a480396056a06308051c1f040147009b0051c1c3c014704890051c0d04014706a30051c20a4014707590051c1c340147044f0051c1bfc014704f70051c1afc014703430051c19e40147000d0051c1244014700030051c0e7c0147048b0051c0aac014708230051c1f7c014702170051c196c014700090051c04fc014701410051c19ac014700a30072c1cb401cb01e70072c07dc01cb01f50072c077c01cb05f50072c1ce401cb04670072c056c01cb01590072c0e5c01cb03990072c1c1c01cb06830072c178401cb030d0072c0c5c01cb000f035c4028e0f8200a380a08028e027e00a380018028e073e00a382458028e104600a383ef8028e042e00a381608028e0e1e00a382448028e068200a3832d8028e0f9600a3827b8028e092e00a3835f8028e068600a383868028e0dfe00a380a88028e02a600a3805180396052600e5829a803960a8e00e5823380396014e00e58353803960e0e00e581ae80396060600e5828c8182a014707c10051c000c014701530051c0544014708230051c1c34014706ff0051c1c3c014704890051c0d04014704f70051c1afc014703430051c19e40147000d0051c12440147039f0051c122c014701410051c19ac0147013f0051c026c014706a30051c20a4014707590051c196c014700090051c1abc014707690051c11ec014707570051c028c01cb00e50076c015401db05a90076c1eac0f0100e583e0803960e1e00e5824480396068200e5835180396000600e580a6803960e7200e580a880396013600e58414803960eb200e581cf80396091600e58411803960fbe00e5810b80396091a00e5832d803960d7e00e581a18039609ee00e58357803960f9600e5824b803960f9200e581ae803960d4e00e5838f803960f32049c8051c1f04014701410051c04fc0147013d0051c0e7c0147048b0051c208c014707df0051c085c014702c10051c1224014703410051c038c014707cb0051c1c3c014704f70051c125c014706bf0051c0d0c014706a30051c1c34014706ff0051c15240147060b0051c0d6c014707c90051c19b4014706a70051c127c0931009b83e08026e0e1e009b82448026e0682009b83518026e1052009b83ac8026e0e1a009b82278026e0dfe009b827b8026e0d7e009b81a18026e0cf2009b80068026e0922009b80018026e073e009b82458026e1046009b83e58026e092e009b83348026e0fbe009b810b8026e0582009b832d8026e0012009b80718026e0d5e009b82838026e0552009b82bc8026e0af6009b835d8026e0f52009b83b48026e075e009b81d68026e013600a382a48028e014200a380968028e027a00a380a08028e0cd600a383058028e08f600a381ad8028e0f9200a383ab8028e0cda00a383108028e094a04988050c0b14014300f7004f4026e0f82009b84148026e0912009b81a08026e0e1e009b82468026e0d46009b80018026e0eb2009b83868026e089e009b835d8026e029a009b839c8026e03de009b80048026e0af2009b82bd8026e0f02009b81418026e075a009b81d78026e02a2009b83b48026e0d9a009b83728026e0aee009b81548026e0dfe009b827b8026e0d7e009b81a18026e0cf2009b80068026e0922009b81cf8026e0916009b832d8026e0142009b804d8028e0a2200a381ad8028e028200548050c1f04014308290050c0024014305790050c1c3c014304890050c0d04014306a30050c1c340143057b0050c1e04014307390050c0e64014302a90050c141c014307590050c1bfc014304f70050c1afc014303430050c19e4014304910050c208c014307cb0050c125c014306690050c1f7c014302170050c0b04014307470050c169c014301cd0050c1e0c014302970050c109c0143073b0050c119c014303dd0050c0fac014304950050c03240143009f0050c03dc014308030050c04b40143014103054027e04ba0468804dc1f040137070d004dc1bfc0137070f004dc122401370341004dc13dc013706bf004dc0d0c01370679004dc003401370491004dc000c0137039f004dc122c01370823004dc1f2c01370497004dc19a4013707df004dc085c0137065b004dc019401370701004dc04b40137013f004dc05040137066b004dc015401370309004dc1a9c0f91006583e0801960e1a0065837f801960e1e006582448019606820065827b801960d7e006581a1801960cf2006580068019609220065800180196073e00658245801961046006583e580196092e00658334801960fbe0065810b8019605820065815e801960192006582078019600aa006580a080196097e0065809780196029e0065815a801960592006581398123a00ab07c1002ac208c00ab07df002ac085c00ab02c1002ac1f2c00ab070f002ac122400ab0341002ac13dc00ab0497002ac1afc00ab0343002ac1c3400ab06ff002ac19ac00ab060b002ac14640665002983e0800a6105200298387800a60912002981a0800a609ee00298351800a605220029821080682001b07c10006c000c001b04890006c0d04001b070f0006c1234001b08290006c13dc001b06a30006c1c34001b000d0014c113c005307590014c1ec4005306bb0014c15e40053057b0014c0534005300130014c07bc0e71) (ReplayFast.packedGroup 3 0xe580a880396029a00e5839c80396050200e580f78039601da00e58072803be0b8a00ef80ad803be0efe00ef8197803be032600ef80db8055a01db07c10076c1c3c01db04890076c0d0401db06a30076c20a401db07590076c002401db04f70076c1c3401db07470076c178401db01b90076c178c01db01bd0076c16a401db073d0076c1dfc01db01a90198403960f8200e5838780396091200e581a0803960d4600e58414803960eb200e5838680396089e00e58411803960fbe00e5810b803960cb600e5835f8039608be00e58072803b60a6a00ed82c5803b608ce00ed8182803b6064e00ed8353803b601e6066a8072c1f0401cb04790072c208c01cb07df0072c085c01cb04890072c0d0401cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa30072c15c401cb05750072c15cc01cb054b0072c039401df072d0077c079c01df01f50077c077c01df01dd0077c1ce401df073d0077c186401df00ed0077c0e5c01df03990077c1a0c01df04370197403960f8200e5838780396091200e581a0803960d4600e58414803960eb200e581cf80396091600e5824680396001200e5827b803960e1a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8290051c1d640147070d0051c113c014706ff0051c13dc014706bf0051c0d0c014706790051c0034014704910051c000c014702ab0051c1234014700090051c208c0147) (ReplayFast.packedGroup 0 0x14707c10051c026c0147070f0051c1224014703410051c1a8c0147))))))
def a5 : List (Nat × Nat) := [(6,0xcbe10007f81c40bc05a), (20,0xcbe0a004f826812c08e), (42,0xcbe17005702b015007f03881b009a02e), (50,0xcbe10005e02b81580a803881ac0bc05a02500f805c00c), (77,0x197c2000bf04881c40bc05a), (79,0x1dac2000f60740360170078), (80,0x3b584001d00d805c01fc0ee057), (81,0x32f84001d00d804881c40bc05a), (118,0x32f82f815e09104580e806c01e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bf000dc0d0c00370669000dc085c003706a3000dc20a400370759000dc113c0037048d000dc196c00370009000dc19e4003701ef000dc006c00ab056b002ac15b400ab0013002ac1b3400ab0769002ac124400ab07e1002ac032400ab0055007ec050401fb014f007ec04b401fb048f007ec03dc01fb05c902344006e0f82001b84148006e0912001b81a08006e0e1e001b82468006e03de001b81408006e08be001b80018006e073e001b82458006e1046001b83e58006e09ee001b824b8006e0dfe001b83868006e0d7e001b81a18006e0cd2001b83ef8006e042e001b83518006e0eb2001b82278006e0cb6001b81578006e0012001b80718006e103e001b833c8006e0d5e001b80068006e0922001b80518006e0e5a001b80ad8006e02b2001b807e8006e072e001b80818006e0b72001b80858006e0cd6001b823b8006e0eaa001b82388006e0932001b81fe8006e0872001b800d804760d72011d82758047608ce011d809a80476084e08248085c1f040217070d0085c1bfc0217070f0085c1224021703410085c13dc021706bf0085c0d0c021706790085c0034021704910085c208c021707cb0085c125c021706690085c1f7c021702170085c12340217065b0085c20a4021706a30085c0504021706970085c053c021704670085c123c0217020b03774040e0f82010383868040e0dfe010383878040e0912010381a08040e09ee0103835f8040e06860103833c8040e0922010383578040e08be0103823c8040e0eae010380018040e073e010382458040e1046010383e58040e092e010383348040e0fbe0103832d8040e01c60103840f8040e0d460103818b8040e094a010383358040e0932010380a08040e01e2010381fe8040e0872010382888040e0d26007e807ec1f0401fb0009007ec20a401fb070d007ec113c01fb070f007ec122401fb0341007ec1a8c01fb0759007ec028c01fb072d007ec056401fb000d007ec03e401fb00fd01874028e000600a381d78028e075a00a2807ec1f0401fb070d007ec1bfc01fb070f007ec122401fb0341007ec13dc01fb06bf007ec0d0c01fb0679007ec124401fb00f9007ec000c01fb039f007ec122c01fb0823007ec1f2c01fb0497007ec19a401fb07df007ec085c01fb0283007ec056c01fb0327007ec147401fb066b007ec175c01fb0141007ec180c01fb012f007ec04b401fb03870380403e60f8200f98244803e6068200f98387803e6091a00f98414803e609ee00f98351803e6052200f98210803e60fa600f980c7803e601360682803ac1f0400eb00a3003ac03e400eb0003003ac0eb400eb02b1003ac026c00eb070f003ac122400eb0341003ac1a8c00eb0829003ac1d6400eb000d003ac13dc00eb00fd003ac01d4020702910081c10840e1100fd83e0803f6001200fd8414803f60e1a00fd8227803f60e1e00fd8244803f6068200fd8351803f60eb200fd8396803f6050600fd837f803f609ee00fd835f803f6068600fd833c803f6092200fd8001803f6073e00fd8245803f6104600fd83e5803f6092e00fd8334803f60fbe00fd810b803f6058200fd832d803f6088600fd82e2803f60ed200fd8285803f6052600fd829a803f608ce00fd834b803f6080200fd809f803f60a2200fd820d803f6025a00fd807f803f60e0200fd8249803f6019200fd8305803f6097a00fd828c803f6012e00fd818a803f6063600fd80d2806c200eb07c1003ac03e400eb0009003ac20a400eb070d003ac113c00eb070f003ac122400eb0341003ac1a8c00eb0759003ac000c00eb03ad003ac1cb400eb0283003ac0ac400eb06ff003ac13dc00eb06bf003ac0d0c00eb0679003ac003400eb0491003ac208c00eb07cb003ac125c00eb0669003ac1f7c00eb0217003ac196c00eb02af003ac123400eb0167003ac1ea400eb079b003ac19dc00eb06cd003ac165c00eb0467003ac01d401fb06b9007ec140c01fb04f3007ec01f401fb0403007ec100401fb0065007ec1c040985007583e0801d608be0075823c801d60e1a0075837f801d60e1e00758244801d606820075827b801d60d7e007581a1801d60cf200758006801d6092200758001801d6073e00758245801d61046007583e5801d6092e00758334801d6042e00758071801d6103e00758357801d60eb600758193801d608b200758335801d600ea00fd80a0803f600ca00fd8380804b201f307c1007cc002401f30829007cc1c3401f3044f007cc1c3c01f30489007cc0d0401f306a3007cc1d6401f30003007cc0eb401f3072d007cc0ac401f3009b007cc1bfc01f304f7007cc1afc01f30343007cc19e401f3000d007cc124401f3039f007cc122c01f30823007cc1f7c01f30217007cc123401f3059b007cc167c01f305a1007cc15c401f300e5007cc03bc01f300f9007ec1e6c01fb0677007ec0c9c01fb0467007ec19ac01fb00f30200403e60f8200f98411803e6073e00f98245803e6103e00f98244803e6068200f98071803e60d7e00f981a1803e60e1e00f9827b803e60d5e00f9822f803e608f200f983ad803e608b200f9803a803e60ea600f98238803e6050600f983ef803e6042e00f98004803e6105200f983e5803e6092e00f98351803e60e1a00f98221803e6061e00f983b1803e608ce00f98200803e6012e00f98056803e6016a00f98079803e6006e00f981a78199a01df07c10077c1c3c01df04890077c0d0401df06a30077c20a401df07590077c1c3401df044f0077c002401df04f70077c108401df07090367403960f8200e5800480396105200e5838680396089e00e5838780396091200e581a0803960d4600e583ac803960e5a00e582468039609ee00e580f7803960c3200e580ad8039602b200e581cb80396073200e5800880396084206828008c1f04002305750008c15c4002305a10008c1c3c002304890008c0d040023065b0008c0abc0023048d0008c208c002303270008c0cbc0023030f0008c19ac002301d70008c0504002300f30008c0b24002303d10008c18ec0021) (ReplayFast.packedGroup 3 0x54b0008401560f820055800180156073e00558245801561046005582b6801560ad600558414801560912005581a0801560e1e00558246801560d46005583ac8015600120055838680156089e005580b580156029a0055839c8015603de00558009801560fc200558064801560dfe0055827b801560d7e005581a1801560cf200558248801560ace005583c0801560f56005583e580156092e00558334801560fbe0055810b8015605820055832d801560036005582a4801560c16005580a080156029e0055809680156091e0055807b801560b920468800dc1f0400370003000dc0e7c0037048b000dc208c003707cb000dc1c3c00370489000dc0d04003704f7000dc125c003706ff000dc1c340037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4890008c0d04002306a30008c20a4002307590008c1c340023044f0008c1234002300090008c1bfc002304f70008c1afc002303430008c19e4002305670008c15a40023056b0008c15b4002307a90008c1dfc002307690008c05ac002307810008c0534002307ab0008c1ce4002301ef0008c0e5c002303990008c004c002304910008c01540023) (ReplayFast.packedGroup 0 0x8c1f04002300030008c0e7c0023048b0008c1c3c0023))))
def a6 : List (Nat × Nat) := [(8,0xcbe10104881c40bc05a), (13,0x65f057024411607102f016807c02e), (58,0xcbe10007402b812208a03881780b402e), (81,0x197c20009104481c40bc05a), (114,0x32f82f815c09104582200fe07102d013407e02e), (119,0x32f833017c09f048822811001e), (124,0x197c13e09104581c40bc05a), (133,0x65f0b8840012207102f016807c020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f70009c1afc002703430009c19e4002706550009c20a4002705bf0009c1d840027048f0009c1d24002704f10009c1e940027044f0009c0abc002700090009c208c002707cb0009c125c002706a30009c0cfc002704870009c1b8c002704910009c1804002704ed0009c04b40027013f0009c0044002708110009c0efc002704670009c1e040027029303eb400460f8200118414800460e1a0011822780046001200118411800460e1e001182448004606820011827b800460d460011835f80046087a00118245800460ece001183c78004608ce0011814980046010a06d48007c1f04001f070f0007c1224001f03410007c1a8c001f08290007c1d64001f070d0007c113c001f00090007c208c001f06ff0007c13dc001f06bf0007c0d0c001f06790007c1aac001f07cb0007c125c001f02c10007c085c001f07df0007c19a4001f00030007c0e7c001f048b0007c0044001f000d0007c026c001f00a30007c1244001f072d0007c004c001f00550007c0e64001f015b0007c0564001f000f000dc19ac003700e5000dc006c00cb05490032c019401d306110074c182c01d306cd0074c1f2401d300c90074c139401d307010074c02ec01d30621018940396105200e5838780396091200e581a08039609ee00e58386803960e8e05e08007c1f04001f00090007c20a4001f070d0007c113c001f070f0007c1224001f03410007c1a8c001f07590007c0044001f00a30007c1cb4001f00550007c056c001f06190007c0e64001f03970007c03e4001f00130007c0a0c001f06ff0007c13dc001f06bf0007c0d0c001f06790007c0034001f04910007c026c001f00030007c0e7c001f048b0007c208c001f07cb0007c125c001f06690007c085c001f065b0007c0504001f00f10007c03a4001f010b0007c04bc001f05110007c04b4001f02930007c16c4001f05b50007c0b24001f07010007c0da4001f016b0007c1efc001f04570007c0464001f069d0007c16a4001f033b0007c003c0651005583e0801560026005580048015610520055838680156089e00558387801560912005581a0801560d46005583ac80156002200558051801560e5a00558141801560dfe0055827b801560d7e005581a1801560cf2005580068015609220055800180156073e00558245801561046005583e580156092e00558334801560fbe0055810b801560582005582468015600aa00e582a48039600ca00e583b48039602d600e58221803960b2e00e5803a803960c1600e580a080396025e00e5828880396029e00e5809680396059200e5830280396091e00e5838080396056a00e5815e80396081e0272803ac1f0400eb070d003ac1bfc00eb070f003ac122400eb0341003ac13dc00eb06bf003ac0d0c00eb0679003ac1f2c00eb0497003ac0afc00eb00cf003ac032400eb048f003ac125400eb0211003ac099404e5006583e080196002600658386801960dfe00658387801960912006581a08019609ee0065835f8019606860065833c801960022006580068019609220065800180196073e00658245801961046006583e580196092e00658334801960fbe0065810b80196058200658149801960a6a006580858019608ce006583058019606ba00658064801960f720065838080196027e012c802ac1f0400ab0013002ac002400ab0829002ac1c3400ab044f002ac1c3c00ab0489002ac0d0400ab06a3002ac1d6400ab0011002ac028c00ab072d002ac1bfc00ab04f7002ac1afc00ab0343002ac19e400ab000d002ac124400ab009b002ac000c00ab039f002ac122c00ab0823002ac1f2c00ab0497002ac19a400ab07df002ac085c00ab02c1002ac015400cb00750032c0aec00cb00650072c1da401cb02930072c14d401cb010b0072c119c01cb00e10072c0d7401cb00c90072c1ee401cb07010072c04fc0259006583e080196002200658001801960136006580048019610520065838680196089e00658387801960912006581a0801960d46006583ac801960146006583968019600aa0065803a801960576006580098019605060065837f8019609ee0065835f8019606860065833c80196001a0065824880196073e00658411801960f960065824b801960cd2006583ef80196042e00658160801960d56006582218019602ce006583d4801960d9a006582cb801960542006583088019602820065828880196025a0065803281c0200ab07c1002ac0a0c00ab039f002ac20a400ab070f002ac122400ab0341002ac13dc00ab06a3002ac1c3400ab07a7002ac1e740885001383e08004e0012001384148004e0e1a001382278004e0e1e001382448004e0682001383518004e0eb2001380088004e0146001383968004e05060013837f8004e09ee0013835f8004e06860013833c8004e001a001382488004e0136001380018004e073e001382458004e0a96001380098015600aa00e583d3803960f3a0442802ac1f0400ab0003002ac0e7c00ab0011002ac026c00ab00a3002ac1c3400ab06ff002ac1c3c00ab0489002ac0d0400ab04f7002ac1afc00ab0343002ac19e400ab000d002ac124400ab0571002ac122c00ab0013002ac03bc00ab054b002ac168400ab059f002ac166c00ab0009002ac20a400ab044f002ac1a8c00ab0759002ac1cb400ab0823002ac1f2c00ab0497002ac19a400ab07df002ac085c00ab02c1002ac207c00ab06ab002ac1abc00ab045f002ac01d400ab0479002ac0aec00ab0753002ac184400ab0471002ac03cc00ab00550072c1e6c01cb07630072c0c3c01cb07070233401560f820055840f801560912005581a08015601c60055835f801560686005583878015609ee005583578015608be0055823c801560eb60055822c80156050600558245801561046005583e580156092e0055837f801560e1a00558334801560fbe0055810b80156091a0055832d8015610520055822180156064e0055833b801560c06005582338015606a206d88009c152c002705730009c15d4002705710009c03b401c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11800d80046092200118300800460f9e00118009800460b420011802a80046077e0011821e80046002200658117801960ece006584038119a00ab07c1002ac0aec00ab070f002ac122400ab0341002ac1a8c00ab0829002ac1d6400ab070d002ac113c00ab0009002ac208c00ab06bf002ac1cb400ab0721002ac09fc00ab03af002ac119c00ab0463002ac1b4c00ab0087002ac1f5c00ab006d025c4006e0f82001b815f8006e0b7e001b84148006e0e1e001b82448006e0682001b827b8006e0e1a001b83d28006e0d46001b83ac8006e091a001b832d8006e0012001b820f8006e1016001b83d08006e0af6001b81df81e02002707c10009c1c34002706ff0009c1c3c002704890009c0d040027) (ReplayFast.packedGroup 2 0x1183e0800460e1e001182448004606820011827b80046105200118386800460dfe0011835f80046068600118007800460caa001183a4800460b7e00118227800460cb6001180048004610460011833c800460d460011819f80046090e00118371800460f96001183b0800460f4a0011827880046091e))))
def a7 : List (Nat × Nat) := [(7,0x65f04881c40bc05a), (8,0x65f08002440bc05a), (58,0x32f84001b60bc04e81c40da04d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f7002ac1afc00ab0343002ac1c3400ab0655002ac20a400ab06a3002ac1de400ab0421002ac202400ab07a3002ac15e400ab07a5002ac13d400ab03e3039e400ce0f8200338281800ce0b6e00338149800ce00260033837f800ce0e1e00338244800ce06820033827b800ce0d7e003381a1800ce0e1a0033832a800ce091a0033832d800ce105200338351800ce087a003380198015600aa006582108019600ba006580f6801960f4600658404801960746006582bc81e9200bb07c1002ec1c3c00bb0489002ec0d0400bb06a3002ec13dc00bb0829002ec108400bb070d002ec10f400bb06ff002ec1afc00bb0343002ec195400bb0455002ec1d2400bb073d002ec18bc00bb01dd002ec1d8400bb01f9002ec0f640f89005583e0801560e1e005582448015606820055827b80156002600558386801560dfe0055835f8015606860055832a8015610520055821e801560f3e0055814980156103e0055800480156001e005583078015608e2005582468015601c600558357801560d460055816f801560ea2005583a98015605d6005582398015608f20055824d8015600aa005d839e801760c5e005d8108801760b2a005d80cd8017607b2001a802ac1f0400ab0013002ac1bfc00ab070f002ac122400ab0341002ac13dc00ab06bf002ac0d0c00ab070d002ac195400ab0823002ac19e400ab0057002ac124400ab07cf002a4015e0f82005783878015e0912005781a08015e0cb6005781578015e091a005784148015e09ee005783518015e083e0624802ac1f0400ab0489002ac0d0400ab06bf002ac0d0c00ab070d002ac1bfc00ab07cb002ac1c3c00ab04f7002ac125c00ab03dd002ac124c00ab02bd002ac16d400ab05af002ac168400ab0013002ac20a400ab0655002ac115400ab0749002ac003c00ab065b002ac19e400ab0491002ac1c0400ab012d002ac04dc00ab0035002ac117c00ab05a5002ac18d400ab0607002ac0aec00ab02970214400d6103e00358020817f2006707c10019c1c3c006704890019c0d04006704f70019c004c0067070d0019c1bfc006706bf0019c0d0c006706550019c20a40067043d0019c1e7c006705030019c16d4006708230019c1f540067000f0019c196c006702af0019c1234006700090019c038c0067081f0019c19e4006706af0019c1f2c006704970019c1a8c006702850019c10540067074b0019c1de4006702ed0019c1d44006702eb0019c1cc4006704730019c126c00670033001ac0f74006b0625001ac124c006b0491001ac03fc006b05fd001ac04dc0a01003383e0800ce0e1a00338411800ce0f9600338387800ce0912003381a0800ce09ee0033824b800ce0dfe0033835f800ce068600338398800ce0916003382d7800ce0b420033832a800ce055e00338414800ce0cf20033839e800ce092a00338315800ce00e6003382f3800ce092200338041800ce026e00338096800ce06d2007e8003c1f04000f05030003c16dc000f05b50003c16cc000f05b10003c16bc000f05a10003c0a4c000f08230003c1f54000f02b70003c004c000f070d0003c20a4000f06ff0003c1c3c000f04890003c0d04000f04f70003c1afc000f03430003c1954000f04550003c003c000f048d0003c196c000f00090003c038c000f081f0003c19e4000f06af0003c1f2c000f04970003c1a8c000f039f0003c0ab4000f01e90003c118c000f006d0003c021c000f00a90003c0ad4000f01f30003c0afc000f06f70003c08f4000f02350003c1cf4000f04950003c00fc000f02850003c1054000f074b0003c1de4000f02ed0003c1d44000f02eb0003c1cc4000f004f0003c11cc000f05e70003c126c000f005d0003c01ac000f00830003c04dc000f00570003c01fc000f034d0003c001c006703850019c1164006700350019c07ec0067039b0019c00cc00ab06c7002ac019c05e1003f83e0800fe0e1a003f8414800fe08aa003f8387800fe0912003f81a0800fe09ee003f83a4800fe0d46003f801f801560842005584048015603f2005582bc8015607c607a4801fc1f04007f070d001fc1bfc007f070f001fc1224007f0341001fc13dc007f06bf001fc0d0c007f0679001fc123c007f0009001fc20a4007f02df001fc0bac007f001b001fc066c007f06b3001fc165c007f0599001fc0bc4007f07a5001fc108c007f0113001fc0aec007f022b001fc089c007f02e9001fc11a4007f003f002ac03d400ab041902ac4006e0f82001b83868006e1052001b822a8006e0e1e001b82448006e0682001b827b8006e0e92001b83518006e07ae001b80c48006e03f2001b80f281ce2002707c10009c1c34002708290009c1bfc0027070f0009c1224002703410009c13dc002706bf0009c0d0c002706550009c1154002707490009c003c0027048d0009c196c002700090009c208c002706790009c1a8c002702cf0009c159c002705690009c15ac0027056d0009c1494002705650009c1574002705610009c1244002707e10009c119c0027048f0009c11a4002707cf0009c0434002707d50009c03dc002700890009c04c40027013f0009c050c002704010009c1a9c002700a90009c1554002705b30009c16dc002705030009c0ad4002700950009c108c002701070009c122c002702bb0009c07a40027024b0009c0efc002700110009c1de410110011816f8004605a6001180b680662001f07c10007c1c3c001f04890007c0d04001f065b0007c0024001f08290007c208c001f070d0007c1bfc001f04f70007c1afc001f03430007c19e4001f06a30007c113c001f07590007c003c002306550008c16fc002300110009c0b3c002705670009c15b4002705250009c15940027055d0009c15840027075f0009c1dfc0027016b0009c1c14002704910009c1f84002704670009c123c002704690009c1f3c0027010d0009c1f54002700f70009c0224002701310009c04fc002704010009c1a9c002700a90009c16dc002705030009c0c04002700950009c05240027048b0009c05740e71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1828a800060fae0001809480006016a00018055800060cb6000181cf8000608c6000180438000600da000183ea8000600260001840f80006001200018007800060c1e00018071800060d5e000183a88000605da00018239800060e620001824d8000600fe0001803d80006070a000181bf8000608b2000181fe80006007e000181cd8000605be0001801980006041e000182c88000609f20001824f8000605120001800080066003200248027c0ab4009f020d0027c08f403e5003f8247800fe0a2a003f804c800fe0baa011e8019c1f04006704890019c0d040067070f0019c1234006708290019c07a40067065b0019c0024006704f70019c1c34006702df0019c083c0067019b0019c1acc006702070019c15dc006705970019c16540067026f0019c202c0f49000783e08001e0026000783868001e10520007837f8001e0e1e000782448001e06820007827b8001e0d7e000781a18001e0caa0007822a8001e001e000782468001e0cb6000780048001e1046000783e58001e092e000783518001e0526000782d08001e0b5e000782d98001e0b6a000782db8001e0a06000780198001e073e000781568001e03d200078003800fe08c6003f8058800fe00aa003f816f800fe041e003f80f9800fe057e003f837b800fe047a003f811a800fe05d6003f839e800fe092a003f801f8013e050a004f83a58013e05da004f83988013e009e005a802ac1f0400ab06ff002ac1c3c00ab0489002ac0d0400ab) (ReplayFast.packedGroup 2 0x183e0800060e1a000183e5800060e1e000182448000606820001827b80006092e0001835f8000606860001837f80006092a00018414800060d46000183a580006082a000181428000610460001833c80006091a0001832a8000608aa000180f480006009e0001824780006000e))))
def a8 : List (Nat × Nat) := [(0,0x197c1d40cd04f023c11807003081780b401e), (3,0x197c11807003081780b4021), (7,0x32f82440bc05a), (8,0x3701780b5050027812008c00f0070030010), (9,0x65f08081c00bc05a), (13,0x32f83c41ce0db065027413608e), (26,0xcbe554097027812007f03380c005e02d), (31,0x1dac2f80fc03d01b00c201d), (39,0x3f41e20db068033419408c), (42,0x65f08003341940a004f81c00ae01e), (43,0x197c2000ff07883ac19205a), (46,0x65f08003a81b60cc04f82380e001e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x181a08000609ee0001835f8000606860001832a8000608aa0001800780006001200018411800060cf200018351800060f96000180008006e087a001b82458006e00360057815e8015e00ae006d8248801b60f9e006d82b7801b60e02006d803680216027e00858096802160c26008582ef80216055200858176802160e96008582d28102a00db07c10036c122400db03410036c0af400db070d0036c1bfc00db070f0036c1f2c00db07010036c15bc00db08230036c1f5400db00130036c13dc00db06bf0036c0d0c00db06550036c003c00db048d0036c196c00db06790036c100400db07d70036c0ffc00db07070036c0d9c00db048f0036c0ad400db0673003d4006e0f82001b83878006e0912001b81a08006e09ee001b80098006e0e1a001b837f8006e0d7e001b81a18006e0caa001b84148006e0002001b821e8006e0f3e001b81558006e0916001b80038006e1046001b83ea8006e08aa001b83a48006e001e001b832d8006e055e001b82468006e0cf2001b83e58006e092e001b83518006e0e7a001b824a8006e0c5e001b83158006e0452001b80398006e0ec2001b82488006e0c6a001b82c48006e0b2e001b82b78006e00da001b82008006e07fe001b83838006e0562001b81b28006e06ce001b82738006e00f6001b815a8006e0336001b81ec8006e0312001b800d80216071a0738803dc1f0400f70823003dc1f3c00f70009003dc122400f70341003dc038c00f7081f003dc1afc00f70343003dc1c3c00f704f7003dc1abc00f7074f003dc1a8c00f702df003dc1a1400f704a7024d401b60f82006d8411801b60f9e006d8007801b60e1e006d8244801b60682006d832d801b601c6006d840f801b60d7e006d81a1801b609ee006d8357801b60d46006d8058801b600ca006d82b8801b60d36006d8020801b60ca2006d822f801b608e6006d823c81d5a00cb08230032c1f3c00cb00090032c0bac00cb02ed0032c010400cb054b02f3400760f82001d8386800760dfe001d8387800760912001d81a08007609ee001d835f800760686001d833c800760922001d82b7800760012001d8411800760066001d837d80bb2000307c10000c001c000300130000c1c34000308290000c1bfc0003070f0000c1224000303410000c13dc000306bf0000c0d0c000306550000c11540003081f0000c00240003000f0000c183c000304710000c12340003065b0000c208c000306790000c1abc000307cb0000c125c000301e90000c013c0003048f0000c1454000307d70000c04fc00030001000ec007400cb073d0032c125400cb006b0032c124400cb010d0032c019400db00330036c11e40ea5006b83e0801ae1052006b8387801ae0912006b81a0801ae09ee006b8351801ae0e1a006b820f801ae0f46006b81f1801ae07d2006b83d2801ae0af207b48032c1f0400cb013f0032c145400cb070d0032c20a400cb04550032c1c3c00cb04890032c0d0400cb04f70032c1d2400cb08230032c0b3400cb010d0032c201c00cb06fb0032c089c00cb0635022f400760f82001d8009800760dfe001d8387800760912001d81a08007609ee001d835f800760686001d8386800760caa001d800780076091a001d8004800761052001d8411800760cf2001d83e580076057a001d827a800760af2001d82d2800760c2a001d8248800760f9e001d8380800760c26001d82ef80bb2000307c10000c208c0003070d0000c1bfc0003070f0000c1224000303410000c13dc000306bf0000c0d0c000306790000c1234000306550000c20a4000304550000c07a40003004f0000c123c000300070000c1454000307d70000c04fc000300130000c003c000300090000c1f2c000304970000c1a8c000302850000c10540003074b0000c0004003b03dd000ec0af4003b04f5000ec124c003b0579000ec0a84003b0633000ec1244003b07cf000ec1c04003b0729000ec177c05d9000183e08000610520001820a80006050a00018411800060e1a0001837f800060e1e000182448000606820001827b800060d7e000181a1800060cf200018246800060caa0001822a8000603d20001802780006091e00018003800060a2a000183eb8000602520001805a80006027e0001832d80006073e000182318000600da00018156800060faa0001815b800060026000183a4800060f960001824b800060e7a0001824a800060002001d8012800760066001d800e8019609220065814780196007e0065836280196057e01f28012c0e0c004b0385003f400760f82001d8387800760912001d81a0800760cb6001d837f8007609ee001d835f800760686001d8386800760caa001d8009800760cf2001d8246800761052001d822a8007603d2001d802780076091e001d841180076000e001d828a800760fae001d800c80076027e001d81cf8007608c6001d80438007600da001d83a480076001e001d801980076003a002583d2800960df20025827880096057e0024800ec1f04003b070d000ec1bfc003b070f000ec1224003b0341000ec13dc003b06bf000ec0d0c003b0679000ec1244003b0655000ec1234003b0829000ec15e4003b0597000ec13ec003b03d1000e400ce1046003383e781fe2003b07c1000ec004c003b070f000ec1224003b0341000ec13dc003b0829000ec1c34003b06ff000ec1afc003b0343000ec1954003b0749000ec003c003b065b000ec0abc003b048d000ec0024003b07b5000ec10ac003b02c5000ec0964003b03db000ec130c003b019b000ec007405c9002583e080096025200258386800960dfe00258387800960912002581a08009609ee0025835f8009606860025833c80096091e0025828a80096001200258414800960d4600258113800960456002582348009607ea002584038009608a6002582ac800960d8e0025840580096084600258299800960ab60025815181cfa003307c1000cc20a40033070f000cc122400330341000cc13dc0033070d000cc15ec00330589000cc1e9400330227000cc202c100d) (ReplayFast.packedGroup 4 0x183e080006002600018387800060912000181a08000609ee00018414800060e1a0001837f800060d7e000181a1800060caa000183a480006091a00018411800060cf20001835180006000e00018000800660ef200198210800660036001983b08006609e20019824780066057e0019828a800660fae001983d0800660032004f80f48013e09ea004f82488013e00d6073c800dc1f0400370829000dc1c3c00370489000dc0d04003706a3000dc1de400370291000dc12340037065b000dc13dc00370579000dc1624003707c5000dc0f641011001983e0800660ade0019800080066052200198009800660e1a00198414800660dfe00198387800660912001981a08006609ee0019835f8006606860019832a8006608aa00198246800660cb60019833c80066027e0019800d8006603d20019802a80066009e001982c480066091e0019827a800660032073c800dc1f0400370823000dc1f3c003702cd000dc1c3c00370489000dc0d04003706a3000dc13dc00370829000dc108400370779000dc0a4400370013000dc1c34003706ff000dc1afc00370343000dc195400370455000dc1d240037048d000dc196c003707cb000dc10f40037005d000dc0af4003701ed000dc1c04003701f9000dc04b4003703a3000dc0aa4003707a5000dc16241011000183e080006000e00018009800060e1a00018414800060dfe00018387800060912))
def a9 : List (Nat × Nat) := [(0,0xcbe08c03801840bc05a), (13,0x65f07882c413e05a), (14,0x32f85f81fc0ae04f02400f4061), (18,0xa701ec0d605e028013c08c00e), (25,0xcbe17e04001fc0f401f), (50,0x65f09702b815809e04801fc0d601e), (61,0x197c13c09c04801fc0ec06102f0080038016)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57824a8015e03ba005780fc8015e074a005781d38015e0752005780508015e0d4a0057802b801760b3e005d82a5801760c62005d804b81e3200af02cd002bc0b0400af0697002bc04b400af00e1002bc037c00af013f002bc013400af07070170401560f820055815f80156000200558001801561046005583e5801560e1e005582448015606820055827b80156092e0055837f801560e1a0055835f80156068600558334801560fbe0055810b80156058200558007801560cb600558004801560a0e00558154801560a7e005582bf801560afa0055800980156092a0055800d80156027e005580a0801560d4e005580708015601be0055815d80156009a005582a48015605e60055816c8015602aa06a4800dc1f04003702cd000dc208c003707cb000dc1c3c00370489000dc0d04003704f7000dc125c003706ff000dc1c34003706bf000dc0d0c00370001000dc19a400370217000dc003c0037065b000dc0024003706ad000dc106c00370119017f4004e0f820013815f8004e059a001380008004e0006001381cf8004e0916001384118004e0f96001383878004e0912001381a08004e09ee0013824b8004e0dfe001383868004e0d7e001381a18004e0cd2001383ef8004e042e001381608004e0cf20013815e8004e0472001383808004e091e001380968004e012a0013809f8004e0282001383dc8004e0b6a00de8003c1f04000f02bf0003c0a0c000f04890003c0d04000f070f0003c1234000f08290003c1c34000f043f0003c1104000f02450003c0904000f01ef0003c0e5c000f02110003c0994040d000183e080006001e000182448000606820001838780006091a00018414800060e1a0001837f8000609ee0001835f8000606860001833c800060d460001832a800060e920001800980006000e000180008006e00ae001b82488006e00aa001b83bc8006e0842001b800d8017609e2005d815f80176077e07a0802bc1f0400af06ff002bc1c3c00af0489002bc0d0400af04f7002bc1afc00af0343002bc1c3400af0655002bc013c00af048d002bc20a400af06ab002bc1a8c00af07cb002bc107c00af0057002ec15e400bb06f3002ec0afc00bb03bf002ec20640f41005783e08015e0e1a005784148015e0dfe005783878015e0912005781a08015e09ee0057835f8015e06860057832a8015e08aa005783a48015e091a0057832d8015e0c2a005784058015e0c52005781df8093200ab07c1002ac1bfc00ab070f002ac122400ab0341002ac13dc00ab06bf002ac0d0c00ab070d002ac195400ab0013002ac013c00ab0007002ac000400ab0829002ac115400ab0749002ac196c00ab0823002ac1f2c00ab0497002ac1a8c00ab07cf002ac15bc00ab0055002bc0a7c00af074b002bc169400af063d002bc18d400af0761002bc0afc00af03bf002bc0aec00af076b002bc090c00af02a9002bc0f7400af0607002bc124c00af02970214401560f8200558003801560ade00558411801560f9e00558166801560faa00558007801560e1e005582448015606820055832d8015600120055800c8015600aa005782818015e0db60042802ac1f0400ab0009002ac003c00ab0019002ac001c00ab056f002ac208c00ab07cf002ac0b3400ab06ff002ac1c3c00ab0489002ac0d0400ab04f7002ac1afc00ab0343002ac1c3400ab0655002ac004c00ab004f002ac1f5400ab065b002ac1f2c00ab02ed002ac00d400ab0041002ac020c00ab0137002ac04b400ab001d002ac1c0400ab036900124013e0f82004f84148013e0e1e004f82448013e0682004f827b8013e0e1a004f82dd81be2006b07c1001ac1c3c006b0489001ac0d04006b06a3001ac0024006b00e3001ac1afc006b0343001ac13dc006b06af001ac1d44006b0473001ac126c006b02ed001ac1f2c006b0497001ac1c34006b06ff001ac0bac006b0065001ac147c006b003502724010e0f82004380048010e001e0043800c8010e0ade004384118010e0f9e004381668010e0faa004383878010e0912004381a08010e0cb6004380718010e103e0043835f8010e06860043827b8010e0d5e004383518010e0a06004382018010e09d6004380208010e0ca20043822f8010e08e60043823c81d5a000f07c10003c004c000f070d0003c20a4000f06ff0003c1c3c000f04890003c0d04000f04f70003c1afc000f03430003c1954000f04550003c003c000f065b0003c0abc000f048d0003c0024000f08230003c19e4000f06a30003c119c000f080d0003c109c000f06770003c1244000f07cf0003c001c008700430027c1414009f05890027c165c009f05bb0027c1694009f05bd0027c14f4009f04050027c1134009f04e30027c0064009f04530027c0ac4009f043b0027c10f4009f03d30027c0f3c009f048f0027c11a4009f05f30027c0fd4009f02030027c03dc009f08250027c050c009f05550027c108c009f01d10027c0a240891004383e08010e0dfe004383878010e0912004381a08010e09ee0043835f8010e0686004383868010e0caa004380098010e08ce004380038010e10460043833c8010e0cb6004384068010e0922004383e78010e1052004383518010e084e0043822a8010e0e92004380078010e055e004382468010e0012004383e58010e092e0043819f8010e090e004383718010e0ec2004383d28010e0df2004382788010e1022004383008010e0576004384078010e057e0043821e8010e0486004382bd8010e0526004382c38010e0a76004383d08010e0ee2004383118010e0452004381d58010e07e2004381f78010e050a004383a58010e08d2004382498010e0446004381e98010e0f7e0043800c8010e0c86004382148010e026a0043809b8010e009e004383ff8010e0d820043802180b52009f02eb0027c0bb4009f06c90178400660ae2001982a580bb2000f07c10003c20a4000f070f0003c1224000f03410003c13dc000f06a30003c109c000f070d0003c1154000f048d0003c006c000f05370003c203c0f49) (ReplayFast.packedGroup 3 0x7e8802bc1f0400af000f002bc000400af02c1002bc000c00af039f002bc001c00af01c3002bc0afc00af0283002bc122c00af0823002bc1f7c00af0217002bc122400af0341002bc1c3c00af048d002bc20a400af06bf002bc0d0c00af04f7002bc1a8c00af070d002bc0a4400af0055002bc1c2400af06bd002bc07bc00af0397002bc187400af050b002bc0a4c00af0057002ec08e400bb0013002ec167c0cf5005783e08015e0002005780018015e073e005782458015e1046005783e58015e0e1e005782448015e06820057827b8015e092e0057837f8015e0e1a0057835f8015e0686005783348015e0fbe0057810b8015e001e0057832d8015e0012005784148015e0cf2005783518015e0e7a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4890032c0d0400cb04f70032c125c00cb06ff0032c1c3400cb06bf0032c0d0c00cb06690032c1f7c00cb02170032c0b0400cb00090032c038c00cb08290032c207c00cb06af0032c1a8c00cb07510032c1fa400cb04730032c0a7c00cb05490032c010400cb04310032c126c00cb00530032c197c07f9005d8004801761052005d82b8801760a96) (ReplayFast.packedGroup 1 0x32c1f0400cb08230032c000400cb00030032c0e7c00cb048b0032c01cc00cb000f0032c017400cb07cb0032c1c3c00cb))))
def a10 : List (Nat × Nat) := [(0,0x32f81c00bc05a), (3,0x65f07803b41bc0cc056024011a05a), (9,0x65f07683ac15a07f03081780b403e), (12,0x15c09e04801fc07e010), (13,0x65f0bf02e816c07f03581780b403e), (26,0x32f84b815c0ac04f02400fe01e), (33,0x65f08f02b813c07f03081780b401f), (39,0x32f84001e20ad), (42,0x197c1da0bf05802b414809f03f81840bc05a), (43,0x65f08003b81da0de058027c11c08d03f81840bc05a), (46,0x197c17c09e04801fc07e02c), (50,0xcbe0be04f01fc0d806b02f016805801e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5710009c15d4002700190009c19ec002706490009c16ac002702670009c1c74087d000783e08001e0506000781668001e0002000780018001e073e000784118001e0f96000783878001e0912000781a08001e09ee0007824b8001e0dfe000783868001e0d7e000781a18001e0cd2000783ef8001e042e000781608001e001e000782468001e0012000784148001e057e000780428001e0026000782bc8001e0b2e000781508001e03820007806f8001e087e000781228001e000e001f80a08007e072e001f815e8007e086e001f810e8007e0e02001f80968007e0bbe001f82ba80bc2002707c10009c0004002700030009c0e7c0027000f0009c0024002708290009c1f2c0027070f0009c1224002703410009c13dc002704970009c1afc002703430009c1a8c0027070d0009c1bfc0027001f0009c1d2c002707790009c2064002700190009c070c002700650009c004c00a7073d0029c125400a702b9002a4007e0f82001f815f8007e0506001f81668007e0002001f80018007e073e001f82458007e1046001f83e58007e0e1e001f82448007e0682001f827b8007e092e001f837f8007e0e1a001f835f8007e0686001f83348007e0fbe001f810b8007e0582001f80078007e091a001f84148007e00a6001f835b8007e043a001f802b8007e003e006d814f801b60a92006d8020801b60862006d806f801b60282006d8356801b6025a006d81c381c02003f07c1000fc003c003f0001000fc000c003f039f000fc122c003f0283000fc20a4003f0053000fc1adc003f0489000fc0d04003f070f000fc1234003f021d000fc015c003f02cd000fc208c003f07cb000fc13dc003f0497000fc1bfc003f070d000fc1afc003f0343000fc19a4003f07df000fc085c003f065b000fc0024003f001f0036c0bb400db05030036c1b6c0085001f83e08007e001e001f80008007e0006001f81cf8007e0916001f81418007e1052001f80298007e0d6e001f82448007e0682001f83878007e091a001f810e8007e00ae001f81e68007e07ae001f81ea8007e010a001f815f8007e0f96001f827b8007e092e001f835f8007e0686001f83868007e0dfe001f80368007e0a0e001f82bb8007e0af6001f82d38007e039a001f814b8007e010e001f80098007e0e7a001f824a8007e0572001f80358007a010f07c10043c0afc010f02830043c0b34010f00010043c000c010f039f0043c208c010f07cb0043c1c3c010f04890043c0d04010f04f70043c125c010f06ff0043c1c34010f06bf0043c0d0c010f06690043c085c010f02c10043c003c010f065b0043c0abc010f06790043c1a8c010f04410043c0914010f02410043c1a34010f03dd0043c0af4010f02cb0043c0a24010f04930043c10a4010f07010043c09d4010f02bb0043c02dc010f025b0043c11a4010f009f0043c093c010f02050223402160732008580df81a3a00db02830036c000400db00030036c0e7c00db000f0036c019400db01cb0036c0e64087d005784118015e0fbe005780048015e0552005782cd8015e0b3e005782a58015e00320057802e8015e0c060057814d8072a00a707c10029c0afc00a700010029c000c00a7039f0029c208c00a707cb0029c1c3c00a704890029c0d0400a704f70029c125c00a706ff0029c1c3400a706bf0029c0d0c00a706690029c1f7c00a702170029c0b0400a7000f0029c196c00a700090029c20a400a706a30029c001c00a701c30029c014c00af0747002bc0fb400af073d002bc125400af02b9002bc0f7c00af03e7002bc015400af0065002bc0a4400af0709002bc1af400af0397002bc187400af050b002bc0a4c00af058f002bc015c00db00f30036c1a5c00db06a70036c152c05b1005781608015e01c20057806f8015e009a005782a48015e036602f2802ac1f0400ab02bf002ac208c00ab07cb002ac1c3c00ab0489002ac0d0400ab04f7002ac125c00ab06ff002ac1c3400ab06bf002ac0d0c00ab0001002ac19a400ab07df002ac085c00ab02c1002ac003c00ab065b002ac002400ab00e3002ac207c00ab06af002ac1a8c00ab02a9002ac015400af006b002bc1d4400af02ed002bc11cc00af0549002bc010400af0431002bc126c00af00df002bc03c40d0d005383e08014e001e005380008014e0582005380018014e073e005380038014e037e0053815f8014e0916005384118014e0f96005383878014e0912005381a08014e09ee0053824b8014e0dfe005383868014e0d7e005381a18014e0cd2005383ef8014e042e005380048014e01c60053840f8014e0d5e005383518014e00ae005380328014e0552005380098014e0e7a0053824a8014e0572005380398014e00d6005383a88014e08e60053824d8014e003e0053814f8014e0a92005380208014e08620053832f8014e00a603fc800fc1f04003f000f000fc1c3c003f0489000fc0d04003f06a3000fc0024003f00e3000fc1afc003f0343000fc13dc003f06af000fc1d44003f0473000fc126c003f02a9000fc196c003f081f000fc0bb4003f04fd000fc0734003f05a7000fc0a5c003f01ab000fc068c003f02ef000fc006c003f045b000fc0ba4003f0101000fc146c003f001f0036c04e400c5006b83e0801ae059a006b8000801ae0006006b8155801ae1046006b83e5801ae0e1e006b8244801ae0682006b827b801ae092e006b837f801ae0e1a006b835f801ae0686006b8334801ae0fbe006b810b801ae0582006b832d801ae01c6006b840f801ae0d5e006b835c801ae0a06006b834c801ae0016006b834b801ae09ba006b8070801ae01be006b815d801ae009a006b84018031200cb07c10032c0a7400cb02bf0032c0b3400cb08230032c1f2c00cb070f0032c122400cb03410032c13dc00cb04970032c1bfc00cb070d0032c1afc00cb03430032c000400cb06690032c1f7c00cb02170032c003c00cb065b0032c20a400cb06a30032c017400cb00130032c125400cb00650035c1ae400d705030035c010400d706db0035c1e9c0085) (ReplayFast.packedGroup 3 0x430029c1c1c05bd001f83e08007e0542001f82cb8007e059a001f80008007e0006001f81cf8007e0916001f84118007e0f96001f83878007e0912001f81a08007e09ee001f824b8007e0dfe001f83868007e0d7e001f81a18007e0cd2001f83ef8007e042e001f81608007e091a001f833c8007e00ea001f806f8007e0282001f80a78007e0d5a001f82478007e0592001f8108809ca002707c10009c0a84002705970009c15e4002702830009c0004002700030009c0e7c0027048b0009c208c002707df0009c085c002702c10009c207c002700090009c003c0027060f0009c11c4002704890009c0d040027070f0009c1234002706bf0009c0d0c002704f70009c1abc0027070d0009c16840027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1383868004e0d7e001381a18004e0cd20013810b8004e001e0013833c8004e0026001f800f8014e0882005382d58014e00a6005580a7801560d5a0055809680156091e00558380801560c620055815a80156059202728029c000400a700030029c0e7c00a7048b0029c208c00a707df0029c085c00a7000f0029c002400a701350029c04fc00a7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1382cb8004e000e001381418004e059a001380008004e0006001381cf8004e0916001384118004e0f96001383878004e0912001381a08004e09ee0013824b8004e0dfe) (ReplayFast.packedGroup 0 0x1383e08004e0542))))))
def a11 : List (Nat × Nat) := [(3,0x32f84001da08d03f81840bc05a), (9,0x65f08002c413c08d03f81840bc05a), (53,0x65f03f81b00cc06102f016807c01f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x709000fc007c009b058f002a4001e0f82000783878001e0912000781a08001e0d460007827b8001e1052000782108001e0ef2000781488001e091a00078003801360036004d8029801360e12004d800f801360b1e0054800dc1f040037070f000dc122400370341000dc1a8c003704f7000dc20a400370421000dc1de400370291000dc196c003702af000dc14fc003706cb000dc1c240037058f000f4001e0f82000784148001e0e1e000782448001e0682000783518001e0ef2000780008001e0006000781cf8001e0916000784118001e0f960007827b8001e092e0007837f8001e0e1a0007835f8001e0686000783348001e0fbe000783578001e103e000780048001e001e000783078001e08e2000783aa8001e0cf2000780798001e0036000782b68001e0af6000782c48001e0a8a000780068001e0922000783358001e000e004d80268015e054e0057802b801860ae6006182a5801860e4e006183ae80186057e006180648018608ee006183488125200af07c1002bc122400af0341002bc1c3c00af048d002bc20a400af06a3002bc1de400af00f3002bc006c00af057b002bc162400af0001002bc15b400af000d002bc013400af0191002bc0a9c00af0823002bc000c00af039f002bc122c00af070d002bc1bfc00af04f7002bc1afc00af0343002bc19e400af0491002bc19ac00af0545002bc163c00af0587002bc142c00af00b3002bc108400af07cb002bc125c00af0669002bc1f7c00af0217002bc0b0400af000f002bc196c00af0009002bc053c00af06ad002bc04b400af048f002bc0b2400af02c5002bc03fc00af0701002bc03dc00af01d9002bc124c00af00c9002bc11a400af02a3002bc037c00af0725002bc08b400af025f002bc199400af024f002bc170c00af0519002bc152400af02c3002bc108c00af0789002bc1fcc00af0061002bc1e3400af0015016c401360f82004d8411801360002004d800180136073e004d8245801360e1a004d837f801360e1e004d8244801360682004d827b801360d7e004d81a1801360cf2004d8248801360cd6004d83e580136092e004d8334801360fbe004d810b801360582004d835780136103e004d800480136001e004d83078013608e2004d83aa801361052004d835180136009a005783568015e025a005783808015e0232005780648015e090a005783c28037a009b00090026c20a4009b070f0026c1224009b03410026c13dc009b06a30026c1c34009b05750026c152c009b02f90026c1e9c05f9001b83e08006e01e6001b80568006e0e1e001b82448006e0682001b83518006e09ee001b84148006e0842001b83bc8006e0522001b80008006e0006001b81cf8006e0916001b84118006e0f96001b824b8006e0dfe001b83868006e0d7e001b81a18006e0cd2001b83ef8006e042e001b81608006e0cb6001b81578006e091a001b833c8006e0d96001b80298006e0c3a001b80cf8006e051a001b81ed8006e07b2001b80c78006e0e72001b80ef8006e071e001b81c98006e02f2001b80268006e0922001b800d8015e09ca005783808015e0c72005780968015e0bde005781af8015e06ba005782d08015e0aea005782b98015e0e120057801b80c7a003707c1000dc000400370003000dc0e7c0037048b000dc208c003707cb000dc1c3c00370489000dc0d04003704f7000dc125c003706ff000dc1c34003706bf000dc0d0c00370669000dc1f7c003700c9000dc1c9c0035004d83e0801360e1e004d8244801360682004d83518013609ee004d8414801360842004d83bc801360002004d800180136073e004d8245801361046004d83e580136092e004d837f801360e1a004d835f801360686004d8334801360fbe004d810b801360582004d8007801360012004d833c801360e86004d8006801360f6e004d80fc801360a1a004d82b5801360a5a004d81d380136091e004d80678013607ee004d806f80136009a005782a48015e036202f28029c1f0400a7070d0029c1bfc00a7070f0029c122400a703410029c13dc00a706bf0029c0d0c00a706790029c149c00a700530248401560f8200558387801560912005581a0801560d460055827b80156105200558210801560ef200558148801560c3a005580cf80156031e005580b781ce200a707c10029c0b3400a708230029c1f2c00a7070f0029c122400a703410029c13dc00a704970029c1bfc00a7070d0029c1afc00a703430029c000400a706690029c085c00a702a90029c15fc00a7012d0029c006c0e01000783e08001e001e000780008001e0006000781cf8001e0d7a000781cb8001e0732000781418001e0882000784148001e0e1e000782448001e0682000783518001e0ef2000781488001e0916000784118001e0f960007827b8001e092e0007837f8001e0e1a0007835f8001e0686000783348001e0fbe000783578001e103e000780048001e0c1e000782388001e0eaa0007823a8001e091a0007830e8001e0b0e000782c78001e003e0007809f8001e01e6000780038014e0e4e005382ba8014e0a96005380648014e0f0e0053824a8014e086e0484800fc1f04003f0001000fc000c003f039f000fc122c003f0823000fc1f7c003f0217000fc003c003f070f000fc1224003f0341000fc196c003f0009000fc1a9c003f070701684001e0f82000782c38001e0526000780038007e0506001f815b8007e059a001f80008007e0006001f81cf8007e0916001f84118007e0f96001f83878007e0912001f81a08007e09ee001f824b8007e0dfe001f83868007e0d7e001f81a18007e0cd2001f83ef8007e042e001f832d8007e0cf2001f80a78007e0d5a001f80968007e0a22001f82478007e0592001f83808007e06ca001f81398007e0192001f80528007e056a04bc8009c1f04002700010009c000c0027039f0009c003c002708290009c1c3c002704890009c0d04002704f70009c1a8c002705790009c004c003f0291000fc1de4003f0421000fc1c24003f07c5000fc0e5c0d79) (ReplayFast.packedGroup 3 0x577002ac15e400ab057b002ac15f400ab057f002ac013400ab0187002ac01d400ab0029002ac037c00ab00e1002ac1c9400ab028b002ac16d400ab0519002ac152400ab02bb002ac100400ab02f3002ac0b6400ab02fb002ac0d9400ab0155002ac018c00ab029700d8401360f82004d8411801360f96004d8387801360912004d81a08013609ee004d824b801360dfe004d8386801360d7e004d81a1801360cd2004d80048013601c6004d840f801360d5e004d83a7801360d46004d82538013605ce004d81718013605ca004d82a4801360e2603fa800fc1f04003f0007000fc04fc003f070f000fc1224003f0341000fc1a8c003f04f7000fc20a4003f0421000fc1de4003f0291000fc1234003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10003c000c000f039f0003c122c000f08230003c1f2c000f04f70003c125c000f06ff0003c1c34000f06bf0003c0d0c000f06690003c1f7c000f02170003c0b04000f000f0003c1234000f065b0003c0024000f0007000dc04dc00370139000dc04fc00370141000dc1a9c00370707000dc006c003f001f002ac141c00ab0567002ac0aa400ab) (ReplayFast.packedGroup 0 0x3c1f04000f08290003c1c3c000f04890003c0d04000f06a30003c1de4000f))))
def a12 : List (Nat × Nat) := [(3,0x65f04f81840bc05a), (9,0x32f840016208d03f81840bc05a), (38,0xcbe12e05d02d815c09c04801c407c01c), (41,0x197c2fc0bf05d027c0bc05a)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10009c000c0027039f0009c122c002708230009c1f2c0027070f0009c1224002703410009c13dc002704970009c1bfc0027070d0009c1afc002703430009c19a4002707df0009c085c0027000f0009c196c002700090009c20a4002706790009c1244002700610009c004c00af02c5002bc03fc00af0701002bc03dc00af0365002bc040400af0493002bc032400af0469002bc077400af022d002bc015400af006b002bc0bb400af02ef002bc1d1c00af01a90112401560b42005583938015601e604008009c1f04002700610009c1c34002706ff0009c1c3c002704890009c0d04002704f70009c1afc002703430009c19e4002704910009c007c002700070009c0004002700030009c0e7c0027048b0009c208c002707cb0009c125c002706690009c1f7c002702170009c207c002700090009c003c0027060f0009c11c40027048d0009c196c002708290009c1abc002706a30009c177c002700550009c04b4002707530009c0bb40027066b0009c1684002705750009c15cc002704790009c1d2c002700f30009c1ee4002704010009c18ec002706490009c1d74002702b50009c0d9c0027007b0009c15ac002705890009c004c00af018b03594007e0f82001f80038007e0002001f80018007e1046001f83e58007e0e1e001f82448007e0682001f827b8007e092e001f837f8007e0e1a001f835f8007e0686001f83348007e042e001f840f8007e0012001f80078007e0c1e001f82388007e091a001f84148007e0cf2001f83578007e0d46001f82338007e08a2001f82138007e003e0057802b8018e0922006380308018e00c600658096801960ae2006582ba801960ae60065800c801960ea6006583a3801960e960065823c801960eba006582b5801960b1200658344801960efa006583bd81cf200c707c10031c1c3400c706ff0031c1c3c00c704890031c0d0400c704f70031c1afc00c703430031c19e400c704670031c015c00c704910031c20a400c704510031c000400c700030031c208c00c707cb0031c125c00c706690031c085c00c7048d0031c196c00c700ff0031c1c0400c700f70031c124c00c700590031c11a400c7022d0031c080400c700a10031c142c0d69006183e0801860e1a0061837f801860e1e006182448018606820061827b801860d7e006181a1801860cf20061824880186000e00618411801860f960061824b80186000200618334801860fbe0061810b80186001e0061814f801860082006182a5801860d5a00618096801860d2a0700802bc000400af05290006401560f8200558003801561046005583e5801560e1e005582448015606820055827b80156092e0055837f801560e1a0055835f80156068600558000801560cd20055810b80156001e0055833c8015609220055802e804b200a707c10029c001c00a7000f0029c010400a700010029c152400a700030029c0e7c00a7048b0029c208c00a707cb0029c1c3c00a704890029c0d0400a704f70029c125c00a706ff0029c1c3400a706bf0029c0d0c00a706690029c1f7c00a702170029c0b0400a706ab0029c037c00a706110029c0d6c0f8d001f83e08007e000e001f80008007e0006001f81cf8007e0916001f84118007e0f96001f83878007e0912001f81a08007e09ee001f824b8007e0dfe001f83868007e0d7e001f81a18007e0cd2001f83ef8007e042e001f81608007e001e001f809e8007e0282001f800f8014e0a92005380208014e01be005381ad8199a003f07c1000fc0504003f013d000fc0004003f0003000fc0e7c003f048b000fc208c003f07cb000fc1c3c003f0489000fc0d04003f04f7000fc125c003f06ff000fc1c34003f06bf000fc0d0c003f0669000fc1f7c003f0217000fc0b04003f000f000fc1234003f0009000fc20a4003f0679000fc1aac003f06a3000fc006c003f00df000fc1844003f035b000fc033c003f00c9000fc034c003f07c7000fc123c003f0495000fc1394003f0285000fc0994003f00bb000fc17c40f11001b83e08006e000e001b80008006e001e001b80048006e1052001b82448006e0682001b835f8006e0686001b83878006e09ee001b83578006e0d46001b83868006e0b3e001b82da8006e0a3a001b83f48006e0036001f82398007e0eae001f823c8007e08f6001f83d38117a003707c1000dc04f400370135000dc001c00370823000dc1f2c0037070f000dc122400370341000dc13dc00370497000dc1bfc0037070d000dc1afc00370343000dc000400370669000dc1f7c0037000f000dc196c00370009000dc038c0037081f000dc1a8c0037049b000dc19440037003b000dc10cc09d5000783e08001e0002000780018001e073e000782458001e1046000783e58001e0e1e000782448001e06820007827b8001e092e0007837f8001e0e1a0007835f8001e0686000783348001e0fbe0007810b8001e0582000780078001e091a0007832d8001e0012000784148001e0cf2000783518001e0522000783bc8001e0842000780038006e08ce001b82288006e0a6e001b800d8007e0bb2001f830e8007e07a6001f81ec8007e031e001f82268007e0bba001f81108007e0e72001f82868007e0ad6001f83f08007e00b2001f82b18007e0742001f81d58007e075a001f81c98007e0192001f80a08007e08d2001f80fc8007e01be001f80708007e0182001f83a38007e0a92001f80d880bca003707c1000dc20a40037070f000dc122400370341000dc1a8c00370779000dc0a44003704f7000dc196c003702af000dc1afc00370007000dc119c00370537000dc1b2c0037070d000dc114400370421000dc000400370003000dc208c003707cb000dc125c003706ff000dc0d0c00370669000dc1f7c00370217000dc0b040037000f000dc123400370009000dc141c00370567000dc15e40037057d000dc014c0037044b000dc101c0037080f000dc1f2400370141000dc0f4c003703ad000dc037c00370773000dc176c00370519000dc152400370393000dc06c405e5) (ReplayFast.packedGroup 3 0x1780018005e073e001782458005e1046001783e58005e0e1e001782448005e06820017827b8005e092e0017837f8005e0e1a0017835f8005e0686001783348005e0fbe0017810b8005e0582001780078005e0cb6001780048005e10520017833c8005e0d46001781668005e0e860017820f8005e001a001782b58005e0a5e001782968005e08d2001782478005e0112001780678005e012a0017802a8005e01520017805a8005e01e6001780948005e01be001780298005e01c2001783708005e0b6a001782e18005e016e001783f48005e023e001782498005e09ca001781648005e00e6001782f58005e0bd20017834d8005e002e005781f58015e050a01c88009c1f040027001f0009c001c0027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f70009c125c002706ff0009c1c34002706bf0009c0d0c002706690009c1f7c002702170009c0b040027000f0009c0024002708290009c19e40027001f0009c005c002704910009c004c0037013d000dc04fc00370141000dc014c0037066b000dc006c00af07e9002bc037c00af035d038f4005e0f820017800f8005e056e001780038005e0002) (ReplayFast.packedGroup 1 0x9c1f04002700070009c0004002700030009c0e7c0027048b0009c208c002707cb0009c1c3c002704890009c0d040027))))
def a13 : List (Nat × Nat) := [(3,0x32f827c0bc05a), (9,0x32f82f80bc05a), (41,0xcbe1700a701780b402f), (42,0x8003881b80d806102f01600a003f), (48,0xcbe17e07f01780b402f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1381e38004e08d20013821a8004e056a001381d88004e0f46001383bc8004e0032001380fd8004e0286001380a28004e0f860013831f80b92000f07c10003c000c000f08230003c1c34000f06ff0003c1c3c000f04890003c0d04000f04f70003c1afc000f03430003c19e4000f04910003c1f3c000f08290003c1a8c000f04670003c109c000f04510003c0004000f03610003c1194000f00090003c0afc000f00070009c003c002702bd0009c045c0027073d0009c04bc0027064d0009c04c4002705730009c0b1400270013000bc1954002f0749000bc1594002f04f1000bc0934002f063d000bc1414002f05bf000bc14f4002f03e5000bc0bec002f03c7021a4004e0f82001384148004e0e1e001382448004e06820013827b8004e0d460013835f8004e08ce001382138004e0e1a001382288004e0dfe001381a18004e0cf2001380648004e018e001380658004e0916001382478004e0426001382af8004e09c6001383778004e0a6e005c8007c1f04001f08230007c1c34001f06ff0007c1c3c001f04890007c0d04001f04f70007c1afc001f03430007c19e4001f04910007c1f3c001f08290007c1a8c001f04670007c109c001f04510007c0004001f03610007c1194001f07cb0007c125c001f04950007c1394001f07e10007c204c001f039f0007c0034001f04630007c1f7c001f07eb0007c1f94001f059f0007c11a4001f01fd0007c101c001f07ed01114001e0f820007815f8001e0006000783868001e0dfe000783878001e0912000781a08001e09ee0007835f8001e06860007833c8001e0922000782338001e0002000781b08001e08ca000784148001e1046000783e58001e092e000780a08001e000e000f824a8003e09ca000f83f08003e1026000f81cf8003e08c6000f80068003e0582000f83ef8003e0fd6000f82cf817ea001b07c10006c0e7c001b03dd0006c20a4001b070f0006c1224001b03410006c13dc001b06a30006c1afc001b04670006c109c001b070d0006c1144001b03430006c1bfc001b06550006c1d24001b04f50006c0934001b05bd0006c14f4001b02bb0006c07f40461000783e08001e02860007815f8001e1046000783e78001e1052000783878001e0912000781a08001e09ee000783518001e0d7e000782338001e084e000783868001e08a2000780048001e0dfe000781a18001e0cf20007815e8001e0e7a00078003800360caa000d83a4800360aca000d80278003609e2000d8126800360a0a000d82c4800360b7e000d829e800360576000d81138003607ca000d81f08003609c6000d815880036078e000d823480036086a000d8247800360f86000d806680bda000f07c10003c050c000f01410003c0afc000f08290003c1c3c000f04890003c0d04000f04f70003c1a8c000f06bf0003c119c000f04270003c1c34000f04510003c208c000f06ff0003c0d0c000f06790003c1aac000f07cb0003c0b04000f07df0003c0324000f00c70003c122c000f048f0003c0e7c000f02130003c157c000f04e30003c118c000f02230003c161c000f02b10003c07f4000f02710003c11a4000f02c30003c02fc000f01050003c17040c21000383e08000e1046000383868000e0dfe000383878000e0912000381a08000e09ee0003835f8000e06860003833c8000e0922000383e78000e1052000383518000e08ce000382138000e08a2000380008000e06c2000382328000e0d56000383e58000e092e000382b38000e0552000382bd8000e10260003810f8000e0c2e000382718000e089a000380fe8000e08c6000382478000e0776000382348000e021e000383798000e0d5a000381608000e0fbe0003805f8000e0282000383f58000e01c20003806381392000307c10000c20a4000308230000c1c34000306ff0000c1c3c000304890000c0d04000304f70000c1afc000303430000c19e4000307cb0000c125c000306a30000c0004000702c10001c085c000707df0001c19a4000700030003c0e7c000f00130003c159c000f02a90003c15ec000f000d0003c1244000f00070007c119c001f07c90007c1144001f04270007c137c001f04070007c1134001f048f0007c0804001f02b50007c053c001f04690007c0504001f01450007c1f8c001f00df0007c0434001f05c303234001e0f82000783868001e0dfe000783878001e0912000781a08001e09ee0007835f8001e06860007833c8001e0002000780098001e0ace000780068001e0922000781548001e000e000f84118003e0f96000f824b8003e0cd2000f810b8003e103e000f80048003e001e001783078005e08e20017832d8005e0d5e0017800b8006e0036001f80308007e03f6001f80968007e01fe001f83808007e00d6001f808c8007e05da001f82a081922003707c1000dc005c0037070d000dc1bfc0037070f000dc122400370341000dc13dc003706bf000dc0d0c00370679000dc000400370013000dc159c0037000d000dc1244003702a9000dc141c00370007000dc000c00370823000dc1f2c00370497000dc19a4003707df000dc085c003702c1000dc003c0037065b000dc0abc00370135000dc04f40037013f000dc0504003706a7000dc014c003700df000dc0384003705b5000dc146400370803000dc0aec00370401000dc0ac400370365000dc027c0037001b000fc01ac003f0043000fc0ae4003f05a7012d4006e0af2001b82838006e0012001b83878006e0912001b81a08006e09ee001b81768006e05a6001b81748006e0b4e001b80aa8006e0362001b80d18096a002f07c1000bc1c34002f06ff000bc1c3c002f0489000bc0d04002f04f7000bc1afc002f0343000bc19e4002f0001000bc004c002f0567000bc0034002f0491000bc15dc002f02a9000bc001c002f0003000bc0e7c002f048b000bc208c002f07cb000bc125c002f0669000bc1f7c002f0217000bc003c002f048d000bc0024002f035d000bc0324002f0075000bc1c04002f012d000bc04fc002f0707000bc1c7c05bd) (ReplayFast.packedGroup 3 0x2b1000bc07f4002f03c7000bc0f14002f040d000bc07ec002f0469000bc0aec002f03e5000bc04d4002f0137000bc050c002f0435000bc00d4002f07c3000bc00ec002f002b01724004e0f82001384148004e0002001381b08004e0912001381a08004e0d7e001382338004e0dfe001383878004e09ee001381a18004e0e1a0013832a8004e0aca001384098004e0e92001382328004e057a0013839e8004e03c20013833c8004e09220013808b8004e000e001380018004e1046001383e78004e0d46001382138004e08a2001380048004e09e2001381268004e0c7a001382828004e0b12001382df8004e0a7a001383588004e0576001381138004e07ca001381f08004e09c6001382268004e0562))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3430009c19e4002704910009c045c002700030009c208c002707cf0009c1a8c002704670009c109c002704510009c0024002706550009c1d24002705650009c013c002708130009c004c002f03b3000bc0eec002f07a3000bc1e0c002f042f000bc1914002f0223000bc0a14002f074b000bc142c002f0293000bc1624002f0539000bc0064002f) (ReplayFast.packedGroup 1 0x9c1f04002704890009c0d040027070f0009c0004002703610009c1194002708290009c1c34002704f70009c0af40027073d0009c0784002706ff0009c1afc0027))))
def a14 : List (Nat × Nat) := [(0,0x197c0bc05a), (1,0xcbe0fe05f82000c005e), (3,0xcbe0fe04001b40c005e), (6,0x32f84001d80eb06b83340e0060), (7,0xcbe0fe07601a80c005e), (9,0x197c1fc08003801ac0c005e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1382328004e0e1a001384148004e0eea001383518004e09ee0013820f8004e0e86001381668004e0566001380048004e057a0013839e8004e0ede001380f08004e04ae001381548004e0af2001382bd8004e0a4e001382988004e102e001382f48004e059200138009800ae0f06002b81da81e02002707c10009c208c002707cb0009c1c3c002704890009c0d04002704f70009c125c002706ff0009c1c34002706bf0009c0d0c002706550009c19a4002700010009c01dc002700030009c1f540027001b0009c00ac0027001f0009c0dbc002700170009c004c0e3d002b83e0800ae0036002b840f800ae0012002b8307800ae08e2002b8411800ae0f96002b8387800ae0912002b81a0800ae09ee002b824b800ae0dfe002b8386800ae0d7e002b81a1800ae0caa002b8334800ae0002002b803b800ae0006002b83ea800ae0d56002b8357800ae0c92002b8176800ae00a2002b82a4800ae00b6002b8041800ae01d6002b836181842003f02b7000fc140c003f003b000fc0204003f00af000fc01fc003f035300524006e0f82001b80048006e0912001b81a08006e01c6001b84118006e103e001b835f8006e0686001b83878006e09ee001b83578006e0d46001b80208006e05da001b822f8006e0ca2001b823c8006e0eae0472800bc0004002f02b3000bc0024002f0823000bc16d4002f0549000bc1ee4002f02ed000bc0bf4002f002f02634004e0f82001384118004e0f96001383878004e0912001381a08004e09ee0013824b8004e0dfe001383868004e0d7e001381a18004e0caa001383348004e0006001383ea8004e0d560013805a8004e01e60013836181842001f05490007c1474001f01c5017a4000e0f82000382448000e0682000383878000e0002000381b08000e08ca000381598000e1052000383868000e0dfe0003827b8000e0d7e000381a18000e0cf2000383518000e08ce000382138000e0006000f81668003e0e86000f82948003e1026000f83ba8003e073e000f80038003e0426000f82478003e001a000f80888003e057a000f81368003e0e7a000f812b817a2001b07c10006c0e7c001b00070006c0eec001b04890006c0d04001b06bf0006c119c001b05290006c1f2c001b070f0006c13dc001b04970006c0d0c001b070d0006c1bfc001b04950006c0034001f07c10007c20a4001f070d0007c1f2c001f070f0007c1224001f03410007c13dc001f04970007c1afc001f03430007c1bfc001f04950007c07ac001f04e50007c119c001f039f0007c001c001f02130007c0854001f03bb0007c0ef4001f02b50007c118c001f05290007c1d0c001f02cd0007c1a8c001f04270007c1144001f00090007c003c002704070009c17d40027053d0009c15ec002705870009c1fb4002702790009c1ed4002705490009c1474002703f30009c0f24002701c50009c07e40027074b017a4003e0f82000f84118003e0f96000f83878003e0912000f81a08003e09ee000f824b8003e0dfe000f83868003e0d7e000f81a18003e0cd2000f833c8003e1052000f84108003e08d2000f805e8003e091e000f82948003e0eea000f837e8003e0e86000f81668003e0d46000f82138003e08a2000f80048003e0562000f80ff8003e0786000f81e28003e03f2000f83c18003e0e22000f83da8003e0bd2000f83a58003e0552000f82bb8003e0af2000f81648003e001e001380688004e038a0013817b8004e05ae0013817a8004e0aa60013807d8004e0a92041c8007c1f04001f08230007c1f2c001f070f0007c1224001f03410007c13dc001f04970007c1bfc001f070d0007c1afc001f03430007c19a4001f07df0007c0b04001f06790007c123c001f00e10007c03ac001f012b0007c0134001f05d5008f4001e0f82000782448001e06820007835f8001e08ce000782948001e1052000783878001e09ee000783518001e084e000783868001e08a2000782268001e0fde02228001c1f04000708290001c1c3c000704890001c0d04000704f70001c1a8c000706bf0001c119c000704270001c1c34000704510001c0004000703610001c1194000708230001c1bfc000703430001c19e4000707cb0001c125c000700030003c1254000f07e10003c003c000f08130003c0eec000f02350003c1134000f02230003c1954000f02930003c07f4000f07df0003c1f9c08d1000383e08000e000e000384118000e0e1a0003837f8000e0e1e000382448000e06820003827b8000e0d7e000381a18000e0cf2000382488000e0f9e000384148000e0d46000382338000e084e000382288000e0002000381b08000e08ca0003808b8000e0026000383ef8000e0006001782b68005e0ac6001782af8005e08d20017800b8006e0066001b80978006e0b3e001b83938006e0fe2001b84178006e056a001b81e380882002f07c1000bc1c34002f06ff000bc1c3c002f0489000bc0d04002f04f7000bc1afc002f0343000bc19e4002f048f000bc208c002f07df000bc0b04002f0141000bc0514002f00df000bc0384002f05c3000bc02fc002f03f9000bc118c002f039f02454000e0f82000380098000e0e1a0003837f8000e0e1e000382448000e06820003827b8000e0d7e000381a18000e0cf2000382488000e00020003808b8000e000e000384118000e0f9e000382338000e06c2000384148000e1026000380018005e056a001781098005e091e001783f88005e0b3e001782e18005e03f6001780a28047a000707c10001c20a4000700010001c0d84000704890001c0d04000706bf0001c119c000708130001c0e7c000704630001c208c000700130001c1f7c000702c10001c1c340007070f0001c13dc000702bd0001c1cf4000706ff0001c0d0c000706790001c1244000701170001c001c00070003000bc1f3c002f06a3000bc109c002f0451000bc1194002f0009000bc1bbc002f044d000bc088c002f0589000bc14dc002f01fd000bc11a4002f00bf000bc0384002f0141000bc04bc002f064d000bc1fcc0031) (ReplayFast.packedGroup 3 0x170028c13fc00a302ed0028c0dcc00a300af001d4010e0f82004384118010e0f96004383878010e0912004381a08010e09ee0043824b8010e0dfe004383868010e0d7e004381a18010e0caa004383348010e00360043840f8010e0012004383078010e08e2004380018010e0faa004380718010e0d56004383578010e0c22004380758010e01e60043838f8010e0c92004381778010e07f602ec8015c1f040057070f0015c1224005703410015c1a8c005708290015c13dc0057041f0015c1c34005707430015c0024005707830015c078c005703c90015c1ce4005707b50015c0574005705790015c15ec0f01001383e08004e073e001382318004e0912001381a08004e0e1e001380008004e06c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x495000bc07ac002f002b000bc14c4002f001b000bc0aa4002f04e5000bc0e7c002f0463000bc1dd4002f06fd000bc1a8c002f041f000bc1d0c002f02cd000bc208c002f0003000bc1f54002f02b3000bc0024002f0679000bc205c002f05e9000bc1954002f02c9000bc0984002f00b9000bc123c002f0091000bc010c002f05b5000bc1524002f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x527000bc1224002f0341000bc1c3c002f0001000bc0d84002f0465000bc20a4002f070d000bc1f2c002f04f7000bc125c002f06bf000bc0d0c002f06ff000bc004c002f) (ReplayFast.packedGroup 0 0xbc1f04002f))))))
def a15 : List (Nat × Nat) := [(1,0x32f82000c005e), (3,0x65f07f8370190060), (6,0x197c1fe0d706682000d4060), (7,0x1d80bc05802b815409004601c4062010), (9,0x197c2000ff06682000d605e), (11,0x32f84001fe0f606682fc10005e), (13,0x65f057027812000f), (15,0x9e04001b80c205e028013c09404901f007c03400e), (21,0x197c2000ff06b8334194091)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ff0017c1c3c005f04890017c0d04005f04f70017c1afc005f03430017c1c34005f02ad0017c10f4005f06a30017c20a4005f00010017c0d84005f06af0017c19c4005f07b30017c1954005f07a90017c0a84005f05050017c1d64005f05470017c113c005f06cd0017c0024005f07030017c1e6c005f00030017c023c005f08230017c01c4005f06790017c004c005f04910017c1f3c005f07d50017c0adc005f00e30017c207c005f07cb0017c125c005f00170017c02a4005f071f0017c1ee4005f02b10017c1684005f002f0018c03ac006301410018c03c4006301fb0018c04b4006301170018c0b14006304e50018c1f740063009f0018c0ebc0063072d0018c0a0c006306050018c034c0063047b0018c0c9c0063075b0320400be0f82002f837f800be0e1e002f8244800be0682002f827b800be0d7e002f81a1800be0e1a002f832a800be1046002f833c800be0922002f83e7800be0f96002f824b800be0cae002f8335800be01ba002f8064800be0642002f805d81392002f07c1000bc1bfc002f070f000bc1224002f0341000bc13dc002f06bf000bc0d0c002f070d000bc1954002f0823000bc19e4002f0491000bc1f3c002f0003000bc1f54002f07cb000bc125c002f013f000bc03cc002f0657000bc19ac002f00dd000bc0324002f04e5000bc02ec002f0377000bc177c0641001383e08004e0912001381a08004e0e1e001380008004e06c2001382328004e10520013835f8004e06860013827b8004e0d5e001383518004e0e1a001380098005e087a001782458005e03b6001783388005e002e002f83d4800be0af20792800bc1f04002f0003000bc0004002f0013000bc122c002f008f000bc208c002f0071000bc0d84002f0489000bc0d04002f06bf000bc0d0c002f070f000bc13dc002f06af000bc19c4002f070d000bc10f4002f0465000bc20a4002f0775000bc1f54002f02b7000bc0024002f07cb000bc125c002f06ff000bc005c005f05270017c14c4005f001b0017c00bc006300a70018c206c006300af0018c02d4006300f30018c1954006306670018c1524006302ed0018c19f405f9002f83e0800be002e002f8293800be0a62002f800d800be0af2002f8154800be103e002f8004800be0c1e002f8238800be0006002f8000800be0026002f8245800be011e002f8411800be00e2002f8244800be0682002f8387800be06c2002f8232800be0e1a002f8414800be0eea002f837e800be0faa002f8071800be0dfe002f827b800be0d7e002f81a1800be0cf2002f8357800be0f96002f824b800be0b62002f82da800be0a06002f8324800be05de002f8176800be0e62002f81fd800be0106002f8075800be024a002f8333800be0caa002f8376800be091e002f808a800aa002f07c1000bc1224002f0341000bc1c3c002f0001000bc0d84002f0465000bc20a4002f070d000bc005c005f02930017c1e44005f07c10017c000c005f00170017c140c005f05b50017c16c4005f05a10017c1224005f03410017c1afc005f03430017c1c34005f06ff0017c1f2c005f070f0017c13dc005f04970017c0004005f03610017c1194005f08290017c1a8c005f041f0017c1ed4005f02570017c124c005f076f0017c0b34005f07430017c09e4005f03f30017c0b24005f04130017c207c005f00090017c183c005f04710017c004c005f048b0017c023c005f08230017c01c4005f07750017c1bf4005f02b30017c038c005f06af0017c1d44005f06490017c0bbc005f04730017c126c005f002b0017c0494005f04c90017c1cd4005f00310017c0bb4005f04590017c0ff4005f074b0017c1d04005f009d0017c0e2c005f0045039d400ae0f82002b8386800ae0dfe002b8387800ae0912002b81a0800ae09ee002b835f800ae0686002b833c800ae091e002b8004800ae07f2002b808f800ae0caa002b806a800ae009e02ea800bc1f04002f070d000bc1bfc002f070f000bc1224002f0341000bc13dc002f06bf000bc0d0c002f0679000bc20a4002f06a3000bc107c002f0001000bc0d84002f0465000bc1dbc002f0413000bc123c002f02cd000bc1d0c002f0279000bc0b24002f06af000bc004c002f048b000bc19c4002f043d000bc208c002f0003000bc1f54002f02b7000bc1b54002f081b000bc04a4002f0655000bc19ec002f05c301fc4004e0f82001382448004e0682001383878004e0002001381b08004e08ca001383868004e1052001383ba8004e0dfa001383518004e09ee0013820f8004e1046001380018004e0faa0013815b8004e00120013840f8004e0dfe0013835f8004e06860013833c8004e0d5e001383e58004e092e001381cf8004e08c6001380098005e092a001782728005e03d6001780378005e0056001783078005e08e20017800b800be0f6a002f8209800be058a002f81e2800be0796002f8129800be091e002f8234800be0122002f8045800be017a002f8054800be015a002f8084800be0972002f8083800be0aaa002f813f800be054a002f82d9800be0ba6002f82a7800be0aa2002f8211800be08c2002f816d800be05fe002f8240800be0302002f80bf800be08f2002f8144800be02da002f836f800be0ea6002f8172800be005e0038800bc1f04002f0489000bc0d04002f070f000bc0004002f0361000bc1194002f0829000bc1c34002f07cb000bc13dc002f0497000bc1afc002f0343000bc1bfc002f0013000bc1254002f01eb000bc00ac002f039f000bc118c002f0823000bc1394002f006f000bc1bf4002f02a9000bc15e4002f0527000bc14c4002f00170028c0b1400a302530028c014400a704f5032a401460f8200518001801460e1a0051837f801460e1e005182448014606820051827b801460d7e005181a1801460cf2005182348014601160051800d801461046005183ea80146000200518004801460f960051824b801460cd2005180218014605de00518176801460aa2005182a481072008705030021c1004008700af0021c02d40d41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x398387800e606c200398232800e60522003982c5800e60eee003981cf800e60d46003983ac800e60e1a00398227800e6056600398004800e609ee003982bc800e60b8e003983e2800e60d1600398146800e6032a003980bd800e602e6003980ae800e60e5a0039813f81112006307c10018c162c0063070f0018c1224006303410018c1a8c006304f70018c20a4006304210018c0a44006307590018c1c340063070b0018c15e40e11002f83e0800be0e1e002f8244800be0682002f8351800be1052002f83ac800be0002002f81b0800be0d7e002f81a1800be09ee002f8357800be0e1a002f8156800be0ce2002f821e800be0f52002f82bc800be005e00318148800c6084207088017c1f04005f) (ReplayFast.packedGroup 2 0x6307c10018c1c3c006304890018c0d04006306a30018c20a4006307590018c1c340063044f0018c0acc006300090018c13dc006304210018c162c00630031001cc00e4008b06610022c1e04008b015d0022c1ce4008b038f0397400e60f8200398018800e6105200398244800e60682))))
def a16 : List (Nat × Nat) := [(9,0x65f08003fc10005e), (11,0x197c2c20fe07802b015009e040017809a030), (21,0x65f0be04001f809e04802000f405c02d813407801e), (23,0xcbe10004882000bc04d), (24,0x65f066827c12205b), (33,0x4001b80c205e02d81600a004f02300f803e00e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0035c12a400d70499021c4008e0f82002382458008e073e002382318008e1046002383868008e0dfe002383878008e0912002381a08008e09ee0023835f8008e06860023833c8008e0922002383e78008e0006002383ea8008e0002002380718008e10520023840f8008e0d5e002383a78008e0f960023824b8008e0d460023809f8008e015a0023805a8008e01e6002383318008e0bbe002383fc8008e00fa0023821c8008e022e002381b68008e000a0023824c8008e09ca002382548008e06ee00238046812e2002b07c1000ac20a4002b0009000ac1c3c002b0489000ac0d04002b06a3000ac1c34002b0039000ac1e04002b058d000ac0a4c002b057b000ac142c002b027f000ac0004002b002f000ac122c002b0031000ac0e7c002b0463000ac1d64002b0823000ac1bfc002b04f7000ac1afc002b0343000ac19e4002b0013000ac1244002b07cf000ac000c002b07d5000ac0d84002b0465000ac1abc002b0053000ac04fc002b00ab000ac02b4002b00b5000ac03cc002b0129000ac016c002b006b000ac0014002b012f000ac1934002b0131000ac0194002b059d000ac167c002b02c5000ac11e4002b0753000ac1274002b008d000ac008c002b00150036c01b400df06550037c1d2400df04f10037c1bb400df02bf031f401b60f82006d8244801b60682006d8071801b60cfe006d8231801b61046006d8386801b60dfe006d8387801b609ee006d835f801b60686006d833c801b60922006d83e7801b60faa006d8414801b60f96006d824b801b60d46006d8160801b60bf6006d8368801b609ca006d815d801b6017e006d8061801b60fe2006d8234801b608fa006d812f801b6049e006d83d680caa000b07c10002c122c000b039f0002c118c000b08230002c1c34000b06ff0002c1c3c000b04890002c0d04000b04f70002c1afc000b03430002c19e4000b04910002c1f3c000b00030002c1f54000b00010002c0d84000b04650002c0024000b08290002c207c000b07cb0002c125c000b01170002c043c000b03750002c1254000b04e50002c123c000b02370002c01bc000b06ed0002c1ef4000b06550002c1f64000b06390002c170c000b051d0002c035c000b00370002c0364000b034b0002401ae0f82006b8079801ae027e006b8231801ae1046006b8386801ae0dfe006b8387801ae0912006b81a0801ae09ee006b835f801ae0686006b833c801ae0922006b83e7801ae0006006b83ea801ae0002006b81b0801ae08ca006b8414801ae0d5e006b83e5801ae092e006b8251801ae0602006b83a9801ae011a006b823c801ae00ca006b808b801ae021e006b8272801ae091e006b8037801ae0dda006b825c801ae0caa006b83ec801ae01b606388032c1f0400cb00010032c208c00cb070d0032c1bfc00cb070f0032c122400cb03410032c13dc00cb06bf0032c0d0c00cb06790032c124400cb07cf0032c19bc00cb08290032c04bc00cb064d0032c15cc0eb9005b83e08016e0002005b84118016e0e1a005b837f8016e0e1e005b82448016e0682005b827b8016e0d7e005b81a18016e0cf2005b82488016e0f9e005b83378016e0006005b84148016e0d5e005b80498016e06da005b82518016e025e005b83268016e0ea6005b82b98016e0eba04788029c0adc00a703ff0029c029400a700930029c02340601003983e0800e6000200398017800e6091600398018800e6073e00398231800e6104600398386800e60dfe00398387800e60912003981a0800e609ee0039835f800e606860039833c800e6002600398248800e60f9e00398001800e60faa003981b0800e608ca00398004800e601c600398414800e60d46003981da800e6077e003980ae800e602c6003980b4800e60e72003983c5800e603c6003980a5800e600b60039835b800e600c600398160800e600c20039833f800e600a600398022800e60f2a003982a0800e6028200398154800e60072006581b6807ea00c307c10030c208c00c3070d0030c1bfc00c3070f0030c122400c303410030c13dc00c306bf0030c0d0c00c306790030c124400c307cf0030c000c00c307d50030c000400c3005700304018e0f82006384148018e0912006381a08018e0d7e006381a18018e0e1e0063827b8018e0e1a0063837f8018e09e206548030c1f0400c300030030c140c00c308230030c1c3400c306ff0030c1c3c00c304890030c0d0400c304f70030c1afc00c303430030c19e400c304910030c1f3c00c307d50030c000400c300e30030c207c00c306af0030c1a8c00c302c10030c011400c307550030c1bac00c304710030c024c00c304990030c1c7c00c3043903314016e0f82005b83878016e0912005b81a08016e0d46005b84148016e0eb2005b84118016e0e1a005b837f8016e09ee005b835f8016e0686005b833c8016e0922005b83e78016e0006005b83ea8016e0002005b80718016e103e005b83578016e0f06005b83d18016e0e8e005b832a8016e00a6005b82818016e00ae005b80228016e0eaa005b83758016e08e2005b80498016e0932005b838f8016e087206628022c1f04008b06ff0022c1c3c008b04890022c0d04008b04f70022c1afc008b03430022c1c34008b06550022c01440089005780a08015e01e6005783fc8015e06da071e8029c1f0400a706ff0029c1c3c00a704890029c0d0400a704f70029c1afc00a703430029c1c3400a706550029c19e400a704910029c208c00a700030029c1f5400a700010029c038c00a7067f0029c014400a700450029c050400a700f30029c009c00a700930029c0db400a7064d01874009e056e0027832e8009e0152002783dc8009e004e03008028c146400a3051d023f401160f820045837f801160e1e004582448011606820045827b801160d7e004581a1801160e1a0045832a8011610460045833c801160922004583e7801160f960045824b801160cae004582fd8011601ba0045827280116018600458065811fa00730141001cc03cc0073066f001cc19740621) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x15801880056073e00158231800560e1e0015824480056068200158351800561052001583ac800560e1a001582278005610460015837f8005609ee0015835f8005606860015833c80056002600158248800560f9e001580048005601c60015840f800560d5e0015800a8007e0e5a001f835d8007e02d6001f81418007e077a001f81df8007e02ba001f81498007e0b0e001f82c68007e003e002d809f800b6015a002d8011800b60066002d8097800b600ca002d802d800b60b36002d823c800b60ea6002d83ad800b60946002d822c800b6005a00368011c0b240047010f0011c09cc091d001f83e08007e1046001f83e78007e0006001f83ea8007e056e001f80008007e0912001f81a08007e01c6001f840f8007e0d7e001f81a18007e0e1e001f827b8007e0d5e001f83a78007e0d46001f81ff8007e014a001f80298007e0126001f81b78007e06d6001f80468007e0ae2001f800f8008e09520023824c810e2002b07c1000ac0004002b002f000ac122c002b0031000ac0e7c002b0463000ac208c002b070d000ac1bfc002b070f000ac1224002b0341000ac13dc002b06bf000ac0d0c002b0679000ac004c002b0491000ac1f3c002b0003000ac1f54002b02b7000ac0024002b00e3000ac20a4002b081f000ac1abc002b074f000ac1a8c002b027f000ac00e4002b0781000ac0a4c002b058d000ac0054004705710011c008c00d703ff0035c029400d700930035c0dbc00d7036b0035c023400d7) (ReplayFast.packedGroup 0 0x1583e080056000200158017800560916))))
def a17 : List (Nat × Nat) := [(2,0x32f85f82e014e08e03f816009c04602000f605e02e013004001d), (10,0x197c2000b004e024410005e), (17,0x3b584001d80dc05e01fc0f605b), (19,0xb0027813809804001c40c205e02e014009e01e), (34,0xcbe5d10b803f81e00ac05402000a0049), (40,0x5d105602a00e2031), (43,0x5c410007f03881b80c205e02d814009e01f), (48,0xcbe0fe05602a0138080038817809201f), (49,0xcbe10007703b0160070), (50,0xcbe5fb0bf03f817c0b004702000f405e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d814e800b60dfe002d8387800b60912002d81a0800b609ee002d835f800b60686002d8386800b60caa002d8010800b61052002d8351800b60ef2002d81cf800b608c6002d8005800b60842002d8384800b60afa002d82bc800b60aee002d8154800b60002002d81b0800b608ca002d82a2800b60eee002d80a0800b6027e002d809d800b6002a002d833c800b60026002d8248800b61046002d8001800b60faa002d8159800b60012002d815f800b6038a002d814d800b6005a002f83ec800be0b6a002f82e1800be0a92002f81ff800be05fa002f81b78019a005b07c10016c1c34005b06ff0016c1c3c005b04890016c0d04005b04f70016c1afc005b03430016c19e4005b07cb0016c125c005b04930016c1394005b03dd0016c031c005b07370016c123c005b02190023400860f82002180a080086026e002181cf8008608c60021800580086103e0021800480086002a002183078008608e200218411800860e1a0021837f800860e1e002182448008606820021827b800860d7e002181a1800860cf200218009800860922002183e7800860006002183ea800860d5e002183e580086092e002183a98008608f200218010800b60036002d801a800b608be002d8027800b60caa002d82a4800b60fb2002d82fb800b60cae002d81c081392004307c10010c05040043039f0010c118c004304890010c0d04004306bf0010c0d0c0043070f0010c13dc004306af0010c207c004300090010c00540043060f0010c11c4004307550010c004c004308230010c000c004307d50010c0084005b05a50016c16b4005b05ab0022400860f8200218387800860912002181a08008609ee00218414800860e1a002183a380086073e002182318008600160021840f8008600120021800a800860c1e00218238800860d7e002181a1800860d5e002183a980086028a00218001800860002002181b08008608ca0021837f800860cf200218010800b60582002d822a800b6009e002d8376800b60492002d823d800b6091e002d815f800b60a42002d80488047a004307c10010c1c3c004304890010c0d04004304f70010c20a40043070d0010c1d1c0043039f0010c118c004300150010c0004004303610010c1194004300090010c1bfc004306bf0010c0d0c004306790010c1f2c004304970010c1954004300210016c0aec005b00bf0016c02e4005b00c30016c11a4005b04930016c0ba4005b01e10016c0954005b01a30112400860f820021837f800860e1e002182448008606820021827b800860d7e002181a1800860e1a0021832a80086105200218351800860e96002183a380086053e002180a080086027e0021800a8008610460021833c80086002600218248800860f9e00218001800860faa00218000800860566002180048008601ba00218070800860b6a0021828e80086057e002181ff800860fae0021817580086056a002182478008602ca002182c98008609fa002180e280086008e002180da81cda001707c10005c0054001708230005c1c34001706ff0005c1c3c001704890005c0d04001704f70005c1afc001703430005c19e4001700130005c1244001707cf0005c000c001707d50005c0adc001700010005c0d84001704650005c0024001700e30005c20a40017081f0005c1abc0017074f0005c1a8c001702910005c140c001705710005c1fe4001701350005c04ec0017013f0005c0504001703ff0005c1f5c001700a50005c0dbc0017048f0005c0ac40017008b0005c0d540017008d0005c00f40017003b0005c1654001704690005c0a2c001703470005c006c001706510005c002c004304d70010c11cc004304a10010c0084005b07570016c172c005b05910016c11e4005b01830016c1204005b016d0016c108c005b001f0016c1bb4005b050f0016c1954005b00dd0016c1504005b05c30016c1214005b005f00344007e0f82001f82448007e0682001f835f8007e0686001f83558007e0e1e001f827b8007e0f96001f81508007e0b4a0610800ac1f04002b0823000ac1c34002b06ff000ac1c3c002b0489000ac0d04002b04f7000ac1afc002b0343000ac19e4002b0013000ac1244002b07cf000ac000c002b07d5000ac0adc002b0001000ac0024002b0829000ac1a8c002b044f000ac1d64002b002f000ac122c002b039f000ac118c002b0031000ac0054003f0547000fc1c0c003f0705000fc1794003f070b000fc0584003f0655000fc1414003f0579000fc0a84003f05c7000fc1cb4003f027f000fc007c005b002d001bc140c006f07f9001bc015c006f013f001bc0374006f03550052400b60f82002d837f800b60e1e002d8244800b60682002d827b800b60d7e002d81a1800b60e1a002d832a800b61046002d833c800b60922002d83e7800b60006002d83ea800b60002002d8071800b60cfe002d823a800b6008a002d80a0800b601ce002d8337800b6025e002d8326800b60262002d840a800b60b3a002d82b9800b60646002d8193800b6065e002d8162800b60186002d8024800b60dba002d814b800b60906002d80e780752003f07c1000fc122c003f0829000fc1c34003f06ff000fc1c3c003f0489000fc0d04003f04f7000fc1afc003f0343000fc19e4003f07cb000fc125c003f0117000fc043c003f0495000fc123c003f01eb000fc08dc003f02190374400560f820015800080056005e00158245800560062001581cf8005608c600158411800560e1a0015837f800560e1e001582448005606820015827b800560d7e001581a1800560cf200158009800560922001583e7800560006001583ea8005601c60015840f800560d5e001583e580056092e0015835180056002a001f82d48007e0b7e001f82e28007e0b8e001f832a8007e00c2001f83a88007e0cfe001f80228007e01d6001f80a08007e01e2001f80798007e003e002d808b800b606e2002d81b6800b609ca002d832e800b6061e002d8252800b609320640800fc04bc003f064d000fc1684003f030f000fc024c07fd) (ReplayFast.packedGroup 3 0x3410016c1a8c005b07790016c0e7c005b04630016c002c005b04f70016c1084005b07090016c15f4005b05770016c0004005b03610016c1194005b05450016c1ddc005b01410016c04fc005b00150016c208c005b070d0016c1bfc005b06bf0016c0d0c005b06790016c004c005b04910016c1f3c005b00030016c1f54005b02b70016c0acc005b00090016c1aac005b07cb0016c125c005b06550016c00bc005b02bf0016c00b400630031001bc1844006f07d9001bc0d54006f0493001bc1394006f00a9001bc0f74006f00c7001bc0ad4006f0737001bc09cc091d003182a4800c60a3a02f48017c0504005f013f0017c0adc005f00df0017c0384005f05b50017c0d540149002d83e0800b602ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2182318008600160021824480086068200218387800860002002181b08008608ca002184148008609ee00218351800860e1a00218010800b60ef2002d8210800b60e12002d82bc800b6005a00318160800c60e920031822a800c604920031827a800c607660031839e800c603c201f88016c1f04005b00210016c20a4005b070f0016c1224005b) (ReplayFast.packedGroup 0 0x2183e080086073e))))
def a18 : List (Nat × Nat) := [(5,0x32f840013a08003d017809201f), (10,0x65f080024410005e), (15,0x32f85c01620af04001b80d0050), (16,0x32f85fc2000cd04e82000f405e), (23,0x2fe0f004001c40dc06c03081780a0049)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37001cc00e4009307770024c00f4009307970024c15e40093057d0024c15fc009306ed0024c01340ca9003d815b800f60a9a003d804680292007302b7001cc0a4c0073058f001cc02940073008d0168400de0f8200378244800de06820037835f800de068600378387800de09ee00378357800de103e00378004800de0c1e00378252800de0eae0037823c800de105200378351800de0ef200378148800de0e1a00378154800de0aea003782b9800de0a9600378173800de0eba003782c481dda006b07c1001ac1224006b0341001ac1afc006b0343001ac1c3c006b04f7001ac1abc006b081f001ac0024006b0015001ac183c006b000b001ac000c006b0001001ac00b4006b0093001ac1294006b0757001ac11e4006b0829001ac1a8c006b0779001ac0a44006b0823001ac1c34006b06ff001ac19e4006b0013001ac1244006b07cf001ac0d84006b0465001ac19bc006b012f001ac0b9c006b02a9001ac1ddc006b05890032400b60f82002d8387800b60912002d81a0800b60d46002d827b800b61052002d8210800b60ef2002d8148800b60002002d81b0800b60d7e002d81a1800b60d5e002d8005800b60ce2002d8245800b6073e002d8231800b6103e002d8004800b6002a002d8307800b608e2002d83aa800b61046002d8386800b60dfe002d833c800b60026002d8248800b60f9e002d8001800b60faa002d815b800b6002e002d8337800b6025e002d8326800b60552002d82d0800b60ae6002d8053800b601e6002d8016800d60e8e003583a6800d60f4e00358022800d6100205f88016c1f04005b070f0016c1224005b03410016c1a8c005b04f70016c20a4005b04210016c1de4005b02910016c0004005b03610016c1194005b02b30016c0024005b00e30016c208c005b081f0016c1afc005b03430016c1abc005b02fd0016c117c005b02fb0016c11e4005b017d0016c1d5c005b019d0016c11cc005b028d0016c0634005b049b0016c131c005b0079022c4005e0f82001781488005e1046001780018005e0faa001782448005e0682001783878005e0002001781b08005e08ca001780048005e01c6001784148005e103e0017835f8005e06860017827b8005e0d5e001783a78005e0f960017824b8005e0d46001783868005e0dfe0017809b8005e027e001781ff8005e0cba001781498005e0b42001782da8005e0a9a001782538005e0eee001783cb8005e0936001781738005e0afa0017839a80b8a001707c10005c0054001708230005c1c34001706ff0005c1c3c001704890005c0d04001704f70005c1afc001703430005c19e4001700130005c1244001707cf0005c000c001707d50005c0004001703610005c1194001700090005c038c001708290005c207c001706af0005c1d3c001706a30005c1f2c0017000b000bc122c002f0071000bc023c002f002b000bc005c005b07790016c1514005b00310016c1ddc005b02a90016c15f4005b057f0016c07ec005b064f0016c04dc005b013f0016c0a34005b03ff0016c00a4005b05b50016c1534005b01730016c0b6c005b02dd0016c1284005b02d90016c1c4c07f5002b815b800ae0a06002b83fc800ae027e00a6800bc1f04002f0003000bc0004002f000b000bc122c002f008f000bc208c002f0071000bc207c002f0009000bc0054002f060f000bc11c4002f070d000bc1bfc002f070f000bc1224002f0341000bc13dc002f06bf000bc0d0c002f0679000bc004c002f0491000bc1f3c002f07d5000bc0d84002f0465000bc038c002f0829000bc1abc002f07cb000bc125c002f06a3000bc1d44002f0753000bc11cc002f0479000bc126c002f00170015c07ec0057064f0015c04dc0057013d0015c04fc005701410015c05140057028d0015c0ffc005705b10015c16d40057002b0016c0084005b06550016c19b4005b066b0016c195c005b06670016c0bb4005b02eb0016c0324005b02850016c0d3c005b04950016c1164005b01f10016c06d4005b015f00ab4008610520021838680086009e00218376800860b4a0034800bc1f04002f0003000bc0004002f008f000bc0054002f070d000bc1bfc002f070f000bc1224002f0341000bc13dc002f06bf000bc0d0c002f0679000bc004c002f0491000bc208c002f07d5000bc0adc002f0009000bc20a4002f06a3000bc0aa4002f059f000bc1684002f0575000bc15cc002f054b000bc0064002f00a7000bc1d1c002f074b000bc1d34002f07a7000bc1d74002f05a5000b4002e0f82000b81478002e0912000b81a08002e0d7e000b81a18002e0e1e000b827b8002e0d5e000b840f8002e0012000b800a8002e0c1e000b82388002e0eaa000b84118002e0e1a000b837f8002e0cf2000b80098002e0922000b83e78002e0006000b83ea8002e0002000b84148002e0d46000b81cf8002e08c6000b8005800860042002d8337800b6025e002d8326800b60262002d8154800b60b3a002d82cf800b60b42002d82b9800b6058a002d8016800de0caa00378373800de00620037800e800de0ea600378178800de00ba00378177800de0e8e003783a5800de0e9a003783d3800de08f2003783ae800de08ba00378022800de0a0a00378061800de01ce00378024800de0dba0037814b800de0846003780e780752006307c10018c20a40063070f0018c1224006303410018c13dc006306a30018c1de4006304210384400b60f82002d8009800b60e1a002d837f800b60e1e002d8244800b60682002d827b800b60d7e002d81a1800b60cf2002d8248800b61046002d8326800b60f9e002d8097800b60002002d8337800b6002a002d8004800b61052002d8160800b60e92002d822a800b6005a0031831e800c600c60031800c800c6009607c48016c1f04005b070d0016c1bfc005b070f0016c1224005b03410016c13dc005b06bf0016c0d0c005b06790016c1244005b08230016c1f3c005b012f0016c1684005b00030016c0004005b02bf0016c08f4005b048f0016c0244005b07d70016c04a40fa1) (ReplayFast.packedGroup 4 0x5c1f04001700150005c208c0017070d0005c1bfc0017070f0005c1224001703410005c13dc001706bf0005c0d0c001706790005c004c001704910005c1f3c001700030005c1f54001700010005c038c0017081f0005c1abc0017074f0005c1a8c0017000b000ec00b4003b001d001ac140c006b0571001ac1fe4006b002b001ac04d4006b0093001ac0dbc006b04a7001ac19440075001d83e080076005a001d80008007606c2001d8244800760682001d835f800760686001d83878007609ee001d8357800760016001d8338800760916001d81cf8007608c6001d840f800760012001d800a800760c1e001d8238800760eaa001d8411800760e1a001d837f800760cf2001d8009800760922001d83e7800760006001d83ea800761052001d8351800760ea6001d816f8007608f2001d8049800760cba001d809f8007601e6001d8097800760c9a001d800e800d60552003583a3800d60e96003583a6800d60f4e00358032800d60b4a00448016c1f04005b00010016c0d84005b04890016c0d04005b06bf0016c0d0c005b070f0016c13dc005b06af0016c002c005b06710016c122c005b039f0016c118c005b00150016c1c34005b06ff0016c19e4005b00130016c1244005b08230016c000c005b07d50016c1194005b00090016c20a4005b02910016c00b4006b0091001ac024c006b048f001ac00d4006f0137001bc04fc006f))
def a19 : List (Nat × Nat) := [(5,0x65f08002000f405e), (11,0x32f85fc13e09c04802000bc05c), (16,0xcbe12e08003f41e20d704f02400fe01e), (21,0x10007f03d01b80c205e02e014009e01f), (24,0x65f05f027c13a01e), (30,0x58010006102f0140092019)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f80798007e0c82001f80108007e05da001f832a8007e0c72001f83a38007e0a82001f80dd8007e057e001f83f48007e0466001f83358007e03d6048a800ec1f04003b070d000ec1bfc003b070f000ec1224003b0341000ec13dc003b06bf000ec0d0c003b0679000ec004c003b0491000ec0004003b000b000ec043c003b048f000ec1f2c003b0497000ec045c003b04e5000ec046c003b036d000ec0054003b0823000ec1f3c003b0003000ec1f54003b02b7000ec0d84003b0465000ec038c003b0829000ec207c003b06ab000ec1abc003b0291000ec140c003b00a7000ec04fc003b00f3000ec198c003b05df000ec006c003b0765000ec0ddc003b001f000ec1bb4003b0655000ec14740c21) (ReplayFast.packedGroup 2 0x1f800e8007e0ea2001f82398007e0936001f80008007e0e1a001f837f8007e0cf2001f80098007e0922001f80058007e0236001f81788007e021e001f82478007e0f96001f824b8007e022e001f82728007e092a001f81b88007e0592001f84118007e0f9e001f80018007e0faa001f81b08007e08ca001f84148007e103e001f80588007e016a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17f0016c06bc005b03af0016c0e440e31001f83e08007e002a001f83878007e0912001f81a08007e0d46001f80048007e01c6001f835f8007e0686001f827b8007e0d5e) (ReplayFast.packedGroup 0 0x5b05430016c05dc005b01d30016c143c005b))))
def a20 : List (Nat × Nat) := [(14,0x65f08002000bc01f), (15,0x197c2fc161080027810005e), (22,0x2000f607483601ae0bc05d82e016e0a004c824006c018)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1053 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1053 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1053 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1053 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1053 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1053 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1053 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1053 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1053 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1053 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1053 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1053 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1053 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1053 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1053 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1053 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1053 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1053 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1053 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1053 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1053 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1053 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1053 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1053 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1053 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1053 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1053 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1053 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1053 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1053 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1053 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1053 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1053 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1053 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1053 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1053 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1053 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1053 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1053 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1053 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1053 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1053 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1053 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1053 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1053 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1053 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1053 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1053 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1053 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1053 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1053 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1053 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1053 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1053 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1053 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1053 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1053 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1053 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1053 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1053 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1053 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1053 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1053 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1053 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1053 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1053 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1053 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1053 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1053 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1053 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1053 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 3, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1053 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4547) : outRef i%2≠0 → outRef i/2<1053 ∧ newAt (outRef i/2)=i := by
  by_cases he0_36 : i<2304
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
      · by_cases he27_31 : i<1984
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
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
  · by_cases he36_54 : i<3456
    · by_cases he36_45 : i<2880
      · by_cases he36_40 : i<2560
        · by_cases he36_38 : i<2432
          · by_cases he36_37 : i<2368
            · have h := routePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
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
      · by_cases he45_49 : i<3136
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
            · have h := routePg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
        · by_cases he49_51 : i<3264
          · by_cases he49_50 : i<3200
            · have h := routePg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := routePg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
          · by_cases he51_52 : i<3328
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
    · by_cases he54_63 : i<4032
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
            · by_cases he61_62 : i<3968
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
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
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4547 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4547 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4547 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4547 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4547 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4547 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4547 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4547 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4547 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4547 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4547 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4547 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4547 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4547 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4547 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4547 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 29, newAt (1024+i.val)<4547 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1053) : newAt i<4547 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
