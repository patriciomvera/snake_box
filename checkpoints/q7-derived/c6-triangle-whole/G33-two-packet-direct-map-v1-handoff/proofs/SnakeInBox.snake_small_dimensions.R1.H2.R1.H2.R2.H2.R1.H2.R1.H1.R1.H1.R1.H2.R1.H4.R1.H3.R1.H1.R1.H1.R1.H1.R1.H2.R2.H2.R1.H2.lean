import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x244c3570d4434d4c252fd4b602c923fc2d10b302850a109b80a0c2810a009b307f892a074892e0744928073892724292d616783290c7d2d50abc57f0ad82b20bdc27b1a0427909e067e09d467b07cc5bf070829407b426e09ac02f0be02f0098425f097825c096c25a08641a4068019e else 0x37d4cf7195c65032f06553740cb910c0cf11304d4833a53384c3d2de0da436a0db43863354c7e33492cd0a2c28a0a1cccc07681d90758c7a31d4c744d313374cb530e4b753364cb130d4c012dc19889a119a46674cd45a1169493024bd33416505932cf53294c6d30a4bf92eb4b6434b) else (if page < 3 then 0x2fb0c2d30bcc3330b8c3230d133b2f10dd94d9d3604d3933a4cc13114c112e02c68b174d74d212bc8aed2bbcb013594af02c08d622c0135c28fca3a2924a47266899532fd35f4d4934d4ce532f4c413034b7c84c215c84e2134e0c4d647a32090818355882137dcd531b6c73f1cd473c else 0x4138d3a338d22f483d1f03078c24307d0fc2eb4bb54760b5c2d98b5d25fc9871ff07e71f907101c3d03440cc67543dd0f543cd0f243410cb43290c911d4470414d03640c502f3f6cfda4dc536e4da93564d4533d4ccd3144b8cc5c3164c584da53504cf13324c192e23110c42310536b)) else (if page < 6 then (if page < 5 then 0x3844dfe37b4ddf36f0d973414cc231a0c4f30d4bdf2f20b3329288f7209c7411a2c5ca16684c70e3c30308b8f903e38f8d3e00f7b3de92013d911f647d52913d68f4147891e54a011db3c64f103b5926046ad1aa492cead462d19048b912744a51254965111443d24537c107e4205084 else 0x2b3ca752980a56284ca0727f4a2027b89e8276c9d4271894624e87be1e6c7941e0c7731b406c61ae069718b05fe17785d215d0567158c5501518533119c45a113048210ac419103c3c80e8817805a417e051c138047410f02f120e31ccf9a3e54f843da4f473c8cede3b38eb539c4e25) else (if page < 7 then 0x33ec30033c82ff3338cca090022d08b0cbd31ecc79063c15a052cdaa04f8cfc04f4cbe32e053713d44e6139427a09c826209741d407141c306e01b3069c1a506880fb02a027302993a84e953a03bcceeb3e1cdb83c08dae34b8d2734f8d0d3030c08308cbe92e84aa32a7ca952a3ca86 else (if page < 8 then 0x3314fea4845243487d1574545150453d0a3405cfc02d00f2d3ca0f2726eccdc26f4cdb3af89bc3368ebc3ae893124d0c8f24c8c8e2444e893a08ebf3a04e7f1a28687336468937e0df6335c5c632345c73744c8a1664db1368cda115a855637f05553768dd21550db03688da00c08301 else 0xc442d40d58e9849ccdbe4aa0dc53565208423d09812841ac0c483602ef4b1e32ccea709f8247495c0a946811ce0e28fe147343891700714060d12804fc85332302950118d6335492a7459515343b5164458d162458510043f50fe4a290d9435921a430527249bd27b49b926c40f903c)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x3734df24e9ccb04e88ca032c4ce54e8cbb64e78bb8309539d2b4d39c2b54b684e6c9894e6898b28993994e613974e593953e5d3914ddcf6e37ccd063500ce6309cb6928a0e7e367939f4934d44329400b09582d530f035209a11c8493d0823e902e948782ad01f435a0d544af3148c5a else 0x1d4cdbf0c812760b4cdef4570d4c32902a50960b63134407e220c4e1137c09f026009700709a519c466f19ac5af16b85ac16ac2e00818254094c250092c24f092824c065cd8431c4c5f2f409b1387485c3b647171c5863d00200243c94f243c98f1d3a6ce9c20007ff3d48f823730dc4) else (if page < 12 then 0x32007292db064c2da8b6e1934bba19386472b64adb2b7c80c2b5d10a443506c441d1dd44851df4b191f144892be20e8a2912d0a3528cc64a264c99212c898e2630e6c30a0e6d12d84b112e512b47b51e847a51cf201cafd2118a3e1c64f8b0a68ae90b0c8510acc34f3718d473c24ce2 else 0xaa00322c243531fec8390c3030b29182633e4812620b835d03550e147550e22d907251cb072f3134bdd288d183438118846251d647710e34b110782c98b3041e9186469472021788652ef080f31991d944311d0469d10e46a11ef41a506f44e4e6a44811d147fcc2b39b92024af4cd6)) else (if page < 15 then (if page < 14 then 0x21581e0212d0401924cbb352c837077506a1c7cd3d13205e215f43353fd0f7241b4f5612a8f550d783ce0d84f893c10ef021c8c2c35a484211cc80610347373e7cd430a5c66a0c18aea3de122730082b909fc71e1cf915440a92543c551c748847db2544aec2c6515f0c9502519a06b5 else 0x35cd268398cb31261507311f01ab084c36c287d26b0bc92752bd4eaa3f4d1553ce43314598f7601e43430cfc33d0cd0f8801b0f03337cdd321892741ff82c508dce6f40a4bac00d4578457897e28850f1458084a3fb847e3fccdce0cb459f3a54266194d0422ebc1ee00ccd890d181db) else (if page < 16 then 0x3ce8a4528b0a2b30f4ae63a5d1590cacae50d1469c20c43472b8d15b27309cb0ef50750a7c4b34558b1b210c9ca39e511e36749cd1ad86b32c707a14099074329825700f8cb526e8afa07dcafc0a743402bcc38411b1043140c7e915ed3a415f06e130a835b352858044051f21b64c84 else (if page < 17 then 0x449038b0cbc3481d0072e072803606002430cb906b36011581ce0af42b709df2c18a1a199484933784ca08d8058197878740a02fa409cca209dc798353c65c01b4c81348cd3f3b7105f41685812d883673e6106828bd0c328c0a2e4474bb22f8cbb33a6823d2c0c3e12b68d4528d8366 else 0x13ae127d15a1ca872b08e030e0c28f861ce4726)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4d2934a142534a4d2899e4d2934a1d3134a1f4d2052dc534a4d2934a4d2934a403934a4d286434d2934a1d610f23f9c304402c3490874a6a2f907422c7097418d07c2208081e00a406f4d28d0b4d28bf14d283484d2896e2070350190534a4d28d6f44042073c60dcd0004715000032e else 0x4d2934a4d2934a4d2863b4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2863a43e8c884d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d285574d2934a4d2934a4d2934a4d28a2a) else (if page < 3 then 0x4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a3b7534a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a18fd34a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a else 0x4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a)) else (if page < 6 then (if page < 5 then 0x4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a else 0x4d2934a4d2934a4d2934a481d34a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d280344d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a) else (if page < 7 then 0x4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a else (if page < 8 then 0x4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a1c3534a4d2934a4d2934a4d2934a4d2934a1bd134a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a else 0x4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a else 0x4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a) else (if page < 12 then 0x4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a else 0x4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a)) else (if page < 15 then (if page < 14 then 0x4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a else 0x4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a) else (if page < 16 then 0x4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a else (if page < 17 then 0x4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a else 0x134a4d2934a4d2934a4d2934a4d2934a4d2934a)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x12e05701b807c03001780a804d2e05701b807c03001780a801d2e05701b807c030017809801d2e05701b807c02f015009801d2d08fcb423b2d088cb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00c005a02a0064b015806c01e00b40540240066b01d80ac017ac05e02b005eb01d80bc057d80bc05600bec05a02b005de02d015802fb01780b40572805401a00700300148098011a4072029013e7017809c00f9c06e02f013ee02f013801f380bc052027bc052027003ee02f014809f501680a404b1f088c7813c05e01f008003e01a00b47813c05e01f008003e01a00747813c05e01f008003e0160074742231c04e00f004001d00d00500191c04e017007802000e80680291c04e017007802000e80680191c04e017007802000e80500197403a01b006db01d806c0176c07601f00ddb00f806c017d807c03600bb603b00e806fb00e806c017d807c03a01b8c026007002000c8058028008ae03700f805eb807c02e0078802400a0030010004401c00c8802400a0030010004401c008bc03e00f005de011007802e1808c026007002000d0050012680b403a00d9a02d0088036680b401a00b9a01d006802ed00e80340173402200d005da011006802fa011006802e480a402200992019004801e48044012007c8044012007,0xf2d0ec90e650e010d9d0d870d710d5b0cf70c930c2f0bcb0b9d0b6f0b410b140ae70aba0a8d0a2909fb09cd099f09720944091708ea08bd08a7084307df077b07650701069d063905d505a70579054b051d04f004c204950468040403d603a8034402e002b30286022201f401c60198016a013d010f00e200b60088005a002c0000) else (0xfa06102e816f081740b604df206102c806708164092019f206102c8127081640ae019f206102c815f081640ae049a803400e00510270130090010e206102881370814409e011e2061028813f0814409e04da784be9e11fa784469c06e02f014009e04a023003a9c0ce02f014009e04a023003a9c0ce03701780a004f025003b3c09e047007e781bc09e04bde04f025811f3c0a204f025d2c21bac09e04b005db027812c0173c09a04b005db02781340978e04f023801f3813c08e007c7024811c00f8e067024811f3813c092047ae04f024811e8213ba084be8212da0847e821119d84be7612d9d847e7611d9d8446740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b019006a740ba03d00f807803b015006a6e12f9b02d807c03801b80c804c0169b02d80ec03e01c00dc04c016ee03901b809f901b80cc04f35097f203501280575019809402bd80dc06a0339784b65e12997847e5e11d9784665e1119702b807c03001780a804c00e,0xbc40b960b680b3a0b0c0ade0ab00a820a5409f009c20994096609380922090c08f60892082e07ca079b076c073e070f06f906cb069d066f0641061205e405b505860558052a051404fe04e804d204bc04a60490047a0464044e03ea0386032202be02a8024401e001b20185016f0142011500e800d200bc00a60090007a00640000)) else (if page < 3 then (0x17a07d01f00f60720350168075ec0d605b01dff03d816c077fc0f606b01dfd03d816c077f40f606b01dff03e81ec07779097ff03b815c06ffc0ee06702bdc42c3710a7dc427771097dc425b7108fdc423b71088dc01e008003881b80d80500185c01e008003881b80d00500185bc2976e07701f80e006f035019809dfc0de04f017ef033813c05fbc0d604f017ff03781ac05ffc0de06b027f1037813c05ffc0e206f017f1037819c09fc40de06b017db4297f40da04d016f1036813405bf40e206d016f103681ac05be40e2069014e90338124053c40d2067024d8429f610a0d8427761097d8425b6108fd8423b61088d801c006102f01700b00500105801c008003081780b80580105801c008003081780b00500105801c008003081700b00500104081840be05daf851ebc0de03f017c0b4056027007bf81840be01fc205f027807ff81840be04fc205f02d807ff81840be05bc205f02d813eb80dc03e01740b40540260073e81840ba01dc205d0268077081740b601d,0xbbd0b590b2b0afd0acf0aa10a730a450a2f0a0109d309bd09a70991097b0965094f0939092308bf085b084507e107b307850757072906fb06cd069f06710643062d05ff05d105a305750547051904eb04d504bf04a90493047d04670451043b03d70373030f02ab027c0266020201d401a60178014a011c00ee008a005c002e0000) else (0x1dc0de068033c1940c60477703781a00cf065023809dd80dc068033419408c0266d833c19a0cbd7067832418ffe0fb05f82eef81780bb05902a813403afa05f02f01760b205500ebe81780bb05902a813403afb05e82ec1377c0b805b82c814c09601b7b02f81700b7059029806dfa0f505e82d6f01700b50590290128034f405e02e016a0b205200d3d01700b50590290128034b805802a414c0a404400a3a01700b00548298148028de05f028013e09a04b007b7817c0a004f826811c01ede05f028013e096047007b701780a004e826811801cdc05e028013a09404600737413a09b046de827413608dba04f0270136092045006b6c17609f04ded82ec13a09bdb04f82741377609f04e826f5c16e09f04beb82dc132097d704f826412f6e09f04c825f401600a00488238118010d0058028012208c04400433c13e091047e682b413a08dcd056824411b9a09d048823724132091044d48264122089bf85f6fe171bf8586fe141bf84eefe12fbf84b6fe11fbf8446fc0fe04001fc0f407603700fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa161be84eefa12fbe84b6fa11dbe8446f80fc04001f40f407403600f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f2f616d,0xea10e4b0df50d9f0d700d410d120cbc0c660c100be10b8b0b350b060ab00a5a0a0409ae0958090208ac0856080007aa077b074c06f606c706980669063a060b05dc05ad057e052804d204a304740445041603e703b803a2038c03760360034a0334031e030802f2028e022a01c601b0019a0184016e0158014200de007a00160000))) else (if page < 6 then (if page < 5 then (0x1ba05ddb02dec81675c0afaa055d1028e68137240937e03fbd01edd80eee40736e037b1018d680b68c0473e01f9d00ecd806e5c02f2a01591008c7803e3401b120098003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f4001fa0fa07a03b01b807c8003f41f40ec06e02f00f90007e83d01d80dc05e01f3f41f60ed05efe03ec1e40ea06d02e80f5fe0fb06d82eff41f60db05dff83f41f60db8003e41ec0e806c02e00f1f00f707903981ac0b603b7f83dc1ae0b7ff07c83dc16ffe0f907b835ff41f20f505ac001e20ee07603a01a00708003c41dc0ec06802c00e1fc0f007783a81cc0ae0377f83c41de0cffd076833415be20ed06682b7f41e20ed066fc03a41cc0e406402a00d1e20e906482a7e41e20e9054fc83c41d20c9ff06f833c13ffe0df06d827f7c1b60cf04fff837c1b60cffd06e833413bba0db0668277f41ba0db066fd03781b80db06502680b5e20d10648247c41a20cd048f8834419e091,0xb610b4c0b370b220b0d0af80ae30ace0ab90aa40a8f0a7a0a650a500a3b0a260a1109fc09e709d209bd09a80993097e0969095408fd08a6084f07f807a1074a071b06c506960667063805e1058b055c052d04fe04cf0478042103cb039c036d033e030f02b9028a025b022c01fd01ce019f01700141011200e3008d005e002f0000) else (0xd5057028c05d5c0a302a80bae815c0a301d00bad815c0a301b00bbf81580a303f00b2b014607301656028c0ca02cd5056028c059580a302a80b3381580a302700b2e81580a301d00b2d81580a301b00b2b81580a301700b2b81500a301700a2b01500a301600a28c13c06500f5d028c13c03a00f5b028c13c03600f57028c13c02e00f56028c13c02c00f5b028c13803600e57028c13802e00e56028c13802c00e51827813801e00e7f028c13007e00c57028c13002e00c51827813001e00c51827013001c00c7f028c0fc013f005181c002746065009e7028c09c013ba05180e80275c0a3017004ff814609003f00428c1200730085182400ca010d50518240021740a304800e80215c0a304800b8021580a304800b00214609c0480070021460900098043f814607e002d181cc00baa0a3002e7028c09c005ba05180e800b5c0a30170016b014602c002d18240020005e3831b8e046808207fc0fffa07dfb03dfb81dfc40e3de06fed036f481a7840c3be05f,0xb9c0b6d0b3e0b020ac60a8a0a5b0a2c09fd09ce09920956091a08de08a20866083707fb07bf07830747070b06cf06930657061b05df05a305670538050904e704b80489045a041e03ef03c003910355031902dd02a102720243022101ff01d001a101720143011400fe00e800d200bd00a80093007e00690054003f002a00150000)) else (if page < 7 then (0x36817409b4409a00dda051026cd0258036881340974a06501a80b404e026012e940ca035016809804b005690248026c8124013a40b2049d2049023d9024811e8c06602b013809004700365002d5002e502acd002e5026c9002e5024d5024e6013d804ee013a804eb00d802e5803c0172c01a00bd80340171c04e0078e017003ce017003c7007801ee00f003c7004801e7004801ee009003ca005d002cc0176005e046efd6069dcbc64bfe078028c0fc070f8078028c0f0070fe06a828c0fdfc0a303f0157c01aa0a303878028c0e0055ce05181cc09de00ce05181c009daa0ce051813b381460550277c02e814607801d5d028c0e603ad505d028c075740a302a80ebf016c0a303e00dbf815c0a303f00bbf015c0a303e00bab81460730177802b814607001757028c0ca02e,0x95e093d091c08fb08da08b90862080b07ea07c907a807870766070f06fb06e706d306bf06ab06970683066f065c064a06380626060605e505c405a50584056305430522050304e204c204a30490047f046d045c0444042c041403d8039c036d033e030f02e002b102750246021701db01ac017d014e011200d6009a006b002f0000) else (if page < 8 then (0x3a81b40cc0658228095920c7044e8832418faa0cdcd064d9828eac1474e0a3a5051d1824e8c11746087e6033f6073ee073ea073d604b015fb035812f781ac057bc0d604bf606f035ed03580af681ac097ec0da06bde06d035e7023809fb819c04fbc0ce047d2067013e9033811f28097a819768197981af5819738197d816c0376c09601bf605b025df02d806fd817c0b7ec0ba05bba05b025d7023805fb815c08f640ae017ee05902bd902b811ea8057a8156e8156c81579804ed804f9816eb804f9815ed815ea804f98156d8156b81576813401b7409a00d,0x6c6067d065b06390624060f05fa05e505d005bb05a60591057c056805540540052c050b04ea04c904a80487046604450424040303e203c103a0037f035e034a03360322030e02fa02e602c502a4028302620241022001ff01de01bd019c017b015a01460132011e010a00f600e200ce00ba00a60092007e006a0056004200210000) else (0x1c008003081780a004902380c00400110074b00ca03c01800b4019e00ae04001c40dc06c02800f806002f015003b4d01974d03574d01579f03a81cdbb8d8a05a02b6f02f813e000ff07d03b81bc0bef206f835019e09f0497f83c81be0d4067824a20050027813406002d010007c023100480140060029010004401c007880240092047018008002200e9702b80ce04701f00c005e00ebf03f810007f037015c09e03e01bdc01000710370194061c70278127f81bc0cf2c03600f006002d012002eb811406e02500f806002f015006801c00c005f1c1ae0cff002f803b41d40e406602b2000f107703a01a00b0de04f007ed82d8130097044c001e20ec07403401617c09e00ffe04001fc0dc06102f015c0a003e010005f541780a004e8268039a70ce6005df06b827f901a80cc0560270016c008003081780b80500106702b811e20050018008002200e0064b815c072037019007c03b01b80c005e0220090038009c7033813f8e057027f4038b83a81cd5f8147d80bc05802b4147f40be05d82c815409af3051f5828f9c147ca0a3fb06d826f6c19609bdd06d826fec1ba0dbf706b825f5c18e097f706b831f5412bea0d5dd06aed835f6c1abae0d5dd06682373419608d,0xe290d9f0d550cbe0ca60c8e0c760c510c1f0bfe0bb40b6b0b220ab10a4009dc0978090708bd089a08790822078b07680757070e06c406a30667061d05fc05720529050404e2049a0443042203cb031902f602d302a10289024d020401ef01da01c501b0018e016c014a0128010600e400c200ad00980083006e0059004400220000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x6ec06b015b771b141b405add86c5d3867306401234e197f4e033019004c02469a06401234e19cc19804cd34673c9462105b00db25188f2402d806d928c420ba01d648310e222fc82b805d888bf788015c02ec445f905a00d31017e6fd1744150028bf45d3bf00a80145fa2e882b00597e0ba3748b57740b536a0b03698aff35c200080958485d28647da41fc0fc03f01f37603680b5b101a80ce02a013b581a6c19c04ed340cc02664805d00eb1002d00697e015802ce2c6ed0720193621a6c1a8054ce4649e3033b8c04ed3404c0246402a0130090022009002800c004dc04a01f00c005e02d00d003801800b9601ec0d603c01800b40197c07e02000fa07a02a80f25c06e01f00c005e0260074b80fe04f01f00c005e02d007002e000f107703a01c80d406782c3c41c80d4068833f901a80d106782476c19e0cb064021b3015809c0468228019c80d406603223803c010007402600cbf03f810007f03201840b205702a013c09803e01100125c07f02780f807603001780b401d2e03f813c07c03001780a801d6007002000c205e02e013c040011bf02000fe07302780fafc08003f81cc0bc03e,0xd430d1e0cec0cd40ca20c8a0c4b0c260bf40bdc0baa0b920b6d0b3b0b230af10ad90ab40a820a6a0a380a2009fb09c909b10999098109690951092c091408fd08be0899085a0828080307de07b90794076207300718070206ec06c7065805dc0585052e04d70466040203c6038a034e030502d6028c01da016901050094004a0000) else (0x5d004f008803dbb00ab1e02f00f804001f00b003b771b141b40d6bd04b01f407e03e01ec0e405a01e00c005a00cbd01f80f807b03901a80b5ac0ce064028f7814409fa70ce604c0244001c40dc05002480c00520200088032d812c03e01c00c804f026012c0780300168030017b101680a301a7203501980c805a02b0150044012e406a03301900a804c02400880095f03901a80cc0640115b40e405a02b01500255f03901680ac0540095ec0c8054026012000951032015009804800252c0c805402601200095d01100480140060024bc1d407a03701b00d604a0155841b407a02f01700b604a00d4ec1b407a02f01700b604a00d4441b407a02f01700b604a00d5c41ac07602f01600ae04600b5841ac07602f01600ae04600b4bc1ac07602f01600ae04600b47c1ac07602f01600ae04600b4bc19806c02e014009a04a00658419006802c01400920460045c411404a015006801c00c005d8411404a015006801c00c005cec11404a015006801c00c005c7411404a015006801c00c005cbc11404a015006801c00c005c4411404a015006801c00c005c7c11404a015006801c00c005cbc10c046013005801c008003c4620383601a00580284061ee831808dee0e7c17c03ee786ea0b801c6e834b05500aa42111c1bc05ec881400209ac4ad07701bad5160413801cb5057f04e0072d415fc130018b54092048022810c012008002800c004b00092045021802400a0030013b51d041e4072ed073f07901cba183c80e5d0c1e0070e8471707503980d4066e800ea07301a80cd748b5209e00f5d02d3827803dda41fc0f803f01e3b583f00f9bb8d8a0d602b6ee06d03580b4056,0x130b12d912c1126a123811a01149111a10f910c7104a0fa50f730f040e950e4b0e010db70d6d0d230cd90c8f0c2b0bc70b630aff0a9b0a3709d3096f090b08a7084307df077b071706b3064f05eb0587053b050904d804a704760444042003ee03bc038a035802d802720240020e01e901c401780139010700d500960071003f0000)) else (if page < 12 then (0x32c18e04b023fa03500efa03b01af203500cf203701ade01f008003e81e40ec05801af203700cf901c80dfc80e403384042019fc06e02ffc07602ffe03f017fe02f00ff101880bef415a09dbd05d82768413a091a104f8276fc1760b7bf05d827ffc17e0b78083fc1fbfe0bf05dff82fc13f0107f83c68008001f00f00700300106202f016e202d008fa03b016f101880b790148067901b80a7901a80a710148047101780a7101680a6040f2061fa03d01dc081f40c3880bc02384042011e2031008c0017c0bc05c02c01410105cde82e6fc173720b1c202100ff6b0bf03f80ec06e030817805f6003e81840b805b028013c041d042020f203901b409a02d8f02780bc05b02780bc04001f00eff83e81e20de06782f80fd700b604f01e00bc04001f00e8038019dac2fc0fd07d82ec10006e02d813c05f2c035813405e02d00e8032c007103081780b80500106c02e00bc05a02a010007403400c9700ec05e02d013003b7601680ad7c0a204f8003c41dc0ec072035019e0b00385b00f807003681a80c804c,0xc2a0bfb0bdb0bbb0b9b0b7b0b170af70ad60ab50a940a740a540a330a1309f209d009ae098c096a09480926090408e108bf089d087a0823080307e307c307a20782076207420722070206e206c0069f067d065d063c061b05d105bb05a60591057c055b04f50491043803c7037102f50275021e01c70158010e00e900c800570000) else (0x110028013c05e02000880329c12e03901b80c805e028013c09403e01800bc05a0220090038014004b803c00fe07103381400920309701fc0dc030017809801dbc0bb050027c13409600f7f02000fe07a037017807c03c01c00c00411002800b403a0110074400a0030016807402200efc04001f40e807103701a00b802dbc05001f00c005a01f00d004401c00bff07d03d81dc0de03f4d007603701a8016b810006e01f00f006e03001780a80520209702b80dc06b01f00bc05a00e8e00ec04001d00d0016e416a099b905b82d6e416e099d505180d3d0168077d01d8077e80f403b0203d8101cf602e415a0aa05200b2c415a0a9b90548266e416e0a9f905c82a7e41720b5f905c82dfe41720998083f41f3620ad048f203181018f882c4123e20b1054f882c415b8404201dc404302021fc076037fc07601f8101ffe82f416b7a0b504ede82c6f41760adfd05e8277f417a0adfd05e82ee84132091a104f8246f414302071030df82dc13f7e0b1bf05eff01f80ee040fe0618082f6020fd078e7832c09e04b,0xc310bda0af40a900a3909e30959090f08b8084807cc0783074606bc0658060e05ec05ca05a80586056605460525051004fb04b20490046e044c042a040803e603c403a1037f036c03570335031302f102d002bd02a80288026802530231020f01fa01d801b6019401720150012e011900f700d500c000ab008a00680052002f0000))) else (if page < 15 then (if page < 14 then (0x58010006102f0154041c7033801ec006102f01540a0020f206a033c17c09f04b024812208ed3409c0308164044019e3815c093a680c2051027f002000c205e02c014007c03c01c00c0041c702b801f7819e0be04f82681236007001840b6058028013c04001dd360d4067028c09d9201bc0cf05c027410c03600f00600256a01bc0cf05b828013e09a00f006376004e3c05e02d80ec04001f0076d02e813c09b049022a000ff07e83b01b60bc04e81f2b414609d048c001fa0f9074036016a07880038817409e04d0178080023d041f00a303c7170b083f814608002f013c05e02d0075d006d834019e0c9058027412202200f00438b85841fc0a3040017809e030017803ba083f814607ee820f005181c39f83f01e40f003e01c2700ac04d0115f81fc08003f81b80bc05b01df4238b83a81cc071037813ec0071030816c09e04d01068033c16009f04882200216003881840b8050027808003f780b0051824011802c00858010006102f01700a001dd605b026012e0920436b034d835c09d1004801c40a00200088038019fc08003f81e80dc05e02e016c09403e00d5c02800b403a01a008803afc0fe04001fc0f405e02780be000fd07d03b01b80bb03e71c1ae0c9ff07903bc1c80cf05d01c00753807a03081780b805b028012804001d00d00325c06e01f00c005e026005d800fe061027813404001dbe03f010007d039817003bfa0f1056828ef01600ad0550290119fe0fa07c03c81e20e606f035819f0007f83c41d40e8072036c1a80cf06601c2000f907883b81c80d40678324161c70678327c81a80cf05f028013e09a049023803d92017203601476b0bf03f80ec06e030813c05fd042e00f207802000e406e0340140061b40d606a028e3c09e02f00bc04001f00d003bc419e0a004882381199202740ba01900bc05a01ad5051823005801c,0x152714dd14ba1470140013b41391135f12d512b2126911f811b9113910c610ae1057100e0faa0f7b0f240ec10e8f0e0f0d820d020cd00c9e0c520c230bbf0b660b0f0ab90a5509ff09a8095f092d08c9083f07ea0786072f070c06a9061205bb0564050d04de04950425039a032903060289025701f10171014200de0095003c0000) else (0x6b033c1900c7051813fdc1d20e006c83528c0c1880146090018f883241600a90518244051e20cd05802b4146091e406a03401600ad054828012208e00869a070028c09e0470100074018007a701b80bc04f025012401c009a701b80d205e027812809200ecd056828c14202cddc6b106a5f82bf82b0138011006eec06af4238b828c0de04f017e4805182580fe077033e802fc12208e04457828f771b140e7bb8d8a11e02f00f8076037010007c01dd00dda0a3dda0fc05181f32404781740b6051817809e03e010007c009b1414607103081780ac04f02680c004000e8882000c205e02b814007c01f0076ee33983f81a808003f81b80c205e02b814008c03e00f803bf810007f03701780b603b010007c01dbb41fc0a303f58008f028c0bc04f01f00dc04001f00d0048009bb41e00a303869c05182400e206102881330817c0af4609c0480184043bb8d8a0d5d880a304f007a3806102d80ec03a00cd6067028c02400afe078028c102061dc05d828013a09a04664807b028c12c036ce0518048014004ce058028c12208c009e73067028efc03a01600a304400a2fc03341780b005180b3681740a304e026f8183c81c80a3ddc69c33985801b40d406601c40c204f01056027012008d0455800518248120010da04f02701360920456ee358815a3c09e02f00ec03e01d0077f02000fe076037017804001f00d005b6203500cb1e030817807c03b00f80380176004001840ae05002780673c19a0b004e824411dec0b7059029812c0368802400e2061018008002200e00458419408003901c40dc05e02d01500a004f02300c004400e0050012e008003881b80ca050f607103701840bc05b023008001d5c08e007,0x137b133212f612e112af125912101193112010bc1058101c0ff70fab0f930f470efb0ebf0eaa0e850e050de00dae0d210c940c230b620ae50ab30a1909e7098e096d0931090c08da08900854081807cf07900754070b06e6069a064e061205e00553051704d8048f046a041303960371030d02b6026d022401b300da009000210000)) else (if page < 16 then (0x6ec039eed0b803c014607d037014005bd08e2e1c70b0835414609c02e00f005e02de847170e384b01aa0a302b80f005e02dbe03f010007d0328170079d041e00bb051815c0a004f017e9c33981976c17c0bc05d828fa003501580a304f01b80ae02f00d003aec14606f02b814009e02f9783f814609e04001b80ae05001f008001d2e06d82ec14606e02b813c09a02f01680800396005182000dc057028013c09a02f0105c410006e030815c0a004f026808001dfa0ad051815c0a004f02680bffc1f40f106a033c17c0a3ce051815c0a004d01780b28c122057028013405e02ce84160067828c12206e028013405e02c00e0043fc1e20d606a033c1980bd0518247a1035019e0b0056828c13a09003701b00ae05002680bc0400100066a02f01600a3037014009a02f0160047fc1fa0f106b035019e0c9058028f7685c015a0a303e01b80d80500185800fa06102f014009a020d405e02c014606e02b014009a02f01674205181cc0c9fe0d705f02e016e0a604feec06b035019c054d405e028c12205002680bc0597e014609101600728c12207301600737685c01e00a303701b00a0030d8a5d00b004bc1e20cf064828c13a091028013403da00c9058026412208cec05e02b4146091d505181400911406c02500f005e02d00d003801800be2e5800a7028c0ae05002680bc05a0120068013081440937e01600a303680f4057e00d7068028c13e09804881c409e02f9804001840bc05002480dc0320160046802c414609f04c024409e02fce60f005181b80a003b01800bc05a00e0065702000dc03b01c00c005e02d010003bc014606f02780be8c09e02f007e8033c19809f04e024411c08a0440043401920a9050024411d9201b80cf06683281740a3050024411c06e02800bc05a01d009f903581a80cf05d828013e08e00f6ee06a804f6219cf771b14027b14ce616107883781b60cf051827009e01cdda17e07f028c0fa06e02f00f80772e05701b807602f016803b4e19cc0c2051027fe027010007d03d01b00c203c00e80680290007f83e81e20de06e036c1a80cf0518273fc1e20de06d833c1770007f83f01ee0f106f036c1a80d0067828c14009c02780ec039bb8ce60d4064016809e047,0x1957193f18d9184c17cc1775170f16ea16ae162e15d8154d14b5143713b91356130012aa125411ba114a106f0ff20f820f0f0eb80e3b0e090db30d740d110cd20c960c300b890b400b040ad50a5809be099d095108d4085707f4076706ea06ae067f060205b904eb047b0456043e0419038c031902c2028301f9016e012500590000) else (if page < 17 then (0x1fe0fd07883781b60cf04fd1824009e00f8802b014609002800b803a00e8803c0146090037813c04000efc051817803b1c07f833c1740ad051827c12205c01e00771004b82200a304801b809e03e010001f1004b82200de06a833c17c0ba051827c0dc04f01f0074014004d880a3002ec4067028c13804f0055d008f02780bc03b011007401dfe0f106a033c1740a304f8270123c58dd810007f83d81e20a304f815c0a1ec0be05c02dc147bb0d3416004001840bc05000eff028c0de04f017eec34d17e025c0a304f827012206e028013c07602fd340b0056828c13e0910278130059d04d3817009703c014608003901c40dc0670278130076030ec05682a814808c0167d02f01700b604a01f00f007602a00d6c40b0028c10005e02e013c041b10146054028813c099a70ce60bb051826810005e02d813c07401f00e804b6204781a80bb051817809e02000f804801560014604f00f804801e0048f017809e02f010007c035f80da06a033c1760b1051827c12204f01d00bc03d760ad05182441199201f80da06782ec14609f048007401bae0d4067832017c0a304f8244119bb81aa04c02451817803a01b005fe82ec14609a02d00e803dc706a028c13805a02a013ec20fc06a028c0fa072027013003a01ac4011e051817804001f00d0048009b101a8059026011f629ac014609c033813b39828c09dbb414607f03881bfbc19e08f8003fc1bc0d705f025c11f6002380a304f827011e05c01e00b403a014b805a828c13a09901a64807c82e81720b605702b00f403c0076ed07f836c19e0be05182075019e0be051827c12c091dda0ff06b02dc14609f01780b7fc1b609f04e825ba083fc1aa0b8051827c07c03601800b776828c07e02f016ff836c17c0bb051827ffc1ae0b7051827c06d740a302700ebfc1ae0be05c02dc146036dda67305181a80cdbb01620a304e81b809e03e01d00bc04e00add8110051824005fa80cf064028c13e09d0488078021bb025c0b105181b807c03b017eec0276ec08f828c12004f01f00ec05bbb023c0a304f017807600e,0x17a91753172416c0165c162d15a215221454142f13e3137d130d128d125111eb11af110810950fd40f8b0f0f0ea90e5d0db60d290cd00c790bd50b990b190aa90a770a3b09e5098e0910089d085e081207ed07ae078c073506a8065f05df0586053004ca048e040e03cf0386033d030e02b8027901ec01ad013d00d700bf00590000) else (0x8884001fc0fd07a037017807f03e01840bc04f017d801e20d405182400bc04f01d0074023fe0fd05d828fc0146090037017809e03a00eeec0b003c014605e02800e803b4609002f013c07601d0054bc15a0a304801f00dc05001800bc058020008803ab80dc05001d80c005e02d00e804401db141fa0f106d833c14609c03f69c339858014607102f014003b9e0ac05182400dc05e02780ec05c01d,0x4dc043703b9038a032702c1026b01c6014900e3007d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1099 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5038 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank) i else 0x200016010000010000000100000000000000090000002400080000000800000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5039 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5039 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5039 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5039 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5039 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5039 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5039 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5039 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5039 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5039 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5039 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5039 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5039 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5039 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5039 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5039 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5039 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 11, refAt (1088+i.val)<5039 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1099) : refAt i<5039 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_9 : i<576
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
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
  · by_cases he9_13 : i<832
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
    · by_cases he13_15 : i<960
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<5039, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1099) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5039, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1099
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77b00d2c05a4034b028b00d2c180c034b063700d2c0694048702430150c0c3c054304b70150c0a84057f02bf0189c1da4062704ad0189c1cbc0627032b0189c13bc062702f30189c0b3c062706070189c16d4062707490189c0c4c090f06a70243c160c090f06950243c087c091d02cf83ca80b3e0ef602cf831880b3e050602cf820f80b3e084a02cf839180b3e065a02cf808e80b3e0d7202cf808080b3e020602cf823880b3e01e2056e8121c0aec048701a50121c05a4048708770121c1dec048706310121c0a0c0487041f0121c1094048707230121c0cb4048708910121c0b3c048702430243c12b4090f07950243c13ec090f073d0243c11c4090f07490243c1da4090f06070243c1a84090f032b0243c0474090f00f102b74090e02d20243815d8090e034a024381678090e10ee024384488090e0ef6024383188090e0df60243831b8090e0d3a0243812e8090e0506024383ae8090e09ca0243826d8090e09be024382598090e0f42024384308090e0cb2024382e48090e072a024383038090e0bce024383508090e023a0243835c8090e04fe024381ef8090e0eae024382068090e004a024382578090e10da024381008090a081b041f0206c1094081b07230206c0cb4081b077b0206c1014081b04070206c1edc081b00f102804090e0ef6024383038090e11220243830c8090e0c06024381488090e0972024382538090e043e0243807b8090e0d56024382238090e0486040d836a81036051e040d810c81036045a040d833a8103609aa040d82de815a207bf076501efc0bcc10c50395844880e560c32039581fa80e5607e6039583a480e5606460395836680e56097e039582c380e560fe20395811d80e560bae039580f780e5604b607ee8167c21dc059f08910167c1864059f02bb0167c18dc059f06030167c0a2c059f077b0167c18c4059f025d0167c0a0c059f04230167c1084059f04730167c1d74059f02610167c1094059f041f0167c0e34059f03930167c0e54059f01010167c1bac059f06c70167c1454059f04390167c194c059f06070167c16d4059f07490167c0aa4059f03230167c0c24059f05070167c13ec059f072f0167c0bcc059f07a10167c1e54059f04970167c12e4059f06f70167c12b4059f021f0167c0b3c07bf04e501efc08a407bf061701efc190407bf04db01efc20b407bf05a901efc134407bf068501efc175c07bf025101efc164c0afd01a580b4806960c6e01a5843b806960c0601a5834e806960ef601a583188069604ba01a5820f80696084a01a5839180696065a01a583ae8069604c201a583d88069601ce01a58379806960ae201a58420806960ed201a58195806960f1601a582568069609ca01a5825b8069609b601a5826f806960c3201a584488069609a201a58259806960cb201a582e48069605e601a583ab806960e9201a5840c806960c0e01a5837f8069610a601a583ad806960a2e01a580128069604fa01a580b7806960b2201a580ce80696034a03df82e580f7e04d203df81e580f7e0bae03df830a816a20797059702bf405be07ea016f81f9805be07da016f81f5805be03de016f80f8805be0bae071a8012c1dec004b06070012c1394004b04db0012c1344004b04b70012c2244004b06190012c107c004b04250012c1c8c004b032d0012c0984004b03f50012c0fcc004b04710012c13f4004b07f10012c08ec004b05d90012c175c004b01ef0012c13a4004b057f0012c096c004b002500b7c05bc0e2902f3827d80bce0afa04ae80b4c107c02d3042500b4c1c8c02d3032d00b4c1dec02d301690179c1ec405e700e70179c03a405e706f30179c210405e7031d0179c1d1405e704fb0257405a60ef601698318805a6083e01698212805a60e4601698196805a6111a016983ab805a60e8a016982c6805a602020169817b805a602d202f3820280bce080e02f3818780bce0fea050080b4c223402d3074500b4c0bdc02d305e300b4c1e8402d3077b00b4c18c402d3058d00b4c040c02d3010100b4c0a0c02d3061100b4c047402d3075700b4c1bec02d302f300b4c21dc02d3041f00b4c109402d3072300b4c0cb402d3042300b4c108402d3076900b4c0cac02d3088300b4c12b402d304b700b4c1fd402d3089100b4c11c402d3074900b4c12bc02d3071300b4c20d402d305e700b4c129c02d304b100b4c0db402d3015900b4c059402d301a900b4c05a40797048701e5c19e40797048101e5c0654079700df01e5c0f7c0797051301e5c0f2c0a1d02f7820f80bde084a02f7839180bde065a02f783ae80bde09be02f7817f80bde09ca02f783b480bde095a02f781958220a05e7075d0179c109405e704230179c108405e7041f0179c15c405e707a30179c223405e703050179c0c0405e703030179c12c405e70513036140aee0ef602bb831880aee0eba02bb821280aee084602bb821080aee083e02bb843e80aee111602bb815980aee111e02bb82b880aee10f202bb83d180aee024602bb818280aee060202bb818180aee111a02bb828980aee0d8604b08159c21f4056708770159c1dec056706310159c0a0c0567041f0159c1094056707230159c0cb40567075d0159c0fb40567069d0159c0bcc056702b3015dc0ad40577071d015dc0ac4057702b7015dc0abc05770891015dc1da4057704cb015dc1724057702bb017bc0cac05ef04cd017bc181c05ef04d1017bc136c05ef04e5017bc12b405ef0795017bc1e2c05ef04fb017bc12c405ef06cf017bc1a8405ef06b9017bc047405ef056f017bc040405ef00f1023840bce10ee02f3834e80bce10fa02f383bd80bce083e02f3807580bce081a02f3844980bce024602f3833980bce10f602f3817580bce05e602f782d780bde101602f7844880bde096202f7817b819c60c0e06ce8206c1dec081b00eb0206c21dc081b06030206c1a74081b02910206c1d74081b040b0206c10340ce302ff0338c1d940ce3030f0338c0bc40ce305af0338c1d5c0ce306190338c22440ce30671044ac22540d99) (ReplayFast.packedGroup 3 0x2bb0121c21dc0487077b0121c1d74048704230121c1084048703ed0121c0fac048703e90121c189c048706390121c181c048702430150c12b4054304e50150c12dc054304db0150c137c054308910150c1344054307a10150c1cd4054308610150c1b34054302a90150c0b1c054304cd0150c1a740543007b0150c132c054304b30150c1464054306650150c015c0a19024383bd8090e0c0e024383088090e10ee024383188090e04ba0243820f8090e084a024383918090e065a024383ae8090e0e56024383ca8090e09f60243839e8090e0e8a024383a48090e110a024384488090e10d20243827e8090e05f6024382cb80b7a034b02bb00d2c21dc034b041f00d2c1094034b072300d2c0cb4034b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2a180d280a86024a02a1809380a86057602a183bd80a860c6202a1812e80a8604c202a183a480a86055202a1819180a86058e02a181ca80a8609f602a1839780a86071a02a1808080a86079602a1842780a8609fe02a182eb80a860c2a02a1821e80a86036e02a180ec80a860d0a02a1812d80a8604a2003a8121c06940487012b0121c049c0487) (ReplayFast.packedGroup 1 0xa8609ca02a1826d80a8610ee02a1834e80a86096602a1832c80a860eba02a1826f80a86096e02a1844880a8610c202a183d080a8609a2))))
def a0 : List (Nat × Nat) := [(18,0xd8a64807e828c0fe06e02f0168074020), (180,0x5801e00a302f013c07401d), (183,0x3e81b40bc05d828c13803a), (210,0x58014605e02780e803a00a), (289,0x28c10205e02780e803a00a), (336,0x648078828c0fc05e02780e803a00a), (345,0x3c414609002f013c07401d), (349,0x14609002f013c03a00a), (359,0x34e19cc2c00a304001780a001d), (377,0x1bb0d360d4), (379,0x58014607102f014005c01d), (458,0x1fa0bb056028c0fc06e02d00e805e00e), (485,0xba011e04f01780b604f017808804001d), (495,0x1bb02c008003081780a001d), (518,0xd505181680b2050)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86d00a0c0aec028301b700a0c18540283079500a0c12b4028304e500a0c136c028304d100a0c1334028304cb00a0c1d74028304df00a0c1e840283086f00a0c06940283000500a0c195c0283026b00a0c21dc0283029100a0c1dec0283063100a0c0a0c028303ed00a0c0fac028303e900a0c0a2c0283069d00a0c1a14028304b300a0c09440283005d00a0c17240283049100a0c0fe40283027300a0c100c0283040100a0c1c4c0283086900a0c21840283078d00a0c1e6c0283008700a0c0234028300e500a0c04ac0283009900a0c14640283006d00a0c1bec028304af00a0c1dc4028300df00a0c0f4c0283058100a0c050406e501a580028069604d601a5815d8069610ee01a583bd806960c6201a5812e80696083e01a58212806960e4601a58196806960eba01a58130806960f6201a580738069601d201a58379806960ae201a58420806960ed201a5817980696065601a583a2806960f1601a5834e80696095a01a582728069609b601a5826f8069609a201a58259806960f4201a583c680696011201a580958069610d601a580d2807a610da01e98429807a610d201e9837f807a60c0e032080d2c0984034b000500d2c1d74034b077b00d2c107c034b042500d2c1c8c034b032d00d2c039c034b07b100d2c2104034b076900d2c0cac034b078b00d2c12b4034b04e500d2c137c034b07a100d2c136c034b04d100d2c15c4034b087700d2c03a4034b06f300d2c0bcc034b074500d2c1a74034b04b300d2c1e34034b008900d2c21ac034b008700d2c0aec034b025d00d2c1e4c034b009900d2c11c4034b04fd00d2c09e4034b01a500f4c1cdc03d30607044240696083e01a58212806960e4601a5819680696057601a58002806960ef601a58074806960de601a58073806960f6201a584208069605e601a583a2806960eba01a583b480696065601a583c580696095a01a582728069609be01a583d0806960ae201a5843b806960d3a01a5826d80696096601a583c680696010e01a581308069609a201a580448069610d601a583c980696013201a5827e8069608e201a580d080696025601a582e4806960bd201a58135806960c6201a5812e8069607ea01a581f8806960f4a01a5837f8069604d201a5841d80696095601a584428069610d201a580ca8069608be01a581468069609d201a58307807a201330615004cc1dec01330631004cc00b401330739004cc198c01330251004cc1cbc013301b7034240016083e00058212800160e4600058196800160ef60005804c80016095a000583ca800160e7a000583b4800160656000583c580016083e0005804c80016095a000583ca8001609f600058212800160e4600058196800160e7a000583b4800160656000583f98001609620005827b8001606520005821f800160e560005812180016034a000580938001605760005843b800160ef6000583188001604ba000583ae8001604c20005800280afe05f602bf818680afe09ce02bf83d080afe09b602bf826880afe057e02c7839280b1e09fa02c782bc80b1e071a02c781e580b1e0d8e02c7821e80b1e0dda02c7827880b1e0c1602c7830680b1e0b9e02c7836981c9a057f03ed015fc107c057f0425015fc1c8c057f032d015fc1e4c057f03eb015fc0fa4057f04d1015fc1334057f04cb015fc1464057f075b015fc144c057f0763015fc1e84057f04fb015fc1d5c057f0131015fc0984057f0409015fc09f4057f0503015fc1c04057f00df015fc1804057f02a9015fc1b2c057f069d015fc2214057f04b3015fc0a4c0da502a982f181c1a000b041f0002c1094000b07230002c0cb4000b00990002c12b4000b07950002c1cf4000b07690002c0cac000b04f70002c0ca4000b04eb0002c10fc000b07930002c1cac000b02430002c0694000b01270002c0aec000b08770002c0974000b077b0002c1d74000b02610002c0fb4000b03eb0002c0fa4000b02a10002c138c000b04d10002c1334000b04cb0002c1464000b026f0002c08ec000b04fd0002c15e4000b038d0002c1b1c000b056f0002c0aa4000b05d70002c2084000b02590002c070c000b01bf0002c0be4000b02cd0002c00140f5502a9820f80aa6084a02a9839180aa6065a02a983ca80aa609fa02a9839e80aa60ed202a9819580aa60f2602a9812e80aa604c202a981f680aa607d602a9838d80aa610a2057e8137c133404df04cb0137c21dc04df06190137c1dec04df06310137c097404df075d0137c098404df03f50137c0fcc04df01ef0137c07c404df016f0137c096c04df01cb0137c09bc055305d90154c15fc05530747017c40a860f2a02a1827d80a86112202a183a480a860c3202a1820f80a86084a02a1839180a86065a02a1839e80a860ed202a1819580a860fe602a1825880a860eae02a180d380a86052202a183d080a860d9e02a1836980a860d5a02a182f180a860f8a02a1814780a860d9602a1827880a8602de02a1830180a86041202a1810f81aaa01330243004cc0694013301a7004cc049c013302bb004cc21dc0133077b004cc18c40133075d004cc09840133041f004cc1394013304b7004cc136c013304df004cc2244013304d1004cc02640543012f0150c0a3c0543023b0150c1ab4054303270150c1d24054302a90150c0c8c054302c70150c12fc0543072f0150c1254054306890150c0f2c054307ad0150c175c054301bf0410404be09ca012f826d804be09a2012f843b804be096e012f830c804be0eba012f826f804be0ef6012f8318804be04ba012f8130804be07ea012f81f9804be03de012f80b7804be04b6012f80e5804be1096057e804cc1d74013304e5004cc137c01330877004cc12dc01330891004cc2184013307a1004cc1864013304db004cc090c013301a5004cc069c0133012b004cc04bc0133077b004cc18c4013303f5004cc0fcc0133069d004cc12cc01330659004cc1724013302a1004cc179c01330679004cc065401330197004cc172c01330099015fc0a3c057f04e9015fc176403e1) (ReplayFast.packedGroup 3 0x7a30121c136c048704d10121c1334048704cb0121c0014048705e90121c1e840487086f0121c06940487026b0121c0aec0487077b0121c18c4048703eb0121c0fa4048706fb0121c12bc048701e90121c0a54048706510121c1844048706070121c16d4048707350121c1d14048702c50121c0c94048705cf0121c217c048705190121c1bb4048708210121c027c048707250121c1074048702590121c09340487028d0121c08c4048704e90121c014c013501e9843b807a60ef601e98318807a6050601e983ae807a6023a01e9835c807a607be01e98081807a60e8a01e9825c807a6094e01e982f1807a606da01e980ac807a602ca01e983c6807a6096601e9830d807a6044607b880a0c09740283))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x243812a8090e10ee024381488090e083e0243824a8090e048602bf809580afe02d602bf83c680afe096602bf830d80afe0c7a02bf83dc80afe0ee602bf83e280afe10ba02bf814380afe09aa02bf817980afe0b7207d08121c09740487086d0121c1094048703ed0121c11ac0487075d0121c1e54048704ad0121c1394048704df0121c05040487) (ReplayFast.packedGroup 1 0x24383ae8090e0f2a024382568090e09ca0243826f8090e0282024383d18090e04ba024384368090e0576024380db8090e0c2a024383d08090e09b6024380d28090e000a))))
def a1 : List (Nat × Nat) := [(2,0x14605e02780e803a00a), (76,0x2380f1051827c12205b01d807402400a), (151,0x32404781f40a302f013c07401d), (160,0x36203c414609f02f013c03a00a), (210,0x14605e028813c03a00a), (244,0xd345f80b003c014609104001b80bc05001d80bc03a00e), (289,0x362035014609f02f013c03a00a), (311,0x2e804781f40bb051817809e03a0170074024004), (336,0x6730b083f41760a304e024410005e028013c07402f), (340,0x16106502000e407103701780b4054028013c08c02f0110038014004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27b8223809ee050a05428098c0014026301410098c13ec026304250098c107c026307230098c0cb40263075b0098c144c026300950098c04ac026308770098c1a74026302370098c0494026301e90098c04c404f701a7013dc049c04f7073d013dc1da404f7032b013dc13dc04f70329013dc13ac04f704e1013dc1d5c04f70517013dc1e4c04f701a5013dc09ac04f702bb013dc097404f7077b013dc1d7404f70261013dc0fb404f703eb013dc0fa404f7027b014ec1e34053b04b3014ec134c053b04db014ec1334053b086b014ec1394053b04cb014ec21a4053b0099014ec12b4053b0519014ec1d24053b059d014ec11c4053b0701014ec181c053b06ad014ec05b4053b00df014ec0f74101d027b8002809ee0282027b804a809ee024a027b80f4809ee024e027b8212809ee083e027b8391809ee065a027b83ad809ee0a26027b839e809ee09f6027b8135809ee0576027b812e809ee10c2027b83b1809ee10d2027b8258809ee0e2e02e0811bc1d74046f041f011bc0d94046f0451011bc0a7c046f029d011bc12c4046f076303c6407a6083e01e98212807a60e4601e98196807a60f2601e983bd807a6095601e98397807a6085e01e98199807a60e720470804ac0504012b04fb004ac1d5c012b041f004ac1094012b0723004ac0cb4012b0793004ac1cf4012b02bb004ac21dc012b077b004ac1d74012b009500f4c0a5403d3061100f4c181c03d305b500f4c1d1403d3074900f4c1b5403d3020100f4c1cac03d3072f00f4c12b403d3029f00f4c139403d304db00f4c114403d10201831b80806092a020181128080604520201834a80806043e048e80f4c21dc03d3014100f4c13ec03d3077b00f4c025403d3061100f4c1d1403d3069d00f4c109403d3041f00f4c1c8c03d3032d00f4c1d6c03d3051300f4c1e4c03d3073d00f4c001403d302bb00f4c1d7403d304d100f4c12cc03d301e90100c1e34040302bf0100c1d8c0403072f0100c0d94096101e980a0807a609f601e983bd807a6012a01e98303807a60e9201e98308807a60e8a01e98318807a6034a01e9837d807a6083e01e98212807a60e4601e98196807a60f2601e9839e807a6000a01e98135807a6057601e9812e807a604c201e98044807a6010e01e98435807a610d201e9804c807a6107604aa804ac1dec012b0631004ac0694012b06fb004ac107c012b0425004ac1c8c012b032d004ac0504012b073d004ac1da4012b032b004ac13ec012b0757004ac1d6c012b0517004ac0014012b02bb004ac0954012b0877004ac0a44012b025d004ac0a0c012b075d004ac0984012b042b004ac0474012b06b9004ac0b3c012b027b004ac0404012b0103004ac12b4012b0471004ac13f4012b083b004ac1394012b070f004ac03cc012b03a1004ac03c4012b03a3004ac12ac012b04db004ac137c012b06d5004ac1254012b04d1004ac1e84012b04cd004ac1474012b0641004ac054c012b07a3004ac1d14012b05e3004ac025403d3078d00f4c12cc03d3061b00f4c18f403d307b900f4c1c9c03d3028700f4c123c03d307d100f4c06bc03d3016100f4c1afc10d5009583ae8025609ca0095826f802560e8a009582f1802560f46009583ab802560daa0095831f802560f42009583bd80256012a01e98072807a602ca01e980d0807a601be01e9822e807a602b201e983df807a60b3a01e98300807a6050a01e981e9807a6046e01e9836c807a606e601e98118807a6096a01e982ac807a60cd204e880a9c17a402a707a100a9c1a7402a7088500a9c12cc02a7029300a9c054c03d3019500f4c172403d301a1024440506034a014180028050605760141843b805060ef6014183188050604ba01418141805060eba0141813080506083e014183ca8050610de0141843680506095a014182728050609b60141826f8050609a2014183d080506028201e98435807a6011201e98093807a60df601e98100807a6095e01e98162807a607be01e9808e807a60d7201e983ab807a6020601e9825c807a6094e01e9807b807a60daa01e9831f807a603d202c7814580b1e0d3a02c7831b80b1e043e02c7825980b1e0b0602c7814481e3203d3087700f4c0aec03d3000500f4c21bc03d3025d00f4c21b403d3079500f4c12b403d304e500f4c136c03d3075d00f4c137c03d3026100f4c1e8403d304d100f4c050403d3086b00f4c022403d301a500f4c049c03d3020100f4c0b1403d3077b00f4c18c403d306fb00f4c12bc03d307a300f440b1609a202c5826680b16099602c582f480b160f4202c583bd80b160eba02c5821180b16084202c581f680b1607d602c581f480b160c7202c5830880b16057e02c583d180b160d9602c5816280b1e00fa02c7803d80b1e0a3202c7803280b1e00ae050c815fc1dec057f05b5015fc1844057f0295015fc107c057f0495015fc1e84057f075d015fc108c057f0421015fc1a74057f0637015fc12cc057f078d015fc0a24057f014f015fc0544057f0229015fc1434057f021f015fc1b54057f069502474080609a2020182668080609960201843b80806083e02018212808060e4602018196808060ef6020181f68080607d6020181f4808060eca020183cb808060eae0201828c8080604860201814a808060c2202018303808060b6a0201818f808060e920201836a808060d3a0201831b80806040202bf811280afe096602bf822680afe0b1202bf810c80afe009e04d48121c1dec048706310121c0a0c0487011d0121c1ae404870101020640506034a014183bd805060c62014181418050602820243812180afe063e02bf830880afe057e02c782c680b1e023a02c7808081032057f041f015fc090c057f0765015fc0694057f07b7015fc0d64057f04b1015fc1d74057f0795015fc12b4057f04e5015fc137c057f0141015fc0c7c057f05e3015fc1dec057f0611015fc1e8c057f0005015fc17a4057f07a1015fc0974057f086d015fc21bc057f026b015fc048c057f012b015fc1b3c057f0215015fc173c10e1) (ReplayFast.packedGroup 4 0x1330005004cc050401330095004cc0494013301e9004cc069c0133012b004cc107c01330425004cc1c8c0133032d004cc1cf401330769004cc0cac013304f7004cc0ca4013304eb004cc1d6c01330513004cc1e4c013304fb004cc09ac013302bb004cc21dc0133025d004cc1dec0133075d004cc108c01330421004cc1a7401330237004cc04c4013307a1004cc112c01330301004cc138c013304b1004cc1344013304cd004cc132c0133084d004cc0b6c01330869004cc026404f70749013dc11c404f70607013dc182404f70197013dc065404f70179013dc05b40a1d01318002804c602820131827d804c6084a0131820f804c60e4601318196804c60eb601318289804c6012a01318095804c610ee0131834e804c6046e0131815d804c60c6e01318301804c60e7a01318092804c603d20131824a804c6034e01318093804c60ed201318195804c609ee01318194804c609d6013183c9804c6034a01318135804c604aa0131812e804c60ef6013183ae804c604c2013181f6804c607d6013181f4804c60262027b826f809ee05fa027b8180809ee09c6027b8272809ee09a2027b8256809ee099a027b8435809ee0996027b830a809ee10d2027b804c809ee036e027b835f809ee0a32027b83a4809ee08e2027b8342809ee049e027b8380809ee0c0e027b8304809ee04a2027b8248809ee07ee027b8139809ee043e027b827c809ee0916))
def a2 : List (Nat × Nat) := [(74,0x2c00a302f013c03a00a), (76,0x1e20a302f013c03a00a), (160,0xd880a302f013c03a00a), (169,0xd8a5f807e83c41b60cf051827010007602f013c07602f), (244,0x362847019c0a302780ec03a00a), (256,0x2000ff07e83e41e20e406a033c122070), (283,0x3a11bb425c0ac051813c076005), (289,0x5801aa0a304001780a001d), (351,0x2fc04b81fa0f106a033c146091040813c07602f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15381488054e0ef6015383188054e0506015383ae8054e084a015381f28054e0a26015383b18054e0a1e015381dc8054e01b2015381458054e01d2015382f18054e00fa015380958054e02ca0153837f8054e023a015380ac8054e06da015381e28054e0d72015383818054e0206015382ae815d20283077b00a0c18c4028306ff00a0c21540283010300a0c12bc094d00d981f280366051e00d982f4803660f4200d9832b80366052200d983ae803660d9600d9834e80366096600d98007803660b9200d983c680366094600d9804680366019a00d98065803660aee00d980c0815aa012b0657004ac108c012b0421004ac10b4012b0005004ac20fc012b077b004ac1d74012b0425004ac1b34012b0607004ac025401b30795006cc12b401b304e5006cc137c01b30063006cc03d401b303e5006cc05e401b300d900a0c144c0a1d00f58304803d604d600f58356803d6034600a0806cc1d7401b30095006cc1e5401b304ad006cc139401b304df006cc218401b30005006cc018c01b307a1006cc108c01b30421006cc10b401b306cd006cc182401b3077b006cc181c01b30631006cc036401eb028b007ac03a401eb05e3007ac01f401eb06cf007ac059401eb06a1007ac1bfc01eb0243007ac19ec01eb04af025340366077200d9821180366084200d9821680366084a00d9828b803660eba00d9804a803660f2a00d982568036609ca00d9826f8036610c200d983d08036609b600d98366803660c1200d983bd803660c0e00d9832b80366000a00d9841f80366066200d9843b80366052200d98318803660d9600d9834e80366096600d98007803660b9200d983c6803660da600d9825180366011a00d980d0803660d4200d9837f80366019a00d982ce803660ad600d980b681582012b0423004ac1084012b042d004ac1b34012b041f004ac1094012b0723004ac0cb4012b075b004ac144c012b0095006cc116401b3014b028740256083e00958212802560e4600958196802560e7a009583b4802560656009583ad802560a260095827d802560ef60095821180256084200958216802560d9a009583038025610ee009583ae802560262009580d080256034e009580d480256012a00d983a2803660d3a00d9804c803660f1600d982568036609ca00d9826d8036609be00d98259803660f42078c804cc1dec01330631004cc1bfc0133041f004cc109401330723004cc0cb40133073d004cc1da40133032b004cc21dc0133025d004cc0a0c0133075d004cc0474013306b9004cc0b3c01330101004cc12b401330471004cc13f40133083b004cc1394013303a3004cc12ac013304db004cc054c09bd009583bd802560516009580748025605ee009583d0801ea000b041f0002c1094000b07230002c0cb4000b077b0002c108c000b04210002c0014012b01a5004ac0504012b04fb004ac1d6c012b0513004ac0254013301a7004cc05ac01330099006cc1d1401b30611006cc09ec01b304b1006cc1b0c01b30131006cc001401b301a5006cc109401b3041f006cc1c8c01b3032d006cc050401b3075b006cc144c01b30095006cc04ac01b3016b006cc026401b304fb006cc1d1401b3025d006cc21dc01b302bb006cc049401b301e9006cc1dec01b30611006cc036401eb027b007ac12c401eb0421007ac108c01eb06c3007ac01ec01eb0127007ac1cf401eb026b007ac18c401eb075d007ac0fb401eb0469007ac03d4053b0471014ec09f4053b06e1014ec1c94053b02db014ec173c0dd9027b83bd809ee0c22027b83ae809ee0602027b83d181c1201eb0877007ac107c01eb0425007ac1c8c01eb032d007ac050401eb073d007ac09e401eb0689007ac08e401eb0005007ac025401eb0125007ac07a401eb03ed007ac11a401eb05d3007ac0a4c01eb025d007ac0aec01eb077b007ac13ec01eb0099007ac1d1401eb0611007ac036401eb016b007ac04ac01eb0127007ac1da401eb032b007ac13dc01eb0329007ac13ac01eb075b007ac144c01eb01a5007ac1d7401eb0261007ac108c01eb0421007ac1b0c01eb007b007ac138c01eb00f5013dc134404f7028d013dc21ac04f705cf0126401ee0ef6007b8308801ee0eba007b8211801ee0842007b82f4801ee0bc6007b803e801ee00f6027b80ac809ee00ca027b81e38143a01eb041f007ac109401eb0723007ac0cb401eb0141007ac1cf401eb0279007ac1a2401eb0385007ac0e3401eb025d007ac21dc01eb02bb007ac001401eb0095007ac049401eb01e9007ac1dec01eb04fb007ac026401eb0745007ac184401eb00d9007ac125401eb0127007ac1da401eb032b007ac13dc01eb0329007ac13ac01eb0793007ac1d6c01eb01a5007ac095401eb075d007ac098401eb03ed007ac0fac01eb03e9007ac137c01eb029f007ac138c01eb04e5007ac134401eb04ad007ac133401eb086b007ac132c01eb025f007ac185401eb01b7007ac173c01eb0519007ac1a4401eb0821007ac1c0401eb041b007ac096401eb0707007ac152c01eb0265007ac03c401eb00f5013dc1afc04f704f9013dc06bc059900d9820f80366084a00d9839180366065a00d9839e80366092a00d980d3803660ed200d981958036609ee00d981948036609d600d983c98036609f600d981358036604aa00d983bd803660eba00d981f68036607d600d981f48036604a600d98228803660f4200d982258036601b2027b826f809ee0602027b8271809ee09ca027b8258809ee09a2027b8256809ee099a027b8265809ee0a32027b8426809ee067a027b816d809ee0c2a027b8235809ee0262027b8149809ee0ba6027b82e7809ee0d22027b8392809ee083a027b8204809ee049a027b8281809ee051a027b82a5809ee01e2027b807a809ee0ade027b827c809ee059a027b8139809ee035e079e8098c10940263041f0098c1c8c0263032d0098c1d6c026305130098c13ec026304230098c1084026307490098c1824026306c50098c065c026301950098c11c4026301790098c05b40a1d) (ReplayFast.packedGroup 3 0x86b00a0c02c4028300a900a0c00140283006300a0c02540283026b00a0c09740283028300a0c1094028306b900a0c090c0283011d00a0c04040283083b00a0c12ac0283016d00a0c0504034704af00d1c0dbc034701a300d2c1d8c034b07a300d2c144c034b086900d2c0ae4034b0779000f4068e09b601a382f48068e0f4201a383ae8068e00fa01a383c68068e04ca01a383bc8068e10ba04b280b6c1dec02db012d00b6c0f7c02db016700b6c02c402db07a100b6c107c02db042500b6c1c8c02db032d00b6c1d6c02db009900b6c144c02db074500b6c1e8c00f5015380028054e00c6015382f48054e0f420153804a8054e0526015382118054e0842015382168054e107e015381978054e10ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x42300a0c10840283042d00a0c20fc0283087700a0c1dec028304db00a0c054c028300a100a0c02c40283012d00a0c068c028306b900a0c040c028101a383d08068e0ef601a383ae8068e01d201a382b88068e0d9601a383c68068e0d3a04b280a0c1dec0283063100a0c04b4028306ff00a0c0984028307a100a0c136c028304d100a0c02b40283) (ReplayFast.packedGroup 0 0xa0c00140283006300a0c17a40283065700a0c09ac0283))))
def a3 : List (Nat × Nat) := [(2,0xa302f013c03a00a), (61,0x3a11c5c2e012e078028c0e206e02800ec05e00e), (74,0x1c5c1fc0a302f013c07601d), (76,0xd8a160078828c10005e028013c07601d), (108,0x1d04bf00fd05181f80f6070037019009e03b017807403400b), (122,0x3f810007f03d017809e03c01d80bc05401a), (152,0x71736285f81fc0a304001b80bc03b), (160,0xe2e62005182000d405e02780ec05e01d), (182,0x1c5cd8a13b05182000bc05002780ec05e01d), (209,0x7412fc04b81fa0a3028813c07602f), (317,0x5c01e00a303881940a004f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x698272801a6065600698256801a60f160069815080b3a00c307a10030c015400c304230030c108400c3042d0030c001400c3083f0030c21dc00c302910030c1dec00c306310030c098c00c306590030c003c00c3005f0030c172400c300610034c1b3400d308610034c181c00d305e70034c126c00d306d30034c128c00d3008d0034c068400d301690034c1a8400d300cd0034c033c00d3047d0034c01b400d304810034c1ab400d3028b0034c160400d3028f0034c060402fd006182e480186000a0061802f80186001e006183d08018600aa0061841f8018610ee0061812e80186083e00618212801860e4600618196801860eba006181498018611220061818780186096e0061818880186095a006182898018609de00618395801860f2a006183b18018605e60061840c8018609460061803e80186019a006180958018609fa00618442805a200ab0423002ac108400ab042d002ac001400ab083f002ac1d7400ab03eb002ac025400ab00550030c033c00c300690030c018401af07a1006bc17a401af014f006bc035c01b3000f006cc172408a900d780a78035e0bd200d783d08035e000a00d780348035e019e00d7841f8035e10ee00d783ae8035e07d600d7806b8036608aa00d9829f803660bc600d982d78036601b20141834e81b2a01af014f006bc17a401af07a1006bc001401af0069006bc21dc01af077b006bc1d7401af03ef006bc0fcc01af0251006bc002401af00d700a0c03640283069d00a0c2164028306cb00a0c0a1c0283061100a0c03a4028305e3023d4036610ee00d982e980366083e00d98212803660e4600d98196803660ef600d982598036605e200d981578036609b600d983b48036609ca00d9819580366095a00d983c580366110600d98167803660e5600d98365803660b6a00d9810081b5201af014f006bc17a401af07a1006bc001401af0069006bc195c01af026b006bc20fc01af0877006bc1dec01af0631006bc097401af075d006bc049c01af012b006bc04b401af084b006bc01f401af00a1006bc178c01af017d006bc1b2c01af069d006bc0bc401af02ef006bc0abc01af02d9006bc20ec01af0869025540186012a0061800280186107e0061843b80186083e00618212801860e4600618196801860ef6006183ae8018607de006181f98018609be0061817f8018609ca006183b480186095a006181958018609de006183c58018605e6006180308035e05ce00d7834e8035e0e8a00d7817b8035e024a00d780a98035e04a200d780088035e10b200d78111813c200c3075d0030c0bfc00c304df0030c139400c304ad0030c13bc00c302f30030c1dec00c3041f0030c109400c307230030c0cb400c307690030c0cac00c3078b0030c015400c303bd0030c144c00c300050030c01a400c300cf0030c025400c302930030c108c00c304210030c10b400c308770030c003c00c30061006bc036401af0745006bc0bdc01af06c3006bc170c01af0139006bc05ac0f7d0061800280186107e006181f580186024a0061829d80186089600d6802ac025400ab0293002ac108c00ab0421002ac10b400ab0005002ac20fc00ab0877002ac1d7400ab0425002ac0fac00ab00550030c0c1400c305130030c143c00c301410030c112c00c301450030c035400c306cb0030c1a7400c300d90030c0b9c00c3000f0030c01840a75014183ae8050605fe0141826f8050609ca014182568050609de0141817980506083e01418212805060e4601418196805060ed20141819580506060a0141814980506000a0141841f8050610ee014181f78050607e60141806b805060256014180928050602d60141806c805060e8a014180a0805b605ce016d80a9805b604a2016d8008805b610b2016d8111813c202a7061b00a9c1d7402a704df00a9c139402a704ad00a9c1e5402a7041f00a9c109402a7072300a9c0cb402a702ff00a9c1da402a7032b00a9c174c02a7065700a9c0a4402a7077b00a9c18c402a7025d00a9c1ce402a7003b00a9c13f402a7027f00a9c040c02a7023900a9c091402a702230278405060ef601418308805060cae014183188050604ba01418007805060b860141801d805060206085a806cc1d7401b304df006cc139401b304ad006cc1e5401b3072b006cc097401b3041f006cc109401b30723006cc0cb401b3077b006cc1a7401b30885006cc0b9c01b304fd006cc003c0e7100d783bd8035e0eba00d7826f8035e09ca00d782568035e083e00d782128035e0e4600d781968035e05fe00d783b48035e065600d783c58035e0e5600d7843b8035e0ba600d784418035e059e00d783658035e0b6a00d7834e8035e0daa00d781008220200ab0095002ac0a4c00ab0657002ac09ac00ab0423002ac108400ab042d002ac001400ab083f002ac21dc00ab025d002ac107c00ab0425002ac1c8c00ab032d002ac1dec00ab075d002ac0fb400ab07a1002ac17a400ab0063002ac015401af0639006bc184401af05b5006bc1b2c01af06d5006bc1a7401af00d7006cc01f401b300b1006cc029c01b300a1006cc0f9c01b3028f006cc144c01b3050f006cc0ee401b30431006cc0364028304ab00a0c136c0283022500a0c1394028304ad00a0c1e540283073d00a0c22140283046900a0c15e40283022f03354035e00c600d782f48035e0f4200d7832b8035e04d600d782128035e07d600d783b18035e0a2600d781f28035e05ea00d780508035e001e00d7829e8035601aa00d7806b80506052e04aa802ac001400ab0063002ac17a400ab07a1002ac025400ab0657002ac09ac00ab0423002ac108400ab042d002ac20fc00ab041f002ac109400ab0723002ac0cb400ab077b002ac1d7400ab0141002ac139400ab04ad002ac1cac00ab0795002ac13ec00ab073d002ac203c00ab0769002ac054400ab032b002ac13dc00ab078b002ac0ca400ab016d002ac0b3c00ab00a1002ac04ac00ab028f002ac01f400ab0079002ac178c00ab005500a9c1b2c02a704ed00a9c17540fc1) (ReplayFast.packedGroup 3 0x4fd0034c040400d300cd02a94018600aa00618211801860842006182168018610ee0061820f80186084a0061839180186065a006183bd8018600c2006980348025611220095818780256096e009581888025605d6009583b480256095a00958289802560d3a0095830d802560656009583b180256111e009580b4802560d96009583dc802560f16009580b5802560c22009582f180256050e015a8034c018400d307a10034c015400d304230034c108400d3042d0034c1dec00d306cd0034c181c00d30069004ac05a4012b06cb004ac178c0d9d0069843b801a604ba0069820f801a6084a00698391801a6065a006983bd801a60d3a00698159801a605d600698259801a605e20069826d801a60ed2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x425002ac1c8c00ab032d002ac1dec00ab075d002ac108c00ab0421002ac10b400ab00550030c018400d304df0034c0bfc00d302fb0034c139400d307690034c224400d304ad0034c0cac00d306cd0034c1e5400d304f70034c1e2c00d306070034c0ca400d302cf0034c13ac00d301270034c138c00d304d10034c09bc00d3028f0034c08ec00d3) (ReplayFast.packedGroup 0 0xab0005002ac20fc00ab0331002ac0cbc00ab0877002ac107c00ab))))
def a4 : List (Nat × Nat) := [(42,0x717051817809e01d), (106,0x1bc09e04b)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35b0065c030c0a310095841880256095a009582728025609b60095826880256099a00958265802560952009581308025607da009581f58025607d2009581af802560d8e0095837781462002f0091000bc107c002f0005000bc2014002f0479000bc12c4002f0477000bc12a4002f0297000bc0f24002f075d000bc20c4002f04ad000bc1394002f04df000bc17a4002f0657000bc1dec002f0631000bc0974002f0261000bc0154002f00ab000bc04b4002f0663000bc0254002f0099000bc129c002f04f3000bc1b1c002f037d000bc005c0197069303ef40266000a0099841880266095a009982728026609b60099826880266099a009982658026609520099814b802660532009984028026610ee009983bd802660c620099812e802660506009981f68026607d6009981f4802660f62009980618026606d20099828c80266023a009980908026605820099814a802660c22009983038026604fe00998229802660e8a009983a4802660d12009981078026604720786804ac20c4012b04ad004ac1394012b04db004ac1344012b04cd004ac132c012b04a9004ac0a5c012b0299004ac1dec012b0631004ac0974012b03ed004ac0fac012b03e9004ac1234012b003b004ac1464012b0103004ac030c094d0091820f80246000a009184028024608f2009182588024608ee0091823a8024609520091814b802460792009183ae802461062009182568024609ca0091826f802460bd20091832b8024609b6009182688024610ee009183bd802460c620091812e80246050600918212802460e4600918196802460856009182648024607da009181978024606620091841f80246001e009180318024600aa009180568024601560091809680246106e0091801d802460e720091828480246020600918253802460f620091837a8024606d20091823880246023a0091825e802460c22009183038024608a600918235802460e8a009183a48024610fe0688802ac09ac00ab0425002ac108c00ab0421002ac029c00ab00a1002ac0f9c00ab03d7002ac144c0a1d0005843b8001604ba0005820f80016084a0005839180016065a000583bd8001607d60005800280156107e0055802a8024600c2009183d08024601ae009183b480246012a009181958024600c60091803480246095a009182728024609b60091800780246013200918258802460afa00918179802460de6009180488032e0a7600cb829b8032e0a7200cb829a8032e0a7e00cb839c8032e101600cb84008032e10c600cb841d8032e10be00cb82558032e057e07a28048c0154012300d70048c107c012300990048c12c4012302f30048c1094012307230048c0cb4012307690048c0cac012300690048c12b4012304e50048c136c012300610048c0254012305e90048c0014012308770048c0354012300cb0048c12e4012300910069c098c01a7061b0069c088c01a707270069c1ee401a708070069c020c10150091820f8024600aa0091804c8024609620091800280246019a0091825f8024610ee0091806b8024605e600918065802460972009181048024601aa009183bd802460de60091827d80246084a0091839180246065a009183b48024606560091803480246095a009182728024609b6009180078024600c20091804a8024600c6009182f4802460cae00918135802460f420091841f802460522009183188024604ba009183ae802460966009182e4802460f1a0091804380246011a009180588024602560091801f8024600e20091803680246014e009180508024610c60091814380246012200d381478034e052a00d381238034e0ad200d380f38091201330877004cc00140133041f004cc0154013300d7004cc109401330723004cc0cb401330769004cc0cac01330069004cc12b4013304e5004cc136c0133000f004cc018401330095004cc018c013305e9004cc195c013307a1004cc20fc0133025d004cc1dec01330423004cc108401330361004cc0ee4013303bb004cc0efc01330713004cc143401330141004cc0354013300cd004cc20ec013304fd004cc12ac013300d3004cc05140133069d004cc2214013304b3004cc181c013305c9004cc01b401330129004c405160ef6014583ae805160d9601458308805160bc6047a80a0c108c028303b900a0c1084028303bb00a0c1434028303bf00a0c003c0283006300a0c195c028307a100a0c0fac0283014100a2c1504028b07b500a2c12cc028b069d00a2c09ec0d95000f82688003e099a000f82658003e07de000f81f98003e07da000f81288003e0012000f8007805160e3a01458259805160c360145831e81a6a0283006300a0c1e840283077b00a0c0fac028300e900a0c068c028306cb00a0c14e40283069d00a0c003c0965012f813e804be04d6012f82a88028201b30293006cc05ec01e900d7820f8035e084a00d783918035e065a00d783b28035e096200d781ac8035e06ba0840804ac0154012b0061004ac0014012b083f004ac21dc012b077b004ac18c4012b025d004ac107c012b0425004ac1c8c012b032d004ac1da4012b032b004ac01a4012b04ad004ac12dc012b0619004ac2244012b0861004ac025401af0749006bc12c401af0607006bc179c01af0713006bc009401af027d006bc040401af00cd006bc05bc01af028f03584025600aa009580308025610ee0095820f80256084a0095839180256065a009583b48025606560095803480256095a0095825b802561122009584308025609ca0095826d802560f420095800280256107e009583bd8025605e60095837980256012a00d780b48035e10c600d7834e8035e0c4e00d7831c8035e0c0e00d782598035e072a00d780078035e019a04a2804ac12dc012b0005004ac20fc012b0877004ac1dec012b0127004ac04bc012b028f004ac08ec012b04bf004ac0404012b00cd02a9401a609de006983f9801a6096202f28030c1d7400c3041f0030c137c00c302ff0030c0c0400c304e50030c12c400c304ad0030c0bcc09dd) (ReplayFast.packedGroup 3 0x2730069c0fac01a7041f0069c1d1401a7069d0069c180c01a704970069c087c01a705830069c07ec01a70637038f4032e04fa00cb81f68032e07d600cb82e98032e041e00cb811c8032e08da00cb81038032e0b9e01cc8048c0e2c012307930048c1e5c095d001780028005e09520017814b8005e0792001783ae8005e1062001782568005e09ca0017826f8005e100a0017812e8005e084a001782118005e08420017820f8005e08f2001782588005e01220017804a8005e06a6001781cb8005e002e00cb82898032e00ca050e804ac20c4012b04ad004ac1394012b04db004ac1344012b04cd004ac132c012b04a9004ac0a5c012b0299004ac0fb4012b03eb004ac0fa4012b00950065c129c0197))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1418374805060d6a01418349805060d12014182478050604fa014180fc8050604120141806980506105e014183a480506041e0141811c8050601960141812d8081a01a7) (ReplayFast.packedGroup 0 0x141814480506100a0141825480506083e01418212805060e4601418196805060ed2))))
def a5 : List (Nat × Nat) := [(2,0x51817809e01d), (7,0xbf00fd051807401a00b), (11,0xd340a3037817807601d), (42,0xe2e13a05181bc0cc03e01e00ec05401a), (48,0x1c5814602e), (52,0x71634e19cc1c80d4), (72,0x1bb8d36013), (74,0xd340a304e013802400a), (76,0xb0035014605e0248074014004), (101,0x3fc1fa0ee06e036c19e0ca05d028c13801a), (105,0x1bb41fa0ee06e035019e0cd065028c138070), (107,0x1c581aa0a3), (108,0x10007f02f016c09e03c01d80bc05401a), (151,0xf405e02e016c09403e01e00ec05401a), (160,0x34d83f41a80ba05182700de04e), (162,0xe820f005181b80d805001f00bc05400e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ed003ac0fac00eb032f003ac003c00eb055b003ac01d4012f028b004bc178c012f0743004bc1154012f0253004bc0074012f0509004bc11ac012f01fd004bc089c012f0097005bc186c016f022303dc4025e0eba009784188025e095a009782728025e09be009782f18025e00ca009782f48025e04d60097826d8025e100a009782598025e02720097840f8025e00da009782748025e016e009780468025e015e009782e58025e0d460097804b8029a00eb0275003ac201400eb03eb003ac1d1400eb00ef003ac1a7400eb021f003ac095400eb071f00fd400460cae001183ae80046000a0011841880046095a001182728004609be001184028004609520011843b800460ef6001183188004604ba001181418004608460011821080046083e001180f48004608f20011825380046012a0011827980046096200118008801d6107e00758349801d60a1e0075801d801d600ea00ed8092803b60b1e00ed8090803b605da00ed8076808ee0d3a031880f4c09f403d3065700f4c1d7403d3000500f4c20c403d304ad00f4c139403d304df00f4c136c03d3080500f4c12a403d3087700f4c1dec03d3063100f4c097403d3028300f4c098403d303e900f4c107c03d306e900f4c12bc03d3069300f4c123c03d3049300f4c09cc03d3020900f4c068c03d3011f00f4c069c03d3012500f4c05ac03d3059d00f4c0a4c03d3020f00f4c08e403d3088500f4c081c03d3074500f4c096c03d305e300f4c117403d3066300f4c00ec03d3000f0252406960d1201a583ae80696000a01a5841880696095a01a582728069609be01a582f4806960cae01a581358069609b601a5826880696099a01a5826580696095201a5814b80696100a01a5843b806960ef601a583188069604ba01a5814180696083e01a58212806960e4601a581968069604c201a5821180696084201a581f68069607d601a581f4806960d8e01a5828180696106a01a58437806960e2601a5825880696030201a581a980696107e01a5804a806960a3201a5839780696095e01a5837e80696068a01a5819f806960d2601a581cd80696071201a5824780696092601a5828980696041201a580d1806960a1e01a5808f8069600ca01a58095801e20303071300c0c0014030304a900c0c0a5c0303025d00c0c0984030306c700c0c20d40303027d00c0c1d740303083100c0c12b4030304e500c0c137c0303029900c0c20140303087700c0c1dec0303063100c0c0a0c0303018100d2c09fc034b039b00d2c12bc034b04bd00d2c12e4034b04a700d2c07e4034b07b100d2c0304034b036b00d2c068c034b011d00d2c069c034b012d00d2c04a4034b016b00d2c069403d3028b00f4c178c02b101a580d18069604c201a58363806960eba01a582728069609be01a5826d80696083e01a583a28069601a601a5834e80696092e01a5810f80696044a01a582598069603f601a583a480696032e01a582e4806960d0601a5812880696090201a582508069606aa056680d1c1dec0347061100d1c181c0347074500d1c034c0347022503a440606000a0181825480606052e0181841a80606100a0181843b806060ef6018183188060604ba018181f480606083e018180c08068e094e01a383748068e095e01a383498068e073e01a382478068e092601a3801e8068e041201a380928068e0dfe01a383088068e0c0e01a383a28068e01a601a3811281d220303000500c0c20c4030304ad00c0c1394030304db00c0c21dc0303077b00c0c18c40303025d00c0c0a0c0303035700c0c1ec4030304af00c0c04840303012500c0c00ec0303003d00c0c003c0303034f004a405fe083e017f8212805fe0e46017f8196805fe005a017f83b4805fe000a017f8418805fe095a017f8272805fe09b6017f8402805fe0952017f843b805fe0ef6017f8318805fe04ba017f8211805fe0842017f813c805fe0d6a017f8229805fe0d52017f823a805fe08f2017f8160805fe097a017f818d805fe09e6017f8258805fe012a017f8419805fe08e2017f8289805fe0f62017f841f805fe001e017f8287805fe0202017f80be81a92005b00050016c20c4005b04ad0016c1394005b04db0016c1344005b04cd0016c132c005b075d0016c137c005b08050016c12a4005b08770016c1dec005b06310016c107c005b04250016c1c8c005b032d0016c0fb4005b03eb0016c0fa4005b04050016c101c005b02a50016c1e5c005b002d00bfc140402ff06ef00bfc1bd402ff051900bfc1edc02ff084100bfc20fc02ff000f00bfc018c02ff037b00bfc040c02ff00ed00bfc162c02ff074500bfc1a740965002d8212800b6083e002d8391800b6065a002d80a9800b60a26002d806b800b6080e002d8002800b60952002d814b800b60532002d83bd800b60c62002d812e800b60506002d8130800b60846002d8210800b6071a002d8080800b6005a017f8363805fe1082017f83d8805fe0182017f81b4805fe0242017f8287805fe02fa055280b6c1d7402db000500b6c20c402db04ad00b6c139402db04df00b6c17a402db065700b6c09ac02db04a900b6c0a5c02db087700b6c097402db041f00b6c109402db072300b6c0cb402db077b00b6c108c02db042100b6c0f2402db001700b6c050402db040500b6c101c02db00d700b6c054c02db051300b6c143c02db03db00b6c0f5c02db016900b6c140402db010100b6c00b4025d01698002805a6106201698256805a609ca0169826d805a610ee01698402805a60eba0169826f805a604ba01698135805a6002e016980a0805a601ae01698254805a6052e016981e4805a6084201698211805a6084a0169820f805a60e4601698196805a602a601698289805a60a1e016980a1805a60e8a0169834e805a60966016981eb805a607b601698152805a60122016982f4805a60cae01698268805a6099a01698265805a607da016981f5805a607d2016983fc805a60dde01698057805a60a320169841f8028202a7040700a9c101402a7039300a9c0e3c0a01) (ReplayFast.packedGroup 3 0x9783328025e00fa009782598025e0ef20097830d8025e044607b8803ac1d7400eb0005003ac20c400eb04ad003ac139400eb04df003ac109400eb016d003ac00b400eb017f003ac069400eb038f003ac144c00eb04a9003ac0a5c00eb0437003ac108400eb0423003ac107c00eb0805003ac12c400eb050f003ac019400eb0275003ac097400eb0877003ac1a2400eb0391003ac0e1400eb06ef003ac1bd400eb03a1003ac0e9c00eb0757003ac145c00eb0011003ac09fc00eb077b003ac040c00eb04a7003ac1ba400eb0693003ac123c00eb03e9003ac124c00eb01a3003ac1c8c00eb032d003ac1da400eb032b003ac17a400eb0657003ac136c00eb04d1003ac18c400eb042b003ac132400eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75828b801d6002200758081801d6094e00758374801d60d2600758247801d60eba00758418801d6095a00758272801d609be007582f4801d609b600758268801d6099a00758265801d610ee00758318801d6084600758210801d607da007581f5801d607d200758258801d60a1e00758032801d600ea0097828c8025e08a2009783318025e010e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7580d2801d60dea007583bd801d60d12007581c8801d6070a00758377801d6052e007581d0801d6086e007581d3801d6084a007581c7801d60a2600758402801d60eae) (ReplayFast.packedGroup 0 0x758016801d6083e00758002801d60952007580b6801d602fe))))))
def a6 : List (Nat × Nat) := [(8,0x76b3a1036c1a80a303b01b80cc05e02e01600a804801d8074024006), (22,0x1aa0a302f012807601d), (58,0x5181900bc05102500ec03a01a), (169,0x1bb81aa073), (180,0x14606f02f015c07601d), (182,0x14606f02f012807601d), (191,0x1ae0a302f012807601d), (192,0x362036c1a80ba05181b80bc05601f00f003a01a), (209,0xdda0fd06e035019e0cd065028c138081), (210,0x6b035014606e02f015807601d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b83c6801ae011a006b8058801ae00da006b8341801ae0142006b81e8801ae07ce0566801bc0014006f04a9001bc0a5c006f077b001bc18c4006f025d001bc0a0c006f06ff001bc00dc00d700470035c1ec400d70369008e400de0ef600378318800de0dfe00378002800de09520037814c800de052e00378012800de0022003782ff800de0eba00378418800de095a00378272800de09be003782f4800de0cae00378135800de09b600378268800de099a00378265800de100a003783ab800de10ee00378141800de083e00378212800de0e4600378196800de04c2003781f6800de04f2003781c6800de071e003781c8800de0dde0037837a800de07420037821b800de074e003780b4800de0a2e0037808e800de023e003781bb800de04fe00378420800de094e003783b4800de0d1200378374800de065600378349800de091e0037804b800de09660037802e800de0b9200378016800de0f1a00378044800de010e00378058800de02ca003780d0800de10d6003782ce800de08d60037843f800de047200378103800de0e8a0037812d800de08ba00378331800de0142003781ee81592005b03ed0016c0fac005b03e90016c1144005b034b028c400960eba00258002800961062002582568009609ca0025826f8009609520025814b80096100a0025843b800960ef6002583188009604ba0025814180096083e00258212800960e46002581968009607d200258409800961122002583a4800960c0e00258016800960dfe0025801b800960f62002580238009604f2002581c68009607420025808f8009604fe0025808180096108200258253800960d120025837480096095e0025834980096004a006b8247801ae0926006b8144801ae028e00d28023c107c008f04250023c1c8c008f032d0023c0984008f07190023c1b1c008f08410023c129c008f06b50023c140c095d00378016800de0ef600378002800de100a0037843b800de102600378448800de0e9200378303800de09520037814b800de0c6200378141800de083e00378212800de0e4600378196800de04860037835c800de023a00378080800de0206003781d0800de08e208348016c1d74005b00050016c20c4005b04ad0016c1394005b04df0016c2014005b08770016c204c005b08910016c1d24005b05e70016c1dec005b06070016c1864005b03f50016c0fcc005b01a70016c00dc005b01970016c00b4008f028f0023c096c03dd00378212800de0eba00378002800de106200378256800de09ca0037826f800de0bce003783bd800de0c0e003780d3800de090200378289800de02520037826d800de09a200378266800de099600378254800de052e00378402800de10ee0037820f800de0e4600378196800de084600378210800de07da003781f5800de07d2003781e4800de029a003780a3800de0a1e003783a2800de01ae00378258800de0d3a003783b4800de06ca003781df800de07860037823c800de058600378389800de09660037835a800de0cb2003782e4800de08ae00378281800de0dde05188016c069c005b01270016c1d74005b00050016c20c4005b04ad0016c1394005b04df0016c2014005b08770016c204c005b08910016c1d24005b05e70016c1dec005b06070016c1864005b04a90016c0a5c005b06310016c0974005b041f0016c1094005b07230016c0cb4005b03f50016c0fcc005b01950016c065c005b03a70016c0a3c005b016f0016c07bc005b04090016c072c005b05030016c1cec005b086f0016c011c005b0351041b400460eba00118002800461062001182568004609ca0011826f80046100a001183ab8004609520011814b8004610ee001183bd800460c620011812e8004605060011813080046084a001181f480046083e00118135800460cae001182f48004602da001180168004602fe001183448004604fa001180d280046071e001181c880046070a00118377800460dea001181d080046086e001181d3800460a260011828b8004600220037813f800de020600378253800de0dd200378257800de0d2600378247800de0926003780d1800de006e006b808e801ae034e006b8096801ae024a006b80b5801ae0b3a006b8149801ae041e006b811c801ae110a006b8103801ae0e8a006b812d801ae0bc6006b822e801ae0cc6006b80ad801ae0aca006b81e8801ae07aa00a0801bc00b4006f041f001bc0014006f04a9001bc05b4006f017f001bc0694006f06f5001bc1dec006f0689001bc0e44006f0385001bc1bbc006f0297001bc0e84006f0437001bc0e9c006f0425001bc0e3c006f0513001bc2014006f0757001bc145c006f0011001bc040c006f04a7001bc1ba4006f0693001bc123c006f0723001bc0cb4006f0769001bc0cac006f0657001bc20c4006f04ad001bc1394006f04db001bc1344006f04cd001bc132c006f075d001bc137c006f0877001bc0fb4006f03eb001bc0fa4006f0097001bc12cc006f05c9001bc01ac006f005d001bc20fc006f0037003ac146400eb0335003ac114400eb0071003ac02340f19006b83ae801ae000a006b8418801ae095a006b8272801ae09be006b826d801ae10ee006b8402801ae083e006b8212801ae0e46006b8196801ae005a006b83b4801ae0656006b83bd801ae02da006b80bf801ae0d12006b80d2801ae0722006b81c2801ae0952006b8377801ae0dea006b814b801ae0742006b821b801ae074e006b81c7801ae0a26006b83ab801ae0a2e006b8008801ae0206006b8253801ae0dd2006b8349801ae091e006b804b801ae0966006b82e4801ae04ba006b813f801ae07d2006b8249801ae0346006b832b801ae09a2006b8266801ae0996006b8215801ae0992006b81f6801ae07d6006b803a801ae06ca006b81df801ae0786006b828c801ae001e006b8031801ae00d600b783da802de033e00b780b1802de003a00b782ce802de08ba00b78284802de041e00b7843f81d12012f077b004bc1a74012f061b004bc088c012f0745004bc1ee40e85) (ReplayFast.packedGroup 3 0x6b82ff801ae0c62006b8141801ae0df6006b8023801ae0182006b81b4801ae0242006b8080801ae00ea006b8035802660512009981ec8026602aa009980ab80dd200eb035b003ac107c00eb0425003ac1c8c00eb032d003ac0cc400eb0797004c401ae000a006b8254801ae0532006b814b801ae04ba006b8023801ae0182006b8061801ae06b2006b81ad801ae004a006b83ae801ae1062006b8256801ae09ca006b826f801ae09b6006b843b801ae100a006b83bd801ae0c22006b83a2801ae0d3a006b8259801ae00ba006b831c801ae0022006b82f4801ae0cae006b8135801ae09a2006b8266801ae0996006b8130801ae07da006b81f5801ae07d2006b828c801ae005a006b841f801ae001e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x250035c09ac00d700050035c21dc00d7025d0035c107c00d704250035c1c8c00d7032d0035c1dec00d702610035c1c6400d706c70035c01ac00eb07b1003ac210400eb04a7003ac050400eb06b500d2401ae04ba006b8130801ae0d8e006b83bd801ae006e006b8303801ae0c22006b8002801ae0952006b814c801ae052e006b8012801ae0022) (ReplayFast.packedGroup 0 0xd7))))
def a7 : List (Nat × Nat) := [(8,0xa302f012807601d), (18,0x51817807401d), (22,0xb000a3025804801e006), (27,0x16005182000bc01d), (35,0x14609c02b015009c048), (53,0x16005181780ac01d), (75,0x3769a701fa0cd056828c0a204c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69e8035c0fd400d703f30035c08f400d705d10035c11b400d7060500f8400de029a003780a1800de0e92003783c281d12005b046f0016c20c4005b04ad0016c1394005b04db0016c1344005b075d0016c137c005b04a90016c0a5c005b03c90016c0a64005b08050016c0a24005b02810016c10ac005b04c90016c1dec005b04250016c108c005b04210016c0e4c005b027d0016c042c005b010d0016c144c005b06890016c1d24005b05090016c143c005b04110016c173c005b01430016c0924005b05cd03a24005e000a001782378005e0012001784098005e09520017814b8005e0792001784028005e04ba001781308005e0ef6001783a08005e0d8e001783188005e05060017820f8005e084a001783918005e065a001782118005e08420017832d8005e01ae001780a98005e1082001780088005e0bfa001782898005e0f62001781b48005e075e001780858005e0202001782878005e0e92001781e78005e1122001783aa8005e0b62001780c28005e0326011a8004c00140013046f0004c20c4001304ad0004c1394001304db0004c1344001304cd0004c132c0013075d0004c137c001304a90004c0a5c001303c90004c0a64001308050004c0974001302610004c1dec001307410004c1b1c001302810004c18c40013041f0004c1094001307230004c0cb40013042b0004c1324001304230004c1084001303ed0004c0fac001303e90004c09ac001306570004c17a4001300170004c101c001302a50004c1e5c001303170004c035c001301530004c2104001300110004c1c94001305130004c030c0013010b0004c0404001303b10004c04340013050f0004c1464001307490004c1424001303db0004c173c001300550004c1bb4001300ab0004c0ad400130009001d4005e0eba001780028005e08de001784188005e095a001782728005e09be001782f48005e0cae0017826d8005e09520017814b8005e0792001784028005e04ba001781308005e0ef6001783a08005e0d8e0017820f8005e084a001783918005e065a0017838c8005e002e002d835a800b608a6002d823a800b608f2002d8253800b60582002d8151800b60e5e002d825e800b60962002d81b4800b60056002d8031800b608e2002d8012800b600aa002d8007800b601560738800bc1d74002f0005000bc11bc002f0831000bc12b4002f04e5000bc137c002f05e9000bc195c002f026b000bc136c002f04d1000bc1334002f04cb000bc12a4002f0297000bc0f24002f0805000bc0a24002f025d000bc0984002f077b000bc1d04002f06c7000bc107c002f0425000bc1c8c002f032d000bc1c64002f0281000bc10ac002f04c9000bc108c002f0421000bc0fb4002f03eb000bc0fa4002f0503000bc1a24002f086f000bc1c4c002f0835000bc12c4002f00170016c1d54005b05b10016c0094005b00910016c12ec005b04af0016c1a4c005b039f0016c0e24005b04930016c144c005b050f0016c05d4005b014d0016c0f6c005b01430016c0f3c005b049f0016c1d24005b07450016c1e24005b018f0016c125c005b00290016c00ac005b01fd0016c1424005b05190016c094c005b08690016c0d14005b07790040400960ef600258402800960eaa00258082800960b620025812e8009604c200258002800960e8200258363800960c620025814180096094e002583d8800960236002580c9800960d3e0025841c8009606a60025801580252002f0689000bc09f4002f077b000bc0014002f0741000bc107c002f0425000bc1c8c002f032d000bc140c002f046f000bc2014002f0289000bc0974002f0261000bc1b1c002f0281000bc0504002f0475000bc12e4002f04bd000bc07e4002f0209000bc034c002f082f000bc1d24002f0239000bc032c002f025b010340046080a0011820381402000b025d0002c107c000b04250002c1c8c000b032d0002c108c000b04210002c21dc000b00050008c12a4002302970008c00940023026b0008c0044002f002d000bc0f24002f0017001bc0f64006f0141001bc035c006f0153001bc144c0a1d002d843b800b6000a002d8402800b61062002d8256800b609ca002d826d800b60eba002d826f800b600ea002d8035800b6006e002d8095800b6004a002d8008800b60bd2002d832b800b604d6002d8254800b6083e002d8212800b60e46002d8196800b6005a009981a9802660582009983c9802660f2e009980c08026608a60688803ac172400eb05e3003ac12cc00eb069d03a2400b60eba002d8418800b6095a002d8272800b609be002d82f4800b60952002d814b800b6005a007581a2801d6067e049c8016c1d74005b08310016c12b4005b04e50016c137c005b05e90016c136c005b04d10016c1334005b04cb0016c12a4005b02970016c0fb4005b03eb0016c0fa4005b002d003ac118400eb007d003ac018c00eb0065003ac146400eb02a7021d401ae006e006b80b5801ae0256006b8012801ae0022006b83ae801ae000a006b8418801ae095a006b8272801ae09be006b82f4801ae09b6006b8268801ae099a006b8265801ae0952006b814b801ae100a006b843b801ae0ef6006b8212801ae0846006b8210801ae083e006b81c7801ae0722006b8377801ae086e006b80b4801ae0a26006b8016801ae0f1a006b8259801ae0d3a006b83a2801ae0c22006b82f1801ae08ba006b803e801ae0962006b80328143a006f0025001bc0044006f075d001bc0014006f0831001bc12b4006f04e5001bc137c006f05e9001bc136c006f04d1001bc1334006f04cb001bc2014006f0757001bc12a4006f0297001bc21dc006f077b001bc0984006f03ef001bc0fc4006f00370035c194400d706110035c181c00d705b50035c1d1400d707490035c1b5400d7069d0035c12cc00d7006b003ac09e400eb0391003ac1bbc00eb03a9003ac0e9c00eb0169003ac00b400eb078d003ac022400eb009f003ac21ac00eb081f003ac13a400eb009b003ac013400eb04d5003ac18d400eb0647003ac086403b9) (ReplayFast.packedGroup 3 0x513001bc1a24006f00370287400b6083e002d8212800b60e46002d8196800b60ef6002d8002800b60e82002d800b800b6005a006b8238801ae08de006b8004801ae1026006b8418801ae095a006b8272801ae09b6006b8268801ae0eba006b826f801ae0952006b814b801ae0792006b8402801ae0512006b8140801ae0c62006b8215801ae0992006b8211801ae0842006b81f4801ae04e2006b81ab801ae097a006b8229801ae0d12006b8249801ae006e006b8287801ae0a26006b8035802060e920081830380206028e00818089802060e8a0081828480206092e008182eb802060396008180fe80206107a008183768020604a6008183aa802060ef20081815c80206020a00818231802060312))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x50004c11bc001300090016c204c005b075d0016c20c4005b04ad0016c1394005b04df0016c12a4005b02970016c0f24005b08050016c0974005b02610016c1dec005b07410016c1b1c005b041f0016c1094005b07230016c0cb4005b07190016c0a04005b04230016c1084005b002d001bc011c006f04a7001bc0e24006f0315001bc1ad4006f) (ReplayFast.packedGroup 0 0x4c005c0013))))
def a8 : List (Nat × Nat) := [(2,0x28c0bc01d), (4,0x38b828c0de01d), (8,0x37703540b4056), (18,0x34d03f01a80a302c013807601d), (58,0xdda5f807e828c06202f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b81d88006e021a001b82878006e0e92001b82848006e00ce001b82e78006e005a001b81878006e0e4a001b82f48006e0dda001b80508006e0ef2001b815a8006e0152001b800d8118a005b042b0016c1324005b08310016c12b4005b04e50016c136c005b04d10016c0014005b077b0016c107c005b04250016c1c8c005b032d0016c1d04005b00250016c0044005b010d0016c1424005b010b0016c1d24005b03b10016c0404005b01530016c144c005b065b0016c17f4005b03170016c101c005b04a90016c0a5c005b025d0016c011c005b03690016c1ec4005b00170016c12c4005b075d0016c137c005b06310016c0a0c005b08910016c1d54005b05b10016c046c005b01250016c1fec005b003b0016c12cc005b02510016c211c10890025825480096052e0025812e800960ef600258002800960e82002580238009606d20025814c800960182002583d88009606b60025820f80096002e00258258800960eba0025841880096095a002582728009609be00258130800960d8e00258212800960e4600258196800960e32002583188009605060025821180096084200258016800960d120025835a8009608a600258209800960822002581608009606360025839780096097a00258398800960a2600258238800960bd60025828780096075e00258085800960202002581d88009600ce002583a480096004a00378409800de1122003783aa800de0b620037841c8046a004b026b0012c195c004b0025001bc0284006f00ab001b400b604ba002d83bd800b6000a002d83a0800b6008e002d8138800b6083e002d8247800b60952002d814b800b606d6002d81b4800b60532002d8060800b60f62002d800b800b60962002d83ae800b61062002d8256800b609ca002d826f800b609b6002d83ab800b60012002d8140800b6084a002d8391800b6065a002d8130800b607da002d81f5800b607d2002d8204800b604fa002d8281800b60ae6002d8257800b60926002d8016800fe1026003f832b800fe0bd2003f8012800fe00ea003f8104800fe0346003f8035800fe007e008183a48020601960081811c80206044a00818103802060e8a008180e68020602b20081812f8020602ce0081808a802060102009381cb8024e06aa009382b18024e00ca00a68040c204c0103006b0040c1d74010308310040c12b4010304e50040c137c010305e90040c195c0103077b0040c0014010307410040c0974010300950040c157c010300630040c0f940141003f8409800fe00d6003f8254800fe052e003f812e800fe0ef6003f8002800fe0e82003f8023800fe06d2003f8012800fe0eba003f8418800fe095a003f8272800fe09be003f82f4800fe0cae003f8138800fe083e003f8247800fe06d6003f83d8800fe09b6003f8268800fe099a003f8265800fe0012003f8140800fe0c62003f81fa800fe07de003f8211800fe0842003f81f6800fe0526003f8040800fe0176003f8058800fe0156003f8057800fe0b96003f8134800fe0132003f804a800fe00c6003f8007800fe00fa003f801f8024e04a60093800d8024e04ae0093838e8024e092a009380fe8024e044e0093834e8024e0966009380388024e0126009b825a8026e03c2009b80f38079201330167004cc02ac01330009004cc097401330261004cc1dec01330005004cc1d04013306c7004cc18c401330425004cc107c01330397004cc12340133068b004cc094401330497004cc087c03f5008184098020600d6008183ae802061062008182568020609ca0081826f802060bd20081832b8020609520081814c80206052e0081812e802060ef600818002802060e82008180238020601820081821280206084600818210802060102009981cb8026606aa00998289802660146009980bc8143a010308130040c01ac0103075d0040c20c4010304ad0040c1394010304df0040c17a4010306570040c12a4010302990040c0a5c0103025d0040c1dec010300050040c1d04010300470040c0304010300170040c0984010300950040c018c010300a10040c0f940103017902b3401ae04ba006b81a9801ae00560094801bc20c4006f04ad001bc1394006f04db001bc1dec006f0631001bc0974006f003d001bc00ec006f034f001bc003c0129002d8138800b60812002d82b9800b604fa002d8254800b6052e002d81b4800b60ef6002d83d8800b61062002d8256800b609ca002d826d800b609a2002d8266800b60996002d8002800b60502002d8318800b60506002d8215800b60992002d8212800b607da002d8135800b6005a003783a4800de0c0e00378089800de0a12003782eb800de0396003783f8800de107a00378376800de0c260037830f800de0eaa0037838e800de0f3200378259800de020a00378129800de0ce6003780918046a005b00170016c20c4005b04ad0016c1394005b077b0016c1ec4005b04a90016c0a5c005b03690016c0dac005b02710016c1024005b05730016c00b4006f07cb001bc0974006f0261001bc0014006f0741001bc1b1c006f0631001bc0a0c006f03f5001bc0fcc006f0891001bc08f4006f05d1001bc1d54006f0427001bc208c006f0105001bc096c006f0839008d400b604d6002d826d800b60012002d8002800b60502002d83bd800b607ea002d81f9800b6084a002d8289800b607c2002d8016800de0e9200378448800de047a003783c2800de0ba2003783aa800de03e200378288800de104600378082800de0c3e00378337812ca005b03e30016c0f94005b026b0016c09f4005b04db0016c1344005b075d0016c137c005b00090016c0014005b077b0016c18c4005b02830016c10ac005b04c90016c0a4c005b06070016c179c005b01130016c0664005b05090016c069c005b01cb0016c046c005b083d0016c04140ea9001783bd8005e000a001783a08005e04ba001781ac8005e06c200468004c1dec001300050004c1d040013025d0004c107c0013046f0004c201400130009000bc12c4002f0359000bc0d84008d) (ReplayFast.packedGroup 3 0x2d8211800b60842002d81f6800b607d6002d81f4800b600c6002d8032800b60a32002d837e8143a004b05cf0012c208c004b02930012c21fc004b05950012c1d54004b028f024f4006e083e001b800b8006e0962001b84188006e095a001b82728006e09b6001b82688006e099a001b82658006e0eba001b826f8006e0952001b814b8006e0532001b83bd8006e000a001b83a08006e0502001b83188006e04ba001b82128006e0e46001b81968006e0856001b82648006e0846001b82108006e07da001b81f58006e07d2001b80238006e06b6001b80618006e0182001b80128006e080e001b832d8006e0f2e001b818b8006e02a6001b80088006e0bfa001b828c8006e0a26001b81d78006e0216))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x425001bc0e24006f0513001bc00b4006f05e9001bc195c006f0277001bc1c8c006f032d001bc1dec006f0005001bc1d04006f0719001bc11d4006f06b5001bc1a24006f0315001bc0d5c006f0387001bc0a5c006f0009001bc0a04006f025f001bc0454006f0117001bc0094006f031d001bc178c006f007d001bc01fc006f033f001bc0f3406cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4a9001bc1d74006f0831001bc12b4006f04e5001bc137c006f04db001bc1344006f04cd001bc132c006f041f001bc005c006f04b1001bc006c006f0363001bc0e2c006f) (ReplayFast.packedGroup 0 0x1bc0a4c006f018b001bc021c006f))))))
def a9 : List (Nat × Nat) := [(4,0x28c0de01d), (11,0x51819409c01d), (13,0x6ed051815009c01d), (18,0x1bb42f80ff07883781b60cf051827c0aa03c), (22,0xe847172c0071c14603b01780ac024004), (27,0x37684741fe0a304f813807601d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x378363800de00220037825b800de003600378257800de097200378140800de021e00378088800de0e920037839d800de0b9e0037840b800de0d120037841d800de09560037800e800de00520037801b800e6094e00398448800e60eaa003982d8800e609b600398268800e6099a00398265800e60b0a00398004800e60c62003981f7800e607e6003981f6800e6096600398393800e610b2003983dc800e60c6600398326800e604a20039838e800e60e8a003982b681352006f075d001bc137c006f04db001bc0994006f05c90393400a60b9e00298302800a60c26002980f6800a6049600298126800a6105a0029820a8075a003b05cf000ec205c003b0689000ec0fd4003b03f3000ec1094003b03ed000ec07cc003b0605000ec184c003b0677000ec20ac0d21001b83bd8006e000a001b800b8006e021e001b83a48006e1122001b83aa8006e020a001b832a8006e0b62001b80888006e083e001b82128006e0e46001b81968006e0e82001b80848006e08e2001b839d8006e0b9e001b82c28006e0c62001b812e8006e0506001b81fa8006e07e6001b81cf8006e0732001b808d8006e024a001b80c98006e007a001b824f8006e04b6001b81478109a002f041f000bc1094002f0723000bc0cb4002f077b000bc0014002f0741000bc1c64002f0281000bc18c4002f025d000bc10ac002f04c9000bc0fd4002f03f3000bc0fb4002f0831000bc12b4002f04e5000bc136c002f04d1000bc1334002f04cb000bc006c002f0387000bc11d4002f039f000bc0e6c002f0277000bc0c54002f06b5000bc1a24002f0017000ec204c003b001d0014c1d24005306070014c044c005305090014c175c005301cb0014c1bb4005307f10014c20f4005304270014c1c740053026d0014c187c005307550014c0a3c005307670014c127c0053018b001c40076002e001d8409800760036001d813b80076083e001d8212800760e46001d8196800760ef6001d8002800760e82001d838c8007608ea001d835a800760d12001d818a80076073a001d81cd80076073e001d841880076095a001d82728007609b6001d8140800760c62001d812e8007607ea001d81f9800761122001d811e800760f0a001d82e8800760eaa001d80f880076084e001d818e800761046001d832a800760c3e001d812d800760966001d801e800760276001d80c58060a002f001b000bc09dc002f041f000bc1094002f0723000bc0cb4002f077b000bc0014002f0741000bc1c64002f0475000bc1ad4002f0689000bc0e24002f0513000bc0c54002f0399000bc0e2c002f0363000bc0e6c002f0017000ec12c4003b0831000ec12b4003b04e5000ec136c003b04d1000ec1334003b04cb000ec1d74003b04df000ec12a4003b0297000ec0024003b032b000ec0974003b0261000ec1b1c003b0281000ec18c4003b0283000ec10ac003b04c9000ec0fb4003b03eb000ec0fa4003b0657000ec17a4003b002d000ec00740053025b0014c00a4006f002b001bc1424006f0519001bc0d14006f033f001bc01e4006f012b001bc063c006f0037001fc173c007f0025001fc208c007f06ed001fc0c74007f0743008d400de0012003783ae800de106200378256800de09ca0037826f800de0bd200378254800de09b600378268800de099a00378265800de083e0037800b800de09620037800d800de06c6003781c5800de084a003781c4800de0a2600378016800de052e003781f6800de07d6003781f4800de003a00378015800de0a32003781a2800de067e0037803c800de031e00378210800de08460037837e800de0a1e0037832b800de0ef6003783a4800de0c0e003780bc800de006e003f824f81d52006f077b001bc006c006f0399001bc0e6c006f0283001bc0024006f075d001bc20c4006f04ad001bc1394006f04df001bc17a4006f04a9001bc136c006f04d1001bc1334006f04cb001bc107c006f0017001bc12c4006f0363001bc0e2c006f0425001bc0e24006f0513001bc00b4006f0297001bc0fb4006f03eb001bc0fa4006f001d001bc00ac006f0519001bc0d14006f033f001bc01e4006f012b001bc18c4006f0749001bc181c006f011b001bc09d4006f039f001bc195c006f025d001bc021c006f0039001bc0944006f042b001bc1324006f0029001bc1424006f0315001bc1a4c006f0277001bc1c8c006f032d001bc0014006f0741001bc1c64006f0475001bc1ad4006f0689001bc124c006f0357001bc0cac006f0261001bc1b1c006f04f5001bc0a04006f0423001bc1084006f0209001bc025c006f01fb001bc12cc006f021f001bc20a4006f022700fe400760952001d83ae800761062001d82568007609ca001d826f8007609b6001d826880076099a001d826580076083e001d800b800760962001d800d8007606c6001d81c580076084a001d81c4800760a26001d8016800760bd2001d832b8007604d6001d81cd80076073e001d814b800760012001d83bd800760c62001d812e800760846001d821080076007a001d8043800760156001d805080076003a0037801b800fe0e92003f80b9800fe02f2003f83aa800fe0a1e003f803a800fe079a007e800ec195c003b075d000ec20c4003b04ad000ec1394003b04df000ec17a4003b026b000ec006c003b039f000ec1dec003b0631000ec0e6c003b025d000ec00f4003b00ab000ec12a4003b04db000ec1344003b04cd000ec132c003b041f000ec005c003b04b1000ec0d8c003b038b000ec1094003b0389000ec144c003b002d000ec0284003b028f000ec021c003b0315000ec0fa4003b0693000ec09dc003b0723000ec0cb4003b0005000ec1d04003b0719000ec11d4003b06b5000ec1a24003b0493000ec0d5c003b032b000ec0984003b06c7000ec13d4003b0387000ec11c4003b0297000ec0024003b0281000ec108c003b0421000ec0fb4003b03eb000ec1cec003b01cd000ec081c003b0209000ec1d54003b0175000ec143c003b06fd000ec0f34003b0519000ec007400f1) (ReplayFast.packedGroup 3 0x281001bc1dec006f0017001bc0444006f010f001bc1d24006f041f001bc1094006f0723001bc0cb4006f0741001bc0424006f0011001bc11c4006f073b001bc1e54006f04ad001bc12dc006f025d001bc006c006f083b001bc12ac006f001d001bc096c006f0891001bc1d54006f0105001bc173c006f0817001bc1394006f04db001bc1344006f04cd001bc132c006f075d001bc137c006f0585001bc1114006f03ed001bc0a1c006f0037001cc1abc0073013b001cc1c7400730745001cc125400730849001cc1734007302250114400de083e00378212800de0e4600378196800de0ef600378002800de0e820037800b800de021200378238800de0f2a00378256800de09ca0037812e800de04c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b812e8006e04c2001b83638006e0502001b83188006e096e001b84488006e102e001b83aa8006e0d12001b82d88006e0caa001b80828006e0036001d8257800761076001d8253800760956001d813880076003a0029812d800a60052003780b7800de051e0037801b800e6030a003980c5800e6007600398128800e610860844801bc0014006f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1b800b8006e021e001b83a48006e0222001b820f8006e084a001b83918006e065a001b83a08006e0212001b82388006e0e76001b82e78006e0f2a001b82568006e0022) (ReplayFast.packedGroup 0 0x1b83bd8006e000a))))))
def a10 : List (Nat × Nat) := [(11,0x376828c09c01d), (13,0x376828c07401d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f3000dc1b6c003707c3000dc003c00370017000dc12dc003705df000dc072400370395000dc07bc003707f1000dc07d40981001783bd8005e0012001784028005e0eba0017827d8005e0f2a001782568005e09ca0017826f8005e0f42001783c68005e011208008007c1d94001f057d0007c1024001f07c70007c107c001f04950007c0954001f00050007c10ac001f04fb0007c1e54001f04ad0007c1394001f04db0007c1344001f04cd0007c147c001f02610007c1094001f03ed0007c097c001f046b0007c071c001f08090007c1b44001f060d037640026100a000983a080026021205868002c1dec000b00050004c1d04001300090007c2014001f010902c3400260012000f83bd8003e000a000f83a08003e0c62000f812e8003e083e000f82128003e0e46000f81968003e0eba000f81f68003e002e000f82228003e021e000f80888003e0212000f82c28003e0e92000f82388003e0022000f83ca8003e0e76000f82568003e09ca000f826d8003e09be000f82688003e099a000f82658003e0036000f81358003e0cae000f800e8003e0c72000f83088003e0b62000f808c8003e0e8a000f83aa8003e0d3a000f82598003e0f1a000f84438003e010e000f838e8003e10d2000f84368003e0056000f8007800ea003b075d000ec107c003b0425000ec1c8c003b032d000ec1dec003b0005000ec1d04003b0017000ec0424003b0471000ec1e54003b04ad000ec1394003b04df000ec006c003b05e9000ec195c003b04db000ec1344003b04cd000ec132c003b086f000ec0044003b0585000ec0024003b0631000ec0a0c003b03ed000ec0fac003b03e9000ec0074005300390014c00a4007b0091001ec12bc007b0399001ec00dc007b011b001ec00ac007b0123001ec04ac007b0873028c400a600720029820f800a6084a00298391800a6065a002983bd800a6000a002983a0800a6002e00298084800a608e2002983ca800a6095a00298272800a609b6002983ae800a607da00298268800a6099a00298265800a6003a0029838e800a600360029826f800a60012002982c2800a6088a002983bc800a6110e00298259800a604ba00298130800a60d8e00298318800a60506002981f7800a607e600298253800a6097200298014800f604a2003d842c800f6050e003d8110800f60e8a003d83df800f602ba003d80b5800f60e12003d81b78046a0053075d0014c0fb40053041f0014c1094005307230014c0cb40053077b0014c0014005307410014c005c005301090014c11c4005307950014c12b4005304e50014c136c005304d10014c1334005304cb0014c00740053071d0014c006c005304df0014c0024005305850014c1114005307790014c221c005304b30014c0974005302610014c1b1c005304b90014c1dac005304a70014c00e400530029001ec17a4007b0657001ec0444007b073b001ec21bc007b0281001ec18c4007b0283001ec0fac007b03e9001ec10d4007b0041001ec020c007b0123001ec00ec007b048d001ec1274007b011b001ec096c007b002b001ec1464007b00f9001ec014c007b06e50274400e6083e00398212800e60e4600398196800e60ef600398002800e60e820039800b800e6021200398238800e60f2a00398256800e609ca0039826d800e60eba003981f6800e609a200398266800e609960039800e800e60e3a0039800d800e609be00398004800e60b0a00398222800e60ef200398443800e6096600398008800e604ba00398130800e60d8e00398318800e607de003981f9800e6073600398082800e6095e003983aa800e6094e0039825c800e604460039834e800e60c360039842c800e60e8a00398393800e604a200398326800e60ada04d4800ec00a4003b001b000ec09ac003b075d000ec107c003b0425000ec1c8c003b032d000ec1dec003b0005000ec1d04003b0017000ec0424003b0471000ec1e54003b04ad000ec1394003b04df000ec136c003b010f000ec1d24003b0111000ec1cec003b05cf000ec0044003b0445000ec0024003b025d000ec0984003b06c7000ec0a04003b0631000ec1254003b0869000ec1bb4003b001d001cc1d1400730725001cc10740073041b001cc106400730287001cc178c00730409001cc00e4007b039b001ec0414007b04af001ec1d54007b04b9001ec174c007b01fb001ec0914007b01b3001ec1894007b04b3001ec15a4007b07a5001ec207c007b05f70274400e600520039800e800e6050e0039800d800e604d60039812e800e60ef600398002800e6002e00398088800e6083e00398212800e60e4600398196800e60e8200398084800e608e20039839d800e6021e003983a4800e60b9e00398140800e60dda00398392800e608320039820d800e604b600398008800e6092a0039832b800e60eba003983ca800e6095a00398272800e609be0039826d800e60b0a00398222800e6001200398130800e60d8e00398318800e6006e00398257800e60972003980fd800e604a2003980d9800e6007600398259800e6010e078c801bc18c4006f025d001bc0a0c006f039f001bc0e64006f003d001bc049402350029800d800a60cae0029820f800a6084a00298391800a6065a002983bd800a6000a002983a0800a6002e00298084800a6002200298238800a60b0a0029812e800a604c200298363800a60c6200298141800a6095600298436800a6052e0029841d800a600560029841a800a6073e002981cd800a6007a002980928046a003b075d000ec107c003b0425000ec1c8c003b032d000ec1dec003b0005000ec1d04003b0017000ec0424003b0471000ec1e54003b04ad000ec1394003b04df000ec006c003b05e9000ec195c003b026b000ec136c003b0111000ec1cec003b0011000ec043c003b0749000ec1614003b0445000ec1d5c003b0009000ec0974003b0261000ec1b1c003b0869000ec1d14003b0145000ec178c003b015b000ec0174003b015f000ec12cc003b0875000ec18f4003b039b000ec12bc10b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d82be80076097e001d8204800760f8e001d82c3800760012001d8402800760eba001d827d800760f2a001d82568007609ca001d826f800760f42001d826d8007605e6001d8379800760ffe001d8212800760846001d821080076083e001d8430800760fda001d83d18007602a2001d80a780076041e001d825b800760a1a001d828b800760daa001d8282800760d3a001d843f800760402001d82598007610060800800dc1dec003705b1000dc181c003704bf000dc00140037042b000dc13ec00370795000dc12b4003704e5000dc136c003704d1000dc13340037051f000dc20140037075d000dc137c003707a1000dc108c00370421000dc11cc00370425000dc1ffc00370515000dc0fd40037) (ReplayFast.packedGroup 2 0x53077b0014c0024005308050014c1d74005304fb0014c1e54005304ad0014c1394005304df0014c1e84005307650014c1b8c0053073b0014c2004005306870014c12dc0053034d0427400760ef6001d82d8800760b6a001d8308800760c4e001d814a800760eca))))
def a11 : List (Nat × Nat) := [(2,0x14601d), (4,0x1bb00c205f), (7,0x6ec06d828c13e091), (11,0xdd80a304f01b807602d), (13,0xdd80a304882040dc05a), (14,0x6ec05182040de05a), (20,0xdd811e0518278056020), (27,0x4001840b805502800f003a01a)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29827f800a6002e0029821e800a6000a00298215800a609b600298268800a6099a0029828f800a60bb60029812f800a6100a002983d0800a60eca00298389800a610de002983ff800a60dc600298130800a603b6002980ec800a60826002980e1800a6053200298274800a6095600298376800a60ef200298405800a6010600298219800a610c2002983d1800a60b9a082a800ec005c003b0005000ec10ac003b04fb000ec1e54003b04ad000ec1394003b04db000ec1344003b04cd000ec147c003b03f5000ec0fcc003b04b7000ec175c003b01c5000ec177c03e5001783bd8005e0012001784028005e0eba0017827d8005e0f2a001782568005e09ca0017826f8005e0f420017800b800761002001d8014812da002f07ff000bc1094002f0423000bc2014002f075d000bc13ec002f0795000bc12b4002f04e5000bc137c002f0017000ec053c003b0421000ec0544003b050d000ec145c003b00d5000ec2184003b073b000ec1794003b077b000ec167c003b000f000ec0024003b07a1000ec136c003b0765000ec0bcc003b06f3000ec21bc003b06e3000ec0014003b0283000ec0fac003b0049000ec02b4003b00e3000ec049c003b080b000ec1f0c003b001b000ec1414003b0891000ec12dc003b05c5000ec0174003b0033000ec0284003b001d0015c0eb40057072f0015c0374005701210015c14d400570013041a4007609f6001d83ca80076095a001d8402800760eba001d82728007609be001d800b8007610c2001d83ff80076084a001d821180076029e001d82108007602a2001d8286800760a2e001d83bd800760eca001d8179800760de6001d8007800760e76001d82cf80076024e001d800d800760a0a001d844880076096e001d83d1800760092001d8405800760c6e001d8044800760b9a001d80a4800760512001d80048007609b6001d820f800760b06001d810f800760972001d815f8007601fa0854800dc03fc0b35001783ae8005e09f6001783ca8005e095a001782728005e09be0017839d8005e0bca001780028005e08560017826d8005e09a2001782668005e0a3e001782658005e100a001783d08005e10de001783718005e07da001781f58005e07d20017800e8005e0bba001783e18005e0b920017800b8006e0036002b825b800ae052a002b82ef800ae0052002b8044800ae00fa002b824e800ae00be002b828c800ae101a002b8027800ae00a6002b8347800ae09d2002b82ec816a20053077b0014c13ec0053073b0014c167c0053000f0014c0024005308050014c1d74005307950014c12b4005304e50014c137c005307a10014c1d94005306e30014c1a1c005300310427400760eba001d827d800760f2a001d82568007609ca001d826f800760e76001d82f2800760ef6001d82cf80076100a001d83d0800760ef2001d8405800760092001d8041800760052007c800dc1dec003704fb000dc1cec0037059f000dc003c00370009000dc20140037075d000dc1e54003704ad000dc1394003704df000dc1e8400370765000dc1b8c00370017000dc12dc0037001b000ec1a1c003b003104274006e0eba001b827d8006e0f2a001b82568006e09ca001b826f8006e0b92001b82f28006e0ef6001b82cf8006e001e001b80048006e100a001b83d08006e0eca001b81798006e0de6001b83898006e10de001b83ff8006e0dc6001b81308006e0112001b80718006e024e001b803e8006e10aa001b802f8006e0756067c8007c1dec001f00090007c0014001f042b0007c13ec001f07950007c12b4001f04e50007c136c001f04d10007c1334001f051f0007c2014001f075d0007c137c001f07a10007c1d94001f02f30007c1bcc001f03f50007c0fcc001f04bf0007c161c001f001b0007c003c003b073b000ec167c003b05e5000ec1d3c003b080b000ec1774003b07c3000ec0074005700170015c12dc005705df0015c0724005701ef0015c105c0057023d0015c1ccc005707eb0015c06c4005707e9025c400760eba001d827d800760f2a001d82568007609ca001d826f80076000a001d826d80076001e001d839d800760bca001d8402800760f42001d83bd800760eca001d8179800760de6001d8004800760036001d82c3800760e9e001d8405800760f86001d82e4800760856001d826880076099a001d828f800760db6001d82cf800760afa001d825f800760812001d83e3800760506001d820f800760512001d8430800760fda001d83d1800760292001d825b800760b9a001d831b800761002001d82e28007600ba001d82c18007600ee001d809380076050e001d808e8007610aa001d80368007601e2001d81c08129a001f001b0007c1d94001f057d0007c12fc001f04090007c1f1c001f05870007c1dec001f00090007c0014001f042b0007c13ec001f07950007c12b4001f04e50007c136c001f04d10007c1334001f051f0007c132c001f075d0007c137c001f08050007c0bcc001f06f30007c1094001f07ff0007c144c001f02830007c108c001f04210007c0fb4001f041f0007c097c001f046b0007c176c001f01c70007c003c003b080b000ec1c74003b0123000ec16b4003b0485000ec0474003b070f000ec03c4003b03a3000ec1b94003b04a7000ec13cc003b0273000ec1b5c003b07e7000ec2184003b07a3000ec1d8c003b05cd000ec219c003b0697000ec085c0469001b825f8006e000a001b82158006e09f6001b83ca8006e095a001b82728006e09b6001b82688006e099a001b828f8006e0996001b84028006e0eba001b826f8006e0f42001b83b28006e0e26001b84378006e0ffe001b83718006e04c2001b81f68006e07d6001b81f48006e052a001b83138006e0c5a001b831c8006e003a001b800d800ae1016002b8024800ae0106002b803e800ae093a002b8014800ae0bb6002b8015800e6096e003983c6800e6100e00398219800e600c600398259800e609d20039828c800e60bc200398307800e6009e00398347816a2005705d70015c177c0fe1) (ReplayFast.packedGroup 4 0x57077b0015c0fb4005704fb0015c1e54005704ad0015c1394005704db0015c1344005704cd0015c132c0057071d0015c16b40057075d0015c137c0057080b0015c048c005700830015c1de4005700290015c096c0057001d0015c17a40057000f0015c0e34005704ff0015c005c0057043d0015c09f4005700090015c2014005707a10015c1d94005702f30015c1bcc005707130015c21bc005707ff0015c1b8c005702830015c0984005704230015c1084005702930015c00ac00730031001cc10cc00730289001cc0544007300d5001cc053c00730249001cc11b40073050d001cc08bc0073028f001cc1b540073054f001cc16d4007300fd001cc0474007300f70253400c6002e00318007800c6071a0031827f800c609f6003183ca800c6095a0031840a813a20057077b0015c2014005707650015c0bcc005706f30015c003c005703ed0015c13ec005707950015c12b4005704e50015c136c005704d10015c1334005704cb0015c1c74005705ad0015c1d74005704df0015c202c005701230015c006c005700830015c1de40057001d0015c17a4005700170015c0e34005704ff0015c1e84005707130015c21bc005707ff0015c1b8c005702610015c0fc4005705a70015c1734005705d30015c1f24005707a30015c10cc0615002983ae800a609f6002983ca800a6095a00298272800a609be0029800e800a60bd200298007800a6071a))
def a12 : List (Nat × Nat) := [(7,0x1bb014605a), (11,0x1bb014609e), (13,0x5800fa06102d814009e020), (14,0x1bb014603a), (20,0x37602f814609a), (21,0x6ec07f82f8146090), (24,0x37603fc146036)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7550015c16c4005702490015c1da40057032b0015c1e2c005704950015c1884005706130015c0954005702830015c1264005707830015c1dd4005702850015c06c4005702d90015c06e40057059f0015c093c00570543008e400a60ef60029820f800a6084a00298391800a6065a002983ca800a60e7a002983b4800a60656002983c5800a60e560029824a800a607da00298234800a6052600298310800a60c2600298305800a60c0a002982d2800a6001e00298141800a60eba002981f9800a608460029803e800a60c5e0029831c800a60c76002982f1800a60a4a00298263800a60e8a00298261800a6044a002982ca800a6093200298294800a60492002982c1800a60a4600298147800a60efa00298295800a6048200298262800a60a5a0029811f800a608120029813e800a60fb200298281800a607ee002983a0800a60efe002983c0800a609f200298293800a60a5e00298078814c2004f05e90013c09b4004f000f0013c0014004f041f0013c1094004f07230013c0cb4004f077b0013c0984004f03ed0013c0fac004f042b0013c0fa4004f02890013c11bc004f07a30013c0524004f01510013c053c004f080f0013c12b4004f04e50013c136c004f04d10013c1f0c004f04cd0013c098c004f05c90013c0174004f05890013c132c004f051f0013c1874004f07550013c16c4004f00290013c144c004f07630013c08dc004f04b10013c009c005702c30015c00740057057f0015c01dc0057059f0015c1c44005700430015c0d040a3100298310800a604da00298302800a604d6002981f2800a60712002981f0800a607ce002983ad800a602a600298052800a6095e002980c8800a6030e00298143800a6027e00298114800a6040604b88013c1dec004f000f0013c1d54004f05b10013c09b4004f060b0013c1814004f041f0013c1094004f07230013c0cb4004f00d70013c12c4004f03bf0013c0f04004f07130013c0074004f018d0013c1fdc004f01870013c03fc004f028f0013c13f4004f021302364007604c6001d81df800760786006e800bc03fc10ad000f80028003e0eba000f82128003e0846000f82158003e09f6000f84028003e0f2a000f82568003e09ca000f826d8003e09be000f82688003e0f42000f82668003e0a3e000f80078005e071a0017813e8005e09fe0017800b80076087a001d800e8009e04d600278013800a60c0a00298305800a60bc20029830e800a60052002b8259800ae04b6002b801d800ae0526002b8015800c6007a003183c6800c6051200318125800c6051e023e8013c1d74004f04fb0013c1e54004f04ad0013c1394004f04df0013c0074004f05e90013c005c004f08050013c1e84004f07650013c1c4c004f086f0013c1ffc004f06e30013c0984004f00310013c173c004f060f0013c2184004f04e90013c009c006b0779001ac202c006b008302194009e09f6002783ca8009e095a0027800b8009e0062002783078009e09d2002784028009e0eba002782728009e09be002782e78009e10c2002783068009e0b460027800e8009e0bd2002781358009e000a002782158009e09b6002782688009e099a0027828f8009e0bb60027812f8009e001e002783bd8009e0012002782658009e0f42002783b28009e05e6002783798009e10de002783718009e07ea002781f78009e07da002781f58009e07d20027820f8009e04aa002783e18009e0b8a0027802e8009e0076002783c68009e006a002781db8009e076a002780428009e0162002780728009e0e5e0027828c8009e014a0027806f8009e036e0027824a8009e10120027835f8009e06860027819d8009e011e002783ce8009e035e0027825a8009e09aa0027828e8009e03ca002782e08009e0bda0027812b8009a0063001d0018c003c0063038d0018c13fc006300170018c10f40063025f0018c00140063042b0018c13ec006307950018c12b4006304e50018c136c006304d10018c13340063051f0018c20140063075d0018c137c006307a10018c1d94006300290018c096c006300390018c0954006307c30018c00ec006302930018c00c4007f003d001fc1e34007f0589001fc0a24007f07a3001fc0134007f05cd001fc18dc007f04d5001fc0924007f0777001fc1044007f0809001fc0a640955003d800e800f60eba003d827d800f60f2a003d8256800f609ca003d826f800f6000a003d826d800f60f86003d802e800f60b8a003d8014800f604b6003d82f4800f604d6003d8007800f6100a003d83d0800f610de003d83b2800f605e6003d8371800f607d6003d8058800f60142003d81d9800f6007a003f8255800fe0e5e003f822d800fe0a72003f80098129a007b001d001ec003c007b0177001ec0a3c007b0029001ec096c007b0005001ec13ec007b0795001ec12b4007b04e5001ec136c007b07c3001ec00ec007b0293001ec0e34007b04ff001ec005c007b043d001ec1d74007b04df001ec2014007b0765001ec108c007b0421001ec11cc007b0425001ec107c007b0821001ec1254007b0595001ec06fc007b0415001ec1eb4007b024d001ec174c0d91003b800e800ee0eba003b827d800ee0f2a003b8256800ee09ca003b826f800ee00ba003b82e2800ee0b92003b82f4800ee04d6003b8007800ee0ef6003b8004800ee09b6003b8268800ee099a003b8265800ee100a003b83d0800ee0eca003b8179800ee0de6003b8437800ee0dc6003b8211800ee0842003b81f6800ee07d6003b81f4800ee10c2003b83c6800ee0162003b8072800ee0142003b80bd800ee0766003b80be800ee0d9a003b806f800ee0a1a003b8062800ee017e003b828c800ee094e003b80098128a0073075d001cc13ec00730795001cc12b4007304e5001cc137c0073001d001cc17a4007304db001cc1344007304cd001cc132c00730805001cc1e840073077b001cc1d94007302f3001cc1bcc007303ed001cc202c0073071d001cc020c0073002b001cc21840073078d001cc201c007307d5001cc1c9c0971) (ReplayFast.packedGroup 3 0x2b8194800ae00d2002b83f9800ae0ef6002b83c5800ae087e002b8277800ae0122002b83e0800ae0a26002b82d2800ae04c2002b81fa800ae0846002b81f8800ae047e002b8204800ae0a06002b83a0800ae0fba002b821b800ae09e2002b82b7800ae01e2002b8015800c60e8a003182f1800c600f600318219800c60a9a00318276800c604b201ea8015c1dec005700050015c1f0c005704db0015c1394005704ad0015c1e540057041f0015c1094005707230015c0cb4005704230015c0a4c0057060b0015c1cac005703ed0015c1cf4005704690015c18140057024b0015c09ac0057028f0015c08fc005704090015c140c005700f10015c0fdc005707410015c1074005706ed0015c003c0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b83ae800ae004e002b83c6800ae0f86002b826d800ae09ca002b8256800ae0e56002b8212800ae07da002b820f800ae0e46002b8196800ae0f2a002b839e800ae08d2002b8302800ae0526002b8305800ae0492002b8146800ae0496002b8147800ae001e002b8135800ae0bd2002b8014800ae00ca002b8407800ae0ed2002b8195800ae09ee) (ReplayFast.packedGroup 0 0xae000a))))
def a13 : List (Nat × Nat) := [(7,0xdd80a3), (11,0xfa06102f016c09403e01e00ec05401a), (14,0x25806501e00c005a02a), (19,0x25c0ff05e828c12206f02780ec05e00e), (20,0x67309703fc17a0ba05182440dc04f01f00bc05400e), (21,0x4b81fe0fc07702f414609102780ec05e00e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b001ec00f4007f01b7001fc2084007f01bb001fc1a44007f01cf001fc0b5c007f0725001fc2194007f01bd001fc070c007f028d001fc0b24007f0503001fc1674007f08230387400f6083e003d8212800f60e46003d8196800f60e7a003d83b4800f60656003d827b800f60652003d8275800f60c16003d82d2800f6001e003d83ab800f6000a003d83bd800f604c2003d81fa800f607e2003d8168800f60afe003d816e800f60c46003d830e800f609a2003d80f5800f610ca003d826e800f60eaa003d8146800f6082a003d82d8800f60f1e003d8281800f60462003d836a800f601e605f4801dc107c00770425001dc1c8c0077032d001dc00a400770027001dc02e40077008d001dc02c400770035001dc00e4007704ad001dc1e540077073d001dc1da40077032b001dc13dc00770329001dc13ac007704e1001dc1d6c00770513001dc01a400770763001dc1dec0077078b001dc1cac007701a1001dc0594007705e9001dc09b40077060b001dc09ac0077000f001dc001400770261001dc0fb40077003b001ec0b44007b057f001ec1b6c007b0623001ec1874007b04d1001ec134c007b04dd001ec1d54007b005d001ec023c007b078f001ec1ff4007b00a5001ec0a4c007b0469001ec0a3c0b29003b8133800ee083e003b8212800ee0e46003b8196800ee0f2a003b839e800ee0ed2003b8195800ee09ee003b8194800ee09d6003b8270800ee09ae003b8267800ee0eb6003b8289800ee00d2003b83b1800ee0ef6003b83c5800ee087e003b8395800ee092a003b8277800ee0122003b8072800ee0116003b8310800ee0c26003b8305800ee04aa003b8007800ee000a003b81f6800ee07d6003b8215800ee07d2003b80db800ee1042003b835f800ee0376003b8348800ee04b2003b8127800ee039e003b828f800ee0a42003b8392800ee099a003b813e800ee0892003b80d6800ee035e003b826c800ee09f2003b83c0800ee0b72003b82df800ee009a003b802d800ee0a66003b806f800ee026a003b828c800ee019e080e801cc17a40073026d001cc182c0073026b001cc003c00730005001cc10ac007304c9001cc1dec00730425001cc108c00730421001cc107c007304e5001cc136c007304d1001cc1f0c007304cd001cc1424007305c9001cc01740073051f001cc007400730623001cc1874007304b1001cc12d400730755001cc16c400730039001dc172c007705ed001dc14740077003b001ec023c007b0683001ec0294007b025b001ec0f94007b0175001ec05cc007b0513001ec143c007b0749001ec10c4007b04ab001ec08540dd9003b8305800ee0b4a003b81fa800ee07e2003b8274800ee037a01ea801cc139400730005001cc10ac007304db001cc1344007304cd001cc147c00730623001cc12d40073060b001cc1694007303f5001cc0fc4007305f7001cc17e4007304e9001cc1474007301bd00f5400d6005200358013800d602560035805c800d60112003582f4800d604da00358305800d60b4a00358007800d6000a003583bd800d607ea00358215800d607e20035812f800d60b3e00358021800d604b20035801a800e6095a00398272800e609b600398268800e60f8600398266800e60b920039828f800e60c460039830e800e6096a003983aa800e60b62003982e5800e60bee003980f5813a2006b025f001ac1dec006b059f001ac010c006b0259001ac182c006b05a5001ac003c006b0005001ac107c006b0425001ac1c8c006b032d001ac0fd4006b03f1001ac1e54006b073d001ac1d64006b0769001ac07ac006b032b001ac0b5c006b0031001ac18740ea900298305800a60b4a00298007800a6000a0029820f800a6084a00298391800a6065a002983bd800a60eba002981fa800a607e20029826f800a605fe0029816a800a609ca002983b4800a60c3a00298256800a60656002983aa800a60f2a00298014800d605b6003582cf800d6022200358314800d6006200358093800d60086003583ac800d604b2003580f580be20063077b0018c16c40063078b0018c1e54006302830018c107c006304250018c1c8c0063032d0018c04740063001b0018c1f3c006304710018c03c40add0029820f800a60eba0029817f800a609be00298272800a6095a00298395800a6092a00298002800a605aa00298310800a60c2600298305800a604aa00298212800a607da0029812f800a6036e00298348800a6039e01ba8013c1884004f026d0013c1814004f02550013c003c004f00050013c107c004f04250013c1c8c004f032d0013c1dec004f075d0013c17a4004f00270014c2184005307490014c1e34005306070014c043c005307c30014c1f04005300310014c136c005305130014c1d54005304e50014c05cc0053078f0014c12b4005301a70014c06a4005301ab0014c1cac005307950014c1cf4005307690014c0cac0053078b0014c01a4005307db0014c13c4005303f70014c00a4006b002b001ac0a2c006b0775001ac160c006b02d3001ac0a1c006b070d001ac0614006b01b7001ac03fc006b02d9001ac11c4006b078103a6400ae001e002b803d81d12005300050014c1f0c005304db0014c1394005304ad0014c1cac0053075d0014c108c005304210014c20b4005302270014c1c340053077501694009e0bd2002783108009e04aa002781358009e001e002780028009e083e002782128009e0e46002781968009e0ef6002783ae8009e07da002781f58009e07d200278013800a60f1a002983e1800a60f820029826d800a60a2600298272800a6095a00298277800a60e56002983ca800a601220029839e800a60ed200298195800a609ee0029821f800a60f1600298034800a6065200298275800a609c20029826b800a6099e00298014800ae00ca002b8031800ae101e002b8018800ae005600358416800d6044a003583a2800d60bc60035803d800d6093a003580b5800d600ae003583ed800d60a3200358278800d60e1a05208018c00140063061d0018c186c05a5) (ReplayFast.packedGroup 3 0x41f0014c1094005307230014c0cb40053077b0014c1d040053010902384009e083e002782128009e0e46002781968009e0ef6002780148009e004e0035805c800d6011a00358058800d6006a003983a0800e6022200398084800e60072003b8238800ee0f2a04ac801ac00a4006b0027001ac0684006b0171001ac04ac006b00b1001ac0234006b00b9001ac17a4006b0621001ac184c006b060b001ac1694006b0255001ac09ac006b000f001ac1d5c006b0005001ac107c006b0425001ac1c8c006b032d001ac1dec006b03ed001ac00d400770039001dc12b40077072b001dc1e540077073d001dc1d6c00770769001dc125400770513001dc145c0077032b001dc1e2c00770069001dc1d8c0077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x358281800d609ee00358194800d60ef6003583c5800d60e560035824a800d604aa00358135800d607da0035830a800d6036e00358410800d608d600358376800d6037e003580e1800d60e4a003583d4800d609da0035836d800d6101200358386800d603760035826d800d6096600358278800d604a200358268800d60b92003583de81e9a0053) (ReplayFast.packedGroup 1 0xd6025600358212800d6083e00358391800d6065a003583ca800d60eb600358289800d60e7a003583b4800d6065600358034800d60ec600358238800d604fa))))
def a14 : List (Nat × Nat) := [(19,0x17a0a3048813c07600e), (20,0x362828c0be04f), (21,0x1d08e2e17009703c014606e02800ec05e00e), (24,0x34e19cc2c00a303e817809e020), (26,0x67309782f814609f048815809e03b01b00bc03c00e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x667002fc17b40a3900358002800d6085600358266800d60a3e00358264800d60a120035812a800d604c20035820f800d6080e00358108800d6038e0035824a800d6101200358376800d60c1a06d0800cc009c0033026b000cc003c00330005000cc107c00330425000cc1c8c0033032d000cc1dec0033075d000cc1cac00330795000cc1cf40033075b000cc1da400330513000cc0cac003304f7000cc1e2c00330069000cc0ca4003304eb000cc1384003304d7000cc133c00330029000cc00d400330279000cc1a240033004f000cc1d8c0033003d000cc1e34003305c9000cc0594003301a1000cc00fc00330019002fc148400bf02d1002fc21a400bf005f0033c173c00cf07450033c1efc00cf056f0033c208c00cf01590033c04e400cf01330407400660e560019821280066083e0019839180066065a001983ca800660e7a001981f6800660ed2001981958006600d200198014800660eb60019828980066006a0019813c800660d1200198027800660ec6001983ae80066004e001983bd800660f160019801e800660f1a001980d080066007e001982348006601ca0019805880066011a0019802e800660b8a001982e48006604c6001982f480066071a0019827b800660652001982758006609c20019826b80066087e0019824a8006604aa0019813580066000a001982ee8006600b6001982858006609960019802f8006609e2001982b7800660416001980fc8006603620019805e8006603f6001980ea8006601be001981438006604b600198036800660142001981a4800660032006781ee8019e01a20372802fc1d7400bf078d002fc039400bf008d002fc017400bf05c5002fc172400bf0263002fc107c00bf0425002fc1c8c00bf032d002fc1e5400bf073d002fc1da400bf032b002fc01a400bf043f002fc1cac00bf0495002fc1d6c00bf04ef002fc024400bf000f002fc1d5c00bf07b3002fc01b400bf07a7002fc0a1c00bf013d002fc166400bf0637002fc08940451005b82e78016e038e06ec8027c107c009f04250027c1c8c009f032d0027c1da4009f032b0027c13dc009f03290027c13ac009f04950027c0954009f00050027c1d74009f02610027c0fb4009f02d50027c0b6c009f04e30027c071c009f046b0027c2024009f04d10027c1bb4009f060d0368400d60f2a00358014800d6083e00358212800d60e4600358196800d60e7a003583b4800d606560035827b800d6065200358275800d600d2003583bd800d60f1600358395800d6092a0035812a800d6000a003583ae800d60846003581f6800d607d600358238800d60a060035813e800d6006a004f816a8013e05b6004f82718013e0bba004f80db8013e08d6004f84048013e0f86004f81fb8013e03ee004f83ce8013e09e2004f81728013e01fa004f80648013e0b6e004f81ff8013e03fe004f81448013e0082004f80238013e059a004f82f68013e0872004f83a88013e034e004f81818013e044a003e8023c1cac008f01b70023c107c008f04250023c1c8c008f032d0023c1e54008f073d0023c1254008f03ed0023c06fc008f01af0023c1d7c0df100418007801060ef6004183ae801060c22004183038010606060041811281d22006b041f001ac1094006b0723001ac0cb4006b0795001ac1cf4006b0769001ac0cac006b0069001ac1dec006b078b001ac1d6c006b0513001ac009c006b075d001ac1d8c006b003d001ac1e34006b00b9001ac02c40069003d820f800f6084a003d8391800f6065a003d83ca800f60e7a003d83b4800f60656003d8395800f604aa003d8002800f607de003d81f9800f60f8a003d8278800f607ee003d801e80106101200418169801060c7a004180d981a6a007b0005001ec0b44007b06db016c400d6084a0035820f800d60e4600358196800d60f2a003583ad800d60a260035839e800d60ed200358195800d600d2003583b1800d608e200358014800d60256003580d0800d6006a003d801f800f60b9e003d82ea800f6007a02dc801fc003c007f077b001fc1d24007f06070098400d6025600358212800d6083e00358391800d6065a003583ca800d60eb600358289800d60e7a003583b4800d6065600358034800d60ec6003582f4800d608e20035813e800d60a0600358014800d60ef6003583c5800d60e560035824a800d6004e0035812a800d604d600358007800d60eae003581f6800d6006a003f801e800fe0c2a003f80db800fe1042003f8235800fe0dda003f80df800fe04b6003f8392800fe0f52003f8386800fe0376003f8278800fe04a2003f80e8800fe0f9a003f807e800fe0192003f82a2800fe0b8a003f802e800fe025e003f842b800fe050e003f82cc800fe051e003f812281d52007b0425001ec107c007b0723001ec0cb4007b0795001ec1d6c007b0513001ec1cf4007b0769001ec0cac007b0069001ec1d8c007b05e9001ec00a4007b04f7001ec0ca4007b04eb001ec1384007b072b001ec003c007b0757001ec0014007b077b001ec1d74007b0261001ec0b44007b057f001ec1b6c007b04d1001ec134c007b05c9001ec1714007b005d001ec00e4007b008f001ec1374007b003b001ec0b2c007b05ed001ec17cc007b0031001ec1e94007b0755001ec0a54007b0611001ec16d4007b0745001ec1b54007b0607001ec08040e91003b83308209a0073026b001cc029c007303b70052400d6034200358212800d6083e00358391800d6065a003583ca800d60eb600358289800d60e7a003583b4800d6065600358034800d60ec6003582f4800d60a0600358014800d609ee00358194800d609d600358270800d6001e003583ab800d60a2e00358002800d60ef600358130800d607ea003581f8800d6006a00398168800e60afe0039816e800e60db600398269800e60b92003982e2800e60072003b8385800ee051a003b8119816720073000f001cc1d5c0073077b001cc1054007301c1001cc2194007302cb001cc09a400730643001cc17b4007305cb001cc16d40da9) (ReplayFast.packedGroup 4 0x25c00140097042b0025c1394009704db0025c1344009704cd0025c147c0097075d0025c137c0097005d0025c1714009705c90025c098c009705e90025c09ac0097000f0025c1d5c0097041f0025c1094009707230025c0cb40097077b0025c102c0097040f0025c196c009704410025c035c009701530025c074c0097025b0025c144c009705170025c0944009707630025c1e340097008d0025c02c4009701a10025c01c4009706830025c012c00bf008f002fc1a3c00bf04e9002fc206c00bf060f002fc219400bf028d0346401360032004d82568013609ca004d826d8013609a2004d801a801360856004d8264801360a12004d80db801360c2a004d800280136099a004d828f801360eba004d826f801360f86004d802e801360b8a004d82e4801360bd2004d812a8013604d6004d8007801360ef6004d82128013607da004d820f80136092a004d8235801361012004d8344801360f3a004d826a8013600be004d8410801360dda004d820a80136037e004d80e18013604b6004d828e8013609d2004d82f6801360b82004d80268019e0b120067805c8019e0162006782e58019e01420067814a8019e0c0e006781478019e049a0748802fc139400bf04db002fc185400bf079d002fc135400bf075d002fc137c00bf0005002fc1f0c00bf05c9002fc134400bf04cd002fc003c00bf077b002fc10ac00bf05cf002fc183c00bf075f002fc218400bf0749002fc13a400bf01af002fc181c00bf))
def a15 : List (Nat × Nat) := [(12,0x19cc14609102780ec03c00e), (26,0xba00db067828c12201e), (28,0x4e80b603e01e00ec06402a), (29,0xb50518274132034), (30,0x33982f014609102800bc05801e), (31,0x38b9b142fc0fe05181b80bc03b), (32,0xef067828c10202e), (35,0x19cc1ae0c9051827c132091), (37,0xc900d505e028c14009f02780ec05a00e), (38,0x6a033c14609102780ec03c00e), (39,0x36c1a80cf051824405c01e), (45,0x3fc1bc0db067827c13a091)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x425003cc1c8c00f3032d003cc0fd400f303f1003cc204400f301eb003cc219400f30503003cc096400f3028d003cc03c400f300bd003cc151c0af500778133801de0c52007783bd801de0b3e0077812f801de001e00778141801de083e00778212801de0e4600778196801de0eba007781fa801de07e2007782e4801de0b8a007783c6801de011200778021801de0dc20077812c801de08e20077827e801de03d6007781d2801de10460077813481bc200eb0019003ac18a400eb077b003ac044400eb059f003ac009c00eb000f003ac1d5c00eb0005003ac0a0c00eb042b003ac139400eb04db003ac134400eb07c3003ac133400eb05c9003ac171400eb051f003ac177400eb0053003ac017c00eb05d5003ac01c400eb0571003ac1e8c00eb05cd003ac18dc00eb05a9003ac09a400eb065d003ac190c00eb051d003ac1b5400eb00fb003ac16d40de1007182ea801c604ce007182e4801c60c52007183bd801c60b3e0071812f801c6001e007183ab801c60eba007181fa801c607e2007183c6801c6011200718021801c604b200718398801c603d600718118801c604d20071836a801c60b6a07a4802fc18a400bf077b002fc044400bf059f002fc097c00bf000f002fc1d7400bf0861002fc1d2400bf005f0038c1e3400e306070038c022400e301a10038c010c00e301950038c09640ec1005382728014e09b6005382688014e099a005382658014e00ba005382e28014e0b92005383148014e001e005383ae8014e084a0053820f8014e09d2005380388014e00ee005380448014e015a0053800e8014e0f1a005382c48014e096200538029801d60ec600758289801d6054e00758017801d602a200548017c0fb4005f03eb0017c0fa4005f03530017c00bc0a3100718274801c60c52007183bd801c60222007182cf801c604d60071820f801c6084a00718391801c6065a007183a9801c60eb2086e8033c136c00cf04d10033c133400cf042b0033c17dc00cf05f30033c00ec0a39004d8212801360846004d8147808fa009703fd0025c0fec0ebd0019801380066000a00198215800660992001983ae800660032004b82568012e09ca004b826d8012e09be004b82688012e0f86004b82848012e0c2a004b802580136009a006782558019e08620067802f8019e0b9e006782158019e09920067800c8019e095a006782728019e09b6006782688019e0a12006780138019e000a006783e18019e0c2a006780258019e0eba0067826f8019e009a006782558019e08620067802f8019e00e2006781498019e0532006782e28019e04c6006781358019e001e006782128019e084200678033801d60f1a00758144801d60f46007582e6801d60c6e007582d4801d6049600758124801d6051e00758146801d608220075840f801d6104a02348038c10f400e3021303444019e0eba0067800c8019e095a006782728019e09be006780028019e09b6006783e18019e004e006782158019e0992006782688019e0a120067830a8019e0096006780268019e0956006782188019e00be0067814c8019e00ba006782e28019e0b92006780078019e084a006782118019e08420067820f8019e011a006780588019e003a006782588019e00de006781f28019e0a26006783b18019e0a1e0067800c8019e095a006780028019e09ca0067826d8019e0f86006782158019e0992006782688019e0a120067830a8019e004e006780258019e009a006782558019e0532006783ae8019e09be006782188019e00be006780588019e00de006780468019e052e006780638019e099a006782658019e0b8a006782e48019e04d6006780078019e0eae006783bd8019e07da006781f58019e07d2006782508019e00ce00718199801c604a20071814a801c60c22007182da801c60e8a0071836a801c60c6e00718396801c60b520071828c801c60c8600718322801c6068e00718274801c6096a0071804781a0a00df00050037c10ac00df04e50037c136c00df04d10037c133400df051f0037c1d7400df04df0037c017400df05c50037c132400df05090037c17a400df026b0037c003c00df03ed0037c0fa400df00a50037c028400df025b0037c01ac00df06890037c207c00df081d0037c1adc00df04e90037c023c00770005001dc10ac007704db001dc1344007704cd001dc147c0077003b025a401ae087a006b82098076a00cf01650033c023400cf075d0033c006400cf04ad0033c139400cf04df0033c001400cf04db0033c1f0c00cf00270033c10ac00cf04c90033c134400cf05090033c185400cf004b0033c013400cf04ab0033c10c400cf005f0033c0a4c00cf042f0033c0a6400cf04cd0033c147c00cf05c50033c172400cf000f0033c107c00cf04250033c1c8c00cf032d0033c0fb400cf03e90033c0a3c00cf017d0033c05d400cf03d10033c0f7400cf04a10033c11c400cf07550033c094400cf05d30033c019c00d702810035c161400d7024d0035c1efc00d704110035c18dc00d705730035c1a2400d7081f0035c081400d707bb0035c1adc1039006781998019e0256006780728019e0162006780138019e0032006782568019e000a006782728019e09b6006783e18019e0856006782648019e09a2006782848019e0c2a006780258019e009a006782558019e05320067814b8019e018e006782668019e0996006783ae8019e09be006781358019e001e0067820f8019e084a006783918019e065a006783bd8019e07da006781f58019e07d20067806d8019e01ce006780748019e0de6006784298019e0e8a006780488019e0dfe0067831b8019e0a32006782f68019e0b52006781a38019e0a3a0067832e8019e0cc2006783418019e09d200678047812d200bf005d002fc171400bf05c9002fc17a400bf000f002fc1dec00bf075d002fc109400bf0423002fc108400bf041f002fc218400bf0749002fc1e3400bf0607002fc043c00bf008d002fc068400bf06ad002fc007400bf0483002fc05e400bf04b1002fc144c0a1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x79801f801e60c0e007980ce801e60e9600798021801e608860470803bc107c00ef0425003bc1c8c00ef032d003bc01d400ef04ad003bc1e5400ef073d003bc1da400ef032b003bc13dc00ef0329003bc13ac00ef075b003bc144c00ef0069003bc1d8c00ef077b003bc1e2c00ef072b003bc006400ef0629003bc044400ef059f003bc009c00ef000f003bc1d5c00ef0005003bc0a0c00ef0077003cc1f0c00f307c5003cc13c400f3056f003cc01e400f70269003dc168400f7065f003dc192400f70643003dc137400f706d5003dc03dc00f7007b003fc17ec00ff05b50378401ee001e007b82f1801ee0b72007b83a2801ee0eea02e2803cc099c00f3077b003cc044400f3059f003cc107c00f3) (ReplayFast.packedGroup 2 0xef0019003bc1dec00ef0111003bc01d400ef04ad003bc1e5400ef041f003bc109400ef0723003bc0cb400ef073d003bc1da400ef032b003bc1e2c00ef0069003bc1d6c00ef0513003bc1d8c00ef0079003bc175400ed00798314801e60ef6007982cf801e604be00798007801e6083e00798212801e60e4600798196801e60e92))))
def a16 : List (Nat × Nat) := [(12,0x14609102780ec03c00e), (23,0x160014603b00f806c00c004), (29,0x310028c132034), (37,0xc906382fc12208e), (38,0xfc07d83681740a3), (41,0x64805b028c09e03b01780b403e00e), (47,0x64807f028c09e03b01780b403e00e), (51,0x310028c072037), (53,0x35c18e0be050027c13401e), (55,0x32404e81fe0d406382f81460a003d00ec05a01e), (56,0x19201fe0b705181b80bc03b01780b403e00e), (58,0x192014609102780ec05e00e), (59,0x2dc14609102780ec05e00e), (60,0xe2e6c507f028c0dc05e02800ec03e00e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45821180116084a00458182801160a2600458030801160d86004583bd801160c220045826f8011609ca00458256801160f2a0045801480116083e0045839180116065a0045817f801160ed2004581958011601d6004582d6801160506004582048011604f20045827e801160ea2004582b78011608fe0045802180116003e004580708011602460045806f801160756058c8021c1844008702830021c0dbc008703710021c04740087016b00ac400ce0ba600338149800ce0eba0033826f800ce09ca00338256800ce0e56003383bd800ce0b5a00338007800ce0eae00338112800ce0d3a00338124800ce05ce00338119800ce045e003382e2800ce0b8e0033817c800ce0daa00338315800ce0b6a003382f88172a004f075d0013c107c004f04250013c1c8c004f032d0013c0bfc004f07690013c0cac004f04f70013c0ca4004f04eb0013c138c004f04d10013c1334004f04cb0013c137c004f04e50013c12b4004f07950013c00a4004f077b0013c0064004f02b10013c03ac004f05ad0013c0af4004f029f0013c0fb4004f03eb0013c0fa4004f06290013c008c004f00490013c038c004f01270013c0584004f019d0013c00c4004f00810013c0c1c004f00270019c1024006704fd0019c00cc008700450021c1a7400870043003ac0b9c00eb0265003ac19b400eb0467003ac007c00eb0519003ac000c0add004583ae8011609be0045827280116095a004583ca8011600520045820f80116084a0045839180116065a0045817f801160ed200458195801160ef6004581588011601d6004582d680116060a00458007801160eae004581818011610f200458308801160d7a00458360801160b56004581d5801160ade004583b681a2a008705d30021c1d74008704df0021c1394008704ad0021c1cac0087041f0021c1094008707230021c0cb4008702ff0021c1da40087032b0021c1dec008700eb0021c16b40087028b0021c08940087069d0021c160c008702e70021c087c008705c70021c119c09e1002780028009e0eba0027816a8009e09be002782728009e095a002783ca8009e00520027820f8009e084a002783918009e065a0027817f8009e0ed2002781958009e0ef6002781588009e0b5a002780938009e0062002781838009e0c3a002782e98009e0e56002781f68009e08d2002781498009e0842002783448009e0dba0027811c8009e050e002780138010e044a0043810f8010e0b2a0043834c8010e091e0043830681a52004f01610013c0124004f077b0013c1d74004f02b10013c03ac004f05ad0013c003c004f03030013c21e4004f05ab03df4008e0c520023812f8008e083e002382128008e0e46002381968008e008a002380218008e0dc2002380178008e00460470800cc107c00330425000cc1c8c0033032d000cc1dec0033075d000cc009c00330019003ac097c00eb059f003ac044400eb0629003ac01d400ef04df003bc0bfc00ef029f003bc139400ef0769003bc12b400ef032b003bc1e5400ef04f7003bc0ca400ef04eb003bc138c00ef04d1003bc133400ef04cb003bc01ec00ef0077003fc011400ff0043003fc1b8400ff002f003fc008c08e1007783bd801de0eba0077826f801de09ca00778256801de083e00778212801de0e4600778196801de05fe007783b4801de0656007783c5801de0e5600778002801de05aa0077836d801de04d6007781f6801de024e007780ce801de006200778183801de010200778149801de0baa00778234801de0ba60077803b801fe04e6007f8247801fe00fe0085831b80216044a008583e980216046602488040c1d74010304df0040c1394010304ad0040c1e54010300610040c003c010303090040c00fc0103014b0040c1164101d007b803a801ee0eba007b8002801ee05aa007b836d801ee05ce007b82e2801ee09be007b8272801ee095a007b83ca801ee00c2007b814f801ee0032007b8314801ee0ef6007b8088801ee0b3e007b812f801ee004e007b8135801ee001e007b817c801ee00f60081805a80206024e008180ce8020601020085818480216007e008580a58021608b2080e8040c1d740103041f0040c1094010307230040c0cb4010302ff0040c1da40103032b0040c137c010304e50040c12b4010300310040c0c1c0103077b0040c1e2c0103072b0040c0014010302d50040c1b6c010302e70040c003c010307570040c174c010300770040c09cc0103048f0040c01fc0103028b0040c18dc010302250040c1264010302010040c086c010306d50040c0b94010305b50040c17c4010305b702e5401fe0eba007f8183801fe0ba6007f820f801fe084a007f8391801fe065a007f817f801fe0ed2007f8195801fe09be007f8272801fe095a007f8002801fe05aa007f83bd801fe0846007f8181801fe089e007f836e81c8200ef075d003bc0c1c00ef05d3003bc137c00ef04e5003bc12b400ef0795003bc107c00ef0425003bc1c8c00ef032d003bc0bfc00ef0769003bc0cac00ef0005003bc0b5400ef05dd003bc1dec00ef0283003bc0fb400ef03eb003bc13c400ef056f003bc06c400ef020d003bc075400ef06df003bc102400ef06dd003bc140c00ef021f003bc03c400ef0303003bc18440239007583bd801d6003200758088801d60b3e00758013801d6001e0075820f801d6084a00758391801d6065a007583ae801d600ea00778256801de0e56007783ca801de0e7a007783ad801de0ed200778289801de06560077821f801de0f1600778034801de0ec60077803c801de00ee007f803d801fe0112007f8093801fe02c2007f83c6801fe0056007f8018801fe0f8a007f8145801fe0b9a007f831b801fe044a007f83aa801fe09e2007f810f8160a00f7041f003dc109400f70723003dc0cb400f7073d003dc1da400f7032b003dc13dc00f70329003dc18a400f7077b003dc167c00f7025f003dc011400f70043003dc1b8400f70759003dc11c400f704ed003dc008c00f704db003dc00bc00f704d1003dc13340995) (ReplayFast.packedGroup 3 0x3ed0019c11ac006707950019c00a4006700b30019c066c006700810019c173c0067087f0019c00cc0d11004583ae8011609be0045827280116095a004583ca8011600520045820f80116084a0045839180116065a0045817f801160ed200458195801160ef6004581588011601d6004582d680116060a004582898011600c2004580078011605060045821180116084200458181801160c2200458361801160b5600458022801d60a0600758024801d60b1a0075808e801d601e2007582b7801d60fca007581bf81efa009305ab0024c1dec009305ad0024c003c009301230024c05ac009306b30024c1c24009307bf0024c010c0093038302b7401160eba00458158801160606004582d5801160842))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x338266800ce09960033826f800ce09ca00338256800ce0ef600338158800ce01d6003382d6800ce057a0033814f800ce07da003381f5800ce07d20033834e800ce05ce003382e3800ce00660061801080186003e0061800a801860016006182b780186000605188019c1d74006702ff0019c137c006704e50019c12b40067072b0019c10940067) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x338022800ce0eba00338013800ce05b60033820f800ce084a00338391800ce065a0033817f800ce0ed200338195800ce09ee00338194800ce09d600338271800ce09a2) (ReplayFast.packedGroup 0 0xce0032))))))
def a17 : List (Nat × Nat) := [(12,0xa3048813c07600e), (17,0xd8a58008f028c0bc03b010007c01c004), (19,0x14604f01d80b803e00e), (25,0x1fa0a302780ec05c00e), (33,0x1e007103701840bc05002480c0040009), (34,0x1e00a3048013c05c00e), (36,0x34e19cc2c20f005182400e206e02f014002200e), (64,0x5f81fc0a302f013c07602e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4db003fc134400ff04cd003fc132c00ff0019003fc16bc00ff077b003fc03ac00ff001f003fc093c00ff067f003fc0ccc00ff05e9003fc003c00ff0757003fc0a0c00ff03ef003fc10ac00ff03f1003fc171400ff0015003fc002c00ff0007003fc135400ff0635003fc1ca400ff01df003fc086400ff0269003fc192c00ff06d5003fc147400ff05b5003fc03ec0de1000180028000608560001803080006095a000182728000609b60001826880006099a0001828f8000609960001812f800060042000183bd8000601d60001833f8000604a200018199800060032000182d780006003e000182f48000604d60001820f80006084a0001839180006065a000181f68000607d6000181f48000600a20001804f800060162000180b28000600ea0001800a800060016000180038000609aa0001803d800060e5e0001828c80006067200018000801fe066e007f8001801fe0a3a007f8420801fe0076007f8325801fe08d6007f8373801fe04ce007f8033801fe011e009c803dc0d4c00f7035503414001e003e0007820f8001e084a000783918001e065a000781f68001e07d6000781f48001e08ca00078003801ee0a32007b80488129a00eb0005003ac10ac00eb04d1003ac133400eb051f003ac003c00eb03ef003ac0fcc00eb04b3003ac216400eb05e1003ac0a1c00eb069b003ac18cc0f7d005180028014608560051826880146099a0051828f801460996005182f480146001e005183ae8014607de005181f980146084a005182118014608420051820f801460f1a0051803e80146093a0051803b8014609660051803280146072e00518161801460bc2005182898014609620051834d801460a1e005183268014600a204d48030c008400c3077b0030c03ac00c3067f0030c094400c303330030c006400c305af0030c007c00c3041f0030c109400c307230030c0cb400c3075d0030c13bc00c307950030c024400c3073d0030c1d6c00c307690030c144c00c3032b0030c13dc00c300690030c0ca400c307630030c13ac00c304e10030c018400eb0075003dc01ec00ff078d003fc01dc00ff04d3003fc13340995007b83ca801ee083e007b8212801ee0e46007b8196801ee0812007b8281801ee0eb6007b8289801ee0e7a007b83b4801ee0656007b8034801ee0ec6007b8395801ee07da007b8235801ee0052007b82d7801ee0ef6007b8075801ee001e007b8095801ee0342007b8018801ee007e007b83aa801ee0b9e007b843f801ee1046007b83a2801ee0fce007b8021815ba00eb077b003ac03ac00eb0021003ac19fc00eb0251003ac018400eb041f003ac109400eb0723003ac0cb400eb0795003ac1cf400eb0769003ac0cac00eb04f7003ac0ca400eb04eb003ac138400eb075b003ac144c00eb0069003ac1d8c00eb07f3003ac00a400eb04ef003ac024400eb0333003ac006400eb05af003ac007c00eb0283003ac1d7400eb0689003ac13f400eb0075003dc01ec00ff04cb003fc133400ff04d3003fc005400ff078d003fc15bc00ff00e5003fc0dbc00ff076f003fc0eac0241007b8212801ee083e007b8391801ee065a007b83ca801ee0eb6007b8289801ee0042007b839e801ee0ed2007b8195801ee00d2007b83b1801ee0052007b8277801ee0122007b8199801ee0b5e007b83bd801ee01d6007b81f6801ee07d6007b81f4801ee00ee007b8072801ee001a007b828c801ee0676007b8001801ee01be007b8064815ba001b00cd0006c003400f7076f02b7401de0bd2007783ae801de07da007781f5801de07d20077803e801de093a00778031801de06720518803ac107c00eb0425003ac1c8c00eb032d003ac1d6c00eb05e9003ac1d7400eb0261003ac04ac00eb01a7003ac1e3400eb0433003ac00fc00eb0815017440186084a0061820f801860e4600618196801860f2a006183ad801860a2600618010801860e7a006183b480186065600618034801860ec6006183958018607da00618235801860052006181358018607de006181f98018604c60061842c80186004e00618019801860256006180d38018602d60061801580186007e0061834e801860526006182e780186009a05948019c107c006704250019c1c8c0067032d0019c1e540067073d0019c1da40067032b0019c00a40067000f0019c1dec006700310019c1d540067069d0019c088c0067072103a24009e07de002781f98009e04c60027842c8009e083e002782128009e0e46002781968009e0f2a0027839e8009e0ed2002781958009e0052002780108009e001e002782048009e0a0600278013800ce0062003383aa800ce0fc600338111813c2004f04250013c107c004f07230013c0cb4004f07950013c1d6c004f05130013c0084004f073d0013c1da4004f032b0013c01a4004f07630013c1cac004f00050013c0fbc004f03f30013c04ac004f016b0013c00ac004f07910013c18cc004f05e1034d4008600320021813580086001e0021800280086083e00218212800860e4600218196800860ef6002183ae8008607da0021826f8008605fe0021816a80086056200218272800860ed2002182d68008601d60021825680086065600218395800860f2a0021801480086004e0021816d800860bb60021823580086008a00218145800860066002183aa8008600620021809180086034e00218040800860526002182e7800860b9a00218112800860b2a0021802680086038e0021820b80086004200618132801860b8e006182dd801860932006182c18018605ce006181728018604420061810d8123a0043075d0010c107c004304250010c1c8c0043032d0010c0bfc004307690010c0cac004304f70010c0ca4004304eb0010c138c004304d10010c1334004304cb0010c137c004304e50010c12b40043077b0010c0ac4004305ad0010c0014004302d50010c0af40043029f0010c0fb4004303eb0010c0fa4004300210030c007c00c302510030c075400c305e10030c0b9c00c300150030c002c00c3056f0030c000c0a31) (ReplayFast.packedGroup 3 0x2382898008e0ec6002380148008e09de002380488008e00020023803b8008e0112002380958008e00460061801880186111202d88028c008400a305af0028c1dec00a300eb0028c003c00a300050028c0fbc00a303f30028c10ac00a304d10028c12cc00a304cd0028c216400a3051f0028c0a1c00a305e10028c1a6c00a306330028c1e8c00a307bf0028c059400a100018010800060ef600018075800060cfe0001812880006000a000181f78000607e6000182158000600c2000182568000609ca0001826d8000609a200018266800060a3e00018000801fe0f46007f803f802160966008582f0802160c66069a803fc008400ff0001003fc1e8c00ff046f003fc018400ff04ad003fc139400ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2382128008e0e46002381968008e0ed2002381958008e0032002382d78008e003e002381998008e00a20023826d8008e09ca002382568008e00d2002383ca8008e0eb6) (ReplayFast.packedGroup 0 0x23820f8008e000a002380108008e0ef6002380758008e0cfe002381288008e0d02))))
def a18 : List (Nat × Nat) := [(0,0x88028c13e04f01d808002200e), (3,0x580088028c12005002600c00520200088038014004), (6,0x34e19cc29c06e02f016c09e0110070034016009), (16,0xa302780ec05c00e), (17,0x580088028c09e03b016008002200e), (19,0x19cc1bc0db056828c11805002780ec04000e), (25,0x33985801da0da056828c09e020), (40,0xbf00a3046013c07602c0088038012004), (58,0x2fc05c014608c037014006002c), (61,0xc9013a05d00bc05a013)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4230003c0fac000f03e90003c0e04000f03790003c004c000f01210003c037c000f051b0003c0e84000f00c50003c11c4000f080f0003c05f40aa9000383bd8000e083e000382128000e0e46000381968000e0032000380008000e056a000383b48000e0656000381f68000e0e3a000382658000e099a000382688000e09b6000382728000e095a000383c58000e0e56000380078000e056e000382588000e00420003815c8000e0a26000383b18000e000a000381568000e055e000382f08000e0006000780958001e02d6000780158001e0c660007835d8001e0852000781288001e036a000781438001e09e2000783eb81f320007041f0001c1094000707230001c0cb4000700190001c0004000702b50001c1da40007032b0001c13dc000703290001c13ac000704e10001c135c000704cf0001c0fb40007071d0001c132c000704cd0001c1344000704db0001c1394000704ad0001c1e54000700290001c1dec0007078b0001c003c000702b70001c12c4000700210001c0ae4000705130001c1d8c000702ab0001c0a6c000705e90001c0a0c0007075d0001c108c000704210001c0fac000703e90001c00c4000707550001c1a74000707450001c1844000705e30001c16340007011d0001c000c000f01650003c01f4000f049d0003c0194000f00630003c143c000f0057028d4000e0ef6000380078000e0eaa0003834e8000e0e8a000383088000e0fa2000380ac8000e06fe000381b6815ba000300210000c17a40003000f0000c1d5c0003077b0000c1d74000303f50000c0fbc000303f30000c03ac000305af0000c0004000700b30001c01cc000700830001c02a4000701230001c05740007019b0001c000c000f00070005c01f40017049d0005c0054001704ad0005c13940017000b000fc136c003f026d000fc194c003f05b3000fc17ec003f04b3000fc1d54003f04b5000fc1f44003f069d000fc0a1c003f07af000fc1d14003f064f000fc1934003f0159000fc078c003f04d5000fc08b4003f0137036a400560042001582d7800560bd2001583ae80056000200158041800560ef600158075800560166001580918005600e600158054800560006001580038005600fa001580318005600ca0015824e8005602ba0015800780056083e00158212800560e46001581968005607da001581f58005607d200158277800560f2a001584078005601220015839e800560eb6001580148005607720015802b800560ed200158289800560962001581958005600560015827b80056087e001580188005606520015828c800560eaa001582758005609960015834e8005609c200158269813320017000f0005c1d5c001700050005c10ac001704c90005c1dec001703f50005c0fc4001704e50005c136c001704d10005c12cc001700750005c13340017051f0005c06d4001700150005c16c4001705cb0005c002c003f0269000fc019c003f010f000fc0444003f04e9000fc1d24003f0509000fc1754003f01eb000fc2194003f01bd000fc08c4003f051d000fc17bc0da9000b83bd8002e0f9e000b8005812e2002b0005000ac10ac002b04d1000ac1334002b051f000ac1784002b000f000ac1dec002b0755000ac1f44002b069d000ac0a1c002b0745000ac10a4002b0611000ac1934002b0159000ac172c002b0059026a4002e0ef6000b837d8002e09ca000b80078002e0eae000b81418002e083e000b82128002e0e46000b81968002e0b62000b800d8002e0f1e000b82e58002e023a000b81348002e00ce000b82068002e09d2000b82578002e0baa000b84328002e08e2000b81188002e01e606d48003c17a4000f000f0003c1d5c000f00050003c1dec000f02830003c107c000f04250003c1c8c000f032d0003c10ac000f046f0003c2184000f07a30003c0544000f014f0003c1bec000f080f0003c12b4000f04e50003c136c000f04d10003c12cc000f04cd0003c18cc000f069d0003c147c000f07550003c1784000f05b10003c16cc000f001b0003c1f3c000f07270003c172c000f011d0003c12e4000f02690003c019c000f040d0003c12bc000f04e90003c11c4000f05d50003c2194000f00f30003c08c40da9000380108000e0bd2000381358000e001e000383ae8000e084a000382118000e08420003820f8000e0b8a0003802e8000e0f1a0003800e8000e02a2000380a78000e0962000382878000e0a26000381f28000e07ce00a48000c0084000305af0000c1dec000300eb0000c0064000302610000c0fbc000303f10000c19fc0003001f0000c0ccc0003024f0000c0004000700230001c00540007000b0001c000c000f04ad0003c1394000f04db0003c1344000f04cd0003c15fc000f04cb0003c0444000f00530003c017c000f00070013c099c004f00710013c1354004f068f0013c1e8c004f063500ef4000e0042000383bd8000e01d60003833f8000e0046000380058000e002a000381998000e0032000382d78000e003e000380028000e05060003820f8000e084a000383918000e065a000383ae8000e04c2000382778000e0f2a000380488000e0e7a000383ad8000e0052000383b48000e0a26000381958000e00d2000382b78000e0ec6000381ab8000e0006002781b78009e0f1a002782ab8009e01ca002780958009e0ede002780188009e02420027813f8009e075601068011c0004004700210011c1dec004700eb0011c19fc004702510011c0ccc004700190011c16bc0047001f0011c003c004700050011c107c004704250011c1c8c0047032d0011c0fbc004703f30011c0fb4004706810011c1da40047032b0011c13dc004703290011c13ac004704e10011c135c004704cf0011c0144004704db0011c1394004704ad0011c1cac004707950011c01a40047075b0011c00a4004705130011c1d8c004700230013c132c004f05210013c1334004f050b0013c134c004f00790013c2164004f05e10013c11a4004f02870013c1a6c004f00270030c18cc00c300330030c05ac0f7d) (ReplayFast.packedGroup 4 0x3c107c000f000f0003c0064000f00010003c0adc000f04b10003c0fb4000f071d0003c132c000f04cd0003c1344000f04db0003c1394000f04ad0003c1e54000f00290003c0084000f04250003c0ae4000f05130003c1d8c000f075d0003c000c000f078d0003c0684000f003f0003c1c8c000f032d0003c0ad4000f07690003c0cac000f012b0003c00c4000f07550003c174c000f077b0003c1e2c000f072b0003c0014000f02ad0003c1d5c000f028b0003c125c000f02250003c002c000f04f10003c123c000f00070009c0a1c0027037f0009c08ac002704390009c085c002705b5036a4002e044a000b820f8002e092e000b81458002e001e000b83aa8002e0ba6000b830e8002e084a000b81f68002e08d2000b81498002e0842000b81fb8002e043e000b82c18002e0456000b836e8002e0c1a000b831a8002e050a000b83448002e0492000b811780872000f075d0003c107c000f000f0003c0064000f00010003c0adc000f04b10003c0084000f04250003c0ae4000f05130003c1d8c000f00030003c1e34000f008d0003c0174000f05c90003c1714000f02630003c01b4000f012b0003c0394000f07230003c0cb4000f02b50003c1da4000f032b0003c13dc000f03290003c13ac000f04e10003c135c000f04cf0003c0fb4000f071d0003c132c000f04cd0003c1344000f04db0003c1394000f04ad0003c1e54000f00290003c1dec000f078b0003c0aac000f029b0003c0a0c000f))
def a19 : List (Nat × Nat) := [(0,0x14604f01d808002200e), (1,0x14604f01d80b004000e), (3,0x1e20a302780ec04000e), (5,0x7f83c41a80cf066828c13a07c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x49c8001c003c000707450001c0fb4000700190001c1dec000700010001c16b40007071d0001c132c000704cd0001c1344000704db0001c1394000704ad0001c107c000704250001c1c8c0007032d0001c0ad4000707690001c0cac0007056f0001c13c40007078b0001c0adc000704b10001c0084000702b90001c144c000707630001c1cfc0007062f0001c18b4000707570001c1d74000703ef0001c0fcc000702870001c000c000f068b0003c0594000f078d0003c0abc000f01b5042c4000e07da0003800c8000e0ef6000380008000e0b5a0003838e8000e0996000382668000e09a20003826d8000e09ca000382568000e0f2a000380148000e083e000382128000e0e46000381968000e056a000383b48000e0656000383c58000e001e0003815b8000e0962000380108000e0572000382898000e0ec6000383178000e0bd2000383ae8000e0266000381b58000e101e000380328000e07a60003803e8000e01ca00de8000c0084000300190000c003c0003077b0000c0a0c0003041f0000c1094000307230000c0cb40003075d0000c0fb4000300010001c1c74000702b70001c0ad4000702b90001c132c000704b10001c1da4000705130001c13340007032b0001c1d8c000704d10001c136c000704e50001c12b4000707950001c1e2c000700290001c000c000f05c90003c1e34000f012b0003c0594000f00070009c1d14002707bf0009c18440027013d0009c05640027011d0009c0db40add) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1382048004e04fa0013840e8004e0a06001383c08004e04b20013807881522000f03ef0003c0fcc000f02af0003c0884000f01b5042c4000e083e000382128000e0e46000381968000e0032000383bd8000e0002000382d68000e056a000383b48000e06560003827b8000e0652000382758000e09c20003826b8000e099e000381f68000e0e3a000382658000e099a000382688000e09b6000382728000e095a000383c58000e001e0003815b8000e0962000380108000e0572000382898000e0ec6000381558000e0536000383178000e0bd2000383ab8000e0846000382108000e07d6000381f48000e0006000780a28001e0f7e000780328001e00c6000780b28001e0a1e0007828d8001e00ae) (ReplayFast.packedGroup 1 0x780038004e0f1a001380d08004e007e001381498004e0b9e001380058004e0b9a001381128004e0fc2001381248004e0522001380268004e051a))))
def a20 : List (Nat × Nat) := [(0,0xa302780ec04000e), (1,0x1e00a3027813007600e), (3,0x7173771b14ce60f106f035019e0cd06402e815c0a304f827412006e030817809e04901d80bc02000e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1099 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1099 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1099 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1099 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1099 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1099 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1099 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1099 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1099 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1099 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1099 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1099 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1099 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1099 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1099 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1099 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1099 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1099 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1099 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1099 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1099 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1099 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1099 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1099 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1099 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1099 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1099 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1099 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1099 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1099 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1099 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1099 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1099 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1099 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1099 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1099 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1099 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1099 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1099 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1099 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1099 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1099 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1099 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1099 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1099 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1099 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1099 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1099 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1099 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1099 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1099 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1099 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1099 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1099 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1099 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1099 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1099 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1099 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1099 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1099 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1099 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1099 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1099 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1099 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1099 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1099 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1099 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1099 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1099 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1099 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1099 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1099 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1099 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1099 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1099 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1099 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1099 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 10, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1099 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4938) : outRef i%2≠0 → outRef i/2<1099 ∧ newAt (outRef i/2)=i := by
  by_cases he0_39 : i<2496
  · by_cases he0_19 : i<1216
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
    · by_cases he19_29 : i<1856
      · by_cases he19_24 : i<1536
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
            · by_cases he22_23 : i<1472
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
        · by_cases he24_26 : i<1664
          · by_cases he24_25 : i<1600
            · have h := routePg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := routePg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
          · by_cases he26_27 : i<1728
            · have h := routePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · by_cases he27_28 : i<1792
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
      · by_cases he29_34 : i<2176
        · by_cases he29_31 : i<1984
          · by_cases he29_30 : i<1920
            · have h := routePg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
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
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
  · by_cases he39_58 : i<3712
    · by_cases he39_48 : i<3072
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
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
      · by_cases he48_53 : i<3392
        · by_cases he48_50 : i<3200
          · by_cases he48_49 : i<3136
            · have h := routePg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
            · have h := routePg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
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
        · by_cases he53_55 : i<3520
          · by_cases he53_54 : i<3456
            · have h := routePg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
          · by_cases he55_56 : i<3584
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
    · by_cases he58_68 : i<4352
      · by_cases he58_63 : i<4032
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
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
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
        · by_cases he73_75 : i<4800
          · by_cases he73_74 : i<4736
            · have h := routePg73 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
            · have h := routePg74 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4938 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4938 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4938 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4938 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4938 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4938 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4938 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4938 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4938 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4938 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4938 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4938 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4938 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4938 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4938 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4938 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4938 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 11, newAt (1088+i.val)<4938 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1099) : newAt i<4938 → wantedMask (newAt i)=get4 s21 i := by
  by_cases he0_9 : i<576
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
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
  · by_cases he9_13 : i<832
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
    · by_cases he13_15 : i<960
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
